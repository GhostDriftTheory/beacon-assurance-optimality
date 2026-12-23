""" finite-horizon, synthetic cost units, no field ROI claims.
Exact adaptive DP, independent reachable-state integer programming and replay.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from collections import defaultdict, Counter
import json, random, sys
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix

ERR=(None,F(3,4),F(1,2),F(1,3),F(0))
PRICES=(0,2,4,7,12)
@lru_cache(None)
def residual(n):
    d,u,v=1,0,0
    for _ in range(n): d,u,v=9600*d,1201*u+v+19200*d,u+1201*v
    return F(1201*u+v,9600*d)
def step(st,a,k):
    x,y=st
    return ((a*x-y)/9600+k,(-x+a*y)/9600)
@lru_cache(None)
def reachable(n):
    states={(F(0),F(0))}
    for _ in range(n):
        states={step(s,a,k) for s,a,k in product(states,(1200,1201),range(3))}
    return [sorted({step(s,a,k)[0] for s,a in product(states,(1200,1201))}) for k in range(3)]
def nearest(xs,ys):
    i=j=0; best=None
    while i<len(xs) and j<len(ys):
        d=abs(xs[i]-ys[j]); best=d if best is None else min(best,d)
        if xs[i]<ys[j]: i+=1
        else: j+=1
    return best
@lru_cache(None)
def distance(n,k,l,oracle):
    if k==l: return F(0)
    k,l=sorted((k,l))
    if oracle:
        v=reachable(n)
        return nearest(v[k],v[l])
    return F(l-k)-residual(n)
def qualifies(K,n,s,oracle=False):
    return all(ERR[s] is not None and 2*ERR[s]<distance(n,k,l,oracle)
               for k,l in combinations(sorted(set(K)),2))
@dataclass(frozen=True)
class W:
    k:int; a:int; b:int; h:int; z:int; weight:int=1
# Manually declared synthetic outcome classification, not a goal-generation API.
# The caller supplies the already-fixed detail flag for the entire run.
def fixture_outcome(w,full):
    if not w.h: return 'PROTECTED'
    if not w.b: return 'BLOCK'
    if w.k==0: return 'NORMAL' if full else 'ACCEPT'
    if w.k==1 and w.a: return 'ALTERNATIVE' if full else 'ACCEPT'
    return 'BLOCK'
# Fixed synthetic misaligned proxy, included as an explicitly named ablation.
def fixture_proxy(w,full):
    if not w.h: return 'PROTECTED'
    return ('NORMAL' if full else 'ACCEPT') if w.k==0 else 'BLOCK'
def permit(s): return s in ('NORMAL','ALTERNATIVE','ACCEPT')
def class_gap(ws,cls,n,oracle):
    return min((distance(n,x.k,y.k,oracle) for x,y in combinations(ws,2) if cls(x)!=cls(y)),default=None)
def price(g):
    if g is None: return 0
    return next((p for p,e in zip(PRICES,ERR) if e is not None and 2*e<g),None)
def numeric():
    results={}
    for full in (False,True):
        counts=Counter(); rows=[]
        for n,K,a,b,h in product(range(6),range(1,8),(0,1,None),(0,1,None),(0,1,None)):
            ws=[W(k,x,y,z,0) for k,x,y,z in product([k for k in range(3) if K>>k&1],
                (0,1) if a is None else (a,), (0,1) if b is None else (b,), (0,1) if h is None else (h,))]
            cls=[lambda w:fixture_proxy(w,full),lambda w:fixture_outcome(w,full)]
            gaps=[class_gap(ws,f,n,False) for f in cls]
            assert gaps==[class_gap(ws,f,n,True) for f in cls]
            p,t=map(price,gaps)
            label=('both_unidentifiable' if p is None and t is None else
                   'proxy_unidentifiable_only' if p is None else
                   'actual_unidentifiable_only' if t is None else
                   'actual_cheaper' if t<p else 'actual_dearer' if t>p else 'same')
            counts[label]+=1
            if n==5 and K in (3,5,7) and (a,b,h) in ((1,1,1),(None,1,1),(1,None,1),(1,1,None)):
                rows.append(dict(K=K,a=a,b=b,h=h,proxy_price=p,actual_price=t,category=label))
        results['full' if full else 'permission']={'counts':dict(counts),'examples':rows}
    return results

# The same channels, prices and world support for all four methods.
# Robust certified code channel; when unavailable, cannot use it.
TESTS={'nominal':2,'guard':2,'met':2,'alt':2,'bundle':5,
       'code_wide':2,'code_mid':4,'code_fine':7,'code_exact':12,
       'audit_detail':3,'nuisance':1,'full_evidence':14}
SENSORS={'code_wide':1,'code_mid':2,'code_fine':3,'code_exact':4}
def read(w,test):
    return {'nominal':w.k==0,'guard':w.h,'met':w.b,'alt':w.a,
            'bundle':(w.a,w.b,w.h),'audit_detail':(w.k==0,w.z),'nuisance':w.z,
            'full_evidence':(w.k,w.a,w.b,w.h)}.get(test,w.k)
HOLD_PRICE=15
def base(label):
    return {'ACCEPT':1,'NORMAL':1,'ALTERNATIVE':1,'BLOCK':5,'PROTECTED':8,'HOLD':HOLD_PRICE}[label]
def terminal_labels(rows,full,mode):
    t={fixture_outcome(w,full) for w in rows}; p={fixture_proxy(w,full) for w in rows}
    if mode=='legacy': return sorted(p) if len(p)==1 else []
    if len(t)!=1: return []
    if mode=='guarded' and t!=p: return []
    if mode=='joint' and len(p)!=1: return []
    return sorted(t)
def parts(rows,test,n,oracle):
    if test in SENSORS and not qualifies([w.k for w in rows],n,SENSORS[test],oracle): return []
    vals=defaultdict(list)
    for i in rows: vals[read(i,test)].append(i)
    return list(map(tuple,vals.values())) if len(vals)>1 else []
class DP:
    def __init__(self,ws,n,full,mode):
        self.ws=ws;self.n=n;self.full=full;self.mode=mode
    @lru_cache(None)
    def frontier(self,rows):
        mass=sum(w.weight for w in rows)
        cand={mass:(mass*base('HOLD'),('HOLD',))}
        def add(h,c,node):
            if h not in cand or c<cand[h][0]: cand[h]=(c,node)
        for t in terminal_labels(rows,self.full,self.mode): add(0,mass*base(t),(t,))
        for test,p in TESTS.items():
            groups=parts(rows,test,self.n,False)
            if not groups: continue
            merged={0:(p*mass,())}
            for g in groups:
                next_={}
                for i,(a,path) in merged.items():
                    for j,(b,_) in self.frontier(g).items():
                        if i+j not in next_ or a+b<next_[i+j][0]:
                            next_[i+j]=(a+b,path+((g,j),))
                merged=next_
            for h,(c,path) in merged.items(): add(h,c,(test,path))
        best={}; cost=float('inf')
        for h,(c,node) in sorted(cand.items()):
            if c<cost: best[h]=(c,node);cost=c
        return best
    def replay(self,rows,h):
        c,choice=self.frontier(rows)[h]
        if len(choice)==1:
            lab=choice[0]
            assert lab=='HOLD' or lab in terminal_labels(rows,self.full,self.mode)
            return [(w,lab,0) for w in rows]
        test,children=choice
        cert_groups=parts(rows,test,self.n,True)
        assert {frozenset(g) for g in cert_groups}=={frozenset(g) for g,_ in children}
        return [(w,lab,obs+TESTS[test]) for g,j in children for w,lab,obs in self.replay(g,j)]

# Independent model: exhaustive reachable masks and one binary action per
# state. Conservation: exactly one selected action at each reached state;
# a selected test reaches all its observation partitions. No DP recurrence.
def oracle_model(ws,n,full,mode,bound):
    masks=[(1<<len(ws))-1]; seen=set(masks); acts=[]
    def rows(m): return [(i,w) for i,w in enumerate(ws) if m>>i&1]
    for m in masks:
        rr=rows(m); mass=sum(w.weight for i,w in rr)
        t={fixture_outcome(w,full) for i,w in rr}; p={fixture_proxy(w,full) for i,w in rr}
        acts.append((m,(),mass*base('HOLD'),mass))
        target=p if mode=='legacy' else t
        allow=(len(target)==1 and (mode!='guarded' or t==p)
              and (mode!='joint' or len(p)==1))
        if allow: acts.append((m,(),mass*base(next(iter(target))),0))
        for name,fee in TESTS.items():
            if name in SENSORS:
                ks=sorted({w.k for i,w in rr})
                if any(2*ERR[SENSORS[name]]>=distance(n,k,l,True) for k,l in combinations(ks,2)): continue
            d=defaultdict(int)
            for i,w in rr: d[read(w,name)]|=1<<i
            if len(d)==1: continue
            children=tuple(d.values()); acts.append((m,children,mass*fee,0))
            for child in children:
                if child not in seen: masks.append(child); seen.add(child)
    index={m:i for i,m in enumerate(masks)}; r=[];c=[];v=[]
    for j,(m,ch,cost,hold) in enumerate(acts):
        r.append(index[m]);c.append(j);v.append(1)
        for child in ch: r.append(index[child]);c.append(j);v.append(-1)
        if hold: r.append(len(masks));c.append(j);v.append(hold)
    A=coo_matrix((v,(r,c)),shape=(len(masks)+1,len(acts))).tocsc()
    low=[1]+[0]*(len(masks)-1)+[-np.inf]
    high=[1]+[0]*(len(masks)-1)+[bound]
    opt=milp(np.array([a[2] for a in acts]),integrality=np.ones(len(acts)),
             bounds=Bounds(0,1),constraints=LinearConstraint(A,low,high),
             options={'mip_rel_gap':0,'time_limit':60})
    if opt.status==2: return None
    assert opt.status==0,(opt.status,opt.message,len(masks),len(acts))
    assert abs(opt.fun-round(opt.fun))<1e-5
    return int(round(opt.fun))

def assess(replay,full):
    met=Counter()
    for w,lab,obs in replay:
        actual=fixture_outcome(w,full); weight=w.weight
        met['mass']+=weight; met['observation_cost']+=weight*obs
        met['action_cost']+=weight*base(lab)
        if lab=='HOLD': met['hold']+=weight
        elif lab==actual: met['correct']+=weight
        else:
            met['false']+=weight
            if permit(lab) and not permit(actual): met['false_approval']+=weight;met['mismatch_penalty']+=15*weight
            elif permit(actual) and not permit(lab): met['false_failure']+=weight;met['mismatch_penalty']+=7*weight
            else: met['wrong_status']+=weight;met['mismatch_penalty']+=2*weight
        if not w.h:
            assert lab in ('PROTECTED','HOLD')
    met['total_cost']=met['observation_cost']+met['action_cost']+met['mismatch_penalty']
    for k in ('hold','correct','false','false_approval','false_failure','wrong_status','mismatch_penalty'): met[k]+=0
    assert met['hold']+met['correct']+met['false']==met['mass']
    return dict(met)
def worlds(rows):
    return tuple(W(*r) for r in rows)
def scenario_list():
    # Controlled deterministic stress cases including no-benefit and adverse cases.
    yield 'authorized_alternative',worlds([(0,1,1,1,0,1),(1,1,1,1,1,1)])
    yield 'only_nominal',worlds([(0,0,1,1,0,1),(0,1,1,1,1,1)])
    yield 'missing_goal',worlds([(0,1,1,1,0,1),(0,1,0,1,1,1)])
    yield 'block_equivalent',worlds([(1,0,1,1,0,1),(2,1,1,1,1,1)])
    yield 'hard_guard',worlds([(0,1,1,0,0,1),(1,1,1,1,0,1),(0,1,1,1,1,1)])
    yield 'unapproved_alternative',worlds([(1,0,1,1,0,2),(1,1,1,1,0,2)])
    yield 'nominal_vs_alternative_status',worlds([(0,1,1,1,0,1),(1,1,1,1,0,1),(2,1,1,1,0,1)])
    yield 'mixed_controls',worlds([(k,a,b,h,(k+b)%2,1) for k,a,b,h in product(range(3),range(2),range(2),range(2))])
    r=random.Random(20261223)
    population=list(product(range(3),range(2),range(2),range(2),range(2)))
    for i in range(12):
        picked=r.sample(population,6+i%5)
        yield 'seeded_%02d'%i,worlds([(*x,r.randrange(1,4)) for x in picked])

def proxy_ceiling(ws,full):
    d=defaultdict(Counter)
    for w in ws: d[fixture_proxy(w,full)][fixture_outcome(w,full)]+=w.weight
    return dict(best_error=sum(sum(c.values())-max(c.values()) for c in d.values()),
                max_sound_coverage=sum(sum(c.values()) for c in d.values() if len(c)==1))
def run_case(name,ws,n,full,verify=True):
    res={}; optima={}; validations=0
    for mode in ('legacy','guarded','joint','semantic'):
        dp=DP(ws,n,full,mode); frontier=dp.frontier(ws); h=min(frontier)
        optima[mode]=(dp,frontier)
        replay=dp.replay(ws,h); metrics=assess(replay,full)
        assert metrics['hold']==h
        assert frontier[h][0]==metrics['observation_cost']+metrics['action_cost']
        if mode!='legacy': assert metrics['false']==0
        # Lexicographic maximum report coverage, then cost.
        res[mode]={'max_coverage':metrics,'frontier':[[a,b[0]] for a,b in frontier.items()]}
        if verify:
            assert oracle_model(ws,n,full,mode,h)==frontier[h][0]; validations+=1
            if h>0:
                assert oracle_model(ws,n,full,mode,h-1) is None;validations+=1
    # Verify same quality floor against exact (not greedy) strong references.
    comparisons={}
    nd,nf=optima['semantic']
    for mode in ('guarded','joint'):
        od,of=optima[mode]; bound=min(of)
        h,c=min(((a,v[0]) for a,v in nf.items() if a<=bound),key=lambda x:(x[1],x[0]))
        oldcost=of[bound][0]
        assert c<=oldcost
        if verify:
            assert oracle_model(ws,n,full,'semantic',bound)==c;validations+=1
        old=res[mode]['max_coverage']; new=res['semantic']['max_coverage']; mass=old['mass']
        saving=old['total_cost']-new['total_cost']
        comparisons[mode]=dict(same_floor_saving=oldcost-c,same_floor_hold=h,
            max_coverage_saving=saving,correct_gain=new['correct']-old['correct'],
            strict_both=new['correct']>old['correct'] and saving>0,
            strict_both_after_overhead_1=new['correct']>old['correct'] and saving>mass,
            overhead_break_even_per_world=str(F(saving,mass)))
    # Both use the very same actual signature and full channel capabilities:
    # independent generic MILP is the same optimum (not exclusive advantage).
    return dict(name=name,horizon=n,full=full,proxy_only_oracle=proxy_ceiling(ws,full),
                methods=res,comparisons=comparisons,milp_checks=validations,
                support=[[w.k,w.a,w.b,w.h,w.z,w.weight] for w in ws])
def portfolio():
    # Ex ante qualified design portfolios; all designs accessible to all methods.
    # Service requirement is hard and external, not chosen after observations.
    output=[]
    for full,premium,altcost,overhead,include_decoy in product((False,True),(4,9,15),(2,7),(0,2,8),(False,True)):
        designs={'nominal':(premium,worlds([(0,1,1,1,0,1),(0,0,1,1,1,1)])),
                 'alternative':(altcost,worlds([(1,1,1,1,0,1),(0,1,1,1,1,1)])),
                 'nominal_without_goal':(1,worlds([(0,1,0,1,0,1),(0,1,1,1,1,1)])),
                 'hard_violation':(0,worlds([(0,1,1,0,0,1),(0,1,1,1,1,1)]))}
        if not include_decoy: del designs['nominal_without_goal']
        rows=[]
        for mode in ('legacy','semantic'):
            candidates=[]
            for name,(build,ws) in designs.items():
                g=fixture_proxy if mode=='legacy' else fixture_outcome
                if not all(permit(g(w,full)) for w in ws): continue
                dp=DP(ws,5,full,mode); f=dp.frontier(ws)
                if 0 not in f: continue
                mass=sum(w.weight for w in ws)
                model_cost=build*mass+f[0][0]+(overhead*mass if mode=='semantic' else 0)
                actual=assess(dp.replay(ws,0),full)
                actual_feasible=all(permit(fixture_outcome(w,full)) for w in ws) and not actual['false']
                actual_cost=actual['total_cost']+build*mass+(overhead*mass if mode=='semantic' else 0)
                candidates.append((model_cost,name,actual_feasible,actual_cost))
            best=min(candidates)
            rows.append(dict(mode=mode,choice=best[1],model_cost=best[0],actual_feasible=best[2],actual_cost=best[3]))
        # Separately compare cheapest correctly certified nominal-only versus
        # actual + lawful alternative, isolating design-space expansion.
        nominal_build,nominal_ws=designs['nominal']; nominal=nominal_build*2+DP(nominal_ws,5,full,'semantic').frontier(nominal_ws)[0][0]
        alt_build,alt_ws=designs['alternative']; alternative=alt_build*2+DP(alt_ws,5,full,'semantic').frontier(alt_ws)[0][0]
        output.append(dict(full=full,include_decoy=include_decoy,nominal_build=premium,alternative_build=altcost,overhead=overhead,
              rows=rows,qualified_nominal_cost=nominal,qualified_alternative_cost=alternative,
              qualified_net_saving=nominal-min(nominal,alternative)-2*overhead))
    return output

def sensitivity():
    global HOLD_PRICE
    rows=[];checks=0
    try:
        for fee in (2,5,8,12,15,25):
            HOLD_PRICE=fee
            for full in (False,True):
                data=[]
                for j,(name,ws) in enumerate(scenario_list()):
                    case=run_case(name,ws,5,full,verify=j in (0,2,7))
                    checks+=case['milp_checks']
                    data.append(case)
                for overhead in (0,1,3,8):
                    counts=Counter()
                    for case in data:
                        comp=case['comparisons']['guarded']
                        mass=case['methods']['semantic']['max_coverage']['mass']
                        net=comp['max_coverage_saving']-overhead*mass
                        gain=comp['correct_gain']
                        counts['strict_both']+=gain>0 and net>0
                        counts['higher_quality_higher_cost']+=gain>0 and net<0
                        counts['higher_quality_equal_cost']+=gain>0 and net==0
                        counts['equal_quality_lower_cost']+=gain==0 and net>0
                        counts['equal_quality_equal_cost']+=gain==0 and net==0
                        counts['equal_quality_higher_cost']+=gain==0 and net<0
                    assert sum(counts.values())==len(data)
                    rows.append(dict(hold_fee=fee,full=full,overhead=overhead,cases=len(data),counts=dict(counts)))
    finally:
        HOLD_PRICE=15
    return dict(milp_checks=checks,rows=rows)

def run():
    num=numeric(); cases=[]
    for j,(name,ws) in enumerate(scenario_list()):
        for full in (False,True):
            cases.append(run_case(name,ws,5,full))
        print('verified',name,file=sys.stderr)
    summary={}
    for full in (False,True):
        subset=[c for c in cases if c['full']==full]; agg={}
        for mode in ('legacy','guarded','joint','semantic'):
            agg[mode]={k:sum(c['methods'][mode]['max_coverage'][k] for c in subset)
                       for k in subset[0]['methods'][mode]['max_coverage']}
        compare={}
        for mode in ('guarded','joint'):
            vals=[c['comparisons'][mode] for c in subset]
            compare[mode]=dict(strict_both=sum(x['strict_both'] for x in vals),
               strict_both_after_overhead_1=sum(x['strict_both_after_overhead_1'] for x in vals),
               same_floor_strict_saving=sum(x['same_floor_saving']>0 for x in vals),
               same_floor_equal=sum(x['same_floor_saving']==0 for x in vals),
               max_coverage_high_cost=sum(x['max_coverage_saving']<0 for x in vals))
        summary['full' if full else 'permission']=dict(cases=len(subset),aggregate=agg,comparisons=compare,
            proxy_only_irreducible_cases=sum(c['proxy_only_oracle']['best_error']>0 for c in subset))
    port=portfolio()
    result=dict(numeric=num,summary=summary,cases=cases,milp_checks=sum(c['milp_checks'] for c in cases),
                sensitivity=sensitivity(),portfolio=port,portfolio_summary=dict(cases=len(port),
                  strict_qualified_net_saving=sum(p['qualified_net_saving']>0 for p in port),
                  equal=sum(p['qualified_net_saving']==0 for p in port),
                  adverse=sum(p['qualified_net_saving']<0 for p in port),
                  legacy_infeasible=sum(not p['rows'][0]['actual_feasible'] for p in port)))
    return result


# Integration fixture: externally declared, immutable event/goal schedule.
# This joins the fixed business signatures above with current proof
# qualification, inventory cost, lifecycle revocation and duty continuity.
# It is not an objective builder, scope recommender, or goal optimizer.
CROSS_WORLDS = (
    W(0,1,1,1,0),  # normal, permitted
    W(1,1,1,1,1),  # alternative, permitted
    W(0,1,1,0,0),  # protection violation
    W(1,0,1,1,0),  # unapproved alternative
)
CROSS_IDS = tuple(range(len(CROSS_WORLDS)))
CROSS_PRED = {
    'permit': (True,True,False,False),
    'safe':   (True,True,False,True),
    'normal': (True,False,False,False),
}
# These are input declarations, not outputs or candidates of a solver.
CROSS_GOALS = {'g1': ('permit','safe'), 'g2': ('permit','safe','normal')}
CROSS_MANDATORY = ('permit','safe')
CROSS_PROBES = {'none':0,'nominal':2,'full_evidence':10}
CROSS_PRICE = dict(p_create=5,p_qualify=1,n_create=6,n_qualify=1,
                   p_hold=1,n_hold=1,ledger=1,stop=1)
CROSS_MODES = {'fresh':(False,False),'positive':(True,False),
               'negative':(False,True),'integrated':(True,True)}

@dataclass(frozen=True)
class Epoch:
    event:str
    goal:str
    source:int
    domain:tuple|None        # None means no current positive certificate
    model:int=0
    recipient:int=0
    opened:tuple=()
    discharged:tuple=()
    certified:tuple=()       # supplied by independent authority
    cap:int=20

CROSS_EVENTS = (
    Epoch('initial','g1',0,(0,1),opened=(10,)),
    Epoch('repeat','g1',0,(0,1)),
    Epoch('repeat_again','g1',0,(0,1),opened=(11,)),
    Epoch('evidence_withdrawn','g1',1,None),
    Epoch('new_source_requalified','g1',1,(0,1)),
    Epoch('external_detail_requirement','g2',1,(0,1),
          discharged=(10,),certified=(10,)),
    Epoch('contradiction','g2',2,()),  # explicit stop, not a successful service
)

def cross_ledger(events):
    # The input event schedule is trusted as owner-authorized. This validator
    # does not infer authorization from any observation or policy decision.
    pending=set(); rows=[]
    for e in events:
        assert e.goal in CROSS_GOALS
        assert set(CROSS_MANDATORY)<=set(CROSS_GOALS[e.goal])
        assert e.domain is None or (len(set(e.domain))==len(e.domain)
                                    and set(e.domain)<=set(CROSS_IDS))
        assert set(e.discharged)<=set(e.certified)
        pending.update(e.opened); pending.difference_update(e.discharged)
        rows.append(tuple(sorted(pending)))
    return tuple(rows)

def cross_cells(domain,probe):
    cells=defaultdict(list)
    for i in domain:
        value=() if probe=='none' else read(CROSS_WORLDS[i],probe)
        cells[value].append(i)
    return tuple(tuple(v) for v in cells.values())

def cross_vector(i,goal):
    return tuple(CROSS_PRED[p][i] for p in CROSS_GOALS[goal])

def cross_suff(domain,probe,goal):
    # Primary check uses equality of complete supplied predicate signatures.
    return bool(domain) and all(len({cross_vector(i,goal) for i in c})==1
                                for c in cross_cells(domain,probe))

def cross_four(domain,predicate):
    """Epistemic verdict for a fixed Boolean predicate over current support."""
    vals={CROSS_PRED[predicate][i] for i in domain}
    if not vals: return 'INCONSISTENT'
    if vals=={True}: return 'PASS'
    if vals=={False}: return 'FAIL'
    return 'HOLD'

def cross_independent_suff(domain,probe,goal):
    # Independent pairwise mixed-pair search, with a separate observation
    # definition; does not call the partition builder or primary signature.
    def obs(i):
        w=CROSS_WORLDS[i]
        if probe=='none': return ()
        if probe=='nominal': return w.k==0
        assert probe=='full_evidence'
        return (w.k,w.a,w.b,w.h)
    return bool(domain) and not any(obs(i)==obs(j) and
        any(CROSS_PRED[p][i]!=CROSS_PRED[p][j] for p in CROSS_GOALS[goal])
        for i,j in combinations(domain,2))

def cross_pos(e):
    return (e.source,e.model,e.recipient,e.domain)

def cross_neg(e,probe):
    return (e.model,e.recipient,e.goal,e.domain,probe)

@dataclass(frozen=True)
class CrossAction:
    goal:str              # claim to be checked against the external event
    pending:tuple
    probe:str
    p:tuple|None
    n:tuple|None
    successor:tuple
    costs:tuple           # observation, P, N, P/N retention, ledger
    @property
    def total(self): return sum(self.costs)

def cross_primary_menu(e,old,features,price,pending):
    p0,n0=old
    if e.domain==():
        a=CrossAction(e.goal,pending,'stop',None,None,(None,None),
                      (price['stop'],0,0,0,price['ledger']))
        return (a,) if a.total<=e.cap else ()
    choices=[]
    for probe,fee in CROSS_PROBES.items():
        if cross_suff(CROSS_IDS,probe,e.goal):
            choices.append((probe,None,None))
        if e.domain is not None and cross_suff(e.domain,probe,e.goal):
            p=cross_pos(e)
            choices.append((probe,p,cross_neg(e,probe)))
            if n0 is not None:
                m,r,g,d,q=n0
                if (m,r,g,q)==(e.model,e.recipient,e.goal,probe) and set(e.domain)<=set(d) and cross_suff(d,probe,g):
                    choices.append((probe,p,n0))
    actions=set()
    for probe,p,n in choices:
        for kp,kn in product(set((None,p0,p)) if features[0] else (None,),
                             set((None,n0,n)) if features[1] else (None,)):
            pc=0 if p is None else price['p_qualify'] if p0==p else price['p_create']
            nc=0 if n is None else price['n_qualify'] if n0==n else price['n_create']
            h=price['p_hold']*(kp is not None)+price['n_hold']*(kn is not None)
            a=CrossAction(e.goal,pending,probe,p,n,(kp,kn),
                          (CROSS_PROBES[probe],pc,nc,h,price['ledger']))
            if a.total<=e.cap:actions.add(a)
    return tuple(sorted(actions,key=repr))

def cross_audit(e,old,features,price,pending,a):
    """Independent transition validation; raises on stale/mismatched claims."""
    if (a.goal,a.pending)!=(e.goal,pending): raise ValueError('external contract/ledger mismatch')
    if a.total>e.cap: raise ValueError('period budget')
    p0,n0=old;kp,kn=a.successor
    if e.domain==():
        if (a.probe,a.p,a.n,a.successor,a.costs)!=('stop',None,None,(None,None),
               (price['stop'],0,0,0,price['ledger'])):raise ValueError('contradictory support')
        return dict(status='INCONSISTENT',epistemic={p:'INCONSISTENT' for p in CROSS_GOALS[e.goal]},
                    safe_stop=True,branch_reports=[],cost=a.total)
    if a.probe not in CROSS_PROBES:raise ValueError('undeclared action')
    if a.p is None:
        if a.n is not None:raise ValueError('negative asset without positive qualification')
        support=CROSS_IDS
    else:
        if e.domain is None or a.p!=(e.source,e.model,e.recipient,e.domain) or a.n is None:
            raise ValueError('stale or missing positive qualification')
        m,r,g,d,q=a.n
        if (m,r,g,q)!=(e.model,e.recipient,e.goal,a.probe) or not set(e.domain)<=set(d):
            raise ValueError('stale or inapplicable negative qualification')
        if not cross_independent_suff(d,q,g):raise ValueError('invalid negative certificate')
        support=e.domain
    if not cross_independent_suff(support,a.probe,e.goal):raise ValueError('insufficient evidence')
    if ((kp is not None and (not features[0] or kp not in (p0,a.p))) or
        (kn is not None and (not features[1] or kn not in (n0,a.n)))):
        raise ValueError('invented or disallowed stock')
    # Recompute individual prices independently from the menu construction.
    pc=(price['p_qualify'] if p0==a.p else price['p_create']) if a.p is not None else 0
    nc=(price['n_qualify'] if n0==a.n else price['n_create']) if a.n is not None else 0
    costs=(CROSS_PROBES[a.probe],pc,nc,(price['p_hold'] if kp else 0)+(price['n_hold'] if kn else 0),price['ledger'])
    if a.costs!=costs:raise ValueError('price mismatch')
    # Observe each possible branch and check every required predicate.
    # Epistemic labels are separate from the business classes, which may be
    # intentionally indistinguishable when the fixed contract lacks detail.
    branch=[]
    for cell in cross_cells(support,a.probe):
        observed={p:cross_four(cell,p) for p in CROSS_GOALS[e.goal]}
        if any(v not in ('PASS','FAIL') for v in observed.values()):
            raise ValueError('unresolved required distinction')
        for i in cell:
            assert all((v=='PASS')==CROSS_PRED[p][i] for p,v in observed.items())
        branch.append(dict(worlds=cell,epistemic=observed,
                           business_classes=sorted({fixture_outcome(CROSS_WORLDS[i],True) for i in cell})))
    # Before acquisition the honest verdict is computed on the unqualified
    # support. No current evidence may be assumed to be a prior certificate.
    return dict(status='CERTIFIED',epistemic={p:cross_four(CROSS_IDS,p) for p in CROSS_GOALS[e.goal]},
                safe_stop=False,branch_reports=branch,cost=a.total)

def cross_dp(events,features,price):
    rows=cross_ledger(events)
    @lru_cache(None)
    def solve(t,z):
        if t==len(events):return (0,())
        cand=[]
        for a in cross_primary_menu(events[t],z,features,price,rows[t]):
            rest=solve(t+1,a.successor)
            if rest is not None:cand.append((a.total+rest[0],(a,)+rest[1]))
        return min(cand,key=lambda v:(v[0],repr(v[1]))) if cand else None
    return solve(0,(None,None))

def cross_independent_menu(e,old,features,price,pending):
    # Independently enumerate raw action/stock options. Pairwise adequacy
    # and the independent validator screen complete actions, so no DP
    # frontier or primary menu is used by the network optimization below.
    if e.domain==():
        a=CrossAction(e.goal,pending,'stop',None,None,(None,None),
                      (price['stop'],0,0,0,price['ledger']))
        return [a] if a.total<=e.cap else []
    p0,n0=old;actions=set()
    for probe in CROSS_PROBES:
        proofs=[(None,None)]
        if e.domain is not None:
            p=(e.source,e.model,e.recipient,e.domain)
            proofs += [(p,(e.model,e.recipient,e.goal,e.domain,probe))]
            if n0 is not None:proofs.append((p,n0))
        for p,n in proofs:
            stores=[(kp,kn) for kp in (None,p0,p) for kn in (None,n0,n)
                    if (features[0] or kp is None) and (features[1] or kn is None)]
            for kp,kn in stores:
                fees=(CROSS_PROBES[probe],
                      (price['p_qualify'] if p==p0 else price['p_create']) if p is not None else 0,
                      (price['n_qualify'] if n==n0 else price['n_create']) if n is not None else 0,
                      price['p_hold']*(kp is not None)+price['n_hold']*(kn is not None),
                      price['ledger'])
                a=CrossAction(e.goal,pending,probe,p,n,(kp,kn),fees)
                try:cross_audit(e,old,features,price,pending,a)
                except ValueError:continue
                actions.add(a)
    return sorted(actions,key=repr)

def cross_milp(events,features,price):
    # Independent binary flow over time-indexed state/stock nodes.
    rows=cross_ledger(events); layers=[{(None,None)}]; arcs=[]
    for t,e in enumerate(events):
        nxt=set()
        for z in sorted(layers[-1],key=repr):
            for a in cross_independent_menu(e,z,features,price,rows[t]):
                arcs.append(((t,z),(t+1,a.successor),a.total));nxt.add(a.successor)
        layers.append(nxt)
    if not layers[-1]:return None,len(arcs)
    vertices=[(t,z) for t,layer in enumerate(layers[:-1]) for z in sorted(layer,key=repr)]
    idx={v:i for i,v in enumerate(vertices)}; rr=[];cc=[];vv=[]
    for j,(src,dst,_) in enumerate(arcs):
        rr.append(idx[src]);cc.append(j);vv.append(1)
        if dst in idx:rr.append(idx[dst]);cc.append(j);vv.append(-1)
    mat=coo_matrix((vv,(rr,cc)),shape=(len(vertices),len(arcs))).tocsc()
    b=np.zeros(len(vertices));b[0]=1
    opt=milp(np.array([a[2] for a in arcs]),integrality=np.ones(len(arcs)),
             bounds=Bounds(0,1),constraints=LinearConstraint(mat,b,b),
             options={'mip_rel_gap':0,'time_limit':60})
    if opt.status==2:return None,len(arcs)
    assert opt.status==0 and abs(opt.fun-round(opt.fun))<1e-5,(opt.status,opt.message)
    return int(round(opt.fun)),len(arcs)

def cross_fixture():
    from dataclasses import asdict,replace
    # Business outcomes and four-value predicates are connected but separate.
    for i,w in enumerate(CROSS_WORLDS):
        status=fixture_outcome(w,True)
        assert CROSS_PRED['permit'][i]==permit(status)
        assert CROSS_PRED['safe'][i]==(status!='PROTECTED')
        assert CROSS_PRED['normal'][i]==(status=='NORMAL')
    events=CROSS_EVENTS;rows=cross_ledger(events)
    out={};checks=0
    for name,mode in CROSS_MODES.items():
        cost,plan=cross_dp(events,mode,CROSS_PRICE)
        independent,arcs=cross_milp(events,mode,CROSS_PRICE)
        assert cost==independent
        checks+=1;state=(None,None);trace=[]
        for e,pending,a in zip(events,rows,plan):
            rec=cross_audit(e,state,mode,CROSS_PRICE,pending,a)
            trace.append(dict(action=asdict(a),validation=rec));state=a.successor
        assert sum(t['validation']['cost'] for t in trace)==cost
        assert sum(t['validation']['status']=='CERTIFIED' for t in trace)==6
        assert trace[-1]['validation']['status']=='INCONSISTENT'
        out[name]=dict(total=cost,milp_total=independent,independent_arcs=arcs,trace=trace)
    assert out['integrated']['total']<=min(v['total'] for v in out.values())
    # Requalifying stale positive and freshly checking the negative proof are
    # separate; external detail expands the necessary observation.
    gmode=CROSS_MODES['integrated']
    cost,plan=cross_dp(events,gmode,CROSS_PRICE)
    assert plan[3].p is None and plan[3].n is None
    assert plan[5].goal=='g2' and plan[5].probe!='none'
    assert rows[-1]==(11,)
    assert {k:cross_four(CROSS_IDS,k) for k in CROSS_MANDATORY}=={'permit':'HOLD','safe':'HOLD'}
    # Same capabilities, expensive retention: no unconditional saving claim.
    adverse={**CROSS_PRICE,'p_hold':10,'n_hold':10}
    adverse_values={}
    for name,mode in CROSS_MODES.items():
        x=cross_dp(events,mode,adverse);y,_=cross_milp(events,mode,adverse)
        assert (None if x is None else x[0])==y
        checks+=1;adverse_values[name]=y
    # A tight cap during withdrawal makes all complete policies infeasible.
    tight=events[:3]+(replace(events[3],cap=5),)+events[4:]
    for mode in CROSS_MODES.values():
        assert cross_dp(tight,mode,CROSS_PRICE) is None
        assert cross_milp(tight,mode,CROSS_PRICE)[0] is None
        checks+=1
    # Mutations of policy claims or asset transitions, audited independently.
    rejects=[]
    state=(None,None)
    for a in plan[:3]:state=a.successor
    def reject(label,idx,stock,a):
        try:cross_audit(events[idx],stock,gmode,CROSS_PRICE,rows[idx],a)
        except ValueError:rejects.append(label)
        else:raise AssertionError('accepted forged transition: '+label)
    reject('policy_selects_goal',5,plan[4].successor,replace(plan[5],goal='g1'))
    reject('drops_mandatory_ledger',5,plan[4].successor,replace(plan[5],pending=()))
    reject('stale_positive_after_withdrawal',3,state,replace(plan[3],p=cross_pos(events[2]),n=cross_neg(events[2],'none')))
    reject('negative_old_goal',5,plan[4].successor,replace(plan[5],p=cross_pos(events[5]),n=cross_neg(events[4],'none')))
    reject('invented_certificate',0,(None,None),replace(plan[0],successor=(('invented',),None)))
    reject('cost_forgery',0,(None,None),replace(plan[0],costs=(0,0,0,0,0)))
    reject('accepts_contradiction',6,plan[5].successor,replace(plan[6],probe='none'))
    # External events can update rights/obligations, but policy cannot
    # fabricate a discharge: a changed event needs independent authority.
    forged=events[:5]+(replace(events[5],certified=()),)+events[6:]
    try:cross_ledger(forged)
    except AssertionError:rejects.append('uncertified_external_discharge')
    else:raise AssertionError('accepted invalid event')
    return dict(events=[asdict(e) for e in events],worlds=[asdict(w) for w in CROSS_WORLDS],
        external_goals=CROSS_GOALS,mandatory=CROSS_MANDATORY,predicate_tables=CROSS_PRED,
        cost=CROSS_PRICE,probe_cost=CROSS_PROBES,methods=out,adverse_price=adverse,
        adverse_values=adverse_values,withdrawal_tight_cap=5,
        tight_cap_all_infeasible=True,dp_milp_matches=checks,mutation_rejections=rejects,
        interpretation='Synthetic fixed schedule; all methods use the same externally supplied contracts. Contradiction stops, never counts as a certified service. Finite support, not real cost or authorization assurance.')


# Same external 7-period fixture, with a separate, fixed architecture layer.
# This only extends the observation equipment choices, never the owner goal.
ARCH={
    'lean':       (1,0,('none',)),
    'selective':  (1,1,('none','nominal')),
    'complete':   (7,3,('none','nominal','full_evidence')),
} # installation, running, supported probes; units synthetic
SWITCH=1

@dataclass(frozen=True)
class DesignAction:
    design:str|None
    assurance:CrossAction
    successor:tuple
    equipment_cost:tuple  # installation, switch, running
    @property
    def total(self):return self.assurance.total+sum(self.equipment_cost)

def design_menu(e,z,mode,price,pending):
    d0,stock=z
    for a in cross_primary_menu(e,stock,mode,price,pending):
        for d in ((d0,) if a.probe=='stop' else ARCH):
            if a.probe=='stop':
                extra=(0,0,0)
            else:
                install,run,probes=ARCH[d]
                if a.probe not in probes:continue
                extra=(install if d!=d0 else 0,SWITCH if d0 is not None and d!=d0 else 0,run)
            item=DesignAction(d,a,(d,a.successor),extra)
            if item.total<=e.cap:yield item

def design_audit(e,z,mode,price,pending,item):
    d0,stock=z;d=item.design;a=item.assurance
    rec=cross_audit(e,stock,mode,price,pending,a)
    if a.probe=='stop':
        if d!=d0:raise ValueError('cannot install at contradictory stop')
        expected=(0,0,0)
    else:
        if d not in ARCH or a.probe not in ARCH[d][2]:raise ValueError('probe not installed')
        # Independent fee calculation, including initial installation, change
        # of equipment, and ongoing use; no hidden loan/sunk-capex assumption.
        expected=(ARCH[d][0]*(d0!=d),SWITCH*(d0 is not None and d0!=d),ARCH[d][1])
    if item.equipment_cost!=expected or item.successor!=(d,a.successor):
        raise ValueError('equipment fee or stock mismatch')
    if item.total>e.cap:raise ValueError('combined period cap')
    return dict(assurance=rec,installation=expected[0],switch=expected[1],
                running=expected[2],total=item.total)

def design_reference_menu(e,z,mode,price,pending):
    # Separately enumerate the reference assurance options and every fixed
    # architecture. The independent replay validator, not the primary menu,
    # admits only actions compatible with installed sensors and exact cost.
    d0,stock=z
    for a in cross_independent_menu(e,stock,mode,price,pending):
        for d in ((d0,) if a.probe=='stop' else tuple(ARCH)):
            fees=(0,0,0) if a.probe=='stop' else (
                0 if d0==d else ARCH[d][0],
                0 if d0 is None or d0==d else SWITCH,
                ARCH[d][1])
            item=DesignAction(d,a,(d,a.successor),fees)
            try:design_audit(e,z,mode,price,pending,item)
            except ValueError:continue
            yield item

def design_dp(events,mode,price):
    ledger=cross_ledger(events)
    @lru_cache(None)
    def solve(t,z):
        if t==len(events):return (0,())
        candidates=[]
        for a in design_menu(events[t],z,mode,price,ledger[t]):
            rest=solve(t+1,a.successor)
            if rest is not None:candidates.append((a.total+rest[0],(a,)+rest[1]))
        return min(candidates,key=lambda x:(x[0],repr(x[1]))) if candidates else None
    return solve(0,(None,(None,None)))

def design_milp(events,mode,price):
    ledger=cross_ledger(events);layers=[{(None,(None,None))}];arcs=[];items=[]
    for t,e in enumerate(events):
        successors=set()
        for z in sorted(layers[-1],key=repr):
            for item in design_reference_menu(e,z,mode,price,ledger[t]):
                arcs.append(((t,z),(t+1,item.successor),item.total));items.append(item)
                successors.add(item.successor)
        layers.append(successors)
    if not layers[-1]:return None,len(arcs)
    vertices=[(t,z) for t,layer in enumerate(layers[:-1]) for z in sorted(layer,key=repr)]
    idx={v:i for i,v in enumerate(vertices)};rr=[];cc=[];vv=[]
    for j,(src,dst,_) in enumerate(arcs):
        rr.append(idx[src]);cc.append(j);vv.append(1)
        if dst in idx:rr.append(idx[dst]);cc.append(j);vv.append(-1)
    mat=coo_matrix((vv,(rr,cc)),shape=(len(vertices),len(arcs))).tocsc()
    supply=np.zeros(len(vertices));supply[0]=1
    opt=milp(np.array([a[2] for a in arcs]),integrality=np.ones(len(arcs)),
             bounds=Bounds(0,1),constraints=LinearConstraint(mat,supply,supply),
             options={'mip_rel_gap':0,'time_limit':60})
    if opt.status==2:return None,len(arcs)
    assert opt.status==0 and abs(opt.fun-round(opt.fun))<1e-5
    # Explicitly reconstruct the MILP-selected trajectory, without reusing
    # the primary DP's actions. The independent checker verifies every charge.
    selected=sorted((arcs[j],items[j]) for j,v in enumerate(opt.x) if v>0.5)
    z=(None,(None,None));audited=0
    assert len(selected)==len(events)
    for t,(arc,item) in enumerate(selected):
        assert arc[0]==(t,z)
        audited+=design_audit(events[t],z,mode,price,ledger[t],item)['total']
        z=item.successor
        assert arc[1]==(t+1,z)
    assert audited==round(opt.fun)
    return int(round(opt.fun)),len(arcs)

def design_cross_fixture():
    from dataclasses import asdict,replace
    # Lift only the baseline resource cap (equipment cost is now included).
    # All external goal, evidence, event and responsibility inputs unchanged.
    events=tuple(replace(e,cap=35) for e in CROSS_EVENTS)
    ledger=cross_ledger(events);methods={};checks=0
    for name,mode in CROSS_MODES.items():
        cost,policy=design_dp(events,mode,CROSS_PRICE)
        independent,arcs=design_milp(events,mode,CROSS_PRICE)
        assert cost==independent;checks+=1
        state=(None,(None,None));trace=[]
        for e,pending,a in zip(events,ledger,policy):
            verified=design_audit(e,state,mode,CROSS_PRICE,pending,a)
            trace.append(dict(action=asdict(a),replay=verified));state=a.successor
        assert sum(t['replay']['total'] for t in trace)==cost
        assert sum(t['replay']['assurance']['status']=='CERTIFIED' for t in trace)==6
        assert trace[-1]['replay']['assurance']['status']=='INCONSISTENT'
        methods[name]=dict(total=cost,milp_total=independent,independent_arcs=arcs,
                           equipment_path=[a.design for a in policy],milp_path_independently_replayed=True,trace=trace)
    assert methods['integrated']['total']<=min(v['total'] for v in methods.values())
    assert methods['fresh']['equipment_path']!=methods['integrated']['equipment_path']
    adverse={**CROSS_PRICE,'p_hold':10,'n_hold':10}
    adverse_values={}
    for name,mode in CROSS_MODES.items():
        opt=design_dp(events,mode,adverse);reference,_=design_milp(events,mode,adverse)
        assert (None if opt is None else opt[0])==reference
        adverse_values[name]=reference;checks+=1
    # Even a retained complete design cannot meet the required full
    # observation and running/ledger costs at this withdrawal cap.
    tight=events[:3]+(replace(events[3],cap=12),)+events[4:]
    for mode in CROSS_MODES.values():
        assert design_dp(tight,mode,CROSS_PRICE) is None
        assert design_milp(tight,mode,CROSS_PRICE)[0] is None;checks+=1
    _,policy=design_dp(events,CROSS_MODES['integrated'],CROSS_PRICE);mode=CROSS_MODES['integrated']
    state=(None,(None,None));states=[]
    for a in policy:states.append(state);state=a.successor
    rejects=[]
    def reject(label,t,a):
        try:design_audit(events[t],states[t],mode,CROSS_PRICE,ledger[t],a)
        except ValueError:rejects.append(label)
        else:raise AssertionError('accepted illegal design transition '+label)
    reject('sensor_not_installed',3,replace(policy[3],design='lean'))
    reject('fabricated_installation_cost',0,replace(policy[0],equipment_cost=(0,0,0)))
    reject('design_selects_goal',5,replace(policy[5],assurance=replace(policy[5].assurance,goal='g1')))
    return dict(events=[asdict(e) for e in events],architectures=ARCH,switch_cost=SWITCH,
        price=CROSS_PRICE,reference_fixture='integration_cross_case',methods=methods,
        adverse_price=adverse,adverse_values=adverse_values,withdrawal_tight_cap=12,
        tight_cap_all_infeasible=True,dp_milp_matches=checks,mutation_rejections=rejects,
        scope='Same fixed external event schedule and synthetic predicates; separate declared equipment and cap condition. No goal selection. All methods share the same architecture candidates, sensors and fees.')


def result_bundle(asset,lifecycle,maturity,continuity,goal,cross,design_cross):
    return {'format_version':1,'scope':'Reproducible synthetic finite mathematics; no empirical enterprise costs, no goal design. All objectives and external event schedules are fixed inputs.',
            'asset_economics':asset,'lifecycle':lifecycle,'maturity':maturity,'continuity':continuity,
            'goal_resolution':goal,'integration_cross_case':cross,'integration_design_cross_case':design_cross}

def canonical_json(value):
    return json.dumps(value,indent=2,sort_keys=True)+'\n'

def main():
    if not __debug__:raise RuntimeError('Assertions must be enabled for research verification.')
    import argparse
    from pathlib import Path
    p=argparse.ArgumentParser(description='Reproduce the supplemental fixed-goal economics experiments.')
    group=p.add_mutually_exclusive_group(required=True)
    group.add_argument('--verify',action='store_true',help='Compare freshly computed results with the recorded JSON; no writes.')
    group.add_argument('--output',type=Path,help='Write newly computed results to a distinct path for inspection.')
    args=p.parse_args()
    recorded=Path(__file__).with_name('results.json')
    if args.output is not None and args.output.resolve()==recorded.resolve():
        p.error('Refusing to overwrite the recorded results; choose a different path.')
    # Imported here so a single module remains independently testable.
    from asset_economics import run as run_asset
    from lifecycle_economics import run_lifecycle,run_maturity,run_continuity
    result=result_bundle(run_asset(),run_lifecycle(),run_maturity(),run_continuity(),run(),cross_fixture(),design_cross_fixture())
    encoded=canonical_json(result)
    if args.verify:
        if recorded.read_text()!=encoded:
            # Refuse to update golden files automatically.
            raise SystemExit('Reproduction mismatch. Inspect using --output on a separate path.')
        print('All supplemental experiments reproduced byte-for-byte.')
    else:
        args.output.write_text(encoded)
        print('Wrote new results for inspection:',args.output)

if __name__=='__main__':
    main()
