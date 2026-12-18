# Copyright © 2026 AI Assurance, Inc. All rights reserved. See NOTICE.
"""Exact synthetic lifecycle optimization. No external input, I/O trust or measured costs."""
from dataclasses import dataclass, asdict
from functools import lru_cache
from itertools import combinations, product
from fractions import Fraction as F
import argparse
import json
from pathlib import Path

W=4
ALL=(1<<W)-1
def subsets(s):
    x=s
    while x:
        yield x
        x=(x-1)&s

def points(s): return tuple(i for i in range(W) if s>>i&1)
def size(s): return s.bit_count()
def verdict(s,g):
    if not s: return 'INCONSISTENT'
    if s&g==s: return 'PASS'
    if not s&g: return 'FAIL'
    return 'HOLD'

@dataclass(frozen=True,order=True)
class Task:
    policy:int
    goal:int
    domain:int
    recipient:int
    checker:int=0
    scope:int=0
    authorized:bool=True
    source_available:bool=True

@dataclass(frozen=True,order=True)
class Asset:
    policy:int
    goal:int
    kind:str
    support:int

# Receipt is bound to independent recipient, verifier version, scope, entire immutable asset.
def receipt(task,a): return (task.recipient,task.checker,task.scope,a)

def intrinsic(a):
    v=verdict(a.support,a.goal)
    return v==a.kind and (v!='HOLD' or size(a.support)==2)

def applicable(t,a):
    if (a.policy,a.goal)!=(t.policy,t.goal) or not intrinsic(a):
        return False
    if a.kind=='HOLD': return a.support&t.domain==a.support
    return t.domain&a.support==t.domain and (bool(t.domain) or a.kind=='INCONSISTENT')

def options(t):
    v=verdict(t.domain,t.goal)
    if v=='INCONSISTENT': return (Asset(t.policy,t.goal,v,0),)
    if v=='HOLD':
        return tuple(Asset(t.policy,t.goal,v,(1<<i)|(1<<j))
                     for i in points(t.domain&t.goal) for j in points(t.domain&~t.goal))
    envelope=t.goal if v=='PASS' else ALL^t.goal
    return tuple(Asset(t.policy,t.goal,v,s) for s in subsets(envelope) if s&t.domain==t.domain)

@dataclass(frozen=True)
class Costs:
    build:int=6
    build_point:int=2
    qualify:int=5
    qualify_point:int=2
    transfer:int=1
    current:int=2
    reuse_guard:int=1
    # Independent verification is an actual distinct charge, not producer trust.
    search:int=0

# Producer registry is a set of result assets; exact request keys record assets built
# specifically for an identical domain. The comparison allows exact-context memoization.
EMPTY=(frozenset(),frozenset(),frozenset())
def context(t): return (t.policy,t.goal,t.domain)
def actions(t,st,c,mode):
    assets,qualified,exact=st
    if not t.source_available:
        return ()
    out=[]
    for a in options(t):
        assert applicable(t,a) and verdict(t.domain,t.goal)==a.kind
        key=receipt(t,a)
        q=0 if key in qualified else c.qualify+c.qualify_point*size(a.support)
        fresh=c.build+c.build_point*size(a.support)
        exact_key=(context(t),a)
        # Restricted strong memo baseline: canonical domain certificate, any HOLD pair.
        canonical=(a.kind in ('HOLD','INCONSISTENT') or a.support==t.domain)
        if mode!='exact' or canonical:
            # Rebuilding remains available even if the asset already exists.
            ns=(assets|{a},qualified|{key},exact|{exact_key})
            # Deliberate rebuild counts fresh qualification even if same content
            # only when forced fresh (isolates no-cache baseline).
            build_q=(c.qualify+c.qualify_point*size(a.support)) if mode=='fresh' else q
            out.append((fresh+build_q+c.transfer+c.current,'build',a,ns))
        if mode!='fresh' and a in assets and (mode!='exact' or exact_key in exact):
            ns=(assets,qualified|{key},exact)
            out.append((q+c.transfer+c.current+c.reuse_guard+c.search,'reuse',a,ns))
    return tuple(out)

def solve(tasks,c=Costs(),mode='full',initial=EMPTY,greedy=False):
    tasks=tuple(tasks)
    @lru_cache(None)
    def opt(i,st):
        if i==len(tasks): return (0,())
        t=tasks[i]
        branches=actions(t,st,c,mode)
        if greedy and branches:
            branches=(min(branches,key=lambda x:(x[0],x[1],x[2])),)
        choices=[]
        for step,act,a,ns in branches:
            tail=opt(i+1,ns)
            if tail is not None:
                choices.append((step+tail[0],((step,act,a,receipt(t,a) in st[1],
                                               t.authorized and a.kind=='PASS'),)+tail[1]))
        if not choices: return None
        return min(choices,key=lambda x:(x[0],repr(x[1])))
    res=opt(0,initial)
    return res,opt.cache_info().currsize

# Independent reference: list/set semantic brute enumeration; different representation;
# explicitly checks all 16 possible support sets instead of constructing options.
def oracle(tasks,c=Costs(),mode='full'):
    def go(i,issued,qual,ex):
        if i==len(tasks): return 0
        t=tasks[i]
        if not t.source_available: return None
        d=set(points(t.domain)); g=set(points(t.goal)); vals=[]
        for mask in range(ALL+1):
            s=set(points(mask))
            for k in ['PASS','FAIL','HOLD','INCONSISTENT']:
                valid= (k=='PASS' and bool(s) and s<=g and bool(d) and d<=s or
                    k=='FAIL' and bool(s) and not(s&g) and bool(d) and d<=s or
                    k=='HOLD' and len(s)==2 and bool(s&g) and bool(s-g) and s<=d or
                    k=='INCONSISTENT' and not s and not d)
                if not valid: continue
                a=(t.policy,t.goal,k,mask)
                r=(t.recipient,t.checker,t.scope,a)
                e=((t.policy,t.goal,t.domain),a)
                q=0 if r in qual else c.qualify+c.qualify_point*len(s)
                if (mode!='exact' or (k in ('HOLD','INCONSISTENT') or s==d))  :
                    cq=c.qualify+c.qualify_point*len(s) if mode=='fresh' else q
                    z=go(i+1,issued|{a},qual|{r},ex|{e})
                    if z is not None: vals.append(c.build+c.build_point*len(s)+cq+c.transfer+c.current+z)
                if mode!='fresh' and a in issued and (mode!='exact' or e in ex):
                    z=go(i+1,issued,qual|{r},ex)
                    if z is not None: vals.append(q+c.transfer+c.current+c.reuse_guard+c.search+z)
        return min(vals,default=None)
    return go(0,set(),set(),set())

def summarize(res):
    if res is None:return None
    cost,trace=res
    return {'cost':cost,'trace':[{'cost':x,'action':act,'asset':asdict(a),
            'recipient_qualified_already':q,'execution_eligible':e} for x,act,a,q,e in trace]}

def finite_experiment():
    t=lambda d,r=0,v=0,k=0,s=0,auth=True:Task(v,3,d,r,k,s,auth)
    scenarios={
        'same_context_same_receiver':[t(1)]*4,
        'vary_context_same_receiver':[t(1),t(2),t(3),t(1)],
        'different_receivers':[t(1,0),t(2,1),t(3,2),t(1,3)],
        'repeat_receivers':[t(1,0),t(2,1),t(3,0),t(1,1)],
        'checker_change':[t(1),t(2),t(3,k=1),t(1,k=1)],
        'scope_change':[t(1),t(2),t(3,s=1),t(1,s=1)],
        'policy_change':[t(1),t(2,v=1),t(3,v=2),t(1,v=3)],
        'hold_witness_loss':[t(5),t(10),t(15),t(5)],
        'withdrawal':[t(1),t(5),t(1),t(0),t(1,auth=False)],
        'not_available':[t(1),Task(0,3,1,0,source_available=False)],
    }
    results={}
    for name,seq in scenarios.items():
        results[name]={}
        for mode in ('fresh','exact','full'):
            val,states=solve(seq,mode=mode)
            ov=oracle(seq,mode=mode)
            assert (val[0] if val else None)==ov
            results[name][mode]=summarize(val)
            if val: results[name][mode]['dp_states']=states
        val,_=solve(seq,greedy=True)
        results[name]['greedy']=summarize(val)
        if val:
            costs={m: results[name][m]['cost'] for m in ('fresh','exact','full','greedy')}
            assert costs['full']<=min(costs['exact'],costs['greedy'],costs['fresh'])
    # Enumerate small schedule family, cross-check two independently written implementations.
    universe=[t(1),t(2),t(3),t(5),t(10),t(15),t(0),t(1,1),t(1,k=1),t(1,s=1),t(1,v=1)]
    checked=0; strict_exact=0; strict_greedy=0
    for seq in product(universe,repeat=3):
        f,_=solve(seq); e,_=solve(seq,mode='exact'); g,_=solve(seq,greedy=True)
        assert f[0]==oracle(seq) and e[0]==oracle(seq,mode='exact')
        assert f[0]<=e[0] and f[0]<=g[0]
        checked+=1;strict_exact+=f[0]<e[0];strict_greedy+=f[0]<g[0]
    # Version/recipient/scope receipt is not inherited; same content not sufficient.
    a=Asset(0,3,'PASS',3)
    q=receipt(t(1),a)
    assert all(q!=receipt(x,a) for x in [t(1,1),t(1,k=1),t(1,s=1)])
    assert q!=receipt(t(1),Asset(0,3,'PASS',1))
    assert not applicable(t(1,v=1),a)
    assert not applicable(t(5),a)
    assert not applicable(t(0),a)
    assert not applicable(t(10),Asset(0,3,'HOLD',5))
    # Exact safety across every support and domain, all predicates.
    checked_assets=0;accepted=0
    for goal,d,s,k in product(range(16),range(16),range(16),
                               ['PASS','FAIL','HOLD','INCONSISTENT']):
        aa=Asset(0,goal,k,s);tt=Task(0,goal,d,0)
        checked_assets+=1
        if applicable(tt,aa):
            accepted+=1; assert k==verdict(d,goal)
    return {'scenarios':results,'enumerated_schedules':checked,'full_strict_vs_exact':strict_exact,
        'full_strict_vs_greedy':strict_greedy,'asset_cases':checked_assets,'accepted':accepted}

# Acquisition + lifecycle: unknown world uniformly distributed, mandatory determinate
# output (not the same task as fixed-evidence four-valued reporting). No hidden-world input
# to the policy. Query partitions reveal only actual observation. Both strategies allowed
# identical queries and same independent recipient checks. Assets can be prequalified.
def observation_model():
    C=Costs()
    # Goal parity; queries: inspect either bit (2), or inspect parity directly (3).
    goal=0b1001
    queries=[('bit0',0b1010,2),('bit1',0b1100,2),('parity',goal,3)]
    stock=frozenset([Asset(0,goal,'PASS',goal),Asset(0,goal,'FAIL',ALL^goal)])
    t0=Task(0,goal,ALL,0)
    qstock=frozenset(receipt(t0,a) for a in stock)
    setups={'none':EMPTY,'producer_stock_only':(stock,frozenset(),frozenset()),
        'recipient_qualified_stock':(stock,qstock,frozenset())}
    # Query bit masks permit exact partition; deterministic actions at belief state.
    def opt(s,st,mode):
        t=Task(0,goal,s,0)
        vals=[]
        if verdict(s,goal) in ('PASS','FAIL'):
            v,_=solve((t,),C,mode,st)
            vals.append((F(v[0]),{'terminal':verdict(s,goal),'action':v[1][0][1]}))
        for name,m,k in queries:
            a=s&m;b=s&~m
            if not a or not b:continue
            va,pa=opt(a,st,mode);vb,pb=opt(b,st,mode)
            v=F(k)+F(size(a),size(s))*va+F(size(b),size(s))*vb
            vals.append((v,{'query':name,'yes':pa,'no':pb}))
        return min(vals,key=lambda x:x[0])
    results={name:{'terminal_expected_cost':str(v),'policy':p,
             'potential_numerator':[0]+[int(opt(s,st,'full')[0]*size(s)) for s in range(1,16)]}
             for name,st in setups.items() for v,p in [opt(ALL,st,'full')]}
    # Independent exhaustive recursion (no DP, evaluates every policy-cost alternative).
    def brute(s,stock_level):
        d=set(points(s));g=set(points(goal)); vals=[]
        if d<=g or not(d&g):
            # Cheapest fresh build on current set with no existing qualification;
            # full stock support size two; checker registry may already qualify it.
            fresh=14+4*len(d)
            vals.append(F(fresh))
            if stock_level: vals.append(F(13 if stock_level==1 else 4))
        for name,m,k in queries:
            yes=d&set(points(m));no=d-yes
            if yes and no:
                a=sum(1<<w for w in yes);b=sum(1<<w for w in no)
                for va,vb in product(brute(a,stock_level),brute(b,stock_level)):
                    vals.append(F(k)+(len(yes)*va+len(no)*vb)/len(d))
        return vals
    for level,(name,st) in enumerate(setups.items()):
        for s in range(1,16):
            # If stocked asset matches singleton, a rebuild can use cached qualification;
            # it never beats the reuse action under the declared nonnegative costs.
            assert min(brute(s,level))==opt(s,st,'full')[0]
    return results

# Exact joint envelope example: x,y∈{0..6}; x+y≤6. Individual rectangle gives 12,
# joint support gives 6. Strong direct full enumeration gets the identical 6.
# Model same costs for observation: goal menu sum <=6 vs both <=3.
def joint_support():
    worlds=[(x,y) for x in range(7) for y in range(7) if x+y<=6]
    max_sum=max(x+y for x,y in worlds)
    rect=max(x for x,y in worlds)+max(y for x,y in worlds)
    assert max_sum==6 and rect==12
    groups={}
    for x,y in worlds:
        groups.setdefault(x+y,set()).add((x+y<=6,x<=3,y<=3))
    assert len(groups[6])>1
    return {'worlds':len(worlds),'joint_upper':max_sum,'coordinate_upper_sum':rect,
            'exact_full_enumeration_upper':max_sum,'sum_projection_preserves_all_candidates':False}

def economics():
    # Stylized homogeneous per-use direct creation D, direct recipient intrinsic V,
    # reuse qualification Q once per recipient, current/check transfer incremental delta,
    # both setup difference S, initial construction P, failed reuse F.
    # saving = n(D+V-delta)-P-rQ-S-F. Strict threshold floor((P+rQ+S+F)/margin)+1.
    D=8;V=7;delta=1;P=12;Q=9;S=10;failed=3
    rows=[]
    for r in [1,2,4,8]:
        m=D+V-delta; fixed=P+r*Q+S+failed
        thr=max(r,fixed//m+1)
        rows.append({'independent_recipients':r,'min_total_uses_strict':thr,'saving_at_threshold':thr*m-fixed,
                     'saving_one_use_each':r*m-fixed})
        assert thr*m-fixed>0
        assert thr==r or (thr-1)*m-fixed<=0
    # Each new recipient pays Q once. If marginal new recipient satisfies D+V-delta<=Q,
    # adding first-time users cannot by itself recover positive fixed cost.
    # Uncertain reuse: attempt A, success follow-through R, fallback D, additional rejection/review F.
    # Try strictly iff A+(1-p)F < p(D-R). Example p threshold = (A+F)/(D-R+F).
    attempts=[]
    A=2;R=3;B=12;failure_review=4
    for p in map(F,['0','1/4','1/2','3/4','1']):
        trial=A+p*R+(1-p)*(B+failure_review)
        margin=p*(B-R)-(A+(1-p)*failure_review)
        assert (trial<B)==(margin>0)
        attempts.append({'probability':str(p),'attempt_expected_cost':str(trial),'direct_cost':B,
                         'try_preferred':trial<B})
    return {'synthetic_parameters':dict(D=D,V=V,delta=delta,P=P,Q=Q,S=S,F=failed),'rows':rows,
            'uncertain_attempt':{'A':A,'R':R,'D':B,'F':failure_review,'threshold':str(F(A+failure_review,B-R+failure_review)),'table':attempts}}

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run Python without -O/PYTHONOPTIMIZE; assertions must be enabled.')
    result={'finite':finite_experiment(),'observation':observation_model(),
            'joint_support':joint_support(),'economics':economics()}
    # Regression checks for the numerical claims in README, in addition to the
    # independently implemented oracle and all-combination checks above.
    finite = result['finite']
    assert (finite['enumerated_schedules'], finite['full_strict_vs_exact'],
            finite['full_strict_vs_greedy'], finite['asset_cases'], finite['accepted']) == (1331,516,319,16384,558)
    expected = {
        'same_context_same_receiver': (72,30,30,30),
        'vary_context_same_receiver': (76,62,34,62),
        'different_receivers': (76,69,61,69),
        'repeat_receivers': (76,69,43,69),
        'checker_change': (76,69,43,62),
        'scope_change': (76,69,43,62),
        'policy_change': (76,76,76,76),
        'hold_witness_loss': (88,61,52,52),
        'withdrawal': (90,62,62,62),
        'not_available': (None,None,None,None),
    }
    for name, costs in expected.items():
        row = finite['scenarios'][name]
        assert tuple(None if row[m] is None else row[m]['cost']
                     for m in ('fresh','exact','full','greedy')) == costs
    # Independently calculated potentials compared with the finite Lean certificate.
    expected_potentials = {
        'none': [0,18,18,40,18,40,40,64,18,40,40,64,40,64,64,88],
        'producer_stock_only': [0,13,13,30,13,30,26,48,13,26,30,48,30,48,48,64],
        'recipient_qualified_stock': [0,4,4,12,4,12,8,21,4,8,12,21,12,21,21,28],
    }
    for key, expected_table in expected_potentials.items():
        assert result['observation'][key]['potential_numerator'] == expected_table
    assert [v['terminal_expected_cost'] for v in result['observation'].values()] == ['22','16','7']
    parser = argparse.ArgumentParser(description='Reproduce synthetic assurance-optimality results.')
    parser.add_argument('--json', type=Path, help='Optional destination for the full result and traces.')
    args = parser.parse_args()
    if args.json:
        args.json.write_text(json.dumps(result,indent=2)+'\n')
    print('REGRESSIONS PASSED: exhaustive schedules, applicability and adaptive potentials')
    print('schedules:',result['finite']['enumerated_schedules'],'strict_vs_exact:',result['finite']['full_strict_vs_exact'],
          'strict_vs_greedy:',result['finite']['full_strict_vs_greedy'])
    print('asset cases:',result['finite']['asset_cases'],'accepted:',result['finite']['accepted'])
    for k,v in result['finite']['scenarios'].items():
        print(k,{m:None if x is None else x['cost'] for m,x in v.items()})
    print('observation:',json.dumps(result['observation']))
    print('economics:',result['economics'])
