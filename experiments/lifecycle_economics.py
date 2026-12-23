# The entire external event tree supplies required scope and versions.
# An action selects architecture, observations and proof stock, never scope.
# Q in a certificate means proof coverage, not a candidate owner goal.
""" Exact finite-horizon design/assurance economics; synthetic units.
No actual company costs, no predictive or market claims.
Stateful nonanticipative design decisions, independent semantic oracle & MILP.
"""
from dataclasses import dataclass, replace, asdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
import json, random, sys, time
from pathlib import Path
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix

R=F(8406,29393)
ERR=(None,F(3,4),F(1,2),F(1,3))
SENSOR=('none','wide','medium','fine')
DESIGNS=('lean','coarse','flex','full')
# All techniques can choose all architectures, conditional and direct plans.
DES_SENSOR=((0,), (0,1,2), (0,1,2,3), (0,1,2,3))
BUILD=(1,5,7,16)
RUN=(0,1,1,3)
OBS=(0,2,4,6)
COST=dict(P=5,p=1,N=6,n=1,hP=1,hN=1,broad=2,retro=3,flexFine=6,
          ledger=1,buildScale=1)
ALL=7
MODES={'fresh':(False,False),'positive':(True,False),'negative':(False,True),
       'integrated':(True,True)}
@dataclass(frozen=True)
class Context:
    K:int|None
    Q:int=2
    source:int=0
    model:int=0
    recipient:int=0
    n:int=5
    cap:int=1000
    authorized:bool=True
    opened:tuple=()
    discharge:tuple=()
    certified:tuple=()

@dataclass(frozen=True)
class Node:
    ctx:Context
    children:tuple=()

def node(c,*children):return Node(c,tuple(children))
def chain(*contexts):
    z=None
    for c in contexts[::-1]:z=node(c,*(() if z is None else (z,)))
    return z
def codes(K): return [i for i in range(3) if K&(1<<i)]
def cls(k,Q):return tuple(k<=q for q in range(2) if Q&(1<<q))
@lru_cache(None)
def residual(n):
    if n==-1:return R
    d,u,v=1,0,0
    for _ in range(n):d,u,v=9600*d,1201*u+v+19200*d,u+1201*v
    return F(1201*u+v,9600*d)
@lru_cache(None)
def formula(K,Q,n,s):
    if not 1<=K<=7 or not 1<=Q<=3:return False
    gaps=[F(l-k)-residual(n) for k,l in combinations(codes(K),2) if cls(k,Q)!=cls(l,Q)]
    if not gaps:return True
    if ERR[s] is None:return False
    # n=-1 covers all finite horizons. Finite residual is strictly < R.
    return 2*ERR[s]<=min(gaps) if n==-1 else 2*ERR[s]<min(gaps)

# Independent generic finite oracle: exact physical Fraction trajectories.
# For all-horizon certificates use standard box propagation with an invariant
# box whose extremal coordinates are the rational fixed point (independent
# matrix inverse + corner evaluation), not the specialized recurrence.
def physical(st,a,k):
    x,y=st
    return ((a*x-y)/9600+k,(-x+a*y)/9600)
@lru_cache(None)
def actual_values(n):
    st={(F(0),F(0))}
    for _ in range(n):
        st={physical(x,a,k) for x,a,k in product(st,(1200,1201),range(3))}
    return tuple(tuple(sorted({physical(x,a,k)[0] for x,a in product(st,(1200,1201))})) for k in range(3))
def gap_sorted(x,y):
    i=j=0;best=None
    while i<len(x) and j<len(y):
        d=abs(x[i]-y[j]);best=d if best is None else min(best,d)
        if x[i]<y[j]:i+=1
        else:j+=1
    return best
@lru_cache(None)
def exact_distances(n):
    if n!=-1:
        v=actual_values(n)
        return {(k,l):gap_sorted(v[k],v[l]) for k,l in combinations(range(3),2)}
    # Fixed point of physical max input; solve 2x2 linear system exactly.
    a=F(1)-F(1201,9600);b=F(1,9600)
    x,y=2*a/(a*a-b*b),-2*b/(a*a-b*b)
    vertices=list(product((F(0),x),(y,F(0)),(1200,1201)))
    bounds={k:(min(physical((u,v),m,k)[0] for u,v,m in vertices),
               max(physical((u,v),m,k)[0] for u,v,m in vertices)) for k in range(3)}
    assert 0<=bounds[0][0] and bounds[2][1]==x
    assert all(0<=u<=x and y<=v<=0 for a,b,m in vertices for k in (0,2)
               for u,v in (physical((a,b),m,k),))
    return {(k,l):bounds[l][0]-bounds[k][1] for k,l in combinations(range(3),2)}
@lru_cache(None)
def oracle(K,Q,n,s):
    if not 1<=K<=7 or not 1<=Q<=3:return False
    gaps=[g for (k,l),g in exact_distances(n).items() if K&(1<<k) and K&(1<<l)
          and cls(k,Q)!=cls(l,Q)]
    if not gaps:return True
    if ERR[s] is None:return False
    # For the specific four sensors none lies exactly on the infinite bound;
    # conservative closed-box sufficient test and exact reachable finite test.
    if n==-1:assert 2*ERR[s]!=min(gaps)
    return 2*ERR[s]<min(gaps)

def pkey(c):return None if c.K is None else (c.source,c.model,c.recipient,c.K)
# N certificate: model, recipient, domain envelope, goal mask, horizon, sensor.
def nkey(c,K,Q,n,s):return (c.model,c.recipient,K,Q,n,s)
def covers(key,c,s):
    if key is None or c.K is None:return False
    m,r,K,Q,n,j=key
    return (m,r,j)==(c.model,c.recipient,s) and c.K&K==c.K and c.Q&Q==c.Q and (n==-1 or n==c.n)
# Independent lease of P: version, model, recipient and domain all exact.
def governance(root):
    rows={}
    def walk(z,path,prev,pending):
        c=z.ctx
        assert c.Q&2==2 and c.Q<=3 and c.Q>0,('mandatory scope',path)
        assert prev is None or c.Q==prev or c.authorized,('unauthorized change',path)
        assert set(c.discharge)<=set(c.certified),('invalid discharge',path)
        pending=(pending|set(c.opened))-set(c.discharge)
        rows[path]=tuple(sorted(pending))
        for j,ch in enumerate(z.children):walk(ch,path+(j,),c.Q,set(pending))
    walk(root,(),None,set())
    return rows

# State is installed architecture and up to one optional asset of each type.
# Capacity constraint same for all models; no independent hidden stock creation.
@dataclass(frozen=True)
class State:
    design:int=-1
    P:tuple|None=None
    N:tuple|None=None
@dataclass(frozen=True)
class Action:
    design:int
    sensor:int
    usedP:tuple|None
    usedN:tuple|None
    next:State
    costs:tuple  # build/retrofit, operation, evidence, theorem, hold, ledger
    scope:int
    pending:tuple
    @property
    def total(self):return sum(self.costs)

def make_cost(c,z,d,s,P,N,newP,newN,price):
    if z.design==d:capex=0
    else:capex=BUILD[d]*price['buildScale']+(price['retro'] if z.design!=-1 else 0)
    operating=RUN[d]+OBS[s]+(price['flexFine'] if d==2 and s==3 else 0)
    pc=0 if P is None else price['p'] if P==z.P else price['P']
    nc=0 if N is None else price['n'] if N==z.N else price['N']+price['broad']*(int(N[3]==3)+int(N[4]==-1))
    h=(price['hP'] if newP is not None else 0)+(price['hN'] if newN is not None else 0)
    return (capex,operating,pc,nc,h,price['ledger'])

@lru_cache(None)
def future_contexts(root,path):
    n=root
    for i in path:n=n.children[i]
    def walk(z):return (z.ctx,)+tuple(c for ch in z.children for c in walk(ch))
    return tuple(c for ch in n.children for c in walk(ch))

def options(root,path,c,z,features,price,check,rows,firstDesign=None,leaf=False):
    # Correct service cannot be purchased from a contradictory empty domain.
    if c.K==0:return ()
    result={}
    future=future_contexts(root,path)
    for d in range(4):
        if firstDesign is not None and path==() and d!=firstDesign:continue
        for s in DES_SENSOR[d]:
            pairs=[]
            if check(ALL,c.Q,c.n,s):pairs.append((None,None))
            if c.K is not None and check(c.K,c.Q,c.n,s):
                P=pkey(c)
                # Fresh option with narrower proof or explicit broader proof;
                # supersets may be inherited from earlier use. All modes may
                # buy any new proof, even when they cannot hold it.
                for Q in (c.Q,3) if c.Q!=3 else (3,):
                    for n in (c.n,-1):
                        if check(c.K,Q,n,s):pairs.append((P,nkey(c,c.K,Q,n,s)))
                if covers(z.N,c,s) and check(z.N[2],z.N[3],z.N[4],s):pairs.append((P,z.N))
            for P,N in set(pairs):
                keepP={None}|{a for a in (z.P,P) if a is not None and any(a==pkey(f) for f in future)} if features[0] and not leaf else {None}
                keepN={None}|{a for a in (z.N,N) if a is not None and any(covers(a,f,a[-1]) for f in future)} if features[1] and not leaf else {None}
                for a,b in product(keepP,keepN):
                    nxt=State(d,a,b)
                    costs=make_cost(c,z,d,s,P,N,a,b,price)
                    act=Action(d,s,P,N,nxt,costs,c.Q,rows[path])
                    if act.total>c.cap:continue
                    # Strict dominance: identical COMPLETE successor and
                    # service; extra current expenditure cannot help any future.
                    def rank(x):
                        return (x.total,int(x.sensor!=0)+int(x.usedP is not None)+int(x.usedN is not None),repr(x))
                    if nxt not in result or rank(act)<rank(result[nxt]):result[nxt]=act
    return tuple(sorted(result.values(),key=repr))

def nodes(root):
    ans={}
    def rec(z,p):
        ans[p]=z
        for j,ch in enumerate(z.children):rec(ch,p+(j,))
    rec(root,())
    return ans

def audit(root,initial,trace,features,price,firstDesign=None):
    rows=governance(root); nd=nodes(root)
    def walk(p,z):
        c=nd[p].ctx;a=trace[p]
        assert a.scope==c.Q and a.pending==rows[p] and c.K!=0
        assert a.design in range(4) and a.sensor in DES_SENSOR[a.design]
        assert firstDesign is None or p!=() or a.design==firstDesign
        if a.usedP is None:
            assert a.usedN is None and oracle(ALL,c.Q,c.n,a.sensor)
        else:
            assert a.usedP==pkey(c) and c.K is not None and covers(a.usedN,c,a.sensor)
            m,r,K,Q,n,s=a.usedN
            assert oracle(K,Q,n,s) and oracle(c.K,c.Q,c.n,s)
        # Direct recomputation of component costs, deliberately not make_cost.
        assert a.next.design==a.design
        assert (features[0] or a.next.P is None) and (features[1] or a.next.N is None)
        assert a.next.P in (None,z.P,a.usedP) and a.next.N in (None,z.N,a.usedN)
        future=future_contexts(root,p)
        assert a.next.P is None or any(a.next.P==pkey(f) for f in future)
        assert a.next.N is None or any(covers(a.next.N,f,a.next.N[-1]) for f in future)
        build=0 if a.design==z.design else BUILD[a.design]*price['buildScale']+(0 if z.design==-1 else price['retro'])
        op=RUN[a.design]+OBS[a.sensor]+(price['flexFine'] if (a.design,a.sensor)==(2,3) else 0)
        evidence=0 if a.usedP is None else price['p'] if a.usedP==z.P else price['P']
        theorem=0 if a.usedN is None else price['n'] if a.usedN==z.N else price['N']+price['broad']*((a.usedN[3]==3)+(a.usedN[4]==-1))
        holding=price['hP']*(a.next.P is not None)+price['hN']*(a.next.N is not None)
        assert a.costs==(build,op,evidence,theorem,holding,price['ledger']) and a.total<=c.cap
        children=[walk(p+(i,),a.next) for i in range(len(nd[p].children))]
        # Uniform probability conditional on each event. Store exact rational.
        worst=a.total+max([x[0] for x in children],default=0)
        avg=F(a.total)+(sum((x[1] for x in children),F(0))/len(children) if children else 0)
        components=tuple(F(v)+(sum((x[2][i] for x in children),F(0))/len(children) if children else 0) for i,v in enumerate(a.costs))
        return worst,avg,components
    v=walk((),initial)
    assert set(trace)==set(nd)
    return v

def solve_dp(root,initial,features,price,firstDesign=None):
    nd=nodes(root);rows=governance(root)
    @lru_cache(None)
    def acts(p,z):
        return options(root,p,nd[p].ctx,z,features,price,formula,rows,firstDesign,not nd[p].children)
    @lru_cache(None)
    def v(p,z):
        best=None
        for a in acts(p,z):
            sub=[v(p+(i,),a.next) for i in range(len(nd[p].children))]
            if None in sub:continue
            cost=a.total+max(sub,default=0)
            best=cost if best is None else min(best,cost)
        return best
    V=v((),initial)
    if V is None:return None
    # Lexicographic tie: optimal worst-case then expected cost, not local
    # child min-max tie-break (which could waste slack).
    @lru_cache(None)
    def avg(p,z,b):
        best=None
        for a in acts(p,z):
            if a.total>b:continue
            w=[v(p+(i,),a.next) for i in range(len(nd[p].children))]
            if any(x is None or x>b-a.total for x in w):continue
            subs=[avg(p+(i,),a.next,b-a.total) for i in range(len(w))]
            assert all(x is not None for x in subs)
            score=F(a.total)+(sum((x[0] for x in subs),F(0))/len(subs) if subs else 0)
            if best is None or score<best[0]:best=(score,a)
        return best
    trace={}
    def recover(p,z,b):
        _,a=avg(p,z,b);trace[p]=a
        for i in range(len(nd[p].children)):recover(p+(i,),a.next,b-a.total)
    recover((),initial,V)
    W,E,C=audit(root,initial,trace,features,price,firstDesign)
    assert W==V and E==avg((),initial,V)[0]
    return dict(worst=W,expected=str(E),components=[str(x) for x in C],
                design=DESIGNS[trace[()].design],states=v.cache_info().currsize,trace=trace)

class MILP:
    def __init__(self):self.rows=[];self.lo=[];self.hi=[];self.ub=[];self.integrality=[]
    def var(self,upper=1,integer=True):
        i=len(self.ub);self.ub.append(upper);self.integrality.append(int(integer));return i
    def row(self,d,lo=-np.inf,hi=np.inf):self.rows.append(d);self.lo.append(lo);self.hi.append(hi)
    def solve(self,objective):
        rr=[];cc=[];vv=[]
        for i,r in enumerate(self.rows):
            for j,x in r.items():
                if x:rr.append(i);cc.append(j);vv.append(x)
        A=coo_matrix((vv,(rr,cc)),shape=(len(self.rows),len(self.ub))).tocsc()
        out=milp(np.array([objective.get(i,0) for i in range(len(self.ub))]),
            integrality=np.array(self.integrality),bounds=Bounds(np.zeros(len(self.ub)),self.ub),
            constraints=LinearConstraint(A,self.lo,self.hi),options={'mip_rel_gap':0,'time_limit':90})
        if out.status==2:return None
        assert out.status==0,(out.status,out.message)
        return out

def solve_milp(root,initial,features,cost,firstDesign=None,secondary=True):
    # Separate scenario tree extensive formulation (not Bellman). Binary
    # select one arc at node, conservation enforces same parent decision and
    # carried state on ALL children. Independent finite/box oracle.
    nd=nodes(root);rows=governance(root);m=MILP();by_node={};prob={():F(1)}
    for p,n in nd.items():
        states={initial} if not p else {a.next for _,a in by_node[p[:-1]].values()}
        if p:prob[p]=prob[p[:-1]]/len(nd[p[:-1]].children)
        arcs={}
        for z in states:
            for a in options(root,p,n.ctx,z,features,cost,oracle,rows,firstDesign,not n.children):
                arcs[m.var()]=(z,a)
        by_node[p]=arcs
        if not p:m.row({j:1 for j in arcs},1,1)
        else:
            prev=by_node[p[:-1]]
            for z in states:
                row={j:1 for j,(s,a) in arcs.items() if s==z}
                row.update({j:-1 for j,(s,a) in prev.items() if a.next==z})
                m.row(row,0,0)
    V=m.var(1000000)
    for p,n in nd.items():
        if n.children:continue
        row={V:-1}
        for i in range(len(p)+1):
            row.update({j:a.total for j,(_,a) in by_node[p[:i]].items()})
        m.row(row,hi=0)
    r=m.solve({V:1})
    if r is None:return None
    worst=round(r.fun);assert abs(r.fun-worst)<1e-6
    if not secondary:return worst
    m.row({V:1},hi=worst)
    # Exact rational probabilities multiplied by LCM (tree branches small).
    import math
    denom=math.lcm(*(x.denominator for x in prob.values()))
    objective={j:int(prob[p]*denom)*a.total for p,arcs in by_node.items() for j,(_,a) in arcs.items()}
    r=m.solve(objective);assert r is not None
    trace={}
    for p,arcs in by_node.items():
        sel=[a for j,(_,a) in arcs.items() if r.x[j]>.5];assert len(sel)==1
        trace[p]=sel[0]
    aw,ae,_=audit(root,initial,trace,features,cost,firstDesign)
    assert aw==worst and abs(float(ae*denom)-r.fun)<1e-5
    return worst,str(ae)

def serial(res):
    if res is None:return None
    return {**{k:v for k,v in res.items() if k!='trace'},'trace':{'root' if not p else '.'.join(map(str,p)):asdict(a) for p,a in res['trace'].items()}}

def compare(root,initial,mode,price=COST,firstDesign=None,milp=True):
    f=MODES[mode]
    # No mature stock is smuggled into single-feature/uncached comparators.
    assert (initial.P is None or f[0]) and (initial.N is None or f[1])
    z=solve_dp(root,initial,f,price,firstDesign)
    if milp:
        alt=solve_milp(root,initial,f,price,firstDesign,secondary=firstDesign is None)
        expected=None if z is None else (z['worst'],z['expected']) if firstDesign is None else z['worst']
        assert expected==alt, (mode,firstDesign,z,alt)
    return z

def scenarios():
    c=Context(3,2,opened=(1,))
    repeat=chain(c,replace(c,opened=()),replace(c,opened=()),replace(c,opened=(),discharge=(1,),certified=(1,)))
    stable=chain(c,replace(c,opened=()),replace(c,opened=()))
    loss=chain(replace(c,K=None,source=1,opened=()),replace(c,K=None,source=1,opened=(),cap=18))
    newgoal=chain(replace(c,Q=3,opened=(2,)),replace(c,Q=3,opened=(),discharge=(2,),certified=(2,)))
    branch=node(c,stable,loss,newgoal)
    coarse=Context(5,Q=3,n=5)
    return {
      'stable_repeat':repeat,
      'unknown_future':branch,
      'withdrawal_peak':node(replace(c,cap=12),chain(replace(c,source=1,K=None,cap=13)),chain(replace(c,cap=13))),
      'domain_narrowing':chain(coarse,replace(coarse,K=1,source=1,Q=2),replace(coarse,K=1,source=1,Q=2)),
      'goal_change':chain(c,replace(c,Q=3),replace(c,Q=2),replace(c,Q=2)),
      'model_recipient_change':chain(c,replace(c,model=1),replace(c,model=1,recipient=1),replace(c,model=1,recipient=1)),
      'always_unconditional':chain(Context(None),Context(None),Context(None)),
      'first_stage_cap':chain(replace(c,cap=7),replace(c,cap=7),replace(c,cap=7)),
      'empty_inconsistent':node(c,chain(replace(c,K=0,source=1)),chain(c)),
      'varying_horizon':chain(replace(coarse,n=0),replace(coarse,n=1),coarse,replace(coarse,n=0)),
    }

def inherited(root):
    c=root.ctx
    if c.K is None or c.K==0:return State()
    # Choose most permissive usable channel for the current goal under
    # an all-time certificate, independently checked. Other goals never get
    # assumed covered: fresh proof or fallback is required.
    s=next(s for s in range(4) if formula(c.K,c.Q,-1,s))
    return State(-1,pkey(c),nkey(c,c.K,c.Q,-1,s))

def terminal_paths(root):return [p for p,n in nodes(root).items() if not n.children]
def mutation_checks(root,res,initial,price):
    trace=res['trace'];a=trace[()];c=root.ctx
    tests=[]
    def reject(label,bad,rr=root,zz=initial):
        try:audit(rr,zz,bad,MODES['integrated'],price)
        except (AssertionError,KeyError,ValueError,TypeError):tests.append(label);return
        raise AssertionError('accepted '+label)
    def altered(**kw):return {**trace,():replace(a,**kw)}
    reject('mandatory_or_authorized_goal_drop',altered(scope=0))
    reject('erase_pending_ledger',altered(pending=()))
    reject('fabricated_cost',altered(costs=(0,0,0,0,0,0)))
    reject('uninstalled_sensor',altered(design=0,sensor=3))
    if a.usedP is not None:
        reject('stale_positive_evidence',altered(usedP=(999,*a.usedP[1:])))
        reject('stale_negative_model',altered(usedN=(999,*a.usedN[1:])))
        reject('invalid_negative_envelope',altered(usedN=(*a.usedN[:2],7,*a.usedN[3:]) ))
    reject('unapproved_scope_transition',trace,replace(root,children=(node(replace(c,Q=3,authorized=False)),)))
    reject('invalid_duty_discharge',trace,replace(root,ctx=replace(c,discharge=(1,),certified=())))
    reject('inject_unearned_asset',altered(next=replace(a.next,P=(999,0,0,1))))
    return tests

def run_lifecycle():
    t0=time.time()
    # all precision choices checked independently before any design planning.
    check_count=0
    for K,Q,n,s in product(range(1,8),range(1,4),(-1,0,1,5),range(4)):
        assert formula(K,Q,n,s)==oracle(K,Q,n,s)
        check_count+=1
    demos={};solver_count=0
    for name,root in scenarios().items():
        initial=State();mature=inherited(root)
        vals={}
        for mode in MODES:
            vals[mode]=compare(root,initial,mode);solver_count+=1
        vals['inherited_both']=compare(root,mature,'integrated');solver_count+=1
        # Same-capability generic optimizer explicitly tested above.
        # Initial-design feasible frontier: compute optimal recourse for each
        # installed option, same future tree. None is infeasible, never zero.
        front={}
        for label,z in [('empty',initial),('mature',mature)]:
            front[label]=[compare(root,z,'integrated',firstDesign=d) for d in range(4)]
            solver_count+=4
        # Nonanticipativity gap against clairvoyant branch-specific root choice:
        # solve each leaf chain with its own initial design and take max.
        # DP values only; not used as a lawful design comparator.
        clair=[]
        for p in terminal_paths(root):
            nd=nodes(root);r=chain(*(nd[p[:i]].ctx for i in range(len(p)+1)))
            x=solve_dp(r,mature,MODES['integrated'],COST)
            clair.append(None if x is None else x['worst'])
        clairworst=None if None in clair else max(clair)
        if vals['inherited_both'] is not None and clairworst is not None:
            assert clairworst<=vals['inherited_both']['worst']
        print(name,{k:None if v is None else (v['worst'],v['design']) for k,v in vals.items()},'front', {k:[None if x is None else x['worst'] for x in v] for k,v in front.items()},'clair',clairworst,flush=True)
        demos[name]={'solutions':{k:serial(v) for k,v in vals.items()},'frontier':{k:[None if x is None else x['worst'] for x in v] for k,v in front.items()},
          'clairvoyant_lower_bound':clairworst,'scenario':asdict(root),'inherited':asdict(mature)}
    # Sensitivity on formation/maintenance and capital costs. Each regime can
    # retire immediately; mature stock is not a mandatory liability.
    sweep=[];rng=random.Random(20261223)
    for i in range(20):
        K=rng.choice([1,3,5,7]);Q=rng.choice([2,3]);n=rng.choice([0,1,5])
        c=Context(K,Q,n=n,cap=rng.choice([13,22,1000]))
        c1=replace(c,source=1,K=rng.choice([None,1,3,5,7]),Q=rng.choice([2,3]),cap=1000)
        c2=replace(c,model=rng.choice([0,1]),recipient=rng.choice([0,1]),cap=1000)
        root=node(c,chain(c1,replace(c1,cap=1000)),chain(c2,replace(c2,cap=1000)))
        cost={**COST,'P':rng.randint(3,8),'N':rng.randint(4,9),'p':rng.randint(0,2),'n':rng.randint(0,2),
              'hP':rng.randint(0,3),'hN':rng.randint(0,3),'retro':rng.randint(1,8),'flexFine':rng.randint(4,11)}
        e=compare(root,State(),'integrated',cost);m=compare(root,inherited(root),'integrated',cost)
        solver_count+=2
        assert e is None or (m is not None and m['worst']<=e['worst'])
        build=(cost['P']+cost['N']+cost['broad']*(int(Q==3)+1))
        # If starting from scratch via a prepaid stock purchase, add the
        # formation cost (and check pre-stage capacity separately). No sunk
        # stock saving can be represented as a fresh-cohort ROI.
        gross=None if m is None else m['worst']
        fresh_equiv=None if m is None else m['worst']+build
        sweep.append(dict(i=i,empty=None if e is None else e['worst'],mature=gross,
          new_prepaid=fresh_equiv,prepaid_formation=build,
          empty_design=None if e is None else e['design'],mature_design=None if m is None else m['design'],
          scenario=asdict(root),cost=cost))
    stable=scenarios()['stable_repeat'];z=inherited(stable);res=solve_dp(stable,z,MODES['integrated'],COST)
    muts=mutation_checks(stable,res,z,COST)
    strict=sum(x['empty'] is not None and x['mature']<x['empty'] for x in sweep)
    expanded=sum(x['empty'] is None and x['mature'] is not None for x in sweep)
    creation_worth=sum(x['empty'] is not None and x['new_prepaid']<x['empty'] for x in sweep)
    print('sweep',strict,expanded,creation_worth,'mutations',muts,'solver',solver_count,flush=True)
    out={'summary':dict(semantic_checks=check_count,dp_milp_comparisons=solver_count,sweep_cases=len(sweep),
        inherited_strict_savings=strict,inherited_feasibility_expansions=expanded,
        new_prepaid_strict_savings=creation_worth,mutation_rejections=muts,
        costs='synthetic cost units; initial prepaid excludes earlier benefits; expected with uniform conditional branches',
        scope='nonanticipating exact finite design/operation; no field costs; source validation and authorization external'),
        'demos':demos,'sweep':sweep}
    
    print('seconds',time.time()-t0,flush=True)
    return out



# Maturity and unpruned reference implementation
"""Independent unpruned enumeration + prior-service maturity experiments.
Uses the same declared prices/architectures, but independently constructs raw
menus and retains even irrelevant inventory to challenge dominance pruning.
"""
from dataclasses import replace
from pathlib import Path

def raw_menu(c,z,f,cost,ledger,rootDesign=None):
    if c.K==0:return []
    out=[]
    for d in range(4):
        if rootDesign is not None and d!=rootDesign:continue
        for s in DES_SENSOR[d]:
            # Independent choose exact certificate, or fresh wildcard stock
            # for permitted current domain/scope/horizon. No future pruning.
            keys=[None]
            if c.K is not None:
                keys.extend((c.model,c.recipient,c.K,q,n,s)
                    for q,n in product(range(1,4),(-1,c.n))
                    if q&c.Q==c.Q and oracle(c.K,q,n,s))
                if z.N is not None:
                    m,r,K,Q,n,j=z.N
                    if m==c.model and r==c.recipient and s==j and c.K&K==c.K and c.Q&Q==c.Q and n in (-1,c.n):
                        if oracle(K,Q,n,s):keys.append(z.N)
            for neg in set(keys):
                if neg is None:
                    if not oracle(7,c.Q,c.n,s):continue
                    pos=None
                else:
                    if c.K is None or not oracle(c.K,c.Q,c.n,s):continue
                    pos=(c.source,c.model,c.recipient,c.K)
                for P,N in product(set([None,z.P,pos]) if f[0] else [None],set([None,z.N,neg]) if f[1] else [None]):
                    successor=State(d,P,N)
                    build=(BUILD[d]*cost['buildScale']+(cost['retro'] if z.design>=0 else 0))*(d!=z.design)
                    op=RUN[d]+OBS[s]+cost['flexFine']*(d==2 and s==3)
                    pc=0 if pos is None else cost['p'] if pos==z.P else cost['P']
                    nc=0 if neg is None else cost['n'] if neg==z.N else cost['N']+(int(neg[3]==3)+int(neg[4]==-1))*cost['broad']
                    hold=cost['hP']*(P is not None)+cost['hN']*(N is not None)
                    a=Action(d,s,pos,neg,successor,(build,op,pc,nc,hold,cost['ledger']),c.Q,ledger)
                    if a.total<=c.cap:out.append(a)
    return out

def exhaustive(root,initial,f,cost,firstDesign=None):
    rows=governance(root);nd=nodes(root);seen=0
    @lru_cache(None)
    def arc(p,z):
        nonlocal seen
        v=raw_menu(nd[p].ctx,z,f,cost,rows[p],firstDesign if p==() else None)
        seen+=len(v)
        return v
    @lru_cache(None)
    def feasible(p,z,b):
        # Direct budget decision problem rather than computing a cost value.
        return any(a.total<=b and all(feasible(p+(i,),a.next,b-a.total)
                  for i in range(len(nd[p].children))) for a in arc(p,z))
    if not feasible((),initial,1000):return None,seen
    lo,hi=-1,1000
    while hi-lo>1:
        mid=(lo+hi)//2
        if feasible((),initial,mid):hi=mid
        else:lo=mid
    @lru_cache(None)
    def expected(p,z,b):
        scores=[]
        for a in arc(p,z):
            if a.total>b or not all(feasible(p+(i,),a.next,b-a.total) for i in range(len(nd[p].children))):continue
            costs=[expected(p+(i,),a.next,b-a.total) for i in range(len(nd[p].children))]
            scores.append(F(a.total)+(sum(costs,F(0))/len(costs) if costs else 0))
        return min(scores)
    return (hi,str(expected((),initial,hi))),seen

def run_maturity():
    # A previously needed, independently audited Q={0,1} decision creates
    # transferable assets. Current system architecture is NOT carried over.
    prior=Context(1,3,n=0)
    future=node(Context(1,2,n=1,cap=7,opened=(10,)),
        chain(Context(1,3,n=5,cap=7,opened=(11,)),Context(1,2,n=0,cap=7,discharge=(10,),certified=(10,))),
        chain(Context(1,2,n=0,cap=7),Context(1,3,n=5,cap=7,discharge=(10,),certified=(10,))))
    later=replace(future.ctx,cap=1000,opened=())
    prior_tree=node(prior,node(later))
    req_n=nkey(prior,1,3,-1,0);req_p=pkey(prior)
    prior_acts=raw_menu(prior,State(),MODES['integrated'],COST,())
    bought=min((a for a in prior_acts if a.next.P==req_p and a.next.N==req_n),key=lambda a:a.total)
    child=min(raw_menu(later,bought.next,MODES['integrated'],COST,()),key=lambda a:a.total+1000*(a.next.P is not None or a.next.N is not None))
    # Use primary audit on true prior certificate-producing action; second
    # project below has constrained cost and distinct architecture reset.
    # Prior audit's relevance pruning permits these keys, both applicable
    # to the later scope. Drop the keys only for this proof-of-creation audit.
    prior_audit=audit(prior_tree,State(),{():bought,(0,):child},MODES['integrated'],COST)
    prior_direct=compare(node(prior),State(),'integrated')['worst']
    inheritedP=bought.next.P
    inheritedN=bought.next.N
    ladder={
        'empty': State(),
        'P_only': State(-1,inheritedP,None),
        'N_only': State(-1,None,inheritedN),
        'both_local': State(-1,inheritedP,nkey(future.ctx,1,2,1,0)),
        'both_global_narrow_goal':State(-1,inheritedP,nkey(future.ctx,1,2,-1,0)),
        'both_global_full_goal':State(-1,inheritedP,inheritedN)}
    lv={};count=0;raw=0
    for label,z in ladder.items():
        r=compare(future,z,'integrated')
        alt,n=exhaustive(future,z,MODES['integrated'],COST)
        assert (None if r is None else (r['worst'],r['expected']))==alt
        lv[label]=serial(r);count+=1;raw+=n
    assert all(lv[k] is None for k in ladder if k!='both_global_full_goal')
    assert lv['both_global_full_goal'] is not None
    # One initial design cannot serve two possible next branches when the
    # peak envelope forces conflicting architectures. Clairvoyance improperly
    # chooses different root designs for the indistinguishable common node.
    c=Context(1,2,n=5)
    known=replace(c,cap=3)
    loss=replace(c,K=None,source=1,cap=10)
    uncertain=node(c,node(known),node(loss));z=inherited(uncertain)
    robust=compare(uncertain,z,'integrated');count+=1
    leaf_opt=[compare(chain(c,v),z,'integrated') for v in (known,loss)];count+=2
    assert robust is None and all(x is not None for x in leaf_opt)
    # Withdrawal outside certified envelope: never silently suppress service.
    withdrawn=replace(future,children=(node(replace(known,K=None,source=7,cap=7)),))
    assert compare(withdrawn,ladder['both_global_full_goal'],'integrated') is None;count+=1
    # Model/recipient versions do not survive identical numerical equations.
    version=replace(future,ctx=replace(future.ctx,model=1))
    assert compare(version,ladder['both_global_full_goal'],'integrated') is None;count+=1
    # Full independent menu and budget solver with no pruning, mixed cases.
    rng=random.Random(20261224);unpruned=[]
    for i in range(12):
        c=Context(rng.choice([1,3,5,7]),rng.choice([2,3]),n=rng.choice([0,1,5]),cap=rng.choice([7,15,1000]))
        child1=replace(c,source=1,K=rng.choice([None,1,3,5]),Q=rng.choice([2,3]),cap=1000)
        child2=replace(c,model=rng.choice([0,1]),n=0,cap=rng.choice([10,1000]))
        root=node(c,node(child1),node(child2));z=inherited(root) if i%2 else State()
        price={**COST,'hP':rng.choice([0,1,3]),'hN':rng.choice([0,1,3]),'retro':rng.randrange(1,6)}
        a=solve_dp(root,z,MODES['integrated'],price)
        v,seen=exhaustive(root,z,MODES['integrated'],price)
        assert (None if a is None else (a['worst'],a['expected']))==v
        unpruned.append(dict(i=i,value=v,raw_actions=seen));raw+=seen
    # Explicit non-positive cost rule: free redundant use may not give a
    # same-successor tie advantage in the primary menu. Compare to raw actions
    # at two fixed states using exact equality of successor and selected scope.
    checks=0
    for z in (State(),ladder['both_global_full_goal']):
        c=Context(1,2);r=node(c,node(c));price={**COST,'P':0,'N':0,'p':0,'n':0,'broad':0,'hP':0,'hN':0}
        rawacts=raw_menu(c,z,MODES['integrated'],price,())
        optacts=options(r,(),c,z,MODES['integrated'],price,formula,governance(r))
        def rank(a):return (a.total,int(a.sensor!=0)+int(a.usedP is not None)+int(a.usedN is not None))
        for a in optacts:
            assert rank(a)==min(rank(b) for b in rawacts if b.next==a.next)
            checks+=1
    # Distinguish gross inherited value from *net* prior-to-next-project
    # costs, including normal prior service and extra formation expenditure.
    def relaxed(node_):
        return node(replace(node_.ctx,cap=1000),*(relaxed(x) for x in node_.children))
    relaxed_future=relaxed(future)
    future_fresh=compare(relaxed_future,State(),'integrated')
    future_mature=compare(relaxed_future,ladder['both_global_full_goal'],'integrated')
    count+=2
    assert future_fresh is not None and future_mature is not None
    net={'prior_ordinary':prior_direct,'prior_with_formation':bought.total,
         'next_project_empty':future_fresh['worst'],'next_project_mature':future_mature['worst'],
         'total_without_transfer':prior_direct+future_fresh['worst'],
         'total_with_transfer':bought.total+future_mature['worst'],
         'transfer_extra_cost_assumed':0}
    net['break_even_extra_transfer_fee']=net['total_without_transfer']-net['total_with_transfer']
    print('net comparison',net)
    result=dict(prior={'action':asdict(bought),'audited_prior_chain_worst':prior_audit[0],
          'one_prior_service_optimum':prior_direct,'actual_formation_round_cost':bought.total,
          'incremental_vs_same_prior_service':bought.total-prior_direct,
          'assumed_transfer':'same recipient, source epoch and source meaning; design reset; current requalification paid'},
          maturity_ladder=lv, scenario=asdict(future), net_prior_plus_next=net,
          nonanticipation={'robust':serial(robust),'clairvoyant_leaf_solutions':[serial(x) for x in leaf_opt],
             'scenario':asdict(uncertain)},
          withdrawal_infeasible=True,model_change_infeasible=True,
          extra_milp_matches=count,independent_unpruned_matches=6+len(unpruned),
          raw_actions_enumerated=raw,zero_cost_same_successor_checks=checks,unpruned=unpruned)
    
    print('prior optimum',prior_direct,'formation cost',bought.total,'ladder', {k:None if v is None else v['worst'] for k,v in lv.items()})
    print('nonanticipation', [x['worst'] for x in leaf_opt], 'robust infeasible; unpruned',len(unpruned)+6,'raw actions',raw,'zero-cost ties',checks)
    return result


# Repeated adversarial-event viability kernel
"""Exact finite controlled-invariant calculation for repeated changes.
All events are adversarial at each round; no predicted order/finite terminal
retirement. The finite event language and qualification trust are explicit.
"""
from collections import deque

def kernel(events,initials,price=COST):
    # Universe is all states reachable by any legal response from the declared
    # initial states, not states on one favored forecast. No future pruning.
    q=deque(initials);known=set(initials);rows={};edge_count=0
    while q:
        z=q.popleft()
        chains=[]
        for c in events:
            acts=raw_menu(c,z,MODES['integrated'],price,())
            # All possible successor states; guard requires full current
            # service including current/scope qualification and period budget.
            nxt={a.next for a in acts}
            edge_count+=len(nxt)
            chains.append(nxt)
            for x in nxt-known:q.append(x);known.add(x)
        rows[z]=chains
    K=set(known);sizes=[len(K)];status=[[z in K for z in initials]]
    while True:
        L={s for s in K if all(nxt & K for nxt in rows[s])}
        sizes.append(len(L));status.append([z in L for z in initials])
        if L==K:break
        K=L
    # Produce witnesses and verify for every region state and every event.
    witness_count=0
    for z in K:
        for c in events:
            feasible=[a for a in raw_menu(c,z,MODES['integrated'],price,()) if a.next in K]
            assert feasible
            a=min(feasible,key=lambda a:(a.total,repr(a)))
            # Verify selected action without look-ahead, including evidence
            # applicability, semantic oracle, expected architecture and cost.
            assert a.scope==c.Q and a.total<=c.cap and a.sensor in DES_SENSOR[a.design]
            if a.usedN is None:assert a.usedP is None and oracle(7,c.Q,c.n,a.sensor)
            else:assert a.usedP==pkey(c) and covers(a.usedN,c,a.sensor) and oracle(*[c.K,c.Q,c.n,a.sensor])
            assert a.next in K
            witness_count+=1
    return dict(events=[asdict(x) for x in events],initials=[asdict(x) for x in initials],
        reachable_states=len(known),edges=edge_count,elimination_sizes=sizes,
        initial_viability_by_horizon=status,final_initial_viability=status[-1],
        invariant_size=len(K),witnesses_checked=witness_count,
        stabilization_rounds=len(sizes)-1)

def run_continuity():
    # Two goal masks, exact same source/model/recipient. The positive
    # evidence is independently requalified each epoch; the full global
    # theorem remains valid. The initial design is not installed.
    c=Context(1,2,cap=7,n=1)
    broad=nkey(c,1,3,-1,0)
    init=[State(),State(-1,pkey(c),nkey(c,1,2,1,0)),
          State(-1,pkey(c),broad),State(0,pkey(c),broad),State(2,pkey(c),broad),
          State(3,pkey(c),broad)]
    stable=(c,replace(c,Q=3,n=5),replace(c,n=0))
    no_source=replace(c,K=None,source=1,n=5,cap=7)
    conditional_return=replace(c,K=None,source=1,n=5,cap=23)
    # Epoch 0 appears again only if independent current requalification
    # confirms that exact identity. No reactivation on mere cached status.
    suites={
        'stable_scope_horizon_changes':stable,
        'unrecoverable_withdrawal':stable+(no_source,),
        'withdrawal_with_recourse':stable+(conditional_return,),
        'new_source_epoch_under_tight_cap':stable+(replace(c,K=1,source=2,cap=7),),
    }
    results={name:kernel(ev,init) for name,ev in suites.items()}
    assert results['stable_scope_horizon_changes']['final_initial_viability'][2]
    assert not results['stable_scope_horizon_changes']['final_initial_viability'][0]
    assert results['unrecoverable_withdrawal']['invariant_size']==0
    assert not results['new_source_epoch_under_tight_cap']['final_initial_viability'][2]
    for k,v in results.items():print(k,v['elimination_sizes'],v['final_initial_viability'],v['witnesses_checked'])
    return results

