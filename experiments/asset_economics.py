# Fixed toy service thresholds: Q is supplied in each request; proof envelopes
# may be broader than Q, but the optimization cannot alter the request.
"""Generic mathematical benchmark. No domain, client data, or model inference.
Exact rational original Beacon recurrence vs independent exhaustive trajectories.
Offline lifecycle DP vs independent generic MILP; synthetic declared costs.
"""
from fractions import Fraction as F
from itertools import combinations,product
from collections import defaultdict
from functools import lru_cache
from pathlib import Path
import json,random
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix

R=F(8406,29393)
ERRORS=[F(0),F(1,3),F(1,2),F(3,4),F(5,6),F(1),F(4,3)]
SENSORS=[('none',None,0),('wide',F(3,4),2),('medium',F(1,2),4),('fine',F(1,3),10)]
def ints_step(st,a,k):
    d,u,v=st
    return 9600*d, a*u+v+9600*d*k,u+a*v
def residual(n):
    d,u,v=(1,0,0)
    for _ in range(n):d,u,v=ints_step((d,u,v),1201,2)
    return F(1201*u+v,9600*d)
def code_set(K):return [k for k in range(3) if K>>k&1]
def qs(Q):return [q for q in range(2) if Q>>q&1]
def gv(k,Q):return tuple(k<=q for q in qs(Q))
def min_gap(K,Q,n):
    if K==0 or Q==0:raise ValueError('nonempty domain and target required')
    return min((F(l-k)-residual(n) for k,l in combinations(code_set(K),2) if gv(k,Q)!=gv(l,Q)),default=None)
def usable(gap,e):return gap is None or (e is not None and 2*e<gap)
def cheapest(gap,direct_price=10):
    return min((price if name!='fine' else direct_price,name) for name,e,price in SENSORS if usable(gap,e))
# Independent generic comparator: physical signed coordinates, explicit paths
# no extremizer proof, no call to residual/ints_step or min_gap.
def physical(s,a,k):
    x,y=s
    return (a*x-y)/9600+k,(-x+a*y)/9600
def gap_sorted(xs,ys):
    # Exact minimum distance between any pair of distinct labeled observations.
    i=j=0;d=None
    while i<len(xs) and j<len(ys):
        v=abs(xs[i]-ys[j]);d=v if d is None else min(d,v)
        if v==0:return v
        if xs[i]<ys[j]:i+=1
        else:j+=1
    return d

def enumerate_exact(limit=5):
    states=[(F(0),F(0))];rows=[];allgaps={};tests=0;boundary=0
    wide_only=0;ambiguous=0;phantom=0
    for n in range(limit+1):
        values={k:[] for k in range(3)}
        for s in states:
            for a,k in product((1200,1201),range(3)):
                x,y=physical(s,a,k);values[k].append(x)
                # Independently check both governed half-grid thresholds.
                for q in range(2):
                    assert (max(abs(x),abs(y))<=F(2*q+1,2))==(k<=q)
                    tests+=1
        sortedvals={k:sorted(set(v)) for k,v in values.items()}
        for k,v in sortedvals.items():
            assert v[0]==k and v[-1]==k+residual(n)
        pairs={(k,l):gap_sorted(sortedvals[k],sortedvals[l]) for k,l in combinations(range(3),2)}
        for K in range(1,8):
            for Q in range(1,4):
                g=min((pairs[k,l] for k,l in combinations(code_set(K),2) if gv(k,Q)!=gv(l,Q)),default=None)
                assert g==min_gap(K,Q,n)
                allgaps[(n,K,Q)]=g
                es=sorted(set(ERRORS+([] if g is None else [g/2,g/2-F(1,10**8),g/2+F(1,10**8)])))
                for e in [None]+es:
                    # Check exact conflict against explicit observed values via
                    # independent closest-pair result. e=None means no observation.
                    actual=(g is None or (e is not None and g>2*e))
                    assert actual==usable(min_gap(K,Q,n),e);tests+=1
                    if g is not None and e==g/2:
                        # Construct actual attained endpoints and a common report.
                        k,l=next((k,l) for k,l in combinations(code_set(K),2) if gv(k,Q)!=gv(l,Q) and pairs[k,l]==g)
                        u=sortedvals[k][-1];v=sortedvals[l][0];r=(u+v)/2
                        assert abs(r-u)==e and abs(r-v)==e and gv(k,Q)!=gv(l,Q)
                        boundary+=1
                if usable(g,F(3,4)) and not usable(min_gap(7,Q,n),F(3,4)):wide_only+=1
                if g is not None:ambiguous+=1
                # Global all-horizon enclosure may be conservative relative to
                # the exact finite-horizon threshold; test at actual boundary.
                global_gap=min((F(l-k)-R for k,l in combinations(code_set(K),2) if gv(k,Q)!=gv(l,Q)),default=None)
                if g is not None and g>global_gap:
                    e=(g+global_gap)/4
                    assert usable(g,e) and not usable(global_gap,e);phantom+=1
        rows.append({'prior_steps':n,'paths':len(states)*6,'distinct_reports_by_code':[len(sortedvals[k]) for k in range(3)],'residual':str(residual(n)),
           'residual_float':float(residual(n)),'adjacent_error_supremum':str((1-residual(n))/2),
           'two_step_error_supremum':str((2-residual(n))/2)})
        if n<limit:
            states=[physical(s,a,k) for s in states for a,k in product((1200,1201),range(3))]
    return allgaps,{'horizons':rows,'threshold_and_precision_checks':tests,'boundary_counterexamples':boundary,
       'wider_sensor_conditioned_cases':wide_only,'mixed_goal_domains':ambiguous,
       'finite_horizon_more_permissive_than_global_envelope_cases':phantom,
       'global_residual_bound':str(R),'empty_domain_rejected':True}

def interval_comparator(limit=128):
    # Independent standard box propagation, using general corner evaluation
    # for each affine map, not the specialized upper-state recurrence or gap.
    # For this signed monotone system extrema of x and y share attainable
    # histories. Endpoint witnesses are computed by physical() only.
    box=(F(0),F(0),F(0),F(0));lo_w=(F(0),F(0));hi_w=(F(0),F(0))
    calls=0;checks=0
    for n in range(limit+1):
        for k in range(3):
            xl,xh,yl,yh=box
            points=[physical((x,y),a,k) for x,y,a in product((xl,xh),(yl,yh),(1200,1201))]
            calls+=len(points)
            low=min(x for x,y in points);high=max(x for x,y in points)
            lo=physical(lo_w,1200,k)[0];hi=physical(hi_w,1201,k)[0]
            assert low==lo==k and high==hi==k+residual(n)
            checks+=1
        xl,xh,yl,yh=box
        pts=[physical((x,y),a,k) for x,y,a,k in product((xl,xh),(yl,yh),(1200,1201),(0,2))]
        calls+=len(pts)
        box=min(x for x,y in pts),max(x for x,y in pts),min(y for x,y in pts),max(y for x,y in pts)
        lo_w=physical(lo_w,1200,0);hi_w=physical(hi_w,1201,2)
        assert box==(lo_w[0],hi_w[0],hi_w[1],lo_w[1])
    return {'max_prior_steps':limit,'endpoint_pairs_checked':checks,'corner_evaluations':calls,
      'attainment_witness_checks':checks,'same_exact_endpoints':True,
      'complexity':'both specialized recurrence and standard box propagation are linear in the fixed horizon (arithmetic operations, not bit complexity)'}

# Request: current externally proposed domain K; not a qualified fact until P
# is acquired or requalified. K=None means no current domain evidence.
# Q is authorized target subset. All methods preserve it, never select by cost.
# Positive key binds source version, recipient, K. Negative theorem is a
# recipient-qualified proof asset for K and a goal envelope (per n/model).
# A broader Q certificate contains both exact separation bounds; can deliver
# a narrower Q without using a broader obligation as the current goal.
def request(K,Q,version='v0',recipient='r0',model='m0',steps=5):
    assert K is None or 1<=K<=7
    assert 1<=Q<=3
    return (K,Q,version,recipient,model,steps)

def plans(req,prices,gaps=None):
    K,Q,v,r,m,n=req
    gap=lambda k,q: min_gap(k,q,n) if gaps is None else gaps[n,k,q]
    dc,ds=cheapest(gap(7,Q),prices['D'])
    out=[{'sensor':ds,'sensor_cost':dc,'assets':(), 'mask':0}]
    if K is None:return out
    sc,ss=cheapest(gap(K,Q),prices['D'])
    for envelope in (1,2,3):
        if envelope&Q!=Q:continue
        P=('P',v,r,m,K) # claim's semantic model binding required
        N=('N',r,m,n,K,envelope)
        out.append({'sensor':ss,'sensor_cost':sc,'assets':(P,N),'mask':envelope})
    return out

def asset_costs(key,c):
    if key[0]=='P':return c['P'],c['p'],c['hP']
    return c['N']+(c['wider'] if key[-1]==3 else 0),c['n'],c['hN']
def eligible(key,features):return features[0] if key[0]=='P' else features[1]
def prep(reqs,c,gaps):
    ps=[plans(r,c,gaps) for r in reqs]
    future=[frozenset() for _ in ps];seen=set()
    for t in reversed(range(len(ps))):
        future[t]=frozenset(seen)
        seen.update(a for p in ps[t] for a in p['assets'])
    return ps,future

def dp(reqs,c,features,gaps=None,caps=None):
    ps,future=prep(reqs,c,gaps)
    # Complete finite state DAG; exhaustive choices of all retained useful asset
    # subsets. Nonnegative holding cost and no proactive purchase. Discarding
    # keys unused in any future epoch cannot make an optimum worse.
    states={frozenset():(0,[])};visited=0
    for t,opts in enumerate(ps):
        nxt={}
        for stock,(total,hist) in states.items():
            for p in opts:
                used=frozenset(p['assets'])
                cost=p['sensor_cost']+sum(asset_costs(a,c)[a in stock] for a in used)
                can=sorted(a for a in (stock|used)&future[t] if eligible(a,features))
                for bits in range(1<<len(can)):
                    carry=frozenset(a for i,a in enumerate(can) if bits>>i&1)
                    fee=cost+sum(asset_costs(a,c)[2] for a in carry)
                    visited+=1
                    if caps is not None and fee>caps[t]:continue
                    z=total+fee
                    trace=hist+[{'cost':fee,'sensor':p['sensor'],'proof_mask':p['mask'],
                        'fresh':len(used-stock),'reused':len(used&stock),'retained':len(carry),
                        'used_keys':sorted(used),'retained_keys':sorted(carry)}]
                    if carry not in nxt or z<nxt[carry][0]:nxt[carry]=(z,trace)
        states=nxt
        if not states:return None
    cost,hist=min(states.values(),key=lambda p:p[0])
    return {'cost':cost,'trace':hist,'transitions_examined':visited}
class Problem:
    def __init__(self):self.c=[];self.lb=[];self.ub=[];self.rows=[];self.lo=[];self.hi=[]
    def var(self,c=0,hi=1):
        i=len(self.c);self.c.append(c);self.lb.append(0);self.ub.append(hi);return i
    def row(self,d,lo=-np.inf,hi=np.inf):
        self.rows.append(d);self.lo.append(lo);self.hi.append(hi)
    def solve(self):
        rr=[];cc=[];vv=[]
        for i,row in enumerate(self.rows):
            for j,v in row.items():rr.append(i);cc.append(j);vv.append(v)
        m=coo_matrix((vv,(rr,cc)),shape=(len(self.rows),len(self.c))).tocsc()
        r=milp(np.array(self.c),integrality=np.ones(len(self.c)),bounds=Bounds(self.lb,self.ub),
          constraints=LinearConstraint(m,self.lo,self.hi),options={'mip_rel_gap':0,'time_limit':30})
        if r.status==2:return None
        assert r.status==0,(r.status,r.message)
        assert abs(r.fun-round(r.fun))<1e-6
        return round(r.fun)

def generic_milp(reqs,c,features,oracle,caps=None):
    # Independent time-indexed 0-1 formulation using the exact exhaustive
    # trajectory oracle. No call to DP, no copied state transitions/results.
    ps,future=prep(reqs,c,oracle);p=Problem();prev={}
    keys=sorted({a for opts in ps for plan in opts for a in plan['assets']})
    for t,opts in enumerate(ps):
        x=[p.var(o['sensor_cost']) for o in opts]
        p.row({j:1 for j in x},1,1)
        carry={};period={j:o['sensor_cost'] for j,o in zip(x,opts)}
        for a in keys:
            build,reuse,hold=asset_costs(a,c)
            assert build>=reuse
            use=p.var(reuse);fresh=p.var(build-reuse)
            p.row({use:1,**{j:-1 for j,o in zip(x,opts) if a in o['assets']}},0,0)
            present={} if a not in prev else {prev[a]:-1}
            p.row({use:1,fresh:-1,**present},hi=0)
            p.row({fresh:1,use:-1},hi=0)
            if a in prev:p.row({fresh:1,prev[a]:1},hi=1)
            z=p.var(hold,hi=int(eligible(a,features) and a in future[t]));carry[a]=z
            p.row({z:1,use:-1,**present},hi=0)
            period.update({use:reuse,fresh:build-reuse,z:hold})
        if caps is not None:p.row(period,hi=caps[t])
        prev=carry
    return p.solve()

COST={'D':10,'P':8,'N':8,'p':1,'n':1,'hP':0,'hN':0,'wider':2}
FEATURES=[(False,False),(True,False),(False,True),(True,True)]
def audit_trace(reqs,c,features,oracle,caps,result):
    """Independent replay against exact trajectory oracle; no optimization."""
    if result is None:return 0
    stock=set();total=0;count=0
    for t,(req,entry) in enumerate(zip(reqs,result['trace'])):
        K,Q,v,r,m,n=req
        used={tuple(a) for a in entry['used_keys']};carry={tuple(a) for a in entry['retained_keys']}
        sensor=[(e,p if name!='fine' else c['D']) for name,e,p in SENSORS if name==entry['sensor']]
        assert len(sensor)==1;err,base=sensor[0]
        if used:
            assert K is not None and len(used)==2
            pos=next(a for a in used if a[0]=='P');neg=next(a for a in used if a[0]=='N')
            assert pos==('P',v,r,m,K)
            assert neg==('N',r,m,n,K,entry['proof_mask'])
            assert entry['proof_mask']&Q==Q
            assert usable(oracle[n,K,Q],err)
        else:
            assert entry['proof_mask']==0 and usable(oracle[n,7,Q],err)
        assert carry<=stock|used and all(eligible(a,features) for a in carry)
        cost=base+sum(asset_costs(a,c)[a in stock] for a in used)+sum(asset_costs(a,c)[2] for a in carry)
        assert cost==entry['cost'] and (caps is None or cost<=caps[t])
        assert entry['fresh']==len(used-stock) and entry['reused']==len(used&stock) and entry['retained']==len(carry)
        stock=carry;total+=cost;count+=1
    assert total==result['cost'] and count==len(reqs)
    return count

def analyze(reqs,c,oracle,caps=None,detail=False):
    vals=[];traces=[];vis=0;audits=0
    for f in FEATURES:
        result=dp(reqs,c,f,None,caps)
        alt=generic_milp(reqs,c,f,oracle,caps)
        assert (None if result is None else result['cost'])==alt
        audits+=audit_trace(reqs,c,f,oracle,caps,result)
        vals.append(alt)
        traces.append(None if result is None else result['trace'])
        vis+=0 if result is None else result['transitions_examined']
    interaction=None if any(v is None for v in vals) else vals[1]+vals[2]-vals[0]-vals[3]
    assert vals[3] is None or all(v is None or v>=vals[3] for v in vals)
    return {'costs':vals,'interaction':interaction,'dp_transitions':vis,'audited_periods':audits,
       **({'traces':traces,'requests':reqs,'prices':c,'caps':caps} if detail else {})}

def run():
    oracle,precision=enumerate_exact()
    # Actual test: empty impossible envelope is not a PASS or free proof.
    try:min_gap(0,1,5);raise AssertionError('empty scope accepted')
    except ValueError:pass
    two=[request(1,1)]*2
    demos={
      'joint_option_activated':analyze(two,COST,oracle,detail=True),
      'joint_option_blocked_by_peak':analyze(two,COST,oracle,caps=[10,10],detail=True),
      'insufficient_peak_even_for_direct':analyze(two,COST,oracle,caps=[8,8],detail=True),
      'no_scope_reduction_possible':analyze([request(7,3)]*4,COST,oracle,detail=True),
      'proof_reuse_fresh_source':analyze([request(1,1,version=f'v{i}') for i in range(5)],COST,oracle,detail=True),
      'withdrawal_and_reactivation':analyze([request(1,1),request(1,1),request(None,1,'revoked'),request(1,1,'v1'),request(5,1,'v2'),request(5,2,'v2'),request(1,2,'v1'),request(1,1,'v1')],COST,oracle,detail=True),
      'new_recipient_model':analyze([request(1,1),request(1,1),request(1,1,recipient='r1'),request(1,1,recipient='r1'),request(1,1,recipient='r1',model='m1'),request(1,1,recipient='r1',model='m1')],COST,oracle,detail=True),
      'wide_sensor':analyze([request(5,3)]*6,COST,oracle,detail=True),
      'goal_reactivation':analyze([request(3,2),request(3,2),request(3,1),request(3,3),request(3,2)]*2,COST,oracle,detail=True),
      'asset_maintenance_dominates':analyze(two,{**COST,'hP':5,'hN':5},oracle,detail=True),
      'low_proof_cost_no_complementarity':analyze(two,{**COST,'P':2,'N':2},oracle,detail=True)}
    assert demos['joint_option_activated']['costs']==[20,20,20,18]
    assert demos['joint_option_blocked_by_peak']['costs']==[20]*4
    assert demos['insufficient_peak_even_for_direct']['costs']==[None]*4
    # Grid across proof construction, qualification, storage and horizons; same
    # schedule for all four methods; not an empirical distribution of firms.
    rng=random.Random(20261223);sweep=[]
    for i in range(64):
        T=rng.randint(2,7)
        c={'D':rng.choice([6,10,14]),'P':rng.randint(3,12),'N':rng.randint(3,12),
           'p':rng.randint(0,2),'n':rng.randint(0,2),'hP':rng.randint(0,2),'hN':rng.randint(0,2),
           'wider':rng.randint(0,3)}
        req=[]
        K=1 if i%4==0 else rng.choice(range(1,8));Q=1;v=0;r=0;m=0
        for t in range(T):
            if i%4 and rng.random()<.25:K=rng.choice(range(1,8));v+=1
            if i%4 and rng.random()<.22:Q=rng.choice([1,2,3])
            if i%4 and rng.random()<.12:r=1-r
            if i%4 and rng.random()<.08:m+=1
            req.append(request(K if rng.random()>.08 else None,Q,str(v),str(r),str(m)))
        x=analyze(req,c,oracle);sweep.append({'i':i,'costs':x['costs'],'interaction':x['interaction'],
          'requests':req,'prices':c,'dp_transitions':x['dp_transitions'],'audited_periods':x['audited_periods']})
    pos=sum(x['interaction']>0 for x in sweep)
    zero=sum(x['interaction']==0 for x in sweep)
    neg=sum(x['interaction']<0 for x in sweep)
    strict=sum(x['costs'][3]<min(x['costs'][1:3]) for x in sweep)
    print('precision',precision);print('demos', {k:v['costs'] for k,v in demos.items()});print('sweep',pos,zero,neg,strict)
    out={'precision':precision,'generic_interval_comparator':interval_comparator(),'demos':demos,'sweep':sweep,'summary':{
        'sweep_scenarios':len(sweep),'independent_exact_solver_matches':4*(len(sweep)+len(demos)),
        'independent_plan_epoch_replays':sum(x['audited_periods'] for x in sweep)+sum(x['audited_periods'] for x in demos.values()),
        'positive_interaction':pos,'zero_interaction':zero,'negative_interaction':neg,
        'strictly_better_than_single_features':strict,
        'scope':'synthetic finite math; integer cost model not field measurements; identical capabilities generic MILP matches',
        'positive_asset':'current domain evidence and reusable recipient qualification',
        'negative_asset':'conditional sufficient observation certificate including exact cross-class gap'}}
    return out

