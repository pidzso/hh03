# Section 9: finds the second further case tree for seven candidates (Paley tournament) over all 4096 quadrant patterns, without symmetries.
# Branching inside a pattern: the norm order of one pair, or the option of one ordered pair; the split is chosen by the mass it removes from the
# current optimal voter measure. Linear programs run in floating point, certificates are tested in integers. seven_second_verify.py checks the tree.
# usage: python seven_second_search.py [output file]
# Tree file: pattern (quadrants 0..3 of the candidates 1..6; candidate 0 is in Q1 = 0) -> null (contradictory) or a tree: ["L", weights],
# ["N", a, b, [[[c, d], tree], ...]] with |c|<|d|, ["O", c, d, [[option, tree], ...]] with option "2", "3", "4" for the arms of Fact 3 and
# [axis, sign] for the half-plane of Table 4 that contains the voters nearer to d than to c, ["X", a, b] if both norm orders are contradictory.
import sys,itertools,json,numpy as np
import seven_second_lib as M
from scipy.optimize import linprog
n=7
beats,bef,A,Af=M.beats,M.bef,M.A,M.Af
class S:
    __slots__=('q','near','opt','ok','quad','seq','cuts')
    def copy(s):
        t=S();t.q=s.q;t.quad=s.quad;t.near=s.near.copy();t.opt=dict(s.opt);t.ok=s.ok.copy();t.cuts=s.cuts;t.seq=None;return t
def order(t,c,d):
    """add |c|<|d| with transitive closure and all consequences; False when impossible"""
    todo=[(a,b) for a in range(n) for b in range(n) if (a==c or t.near[a,c]) and (b==d or t.near[d,b]) and not t.near[a,b]]
    for a,b in todo:
        if a==b or t.near[b,a]: return False
        t.near[a,b]=True
        if not M.relate(t,a,b): return False
    return True
def start(q):
    t=S();t.q=q;t.quad=dict(enumerate(q));t.near=np.zeros((n,n),bool);t.opt={};t.ok=np.ones((4,5040),bool);t.cuts=None;t.seq=None
    for d in range(1,n):
        if not order(t,0,d): return None
    for a in range(n):
        for b in range(n):
            if a!=b and q[a]==q[b] and beats[a][b] and not t.near[a,b] and not order(t,a,b): return None
    return t
def lp(t):
    """value, weights L, and the optimal measure (rows: quadrant, ranking, mass)"""
    ok=t.ok;cuts=[[c for c in s if ok[v][c]] for v,s in enumerate(t.cuts)] if t.cuts else [[],[],[],[]]
    for v in range(4):
        if not cuts[v]: cuts[v]=[int(np.nonzero(ok[v])[0][0])]
    e=np.zeros((1,26));e[0,:21]=1;c=np.zeros(26);c[25]=1
    while True:
        own=[(v,i) for v in range(4) for i in cuts[v]]
        G=np.zeros((len(own)+2,26));G[:-2,:21]=Af[[i for v,i in own]];G[np.arange(len(own)),[21+v for v,i in own]]=-1
        G[-2,21]=G[-2,23]=G[-1,22]=G[-1,24]=1;G[-2:,25]=-1
        s=linprog(c,A_ub=G,b_ub=np.zeros(len(G)),A_eq=e,b_eq=[1],bounds=(0,None),method='highs-ds')
        L=np.maximum(s.x[:21],0);val=Af@L;new=0
        for v in range(4):
            w=np.where(ok[v],val,-1);top=np.argpartition(-w,12)[:12]
            for i in top:
                if w[i]>s.x[21+v]+1e-9: cuts[v].append(int(i));new+=1
        if not new: break
    t.cuts=cuts;y=-s.ineqlin.marginals[:-2]
    return s.x[25]/2,L,[(v,i,m) for (v,i),m in zip(own,y) if m>1e-9]
stat=dict(patterns=0,impossible=0,nodes=0,leaves=0,lps=0,poolhits=0,open=0);mx=0;ex=None;hist={}
def removed(t,ch,mu): return sum(m for v,i,m in mu if not ch.ok[v][i])
def rec(t):
    global mx,ex
    stat['nodes']+=1
    L=M.trypool(t.ok)
    if L is not None: stat['poolhits']+=1
    else:
        stat['lps']+=1;v,Lf,mu=lp(t)
        if v<=0.5+1e-7:
            L=M.rounds(t.ok,Lf)
            if L is not None:
                M.pool.append(L);M.poolM=np.concatenate([M.poolM,(A@L)[:,None]],1);M.poolS=np.append(M.poolS,int(L.sum()))
    if L is not None:
        stat['leaves']+=1;return ['L',[int(x) for x in L]]
    best=None
    for a in range(n):
        for b in range(a+1,n):
            if t.near[a,b] or t.near[b,a]:
                k=(a,b) if t.near[a,b] else (b,a);o=t.opt[k]
                if not isinstance(o,list): continue
                ch=[]
                for x in o:
                    u=t.copy();M.setopt(u,k[0],k[1],x);ch.append((x,u))
                tag=['O',k[0],k[1]]
            else:
                ch=[]
                for c,d in ((a,b),(b,a)):
                    u=t.copy()
                    if order(u,c,d): ch.append(((c,d),u))
                tag=['N',a,b]
                if not ch: return ['X',a,b]
            r=sorted(removed(t,u,mu) for x,u in ch);key=(r[0],sum(r)/len(r))
            if best is None or key>best[0]: best=(key,tag,ch)
    if best is None:
        stat['open']+=1
        if v>mx: mx=v;ex=(t.q,[(a,b) for a in range(n) for b in range(n) if t.near[a,b]],{k:x for k,x in t.opt.items()})
        return ['OPEN',v]
    return best[1]+[[[x if isinstance(x,str) else list(x),rec(u)] for x,u in best[2]]]
if __name__=='__main__':
    print('without any geometry the linear program has the value %.6f (11/21 = %.6f), so the facts are needed'%(M.lp(M.Node())[0],11/21),flush=True)
    tree={}
    for q in itertools.product(range(4),repeat=6):
        t=start((0,)+q)
        if t is None: stat['impossible']+=1;tree[''.join(map(str,q))]=None;continue
        stat['patterns']+=1;tree[''.join(map(str,q))]=rec(t)
    print('patterns',stat['patterns'],'contradictory at once',stat['impossible'],'leaves with certificates',stat['leaves'],'open leaves',stat['open'],'linear programs',stat['lps'])
    if len(sys.argv)>1: json.dump(tree,open(sys.argv[1],'w'))
    print('EQUAL TO trees_seven/second.json' if json.loads(json.dumps(tree))==json.load(open('trees_seven/second.json')) else 'another tree than trees_seven/second.json')
