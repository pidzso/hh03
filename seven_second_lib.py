# Library of seven_second_search.py: options of Table 4, their consequences for the rankings of the voters, linear programs, certificates.
# Facts used: Lemma 7.4 with Table 4; Fact 1; and for candidates in different arms of c Facts 1 and 4 (P24, P23, P34 below).
import os
os.environ['OMP_NUM_THREADS']='1';os.environ['OPENBLAS_NUM_THREADS']='1'
import itertools,numpy as np
from scipy.optimize import linprog
n=7
beats=[[(j-i)%7 in (1,2,4) for j in range(n)] for i in range(n)]
P=np.array(list(itertools.permutations(range(n))),dtype=np.int8)
pos=np.empty_like(P); pos[np.arange(len(P))[:,None],P]=np.arange(n,dtype=np.int8)
bef=[[pos[:,d]<pos[:,c] for c in range(n)] for d in range(n)]
pairs=list(itertools.combinations(range(n),2))
f=[next(d for d in range(n) if beats[d][a] and beats[d][b]) for a,b in pairs]
A=np.stack([bef[d][a]&bef[d][b] for d,(a,b) in zip(f,pairs)],1).astype(np.int64)
Af=A.astype(float)
Q=[(1,1),(-1,1),(-1,-1),(1,-1)]
class Node:
    __slots__=('seq','quad','opt','ok','cuts')
    def __init__(s): s.seq=[];s.quad={};s.opt={};s.ok=np.ones((4,len(P)),bool);s.cuts=None
    def copy(s):
        t=Node();t.seq=s.seq[:];t.quad=dict(s.quad);t.opt=dict(s.opt);t.ok=s.ok.copy();t.cuts=s.cuts;return t
def options(c,d,qc,qd):
    """c nearer to 0 than d. (axis,sign): {d<c} lies in that median half-plane; '2','3','4': d in that arm of c"""
    sx,sy=Q[qc];r=(sx*Q[qd][0],sy*Q[qd][1])
    hp={(1,1):[(0,sx),(1,sy)],(-1,-1):[(0,-sx),(1,-sy)],(1,-1):[(0,sx),(1,-sy)],(-1,1):[(0,-sx),(1,sy)]}[r]
    arm={(1,1):[],(-1,-1):['3'],(1,-1):['4'],(-1,1):['2']}[r]
    if beats[d][c]: return arm    # half-plane options give mass exactly 1/2
    return hp+arm
def setopt(nd,c,d,o):
    nd.opt[(c,d)]=o
    if isinstance(o,tuple):
        for v in range(4):
            if Q[v][o[0]]!=o[1]: nd.ok[v]&=~bef[d][c]
        return
    sx,sy=Q[nd.quad[c]]
    for e in range(n):
        o2=nd.opt.get((c,e))
        if e==d or not isinstance(o2,str) or o2==o: continue
        k='P'+''.join(sorted(o+o2))
        for v in range(4):
            x,y=Q[v]
            good={'P24':x==-sx and y==-sy,'P23':x==-sx,'P34':y==-sy}[k]
            if not good: nd.ok[v]&=~(bef[d][c]&bef[e][c])
def relate(nd,c,d):
    os_=options(c,d,nd.quad[c],nd.quad[d])
    if not os_: return False
    nd.ok[(nd.quad[d]+2)%4]&=~bef[d][c]
    if len(os_)==1: setopt(nd,c,d,os_[0])
    else: nd.opt[(c,d)]=os_                              # a list = undecided
    return True
pool=[np.ones(21,dtype=np.int64)];poolM=(A@np.array(pool).T);poolS=np.array([21])
def exact(ok,L):
    s=int(L.sum());val=A@L
    u=[int(val[ok[v]].max()) for v in range(4)]
    return s>0 and u[0]+u[2]<=s and u[1]+u[3]<=s
def trypool(ok):
    u=[poolM[ok[v]].max(0) for v in range(4)]
    g=np.nonzero((u[0]+u[2]<=poolS)&(u[1]+u[3]<=poolS))[0]
    return pool[g[0]] if len(g) else None
def lp(nd):
    ok=nd.ok
    cuts=[set(c for c in s if ok[v][c]) for v,s in enumerate(nd.cuts)] if nd.cuts else [set() for _ in range(4)]
    for v in range(4):
        if not cuts[v]: cuts[v].add(int(np.nonzero(ok[v])[0][0]))
    while True:
        rows=[]
        for v in range(4):
            M=np.zeros((len(cuts[v]),26));M[:,:21]=Af[list(cuts[v])];M[:,21+v]=-1;rows.append(M)
        z=np.zeros((2,26));z[0,21]=z[0,23]=z[1,22]=z[1,24]=1;z[:,25]=-1;rows.append(z)
        G=np.concatenate(rows);c=np.zeros(26);c[25]=1;e=np.zeros((1,26));e[0,:21]=1
        s=linprog(c,A_ub=G,b_ub=np.zeros(len(G)),A_eq=e,b_eq=[1],bounds=(0,None),method='highs-ds')
        L=np.maximum(s.x[:21],0);val=Af@L;new=0
        for v in range(4):
            idx=np.nonzero(ok[v])[0];w=val[idx]
            for i in np.argsort(-w)[:8]:
                if w[i]>s.x[21+v]+1e-9 and int(idx[i]) not in cuts[v]: cuts[v].add(int(idx[i]));new+=1
        if not new: break
    nd.cuts=cuts
    return s.x[25]/2,L
def rounds(ok,L):
    m=L.max()
    for N in list(range(1,121))+[1000,10**4,10**6]:
        I=np.rint(L/m*N).astype(np.int64)
        if exact(ok,I): return I
    return None
