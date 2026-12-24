# Section 7.2: exact check of every excluded entry of data/types.json, and of the quadrants in Table 4.
# A system {strict forms > 0, weak forms >= 0} has no solution if a nonnegative combination of the forms, not all weights of strict forms 0, vanishes.
# The weights are found by linear programming, rounded to fractions, and the combination is checked with fractions.
# usage: python types_first_certify.py [control]      With "control" one allowed entry is called excluded; the run must report FAILS.
# Encoding of the table: 432 numbers. The entry (4*qd+qe)*27+9*x+3*y+z belongs to the type of (c,d,e) with |c|<|d|<|e| and c turned into Q1:
# qd, qe = quadrants of d and e (0..3 for Q1..Q4), x, y = options of d and e relative to c, z = option of e relative to d after turning d into Q1.
# Bit 6*v+k is 1 if a voter in quadrant v can have the ranking number k of (c,d,e), in the order cde, ced, dce, dec, ecd, edc.
# Options (Table 4) of d relative to c, with s=|c|, w=c_x-c_y, U=d_x+d_y, W=d_x-d_y:
#  d in Q1: 0: d_y-c_y>|d_x-c_x|   1: d_x-c_x>|d_y-c_y|        d in Q3: 0: W<-s  1: W>s  2 (arm): |W|<s
#  d in Q2: 0: U>s  1: U<-w  2 (arm): -w<U<s                    d in Q4: 0: U>s  1: U<w  2 (arm): w<U<s
import numpy as np, itertools, json, sys
from fractions import Fraction as F
from scipy.optimize import linprog
control=sys.argv[1:]==['control'];SG=[(1,1),(-1,1),(-1,-1),(1,-1)]
def turn(p,k):
    x,y=p
    for _ in range(k): x,y=y,-x
    return x,y
def opt(c,d,rel,o):
    a,b=c;x,y=d;s=a+b;w=a-b;U=x+y;W=x-y
    return {(0,0):[y-b-x+a,y-b+x-a],(0,1):[x-a-y+b,x-a+y-b],(2,0):[-W-s],(2,1):[W-s],(2,2):[s-W,s+W],
            (1,0):[U-s],(1,1):[-w-U],(1,2):[U+w,s-U],(3,0):[U-s],(3,1):[w-U],(3,2):[U-w,s-U]}[rel,o]
no=lambda r:2 if r==0 else 3
stat=dict(systems=0)
def empty(strict,weak):
    stat['systems']+=1
    A=np.array(strict+weak).T;ns=len(strict)
    e=np.r_[np.ones(ns),np.zeros(len(weak))]
    r=linprog(np.ones(A.shape[1]),A_eq=np.vstack([A,e]),b_eq=np.r_[np.zeros(A.shape[0]),1],bounds=(0,None),method='highs-ds')
    if r.x is None: return False
    for D in (1,12,60,5040,10**6):
        l=[F(float(z)).limit_denominator(D) for z in r.x]
        if min(l)>=0 and sum(l[:ns])>0 and all(sum(int(A[i,j])*l[j] for j in range(len(l)) if l[j])==0 for i in range(A.shape[0])): return True
    return False
def need(ok,where):
    if not ok: print('FAILS: no rational certificate for',*where);sys.exit(1)
def norm(p,q): return SG[q][0]*p[0]+SG[q][1]*p[1]
def inq(p,q): return [SG[q][0]*p[0],SG[q][1]*p[1]]
def farther(v,near,far_):
    """|v-near|<|v-far_| : over the 4 sign patterns of v-far_, (strict forms, weak forms)"""
    for s in itertools.product((1,-1),repeat=2):
        z=[s[0]*(v[0]-far_[0]),s[1]*(v[1]-far_[1])]
        yield z,[z[0]+z[1]-t1*(v[0]-near[0])-t2*(v[1]-near[1]) for t1 in (1,-1) for t2 in (1,-1)]
# pairs: options cover all cases and {d<c} lies in the stated quadrants
I=np.eye(6,dtype=int);c,d,v=I[0:2],I[2:4],I[4:6]
AL={(0,0):{0,1},(0,1):{0,3},(2,0):{1,2},(2,1):{2,3},(2,2):{1,2,3},(1,0):{0,1},(1,1):{1,2},(1,2):{0,1,2},(3,0):{0,3},(3,1):{2,3},(3,2):{0,2,3}}
for (r,o),al in AL.items():
    for qv in range(4):
        if qv in al: continue
        base=inq(c,0)+inq(d,r)+inq(v,qv)+[norm(d,r)-norm(c,0)]+opt(c,d,r,o)
        for w,s in farther(v,d,c): need(empty(base+s,w),('Table 4',r,o,qv))
print('quadrants of Table 4: linear systems with a rational certificate',stat['systems'],flush=True)
stat['systems']=0;T=json.load(open('data/types.json'))
if control: T[0]&=T[0]-1
I=np.eye(8,dtype=int);c,d,e,v=I[0:2],I[2:4],I[4:6],I[6:8];P=[c,d,e];PER=list(itertools.permutations(range(3)));nf=nt=ni=nn=0
for qd in range(4):
    for qe in range(4):
        for x,y,z in itertools.product(range(no(qd)),range(no(qe)),range(no((qe-qd)%4))):
            ms=T[(qd*4+qe)*27+x*9+y*3+z];nt+=1;ni+=ms==0
            ty=inq(c,0)+inq(d,qd)+inq(e,qe)+[norm(d,qd)-norm(c,0),norm(e,qe)-norm(d,qd)]+opt(c,d,qd,x)+opt(c,e,qe,y)+opt(turn(d,qd),turn(e,qd),(qe-qd)%4,z)
            if ms==0 :
                # impossible type: usually already without voter
                A=[np.array(f) for f in ty]
                if empty(A,[]): nf+=24;nn+=1;continue
            for b in range(24):
                if ms>>b&1: continue
                nf+=1;qv,k=divmod(b,6);p1,p2,p3=[P[i] for i in PER[k]];bs=ty+inq(v,qv)
                for w2,s2 in farther(v,p1,p2):
                    D2=w2[0]+w2[1]
                    for sg in itertools.product((1,-1),repeat=2):
                        w3=[sg[0]*(v[0]-p3[0]),sg[1]*(v[1]-p3[1])]
                        need(empty(bs+s2+[w3[0]+w3[1]-D2],w2+w3),('entry',qd,qe,x,y,z,b))
print('types',nt,'with all entries excluded',ni,'(of these',nn,'contradictory without a voter); excluded entries certified',nf,'; linear systems with a rational certificate',stat['systems'])
# Fact 4 of Section 6 and the two other pairs of arms of c, for both orders of the norms, read off the table
J={(1,3):{2},(1,2):{1,2},(2,3):{2,3}}
for (a,b),al in J.items():
    for q1,q2 in ((a,b),(b,a)):
        for z in range(3):
            ms=T[(q1*4+q2)*27+2*9+2*3+z]
            for bt in range(24):
                if ms>>bt&1:
                    qv,k=divmod(bt,6)
                    if PER[k][2]==0: need(qv in al,('two arms',q1,q2,z,bt))
print('two candidates in different arms of c: voters who prefer both to c only in the quadrants of Fact 4 and Fact 1')
print('ALL EXCLUSIONS CERTIFIED')
