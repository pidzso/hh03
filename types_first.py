# Section 7.2: the table of the types of three candidates, first computation (search). Allowed entries are found by random points
# and by linear programs in floating point; all other entries are called excluded. types_first_certify.py checks every exclusion exactly.
# usage: python types_first.py [output file]
# Encoding of the table: 432 numbers. The entry (4*qd+qe)*27+9*x+3*y+z belongs to the type of (c,d,e) with |c|<|d|<|e| and c turned into Q1:
# qd, qe = quadrants of d and e (0..3 for Q1..Q4), x, y = options of d and e relative to c, z = option of e relative to d after turning d into Q1.
# Bit 6*v+k is 1 if a voter in quadrant v can have the ranking number k of (c,d,e), in the order cde, ced, dce, dec, ecd, edc.
# Options (Table 4) of d relative to c, with s=|c|, w=c_x-c_y, U=d_x+d_y, W=d_x-d_y:
#  d in Q1: 0: d_y-c_y>|d_x-c_x|   1: d_x-c_x>|d_y-c_y|        d in Q3: 0: W<-s  1: W>s  2 (arm): |W|<s
#  d in Q2: 0: U>s  1: U<-w  2 (arm): -w<U<s                    d in Q4: 0: U>s  1: U<w  2 (arm): w<U<s
import numpy as np, itertools, json, time, sys
from scipy.optimize import linprog
rng=np.random.default_rng(5);t0=time.time()
PER=list(itertools.permutations(range(3)))
def rot(p,k):  # rotate by -90*k degrees : Q_{i} -> Q_{i-k}; p list of 2 linear forms/arrays
    x,y=p
    for _ in range(k): x,y=y,-x
    return x,y
def quad(x,y): return np.where(x>0,np.where(y>0,0,3),np.where(y>0,1,2))
SG=[(1,1),(-1,1),(-1,-1),(1,-1)]
def optcons(rel,o):
    """linear forms (coeff on a,b,dx,dy) that are >=0 (all taken strictly positive), c=(a,b) in Q1, d in quadrant rel"""
    s=np.array([1,1,0,0]);w=np.array([1,-1,0,0]);U=np.array([0,0,1,1]);W=np.array([0,0,1,-1]);dx=np.array([-1,0,1,0]);dy=np.array([0,-1,0,1])
    if rel==0: return [dy-dx,dy+dx] if o==0 else [dx-dy,dx+dy]
    if rel==2: return [[-W-s],[W-s],[s-W,s+W]][o]
    if rel==1: return [[U-s],[-w-U],[U+w,s-U]][o]
    return [[U-s],[w-U],[U-w,s-U]][o]
def nopt(rel): return 2 if rel==0 else 3
def optidx(cx,cy,dx,dy,rel):
    r=np.full(cx.shape,-1)
    for o in range(3):
        for q in range(4):
            if o<nopt(q):
                ok=rel==q
                for f in optcons(q,o): ok=ok&(f[0]*cx+f[1]*cy+f[2]*dx+f[3]*dy>0)
                r[ok]=o
    return r
real={}
def sample(n):
    sc=lambda:np.exp(rng.uniform(0,5,n))*rng.choice([1.,30.],n)
    P=[]
    for i in range(4):
        P.append([rng.normal(size=n)*sc(),rng.normal(size=n)*sc()])
    c,d,e,v=P
    c=[abs(c[0]),abs(c[1])]
    # voters partly near differences of coordinates
    nm=[abs(p[0])+abs(p[1]) for p in (c,d,e)]
    ok=(nm[0]<nm[1])&(nm[1]<nm[2])
    c,d,e,v=[[z[ok] for z in p] for p in (c,d,e,v)]
    qd,qe,qv=quad(*d),quad(*e),quad(*v)
    ocd=optidx(*c,*d,qd);oce=optidx(*c,*e,qe)
    # rotate d,e by -qd
    def rt(p,k):
        x,y=p[0].copy(),p[1].copy()
        for j in range(1,4):
            m=k>=j;x[m],y[m]=y[m].copy(),-x[m].copy()
        return x,y
    d2,e2=rt(d,qd),rt(e,qd);ode=optidx(*d2,*e2,(qe-qd)%4)
    D=np.stack([abs(v[0]-p[0])+abs(v[1]-p[1]) for p in (c,d,e)],1);od=np.argsort(D,axis=1)
    k=np.array([[[-1 if len({i,j,l})<3 else PER.index((i,j,l)) for l in range(3)] for j in range(3)] for i in range(3)])[od[:,0],od[:,1],od[:,2]]
    good=(ocd>=0)&(oce>=0)&(ode>=0)
    code=(((((qd*4+qe)*3+ocd)*3+oce)*3+ode)*24+qv*6+k)[good]
    for z in np.unique(code): real[int(z)]=1
for _ in range(40): sample(400000)
print('entries found by random points',len(real),flush=True)
def lpfeas(qd,qe,ocd,oce,ode,qv,k):
    # variables a,b,dx,dy,ex,ey,vx,vy,eps ; constraints form.x >= eps
    I=np.eye(8);c=I[0:2];d=I[2:4];e=I[4:6];v=I[6:8];rows=[I[0],I[1]]
    for p,q in ((d,qd),(e,qe),(v,qv)): rows+=[SG[q][0]*p[0],SG[q][1]*p[1]]
    nm=lambda p,q:SG[q][0]*p[0]+SG[q][1]*p[1]
    rows+=[nm(d,qd)-nm(c,0),nm(e,qe)-nm(d,qd)]
    def pair(c0,d0,qc,qd0,o):
        cc=rot(list(c0),qc);dd=rot(list(d0),qc);T=[cc[0],cc[1],dd[0],dd[1]]
        return [sum(f[i]*T[i] for i in range(4)) for f in optcons((qd0-qc)%4,o)]
    rows+=pair(c,d,0,qd,ocd)+pair(c,e,0,qe,oce)+pair(d,e,qd,qe,ode)
    P=[c,d,e];p1,p2,p3=[P[i] for i in PER[k]];best=0
    for s in itertools.product((1,-1),repeat=4):
        z2=[s[0]*(v[0]-p2[0]),s[1]*(v[1]-p2[1])];z3=[s[2]*(v[0]-p3[0]),s[3]*(v[1]-p3[1])]
        r=list(rows)+[z2[0]+z2[1]-t1*(v[0]-p1[0])-t2*(v[1]-p1[1]) for t1 in (1,-1) for t2 in (1,-1)]+[z3[0]+z3[1]-z2[0]-z2[1]]
        A=np.array(r);B=np.array(z2+z3)   # B rows >=0 (not strict)
        G=np.vstack([np.hstack([-A,np.ones((len(A),1))]),np.hstack([-B,np.zeros((4,1))])])
        so=linprog(np.r_[np.zeros(8),-1],A_ub=G,b_ub=np.zeros(len(G)),bounds=[(-1,1)]*8+[(0,1)],method='highs')
        if so.x is None: raise Exception('lp')
        best=max(best,so.x[8])
        if best>1e-7: return True,best
    return False,best
types=[(a,b,x,y,z) for a in range(4) for b in range(4) for x in range(nopt(a)) for y in range(nopt(b)) for z in range(nopt((b-a)%4))]
tab={};extra=0;nl=0;mn=1
for t in types:
    ms=0
    qd,qe,x,y,z=t;base=(((qd*4+qe)*3+x)*3+y)*3+z
    for qv in range(4):
        for k in range(6):
            if base*24+qv*6+k in real: ms|=1<<(qv*6+k);continue
            nl+=1;f,b=lpfeas(*t,qv,k)
            if f: ms|=1<<(qv*6+k);extra+=1;mn=min(mn,b)
    tab[base]=ms
res=[tab.get(i,0) for i in range(4*4*27)]
print('types',len(types),'types with all entries excluded',sum(v==0 for v in tab.values()),'allowed entries',sum(bin(v).count('1') for v in tab.values()),'linear programs',nl,'allowed entries found only by a linear program',extra)
if len(sys.argv)>1: json.dump(res,open(sys.argv[1],'w'))
same=res==json.load(open('data/types.json'));print('EQUAL TO data/types.json' if same else 'FAILS: differs from data/types.json');sys.exit(not same)
