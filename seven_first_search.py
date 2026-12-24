# Section 9: finds the first further case tree for seven candidates (Paley tournament), with the symmetries of the tournament and the
# reflection. Floating-point linear programs find the weights; they are rounded to integers. seven_first_verify.py checks the tree.
# usage: python seven_first_search.py [seconds] [output file]
# Node = quadrant of every candidate and some norm comparisons and options. Facts used for candidates c, d with |d|>|c| (median point 0):
#  Lemma 7.4: d in the quadrant of c does not beat c; the options of Table 4;
#  Fact 1: no voter in the quadrant opposite to d is nearer to d than to c;
#  Facts 1 and 4: if x, y lie in arms of c in different quadrants, voters nearer to x and to y than to c lie only in the quadrant opposite to c
#  (x, y in the two quadrants next to c), or only in the quadrants of x and y (one of them opposite to c).
# Leaf certificate: integers L_T >= 0 with sum S, and u_q with sum L_T cap_T(r) <= u_q for every allowed ranking r in quadrant q, u1+u3<=S, u2+u4<=S.
# Line of the tree file: [quadrants 1..4 of the candidates 0..6, tree]; tree = ["L", weights, u] or ["B", [[x, y, option of y relative to x, tree], ...]].
import numpy as np, itertools, time, sys, json
from scipy.optimize import linprog
TL=float(sys.argv[1]) if len(sys.argv)>1 else 1e9;Q=(1,2,4);pairs=list(itertools.combinations(range(7),2));beats=[[(b-a)%7 in Q for b in range(7)] for a in range(7)]
f=[next(d for d in range(7) if beats[d][a] and beats[d][b]) for a,b in pairs]
R=list(itertools.permutations(range(7)));pos=np.array([[o.index(i) for i in range(7)] for o in R])
cap=np.array([(pos[:,d]<np.minimum(pos[:,a],pos[:,b])) for d,(a,b) in zip(f,pairs)]).T.astype(np.int64);sc=cap.sum(1)
LT=[[pos[:,a]<pos[:,b] for b in range(7)] for a in range(7)];opp={1:3,3:1,2:4,4:2}
def options(q,c,d): # d farther than c: list of (allowed voter quadrants of {d<c}, arm?)
    o=[]
    a,b=[z for z in range(1,5) if z not in (q[c],opp[q[c]])]
    if q[d]==q[c]: o=[({q[c],a},False),({q[c],b},False)]
    elif q[d]==opp[q[c]]: o=[({q[d],a},False),({q[d],b},False),({q[d],a,b},True)]
    else: o=[({q[c],q[d]},False),({q[d],opp[q[c]]},False),({1,2,3,4}-{opp[q[d]]},True)]
    return [x for x in o if x[1]] if beats[d][c] else o
def joint(q,c,x,y): # x,y in different arms of c: quadrants that may hold voters with x<c and y<c
    return {opp[q[c]]} if opp[q[x]]==q[y] else {q[x],q[y]}
def facts(q,far,typ):
    ok=[None]+[np.ones(5040,bool) for _ in range(4)]
    for c,d in far: ok[opp[q[d]]]&=~LT[d][c]
    arms={c:[] for c in range(7)}
    for (c,d) in far:
        t=typ.get((c,d))
        if t is None and beats[d][c]: t=options(q,c,d)[0]
        if t is None: continue
        for v in range(1,5):
            if v not in t[0]: ok[v]&=~LT[d][c]
        if t[1]: arms[c].append(d)
    for c in range(7):
        for x,y in itertools.combinations(arms[c],2):
            if q[x]==q[y]: continue
            al=joint(q,c,x,y)
            for v in range(1,5):
                if v not in al: ok[v]&=~(LT[x][c]&LT[y][c])
    return ok
nlp=0
def lp(ok,ms=9):
    global nlp
    while True:
        nlp+=1;ids=[np.where(ok[v]&(sc>=ms))[0] for v in range(1,5)];uq=[np.unique(cap[i],axis=0,return_index=True) for i in ids];cols=[z[0] for z in uq];rep=[i[z[1]] for i,z in zip(ids,uq)];n=sum(map(len,cols));A=np.vstack(cols).T
        Aub=np.hstack([-A,np.zeros((21,1)),np.ones((21,1))]);Aeq=np.zeros((4,n+2));k=0
        for i,c in enumerate(cols): Aeq[i,k:k+len(c)]=1;k+=len(c);Aeq[i,n]=-1 if i in(0,2) else 1
        s=linprog(np.r_[np.zeros(n+1),-1],A_ub=Aub,b_ub=np.zeros(21),A_eq=Aeq,b_eq=[0,.5,0,.5],bounds=(0,None),method='highs')
        t=s.x[-1] if s.x is not None else 0
        if t>.5+1e-7:
            k=0;sup=[]
            for v,rr in zip(range(1,5),rep):
                xx=s.x[k:k+len(rr)];k+=len(rr);sup+=[(v,int(rr[i]),float(xx[i])) for i in np.where(xx>1e-9)[0]]
            return t,sup
        if s.x is not None:
            lam=np.maximum(-s.ineqlin.marginals,0)
            for S in itertools.chain(range(1,130),(210,420,840,2520,5040,27720,10**5,10**6)):
                L=np.rint(lam*S).astype(np.int64);
                if L.sum()==0: continue
                tot=L.sum();h=cap@L;u=[0]+[int(h[ok[v]].max()) if ok[v].any() else 0 for v in range(1,5)]
                if u[1]+u[3]<=tot and u[2]+u[4]<=tot: return t,(L.tolist(),u)
        if ms==0: return t,'nocert'
        ms=0 if ms<=6 else ms-3
import io
t0=time.time();stats={'leaf':0,'open':0,'nocert':0};out=io.StringIO();best=0;done=0
def close(q,g):
    ch=True
    while ch:
        ch=False
        for (x,y) in list(g):
            for (z,w) in list(g):
                if y==z and (x,w) not in g: g.add((x,w));ch=True
    return not any((y,x) in g for x,y in g) and not any(q[x]==q[y] and not beats[x][y] for x,y in g)
def rec(q,far,typ,dep):
    global best
    if time.time()-t0>TL: stats['cut']=stats.get('cut',0)+1;return
    ok=facts(q,far,typ);t,c=lp(ok)
    if c=='nocert': stats['nocert']+=1;out.write(f'NOCERT {q} {sorted(far)} {typ} {t}\n');return
    if isinstance(c,tuple): stats['leaf']+=1;stats['dep']=max(stats.get('dep',0),dep);return ['L',c[0],c[1][1:]]
    ch=[]
    for a,b in pairs:
        o=[]
        for x,y in ((a,b),(b,a)):
            if (y,x) in far: continue
            if q[x]==q[y] and not beats[x][y]: continue
            if (x,y) in typ: o=None;break
            for op in options(q,x,y):
                ar=[z for z in range(7) if (x,z) in far and z!=y and ((typ.get((x,z)) or (None,False))[1] or beats[z][x]) and q[z]!=q[y]] if op[1] else []
                vi=0
                for v,r,w in c:
                    if LT[y][x][r] and (v not in op[0] or v==opp[q[y]] or any(LT[z][x][r] and v not in joint(q,x,y,z) for z in ar)): vi+=w
                o.append((vi,x,y,op))
        if o is None or not o: continue
        if len(o)==1 and (o[0][1],o[0][2]) in far: continue
        ch.append((min(z[0] for z in o),-len(o),(a,b),o))
    if not ch: stats['open']+=1;best=max(best,t);out.write(f'OPEN {q} {sorted(far)} {sorted(typ.items())} {t}\n');return
    v,_,_,o=max(ch,key=lambda z:z[:3])
    if v<1e-9:
        # no single branching cuts the current solution; still go on with the pair whose options cut most in total
        v,_,_,o=max(ch,key=lambda z:(sum(k[0]>1e-9 for k in z[3])/len(z[3]),z[1],z[2]))
        if all(k[0]<1e-9 for k in o): stats['open']+=1;best=max(best,t);out.write(f'OPEN {q} {sorted(far)} {sorted(typ.items())} {t}\n');return
    kids=[]
    for vi,x,y,op in o:
        g=set(far);g.add((x,y))
        if not close(q,g): continue
        ty=dict(typ);ty[x,y]=op;kids.append([x,y,options(q,x,y).index(op),rec(q,g,ty,dep+1)])
    return ['B',kids]
seen=set();qs=[]
for r in itertools.product((1,2,3,4),repeat=6):
    q=(1,)+r;im=[]
    for k in (1,2,4):
        w=tuple(q[(k*i)%7] for i in range(7));im+=[w,tuple({1:1,2:4,3:3,4:2}[x] for x in w)]
    if min(im)!=q: continue
    if any(q[i]==1 and beats[i][0] for i in range(1,7)): continue
    good=True
    for z in range(1,5):
        S=[i for i in range(7) if q[i]==z]
        for a,b,c in itertools.permutations(S,3):
            if beats[a][b] and beats[b][c] and beats[c][a]: good=False
    if good: qs.append(q)
print('quadrant patterns',len(qs),flush=True)
for q in qs:
    if time.time()-t0>TL: break
    far={(0,i) for i in range(1,7)}|{(a,b) for a in range(7) for b in range(7) if a!=b and q[a]==q[b] and beats[a][b]}
    ch=True
    while ch:
        ch=False
        for (x,y) in list(far):
            for (z,w) in list(far):
                if y==z and (x,w) not in far: far.add((x,w));ch=True
    out.write(json.dumps([q,rec(q,far,{},0)])+'\n');done+=1
print('patterns done',done,'of',len(qs),'leaves with certificates',stats['leaf'],'open leaves',stats['open'],'without a certificate',stats['nocert'],'linear programs',nlp)
if len(sys.argv)>2: open(sys.argv[2],'w',newline='\n').write(out.getvalue())
print('EQUAL TO trees_seven/first.txt' if out.getvalue()==open('trees_seven/first.txt').read() else 'another tree than trees_seven/first.txt')
