# Section 9: checks trees_seven/first.txt in integers: all 4096 quadrant patterns are covered up to the three rotations of the Paley
# tournament that fix the candidate 0 and the reflection, every missing child is contradictory, and every certificate holds for all 5040 rankings.
# It uses Table 4 with Lemma 7.4 and Facts 1 and 4 of Section 6, not the table of types. The format is described in seven_first_search.py.
# usage: python seven_first_verify.py [control weight|branch]      The spoiled tree must be REJECTED.
import json,itertools,sys
import numpy as np
N=range(7);B=lambda a,b:(b-a)%7 in (1,2,4)          # a beats b (Paley)
F={(a,b):[d for d in N if B(d,a) and B(d,b)] for a,b in itertools.combinations(N,2)};assert all(len(v)==1 for v in F.values())
perms=np.array(list(itertools.permutations(N)),dtype=np.int64);rk=np.argsort(perms,axis=1)   # rk[r,c] = place of c in ranking r
less=lambda a,b:rk[:,a]<rk[:,b]
C=np.stack([less(v[0],p[0])&less(v[0],p[1]) for p,v in F.items()],axis=1).astype(np.int64)
OP={1:3,2:4,3:1,4:2}
def opts(q,c,d):
    """d farther from the median point than c; voter quadrants where d<c is possible, and whether d is in an arm of c"""
    side=sorted({1,2,3,4}-{q[c],OP[q[c]]})
    if q[d]==q[c]: L=[((q[c],side[0]),0),((q[c],side[1]),0)]
    elif q[d]==OP[q[c]]: L=[((q[d],side[0]),0),((q[d],side[1]),0),(tuple(z for z in (1,2,3,4) if z!=q[c]),1)]
    else: L=[((q[c],q[d]),0),((q[d],OP[q[c]]),0),(tuple(z for z in (1,2,3,4) if z!=OP[q[d]]),1)]
    return [x for x in L if x[1]] if B(d,c) else L
def tc(S):
    S=set(S)
    for k in N:
        for i in N:
            for j in N:
                if (i,k) in S and (k,j) in S: S.add((i,j))
    return S
def bad(q,S): return any((i,i) in S for i in N) or any(q[i]==q[j] and B(j,i) for i,j in S if i!=j)
leaves=0
def leaf(q,S,ty,w,u):
    global leaves;leaves+=1
    assert len(w)==21 and min(w)>=0 and sum(w)>0 and u[0]+u[2]<=sum(w) and u[1]+u[3]<=sum(w)
    h=C@np.array(w,dtype=np.int64);bad_=np.zeros((5,5040),bool);arm={c:[] for c in N}
    for (c,d) in S:
        bad_[OP[q[d]]]|=less(d,c);k=ty.get((c,d))
        if k is None and not B(d,c): continue
        o=opts(q,c,d)[k or 0]
        for v in (1,2,3,4):
            if v not in o[0]: bad_[v]|=less(d,c)
        if o[1]: arm[c].append(d)
    for c in N:
        for x,y in itertools.combinations(arm[c],2):
            if q[x]!=q[y]:
                g=(OP[q[c]],) if q[y]==OP[q[x]] else (q[x],q[y])
                for v in (1,2,3,4):
                    if v not in g: bad_[v]|=less(x,c)&less(y,c)
    for v in (1,2,3,4): assert (h[~bad_[v]]<=u[v-1]).all()
def node(q,S,ty,t):
    if t[0]=='L': return leaf(q,S,ty,t[1],t[2])
    kids={(x,y,k):ch for x,y,k,ch in t[1]};pr={frozenset(k[:2]) for k in kids}
    if len(pr)>1: raise AssertionError('two pairs in one branching')
    if not pr: raise AssertionError('empty branching')
    a,b=sorted(next(iter(pr)));assert (a,b) not in ty and (b,a) not in ty
    for x,y in ((a,b),(b,a)):
        S2=tc(S|{(x,y)})
        for k in range(len(opts(q,x,y))):
            if (x,y,k) in kids: node(q,S2,{**ty,(x,y):k},kids[x,y,k])
            else: assert bad(q,S2),('missing option',q,x,y,k)
T={tuple(q):t for q,t in map(json.loads,open('trees_seven/first.txt'))};cov=exc=0
if sys.argv[1:2]==['control']:
    t=next(t for t in T.values() if t[0]=='B')
    if sys.argv[2]=='branch': t[1].pop()                  # one child of a branching is removed
    if sys.argv[2]=='weight':                             # the largest weight of one certificate is set to 0
        l=next(t for t in T.values() if t[0]=='L');l[1][l[1].index(max(l[1]))]=0
def reject(k,e,tb): print('REJECTED:',k.__name__,e);sys.exit(1)
sys.excepthook=reject
for r in itertools.product((1,2,3,4),repeat=6):   # candidate 0 is the nearest to the median point and lies in quadrant 1
    q=(1,)+r;S=tc({(0,i) for i in range(1,7)}|{(i,j) for i in N for j in N if q[i]==q[j] and B(i,j)})
    if bad(q,S): exc+=1;continue
    im=[]
    for k in (1,2,4):
        w=tuple(q[k*i%7] for i in N);im+=[w,tuple({1:1,2:4,3:3,4:2}[z] for z in w)]
    hit=[w for w in im if w in T];assert hit,q
    cov+=1
for q,t in T.items():
    S=tc({(0,i) for i in range(1,7)}|{(i,j) for i in N for j in N if q[i]==q[j] and B(i,j)});node(q,S,{},t)
print('quadrant patterns',exc+cov,': contradictory at once',exc,', covered by a stored pattern or its image',cov,'; stored patterns',len(T),'; leaves with certificates',leaves)
print('ACCEPTED')
