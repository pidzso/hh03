# Section 9: checks trees_seven/second.json in integers, over all 4096 quadrant patterns and, at every certificate, all 5040 rankings. It uses
# Table 4 with Lemma 7.4 and Facts 1 and 4 of Section 6, not the table of types. The format is described in seven_second_search.py.
# usage: python seven_second_verify.py [control]      With "control" one certificate is spoiled; the tree must be REJECTED.
import json,sys,itertools,random,numpy as np
n=7
SG={0:(1,1),1:(-1,1),2:(-1,-1),3:(1,-1)}
def beats(i,j): return (j-i)%7 in {1,2,4}
R=list(itertools.permutations(range(n)))
rank=np.zeros((len(R),n),int)
for r,p in enumerate(R):
    for k,c in enumerate(p): rank[r,c]=k
T=[(a,b,[d for d in range(n) if d not in(a,b) and beats(d,a) and beats(d,b)]) for a in range(n) for b in range(a)]
assert all(len(t[2])==1 for t in T)
def closure(rel):
    m=[[False]*n for _ in range(n)]
    for a,b in rel: m[a][b]=True
    for k in range(n):
        for i in range(n):
            for j in range(n): m[i][j]|=m[i][k] and m[k][j]
    return m
def kinds(q,c,d):
    """possible positions of d against c, |c|<|d|: ('half',set of voter quadrants) or ('arm',k) with k = 'x','y','xy' = which signs of c are flipped"""
    fx=SG[q[c]][0]!=SG[q[d]][0];fy=SG[q[c]][1]!=SG[q[d]][1]
    hx=frozenset(v for v in range(4) if SG[v][0]==SG[q[d]][0]);hy=frozenset(v for v in range(4) if SG[v][1]==SG[q[d]][1])
    return [('half',hx),('half',hy)]+([('arm','x'*fx+'y'*fy)] if fx or fy else [])
def possible(q,c,d):
    return [k for k in kinds(q,c,d) if not(k[0]=='half' and beats(d,c))]
def atoms(q,m,choice):
    """per voter quadrant: list of tuples of (d,c); no voter there has all d<c of a tuple. None if contradictory"""
    at={v:[] for v in range(4)};arm={}
    for c in range(n):
        for d in range(n):
            if not m[c][d]: continue
            if m[d][c] or c==d: return None
            ks=possible(q,c,d)
            if (c,d) in choice:
                if choice[(c,d)] not in ks: return None
                ks=[choice[(c,d)]]
            if not ks: return None
            at[(q[d]+2)%4].append(((d,c),))
            if len(ks)==1:
                if ks[0][0]=='half':
                    for v in range(4):
                        if v not in ks[0][1]: at[v].append(((d,c),))
                else: arm.setdefault(c,[]).append((d,ks[0][1]))
    for c,l in arm.items():
        for (d,k),(e,h) in itertools.combinations(l,2):
            if k==h: continue
            sx,sy=SG[q[c]];s={k,h}
            for v in range(4):
                x,y=SG[v]
                ok = (x,y)==(-sx,-sy) if s=={'x','y'} else x==-sx if s=={'x','xy'} else y==-sy
                if not ok: at[v].append(((d,c),(e,c)))
    return at
def leafok(at,L):
    if any(w<0 or w!=int(w) for w in L) or sum(L)<=0: return False
    TT=sorted(((min(a,b),max(a,b)),d[0]) for a,b,d in T)          # weights are listed by pairs in lexicographic order
    score=np.zeros(len(R),dtype=np.int64)
    for w,((a,b),d) in zip(L,TT): score+=int(w)*((rank[:,d]<rank[:,a])&(rank[:,d]<rank[:,b]))
    u=[]
    for v in range(4):
        g=np.ones(len(R),bool)
        for t in at[v]:
            bad=np.ones(len(R),bool)
            for d,c in t: bad&=rank[:,d]<rank[:,c]
            g&=~bad
        u.append(int(score[g].max()))
    return u[0]+u[2]<=sum(L) and u[1]+u[3]<=sum(L)
cnt=dict(leaves=0,none=0,patterns=0,bad=0)
def base(q):
    return [(0,d) for d in range(1,n)]+[(a,b) for a in range(n) for b in range(n) if a!=b and q[a]==q[b] and beats(a,b)]
def dec(x): 
    return ('arm',{'2':'x','4':'y','3':'xy'}[x]) if isinstance(x,str) else ('half',frozenset(v for v in range(4) if SG[v][x[0]]==x[1]))
def walk(t,q,rel,ch):
    m=closure(rel);at=atoms(q,m,ch)
    if at is None: return True                                    # the case is empty
    if t is None: return False
    if t[0]=='L':
        cnt['leaves']+=1;return len(t[1])==21 and leafok(at,t[1])
    if t[0]=='N':
        a,b,kids=t[1:];kids={tuple(k):s for k,s in kids}
        return all(walk(kids.get(o),q,rel+[o],ch) for o in ((a,b),(b,a)))
    if t[0]=='O':
        c,d,kids=t[1:];kids={dec(k):s for k,s in kids}
        if not m[c][d]: return False
        return all(walk(kids.get(k),q,rel,{**ch,(c,d):k}) for k in possible(q,c,d) if (c,d) not in ch or ch[(c,d)]==k)
    if t[0]=='X':
        a,b=t[1:];return all(walk(None,q,rel+[o],ch) for o in ((a,b),(b,a)))
    return False
tree=json.load(open('trees_seven/second.json'));allok=True;pats=list(itertools.product(range(4),repeat=6))
assert len(tree)<=4096
if sys.argv[1:]==['control']:                                     # the largest weight of the first certificate is set to 0
    l=next(t for t in tree.values() if t and t[0]=='L');l[1][l[1].index(max(l[1]))]=0
for p in pats:
    q=(0,)+p;t=tree.get(''.join(map(str,p)))
    if t is None: cnt['none']+=1
    else: cnt['patterns']+=1
    if not walk(t,q,base(q),{}): cnt['bad']+=1;allok=False
print('patterns with a tree',cnt['patterns'],'contradictory at once',cnt['none'],'leaves with certificates',cnt['leaves'],'patterns that fail',cnt['bad'])
if not allok: print('REJECTED');sys.exit(1)
# controls: spoil the tree
rng=random.Random(5);keys=[k for k in tree if tree[k]]
def leaves(t):
    if t is None or t[0]=='X': return
    if t[0]=='L': yield t;return
    for k,s in t[3]: yield from leaves(s)
rej=[0,0,0]
for _ in range(40):
    k=rng.choice(keys);q=(0,)+tuple(map(int,k))
    t=json.loads(json.dumps(tree[k]));l=rng.choice(list(leaves(t)));j=l[1].index(max(l[1]));l[1][j]=0;rej[0]+=not walk(t,q,base(q),{})
    k=rng.choice([k for k in keys if tree[k][0] in 'NO']);q=(0,)+tuple(map(int,k))
    t=json.loads(json.dumps(tree[k]));t[3].pop();rej[1]+=not walk(t,q,base(q),{})
    rej[2]+=not walk(None,q,base(q),{})
print('spoiled trees rejected, out of 40 each: largest weight set to 0:',rej[0],' last branch deleted:',rej[1],' pattern declared contradictory:',rej[2])
print('ACCEPTED' if rej==[40]*3 else 'FAILS')
