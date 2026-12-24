# Theorem 4.1: the elections a W6, a W6 + W8, a W6 + W10 of data/elections.json, for the city-block distance and, after the
# map (x,y) -> (x+y,x-y), for the maximum norm. Integers only, every capture counted from the definition.
# usage: python even_elections.py [control]
# With "control" one voter is left out of W6, W8 and W10; the dimension is then not 3 and the run must report FAILS.
import json, sys
from itertools import combinations as co
control = sys.argv[1:] == ['control']
o = json.load(open('data/elections.json'))['Theorem 4.1']
C0 = [tuple(c) for c in o['candidates']]; P0 = [tuple(p) for p in o['positions']]; W = [o['weights'][k] for k in ('W6', 'W8', 'W10')]; m = len(C0)
print('candidates c0..c6', C0); print('positions A..H', P0); print('W6, W8, W10', W)
l1 = lambda p, q: abs(p[0]-q[0])+abs(p[1]-q[1])
mx = lambda p, q: max(abs(p[0]-q[0]), abs(p[1]-q[1]))
iso = lambda p: (p[0]+p[1], p[0]-p[1])
def dim(V, S, d):
    """least size of a set T such that for every d outside T more than half of the voters strictly prefer some member of T to d; whether {c0,c2,c3} is such a set"""
    n = len(V); D = [[d(v, c) for c in S] for v in V]
    good = lambda T: all(2*sum(min(r[t] for t in T) < r[e] for r in D) > n for e in range(m) if e not in T)
    return next(k for k in range(1, m+1) if any(good(T) for T in co(range(m), k))), good((0, 2, 3))
allok = True
for name, C, P, d in (('city-block distance', C0, P0, l1), ('maximum norm', [iso(c) for c in C0], [iso(p) for p in P0], mx)):
    print(name)
    print(' smallest difference of two distances', min(abs(d(p, a)-d(p, b)) for p in P for a, b in co(C, 2)))
    def who(T, e): return [i for i, p in enumerate(P) if all(d(p, C[e]) < d(p, C[t]) for t in T)]
    print(' pair: all common challengers, their positions, captures in W6, W8, W10')
    for T in co(range(m), 2):
        g = [(e, ''.join('ABCDEFGH'[i] for i in who(T, e)), [sum(w[i] for i in who(T, e)) for w in W]) for e in range(m) if e not in T]
        print('  %d%d:' % T, *['c%d %s %s' % x for x in g if all(2*k >= sum(w) for k, w in zip(x[2], W))])
    if control:
        for w in W:
            r = [dim([p for i, (p, k) in enumerate(zip(P, w)) for _ in range(k-(i == j))], C, d)[0] for j in range(8) if w[j]]
            print(' one voter left out, n =', sum(w)-1, 'dimensions', r); allok &= set(r) == {3}
        continue
    ok = []
    for n in range(6, 62, 2):
        a, b = {0: (n//6, None), 2: ((n-8)//6, W[1]), 4: ((n-10)//6, W[2])}[n % 6]
        c = [a*x+(b[i] if b else 0) for i, x in enumerate(W[0])]; V = [p for p, k in zip(P, c) for _ in range(k)]; assert len(V) == n
        # distinct voters: all points scaled by 1000, the copies of a position moved to the right by 0, 10, 20, ... (less than 500 = 1/2 of the old unit)
        S = [(1000*x, 1000*y) for x, y in C]; V2 = [(1000*p[0]+10*j, 1000*p[1]) for p, k in zip(P, c) for j in range(k)]; assert 10*max(c) < 500
        strict = all(len({d(v, e) for e in C}) == m for v in V) and all(len({d(v, e) for e in S}) == m for v in V2) and len(set(V2)) == n
        x, y = dim(V, C, d), dim(V2, S, d); ok.append((n, x[0], y[0])); allok &= strict and x == y == (3, True)
    print(' n, dimension with repeated voters, dimension with n distinct voters:', *ok)
print(('ONE VOTER LEFT OUT: ' if control else '')+('ALL ELECTIONS ARE STRICT, HAVE DIMENSION 3, AND {c0,c2,c3} WINS' if allok else 'FAILS: some dimension is not 3'))
sys.exit(not allok)
