# Example 4.2 and Proposition 6.2 with distinct voters: how far the copies of a voter may be moved. Exact (integers and Fractions).
# The bounds 6 and 393 are half the least difference of two distances (12 and 786), which is printed: a move changes each distance by
# at most its length. Placements with moves close to the bounds are then counted from the definition.
# usage: python distinct_voters.py [control]
# With "control" the moves have the size of the bound, or, in Proposition 6.2, v_2 moves horizontally and v_5 vertically; a tie appears
# (Example 4.2) and the median point moves away (Proposition 6.2), and the run must report FAILS.
import json, sys
from fractions import Fraction as F
from itertools import combinations
control = sys.argv[1:] == ['control']
E = json.load(open('data/elections.json'))
pt = lambda l: [tuple(p) for p in l]
l1 = lambda a, b: abs(a[0]-b[0])+abs(a[1]-b[1])
def margin(V, C): return min(abs(l1(v, a)-l1(v, b)) for v in V for a, b in combinations(C, 2))
strict = lambda V, C: margin(V, C) > 0
def caps(V, C, T): return [sum(all(l1(v, d) < l1(v, C[t]) for t in T) for v in V) for d in C]
def med(a): a = sorted(a); return a[(len(a)-1)//2], a[len(a)//2]
fails = 0
spread = lambda k, r: [r*F(2*j-(k-1), k-1) for j in range(k)] if k > 1 else [r]  # k different moves from -r to r

print('Example 4.2')
V, C = pt(E['Example 4.2']['voters']), pt(E['Example 4.2']['candidates'])
print(' least difference of two distances', margin(V, C), '; moves of length less than 6 keep all preferences')
P2 = list(combinations(range(6), 2)); P3 = list(combinations(range(6), 3))
def dim3(X):  # n distinct voters: strict, every single candidate and every pair has a capture of at least n/2, some triple has none
    n = len(X); assert len(set(X)) == n
    s, p, q = (min(max(caps(X, C, T)) for T in L) for L in ([(a,) for a in range(6)], P2, P3))
    return strict(X, C) and 2*s >= n and 2*p == n and 2*q < n
if control:
    ties = [('v%d' % (i+1), m) for i, v in enumerate(V) for m in ((6, 0), (-6, 0), (0, 6), (0, -6)) if not strict([(v[0]+m[0], v[1]+m[1])], C)]
    print(' moves of length 6 that give a tie:', *ties); fails += len(ties)
else:
    for k in (2, 3, 4, 10):
        for name, a, b in (('horizontal', 1, 0), ('vertical', 0, 1), ('diagonal', F(1, 2), F(1, 2))):
            r = dim3([(x+a*m, y+b*m) for x, y in V for m in spread(k, F(599, 100))]); fails += not r
            print(' k', k, 'n', 6*k, name, 'moves of length up to 5.99: strict, dimension 3, every pair has a capture of at least n/2:', r)

print('Proposition 6.2')
e = E['Proposition 6.2']; V, C, o = pt(e['positions']), pt(e['candidates']), tuple(e['o'])
print(' least difference of two distances', margin(V+[o], C), '; moves of length less than 393 keep all preferences')
allT = [(a,) for a in range(8)]+list(combinations(range(8), 2)); base, only = {T: caps(V, C, T) for T in allT}, {T: caps([o], C, T) for T in allT}
def good(X, k):  # 8k+1 distinct voters: strict, o the only median point, every capture of every T with at most 2 members as with repeated voters
    return len(set(X)) == len(X) == 8*k+1 and strict(X, C) and med([x for x, _ in X]) == (o[0], o[0]) and med([y for _, y in X]) == (o[1], o[1]) \
        and all(caps(X, C, T) == [k*a+b for a, b in zip(base[T], only[T])] for T in allT)
def place(k, r, turned):  # the copies of v_2 move vertically, all others horizontally; turned: v_2 horizontally and v_5 vertically
    return [o]+[(F(x), y+m) if i == (4 if turned else 1) else (x+m, F(y)) for i, (x, y) in enumerate(V) for m in spread(k, r)]
if control:
    ties = [('v%d' % (i+1), s) for i, (x, y) in enumerate(V) for s in (393, -393) if not strict([(x, y+s) if i == 1 else (x+s, y)], C)]
    print(' moves of length 393 that give a tie:', *(ties or ['none'])); fails += len(ties)
    for k in (1, 2):
        r = good(place(k, F(39299, 100), True), k); fails += not r; print(' k', k, 'v2 moved horizontally and v5 vertically: the statement holds:', r)
else:
    for k in (1, 2, 3, 5, 10):
        for r in (F(39299, 100), -F(39299, 100), F(1)):
            x = good(place(k, r, False), k); fails += not x
            print(' k', k, 'n', 8*k+1, 'moves from', float(-r), 'to', '%s:' % float(r), 'strict, o the only median point, all captures of all T with at most 2 members kept:', x)
print('FAILS' if fails else 'DISTINCT VOTERS: ALL CHECKS HOLD')
sys.exit(fails > 0)
