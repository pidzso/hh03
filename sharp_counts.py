# Proposition 6.2 for every k >= 1: k voters at each of the eight points v_i and one voter at o. A capture is written
# A k + B, where A is the number of the points v_i that are captured and B is 1 if o is captured. Integers only.
# usage: python sharp_counts.py [control candidate|voter]
# The control moves c_8 by 60000 to the right, or moves the single voter o to (30000,-27963); the run must then report FAILS.
import json, sys
from itertools import combinations
e = json.load(open('data/elections.json'))['Proposition 6.2']
V = [tuple(p) for p in e['positions']]; C = [tuple(p) for p in e['candidates']]; o = tuple(e['o'])
if sys.argv[1:] == ['control', 'candidate']: C[7] = (C[7][0]+60000, C[7][1])
if sys.argv[1:] == ['control', 'voter']: o = (30000, -27963)
def dist(p, q): return abs(p[0]-q[0])+abs(p[1]-q[1])
def capt(W, T): return {d: [i for i, v in enumerate(W) if all(dist(v, C[d]) < dist(v, C[t]) for t in T)] for d in range(8) if d not in T}
W = V+[o]; ok = True
name = lambda T: '{'+','.join('c%d' % (i+1) for i in T)+'}'
for ax in (0, 1):
    lo = sum(v[ax] < o[ax] for v in V); hi = sum(v[ax] > o[ax] for v in V)
    # of 8k+1 voters lo*k lie below o and hi*k above; o is the only median if both are less than half
    ok &= lo <= 4 and hi <= 4; print('coordinate', 'xy'[ax], 'points below o', lo, 'level', 8-lo-hi, 'above', hi)
nd = sorted((dist(o, c), i) for i, c in enumerate(C))
print('distances from o', *['c%d %d' % (i+1, x) for x, i in nd]); ok &= nd[0][1] == 0 and nd[0][0] < nd[1][0]
gap = min(abs(dist(v, a)-dist(v, b)) for v in W for a, b in combinations(C, 2)); print('least difference of two distances', gap); ok &= gap > 0
form = lambda s: (len([i for i in s if i < 8]), int(8 in s))
for T in [(0,)]+[(0, a) for a in range(1, 8)]:
    cp = capt(W, T); d = max(cp, key=lambda d: form(cp[d])); a, b = form(cp[d]); ok &= a >= 5
    print(name(T), 'challenger c%d captures %d k + %d' % (d+1, a, b), 'points', ''.join(str(i+1) for i in cp[d] if i < 8))
best = {T: max(form(s) for s in capt(W, T).values()) for T in combinations(range(8), 2)}
print('least over the pairs with c1 of the largest capture: %d k + %d' % min(best[T] for T in best if 0 in T))
print('{c3,c6}:', *['c%d %d k + %d;' % (d+1, *form(s)) for d, s in capt(W, (2, 5)).items()]); ok &= all(a+b <= 2 and a <= 2 for a, b in map(form, capt(W, (2, 5)).values()))
print('largest capture against {c3,c6}: %d k + %d; least over all pairs: %d k + %d' % (*best[2, 5], *min(best.values())))
print('PROPOSITION 6.2 HOLDS FOR EVERY k >= 1' if ok else 'FAILS')
sys.exit(not ok)
