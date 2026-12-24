# Recomputes, with integers only, what the paper prints about its explicit elections and in its tables. The printed
# numbers are read from hh03.tex, compared with data/elections.json, and every capture is counted from the definition:
# cap(d;T) is the set of the voters that are strictly nearer to d than to every member of T.
# usage: python printed_statements.py [control even|six|sharp|three|rule|types|tree]
# With "control" one number of the named item is changed in the data files after reading; the run must then report FAILS.
import json, re, sys
from itertools import combinations as co, permutations
ctl = sys.argv[2] if sys.argv[1:2] == ['control'] else ''
t = open('hh03.tex', encoding='utf-8').read()
E = json.load(open('data/elections.json'))
D = lambda a, b: abs(a[0]-b[0]) + abs(a[1]-b[1])
num = r'\((-?\d+),(-?\d+)\)'
def sec(a, b): i = t.index(a); return t[i:t.index(b, i)]
def pts(s, l): return {int(i): (int(x), int(y)) for i, x, y in re.findall(l+r'_(\d)\s*=\s*'+num, s)}
def allpts(s): return [(int(a), int(b)) for a, b in re.findall(num, s)]
def dic(l, first=1): return {i+first: tuple(p) for i, p in enumerate(l)}
def cap(V, C, d, T): return [v for v in V if all(D(V[v], C[d]) < D(V[v], C[x]) for x in T)]
def gap(V, C): return min(abs(D(v, a)-D(v, b)) for v in V.values() for a, b in co(C.values(), 2))
def med(vals): n = len(vals); s = sorted(vals); return s[(n-1)//2], s[n//2]
txt = lambda l: ''.join(map(str, l))
bad = []
def check(name, ok, *info):
    print('  ok   ' if ok else '  FAILS', name, *(('->',)+info if info else ()))
    if not ok: bad.append(name)
def dim(w, V, C):  # least size of T with cap(d;T) < n/2 for all d outside T; w = numbers of voters
    n = sum(w.values())
    for k in range(1, len(C)+1):
        for T in co(C, k):
            if all(2*sum(w[v] for v in cap(V, C, d, T)) < n for d in C if d not in T): return k

print('Theorem 4.1, Tables 1 and 2, Figure 3')
e = E['Theorem 4.1']
if ctl == 'even': e['positions'][4] = [78, 0]
C, P, W = dic(e['candidates'], 0), dict(zip('ABCDEFGH', map(tuple, e['positions']))), {n: dict(zip('ABCDEFGH', e['weights']['W%d' % n])) for n in (6, 8, 10)}
tb = sec('position & $(119', '\\end{tabular}')
check('printed candidates and positions are those of the data file', pts(sec('\\label{eq:cand}', '\\end{equation}'), 'c') == C and allpts(tb) == list(P.values()))
check('printed numbers of voters', all(list(map(int, re.search(r'W_\{?%d\}?\$ & ([\d &]+)' % n, tb)[1].split('&'))) == list(W[n].values()) and sum(W[n].values()) == n for n in W), {n: sum(w.values()) for n, w in W.items()})
check('strict; all distances are integers, least difference of two distances from one position', gap(P, C) >= 1, gap(P, C))
m = min(D(a, b) for a, b in co(P.values(), 2)); check('different positions are at distance at least 8', m == 8, m)
rk = [txt(sorted(C, key=lambda c: D(P[p], C[c]))) for p in P]
check('rankings of Table 1', rk == [x.strip() for x in re.search(r'ranking & ([\d &]+)', tb)[1].split('&')], *rk)
rows = re.findall(r'\$(\d)(\d)\$ & \$c_(\d)\$: \$([A-H]+)\$ & (\d), (\d), (\d)', t)
check('Table 2: 21 pairs, positions and weights', len({r[:2] for r in rows}) == len(rows) == 21 and all(''.join(cap(P, C, int(d), (int(i), int(j)))) == s and [sum(W[n][x] for x in s) for n in W] == list(map(int, ws)) for i, j, d, s, *ws in rows))
least = [min(sum(W[n][x] for x in cap(P, C, int(d), (int(i), int(j)))) for i, j, d, *_ in rows) for n in W]
check('least weight of a challenger in W6, W8, W10 is 3, 4, 5', least == [3, 4, 5], least)
tr = {d: (''.join(cap(P, C, d, (0, 2, 3))), [sum(W[n][x] for x in cap(P, C, d, (0, 2, 3))) for n in W]) for d in (1, 4, 5, 6)}
check('{c0,c2,c3} against c1, c4, c5, c6: E; F; A; AB with 1,1,0,1 / 1,2,1,2 / 1,2,1,2 voters', tr == {1: ('E', [1, 1, 1]), 4: ('F', [1, 2, 2]), 5: ('A', [0, 1, 1]), 6: ('AB', [1, 2, 2])}, tr)
box = [med([P[p][k] for p in P for _ in range(W[6][p])]) for k in (0, 1)]
check('median box of W6 is [59,60] x [63,77]', box == [(59, 60), (63, 77)], box)
f = sec('\\begin{tikzpicture}[x=0.045cm', '\\end{tikzpicture}')
check('points of Figure 3', {(int(a), int(b)) for a, b, _ in re.findall(r'(\d+)/(\d+)/(\w)/', f)} == set(C.values()) | set(P.values()))

print('Example 4.2, Figure 4(a)')
e = E['Example 4.2']
if ctl == 'six': e['voters'][0] = [3014, 4274]
V, C = dic(e['voters']), dic(e['candidates']); s = sec('\\label{ex:six}', '\\end{example}')
check('printed points are those of the data file', pts(s, 'v') == V and pts(s, 'c') == C)
check('strict, least difference of two distances 12', gap(V, C) == 12, gap(V, C))
rows = re.findall(r'(\d)(\d)\\to c_(\d)\{:\}\\,(\d+)', s)
check('challengers and voters of the 15 pairs', len({r[:2] for r in rows}) == len(rows) == 15 and all(txt(cap(V, C, int(d), (int(i), int(j)))) == x for i, j, d, x in rows))
mc = {T: max(len(cap(V, C, d, T)) for d in C) for T in co(C, 2)}
check('the largest capture of every pair is 3 of 6', set(mc.values()) == {3}, sorted(set(mc.values())))
k = dim(dict.fromkeys(V, 1), V, C); check('Condorcet dimension 3', k == 3, k)
f = sec('\\begin{scope}[x=0.55cm', '\\end{scope}')
check('points of Figure 4(a)', [(round(float(x)*1000), round(float(y)*1000)) for x, y, i in re.findall(r'(-?[\d.]+)/(-?[\d.]+)/(\d)/', f)] == list(C.values())+list(V.values()))

print('Proposition 6.2, Table 3, Figure 4(b)')
e = E['Proposition 6.2']
if ctl == 'sharp': e['candidates'][7][0] += 60000
V, C, o = dic(e['positions']), dic(e['candidates']), tuple(e['o']); s = sec('\\label{prop:sharp}', '\\end{proposition}'); U = {**V, 'o': o}
check('printed points are those of the data file', pts(s, 'v') == V and pts(s, 'c') == C and allpts(s[s.index('$o='):])[0] == o)
check('strict, least difference of two distances 786', gap(U, C) == 786, gap(U, C))
ax = [[sum((v[k] > o[k])-(v[k] < o[k]) == g for v in V.values()) for g in (-1, 0, 1)] for k in (0, 1)]
check('below, level with and above o in x and in y: 3, 1, 4', ax == [[3, 1, 4]]*2, ax)
dd = [D(o, C[c]) for c in C]; pr = [int(x) for x in re.findall(r'\$(\d{5,6})\$', sec('The distances from $o$', 'so $c_1$ is nearest'))]
check('distances from o, c1 is the only nearest candidate', dd == pr and sorted(dd)[0] == dd[0] < sorted(dd)[1], *dd)
ta = sec('$T$ & $\\{c_1\\}$', '\\label{tab:sharp}')
Ts = [tuple(map(int, re.findall(r'c_(\d)', x))) for x in ta.split('\\\\')[0].split('&')[1:]]
ch = [int(x) for x in re.findall(r'c_(\d)', ta.split('challenger')[1].split('\\\\')[0])]
ix = [x.strip() for x in ta.split('indices $i$ &')[1].split('\n')[0].split('&')]
got = [txt(cap(V, C, d, T)) for T, d in zip(Ts, ch)]
check('Table 3: all 8 sets T, at least five points each', Ts == [(1,)]+[(1, j) for j in range(2, 9)] and got == ix and min(map(len, got)) >= 5, *got)
g = {d: txt(cap({'o': o, **V}, C, d, (3, 6))) for d in C if d not in (3, 6)}
check('{c3,c6}: o; 2,7; 7; 1; 1; o,1', g == {1: 'o', 2: '27', 4: '7', 5: '1', 7: '1', 8: 'o1'}, g)
f = sec('\\begin{scope}[shift={(10.6,4.2)}', '\\end{scope}')
check('points of Figure 4(b)', [(round(float(x)*1000), round(float(y)*1000)) for x, y, i in re.findall(r'(-?[\d.]+)/(-?[\d.]+)/(\d)/', f)] == list(C.values())+list(V.values()))

print('Example 8.1')
e = E['Example 8.1']
if ctl == 'three': e['voters'][0] = [158, 100]
V, C, m = dic(e['voters']), dic(e['candidates']), e['copy_moved_by']; s = sec('\\label{ex:three}', '\\end{example}')
check('printed points and move are those of the data file', pts(s, 'v') == V and pts(s, 'c') == C and list(allpts(s[s.index('moved by'):])[0]) == m)
rk = {i: txt(sorted(C, key=lambda c: D(V[i], C[c]))) for i in V}
check('rankings, cyclic shifts of one', rk == {1: '1234', 2: '3412', 3: '4123', 4: '2341'}, rk)
V2 = {**V, **{i+4: (x+m[0], y+m[1]) for i, (x, y) in V.items()}}; C2 = {**C, **{i+4: (x+m[0], y+m[1]) for i, (x, y) in C.items()}}
check('every voter is nearer to its own copy; strict', all(max(D(V2[v], C2[c]) for c in C2 if (c > 4) == (v > 4)) < min(D(V2[v], C2[c]) for c in C2 if (c > 4) != (v > 4)) for v in V2) and gap(V2, C2) > 0, 'least difference', gap(V2, C2))
k = min(max(len(cap(V2, C2, d, T)) for d in C2) for k in (1, 2, 3) for T in co(C2, k))
check('least, over all T with at most three members, of the largest capture: 3 of 8', k == 3, k)

print('Example 8.2')
e = E['Example 8.2']
if ctl == 'rule': e['candidates'][7] = [24, -200]
V, C = dic(e['voters']), dic(e['candidates']); s = sec('\\label{ex:rule}', '\\end{example}')
check('printed points are those of the data file', allpts(s.split('numbered')[0]) == list(V.values()) and pts(s, 'c') == C)
check('strict', gap(V, C) > 0, 'least difference', gap(V, C))
z = (4, -1); mm = [med([v[k] for v in V.values()]) for k in (0, 1)]; check('(4,-1) is the only median point', mm == [(4, 4), (-1, -1)], mm)
near = {}
for c in C: near.setdefault((C[c][0] > z[0], C[c][1] > z[1]), []).append((D(C[c], z), c))
near = {q: sorted(l) for q, l in near.items()}
check('nearest in the four quadrants: c1, c2, c3, c4', [near[q][0][1] for q in ((1, 1), (0, 1), (0, 0), (1, 0))] == [1, 2, 3, 4] and all(l[0][0] < l[1][0] for l in near.values()))
rows = [(tuple(int(c[-1]) for c in a.split(',')), int(d), txt(re.findall(r'\d', v))) for a, d, v in re.findall(r'gainst \$\\\{([c_\d,]+)\\\}\$ the candidate \$c_(\d)\$ wins (?:the voters )?\$([\d,]+)\$', s)]
got = [(T, d, txt(cap(V, C, d, T))) for T, d, _ in rows]
check('each of the four triples loses by 5 voters of 9', got == rows and sorted(T for T, *_ in got) == list(co((1, 2, 3, 4), 3)) and all(len(x) == 5 for *_, x in got), got)

print('Section 7: tournaments, types, Table 5')
M = json.load(open('data/tournaments8.json'))
tt = [(name, [set(map(int, x.strip())) for x in s.split(',')], list(map(int, rest.split('&')))) for name, s, rest in re.findall(r'(Paley|\$\\Gamma_\d\$) & ([\d, ]+) &([\d& ]+)', t)]
check('five tournaments', len(tt) == 5 and tt[0][1] == [{(i+k) % 7 for k in (1, 2, 4)} for i in range(7)])
check('Gamma_1 to Gamma_4 are the first four of data/tournaments8.json; in the fifth a vertex beats nobody', [x[1] for x in tt[1:]] == [[{j for j in range(8) if r[j]} for r in A] for A in M[:4]] and len(M) == 5 and any(sum(r) == 0 for r in M[4]))
copies = []
def autos(O): n = len(O); return [p for p in permutations(range(n)) if all(p[j] in O[p[i]] for i in range(n) for j in O[i])]
for A in M: copies.append(40320//len(autos([{j for j in range(8) if r[j]} for r in A])))
check('sum of the numbers of labelled copies is 109440', sum(copies) == 109440, copies)
def sizes(f):
    b = l = x = 0
    for z in open(f):
        if z[0] == 'J':
            for w in z.split('|')[1].split(): b += w in 'QPF'; l += w[0] == 'L'; x += w == 'X'
    return [b, l, x]
for (name, O, row), f in zip(tt, ('paley', 'gamma1', 'gamma2', 'gamma3', 'gamma4')):
    n = len(O); a = autos(O); S = sizes('trees/%s.txt' % f)
    if ctl == 'tree' and f == 'paley': S[0] -= 1
    ok = all((j in O[i]) != (i in O[j]) for i, j in co(range(n), 2)) and all(any({i, j} <= O[k] for k in range(n)) for i, j in co(range(n), 2))
    check('Table 5, '+f+': common beaters, representatives, branchings, certificates, contradictory', ok and [len({min(p[i] for p in a) for i in range(n)})]+S == row, *row)
nopt = lambda q: 2 if q % 4 == 0 else 3
T = json.load(open('data/types.json')); types = [(qd*4+qe)*27+x*9+y*3+z for qd in range(4) for qe in range(4) for x in range(nopt(qd)) for y in range(nopt(qe)) for z in range(nopt(qe-qd))]
if ctl == 'types': T[types[0]] = 0
allowed = sum(bin(T[i]).count('1') for i in types); r = [len(types), 24*len(types), 24*len(types)-allowed, allowed, sum(T[i] == 0 for i in types)]
check('table of types: types, entries, excluded, allowed, types with all entries excluded', r == [332, 7968, 5474, 2494, 128] and all('$%d$' % x in t for x in r[2:]), *r)
L1 = sum(z.count('"L"') for z in open('trees_seven/first.txt')); L2 = open('trees_seven/second.json').read().count('"L"')
check('leaves with certificates of the two further trees for seven candidates: 739 and 3677', (L1, L2) == (739, 3677) and '$739$' in t and '$3677$' in t, L1, L2)
print('ALL PRINTED STATEMENTS AGREE' if not bad else 'FAILS: %d checks do not agree' % len(bad))
sys.exit(len(bad) > 0)
