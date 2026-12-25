// Proposition 7.5: verifies a case tree in integers. The maxima in (4) are computed by a table over the subsets of candidates that are already
// ranked: the gain of adding x to the set P, and every restriction on two or three candidates, depend on (P,x) only.
// usage: go -C tree_verify_subsets run . 7 1 ../trees/paley.txt      or      go -C tree_verify_subsets run . 8 i ../trees/gamma<i>.txt, i=1..4
//
//	a further argument nofacts drops the table of types (every voter ranking is then allowed); the tree must be REJECTED
//	go -C tree_verify_subsets run . count      runs over the labelled tournaments on 8 vertices, arc by arc, leaving out only those with a vertex
//	beaten by fewer than three others, and compares those with a common beater for every pair with the labelled copies of the listed five
//
// Every fact on three candidates comes from data/types.json. On a sample of the leaves and branches the program also counts how often a
// spoiled certificate or a missing branch is rejected.
// Tree files: a line "C name T:L:F ..." is a certificate: for the pair number T (in the order 01, 02, ..., 12, 13, ...) the integer L_T and the
// set F of challengers it allows, as a bit mask. A line "J c a qa b qb d qd|..." is a root: c is the candidate of least norm, in Q1 = 0, and
// a, b, d, the first three candidates that beat c, lie in the quadrants qa, qb, qd (0..3 for Q1..Q4). After the bar the tree is written in
// prefix order: "Q i n" branches over the quadrant of i; "P a b n" over which of a, b has the smaller norm and the option of the other one, each
// child headed by "x y j", x nearer, j the number of the option of y relative to x in Table 4 (0 for the arm if y beats x, when it is the only
// option); "F T n" over the challenger of the pair T; n is the number of children. "X" is a contradictory leaf, "L..." names a certificate.
// The file is read strictly: every line is a certificate or a root, no certificate name or root occurs twice, all numbers are in range,
// and a branching "P a b" has a != b.
package main

import (
	"bufio"
	"encoding/json"
	"fmt"
	"math/bits"
	"os"
	"strconv"
	"strings"
	"sync"
)

var perms = [6][3]int{{0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}}
var tab [432]uint32
var m int
var beats [8][8]bool
var pairs [][2]int
var tri [][3]int
var control string

func permIdx(a, b, c int) int {
	for i, p := range perms {
		if p == [3]int{a, b, c} {
			return i
		}
	}
	panic("perm")
}
func nopt(q int) int {
	if q == 0 {
		return 2
	}
	return 3
}

type state struct {
	q    [8]int8 // 4 unknown
	near [8]uint8
	opt  [8][8]int8 // opt[a][b], a nearer, -1 unknown
	ch   [28]uint8
	bad  bool
}

func (s *state) nearer(a, b int) {
	if a == b || s.near[b]>>a&1 == 1 {
		s.bad = true
		return
	}
	up := uint8(1 << a)
	for i := 0; i < m; i++ {
		if s.near[i]>>a&1 == 1 {
			up |= 1 << i
		}
	}
	dn := s.near[b] | 1<<b
	if up&dn != 0 {
		s.bad = true
		return
	}
	for i := 0; i < m; i++ {
		if up>>i&1 == 1 {
			s.near[i] |= dn
		}
	}
}
func (s *state) setq(v, q int) {
	if s.q[v] != 4 && s.q[v] != int8(q) {
		s.bad = true
		return
	}
	s.q[v] = int8(q)
	for u := 0; u < m; u++ {
		if u != v && s.q[u] == s.q[v] {
			if beats[u][v] {
				s.nearer(u, v)
			} else {
				s.nearer(v, u)
			}
		}
	}
}
func (s *state) setopt(a, b, o int) {
	s.nearer(a, b)
	if s.opt[a][b] >= 0 && s.opt[a][b] != int8(o) {
		s.bad = true
	}
	s.opt[a][b] = int8(o)
}
func (s *state) pst(a, b int) int {
	if s.near[a]>>b&1 == 1 {
		return 2 + int(s.opt[a][b])
	}
	if s.near[b]>>a&1 == 1 {
		return 6 + int(s.opt[b][a])
	}
	return 0
}

type worker struct {
	memo                               [][]uint32
	certs                              map[string][3][]int
	root, branch, leafC, leafX, absent int
	spH, spHr, spR, spRr, mb, mbr      int
	cnt                                int
	err                                string
}

// union of allowed (voter quadrant, order of the three) over all completions
func triMask(t int, q [3]int, ps [3]int) uint32 {
	v := tri[t]
	// pair slots: 0:(0,1) 1:(0,2) 2:(1,2)
	slot := [3][3]int{{-1, 0, 1}, {0, -1, 2}, {1, 2, -1}}
	okpair := func(a, b, o int) bool { // a nearer b, option o
		st := ps[slot[a][b]]
		if st == 0 {
			return true
		}
		if (a < b) != (st <= 4) {
			return false
		}
		k := (st - 1) % 4
		return k == 0 || k-1 == o
	}
	var out uint32
	var qq [3]int
	for x := 0; x < 64; x++ {
		qq = [3]int{x & 3, x >> 2 & 3, x >> 4}
		if (q[0] != 4 && q[0] != qq[0]) || (q[1] != 4 && q[1] != qq[1]) || (q[2] != 4 && q[2] != qq[2]) {
			continue
		}
		for _, p := range perms {
			c, d, e := p[0], p[1], p[2]
			qd, qe, qde := (qq[d]-qq[c]+4)%4, (qq[e]-qq[c]+4)%4, (qq[e]-qq[d]+4)%4
			ok := func(a, b, r, o int) bool {
				if beats[v[b]][v[a]] && !(r != 0 && o == 2) {
					return false
				}
				return okpair(a, b, o)
			}
			for i := 0; i < nopt(qd); i++ {
				if !ok(c, d, qd, i) {
					continue
				}
				for j := 0; j < nopt(qe); j++ {
					if !ok(c, e, qe, j) {
						continue
					}
					for k := 0; k < nopt(qde); k++ {
						if !ok(d, e, qde, k) {
							continue
						}
						w := tab[(qd*4+qe)*27+i*9+j*3+k]
						if control == "nofacts" {
							w = 1<<24 - 1
						}
						for ; w != 0; w &= w - 1 {
							b := bits.TrailingZeros32(w)
							r := perms[b%6]
							out |= 1 << (((b/6+qq[c])%4)*6 + permIdx(p[r[0]], p[r[1]], p[r[2]]))
						}
					}
				}
			}
		}
	}
	return out
}
func (w *worker) mask(s *state, t int) uint32 {
	v := tri[t]
	q := [3]int{int(s.q[v[0]]), int(s.q[v[1]]), int(s.q[v[2]])}
	ps := [3]int{s.pst(v[0], v[1]), s.pst(v[0], v[2]), s.pst(v[1], v[2])}
	key := ((((q[0]*5+q[1])*5+q[2])*9+ps[0])*9+ps[1])*9 + ps[2]
	if w.memo[t] == nil {
		w.memo[t] = make([]uint32, 125*729)
	}
	x := w.memo[t][key]
	if x == 0 {
		x = triMask(t, q, ps) | 1<<31
		w.memo[t][key] = x
	}
	return x &^ (1 << 31)
}
func (w *worker) contradictory(s *state) bool {
	if s.bad {
		return true
	}
	for t := range tri {
		if w.mask(s, t) == 0 {
			return true
		}
	}
	return false
}

// maximum over allowed rankings of the certificate sum in every voter quadrant
func (w *worker) maxima(s *state, c [3][]int) [4]int {
	var u [4]int
	var ms [56]uint32
	for t := range tri {
		ms[t] = w.mask(s, t)
	}
	full := 1<<m - 1
	for v := 0; v < 4; v++ {
		// first[x]: masks M such that x cannot be ranked before both members of M; second: (y,z): x after y before z forbidden
		var first [8][]int
		var second [8][][2]int
		for t, tr := range tri {
			a := ms[t] >> (6 * v) & 63
			for i := 0; i < 3; i++ {
				j, k := (i+1)%3, (i+2)%3
				if a>>permIdx(i, j, k)&1 == 0 && a>>permIdx(i, k, j)&1 == 0 {
					first[tr[i]] = append(first[tr[i]], 1<<tr[j]|1<<tr[k])
				}
				if a>>permIdx(j, i, k)&1 == 0 {
					second[tr[i]] = append(second[tr[i]], [2]int{1 << tr[j], 1 << tr[k]})
				}
				if a>>permIdx(k, i, j)&1 == 0 {
					second[tr[i]] = append(second[tr[i]], [2]int{1 << tr[k], 1 << tr[j]})
				}
			}
		}
		var f [256]int
		for P := 1; P <= full; P++ {
			f[P] = -1
		}
		for P := 0; P < full; P++ {
			if f[P] < 0 {
				continue
			}
		next:
			for x := 0; x < m; x++ {
				if P>>x&1 == 1 {
					continue
				}
				for _, M := range first[x] {
					if P&M == 0 {
						continue next
					}
				}
				for _, y := range second[x] {
					if P&y[0] != 0 && P&y[1] == 0 {
						continue next
					}
				}
				gain := f[P]
				for i, pi := range c[0] {
					a, b := pairs[pi][0], pairs[pi][1]
					if (a == x && P>>b&1 == 0 || b == x && P>>a&1 == 0) && P&int(s.ch[pi]) != 0 {
						gain += c[1][i]
					}
				}
				if gain > f[P|1<<x] {
					f[P|1<<x] = gain
				}
			}
		}
		if f[full] > 0 {
			u[v] = f[full]
		}
	}
	return u
}
func (w *worker) certOK(s *state, c [3][]int) bool {
	S := 0
	for i, l := range c[1] {
		if l < 0 {
			return false
		}
		S += l
		// the list written in the file must contain every challenger still possible for that pair
		if int(s.ch[c[0][i]])&^c[2][i] != 0 {
			return false
		}
	}
	if S == 0 {
		return false
	}
	u := w.maxima(s, c)
	return u[0]+u[2] <= S && u[1]+u[3] <= S
}

type parser struct {
	t []string
	i int
}

func (p *parser) next() string {
	if p.i >= len(p.t) {
		panic("tree ends too early")
	}
	p.i++
	return p.t[p.i-1]
}
func (p *parser) num() int {
	x, e := strconv.Atoi(p.next())
	if e != nil {
		panic("number expected " + p.t[p.i-1])
	}
	return x
}

func (w *worker) node(p *parser, s state, where string) {
	k := p.next()
	switch {
	case k == "X":
		if !w.contradictory(&s) {
			panic("X leaf not contradictory " + where)
		}
		w.leafX++
		return
	case k[0] == 'L':
		c, ok := w.certs[k[1:]]
		if !ok {
			panic("no certificate " + k)
		}
		w.leafC++
		if s.bad {
			return
		}
		if !w.certOK(&s, c) {
			panic("certificate fails " + k + " at " + where)
		}
		if w.leafC%101 == 0 { // controls on a sample
			S := 0
			for _, l := range c[1] {
				S += l
			}
			for i := range c[0] {
				d := [3][]int{c[0], append([]int{}, c[1]...), c[2]}
				d[1][i] += S + 1
				w.spH++
				if !w.certOK(&s, d) {
					w.spHr++
				}
				d[1][i] = 0
				w.spR++
				if !w.certOK(&s, d) {
					w.spRr++
				}
			}
		}
		return
	}
	w.branch++
	type child struct{ a, b, o int }
	var want []child
	var a, b, n int
	switch k {
	case "Q":
		a = p.num()
		n = p.num()
		if a < 0 || a >= m {
			panic("candidate out of range " + where)
		}
		for q := 0; q < 4; q++ {
			want = append(want, child{a, 0, q})
		}
	case "P":
		a, b = p.num(), p.num()
		n = p.num()
		if a < 0 || a >= m || b < 0 || b >= m {
			panic("candidate out of range " + where)
		}
		if a == b { // no possibility at all: the norms of a and a cannot be compared
			panic("branching over the norms of one candidate " + where)
		}
		if s.q[a] == 4 || s.q[b] == 4 {
			panic("P before Q")
		}
		for o := 0; o < nopt((int(s.q[b]-s.q[a])+4)%4); o++ {
			want = append(want, child{a, b, o})
		}
		for o := 0; o < nopt((int(s.q[a]-s.q[b])+4)%4); o++ {
			want = append(want, child{b, a, o})
		}
	case "F":
		a = p.num()
		n = p.num()
		if a < 0 || a >= len(pairs) {
			panic("pair out of range " + where)
		}
		for d := 0; d < m; d++ {
			if s.ch[a]>>d&1 == 1 {
				want = append(want, child{a, 0, d})
			}
		}
	default:
		panic("token " + k)
	}
	apply := func(c child) state {
		z := s
		switch k {
		case "Q":
			z.setq(c.a, c.o)
		case "P":
			z.setopt(c.a, c.b, c.o)
		case "F":
			z.ch[c.a] = 1 << c.o
		}
		return z
	}
	seen := map[child]bool{}
	for i := 0; i < n; i++ {
		var c child
		if k == "P" {
			c.a, c.b = p.num(), p.num()
		} else {
			c.a = a
		}
		c.o = p.num()
		// convention of the files: when the farther one beats the nearer one the only option, the arm, is numbered 0
		if k == "P" && beats[c.b][c.a] && s.q[c.a] != s.q[c.b] {
			if c.o != 0 {
				panic("illegal child " + where)
			}
			c.o = 2
		}
		legal := false
		for _, x := range want {
			legal = legal || x == c
		}
		if !legal || seen[c] {
			panic("illegal child " + where)
		}
		seen[c] = true
		z := apply(c)
		w.cnt++
		if w.cnt%53 == 0 && p.i < len(p.t) && p.t[p.i] != "X" { // control: would this branch be missed if it were not listed?
			w.mb++
			if k == "F" || !w.contradictory(&z) {
				w.mbr++
			}
		}
		w.node(p, z, where+fmt.Sprintf(" %s%d,%d,%d", k, c.a, c.b, c.o))
	}
	for _, c := range want {
		if !seen[c] {
			z := apply(c)
			if k == "F" || !w.contradictory(&z) {
				panic(fmt.Sprint("missing branch ", k, c, " at ", where))
			}
			w.absent++
		}
	}
}

func permute(n int, f func([]int)) {
	p := make([]int, n)
	for i := range p {
		p[i] = i
	}
	var r func(int)
	r = func(k int) {
		if k == n {
			f(p)
			return
		}
		for i := k; i < n; i++ {
			p[k], p[i] = p[i], p[k]
			r(k + 1)
			p[k], p[i] = p[i], p[k]
		}
	}
	r(0)
}

func loadT() [][8][8]bool {
	raw, _ := os.ReadFile("../data/tournaments8.json")
	var M [][8][8]int
	if e := json.Unmarshal(raw, &M); e != nil {
		panic(e)
	}
	r := make([][8][8]bool, len(M))
	for i := range M {
		for a := 0; a < 8; a++ {
			for b := 0; b < 8; b++ {
				r[i][a][b] = M[i][a][b] == 1
			}
		}
	}
	return r
}

// all labelled tournaments on 8 vertices, vertex by vertex, in-degree >=3 used for pruning; then orbits
func count() {
	T := loadT()
	code := func(M *[8][8]bool, p []int) uint32 {
		var c uint32
		for a := 0; a < 8; a++ {
			for b := a + 1; b < 8; b++ {
				c <<= 1
				if M[p[a]][p[b]] {
					c |= 1
				}
			}
		}
		return c
	}
	orb := make([]map[uint32]bool, len(T))
	tot := 0
	for i := range T {
		orb[i] = map[uint32]bool{}
		permute(8, func(p []int) { orb[i][code(&T[i], p)] = true })
		tot += len(orb[i])
		out := []int{}
		for a := 0; a < 8; a++ {
			k := 0
			for b := 0; b < 8; b++ {
				if T[i][a][b] {
					k++
				}
			}
			out = append(out, k)
		}
		fmt.Println("tournament", i+1, "labelled copies", len(orb[i]), "automorphisms", 40320/len(orb[i]), "out-degrees", out)
	}
	n, in, visited := 0, 0, 0
	per := make([]int, len(T))
	var M [8][8]bool
	var into [8]uint8
	var rec func(a, b int)
	rec = func(a, b int) {
		if a == 7 {
			visited++
			for x := 0; x < 8; x++ {
				if bits.OnesCount8(into[x]) < 3 {
					return
				}
			}
			for x := 0; x < 8; x++ {
				for y := x + 1; y < 8; y++ {
					if into[x]&into[y] == 0 {
						return
					}
				}
			}
			n++
			c := code(&M, []int{0, 1, 2, 3, 4, 5, 6, 7})
			for i := range T {
				if orb[i][c] {
					in++
					per[i]++
				}
			}
			return
		}
		na, nb := a, b+1
		if nb == 8 {
			na, nb = a+1, a+2
		}
		M[a][b] = true
		into[b] |= 1 << a
		rec(na, nb)
		M[a][b] = false
		into[b] &^= 1 << a
		into[a] |= 1 << b
		if !(nb == a+2 && na == a+1 && bits.OnesCount8(into[a]) < 3) {
			rec(na, nb)
		}
		into[a] &^= 1 << b
	}
	rec(0, 1)
	fmt.Println("labelled tournaments with a common beater for every pair:", n, "lying in one of the listed classes:", in, "per class", per, "sum of orbit sizes", tot, "full assignments reached", visited)
	if n != in || n != tot {
		fmt.Println("FAILS")
		os.Exit(1)
	}
	fmt.Println("THE LIST IS COMPLETE")
}

func main() {
	if os.Args[1] == "count" {
		count()
		return
	}
	m, _ = strconv.Atoi(os.Args[1])
	ti, _ := strconv.Atoi(os.Args[2])
	if len(os.Args) > 4 {
		control = os.Args[4]
	}
	raw, _ := os.ReadFile("../data/types.json")
	if e := json.Unmarshal(raw, &tab); e != nil {
		panic(e)
	}
	if m == 8 {
		beats = loadT()[ti-1]
	} else {
		for i := 0; i < 7; i++ {
			for _, d := range []int{1, 2, 4} {
				beats[i][(i+d)%7] = true
			}
		}
	}
	for a := 0; a < m; a++ {
		for b := a + 1; b < m; b++ {
			pairs = append(pairs, [2]int{a, b})
			for c := b + 1; c < m; c++ {
				tri = append(tri, [3]int{a, b, c})
			}
		}
	}
	certs := map[string][3][]int{}
	var jobs []string
	f, e := os.Open(os.Args[3])
	if e != nil {
		panic(e)
	}
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 1<<26), 1<<26)
	reject := func(a ...any) {
		fmt.Println(append([]any{"REJECTED"}, a...)...)
		os.Exit(1)
	}
	for sc.Scan() {
		l := sc.Text()
		F := strings.Fields(l)
		if len(F) < 2 || (F[0] != "J" && F[0] != "C") {
			reject("line that is neither a certificate nor a root")
		}
		if F[0] == "J" {
			jobs = append(jobs, l)
			continue
		}
		var c [3][]int
		for _, x := range F[2:] {
			y := strings.Split(x, ":")
			if len(y) != 3 {
				reject("certificate line", F[1])
			}
			for k := 0; k < 3; k++ {
				v, e := strconv.Atoi(y[k])
				if e != nil || v < 0 || (k == 0 && v >= len(pairs)) || (k == 2 && v >= 1<<m) {
					reject("certificate line", F[1])
				}
				c[k] = append(c[k], v)
			}
		}
		if _, ok := certs[F[1][1:]]; ok || len(F[1]) < 2 {
			reject("certificate name used twice", F[1])
		}
		certs[F[1][1:]] = c
	}
	if sc.Err() != nil {
		reject("reading the tree file", sc.Err())
	}
	// start state
	start := func(c1 int) state {
		var s state
		for i := range s.q {
			s.q[i] = 4
			for j := range s.opt[i] {
				s.opt[i][j] = -1
			}
		}
		for i, p := range pairs {
			for d := 0; d < m; d++ {
				if beats[d][p[0]] && beats[d][p[1]] {
					s.ch[i] |= 1 << d
				}
			}
			if s.ch[i] == 0 {
				panic("pair without common beater")
			}
		}
		s.setq(c1, 0)
		for x := 0; x < m; x++ {
			if x != c1 {
				s.nearer(c1, x)
			}
		}
		return s
	}
	// roots
	orbit := make([]int, m)
	for i := range orbit {
		orbit[i] = i
	}
	permute(m, func(p []int) {
		for a := 0; a < m; a++ {
			for b := 0; b < m; b++ {
				if beats[a][b] != beats[p[a]][p[b]] {
					return
				}
			}
		}
		for a := 0; a < m; a++ {
			if p[a] < orbit[a] {
				orbit[a] = p[a]
			}
		}
	})
	type root struct {
		d [3]int
		q map[[3]int]bool
	}
	roots := map[int]*root{}
	for _, j := range jobs {
		F := strings.Fields(strings.SplitN(j, "|", 2)[0])
		var x [7]int
		if len(F) != 8 || !strings.Contains(j, "|") {
			reject("root line")
		}
		for i := range x {
			v, e := strconv.Atoi(F[i+1])
			quadrant := i == 2 || i == 4 || i == 6
			if e != nil || v < 0 || (quadrant && v > 3) || (!quadrant && v >= m) {
				reject("root line: number out of range")
			}
			x[i] = v
		}
		r := roots[x[0]]
		if r == nil {
			r = &root{[3]int{x[1], x[3], x[5]}, map[[3]int]bool{}}
			roots[x[0]] = r
		}
		if r.d != [3]int{x[1], x[3], x[5]} {
			reject("roots differ")
		}
		if r.q[[3]int{x[2], x[4], x[6]}] {
			reject("root given twice")
		}
		r.q[[3]int{x[2], x[4], x[6]}] = true
	}
	w0 := &worker{memo: make([][]uint32, len(tri))}
	done := map[int]bool{}
	miss := 0
	for c1, r := range roots {
		done[orbit[c1]] = true
		for x := 0; x < 64; x++ {
			q := [3]int{x & 3, x >> 2 & 3, x >> 4}
			mir := [3]int{(4 - q[0]) % 4, (4 - q[1]) % 4, (4 - q[2]) % 4}
			if r.q[q] || r.q[mir] {
				continue
			}
			s := start(c1)
			for i := 0; i < 3; i++ {
				s.setq(r.d[i], q[i])
			}
			if !w0.contradictory(&s) {
				fmt.Println("REJECTED root case missing", c1, r.d, q)
				os.Exit(1)
			}
			miss++
		}
	}
	for x := 0; x < m; x++ {
		if !done[orbit[x]] {
			fmt.Println("REJECTED nearest candidate missing", x)
			os.Exit(1)
		}
	}
	var mu sync.Mutex
	nj := 0
	ws := []*worker{}
	var wg sync.WaitGroup
	for k := 0; k < 2; k++ {
		w := &worker{memo: make([][]uint32, len(tri)), certs: certs}
		ws = append(ws, w)
		wg.Add(1)
		go func() {
			defer wg.Done()
			for {
				mu.Lock()
				i := nj
				nj++
				mu.Unlock()
				if i >= len(jobs) {
					return
				}
				func() {
					defer func() {
						if e := recover(); e != nil {
							w.err = fmt.Sprint(e)
						}
					}()
					h := strings.SplitN(jobs[i], "|", 2)
					F := strings.Fields(h[0])
					c1, _ := strconv.Atoi(F[1])
					s := start(c1)
					for t := 2; t < 8; t += 2 {
						v, _ := strconv.Atoi(F[t])
						q, _ := strconv.Atoi(F[t+1])
						s.setq(v, q)
					}
					p := &parser{t: strings.Fields(h[1])}
					w.root++
					w.node(p, s, h[0])
					if p.i != len(p.t) {
						panic("rest of line")
					}
				}()
				if w.err != "" {
					return
				}
			}
		}()
	}
	wg.Wait()
	a, b := ws[0], ws[1]
	for _, w := range ws {
		if w.err != "" {
			fmt.Println("REJECTED", control, w.err)
			os.Exit(1)
		}
	}
	fmt.Println("ACCEPTED m", m, "tournament", ti, "candidates of least norm", len(roots), "root cases", a.root+b.root, "root cases absent and contradictory", miss,
		"branchings", a.branch+b.branch, "certificate leaves", a.leafC+b.leafC, "contradictory leaves", a.leafX+b.leafX, "absent branches contradictory", a.absent+b.absent, "certificates", len(certs))
	fmt.Println("  controls: heavy weight added", a.spH+b.spH, "rejected", a.spHr+b.spHr, "; one entry removed", a.spR+b.spR, "rejected", a.spRr+b.spRr, "; listed branch taken away", a.mb+b.mb, "rejected", a.mbr+b.mbr)
}
