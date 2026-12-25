// Proposition 7.5: verifies a case tree in integers. The maxima in (4) are computed by a search over the allowed rankings.
// usage: go -C tree_verify_rankings run . 7 1 ../trees/paley.txt      or      go -C tree_verify_rankings run . 8 i ../trees/gamma<i>.txt, i=1..4
// Checked: (1) every root case is present or contradictory; (2) every branching lists all possibilities, a missing one is contradictory
// (cyclic norms, or a candidate beaten by a farther one of its own quadrant); (3) at an X leaf some three candidates have no possible type in
// data/types.json; (4) at an L leaf sum_T L_T [some d in F(T) before both members of T] <= u_j for all rankings allowed in the quadrant j,
// u_1+u_3 <= S, u_2+u_4 <= S.
// Tree files: a line "C name T:L:F ..." is a certificate: for the pair number T (in the order 01, 02, ..., 12, 13, ...) the integer L_T and the
// set F of challengers it allows, as a bit mask. A line "J c a qa b qb d qd|..." is a root: c is the candidate of least norm, in Q1 = 0, and
// a, b, d, the first three candidates that beat c, lie in the quadrants qa, qb, qd (0..3 for Q1..Q4). After the bar the tree is written in
// prefix order: "Q i n" branches over the quadrant of i; "P a b n" over which of a, b has the smaller norm and the option of the other one, each
// child headed by "x y j", x nearer, j the number of the option of y relative to x in Table 4 (0 for the arm if y beats x, when it is the only
// option); "F T n" over the challenger of the pair T; n is the number of children. "X" is a contradictory leaf, "L..." names a certificate.
// The file is read strictly: every line is a certificate or a root, no certificate name, root or pair of a certificate occurs twice, all
// numbers are in range, a branching "P a b" has a != b, and every root line belongs to a root case.
package main

import (
	"bufio"
	"encoding/json"
	"fmt"
	"os"
	"strconv"
	"strings"
)

var m int
var B [8][8]bool
var P [][2]int
var D []uint
var T3 []int
var perm3 = [6][3]int{{0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}}

type cert struct {
	l  []int
	ch []uint
	s  int
}

var certs = map[string]*cert{}

type state struct {
	q  [8]int
	lt [8][8]bool // lt[a][b]: |a|<|b|
	op [8][8]int  // option of b relative to a (a nearer), -1 undecided
	ch [28]uint
}

func die(a ...any) { fmt.Println(append([]any{"REJECTED"}, a...)...); os.Exit(1) }

// normal form; false = contradictory
func (s *state) norm() bool {
	for a := 0; a < m; a++ {
		for b := 0; b < m; b++ {
			if a != b && s.q[a] >= 0 && s.q[a] == s.q[b] && B[a][b] {
				s.lt[a][b] = true // the nearer one of two candidates of a quadrant is not beaten by the other
			}
		}
	}
	for k := 0; k < m; k++ {
		for a := 0; a < m; a++ {
			for b := 0; b < m; b++ {
				if s.lt[a][k] && s.lt[k][b] {
					s.lt[a][b] = true
				}
			}
		}
	}
	for a := 0; a < m; a++ {
		if s.lt[a][a] {
			return false
		}
	}
	return true
}

// possible options of b relative to a (a nearer), as a list
func (s *state) opts(a, b int) []int {
	if s.q[a] == s.q[b] {
		if B[b][a] {
			return nil
		}
		return []int{0, 1}
	}
	if B[b][a] {
		return []int{2}
	}
	return []int{0, 1, 2}
}
func (s *state) cur(a, b int) []int {
	if s.op[a][b] >= 0 {
		return []int{s.op[a][b]}
	}
	return s.opts(a, b)
}

var pairAl = map[[2]int]int{{0, 0}: 0b0011, {0, 1}: 0b1001, {2, 0}: 0b0110, {2, 1}: 0b1100, {2, 2}: 0b1110, {1, 0}: 0b0011, {1, 1}: 0b0110, {1, 2}: 0b0111, {3, 0}: 0b1001, {3, 1}: 0b1100, {3, 2}: 0b1101}

type forb struct {
	two   [4][8][8]bool
	three [4][8][8][8]bool
}

// all exclusions known in the state; false if some triple of candidates is impossible
func (s *state) forbid(f *forb) bool {
	*f = forb{}
	for a := 0; a < m; a++ {
		for b := 0; b < m; b++ {
			if !s.lt[a][b] || s.q[a] < 0 || s.q[b] < 0 {
				continue
			}
			r := (s.q[b] - s.q[a] + 4) % 4
			al := 0
			for _, o := range s.cur(a, b) {
				al |= pairAl[[2]int{r, o}]
			}
			for v := 0; v < 4; v++ {
				if al>>v&1 == 0 {
					f.two[(v+s.q[a])%4][b][a] = true
				}
			}
		}
	}
	for c := 0; c < m; c++ {
		if s.q[c] < 0 {
			continue
		}
		for d := 0; d < m; d++ {
			if d == c || !s.lt[c][d] || s.q[d] < 0 {
				continue
			}
			for e := 0; e < m; e++ {
				if e == c || e == d || !s.lt[c][e] || s.q[e] < 0 || s.lt[e][d] {
					continue
				}
				if !s.lt[d][e] && d > e {
					continue
				}
				al := s.triple(c, d, e)
				if !s.lt[d][e] { // order of d, e open: union over both orders, indices of the ranking refer to (c,d,e)
					al2 := s.triple(c, e, d)
					for b := 0; b < 24; b++ {
						if al2>>b&1 == 1 {
							p := perm3[b%6]
							for i := range p {
								if p[i] > 0 {
									p[i] = 3 - p[i]
								}
							}
							for k, z := range perm3 {
								if z == p {
									al |= 1 << (b/6*6 + k)
								}
							}
						}
					}
				}
				if al == 0 {
					return false
				}
				t := [3]int{c, d, e}
				for b := 0; b < 24; b++ {
					if al>>b&1 == 0 {
						p := perm3[b%6]
						f.three[(b/6+s.q[c])%4][t[p[0]]][t[p[1]]][t[p[2]]] = true
					}
				}
			}
		}
	}
	return true
}
func (s *state) triple(c, d, e int) int {
	qd, qe := (s.q[d]-s.q[c]+4)%4, (s.q[e]-s.q[c]+4)%4
	al := 0
	for _, x := range s.cur(c, d) {
		for _, y := range s.cur(c, e) {
			for _, z := range s.cur(d, e) {
				al |= T3[(qd*4+qe)*27+x*9+y*3+z]
			}
		}
	}
	return al
}

var ndfs int64

// maximum of the certificate sum over allowed rankings of voters of quadrant v
func maxval(f *forb, v int, c *cert) int {
	best := 0
	var seq [8]int
	two, three := &f.two[v], &f.three[v]
	var rec func(k int, left uint, open uint32, val int)
	rec = func(k int, left uint, open uint32, val int) {
		if left == 0 { // a complete allowed ranking
			if val > best {
				best = val
			}
			return
		}
		rest := val // the most that can still be reached
		for t := range P {
			if open>>t&1 == 1 {
				rest += c.l[t]
			}
		}
		if rest <= best {
			return
		}
	next:
		for x := 0; x < m; x++ {
			if left>>x&1 == 0 {
				continue
			}
			for y := 0; y < m; y++ {
				if y != x && left>>y&1 == 1 && two[x][y] {
					continue next
				}
			}
			for i := 0; i < k; i++ {
				if two[seq[i]][x] {
					continue next
				}
				for j := i + 1; j < k; j++ {
					if three[seq[i]][seq[j]][x] {
						continue next
					}
				}
			}
			ndfs++
			o, w := open, val
			for t := range P {
				if o>>t&1 == 0 {
					continue
				}
				if P[t][0] == x || P[t][1] == x {
					o &^= 1 << t
				} else if c.ch[t]>>x&1 == 1 {
					o &^= 1 << t
					w += c.l[t]
				}
			}
			seq[k] = x
			rec(k+1, left&^(1<<x), o, w)
		}
	}
	op := uint32(0)
	for t := range P {
		if c.l[t] > 0 {
			op |= 1 << t
		}
	}
	rec(0, 1<<m-1, op, 0)
	return best
}

var tok []string
var pos, leaves, xleaves, branches int

func num() int {
	if pos >= len(tok) {
		die("tree ends too early")
	}
	n, err := strconv.Atoi(tok[pos])
	if err != nil {
		die("number expected", tok[pos])
	}
	pos++
	return n
}
func check(s state) {
	if pos >= len(tok) {
		die("tree ends too early")
	}
	switch h := tok[pos]; {
	case h == "X":
		pos++
		xleaves++
		var f forb
		if s.forbid(&f) {
			die("X leaf without impossible triple")
		}
	case h[0] == 'L':
		pos++
		leaves++
		c := certs[h]
		if c == nil {
			die("unknown certificate", h)
		}
		for t := range P {
			if c.l[t] < 0 || (c.l[t] > 0 && s.ch[t]&^c.ch[t] != 0) {
				die("certificate does not fit the challengers")
			}
		}
		var f forb
		if !s.forbid(&f) {
			return
		}
		var u [4]int
		for v := range u {
			u[v] = maxval(&f, v, c)
		}
		if c.s <= 0 || u[0]+u[2] > c.s || u[1]+u[3] > c.s {
			die("certificate fails", h, u, c.s)
		}
	case h == "Q":
		pos++
		branches++
		i, n := num(), num()
		if i < 0 || i >= m {
			die("candidate out of range", i)
		}
		if s.q[i] >= 0 {
			die("quadrant known")
		}
		k := 0
		for z := 0; z < 4; z++ {
			t := s
			t.q[i] = z
			ok := t.norm()
			if k < n && pos < len(tok) && tok[pos] == strconv.Itoa(z) {
				pos++
				k++
				check(t)
			} else if ok {
				die("missing quadrant")
			}
		}
		if k != n {
			die("children")
		}
	case h == "P":
		pos++
		branches++
		a, b, n := num(), num(), num()
		k := 0
		if a < 0 || a >= m || b < 0 || b >= m {
			die("candidate out of range", a, b)
		}
		if a == b { // the norms of a and a cannot be compared: such a branching has no possibility at all
			die("branching over the norms of one candidate", a)
		}
		if s.q[a] < 0 || s.q[b] < 0 {
			die("pair without quadrants")
		}
		for _, p := range [][2]int{{a, b}, {b, a}} {
			x, y := p[0], p[1]
			os := s.opts(x, y)
			if s.op[x][y] >= 0 {
				die("option already fixed")
			}
			for j, o := range os {
				t := s
				t.lt[x][y] = true
				t.op[x][y] = o
				ok := t.norm()
				if k < n && pos+2 < len(tok) && tok[pos] == strconv.Itoa(x) && tok[pos+1] == strconv.Itoa(y) && tok[pos+2] == strconv.Itoa(j) {
					pos += 3
					k++
					check(t)
				} else if ok {
					die("missing option", x, y, o)
				}
			}
		}
		if k != n {
			die("children")
		}
	case h == "F":
		pos++
		branches++
		t, n := num(), num()
		if t < 0 || t >= len(P) {
			die("pair out of range", t)
		}
		for i := 0; i < n; i++ {
			d := num()
			if d < 0 || d >= m || s.ch[t]>>d&1 == 0 {
				die("challenger repeated or impossible")
			}
			s.ch[t] &^= 1 << d
			z := s
			z.ch[t] = 1 << d
			check(z)
		}
		if s.ch[t] != 0 {
			die("missing challenger")
		}
	default:
		die("token", h)
	}
}

func main() {
	m, _ = strconv.Atoi(os.Args[1])
	if m == 7 {
		for i := 0; i < 7; i++ {
			for _, k := range []int{1, 2, 4} {
				B[i][(i+k)%7] = true
			}
		}
	} else {
		b, _ := os.ReadFile("../data/tournaments8.json")
		var t [][][]int
		if json.Unmarshal(b, &t) != nil {
			die("data/tournaments8.json")
		}
		i, _ := strconv.Atoi(os.Args[2])
		for a, r := range t[i-1] {
			for c, x := range r {
				B[a][c] = x == 1
			}
		}
	}
	b, _ := os.ReadFile("../data/types.json")
	json.Unmarshal(b, &T3)
	if len(T3) != 432 {
		die("table")
	}
	var root state
	for a := 0; a < m; a++ {
		for c := a + 1; c < m; c++ {
			if B[a][c] == B[c][a] {
				die("not a tournament")
			}
			var ms uint
			for d := 0; d < m; d++ {
				if B[d][a] && B[d][c] {
					ms |= 1 << d
				}
			}
			root.ch[len(P)] = ms
			P = append(P, [2]int{a, c})
			D = append(D, ms)
		}
	}
	for i := range root.q {
		root.q[i] = -1
		for j := range root.op[i] {
			root.op[i][j] = -1
		}
	}
	jobs := map[string]string{}
	f, err := os.Open(os.Args[3])
	if err != nil {
		die(err)
	}
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 1<<20), 1<<28)
	for sc.Scan() {
		l := sc.Text()
		if strings.HasPrefix(l, "C ") {
			w := strings.Fields(l)
			if len(w) < 2 || certs[w[1]] != nil {
				die("certificate line without a name, or a name used twice")
			}
			c := &cert{l: make([]int, len(P)), ch: make([]uint, len(P))}
			seenT := make([]bool, len(P))
			for _, z := range w[2:] {
				y := strings.Split(z, ":")
				if len(y) != 3 {
					die("certificate line")
				}
				t, e1 := strconv.Atoi(y[0])
				x, e2 := strconv.Atoi(y[1])
				ch, e3 := strconv.Atoi(y[2])
				if e1 != nil || e2 != nil || e3 != nil || t < 0 || t >= len(P) || x < 0 || ch < 0 || ch >= 1<<m {
					die("certificate line")
				}
				if seenT[t] { // S is the sum of the weights L_T: a pair must not be entered twice
					die("pair entered twice in a certificate", w[1], t)
				}
				seenT[t] = true
				c.l[t], c.ch[t] = x, uint(ch)
				c.s += x
			}
			certs[w[1]] = c
		} else if strings.HasPrefix(l, "J ") {
			h, r, found := strings.Cut(l, "|")
			if _, twice := jobs[h]; twice || !found {
				die("root line without a tree, or a root given twice")
			}
			jobs[h] = r
		} else if strings.TrimSpace(l) != "" {
			die("line that is neither a certificate nor a root")
		}
	}
	if sc.Err() != nil {
		die("reading the tree file", sc.Err())
	}
	// automorphism classes
	cls := make([]int, m)
	for i := range cls {
		cls[i] = i
	}
	var p [8]int
	var rec func(k int, used uint)
	rec = func(k int, used uint) {
		if k == m {
			for i := 0; i < m; i++ {
				a, b := i, p[i]
				for cls[a] != a {
					a = cls[a]
				}
				for cls[b] != b {
					b = cls[b]
				}
				if a < b {
					cls[b] = a
				} else {
					cls[a] = b
				}
			}
			return
		}
	nx:
		for x := 0; x < m; x++ {
			if used>>x&1 == 1 {
				continue
			}
			for i := 0; i < k; i++ {
				if B[i][k] != B[p[i]][x] {
					continue nx
				}
			}
			p[k] = x
			rec(k+1, used|1<<x)
		}
	}
	rec(0, 0)
	seen, roots := 0, 0
	for c := 0; c < m; c++ {
		if cls[c] != c {
			continue
		}
		roots++
		var bt []int
		for i := 0; i < m; i++ {
			if B[i][c] {
				bt = append(bt, i)
			}
		}
		for z := 0; z < 27; z++ {
			q := [3]int{z/9 + 1, z/3%3 + 1, z%3 + 1}
			first := 2
			for _, x := range q {
				if x != 2 {
					first = x
					break
				}
			}
			if first == 3 {
				continue // mirror image (exchange of the axes) of a listed case
			}
			s := root
			s.q[c] = 0
			for i := 0; i < m; i++ {
				if i != c {
					s.lt[c][i] = true
				}
			}
			for i, x := range q {
				s.q[bt[i]] = x
			}
			ok := s.norm()
			r, have := jobs[fmt.Sprintf("J %d %d %d %d %d %d %d", c, bt[0], q[0], bt[1], q[1], bt[2], q[2])]
			if !have {
				if ok {
					die("missing root case", c, q)
				}
				continue
			}
			seen++
			tok = strings.Fields(r)
			pos = 0
			check(s)
			if pos != len(tok) {
				die("trailing tokens")
			}
		}
	}
	if seen != len(jobs) {
		die("root lines that belong to no root case:", len(jobs)-seen)
	}
	fmt.Println("ACCEPTED m", m, "tournament", os.Args[2], "candidates of least norm", roots, "root cases", seen, "branchings", branches, "certificate leaves", leaves, "contradictory leaves", xleaves, "certificates", len(certs), "nodes of the search over rankings", ndfs)
}
