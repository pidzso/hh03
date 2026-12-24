// Proposition 7.5: finds a case tree by branch and bound. At each node a linear program in floating point bounds the least capture; its dual
// solution is rounded to an integer certificate, which is tested before it is written. Nothing in the paper rests on this program: the trees
// are checked by tree_verify_rankings and tree_verify_subsets, which describe the format of the files.
// usage: go -C tree_search run . 7 1 <seconds> <threads> <prefix> 1000 tri      or      go -C tree_search run . 8 i ..., i=1..4 for Gamma_i
// Writes <prefix>-tree.txt (roots already there are kept) and <prefix>-open.txt, which stays empty if no leaf is open. "tri" uses data/types.json.
package main

import (
	"encoding/json"
	"fmt"
	"math"
	"math/bits"
	"os"
	"sort"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"
)

var m, N, W, nP int
var beats [10][10]bool
var perm [][]int8 // positions: perm[r][c] = position of c
var bef [10][10][]uint64
var pairs [][2]int
var dom [][]int // dominators of pair
var deadline time.Time
var nR int // rows for captures

func genPerms() {
	p := make([]int8, m)
	used := make([]bool, m)
	var rec func(k int)
	rec = func(k int) {
		if k == m {
			q := make([]int8, m)
			copy(q, p)
			perm = append(perm, q)
			return
		}
		for i := 0; i < m; i++ {
			if !used[i] {
				used[i] = true
				p[i%m] = 0
				ord[k] = int8(i)
				rec2pos(k, i, p)
				rec(k + 1)
				used[i] = false
			}
		}
	}
	rec(0)
}

var ord [10]int8

func rec2pos(k, i int, p []int8) { p[i] = int8(k) }

type Opt struct {
	al  uint8 // allowed quadrant mask (bits 0..3) of {d<c}
	arm bool
}

func opp(q int) int   { return (q + 2) % 4 }
func bit(q int) uint8 { return 1 << uint(q) }

// c nearer, d farther
func options(qc, qd int, dBeats bool) []Opt {
	var o []Opt
	a, b := (qc+1)%4, (qc+3)%4
	if qd == qc {
		if dBeats {
			return nil
		}
		return []Opt{{bit(qc) | bit(a), false}, {bit(qc) | bit(b), false}}
	}
	if qd == opp(qc) {
		if !dBeats {
			o = append(o, Opt{bit(qd) | bit(a), false}, Opt{bit(qd) | bit(b), false})
		}
		return append(o, Opt{bit(qd) | bit(a) | bit(b), true})
	}
	if !dBeats {
		o = append(o, Opt{bit(qc) | bit(qd), false}, Opt{bit(qd) | bit(opp(qc)), false})
	}
	return append(o, Opt{15 &^ bit(opp(qd)), true})
}
func joint(qc, qx, qy int) uint8 {
	if opp(qx) == qy {
		return bit(opp(qc))
	}
	return bit(qx) | bit(qy)
}

type Node struct {
	q   [10]int8 // -1 unknown
	far [10]uint16
	typ [10][10]int8 // -1 undecided
	ch  []uint16
}

func (n *Node) clone() *Node {
	t := *n
	t.ch = append([]uint16(nil), n.ch...)
	return &t
}
func (n *Node) close() bool {
	for ch := true; ch; {
		ch = false
		for x := 0; x < m; x++ {
			for y := 0; y < m; y++ {
				if n.far[x]>>uint(y)&1 == 1 {
					if n.far[y]&^n.far[x] != 0 {
						n.far[x] |= n.far[y]
						ch = true
					}
				}
			}
		}
	}
	for x := 0; x < m; x++ {
		if n.far[x]>>uint(x)&1 == 1 {
			return false
		}
		for y := 0; y < m; y++ {
			if n.far[x]>>uint(y)&1 == 1 && n.q[x] >= 0 && n.q[x] == n.q[y] && !beats[x][y] {
				return false
			}
		}
	}
	return true
}

// effective option of the ordered pair c nearer, d farther; ok=false if undecided
func (n *Node) eff(c, d int) (Opt, bool) {
	if n.far[c]>>uint(d)&1 == 0 || n.q[c] < 0 || n.q[d] < 0 {
		return Opt{}, false
	}
	o := options(int(n.q[c]), int(n.q[d]), beats[d][c])
	if len(o) == 1 {
		return o[0], true
	}
	if n.typ[c][d] >= 0 {
		return o[n.typ[c][d]], true
	}
	return Opt{}, false
}

type Ws struct {
	no    [4][]uint64
	cap   map[string][]uint64
	binv  [][]float64
	cols  []Col
	val   []float64
	tabs  [8][256]float64
	stat  map[string]int
	pool  []*Cert
	tok   []string
	fl    []fbd
	fresh []string // certificates found in the current job
	id    int
	ncert int
	cnt   int
	fail  bool
}
type Col struct {
	v    int8
	r    int32
	mask uint64
}
type Cert struct {
	L    []int
	S    int
	ch   []uint16
	val  []int32
	uses int
	name string
	ord  []int32 // rankings by decreasing val
}

func newWs() *Ws {
	w := &Ws{cap: map[string][]uint64{}, stat: map[string]int{}}
	for v := range w.no {
		w.no[v] = make([]uint64, W)
	}
	w.val = make([]float64, N)
	return w
}
func (w *Ws) facts(n *Node) bool {
	for v := range w.no {
		for i := range w.no[v] {
			w.no[v][i] = 0
		}
	}
	if !w.list(n) {
		return false
	}
	for _, f := range w.fl {
		x := w.no[f.v]
		for i, z := range f.b {
			x[i] |= z
		}
	}
	return true
}

type fbd struct {
	v int8
	b []uint64
}

// list of forbidden sets of rankings per voter quadrant; false if a triple type is impossible
func (w *Ws) list(n *Node) bool {
	w.fl = w.fl[:0]
	var seen2 [4][10][10]bool
	var seen3 [4][10][10][10]bool
	or := func(v int, x, y int) {
		if !seen2[v][x][y] {
			seen2[v][x][y] = true
			w.fl = append(w.fl, fbd{int8(v), bef[x][y]})
		}
	}
	for c := 0; c < m; c++ {
		var arms []int
		for d := 0; d < m; d++ {
			if n.far[c]>>uint(d)&1 == 0 || n.q[d] < 0 {
				continue
			}
			forb := bit(opp(int(n.q[d])))
			if o, ok := n.eff(c, d); ok {
				forb |= 15 &^ o.al
				if o.arm {
					arms = append(arms, d)
				}
			}
			for v := 0; v < 4; v++ {
				if forb>>uint(v)&1 == 1 {
					or(v, d, c)
				}
			}
		}
		for i, x := range arms {
			for _, y := range arms[:i] {
				if n.q[x] == n.q[y] {
					continue
				}
				al := joint(int(n.q[c]), int(n.q[x]), int(n.q[y]))
				for v := 0; v < 4; v++ {
					if al>>uint(v)&1 == 0 && !seen2[v][x][c] && !seen2[v][y][c] {
						w.fl = append(w.fl, fbd{int8(v), befj[x][y][c]})
					}
				}
			}
		}
	}
	if !useTri {
		return true
	}
	oi := func(c, d int) int {
		if beats[d][c] {
			if n.q[c] == n.q[d] {
				return 3
			}
			return 2
		}
		if n.typ[c][d] >= 0 {
			return int(n.typ[c][d])
		}
		return 3
	}
	for c := 0; c < m; c++ {
		if n.q[c] < 0 {
			continue
		}
		qc := int(n.q[c])
		for d := 0; d < m; d++ {
			if n.far[c]>>uint(d)&1 == 0 || n.q[d] < 0 {
				continue
			}
			for e := 0; e < m; e++ {
				if n.far[d]>>uint(e)&1 == 0 || n.q[e] < 0 {
					continue
				}
				qd, qe := (int(n.q[d])+4-qc)%4, (int(n.q[e])+4-qc)%4
				al := tri[qd][qe][oi(c, d)][oi(c, e)][oi(d, e)]
				if al == 0 {
					return false
				}
				nx := ^al & nimp(qd, qe) & (1<<24 - 1)
				t := [3]int{c, d, e}
				for nx != 0 {
					b := bits.TrailingZeros32(nx)
					nx &= nx - 1
					v := (b/6 + qc) % 4
					p := per3[b%6]
					x, y, z := t[p[0]], t[p[1]], t[p[2]]
					if !seen2[v][x][y] && !seen2[v][y][z] && !seen2[v][x][z] && !seen3[v][x][y][z] {
						seen3[v][x][y][z] = true
						w.fl = append(w.fl, fbd{int8(v), bef3[x][y][z]})
					}
				}
			}
		}
	}
	return true
}

var useTri bool
var tri [4][4][4][4][4]uint32
var befj [10][10][10][]uint64 // x and y both before c
var bef3 [10][10][10][]uint64
var per3 = [6][3]int{{0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}}

func nimp(qd, qe int) uint32 { return 1<<24 - 1 }
func loadTri() {
	b, err := os.ReadFile("../data/types.json")
	if err != nil {
		panic(err)
	}
	var T []uint32
	if json.Unmarshal(b, &T) != nil {
		panic("tri")
	}
	for qd := 0; qd < 4; qd++ {
		for qe := 0; qe < 4; qe++ {
			for x := 0; x < 4; x++ {
				for y := 0; y < 4; y++ {
					for z := 0; z < 4; z++ {
						var a uint32
						for i := 0; i < 27; i++ {
							x1, y1, z1 := i/9, i/3%3, i%3
							if (x == 3 || x == x1) && (y == 3 || y == y1) && (z == 3 || z == z1) {
								a |= T[(qd*4+qe)*27+i]
							}
						}
						tri[qd][qe][x][y][z] = a
					}
				}
			}
		}
	}
	for a := 0; a < m; a++ {
		for b := 0; b < m; b++ {
			for c := 0; c < m; c++ {
				if a != b && b != c && a != c {
					z := make([]uint64, W)
					for i := range z {
						z[i] = bef[a][b][i] & bef[b][c][i]
					}
					bef3[a][b][c] = z
				}
			}
		}
	}
}
func (w *Ws) capv(ch []uint16) []uint64 {
	key := fmt.Sprint(ch)
	if c, ok := w.cap[key]; ok {
		return c
	}
	if len(w.cap) > 60 {
		w.cap = map[string][]uint64{}
	}
	c := make([]uint64, N)
	for t, p := range pairs {
		for d := 0; d < m; d++ {
			if ch[t]>>uint(d)&1 == 1 {
				ba, bb := bef[d][p[0]], bef[d][p[1]]
				for i := range ba {
					z := ba[i] & bb[i]
					for z != 0 {
						k := bits.TrailingZeros64(z)
						z &= z - 1
						c[i*64+k] |= 1 << uint(t)
					}
				}
			}
		}
	}
	w.cap[key] = c
	return c
}

func (w *Ws) values(L []float64, cv []uint64) {
	nb := (nR + 7) / 8
	for b := 0; b < nb; b++ {
		for x := 1; x < 256; x++ {
			lo := bits.TrailingZeros(uint(x))
			v := w.tabs[b][x&(x-1)]
			if b*8+lo < nR {
				v += L[b*8+lo]
			}
			w.tabs[b][x] = v
		}
	}
	switch {
	case nb <= 4:
		for r, z := range cv {
			w.val[r] = w.tabs[0][z&255] + w.tabs[1][z>>8&255] + w.tabs[2][z>>16&255] + w.tabs[3][z>>24&255]
		}
	default:
		for r, z := range cv {
			s := 0.0
			for b := 0; b < nb; b++ {
				s += w.tabs[b][z>>(8*uint(b))&255]
			}
			w.val[r] = s
		}
	}
}

// top few allowed rankings per quadrant with value > u
func (w *Ws) price(v int, u float64, k int) []int32 {
	type rv struct {
		r int32
		x float64
	}
	var best []rv
	thr := u + 1e-9
	no := w.no[v]
	for i := 0; i < W; i++ {
		z := ^no[i]
		if i == W-1 && N%64 != 0 {
			z &= 1<<uint(N%64) - 1
		}
		for z != 0 {
			b := bits.TrailingZeros64(z)
			z &= z - 1
			r := i*64 + b
			if x := w.val[r]; x > thr {
				p := len(best)
				if p < k {
					best = append(best, rv{})
				} else {
					p--
				}
				for p > 0 && best[p-1].x < x {
					best[p] = best[p-1]
					p--
				}
				best[p] = rv{int32(r), x}
				if len(best) == k {
					thr = best[k-1].x
				}
			}
		}
	}
	o := make([]int32, len(best))
	for i, b := range best {
		o[i] = b.r
	}
	return o
}

type Sol struct {
	s    float64
	cols []Col
	x    []float64
	L    []float64
	opt  bool
}

// max s : for rows t: s - sum cap_t y <= eps_t ; quadrant rows 0..3: sum y_v -/+ g <= 0 or 1/2
// variables: 0 = s, 1 = g, 2+nRows.. slack, then columns
func (w *Ws) lp(n *Node, seed []Col, target float64) Sol {
	cv := w.capv(n.ch)
	R := nR + 4
	cols := make([]Col, 0, 400)
	for _, c := range seed {
		if w.no[c.v][c.r>>6]>>(uint(c.r)&63)&1 == 0 {
			c.mask = cv[c.r]
			cols = append(cols, c)
		}
	}
	// binv
	B := make([][]float64, R)
	for i := range B {
		B[i] = make([]float64, R)
		B[i][i] = 1
	}
	xb := make([]float64, R)
	basis := make([]int, R) // -1-i slack i ; 0 s ; 1 g ; 2+j col j
	for i := range basis {
		basis[i] = -1 - i
	}
	for i := 0; i < nR; i++ {
		xb[i] = 1e-9 * (1 + float64((i*7919)%97)/97)
	}
	xb[nR] = 1e-9
	xb[nR+1] = .5
	xb[nR+2] = 1.5e-9
	xb[nR+3] = .5
	pi := make([]float64, R)
	inS, inG := false, false
	dir := make([]float64, R)
	colvec := func(j int) {
		// dir = B * a_j
		for i := 0; i < R; i++ {
			bi := B[i]
			s := 0.0
			switch {
			case j < 0:
				s = bi[-1-j]
			case j == 0:
				for t := 0; t < nR; t++ {
					s += bi[t]
				}
			case j == 1:
				s = -bi[nR] - bi[nR+2] + bi[nR+1] + bi[nR+3]
			default:
				c := &cols[j-2]
				z := c.mask
				for z != 0 {
					t := bits.TrailingZeros64(z)
					z &= z - 1
					s -= bi[t]
				}
				s += bi[nR+int(c.v)]
			}
			dir[i] = s
		}
	}
	sval := func() float64 {
		for i, b := range basis {
			if b == 0 {
				return xb[i]
			}
		}
		return 0
	}
	opt := false
	inb := map[int]bool{}
	for it := 0; it < 3000; it++ {
		// pi = c_B B : cost only on s
		for t := range pi {
			pi[t] = 0
		}
		for i, b := range basis {
			if b == 0 {
				copy(pi, B[i])
			}
		}
		// reduced cost of var j: c_j - pi a_j >0 enters
		bj, br := math.MinInt32, 1e-9
		if !inS {
			bj, br = 0, 1
		} else {
			if !inG {
				rc := -(-pi[nR] - pi[nR+2] + pi[nR+1] + pi[nR+3])
				if rc > br {
					bj, br = 1, rc
				}
			}
			for t := 0; t < R; t++ {
				if -pi[t] > br && !inb[-1-t] {
					bj, br = -1-t, -pi[t]
				}
			}
			for j := range cols {
				c := &cols[j]
				s := -pi[nR+int(c.v)]
				z := c.mask
				for z != 0 {
					t := bits.TrailingZeros64(z)
					z &= z - 1
					s += pi[t]
				}
				if s > br && !inb[2+j] {
					bj, br = 2+j, s
				}
			}
		}
		if bj == math.MinInt32 {
			// global pricing
			w.stat["price"]++
			w.values(pi, cv)
			added := false
			for v := 0; v < 4; v++ {
				for _, r := range w.price(v, pi[nR+v]+1e-9, 6) {
					cols = append(cols, Col{int8(v), r, cv[r]})
					added = true
				}
			}
			if !added {
				opt = true
				break
			}
			continue
		}
		colvec(bj)
		lr, lt := -1, math.Inf(1)
		for i := 0; i < R; i++ {
			if dir[i] > 1e-9 {
				t := xb[i] / dir[i]
				if t < lt-1e-13 || (t < lt+1e-13 && lr >= 0 && dir[i] > dir[lr]) {
					lt, lr = t, i
				}
			}
		}
		if lr < 0 {
			panic("unbounded")
		}
		if lt < 0 {
			lt = 0
		}
		for i := 0; i < R; i++ {
			if i != lr {
				xb[i] -= lt * dir[i]
				if xb[i] < 0 {
					xb[i] = 0
				}
			}
		}
		xb[lr] = lt
		pv := 1 / dir[lr]
		br2 := B[lr]
		for k := range br2 {
			br2[k] *= pv
		}
		for i := 0; i < R; i++ {
			if i != lr && dir[i] != 0 {
				f := dir[i]
				bi := B[i]
				for k := range bi {
					bi[k] -= f * br2[k]
				}
			}
		}
		if basis[lr] == 0 {
			inS = false
		}
		if basis[lr] == 1 {
			inG = false
		}
		delete(inb, basis[lr])
		basis[lr] = bj
		inb[bj] = true
		if bj == 0 {
			inS = true
		}
		if bj == 1 {
			inG = true
		}
		if it%10 == 0 && sval() > target {
			break
		}
	}
	so := Sol{s: sval(), opt: opt, L: append([]float64(nil), pi[:nR]...)}
	for i, b := range basis {
		if b >= 2 && xb[i] > 1e-8 {
			so.cols = append(so.cols, cols[b-2])
			so.x = append(so.x, xb[i])
		}
	}
	w.cols = cols
	return so
}

func (w *Ws) certify(n *Node, L []float64) *Cert {
	cv := w.capv(n.ch)
	mx := 0.0
	for _, x := range L {
		mx = math.Max(mx, x)
	}
	li := make([]float64, nR)
	for _, k := range certScales {
		S := 0
		for i, x := range L {
			li[i] = math.Round(math.Max(x, 0) / mx * float64(k))
			S += int(li[i])
		}
		if S == 0 {
			continue
		}
		w.values(li, cv)
		if w.checkVals(S) {
			c := &Cert{S: S, ch: append([]uint16(nil), n.ch...), val: make([]int32, N)}
			for _, x := range li {
				c.L = append(c.L, int(x))
			}
			mxv := 0
			for r, x := range w.val {
				c.val[r] = int32(x)
				if int(x) > mxv {
					mxv = int(x)
				}
			}
			if mxv < 1<<20 {
				cnt := make([]int32, mxv+2)
				for _, x := range c.val {
					cnt[mxv-int(x)+1]++
				}
				for i := 1; i <= mxv+1; i++ {
					cnt[i] += cnt[i-1]
				}
				c.ord = make([]int32, N)
				for r, x := range c.val {
					c.ord[cnt[mxv-int(x)]] = int32(r)
					cnt[mxv-int(x)]++
				}
			} else {
				c.ord = make([]int32, N)
				for r := range c.ord {
					c.ord[r] = int32(r)
				}
				sort.Slice(c.ord, func(i, j int) bool { return c.val[c.ord[i]] > c.val[c.ord[j]] })
			}
			return c
		}
	}
	return nil
}

var certScales []int

const poolMax = 3000

var runID int64
var treeOut *os.File
var statCert bool
var hist = map[[2]int]int{}

func (w *Ws) checkVals(S int) bool {
	var u [4]float64
	for v := 0; v < 4; v++ {
		if p := w.price(v, -1, 1); len(p) > 0 {
			u[v] = w.val[p[0]]
		}
	}
	return u[0]+u[2] <= float64(S) && u[1]+u[3] <= float64(S)
}
func (w *Ws) checkCert(c *Cert, n *Node) bool {
	for t := range n.ch {
		if c.L[t] > 0 && n.ch[t]&^c.ch[t] != 0 {
			return false
		}
	}
	var u [4]int
	for _, v := range [4]int{0, 2, 1, 3} {
		no := w.no[v]
		for _, r := range c.ord {
			if no[r>>6]>>(uint(r)&63)&1 == 0 {
				u[v] = int(c.val[r])
				break
			}
		}
		if v == 2 && u[0]+u[2] > c.S {
			return false
		}
	}
	return u[1]+u[3] <= c.S
}

var openMu sync.Mutex
var openBest float64
var openOut *os.File
var nOpen, nLeaf, nNode, nLP, nCut, nNo int64
var maxOpen int64

func (n *Node) String() string {
	var ty []string
	for c := 0; c < m; c++ {
		for d := 0; d < m; d++ {
			if o, ok := n.eff(c, d); ok {
				s := fmt.Sprintf("%d<%d:", c, d)
				if o.arm {
					s += "arm"
				} else {
					for v := 0; v < 4; v++ {
						if o.al>>uint(v)&1 == 1 {
							s += strconv.Itoa(v + 1)
						}
					}
				}
				ty = append(ty, s)
			} else if n.far[c]>>uint(d)&1 == 1 {
				ty = append(ty, fmt.Sprintf("%d<%d:?", c, d))
			}
		}
	}
	return fmt.Sprint(n.q[:m], ty)
}

type branch struct {
	head  string
	lab   []string
	score [3]float64
	kids  []*Node
}

func (w *Ws) rec(n *Node, seed []Col, depth int) {
	atomic.AddInt64(&nNode, 1)
	if time.Now().After(deadline) || atomic.LoadInt64(&nOpen) >= maxOpen {
		atomic.AddInt64(&nCut, 1)
		w.fail = true
		return
	}
	if !w.facts(n) {
		w.tok = append(w.tok, "X")
		atomic.AddInt64(&nLeaf, 1)
		return
	}
	w.cnt++
	if w.cnt%100 == 0 {
		sort.SliceStable(w.pool, func(i, j int) bool { return w.pool[i].uses > w.pool[j].uses })
		if len(w.pool) > poolMax {
			w.pool = w.pool[:poolMax/2]
		}
	}
	for _, c := range w.pool {
		if w.checkCert(c, n) {
			c.uses++
			w.tok = append(w.tok, c.name)
			atomic.AddInt64(&nLeaf, 1)
			return
		}
	}
	atomic.AddInt64(&nLP, 1)
	so := w.lp(n, seed, .5+.004)
	if so.opt && so.s <= .5+1e-6 {
		c := w.certify(n, so.L)
		if c != nil {
			c.uses = 1
			w.ncert++
			c.name = fmt.Sprintf("L%d.%d.%d", runID, w.id, w.ncert)
			w.tok = append(w.tok, c.name)
			var sb strings.Builder
			fmt.Fprintf(&sb, "C %s", c.name)
			for t, x := range c.L {
				if x > 0 {
					fmt.Fprintf(&sb, " %d:%d:%d", t, x, c.ch[t])
				}
			}
			w.fresh = append(w.fresh, sb.String())
			if statCert {
				k, mx := 0, 0
				for _, x := range c.L {
					if x > 0 {
						k++
					}
					if x > mx {
						mx = x
					}
				}
				openMu.Lock()
				hist[[2]int{k, mx}]++
				openMu.Unlock()
			}
			w.pool = append(w.pool, c)
			atomic.AddInt64(&nLeaf, 1)
			return
		}
		atomic.AddInt64(&nNo, 1)
		w.fail = true
		return
	}
	cols := so.cols
	keep := append([]Col(nil), cols...)
	if len(w.cols) < 300 {
		keep = append([]Col(nil), w.cols...)
	}
	viol := func(k *Node) float64 {
		if !w.list(k) {
			return 1
		}
		s := 0.0
		for i, c := range cols {
			for _, f := range w.fl {
				if f.v == c.v && f.b[c.r>>6]>>(uint(c.r)&63)&1 == 1 {
					s += so.x[i]
					break
				}
			}
		}
		return s
	}
	var best *branch
	consider := func(head string, lab []string, kids []*Node, vi []float64) {
		if len(kids) == 0 {
			best = &branch{head: head, score: [3]float64{1e9, 0, 0}}
			return
		}
		mn, sum, pos := 1e9, 0.0, 0.0
		for _, x := range vi {
			mn = math.Min(mn, x)
			sum += x
			if x > 1e-7 {
				pos++
			}
		}
		if pos == 0 {
			return
		}
		sc := [3]float64{mn, pos / float64(len(kids)), sum / float64(len(kids))}
		if best == nil || sc[0] > best.score[0]+1e-9 || (sc[0] > best.score[0]-1e-9 && (sc[1] > best.score[1]+1e-9 || (sc[1] > best.score[1]-1e-9 && sc[2] > best.score[2]))) {
			best = &branch{head, lab, sc, kids}
		}
	}
	unk := false
	for i := 0; i < m; i++ {
		if n.q[i] >= 0 {
			continue
		}
		unk = true
		var kids []*Node
		var vi []float64
		var lab []string
		for z := 0; z < 4; z++ {
			k := n.clone()
			k.q[i] = int8(z)
			for e := 0; e < m; e++ {
				if e != i && int(k.q[e]) == z {
					if beats[e][i] {
						k.far[e] |= 1 << uint(i)
					} else {
						k.far[i] |= 1 << uint(e)
					}
				}
			}
			if k.close() {
				kids = append(kids, k)
				lab = append(lab, strconv.Itoa(z))
				vi = append(vi, viol(k))
			}
		}
		consider(fmt.Sprintf("Q %d", i), lab, kids, vi)
	}
	if best == nil || best.score[0] < 1e-7 {
		for a := 0; a < m; a++ {
			for b := a + 1; b < m; b++ {
				if n.q[a] < 0 || n.q[b] < 0 {
					continue
				}
				if _, ok := n.eff(a, b); ok {
					continue
				}
				if _, ok := n.eff(b, a); ok {
					continue
				}
				var kids []*Node
				var vi []float64
				var lab []string
				for s := 0; s < 2; s++ {
					x, y := a, b
					if s == 1 {
						x, y = b, a
					}
					if n.far[y]>>uint(x)&1 == 1 {
						continue
					}
					os := options(int(n.q[x]), int(n.q[y]), beats[y][x])
					for j := range os {
						k := n.clone()
						k.far[x] |= 1 << uint(y)
						k.typ[x][y] = int8(j)
						if k.close() {
							kids = append(kids, k)
							lab = append(lab, fmt.Sprintf("%d %d %d", x, y, j))
							vi = append(vi, viol(k))
						}
					}
				}
				consider(fmt.Sprintf("P %d %d", a, b), lab, kids, vi)
			}
		}
	}
	if (best == nil || best.score[0] < 1e-7) && (!unk || best == nil) {
		for t := range n.ch {
			if bits.OnesCount16(n.ch[t]) < 2 {
				continue
			}
			var kids []*Node
			var vi []float64
			var lab []string
			for d := 0; d < m; d++ {
				if n.ch[t]>>uint(d)&1 == 1 {
					k := n.clone()
					k.ch[t] = 1 << uint(d)
					kids = append(kids, k)
					lab = append(lab, strconv.Itoa(d))
					s := 0.0
					for i, c := range cols {
						if perm[c.r][d] < perm[c.r][pairs[t][0]] && perm[c.r][d] < perm[c.r][pairs[t][1]] {
							s += so.x[i]
						}
					}
					vi = append(vi, math.Max(0, so.s-s-1e-7))
				}
			}
			consider(fmt.Sprintf("F %d", t), lab, kids, vi)
		}
	}
	if best == nil {
		// no undecided thing separates the witness
		w.facts(n)
		so = w.lp(n, keep, 2)
		if so.s <= .5+1e-6 {
			atomic.AddInt64(&nNo, 1)
			w.fail = true
			w.fail = true
			return
		}
		atomic.AddInt64(&nOpen, 1)
		w.fail = true
		openMu.Lock()
		if so.s > openBest {
			openBest = so.s
		}
		fmt.Fprintln(openOut, "OPEN", so.s, n, n.ch)
		for i, c := range so.cols {
			o := make([]byte, m)
			for x := 0; x < m; x++ {
				o[perm[c.r][x]] = byte('0' + x)
			}
			fmt.Fprintf(openOut, "  Q%d %s %.5f\n", c.v+1, o, so.x[i])
		}
		openMu.Unlock()
		return
	}
	w.tok = append(w.tok, best.head, strconv.Itoa(len(best.kids)))
	for i, k := range best.kids {
		w.tok = append(w.tok, best.lab[i])
		w.rec(k, keep, depth+1)
	}
}

func main() {
	m, _ = strconv.Atoi(os.Args[1])
	secs, _ := strconv.ParseFloat(os.Args[3], 64)
	th, _ := strconv.Atoi(os.Args[4])
	pre := os.Args[5]
	maxOpen = 1 << 40
	if len(os.Args) > 6 {
		maxOpen, _ = strconv.ParseInt(os.Args[6], 10, 64)
	}
	if m == 7 {
		for i := 0; i < 7; i++ {
			for _, k := range []int{1, 2, 4} {
				beats[i][(i+k)%7] = true
			}
		}
	} else {
		b, _ := os.ReadFile("../data/tournaments8.json")
		var t [][][]int
		if json.Unmarshal(b, &t) != nil {
			panic("data/tournaments8.json")
		}
		i, _ := strconv.Atoi(os.Args[2])
		for a, r := range t[i-1] {
			for c, x := range r {
				beats[a][c] = x == 1
			}
		}
	}
	for i := 1; i <= 60; i++ {
		certScales = append(certScales, i)
	}
	certScales = append(certScales, 72, 84, 90, 120, 180, 210, 420, 840, 2520, 27720, 100000, 1000000)
	genPerms()
	N = len(perm)
	W = (N + 63) / 64
	for a := 0; a < m; a++ {
		for b := 0; b < m; b++ {
			bef[a][b] = make([]uint64, W)
			for r := range perm {
				if perm[r][a] < perm[r][b] {
					bef[a][b][r>>6] |= 1 << uint(r&63)
				}
			}
		}
	}
	var root Node
	for a := 0; a < m; a++ {
		for b := a + 1; b < m; b++ {
			pairs = append(pairs, [2]int{a, b})
			var ms uint16
			for d := 0; d < m; d++ {
				if beats[d][a] && beats[d][b] {
					ms |= 1 << uint(d)
				}
			}
			if ms == 0 {
				panic("pair without common beater")
			}
			root.ch = append(root.ch, ms)
		}
	}
	nP = len(pairs)
	nR = nP
	for _, a := range os.Args[6:] {
		if a == "stat" {
			statCert = true
		}
		if a == "tri" {
			useTri = true
			loadTri()
		}
	}
	for a := 0; a < m; a++ {
		for b := 0; b < m; b++ {
			for c := 0; c < m; c++ {
				if a != b && b != c && a != c {
					z := make([]uint64, W)
					for i := range z {
						z[i] = bef[a][c][i] & bef[b][c][i]
					}
					befj[a][b][c] = z
				}
			}
		}
	}
	openOut, _ = os.Create(pre + "-open.txt")
	// automorphism orbits
	var reps []int
	seen := map[int]bool{}
	for c := 0; c < m; c++ {
		if seen[c] {
			continue
		}
		reps = append(reps, c)
		for _, p := range perm {
			ok := true
			for a := 0; a < m && ok; a++ {
				for b := 0; b < m; b++ {
					if beats[a][b] != beats[p[a]][p[b]] {
						ok = false
						break
					}
				}
			}
			if ok {
				seen[int(p[c])] = true
			}
		}
	}
	fmt.Println("m", m, "tournament", os.Args[2], "candidates of least norm", reps)
	deadline = time.Now().Add(time.Duration(secs * float64(time.Second)))
	for i := range root.q {
		root.q[i] = -1
		for j := range root.typ[i] {
			root.typ[i][j] = -1
		}
	}
	type task struct {
		n    *Node
		head string
	}
	doneJobs := map[string]bool{}
	if b, err := os.ReadFile(pre + "-tree.txt"); err == nil {
		for _, l := range strings.Split(string(b), "\n") {
			if strings.HasPrefix(l, "J ") {
				doneJobs[strings.SplitN(l, "|", 2)[0]] = true
			}
		}
	}
	runID = time.Now().Unix() % 1000000
	treeOut, _ = os.OpenFile(pre+"-tree.txt", os.O_APPEND|os.O_CREATE|os.O_WRONLY, 0644)
	jobs := make(chan task, 100000)
	for _, c := range reps {
		t0 := root.clone()
		t0.q[c] = 0
		for i := 0; i < m; i++ {
			if i != c {
				t0.far[c] |= 1 << uint(i)
			}
		}
		// fix quadrants of the three candidates beaten first
		var bt []int
		for i := 0; i < m; i++ {
			if beats[i][c] {
				bt = append(bt, i)
			}
		}
		var split func(n *Node, k int, sw bool)
		split = func(n *Node, k int, sw bool) {
			if k == 3 {
				h := fmt.Sprintf("J %d %d %d %d %d %d %d", c, bt[0], n.q[bt[0]], bt[1], n.q[bt[1]], bt[2], n.q[bt[2]])
				if !doneJobs[h] {
					jobs <- task{n, h}
				}
				return
			}
			for z := 1; z < 4; z++ {
				if !sw && z == 3 {
					continue // reflection x<->y: first candidate outside {Q1,Q3} is put in Q2
				}
				t := n.clone()
				t.q[bt[k]] = int8(z)
				for e := 0; e < m; e++ {
					if e != bt[k] && int(t.q[e]) == z {
						if beats[e][bt[k]] {
							t.far[e] |= 1 << uint(bt[k])
						} else {
							t.far[bt[k]] |= 1 << uint(e)
						}
					}
				}
				if t.close() {
					split(t, k+1, sw || z == 1)
				}
			}
		}
		split(t0, 0, false)
	}
	close(jobs)
	total := len(jobs)
	t0 := time.Now()
	var wg sync.WaitGroup
	var done int64
	for i := 0; i < th; i++ {
		wg.Add(1)
		go func(id int) {
			defer wg.Done()
			w := newWs()
			w.id = id
			for j := range jobs {
				w.tok, w.fail = w.tok[:0], false
				w.rec(j.n, nil, 0)
				openMu.Lock()
				for _, c := range w.fresh {
					fmt.Fprintln(treeOut, c)
				}
				if !w.fail {
					fmt.Fprintln(treeOut, j.head+"|"+strings.Join(w.tok, " "))
					atomic.AddInt64(&done, 1)
				}
				openMu.Unlock()
				w.fresh = w.fresh[:0]
			}
		}(i)
	}
	fin := make(chan bool)
	go func() { wg.Wait(); fin <- true }()
	rep := func() {
		fmt.Printf("t %.0f jobs %d/%d nodes %d lp %d leaves %d open %d bestopen %.5f cut %d nocert %d\n", time.Since(t0).Seconds(), done, total, nNode, nLP, nLeaf, nOpen, openBest, nCut, nNo)
	}
	for {
		select {
		case <-fin:
			rep()
			if statCert {
				fmt.Println("new certificates by (support, max weight):", hist)
			}
			return
		case <-time.After(20 * time.Second):
			rep()
		}
	}
}
