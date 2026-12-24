// Section 7.2: the table of the types of three candidates, second computation, in integers only.
// For a type, a quadrant of the voter and a ranking r0, r1, r2 of c, d, e the voter exists if and only if for some sign pairs s1, s2
// all four forms of v-r0 are less than the form s1 of v-r1, and all four forms of v-r1 are less than the form s2 of v-r2.
// The unknowns are the 8 absolute values of the coordinates, all > 0. A strict homogeneous system A x > 0, x > 0 has no solution if and only if
// there is y >= 0, y != 0 with A^T y <= 0. An integer simplex method gives y or an example x; separate routines verify both: the certificate y
// by its definition, the example by computing the quadrants, options and distances of integer points.
// The encoding of the table is described in types_first.py.
// usage: go -C types_second run . [control]
// With "control" the condition |d| < |e| is dropped; the table is then another one and the run must report FAILS.
package main

import (
	"encoding/json"
	"fmt"
	"os"
)

type vec [8]int64 // cx cy dx dy ex ey vx vy magnitudes

var sg = [4][2]int64{{1, 1}, {-1, 1}, {-1, -1}, {1, -1}}
var perms = [6][3]int{{0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}}

func add(a, b vec, k int64) vec {
	for i := range a {
		a[i] += k * b[i]
	}
	return a
}

// coordinate forms of point p (0 c,1 d,2 e,3 v) in quadrant q
func pt(p, q int) [2]vec {
	var r [2]vec
	r[0][2*p] = sg[q][0]
	r[1][2*p+1] = sg[q][1]
	return r
}
func rotcw(p [2]vec, k int) [2]vec { // k clockwise quarter turns: (x,y)->(y,-x)
	for ; k > 0; k-- {
		var z vec
		p = [2]vec{p[1], add(z, p[0], -1)}
	}
	return p
}
func nopt(q int) int {
	if q == 0 {
		return 2
	}
	return 3
}

// rows (>0) saying: a in Q1, b in quadrant q (relative), option o
func optRows(a, b [2]vec, q, o int) []vec {
	U := add(b[0], b[1], 1)
	W := add(b[0], b[1], -1)
	s := add(a[0], a[1], 1)
	w := add(a[0], a[1], -1)
	var z vec
	neg := func(x vec) vec { return add(z, x, -1) }
	dx := add(b[0], a[0], -1)
	dy := add(b[1], a[1], -1)
	switch q {
	case 0:
		if o == 0 {
			return []vec{add(dy, dx, -1), add(dy, dx, 1)}
		}
		return []vec{add(dx, dy, -1), add(dx, dy, 1)}
	case 2:
		switch o {
		case 0:
			return []vec{neg(add(W, s, 1))}
		case 1:
			return []vec{add(W, s, -1)}
		}
		return []vec{add(W, s, 1), add(s, W, -1)}
	case 1:
		switch o {
		case 0:
			return []vec{add(U, s, -1)}
		case 1:
			return []vec{neg(add(U, w, 1))}
		}
		return []vec{add(U, w, 1), add(s, U, -1)}
	}
	switch o {
	case 0:
		return []vec{add(U, s, -1)}
	case 1:
		return []vec{add(w, U, -1)}
	}
	return []vec{add(U, w, -1), add(s, U, -1)}
}

func g(a, b int64) int64 {
	if a < 0 {
		a = -a
	}
	if b < 0 {
		b = -b
	}
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

// solve: max 1.y s.t. A^T y<=0, y>=0. returns (y,nil) if a nonzero y exists else (nil,x) with A x>=1, x>=0 (scaled integers)
func solve(A []vec) ([]int64, []int64) {
	n := len(A)
	m := 8
	N := n + m
	T := make([][]int64, m+1)
	for i := 0; i < m; i++ {
		T[i] = make([]int64, N)
		for j := 0; j < n; j++ {
			T[i][j] = A[j][i]
		}
		T[i][n+i] = 1
	}
	T[m] = make([]int64, N)
	for j := 0; j < n; j++ {
		T[m][j] = -1
	}
	bas := make([]int, m)
	for i := range bas {
		bas[i] = n + i
	}
	for it := 0; it < 100000; it++ {
		e := -1
		for j := 0; j < N; j++ {
			if T[m][j] < 0 {
				e = j
				break
			}
		}
		if e < 0 {
			return nil, append([]int64{}, T[m][n:]...)
		}
		r := -1
		for i := 0; i < m; i++ {
			if T[i][e] > 0 && (r < 0 || bas[i] < bas[r]) {
				r = i
			}
		}
		if r < 0 { // ray: column e up; basic i = -T[i][e]/T[i][bas]
			l := int64(1)
			for i := 0; i < m; i++ {
				d := T[i][bas[i]]
				l = l / g(l, d) * d
			}
			y := make([]int64, N)
			y[e] = l
			for i := 0; i < m; i++ {
				y[bas[i]] = -T[i][e] * (l / T[i][bas[i]])
			}
			return y[:n], nil
		}
		for i := 0; i <= m; i++ {
			if i == r || T[i][e] == 0 {
				continue
			}
			a, b := T[r][e], T[i][e]
			d := int64(0)
			for j := 0; j < N; j++ {
				T[i][j] = T[i][j]*a - T[r][j]*b
				if T[i][j] > 1<<40 || T[i][j] < -(1<<40) {
					panic("size")
				}
				d = g(d, T[i][j])
			}
			if d > 1 {
				for j := 0; j < N; j++ {
					T[i][j] /= d
				}
			}
		}
		bas[r] = e
	}
	panic("cycle")
}

func checkFarkas(A []vec, y []int64) bool {
	if len(y) != len(A) {
		return false
	}
	nz := false
	var s vec
	for j, k := range y {
		if k < 0 {
			return false
		}
		if k > 0 {
			nz = true
		}
		s = add(s, A[j], k)
	}
	if !nz {
		return false
	}
	for _, x := range s {
		if x > 0 {
			return false
		}
	}
	return true
}

// ---- direct geometry on integer points, no rows ----
func ab(x int64) int64 {
	if x < 0 {
		return -x
	}
	return x
}

type P [2]int64

func dist(a, b P) int64 { return ab(a[0]-b[0]) + ab(a[1]-b[1]) }
func quad(p P) int {
	if p[0] == 0 || p[1] == 0 {
		return -1
	}
	if p[0] > 0 {
		if p[1] > 0 {
			return 0
		}
		return 3
	}
	if p[1] > 0 {
		return 1
	}
	return 2
}
func rotp(p P, k int) P {
	for ; k > 0; k-- {
		p = P{p[1], -p[0]}
	}
	return p
}

// option of b relative to a (|a|<|b|), a in any quadrant; -1 degenerate
func opt(a, b P) (int, int) {
	k := quad(a)
	a, b = rotp(a, k), rotp(b, k)
	q := quad(b)
	s, w, U, W := a[0]+a[1], a[0]-a[1], b[0]+b[1], b[0]-b[1]
	t3 := func(x, lo, hi int64, l, h int) int { // below lo -> l, above hi -> h, between 2
		if x == lo || x == hi {
			return -1
		}
		if x < lo {
			return l
		}
		if x > hi {
			return h
		}
		return 2
	}
	switch q {
	case 0:
		dx, dy := b[0]-a[0], b[1]-a[1]
		if dy > ab(dx) {
			return q, 0
		}
		if dx > ab(dy) {
			return q, 1
		}
		return q, -1
	case 1:
		return q, t3(U, -w, s, 1, 0)
	case 2:
		return q, t3(W, -s, s, 0, 1)
	}
	return q, t3(U, w, s, 1, 0)
}

// classify returns type index and bit, ok=false if degenerate. c in any quadrant.
func classify(c, d, e, v P) (int, int, bool) {
	var o P
	for _, p := range []P{c, d, e, v} {
		if quad(p) < 0 {
			return 0, 0, false
		}
	}
	if !(dist(c, o) < dist(d, o) && dist(d, o) < dist(e, o)) {
		return 0, 0, false
	}
	qd, a := opt(c, d)
	qe, b := opt(c, e)
	_, f := opt(d, e)
	if a < 0 || b < 0 || f < 0 {
		return 0, 0, false
	}
	D := [3]int64{dist(v, c), dist(v, d), dist(v, e)}
	if D[0] == D[1] || D[0] == D[2] || D[1] == D[2] {
		return 0, 0, false
	}
	for i, p := range perms {
		if D[p[0]] < D[p[1]] && D[p[1]] < D[p[2]] {
			return (qd*4+qe)*27 + a*9 + b*3 + f, ((quad(v)-quad(c)+4)%4)*6 + i, true
		}
	}
	return 0, 0, false
}

func rowsFor(qd, qe, a, b, f, qv, pi, s1, s2 int, dropNorm bool) []vec {
	c, d, e, v := pt(0, 0), pt(1, qd), pt(2, qe), pt(3, qv)
	A := []vec{{-1, -1, 1, 1, 0, 0, 0, 0}}
	if !dropNorm {
		A = append(A, vec{0, 0, -1, -1, 1, 1, 0, 0})
	}
	A = append(A, optRows(c, d, qd, a)...)
	A = append(A, optRows(c, e, qe, b)...)
	A = append(A, optRows(rotcw(d, qd), rotcw(e, qd), (qe-qd+4)%4, f)...)
	pp := [3][2]vec{c, d, e}
	form := func(k, s int) vec {
		var z vec
		dx, dy := add(v[0], pp[k][0], -1), add(v[1], pp[k][1], -1)
		return add(add(z, dx, sg[s][0]), dy, sg[s][1])
	}
	r := perms[pi]
	for s := 0; s < 4; s++ {
		A = append(A, add(form(r[1], s1), form(r[0], s), -1))
		if s != s1 {
			A = append(A, add(form(r[2], s2), form(r[1], s), -1))
		} else {
			A = append(A, add(form(r[2], s2), form(r[1], s1), -1))
		}
	}
	return A
}

func table(dropNorm bool) (tab [432]uint32, types int, certs, wit, spoiled int) {
	for qd := 0; qd < 4; qd++ {
		for qe := 0; qe < 4; qe++ {
			for a := 0; a < nopt(qd); a++ {
				for b := 0; b < nopt(qe); b++ {
					for f := 0; f < nopt((qe-qd+4)%4); f++ {
						types++
						idx := (qd*4+qe)*27 + a*9 + b*3 + f
						for bit := 0; bit < 24; bit++ {
							found := false
							for s := 0; s < 16 && !found; s++ {
								A := rowsFor(qd, qe, a, b, f, bit/6, bit%6, s/4, s%4, dropNorm)
								y, x := solve(A)
								if y != nil {
									if !checkFarkas(A, y) {
										panic("bad certificate")
									}
									certs++
									// control: flip one sign of a used row
									for j := range y {
										if y[j] > 0 {
											y[j] = -y[j]
											if !checkFarkas(A, y) {
												spoiled++
											}
											break
										}
									}
									continue
								}
								// example: 1000x+1, checked by direct geometry
								var X [8]int64
								for i := range X {
									X[i] = x[i]*1000 + 1
								}
								q4 := [4]int{0, qd, qe, bit / 6}
								var pts [4]P
								for i := 0; i < 4; i++ {
									pts[i] = P{X[2*i] * sg[q4[i]][0], X[2*i+1] * sg[q4[i]][1]}
								}
								ti, tb, ok := classify(pts[0], pts[1], pts[2], pts[3])
								if !dropNorm && (!ok || ti != idx || tb != bit) {
									panic(fmt.Sprint("example fails ", idx, bit, ti, tb, ok, pts))
								}
								wit++
								found = true
							}
							if found {
								tab[idx] |= 1 << bit
							}
						}
					}
				}
			}
		}
	}
	return
}

func main() {
	control := len(os.Args) > 1 && os.Args[1] == "control"
	tab, types, certs, wit, sp := table(control)
	imp, exc := 0, 0
	for qd := 0; qd < 4; qd++ {
		for qe := 0; qe < 4; qe++ {
			for a := 0; a < nopt(qd); a++ {
				for b := 0; b < nopt(qe); b++ {
					for f := 0; f < nopt((qe-qd+4)%4); f++ {
						t := tab[(qd*4+qe)*27+a*9+b*3+f]
						if t == 0 {
							imp++
						}
						for i := 0; i < 24; i++ {
							if t>>i&1 == 0 {
								exc++
							}
						}
					}
				}
			}
		}
	}
	fmt.Println("types", types, "entries", 24*types, "with all entries excluded", imp)
	fmt.Println("excluded entries", exc, "integer certificates", certs, "certificates with one sign changed that are rejected", sp)
	fmt.Println("allowed entries, each with an integer example", wit)
	var old [432]uint32
	raw, err := os.ReadFile("../data/types.json")
	if err != nil || json.Unmarshal(raw, &old) != nil {
		panic("data/types.json")
	}
	df := 0
	for i := range tab {
		if tab[i] != old[i] {
			df++
		}
	}
	if df > 0 {
		fmt.Println("FAILS: types that differ from data/types.json:", df)
		os.Exit(1)
	}
	fmt.Println("EQUAL TO data/types.json")
}
