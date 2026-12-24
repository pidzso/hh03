// Section 7.1: the tournaments in which every two vertices are beaten by a common vertex. The program runs over all 2^28 labelled
// tournaments on 8 vertices (2^21 on 7), counts those with the property, and compares with the number of labelled copies of the
// listed ones, sum of n!/|Aut|: those of data/tournaments8.json, or for 7 vertices the Paley tournament alone (Lemma 7.3).
// The listed ones are checked to have the property and to be pairwise not isomorphic.
// usage: go -C tournaments run . 8|7 [control]      With "control" the last listed tournament is left out; the run must report FAILS.
package main

import (
	"encoding/json"
	"fmt"
	"os"
)

func main() {
	n := 8
	if len(os.Args) > 1 && os.Args[1] == "7" {
		n = 7
	}
	var t [][][]int
	fact := 40320
	if n == 7 { // the Paley tournament
		fact = 5040
		p := make([][]int, 7)
		for i := range p {
			p[i] = make([]int, 7)
			for _, k := range []int{1, 2, 4} {
				p[i][(i+k)%7] = 1
			}
		}
		t = append(t, p)
	} else {
		b, _ := os.ReadFile("../data/tournaments8.json")
		if json.Unmarshal(b, &t) != nil {
			panic("data/tournaments8.json")
		}
	}
	if len(os.Args) > 2 && os.Args[2] == "control" { // the last tournament of the list is left out
		t = t[:len(t)-1]
	}
	good := true
	var Ms [][8]uint8 // in[v] = set of beaters of v
	for _, e := range t {
		var in [8]uint8
		for a, r := range e {
			for c, x := range r {
				if x == 1 {
					in[c] |= 1 << a
				}
			}
		}
		Ms = append(Ms, in)
	}
	iso := func(A, B [8]uint8) int { // number of isomorphisms
		cnt := 0
		var p [8]int
		var rec func(k int, u uint)
		rec = func(k int, u uint) {
			if k == n {
				cnt++
				return
			}
		nx:
			for x := 0; x < n; x++ {
				if u>>x&1 == 1 {
					continue
				}
				for i := 0; i < k; i++ {
					if A[k]>>i&1 != B[x]>>p[i]&1 {
						continue nx
					}
				}
				p[k] = x
				rec(k+1, u|1<<x)
			}
		}
		rec(0, 0)
		return cnt
	}
	sum := 0
	for i := range Ms {
		for j := range Ms {
			k := iso(Ms[i], Ms[j])
			if i == j {
				sum += fact / k
			} else if k > 0 {
				good = false
				fmt.Println("isomorphic", i, j)
			}
		}
		for a := 0; a < n; a++ {
			for c := 0; c < a; c++ {
				if Ms[i][a]&Ms[i][c] == 0 {
					good = false
					fmt.Println("no common beater", i, a, c)
				}
			}
		}
	}
	cnt := 0
	for m := 0; m < 1<<(n*(n-1)/2); m++ {
		var in [8]uint8
		k := 0
		for a := 1; a < n; a++ {
			row := uint8(m >> k & (1<<a - 1)) // the c<a that beat a
			k += a
			in[a] |= row
			for c := 0; c < a; c++ {
				if row>>c&1 == 0 {
					in[c] |= 1 << a
				}
			}
		}
		ok := true
	chk:
		for a := 1; a < n; a++ {
			for c := 0; c < a; c++ {
				if in[a]&in[c] == 0 {
					ok = false
					break chk
				}
			}
		}
		if ok {
			cnt++
		}
	}
	fmt.Println("vertices", n, "listed tournaments", len(Ms), "labelled copies of the listed ones", sum, "labelled tournaments with a common beater for every pair", cnt)
	if !good || sum != cnt {
		fmt.Println("FAILS: the list is not complete")
		os.Exit(1)
	}
	fmt.Println("THE LIST IS COMPLETE")
}
