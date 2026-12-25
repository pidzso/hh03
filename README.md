# Supplementary programs for "Three candidates suffice in city-block elections, and two hold every rival to five eighths"

The paper (`hh03.tex`, `hh03.pdf`) studies elections in the plane in which every voter prefers the nearer candidate, for the city-block distance and the maximum norm; the capture of a candidate d against a set T is the share of the voters who prefer d to all members of T. Theorem A: some T with at most three candidates has all captures below 1/2, so with strict preferences some set of at most three candidates is a Condorcet winning set; and one set of seven candidates needs three for every even number of voters from 6 on (Theorem 4.1, Example 4.2). Theorem B: an election with at most five voters has Condorcet dimension at most 2, for arbitrary strict rankings, so 6 is the least number of voters for dimension 3. Theorem C: a pair with a candidate nearest to a median point holds every capture to 5/8, and for such pairs the constant is best possible (Proposition 6.2). Theorem D: with at most eight candidates some pair holds every capture to 1/2 (Section 7, Proposition 7.5). Examples 8.1 and 8.2 give a lower bound 3/8 for three candidates and refute a rule for choosing them.

## Requirements

Python 3.14 (run with 3.14.11) and, for the programs so marked, numpy 2.5.5 and scipy 1.18.1; Go 1.27 (run with 1.27.5, standard library only). Run every command from this folder. The programs use at most two threads if the environment variables `OMP_NUM_THREADS`, `OPENBLAS_NUM_THREADS` and `GOMAXPROCS` are set to 2, as they were for the run times below (a laptop, other programs running). A check passes if the expected text stands in the output; the exit status is then 0. The commands marked "must fail" are controls: they check spoiled data, must print the text given, and end with exit status 1. No command changes a file of this folder; `tree_search` writes two new files with the prefix it is given, and Python leaves a folder `__pycache__` after `seven_second_search.py`.

## Theorem A: elections that need three candidates, and the other explicit elections

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Theorem 4.1, Tables 1 and 2, Figure 3; Examples 4.2, 8.1, 8.2; Proposition 6.2, Table 3, Figure 4; numbers of Section 7 and Table 5 | the numbers are read from `hh03.tex`, compared with `data/elections.json` and `data/tournaments8.json`, and recomputed from the definition of the capture; the sizes in Table 5 and Section 9 are counted from the tree files | `python printed_statements.py` | 42 lines `ok`, then `ALL PRINTED STATEMENTS AGREE` | 1.5 s |
| the same | control, must fail: one number of the named item is changed; the names are `even`, `six`, `sharp`, `three`, `rule`, `types`, `tree` | `python printed_statements.py control even`, and so on | `FAILS: 7 checks do not agree`; in the order of the names 7, 5, 6, 3, 2, 1, 1 | 1.4 s each |
| Theorem 4.1, Theorem A(ii) | Condorcet dimension 3 of the elections with 6, 8, ..., 60 voters over all sets of candidates, with repeated and with distinct voters, for the city-block distance and the maximum norm; {c0,c2,c3} wins | `python even_elections.py` | `(6, 3, 3) (8, 3, 3)` to `(60, 3, 3)` twice, then `ALL ELECTIONS ARE STRICT, HAVE DIMENSION 3, AND {c0,c2,c3} WINS` | 0.3 s |
| the same | control, must fail: one voter is left out | `python even_elections.py control` | dimensions 2 for n = 5, 7, 9; `ONE VOTER LEFT OUT: FAILS` | 0.2 s |
| Example 4.2 and Proposition 6.2, distinct voters | the least differences 12 and 786 of two distances, hence the bounds 6 and 393 for moves; the statements for placements with moves close to the bounds | `python distinct_voters.py` | `least difference of two distances 12`, `786`, 27 lines ending in `True`, `DISTINCT VOTERS: ALL CHECKS HOLD` | 4.0 s |
| the same | control, must fail: a move of length 6; v2 moved horizontally and v5 vertically | `python distinct_voters.py control` | a tie for v4, twice `the statement holds: False`, `FAILS` | 0.1 s |

## Theorem C: the constant 5/8 for pairs

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Proposition 6.2, Table 3 | for every k the captures as `A k + B`: o is the only median point, c1 the only nearest candidate, every T with c1 and at most two members has a capture of at least 5k, {c3,c6} has captures at most 2k | `python sharp_counts.py` | `least over the pairs with c1 of the largest capture: 5 k + 0`, `largest capture against {c3,c6}: 2 k + 0`, `PROPOSITION 6.2 HOLDS FOR EVERY k >= 1` | 0.2 s |
| the same | controls, must fail: c8 or the voter at o is moved | `python sharp_counts.py control candidate`, `python sharp_counts.py control voter` | `FAILS` | 0.3 s each |

## Theorem D: at most eight candidates

Commands that begin with `go -C` build and run the program of the folder named; no file is left behind.

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Section 7.1, tournaments on eight vertices | all 2^28 labelled tournaments; the listed five have the property, are pairwise not isomorphic, and have as many labelled copies as there are tournaments with the property | `go -C tournaments run . 8` | `listed tournaments 5 labelled copies of the listed ones 109440 labelled tournaments with a common beater for every pair 109440`, `THE LIST IS COMPLETE` | 38 s |
| the same | control, must fail: the last listed one is left out | `go -C tournaments run . 8 control` | `107520`, `109440`, `FAILS: the list is not complete` | 37 s |
| the same | second program: arc by arc, leaving out only tournaments with a vertex beaten by fewer than three others | `go -C tree_verify_subsets run . count` | `109440`, `THE LIST IS COMPLETE` | 3.3 s |
| Lemma 7.3 | all 2^21 labelled tournaments on seven vertices | `go -C tournaments run . 7` | `240` twice, `THE LIST IS COMPLETE` | 1.3 s |
| the same | control, must fail: empty list | `go -C tournaments run . 7 control` | `0`, `240`, `FAILS: the list is not complete` | 0.8 s |
| Section 7.2, table of types, first computation (numpy, scipy) | search by random points and linear programs | `python types_first.py` | `types 332`, `128`, `allowed entries 2494`, `EQUAL TO data/types.json` | 280 s |
| the same, and Table 4 (numpy, scipy) | a rational certificate for every excluded entry, for the quadrants of Table 4, and Fact 4 read off the table | `python types_first_certify.py` | `types 332 with all entries excluded 128`, `excluded entries certified 5474`, `ALL EXCLUSIONS CERTIFIED` | 136 s |
| the same | control, must fail: one allowed entry is called excluded | `python types_first_certify.py control` | `FAILS: no rational certificate for entry` | 1.8 s |
| the same table, second computation | the table is computed again and compared with the stored one; integer simplex method; an integer example for every allowed entry, integer certificates for every excluded one | `go -C types_second run .` | `types 332 entries 7968 with all entries excluded 128`, `excluded entries 5474 integer certificates 99019`, `integer example 2494`, `EQUAL TO data/types.json` | 1.9 s |
| the same | control, must fail: the condition that d is nearer to 0 than e is dropped | `go -C types_second run . control` | `FAILS: types that differ from data/types.json: 118` | 1.3 s |
| Proposition 7.5, Table 5, Paley tournament | the case tree in integers; the maxima in (4) by a search over the allowed rankings | `go -C tree_verify_rankings run . 7 1 ../trees/paley.txt` | `ACCEPTED`, `613`, `1257`, `198` | 1.6 s |
| Gamma_1 | the same | `go -C tree_verify_rankings run . 8 1 ../trees/gamma1.txt` | `ACCEPTED`, `110644`, `178311`, `87081` | 58 s |
| Gamma_2 | the same | `go -C tree_verify_rankings run . 8 2 ../trees/gamma2.txt` | `ACCEPTED`, `77246`, `141341`, `49631` | 39 s |
| Gamma_3 | the same | `go -C tree_verify_rankings run . 8 3 ../trees/gamma3.txt` | `ACCEPTED`, `42775`, `81484`, `22469` | 26 s |
| Gamma_4 | the same | `go -C tree_verify_rankings run . 8 4 ../trees/gamma4.txt` | `ACCEPTED`, `13618`, `26105`, `6103` | 8.4 s |
| Paley tournament | the same tree; the maxima by a table over the subsets of candidates | `go -C tree_verify_subsets run . 7 1 ../trees/paley.txt` | `ACCEPTED` and the numbers above | 1.9 s |
| Gamma_1 | the same | `go -C tree_verify_subsets run . 8 1 ../trees/gamma1.txt` | `ACCEPTED` and the numbers above | 19 s |
| Gamma_2 | the same | `go -C tree_verify_subsets run . 8 2 ../trees/gamma2.txt` | `ACCEPTED` and the numbers above | 15 s |
| Gamma_3 | the same | `go -C tree_verify_subsets run . 8 3 ../trees/gamma3.txt` | `ACCEPTED` and the numbers above | 9.0 s |
| Gamma_4 | the same | `go -C tree_verify_subsets run . 8 4 ../trees/gamma4.txt` | `ACCEPTED` and the numbers above | 3.5 s |
| Proposition 7.5 | controls, must fail: the tree of Gamma_4 used for Gamma_3 | `go -C tree_verify_rankings run . 8 3 ../trees/gamma4.txt`, `go -C tree_verify_subsets run . 8 3 ../trees/gamma4.txt` | `REJECTED` | 0.5 s, 0.5 s |
| the same | control, must fail: the table of types is not used | `go -C tree_verify_subsets run . 8 4 ../trees/gamma4.txt nofacts` | `REJECTED` | 0.5 s |
| the same | five spoiled copies of the tree of Gamma_4 (a root removed, a weight raised, a challenger struck out, a branch removed, a certificate called contradictory) are given to both programs | `python tree_controls.py` | twice `ACCEPTED` for the unchanged tree, ten times `REJECTED`, `THE UNCHANGED TREE IS ACCEPTED AND EVERY SPOILED ONE REJECTED BY BOTH PROGRAMS` | 51 s |
| the same | the search that finds the trees. The arguments are the number of vertices, the index of the tournament, a time limit in seconds, threads, a file prefix, a limit for open leaves, and the use of the table of types | `go -C tree_search run . 7 1 2400 2 ../new 1000 tri` | `open 0` at the end of the last line, after `leaves N`; N is 1455 for the stored tree, and another run may give another number; writes `new-tree.txt` and the empty file `new-open.txt` | 1.2 s |
| the same | the search for Gamma_1, Gamma_2, Gamma_3, Gamma_4; delete `new-tree.txt` and `new-open.txt` before each search | `go -C tree_search run . 8 i 2400 2 ../new 1000 tri` with i = 1, 2, 3, 4 | `open 0` at the end of the last line, after `leaves N`; N is 265392, 190972, 103953, 32208 for the stored trees, and another run may give other numbers | 622 s, 338 s, 205 s, 40 s |
| the same | the new tree is checked like the stored one | `go -C tree_verify_subsets run . 8 i ../new-tree.txt`, after the search with the same arguments (`7 1` for the Paley tournament) | `ACCEPTED`, with the numbers of the new tree; they are the numbers above only if the search has found the stored tree again | 0.6 s to 19 s |
| Section 9, first further tree for seven candidates (numpy) | the tree in integers, with symmetries of the tournament | `python seven_first_verify.py` | `leaves with certificates 739`, `ACCEPTED` | 1.1 s |
| the same | controls, must fail: one weight set to 0, one branch deleted | `python seven_first_verify.py control weight`, `python seven_first_verify.py control branch` | `REJECTED` | 0.4 s each |
| the same (numpy, scipy) | the search that finds this tree | `python seven_first_search.py` | `open leaves 0 without a certificate 0`, after `leaves with certificates N`; N is 739 for the stored tree; the last line says whether the tree is the stored one | 14 s |
| Section 9, second further tree (numpy) | the tree in integers, over all 4096 quadrant patterns; 120 spoiled trees are rejected in the same run | `python seven_second_verify.py` | `leaves with certificates 3677`, `40` three times, `ACCEPTED` | 3.8 s |
| the same | control, must fail: one weight set to 0 | `python seven_second_verify.py control` | `REJECTED` | 3.6 s |
| the same (numpy, scipy) | the search that finds this tree | `python seven_second_search.py` | `open leaves 0`, after `leaves with certificates N`; N is 3677 for the stored tree; the last line says whether the tree is the stored one | 197 s |

`tree_search` keeps the roots of a tree file that is already there, so delete `new-tree.txt` and `new-open.txt` before each search. The optional last argument of `types_first.py`, `seven_first_search.py` (after a time limit in seconds) and `seven_second_search.py` names a file for the result, and `tree_search` has the further option `stat`, which prints the sizes of the certificates; no check uses them.

A search may find another valid tree than the stored one, with another number of leaves: `tree_search` depends on the order in which the threads finish, the other searches on the versions of the libraries and on the machine. The checking programs decide. Both read a tree file strictly: every line is a certificate or a root, no certificate name, root or pair of a certificate occurs twice, all numbers are in range, and a branching `P a b` has two different candidates. In the output of `tree_verify_subsets` the line `controls` counts, on a sample of the leaves and branches that changes from run to run, how many spoiled certificates and missing branches are rejected; a changed certificate can still be valid, so the two numbers may differ.

Where two programs check one statement they share no code. `tournaments` runs through the bit patterns, `tree_verify_subsets count` builds the tournaments arc by arc. The two computations of the table use nearly the same linear inequalities and different solvers: `types_first.py` and `types_first_certify.py` use random points and floating-point linear programs whose certificates are checked in fractions; `types_second` uses an integer simplex method and checks an integer example for every allowed entry. `tree_verify_rankings` takes the maxima in (4) by a search over rankings, `tree_verify_subsets` by a table over subsets; both read the table of types. The two further trees for seven candidates have different searches and different checking programs; they use Table 4 and Fact 4, not the table of types.

## Theorem B and other statements without a program

Theorems A(i), B and C(i), Corollary 3.13 and Proposition 8.3 are proved by hand in the paper and need no program. Theorem B, Theorem C(i) and Proposition 8.3 are also proved in the Lean files.

## Folders and files

- `printed_statements.py`, `even_elections.py`, `distinct_voters.py`, `sharp_counts.py`: the explicit elections.
- `types_first.py`, `types_first_certify.py`, `types_second/`: the table of the types of three candidates. The encoding is described in `types_first.py`.
- `tournaments/`, `tree_search/`, `tree_verify_rankings/`, `tree_verify_subsets/`, `tree_controls.py`: the tournaments and the case trees. The format of the tree files is described in the two checking programs.
- `seven_first_search.py`, `seven_first_verify.py`, `seven_second_search.py` with its library `seven_second_lib.py`, `seven_second_verify.py`: the two further trees for seven candidates; the formats are described in the search programs.
- `data/elections.json`: the explicit elections. `data/tournaments8.json`: the five tournaments as matrices (entry 1 in row i and column j if i beats j), Gamma_1 to Gamma_4 first. `data/types.json`: the table of types.
- `trees/`: the case trees of Proposition 7.5 with their certificates. `trees_seven/`: the two further trees.
- `lean/`: the Lean formalization.

## Lean formalization

The folder `lean` holds five files for Lean 4.36.0 with Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842, each of which imports Mathlib only, and `gen/mutate.py`. `lean/README.md` lists every theorem with the statement of the paper, what is not formalized, the commands and the expected output. The files prove Theorem A(ii), Theorem B, Theorem C(i), Theorem C(ii) and Proposition 6.2, each for both distances, Examples 4.2, 8.1 and 8.2 for the city-block distance, Lemma 2.1, Proposition 8.3 (city-block distance, maximum distance and Euclidean spaces), and the count in Lemma 7.1 (at least three beaters, at least seven candidates). Not formalized are Theorems A(i) and D and Corollary 3.13. All five files compile without errors and without warnings (run times: 70 s for `SmallElections.lean`, 99 s for `Examples.lean`, 52 s for `Sharp.lean`, 57 s for `Pairs.lean`); each of the 47 output lines names only the axioms `propext`, `Classical.choice` and `Quot.sound`. Control: `gen/mutate.py` makes 17 changed copies, and all are refused.

## Exact arithmetic

Every statement rests on integers or fractions. Floating point occurs in five programs and decides nothing. `types_first.py` finds the table by random points and linear programs; the excluded entries are certified by `types_first_certify.py`, which rounds the weights of a linear program to fractions and checks the combination in fractions, and all entries by `types_second` in integers. `tree_search`, `seven_first_search.py` and `seven_second_search.py` find trees by linear programs and round the weights to integers; the checking programs work on these integers only.

## License

The programs and the Lean files are under the MIT license (`LICENSE`). The paper is not covered by it.
