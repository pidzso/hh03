# HH03: Lean files

Condorcet winning sets of elections in the plane with the city-block distance: elections with few voters, planar elections of Condorcet dimension 3, the constant 5/8 for pairs and its sharpness. The column Paper names the statement of the paper.

## Files

- `SmallElections.lean`: four voters, at most five voters, dimension 3 for every even number of voters from 6 on.
- `Examples.lean`: six voters and six candidates; eight voters and 3/8 for triples; nine voters for the quadrant rule.
- `Sharp.lean`: the elections with 8k + 1 voters for the sharpness of 5/8.
- `Pairs.lean`: the constant 5/8 for pairs.
- `gen/mutate.py`: the mutation tests.

All four Lean files are written by hand. Each imports Mathlib only and compiles on its own; the definitions and general lemmas that several files need are the same text in each.

## The central definitions

- "Election": voters `V` (a finite type), candidates `C`, and `P : V -> C -> C -> Prop`, where `P v a b` says that voter v prefers a to b.
- "Strict preferences": `StrictPref P`, every `P v` is a strict total order on the candidates. For voters in the plane this says that no voter is equally far from two candidates.
- "For every candidate d outside T more than half of the voters prefer some member of T to d": `CondorcetWinning P T`, literally this, with `Fintype.card V < 2 * (number of voters v with P v t d for some t in T)`.
- "The Condorcet dimension is the least size of such a set": `CondorcetDim P k`, `k` is the least element of the set of sizes of Condorcet winning sets.
- "Number of voters that prefer d to all of T": `capture P d T`. The capture cap(d;T) of the paper is this number divided by the number of voters.
- "T wins if and only if fewer than half of the voters prefer d to all of T, for every d": `condorcetWinning_iff`, proved for strict preferences and at least one voter. For d in T the capture is 0.
- "City-block distance": `l1`. "Maximum distance": `linf`. "A voter prefers the nearer candidate": `planePref voter cand`, voter v prefers a to b if `l1 (voter v) (cand a) < l1 (voter v) (cand b)`. Voters and candidates are points of the real plane; `pt` turns integer coordinates into a point.
- "Median point": `IsMedianPoint voter o`, each of the four open half-planes x < o1, x > o1, y < o2, y > o2 contains at most half of the voters. The first two conditions hold exactly for the medians of the x-coordinates and the last two for those of the y-coordinates, so the median points are the points of the closed median box. For a probability measure the same four conditions are written out in the theorems.

With no voters the two sides of `condorcetWinning_iff` differ, so theorems on arbitrary elections ask for at least one voter.

## Theorems

`SmallElections.lean`

| Lean name | Paper | Meaning |
|---|---|---|
| `condorcetWinning_iff` | definitions | the two forms of "T wins" agree for strict preferences |
| `four_core` | Theorem B(i) | the induction behind `four_voters` |
| `four_voters` | Theorem B(i) | four voters, strict rankings of a finite set of at least 2 candidates: some pair T has at most 1 voter that prefers d to both members, for every d |
| `at_most_five_voters` | Theorem B(ii) | 1 to 5 voters, strict rankings, at least 2 candidates: some pair T such that for every d fewer than half of the voters prefer d to both members |
| `condorcetDim_le_two` | Theorem B(ii) | with 1 to 5 voters the Condorcet dimension is at most 2 (one candidate included) |
| `l1_near` | Theorem 4.1 | a move of a voter by less than 1/2 keeps its comparison of two candidates at different integer distances |
| `even_elections` | Theorem 4.1 | voters at the eight positions, or at distance less than 1/2 from them, with multiplicities a W6 (a >= 1), a W6 + W8 or a W6 + W10: strict preferences and Condorcet dimension exactly 3 |
| `all_even_dim_three` | Theorem A(ii) | for every even n >= 6 there are n different voter points with strict preferences on the seven candidates and Condorcet dimension exactly 3 |
| `linf_rot`, `all_even_dim_three_max` | Theorem A(ii) | (x,y) -> (x+y,x-y) turns the city-block into the maximum distance, and the images do the same for the maximum distance |
| `six_le_of_dim_three` | Theorem B | an election with at least one voter, strict rankings and Condorcet dimension at least 3 has at least 6 voters |
| `even_dim_three_iff` | Theorem B | for even n > 0: a planar city-block election with n voters, strict preferences and Condorcet dimension 3 exists if and only if n >= 6 |

`Examples.lean`

| Lean name | Paper | Meaning |
|---|---|---|
| `six_six` | Example 4.2 | the 6 voters and 6 candidates: strict, dimension exactly 3, and for every pair the largest capture is exactly 3 of 6 |
| `six_six_elections` | Example 4.2 | the same with m >= 1 voters at each position, or at distance less than 1/2 from it: the largest capture of every pair is exactly half |
| `six_six_copies` | Example 4.2 | for every m >= 1 such an election with 6m different voter points |
| `triple_three_eighths` | Example 8.1 | the 8 voters and 8 candidates: strict, and against every set of at most 3 candidates some candidate captures at least 3 of 8 |
| `quadrant_rule_fails` | Example 8.2 | the 9 voters and 8 candidates: strict; (4,-1) is the only median point; candidates 0 to 3 are the only nearest ones to it in the four closed quadrants; against any at most three of them some candidate captures at least 5 of 9, so none of these sets wins |

`Sharp.lean`

| Lean name | Paper | Meaning |
|---|---|---|
| `five_eighths_sharp` | Theorem C(ii), Proposition 6.2 | for every k >= 1 there are 8k + 1 different voter points with strict preferences on the 8 candidates; (15048,-27963) is the only median point; candidate 0 is the only nearest one to it; every T with candidate 0 and at most 2 members has a capture of at least 5k; the pair of candidates 2 and 5 has all captures at most 2k |
| `five_eighths_optimal` | Theorem C(ii) | so no constant below 5/8 is possible for pairs that contain the candidate nearest to the median point |

`Pairs.lean`

| Lean name | Paper | Meaning |
|---|---|---|
| `four_roles` | Lemma 6.1 | the geometric lemma: four roles and a half-plane H such that never all four count at a point and outside H never three |
| `elimination` | Theorem C(i) | candidates in the arms are removed one by one until one arm is left |
| `pair_five_eighths` | Theorem C(i) | X a random point of the plane (any probability space), p a median point, c nearest to p: some T with c in T and at most 2 members such that every d is nearer than all of T with probability at most 5/8 |
| `pair_five_eighths_borel` | Theorem C(i) | the same for every Borel probability measure on the plane |
| `pair_five_eighths_max` | Theorem C(i) | the same for the maximum distance, p a median point in the coordinates x+y and x-y |
| `pair_five_eighths_voters` | Theorem C(i) | the same for finitely many voters: 8 * capture <= 5 * (number of voters) |

`condorcetWinning_iff` stands in all four files. No theorem has a hypothesis that stands for an unproved step. Finite checks are evaluated by the kernel (`decide +kernel`).

## The proof of `four_voters`

It is the proof of the paper, written as an induction. It starts from the family in which the segment of one voter z is the whole set of candidates and the other three segments are empty. The first choices of the other three voters then lie in the segment of z, and this property is kept: either two candidates that hit all four voters are found, or the segment of z shrinks.

## Not formalized

- Theorem A(i), Theorem D, Corollary 3.13 and Proposition 8.3.
- For the maximum distance: Theorem C(ii) and the statement of Theorem B on even numbers of voters; the images under (x,y) -> (x+y,x-y) give them.
- Example 8.1: that the constant 1/2 of Theorem A(i) cannot be replaced by one below 3/8 is read off from `triple_three_eighths`; there is no separate theorem.
- Proposition 6.2 and Example 4.2: that copies may be moved by up to 393 and 6; the files move them by less than 1/2.
- Proposition 6.2 for repeated voter points; the theorem is stated for different ones.

## Versions and re-check

Lean 4.36.0, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. In a Lake project with these versions copy the folder to `R/hh03` and run from the project root `lake env lean R/hh03/SmallElections.lean`, and so on. A file passes if the exit status is 0 and the output consists of the lines `'HH03.<name>' depends on axioms: [propext, Classical.choice, Quot.sound]`, one for each of these names in this order, and nothing else.

| File | Expected names | Run time |
|---|---|---|
| `SmallElections.lean` | `condorcetWinning_iff`, `four_core`, `four_voters`, `at_most_five_voters`, `condorcetDim_le_two`, `l1_near`, `even_elections`, `all_even_dim_three`, `six_le_of_dim_three`, `even_dim_three_iff`, `linf_rot`, `all_even_dim_three_max` | 70 s |
| `Examples.lean` | `condorcetWinning_iff`, `six_six_elections`, `six_six`, `six_six_copies`, `triple_three_eighths`, `quadrant_rule_fails` | 99 s |
| `Sharp.lean` | `condorcetWinning_iff`, `five_eighths_sharp`, `five_eighths_optimal` | 52 s |
| `Pairs.lean` | `condorcetWinning_iff`, `four_roles`, `elimination`, `pair_five_eighths`, `pair_five_eighths_borel`, `pair_five_eighths_max`, `pair_five_eighths_voters` | 57 s |

Run times on a laptop, two threads, other programs running.

Mutation tests: `python R/hh03/gen/mutate.py <empty folder>` from the project root. It compiles 11 changed copies, two to four per file, and every one must be refused; for each it prints the errors, the theorems that break and those that do not, and at the end `copies accepted (must be 0): 0`.
