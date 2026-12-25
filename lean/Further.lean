import Mathlib

/-!
Lemma 2.1 (the cones), Proposition 8.3 (symmetric voters) for the city-block distance, the maximum distance and
Euclidean spaces of any dimension, and the counting part of Lemma 7.1 (at least seven candidates).

* `l1`, `linf`: the city-block and the maximum distance of the plane.
* `mirror o v`: the mirror image `2 o - v` of the point `v` of the plane in the point `o`.
* "The voters are symmetric about `o`": for a probability measure `ν`, the image of `ν` under the reflection is `ν`;
  for finitely many voters, an injective map `τ` of the voters such that the voter `τ v` stands at the mirror image
  of the voter `v`.
* `capture P d T`: the number of voters that prefer `d` to every member of `T`; `planePref voter cand`: the election in
  which a voter prefers the candidate at the smaller city-block distance. These are the same text as in the other files.
-/

namespace HH03

open Finset

section Elections
variable {V C : Type*} [Fintype V]

open Classical in
/-- the number of voters that prefer `d` to every member of `T` -/
noncomputable def capture (P : V → C → C → Prop) (d : C) (T : Finset C) : ℕ :=
  (univ.filter fun v => ∀ t ∈ T, P v d t).card

end Elections

section Plane

/-- the city-block distance -/
def l1 (p q : ℝ × ℝ) : ℝ := |p.1 - q.1| + |p.2 - q.2|

/-- the maximum distance -/
def linf (p q : ℝ × ℝ) : ℝ := max |p.1 - q.1| |p.2 - q.2|

/-- the election in the plane: a voter prefers the nearer candidate -/
def planePref {V C : Type*} (voter : V → ℝ × ℝ) (cand : C → ℝ × ℝ) : V → C → C → Prop :=
  fun v a b => l1 (voter v) (cand a) < l1 (voter v) (cand b)

/-- the mirror image of `v` in the point `o` -/
def mirror (o v : ℝ × ℝ) : ℝ × ℝ := (2 * o.1 - v.1, 2 * o.2 - v.2)

end Plane

section Cones

/-- **Lemma 2.1, east cone.** If `d` lies in the east cone of `c`, every point nearer to `d` than to `c` lies to the
right of `c`. -/
theorem cone_east {c d v : ℝ × ℝ} (hd : |d.2 - c.2| ≤ d.1 - c.1) (hv : l1 v d < l1 v c) : c.1 < v.1 := by
  by_contra h
  have h0 : v.1 ≤ c.1 := not_lt.1 h
  obtain ⟨h1, h2⟩ := abs_le.1 hd
  unfold l1 at hv
  rcases abs_cases (v.1 - d.1) with ⟨e1, s1⟩ | ⟨e1, s1⟩ <;> rcases abs_cases (v.2 - d.2) with ⟨e2, s2⟩ | ⟨e2, s2⟩ <;>
    rcases abs_cases (v.1 - c.1) with ⟨e3, s3⟩ | ⟨e3, s3⟩ <;> rcases abs_cases (v.2 - c.2) with ⟨e4, s4⟩ | ⟨e4, s4⟩ <;>
    rw [e1, e2, e3, e4] at hv <;> linarith

/-- **Lemma 2.1, west cone.** -/
theorem cone_west {c d v : ℝ × ℝ} (hd : |d.2 - c.2| ≤ c.1 - d.1) (hv : l1 v d < l1 v c) : v.1 < c.1 := by
  by_contra h
  have h0 : c.1 ≤ v.1 := not_lt.1 h
  obtain ⟨h1, h2⟩ := abs_le.1 hd
  unfold l1 at hv
  rcases abs_cases (v.1 - d.1) with ⟨e1, s1⟩ | ⟨e1, s1⟩ <;> rcases abs_cases (v.2 - d.2) with ⟨e2, s2⟩ | ⟨e2, s2⟩ <;>
    rcases abs_cases (v.1 - c.1) with ⟨e3, s3⟩ | ⟨e3, s3⟩ <;> rcases abs_cases (v.2 - c.2) with ⟨e4, s4⟩ | ⟨e4, s4⟩ <;>
    rw [e1, e2, e3, e4] at hv <;> linarith

/-- **Lemma 2.1, north cone.** -/
theorem cone_north {c d v : ℝ × ℝ} (hd : |d.1 - c.1| ≤ d.2 - c.2) (hv : l1 v d < l1 v c) : c.2 < v.2 := by
  by_contra h
  have h0 : v.2 ≤ c.2 := not_lt.1 h
  obtain ⟨h1, h2⟩ := abs_le.1 hd
  unfold l1 at hv
  rcases abs_cases (v.1 - d.1) with ⟨e1, s1⟩ | ⟨e1, s1⟩ <;> rcases abs_cases (v.2 - d.2) with ⟨e2, s2⟩ | ⟨e2, s2⟩ <;>
    rcases abs_cases (v.1 - c.1) with ⟨e3, s3⟩ | ⟨e3, s3⟩ <;> rcases abs_cases (v.2 - c.2) with ⟨e4, s4⟩ | ⟨e4, s4⟩ <;>
    rw [e1, e2, e3, e4] at hv <;> linarith

/-- **Lemma 2.1, south cone.** -/
theorem cone_south {c d v : ℝ × ℝ} (hd : |d.1 - c.1| ≤ c.2 - d.2) (hv : l1 v d < l1 v c) : v.2 < c.2 := by
  by_contra h
  have h0 : c.2 ≤ v.2 := not_lt.1 h
  obtain ⟨h1, h2⟩ := abs_le.1 hd
  unfold l1 at hv
  rcases abs_cases (v.1 - d.1) with ⟨e1, s1⟩ | ⟨e1, s1⟩ <;> rcases abs_cases (v.2 - d.2) with ⟨e2, s2⟩ | ⟨e2, s2⟩ <;>
    rcases abs_cases (v.1 - c.1) with ⟨e3, s3⟩ | ⟨e3, s3⟩ <;> rcases abs_cases (v.2 - c.2) with ⟨e4, s4⟩ | ⟨e4, s4⟩ <;>
    rw [e1, e2, e3, e4] at hv <;> linarith

/-- The four cones cover the plane. -/
theorem cones_cover (c d : ℝ × ℝ) :
    |d.2 - c.2| ≤ d.1 - c.1 ∨ |d.1 - c.1| ≤ d.2 - c.2 ∨ |d.2 - c.2| ≤ c.1 - d.1 ∨ |d.1 - c.1| ≤ c.2 - d.2 := by
  rcases abs_cases (d.1 - c.1) with ⟨e1, h1⟩ | ⟨e1, h1⟩ <;> rcases abs_cases (d.2 - c.2) with ⟨e2, h2⟩ | ⟨e2, h2⟩ <;>
    rw [e1, e2]
  · rcases le_total (d.2 - c.2) (d.1 - c.1) with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · rcases le_total (-(d.2 - c.2)) (d.1 - c.1) with h | h
    · exact .inl h
    · exact .inr (.inr (.inr (by linarith)))
  · rcases le_total (d.2 - c.2) (-(d.1 - c.1)) with h | h
    · exact .inr (.inr (.inl (by linarith)))
    · exact .inr (.inl h)
  · rcases le_total (-(d.2 - c.2)) (-(d.1 - c.1)) with h | h
    · exact .inr (.inr (.inl (by linarith)))
    · exact .inr (.inr (.inr (by linarith)))

/-- **The half-planes (1) of Section 2.** If `σ(d) ≥ σ(c)`, then `d` lies in the north or in the east cone of `c`; so a
point nearer to `d` than to `c` lies above or to the right of `c`. -/
theorem halfplane_north_east {c d v : ℝ × ℝ} (hd : c.1 + c.2 ≤ d.1 + d.2) (hv : l1 v d < l1 v c) :
    c.1 < v.1 ∨ c.2 < v.2 := by
  rcases lt_or_ge (d.1 - c.1) |d.2 - c.2| with h | h
  · refine .inr (cone_north ?_ hv)
    rcases abs_cases (d.2 - c.2) with ⟨e2, h2⟩ | ⟨e2, h2⟩ <;> rcases abs_cases (d.1 - c.1) with ⟨e1, h1⟩ | ⟨e1, h1⟩ <;>
      rw [e2] at h <;> rw [e1] <;> linarith
  · exact .inl (cone_east h hv)

end Cones

section Pointwise

theorem abs_add_abs (a b : ℝ) : |a| + |b| = max |a + b| |a - b| := by
  rcases abs_cases a with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases abs_cases b with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    rcases abs_cases (a + b) with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;> rcases abs_cases (a - b) with ⟨h4, h4'⟩ | ⟨h4, h4'⟩ <;>
    rcases max_cases |a + b| |a - b| with ⟨h5, h5'⟩ | ⟨h5, h5'⟩ <;> linarith

/-- If `|a|` is at least `|p|` and `|q|`, then one of the points `(x - p, y - q)`, `(x + p, y + q)` has maximum norm at most
`N`, where `N` bounds the maximum norms of `(x - a, y - b)` and `(x + a, y + b)`. -/
theorem sym_aux {x y a b p q N : ℝ} (h1 : |x - a| ≤ N) (h1' : |x + a| ≤ N) (h2 : |y - b| ≤ N) (h2' : |y + b| ≤ N)
    (hp : |p| ≤ |a|) (hq : |q| ≤ |a|) :
    (|x - p| ≤ N ∧ |y - q| ≤ N) ∨ (|x + p| ≤ N ∧ |y + q| ≤ N) := by
  obtain ⟨u1, u2⟩ := abs_le.1 h1
  obtain ⟨u3, u4⟩ := abs_le.1 h1'
  obtain ⟨u5, u6⟩ := abs_le.1 h2
  obtain ⟨u7, u8⟩ := abs_le.1 h2'
  have hxa : |x| + |a| ≤ N := by
    rcases abs_cases x with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases abs_cases a with ⟨e', -⟩ | ⟨e', -⟩ <;> rw [e, e'] <;> linarith
  have x1 := le_abs_self x
  have x2 := neg_abs_le x
  have p1 := le_abs_self p
  have p2 := neg_abs_le p
  have q1 := le_abs_self q
  have q2 := neg_abs_le q
  have x0 := abs_nonneg x
  have hxp : |x - p| ≤ N := abs_le.2 ⟨by linarith, by linarith⟩
  have hxp' : |x + p| ≤ N := abs_le.2 ⟨by linarith, by linarith⟩
  rcases le_total 0 y with hy0 | hy0 <;> rcases le_total 0 q with hq0 | hq0
  · exact .inl ⟨hxp, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · exact .inr ⟨hxp', abs_le.2 ⟨by linarith, by linarith⟩⟩
  · exact .inr ⟨hxp', abs_le.2 ⟨by linarith, by linarith⟩⟩
  · exact .inl ⟨hxp, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- The inequality (5) of the paper is impossible for the maximum norm: if `(p, q)` has norm at most that of `(a, b)`,
then no point `(x, y)` is nearer to `(a, b)` and to `-(a, b)` than to `(p, q)` and to `-(p, q)`. -/
theorem sym_max {x y a b p q : ℝ} (h : max |p| |q| ≤ max |a| |b|) :
    ¬ (max |x - a| |y - b| < max |x - p| |y - q| ∧ max |x + a| |y + b| < max |x - p| |y - q| ∧
      max |x - a| |y - b| < max |x + p| |y + q| ∧ max |x + a| |y + b| < max |x + p| |y + q|) := by
  rintro ⟨h1, h2, h3, h4⟩
  have hp : |p| ≤ max |a| |b| := (le_max_left _ _).trans h
  have hq : |q| ≤ max |a| |b| := (le_max_right _ _).trans h
  have a1 : |x - a| ≤ max (max |x - a| |y - b|) (max |x + a| |y + b|) := (le_max_left _ _).trans (le_max_left _ _)
  have a2 : |y - b| ≤ max (max |x - a| |y - b|) (max |x + a| |y + b|) := (le_max_right _ _).trans (le_max_left _ _)
  have a3 : |x + a| ≤ max (max |x - a| |y - b|) (max |x + a| |y + b|) := (le_max_left _ _).trans (le_max_right _ _)
  have a4 : |y + b| ≤ max (max |x - a| |y - b|) (max |x + a| |y + b|) := (le_max_right _ _).trans (le_max_right _ _)
  have b1 : max (max |x - a| |y - b|) (max |x + a| |y + b|) < max |x - p| |y - q| := max_lt h1 h2
  have b2 : max (max |x - a| |y - b|) (max |x + a| |y + b|) < max |x + p| |y + q| := max_lt h3 h4
  rcases le_total |b| |a| with hab | hab
  · rw [max_eq_left hab] at hp hq
    rcases sym_aux a1 a3 a2 a4 hp hq with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · exact absurd (max_le c1 c2) (not_le.2 b1)
    · exact absurd (max_le c1 c2) (not_le.2 b2)
  · rw [max_eq_right hab] at hp hq
    rcases sym_aux a2 a4 a1 a3 hq hp with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · exact absurd (max_le c2 c1) (not_le.2 b1)
    · exact absurd (max_le c2 c1) (not_le.2 b2)

theorem abs_congr {a b : ℝ} (h : a = b) : |a| = |b| := by rw [h]

theorem abs_congr_neg {a b : ℝ} (h : a = -b) : |a| = |b| := by rw [h, abs_neg]

/-- **Proposition 8.3, the pointwise step for the maximum distance.** If `c` is at least as near to `o` as `d`, then no
point `v` and its mirror image in `o` are both nearer to `d` than to `c` and to the mirror image of `c`. -/
theorem linf_sym_point {o c d : ℝ × ℝ} (h : linf o c ≤ linf o d) (v : ℝ × ℝ) :
    ¬ ((linf v d < linf v c ∧ linf v d < linf v (mirror o c)) ∧
      (linf (mirror o v) d < linf (mirror o v) c ∧ linf (mirror o v) d < linf (mirror o v) (mirror o c))) := by
  rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have e1 := abs_congr_neg (show c.1 - o.1 = -(o.1 - c.1) by ring)
  have e2 := abs_congr_neg (show c.2 - o.2 = -(o.2 - c.2) by ring)
  have e3 := abs_congr_neg (show d.1 - o.1 = -(o.1 - d.1) by ring)
  have e4 := abs_congr_neg (show d.2 - o.2 = -(o.2 - d.2) by ring)
  have f1 := abs_congr (show v.1 - o.1 - (d.1 - o.1) = v.1 - d.1 by ring)
  have f2 := abs_congr (show v.2 - o.2 - (d.2 - o.2) = v.2 - d.2 by ring)
  have f3 := abs_congr (show v.1 - o.1 - (c.1 - o.1) = v.1 - c.1 by ring)
  have f4 := abs_congr (show v.2 - o.2 - (c.2 - o.2) = v.2 - c.2 by ring)
  have f5 := abs_congr (show v.1 - o.1 + (c.1 - o.1) = v.1 - (2 * o.1 - c.1) by ring)
  have f6 := abs_congr (show v.2 - o.2 + (c.2 - o.2) = v.2 - (2 * o.2 - c.2) by ring)
  have f7 := abs_congr_neg (show v.1 - o.1 + (d.1 - o.1) = -(2 * o.1 - v.1 - d.1) by ring)
  have f8 := abs_congr_neg (show v.2 - o.2 + (d.2 - o.2) = -(2 * o.2 - v.2 - d.2) by ring)
  have f9 := abs_congr_neg (show v.1 - o.1 + (c.1 - o.1) = -(2 * o.1 - v.1 - c.1) by ring)
  have f10 := abs_congr_neg (show v.2 - o.2 + (c.2 - o.2) = -(2 * o.2 - v.2 - c.2) by ring)
  have f11 := abs_congr_neg (show v.1 - o.1 - (c.1 - o.1) = -(2 * o.1 - v.1 - (2 * o.1 - c.1)) by ring)
  have f12 := abs_congr_neg (show v.2 - o.2 - (c.2 - o.2) = -(2 * o.2 - v.2 - (2 * o.2 - c.2)) by ring)
  have h' : max |c.1 - o.1| |c.2 - o.2| ≤ max |d.1 - o.1| |d.2 - o.2| := by
    rw [e1, e2, e3, e4]; exact h
  refine sym_max (x := v.1 - o.1) (y := v.2 - o.2) h' ⟨?_, ?_, ?_, ?_⟩
  · rw [f1, f2, f3, f4]; exact h1
  · rw [f7, f8, f11, f12]; exact h4
  · rw [f1, f2, f5, f6]; exact h2
  · rw [f7, f8, f9, f10]; exact h3

/-- `(x, y) ↦ (x + y, x - y)` turns the city-block distance into the maximum distance -/
def rot (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + p.2, p.1 - p.2)

theorem linf_rot (p q : ℝ × ℝ) : linf (rot p) (rot q) = l1 p q := by
  have h := abs_add_abs (p.1 - q.1) (p.2 - q.2)
  have g1 := abs_congr (show p.1 - q.1 + (p.2 - q.2) = p.1 + p.2 - (q.1 + q.2) by ring)
  have g2 := abs_congr (show p.1 - q.1 - (p.2 - q.2) = p.1 - p.2 - (q.1 - q.2) by ring)
  rw [g1, g2] at h
  exact h.symm

theorem rot_mirror (o v : ℝ × ℝ) : rot (mirror o v) = mirror (rot o) (rot v) := by
  apply Prod.ext
  · show 2 * o.1 - v.1 + (2 * o.2 - v.2) = 2 * (o.1 + o.2) - (v.1 + v.2)
    ring
  · show 2 * o.1 - v.1 - (2 * o.2 - v.2) = 2 * (o.1 - o.2) - (v.1 - v.2)
    ring

/-- **Proposition 8.3, the pointwise step for the city-block distance.** -/
theorem l1_sym_point {o c d : ℝ × ℝ} (h : l1 o c ≤ l1 o d) (v : ℝ × ℝ) :
    ¬ ((l1 v d < l1 v c ∧ l1 v d < l1 v (mirror o c)) ∧
      (l1 (mirror o v) d < l1 (mirror o v) c ∧ l1 (mirror o v) d < l1 (mirror o v) (mirror o c))) := by
  have key := linf_sym_point (o := rot o) (c := rot c) (d := rot d) (by rw [linf_rot, linf_rot]; exact h) (rot v)
  rw [← rot_mirror, ← rot_mirror] at key
  simp only [linf_rot] at key
  exact key

/-- **Proposition 8.3, the pointwise step for a Euclidean space of any dimension.** -/
theorem inner_sym_point {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {o c d : E}
    (h : dist o c ≤ dist o d) (v : E) :
    ¬ ((dist v d < dist v c ∧ dist v d < dist v ((2 : ℝ) • o - c)) ∧
      (dist ((2 : ℝ) • o - v) d < dist ((2 : ℝ) • o - v) c ∧
        dist ((2 : ℝ) • o - v) d < dist ((2 : ℝ) • o - v) ((2 : ℝ) • o - c))) := by
  rintro ⟨⟨h1, -⟩, ⟨h3, -⟩⟩
  rw [dist_eq_norm, dist_eq_norm] at h h1 h3
  have g1 : v - d = (v - o) - (d - o) := by abel
  have g2 : v - c = (v - o) - (c - o) := by abel
  have g3 : (2 : ℝ) • o - v - d = -((v - o) + (d - o)) := by rw [two_smul]; abel
  have g4 : (2 : ℝ) • o - v - c = -((v - o) + (c - o)) := by rw [two_smul]; abel
  have g5 : o - c = -(c - o) := by abel
  have g6 : o - d = -(d - o) := by abel
  rw [g1, g2] at h1
  rw [g3, g4, norm_neg, norm_neg] at h3
  rw [g5, g6, norm_neg, norm_neg] at h
  have k1 := parallelogram_law_with_norm ℝ (v - o) (d - o)
  have k2 := parallelogram_law_with_norm ℝ (v - o) (c - o)
  have m1 := mul_self_lt_mul_self (norm_nonneg _) h1
  have m3 := mul_self_lt_mul_self (norm_nonneg _) h3
  have m0 := mul_self_le_mul_self (norm_nonneg _) h
  linarith

end Pointwise

section Measure

open MeasureTheory

/-- A probability measure that is invariant under a map `ρ` gives a measurable set that is disjoint from its preimage
under `ρ` at most `1/2`. -/
theorem half_of_reflection {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsProbabilityMeasure ν] {ρ : E → E}
    (hρ : Measurable ρ) (hsym : ν.map ρ = ν) {S : Set E} (hS : MeasurableSet S) (hd : ∀ v, v ∈ S → ρ v ∉ S) :
    ν.real S ≤ 1 / 2 := by
  have h1 : ν (ρ ⁻¹' S) = ν S := by
    rw [← Measure.map_apply hρ hS, hsym]
  have h2 : Disjoint S (ρ ⁻¹' S) := Set.disjoint_left.2 fun v hv hv' => hd v hv hv'
  have h3 : ν.real (S ∪ ρ ⁻¹' S) = ν.real S + ν.real (ρ ⁻¹' S) := measureReal_union h2 (hρ hS)
  have h4 : ν.real (ρ ⁻¹' S) = ν.real S := congrArg ENNReal.toReal h1
  have h5 : ν.real (S ∪ ρ ⁻¹' S) ≤ ν.real Set.univ := measureReal_mono (Set.subset_univ _) (measure_ne_top ν _)
  rw [probReal_univ] at h5
  linarith

theorem measurable_mirror (o : ℝ × ℝ) : Measurable (mirror o) := by
  have h : Continuous (mirror o) := by unfold mirror; fun_prop
  exact h.measurable

/-- **Proposition 8.3, city-block distance.** `ν` is a Borel probability measure on the plane that is symmetric about `o`,
the candidate `c` is nearest to `o`, and the mirror image of `c` is a candidate `c'`. Then every candidate `d` is nearer
than both `c` and `c'` for at most half of the voters. -/
theorem symmetric_pair {C : Type*} (cand : C → ℝ × ℝ) (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν] (o : ℝ × ℝ)
    (hsym : ν.map (mirror o) = ν) (c c' : C) (hc : ∀ d, l1 o (cand c) ≤ l1 o (cand d))
    (hc' : cand c' = mirror o (cand c)) (d : C) :
    ν.real {v | l1 v (cand d) < l1 v (cand c) ∧ l1 v (cand d) < l1 v (cand c')} ≤ 1 / 2 := by
  have m : ∀ a : ℝ × ℝ, Measurable fun v : ℝ × ℝ => l1 v a := by
    intro a
    have h : Continuous fun v : ℝ × ℝ => l1 v a := by unfold l1; fun_prop
    exact h.measurable
  have hS : MeasurableSet {v | l1 v (cand d) < l1 v (cand c) ∧ l1 v (cand d) < l1 v (cand c')} := by
    rw [Set.ofPred_and]
    exact (measurableSet_lt (m _) (m _)).inter (measurableSet_lt (m _) (m _))
  refine half_of_reflection (measurable_mirror o) hsym hS fun v hv hv' => ?_
  rw [Set.mem_ofPred_eq, hc'] at hv hv'
  exact l1_sym_point (hc d) v ⟨hv, hv'⟩

/-- **Proposition 8.3, maximum distance.** -/
theorem symmetric_pair_max {C : Type*} (cand : C → ℝ × ℝ) (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν] (o : ℝ × ℝ)
    (hsym : ν.map (mirror o) = ν) (c c' : C) (hc : ∀ d, linf o (cand c) ≤ linf o (cand d))
    (hc' : cand c' = mirror o (cand c)) (d : C) :
    ν.real {v | linf v (cand d) < linf v (cand c) ∧ linf v (cand d) < linf v (cand c')} ≤ 1 / 2 := by
  have m : ∀ a : ℝ × ℝ, Measurable fun v : ℝ × ℝ => linf v a := by
    intro a
    have h : Continuous fun v : ℝ × ℝ => linf v a := by unfold linf; fun_prop
    exact h.measurable
  have hS : MeasurableSet {v | linf v (cand d) < linf v (cand c) ∧ linf v (cand d) < linf v (cand c')} := by
    rw [Set.ofPred_and]
    exact (measurableSet_lt (m _) (m _)).inter (measurableSet_lt (m _) (m _))
  refine half_of_reflection (measurable_mirror o) hsym hS fun v hv hv' => ?_
  rw [Set.mem_ofPred_eq, hc'] at hv hv'
  exact linf_sym_point (hc d) v ⟨hv, hv'⟩

/-- **Proposition 8.3, Euclidean space of any dimension.** -/
theorem symmetric_pair_euclidean {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {C : Type*} (cand : C → E) (ν : Measure E) [IsProbabilityMeasure ν] (o : E)
    (hsym : ν.map (fun v => (2 : ℝ) • o - v) = ν) (c c' : C) (hc : ∀ d, dist o (cand c) ≤ dist o (cand d))
    (hc' : cand c' = (2 : ℝ) • o - cand c) (d : C) :
    ν.real {v | dist v (cand d) < dist v (cand c) ∧ dist v (cand d) < dist v (cand c')} ≤ 1 / 2 := by
  have m : ∀ a : E, Measurable fun v : E => dist v a := by
    intro a
    have h : Continuous fun v : E => dist v a := by fun_prop
    exact h.measurable
  have hρ : Measurable fun v : E => (2 : ℝ) • o - v := by
    have h : Continuous fun v : E => (2 : ℝ) • o - v := by fun_prop
    exact h.measurable
  have hS : MeasurableSet {v | dist v (cand d) < dist v (cand c) ∧ dist v (cand d) < dist v (cand c')} := by
    rw [Set.ofPred_and]
    exact (measurableSet_lt (m _) (m _)).inter (measurableSet_lt (m _) (m _))
  refine half_of_reflection hρ hsym hS fun v hv hv' => ?_
  rw [Set.mem_ofPred_eq, hc'] at hv hv'
  exact inner_sym_point (hc d) v ⟨hv, hv'⟩

end Measure

section Voters

/-- **Proposition 8.3 for finitely many voters, city-block distance.** The voters are symmetric about `o`: `τ` is an
injective map of the voters, and the voter `τ v` stands at the mirror image of the voter `v`. The candidate `c` is nearest to
`o` and `c'` stands at its mirror image. Then at most half of the voters prefer `d` to both `c` and `c'`. -/
theorem symmetric_pair_voters {V C : Type*} [Fintype V] [DecidableEq C] (voter : V → ℝ × ℝ) (cand : C → ℝ × ℝ)
    (o : ℝ × ℝ) (τ : V → V) (hτ : Function.Injective τ) (hsym : ∀ v, voter (τ v) = mirror o (voter v)) (c c' : C)
    (hc : ∀ d, l1 o (cand c) ≤ l1 o (cand d)) (hc' : cand c' = mirror o (cand c)) (d : C) :
    2 * capture (planePref voter cand) d {c, c'} ≤ Fintype.card V := by
  classical
  have key : ∀ S : Finset V, (∀ v, v ∈ S → l1 (voter v) (cand d) < l1 (voter v) (cand c) ∧
      l1 (voter v) (cand d) < l1 (voter v) (cand c')) → 2 * S.card ≤ Fintype.card V := by
    intro S hmem
    have hdis : Disjoint S (S.image τ) := by
      rw [Finset.disjoint_left]
      intro w hw hw'
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw'
      have a := hmem v hv
      have b := hmem (τ v) hw
      rw [hsym v, hc'] at b
      rw [hc'] at a
      exact l1_sym_point (hc d) (voter v) ⟨a, b⟩
    have hcard : (S ∪ S.image τ).card = S.card + S.card := by
      rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective S hτ]
    have hle : (S ∪ S.image τ).card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  unfold capture
  apply key
  intro v hv
  rw [mem_filter] at hv
  exact ⟨hv.2 c (by simp), hv.2 c' (by simp)⟩

end Voters

section Tournaments

/-- **Lemma 7.1, first part.** `B a b` says that `a` beats `b`. If no two candidates beat each other and every two
different candidates are beaten by a common candidate, then every candidate is beaten by at least three others. -/
theorem three_beaters {C : Type*} [Fintype C] [DecidableEq C] (B : C → C → Prop) [DecidableRel B]
    (hasym : ∀ a b, B a b → ¬ B b a) (hpair : ∀ a b, a ≠ b → ∃ d, B d a ∧ B d b) (h2 : 2 ≤ Fintype.card C) (c : C) :
    3 ≤ (univ.filter fun d => B d c).card := by
  have hirr : ∀ a, ¬ B a a := fun a h => hasym a a h h
  obtain ⟨b, hb⟩ : ∃ b, b ≠ c := by
    by_contra h
    have h' : ∀ b, b = c := fun b => by_contra fun hb => h ⟨b, hb⟩
    have : Fintype.card C ≤ 1 := Fintype.card_le_one_iff.2 fun x y => (h' x).trans (h' y).symm
    omega
  obtain ⟨x1, hx1, -⟩ := hpair c b hb.symm
  have step : ∀ x, B x c → ∃ y, B y c ∧ B y x := by
    intro x hx
    have hne : c ≠ x := by
      rintro rfl
      exact hirr _ hx
    exact hpair c x hne
  obtain ⟨x2, hx2, h21⟩ := step x1 hx1
  obtain ⟨x3, hx3, h32⟩ := step x2 hx2
  have n12 : x1 ≠ x2 := by
    rintro rfl
    exact hirr _ h21
  have n23 : x2 ≠ x3 := by
    rintro rfl
    exact hirr _ h32
  have n13 : x1 ≠ x3 := by
    rintro rfl
    exact hasym _ _ h21 h32
  have hsub : ({x1, x2, x3} : Finset C) ⊆ univ.filter fun d => B d c := by
    intro y hy
    rw [mem_insert, mem_insert, mem_singleton] at hy
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases hy with h | h | h <;> rw [h] <;> assumption
  have h3 : ({x1, x2, x3} : Finset C).card = 3 := Finset.card_eq_three.2 ⟨x1, x2, x3, n12, n13, n23, rfl⟩
  have h4 := Finset.card_le_card hsub
  omega

theorem seven_le_of_sq {n : ℕ} (h2 : 2 ≤ n) (h : 6 * n ≤ n * n - n) : 7 ≤ n := by
  by_contra hlt
  have h6 : n ≤ 6 := by omega
  interval_cases n <;> omega

/-- **Lemma 7.1, the count.** Under the same assumptions there are at least seven candidates. -/
theorem seven_le_card {C : Type*} [Fintype C] [DecidableEq C] (B : C → C → Prop) [DecidableRel B]
    (hasym : ∀ a b, B a b → ¬ B b a) (hpair : ∀ a b, a ≠ b → ∃ d, B d a ∧ B d b) (h2 : 2 ≤ Fintype.card C) :
    7 ≤ Fintype.card C := by
  have hirr : ∀ a, ¬ B a a := fun a h => hasym a a h h
  -- the arcs (c, d): d beats c
  obtain ⟨A, hAdef⟩ : ∃ A : Finset (C × C), ∀ p, p ∈ A ↔ B p.2 p.1 :=
    ⟨univ.filter fun p => B p.2 p.1, fun p => by rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩⟩
  have hA : A.card = ∑ c, (univ.filter fun d => B d c).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => Finset.mem_coe.2 (mem_univ _))]
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      rw [mem_filter, hAdef] at hp
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [← hp.2]
      exact hp.1
    · intro p hp q hq h
      rw [mem_filter] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) h
    · intro d hd
      exact ⟨(c, d), mem_filter.2 ⟨(hAdef (c, d)).2 (mem_filter.1 hd).2, rfl⟩, rfl⟩
  have h3 := Finset.card_nsmul_le_sum (univ : Finset C) (fun c => (univ.filter fun d => B d c).card) 3
    (fun c _ => three_beaters B hasym hpair h2 c)
  rw [smul_eq_mul, card_univ, ← hA] at h3
  -- the arcs and their reversals are disjoint sets of ordered pairs of different candidates
  have hsw : Disjoint A (A.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp'
    exact hasym _ _ ((hAdef q).1 hq) ((hAdef _).1 hp)
  have hoff : A ∪ A.image Prod.swap ⊆ (univ : Finset C).offDiag := by
    intro p hp
    rw [Finset.mem_offDiag]
    refine ⟨mem_univ _, mem_univ _, ?_⟩
    rcases Finset.mem_union.1 hp with h | h
    · have h' := (hAdef p).1 h
      intro e
      rw [e] at h'
      exact hirr _ h'
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
      have h' := (hAdef q).1 hq
      intro e
      have e' : q.2 = q.1 := e
      rw [e'] at h'
      exact hirr _ h'
  have hc := Finset.card_le_card hoff
  rw [Finset.card_union_of_disjoint hsw, Finset.card_image_of_injective A Prod.swap_injective,
    Finset.offDiag_card, card_univ] at hc
  refine seven_le_of_sq h2 ?_
  omega

end Tournaments

end HH03

#print axioms HH03.cone_east
#print axioms HH03.cone_west
#print axioms HH03.cone_north
#print axioms HH03.cone_south
#print axioms HH03.cones_cover
#print axioms HH03.halfplane_north_east
#print axioms HH03.sym_max
#print axioms HH03.l1_sym_point
#print axioms HH03.linf_sym_point
#print axioms HH03.inner_sym_point
#print axioms HH03.symmetric_pair
#print axioms HH03.symmetric_pair_max
#print axioms HH03.symmetric_pair_euclidean
#print axioms HH03.symmetric_pair_voters
#print axioms HH03.three_beaters
#print axioms HH03.seven_le_card
