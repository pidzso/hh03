import Mathlib

/-!
The constant 5/8 for a pair that contains a candidate nearest to a median point, for every Borel probability measure.

Elections with strict rankings, Condorcet winning sets, and elections in the plane with the city-block distance.

* `P : V → C → C → Prop` is an election with voters `V` and candidates `C`: `P v a b` says that `v` prefers `a` to `b`.
* `StrictPref P`: every voter ranks the candidates strictly.
* `CondorcetWinning P T`: for every candidate `d` outside `T` more than half of the voters prefer some member of `T` to `d`.
* `CondorcetDim P k`: `k` is the least size of a Condorcet winning set.
* `capture P d T`: the number of voters that prefer `d` to every member of `T`.
* `planePref voter cand`: the election in which a voter prefers the candidate at the smaller city-block distance.
-/

namespace HH03

open Finset

section Elections
variable {V C : Type*} [Fintype V]

/-- every voter ranks the candidates strictly -/
def StrictPref (P : V → C → C → Prop) : Prop := ∀ v, IsStrictTotalOrder C (P v)

open Classical in
/-- the number of voters that prefer `d` to every member of `T` -/
noncomputable def capture (P : V → C → C → Prop) (d : C) (T : Finset C) : ℕ :=
  (univ.filter fun v => ∀ t ∈ T, P v d t).card

open Classical in
/-- for every candidate `d` outside `T` more than half of the voters prefer some member of `T` to `d` -/
def CondorcetWinning (P : V → C → C → Prop) (T : Finset C) : Prop :=
  ∀ d, d ∉ T → Fintype.card V < 2 * (univ.filter fun v => ∃ t ∈ T, P v t d).card

/-- `k` is the least size of a Condorcet winning set -/
def CondorcetDim (P : V → C → C → Prop) (k : ℕ) : Prop :=
  IsLeast {m | ∃ T : Finset C, T.card = m ∧ CondorcetWinning P T} k

omit [Fintype V] in
theorem StrictPref.irrefl {P : V → C → C → Prop} (hP : StrictPref P) (v : V) (a : C) : ¬ P v a a :=
  haveI := hP v; _root_.irrefl a

omit [Fintype V] in
theorem StrictPref.trans {P : V → C → C → Prop} (hP : StrictPref P) (v : V) {a b c : C}
    (h : P v a b) (h' : P v b c) : P v a c :=
  haveI := hP v; _root_.trans h h'

omit [Fintype V] in
theorem StrictPref.total {P : V → C → C → Prop} (hP : StrictPref P) (v : V) {a b : C} (h : a ≠ b) :
    P v a b ∨ P v b a := by
  have := hP v
  rcases trichotomous_of (P v) a b with h1 | h1 | h1
  · exact .inl h1
  · exact absurd h1 h
  · exact .inr h1

/-- With strict rankings a set wins if and only if every candidate is preferred to all of its members
by fewer than half of the voters. -/
theorem condorcetWinning_iff [Nonempty V] {P : V → C → C → Prop} (hP : StrictPref P) (T : Finset C) :
    CondorcetWinning P T ↔ ∀ d, 2 * capture P d T < Fintype.card V := by
  classical
  have key : ∀ d, d ∉ T →
      (univ.filter fun v => ∃ t ∈ T, P v t d).card + capture P d T = Fintype.card V := by
    intro d hd
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => ∃ t ∈ T, P v t d)
    rw [card_univ] at h
    rw [← h, capture]
    congr 1
    apply congrArg Finset.card
    ext v
    simp only [mem_filter, mem_univ, true_and, not_exists, not_and]
    constructor
    · intro h1 t ht h2
      exact hP.irrefl v _ (hP.trans v h2 (h1 t ht))
    · intro h1 t ht
      have hne : d ≠ t := fun h => hd (h ▸ ht)
      exact (hP.total v hne).resolve_right (h1 t ht)
  constructor
  · intro h d
    by_cases hd : d ∈ T
    · have h0 : capture P d T = 0 := by
        rw [capture, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _ h1
        exact hP.irrefl v d (h1 d hd)
      rw [h0]
      exact Fintype.card_pos
    · have := h d hd
      have := key d hd
      omega
  · intro h d hd
    have := h d
    have := key d hd
    omega

theorem capture_anti {P : V → C → C → Prop} {S T : Finset C} (h : S ⊆ T) (d : C) :
    capture P d T ≤ capture P d S := by
  classical
  unfold capture
  apply Finset.card_le_card
  intro v hv
  simp only [mem_filter, mem_univ, true_and] at hv ⊢
  exact fun t ht => hv t (h ht)

theorem exists_pair_superset {C : Type*} [Nonempty C] [DecidableEq C] {T : Finset C} (h : T.card ≤ 2) :
    ∃ i j, T ⊆ {i, j} := by
  rcases Nat.lt_or_ge T.card 2 with h1 | h1
  · rcases Finset.card_le_one_iff_subset_singleton.1 (Nat.lt_succ_iff.1 h1) with ⟨i, hi⟩
    exact ⟨i, i, by simpa using hi⟩
  · obtain ⟨i, j, -, hT⟩ := Finset.card_eq_two.1 (le_antisymm h h1)
    exact ⟨i, j, hT.le⟩

end Elections

section Plane

/-- the city-block distance -/
def l1 (p q : ℝ × ℝ) : ℝ := |p.1 - q.1| + |p.2 - q.2|

/-- the election in the plane: a voter prefers the nearer candidate -/
def planePref {V C : Type*} (voter : V → ℝ × ℝ) (cand : C → ℝ × ℝ) : V → C → C → Prop :=
  fun v a b => l1 (voter v) (cand a) < l1 (voter v) (cand b)

theorem l1_comm (p q : ℝ × ℝ) : l1 p q = l1 q p := by
  simp only [l1, abs_sub_comm]

theorem l1_triangle (p q r : ℝ × ℝ) : l1 p r ≤ l1 p q + l1 q r := by
  have h1 := abs_sub_le p.1 q.1 r.1
  have h2 := abs_sub_le p.2 q.2 r.2
  simp only [l1]; linarith

end Plane

section Geometry

/-- the city-block norm is the greatest of four linear forms -/
theorem l1_le_iff (p q : ℝ × ℝ) (M : ℝ) : l1 p q ≤ M ↔
    (p.1 + p.2) - (q.1 + q.2) ≤ M ∧ (q.1 + q.2) - (p.1 + p.2) ≤ M ∧
    (p.1 - p.2) - (q.1 - q.2) ≤ M ∧ (q.1 - q.2) - (p.1 - p.2) ≤ M := by
  unfold l1
  constructor
  · intro h
    have h1 := le_abs_self (p.1 - q.1); have h2 := neg_abs_le (p.1 - q.1)
    have h3 := le_abs_self (p.2 - q.2); have h4 := neg_abs_le (p.2 - q.2)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3, h4⟩
    rcases abs_cases (p.1 - q.1) with ⟨h5, -⟩ | ⟨h5, -⟩ <;> rcases abs_cases (p.2 - q.2) with ⟨h6, -⟩ | ⟨h6, -⟩ <;>
      rw [h5, h6] <;> linarith

theorem l1_forms (p q : ℝ × ℝ) :
    (p.1 + p.2) - (q.1 + q.2) ≤ l1 p q ∧ (q.1 + q.2) - (p.1 + p.2) ≤ l1 p q ∧
    (p.1 - p.2) - (q.1 - q.2) ≤ l1 p q ∧ (q.1 - q.2) - (p.1 - p.2) ≤ l1 p q :=
  (l1_le_iff p q _).1 le_rfl

theorem l1_cases (p q : ℝ × ℝ) :
    l1 p q = (p.1 + p.2) - (q.1 + q.2) ∨ l1 p q = (q.1 + q.2) - (p.1 + p.2) ∨
    l1 p q = (p.1 - p.2) - (q.1 - q.2) ∨ l1 p q = (q.1 - q.2) - (p.1 - p.2) := by
  unfold l1
  rcases abs_choice (p.1 - q.1) with h | h <;> rcases abs_choice (p.2 - q.2) with h' | h' <;> rw [h, h']
  · left; ring
  · right; right; left; ring
  · right; right; right; ring
  · right; left; ring

theorem lt_l1 {p q : ℝ × ℝ} {M : ℝ} (h : M < l1 p q) :
    M < (p.1 + p.2) - (q.1 + q.2) ∨ M < (q.1 + q.2) - (p.1 + p.2) ∨
    M < (p.1 - p.2) - (q.1 - q.2) ∨ M < (q.1 - q.2) - (p.1 - p.2) := by
  by_contra h1
  simp only [not_or, not_lt] at h1
  exact absurd ((l1_le_iff p q M).2 h1) (not_le.2 h)

/-- the three arms at a candidate `c = (a, b)` with `a, b ≥ 0`; `x + y` and `x - y` are the diagonal coordinates -/
def Arm2 (c d : ℝ × ℝ) : Prop := d.1 - d.2 ≤ -(c.1 + c.2) ∧ -(c.1 - c.2) < d.1 + d.2 ∧ d.1 + d.2 < c.1 + c.2
def Arm3 (c d : ℝ × ℝ) : Prop := d.1 + d.2 ≤ -(c.1 + c.2) ∧ -(c.1 + c.2) < d.1 - d.2 ∧ d.1 - d.2 < c.1 + c.2
def Arm4 (c d : ℝ × ℝ) : Prop := c.1 + c.2 ≤ d.1 - d.2 ∧ c.1 - c.2 < d.1 + d.2 ∧ d.1 + d.2 < c.1 + c.2

/-- the set lies in one of the four open half-planes at the origin -/
def InHalf (S : ℝ × ℝ → Prop) : Prop :=
  (∀ v, S v → v.1 < 0) ∨ (∀ v, S v → 0 < v.1) ∨ (∀ v, S v → v.2 < 0) ∨ (∀ v, S v → 0 < v.2)

variable {c : ℝ × ℝ}

theorem arm_or_half (ha : 0 ≤ c.1) (hb : 0 ≤ c.2) {d : ℝ × ℝ} (hd : l1 0 c ≤ l1 0 d) :
    (Arm2 c d ∨ Arm3 c d ∨ Arm4 c d) ∨ InHalf (fun v => l1 v d < l1 v c) := by
  have hs : c.1 + c.2 ≤ l1 0 d := by
    refine le_trans ?_ hd
    have := (l1_forms 0 c).2.1; simpa using this
  by_cases h1 : c.1 + c.2 ≤ d.1 + d.2
  · right
    rcases le_or_gt |d.2 - c.2| (d.1 - c.1) with h | h
    · right; left
      intro v hv
      by_contra h2
      have g := l1_forms v d
      have e := abs_le.1 h
      rcases lt_l1 hv with h3 | h3 | h3 | h3 <;> linarith [g.1, g.2.1, g.2.2.1, g.2.2.2, e.1, e.2, not_lt.1 h2]
    · right; right; right
      have h' : |d.1 - c.1| ≤ d.2 - c.2 := by
        rcases abs_cases (d.2 - c.2) with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e] at h <;> rw [abs_le] <;> constructor <;> linarith
      intro v hv
      by_contra h2
      have g := l1_forms v d
      have e := abs_le.1 h'
      rcases lt_l1 hv with h3 | h3 | h3 | h3 <;> linarith [g.1, g.2.1, g.2.2.1, g.2.2.2, e.1, e.2, not_lt.1 h2]
  rw [not_le] at h1
  by_cases h2 : d.1 - d.2 ≤ -(c.1 + c.2)
  · by_cases h3 : -(c.1 - c.2) < d.1 + d.2
    · exact .inl (.inl ⟨h2, h3, h1⟩)
    · right; left
      intro v hv
      by_contra h4
      have g := l1_forms v d
      rcases lt_l1 hv with h5 | h5 | h5 | h5 <;> linarith [g.1, g.2.1, g.2.2.1, g.2.2.2, not_lt.1 h4, not_lt.1 h3]
  rw [not_le] at h2
  by_cases h3 : c.1 + c.2 ≤ d.1 - d.2
  · by_cases h4 : c.1 - c.2 < d.1 + d.2
    · exact .inl (.inr (.inr ⟨h3, h4, h1⟩))
    · right; right; right; left
      intro v hv
      by_contra h4
      have g := l1_forms v d
      rcases lt_l1 hv with h5 | h5 | h5 | h5 <;> linarith [g.1, g.2.1, g.2.2.1, g.2.2.2]
  rw [not_le] at h3
  refine .inl (.inr (.inl ⟨?_, h2, h3⟩))
  by_contra h4
  rw [not_le] at h4
  rcases l1_cases 0 d with h5 | h5 | h5 | h5 <;> rw [h5] at hs <;>
    simp only [Prod.fst_zero, Prod.snd_zero] at hs <;> linarith

/-- A voter in the closed quadrant opposite to an arm does not prefer a point of the arm to `c`. -/
theorem arm3_not (ha : 0 ≤ c.1) (hb : 0 ≤ c.2) {d v : ℝ × ℝ} (hd : Arm3 c d) (hv : l1 v d < l1 v c) :
    ¬ (0 ≤ v.1 ∧ 0 ≤ v.2) := by
  rintro ⟨h1, h2⟩
  obtain ⟨d1, d2, d3⟩ := hd
  have g := l1_forms v d
  rcases lt_l1 hv with h | h | h | h <;> linarith [g.1, g.2.1, g.2.2.1, g.2.2.2]

theorem arm4_not (ha : 0 ≤ c.1) {d v : ℝ × ℝ} (hd : Arm4 c d) (hv : l1 v d < l1 v c) :
    ¬ (v.1 ≤ 0 ∧ 0 ≤ v.2) := by
  rintro ⟨h1, h2⟩
  obtain ⟨d1, d2, d3⟩ := hd
  have g := l1_forms v d
  rcases lt_l1 hv with h | h | h | h <;> linarith [g.1, g.2.1, g.2.2.1, g.2.2.2]

theorem arm2_not (hb : 0 ≤ c.2) {d v : ℝ × ℝ} (hd : Arm2 c d) (hv : l1 v d < l1 v c) :
    ¬ (0 ≤ v.1 ∧ v.2 ≤ 0) := by
  rintro ⟨h1, h2⟩
  obtain ⟨d1, d2, d3⟩ := hd
  have g := l1_forms v d
  rcases lt_l1 hv with h | h | h | h <;> linarith [g.1, g.2.1, g.2.2.1, g.2.2.2]

/-- A voter that prefers a point of arm 2 and a point of arm 4 to `c` lies in the open quadrant opposite to `c`. -/
theorem arm24 {x y v : ℝ × ℝ} (hx : Arm2 c x) (hy : Arm4 c y)
    (h1 : l1 v x < l1 v c) (h2 : l1 v y < l1 v c) : v.1 < 0 ∧ v.2 < 0 := by
  obtain ⟨x1, x2, x3⟩ := hx
  obtain ⟨y1, y2, y3⟩ := hy
  have g := l1_forms v x
  have k := l1_forms v y
  rcases l1_cases v c with h | h | h | h <;> rw [h] at h1 h2 <;> constructor <;>
    linarith [g.1, g.2.1, g.2.2.1, g.2.2.2, k.1, k.2.1, k.2.2.1, k.2.2.2]

/-- Two points of one closed quadrant: the voters that prefer the farther one from the origin lie in a half-plane. -/
theorem half_of_quadrant {d e : ℝ × ℝ} (h : l1 0 e ≤ l1 0 d)
    (hq : (0 ≤ d.1 ∧ 0 ≤ d.2 ∧ 0 ≤ e.1 ∧ 0 ≤ e.2) ∨ (d.1 ≤ 0 ∧ 0 ≤ d.2 ∧ e.1 ≤ 0 ∧ 0 ≤ e.2) ∨
      (d.1 ≤ 0 ∧ d.2 ≤ 0 ∧ e.1 ≤ 0 ∧ e.2 ≤ 0) ∨ (0 ≤ d.1 ∧ d.2 ≤ 0 ∧ 0 ≤ e.1 ∧ e.2 ≤ 0)) :
    InHalf (fun v => l1 v d < l1 v e) := by
  -- the first closed quadrant
  have q1 : ∀ d e : ℝ × ℝ, l1 0 e ≤ l1 0 d → 0 ≤ d.1 → 0 ≤ d.2 → 0 ≤ e.1 → 0 ≤ e.2 →
      (∀ v, l1 v d < l1 v e → 0 < v.1) ∨ (∀ v, l1 v d < l1 v e → 0 < v.2) := by
    intro d e h h1 h2 h3 h4
    have h5 : e.1 + e.2 ≤ d.1 + d.2 := by
      simpa [l1, abs_of_nonneg, h1, h2, h3, h4] using h
    rcases le_total (d.2 - e.2) (d.1 - e.1) with h6 | h6
    · left; intro v hv
      by_contra h7
      have g := l1_forms v d
      rcases lt_l1 hv with h | h | h | h <;> linarith [g.1, g.2.1, g.2.2.1, g.2.2.2, not_lt.1 h7]
    · right; intro v hv
      by_contra h7
      have g := l1_forms v d
      rcases lt_l1 hv with h | h | h | h <;> linarith [g.1, g.2.1, g.2.2.1, g.2.2.2, not_lt.1 h7]
  have rx : ∀ p q : ℝ × ℝ, l1 (-p.1, p.2) (-q.1, q.2) = l1 p q := by
    intro p q; simp only [l1]; rw [show -p.1 - -q.1 = -(p.1 - q.1) by ring, abs_neg]
  have ry : ∀ p q : ℝ × ℝ, l1 (p.1, -p.2) (q.1, -q.2) = l1 p q := by
    intro p q; simp only [l1]; rw [show -p.2 - -q.2 = -(p.2 - q.2) by ring, abs_neg]
  have rxy : ∀ p q : ℝ × ℝ, l1 (-p.1, -p.2) (-q.1, -q.2) = l1 p q := by
    intro p q; rw [← rx p q, ← ry (-p.1, p.2) (-q.1, q.2)]
  have zx : ∀ q : ℝ × ℝ, l1 0 (-q.1, q.2) = l1 0 q := by intro q; simp [l1]
  have zy : ∀ q : ℝ × ℝ, l1 0 (q.1, -q.2) = l1 0 q := by intro q; simp [l1]
  have zxy : ∀ q : ℝ × ℝ, l1 0 (-q.1, -q.2) = l1 0 q := by intro q; simp [l1]
  rcases hq with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · rcases q1 d e h h1 h2 h3 h4 with g | g
    · exact .inr (.inl g)
    · exact .inr (.inr (.inr g))
  · rcases q1 (-d.1, d.2) (-e.1, e.2) (by rw [zx, zx]; exact h) (by simpa using h1) h2 (by simpa using h3) h4 with g | g
    · refine .inl fun v hv => ?_
      have := g (-v.1, v.2) (by rw [rx, rx]; exact hv)
      simpa using this
    · refine .inr (.inr (.inr fun v hv => ?_))
      exact g (-v.1, v.2) (by rw [rx, rx]; exact hv)
  · rcases q1 (-d.1, -d.2) (-e.1, -e.2) (by rw [zxy, zxy]; exact h) (by simpa using h1) (by simpa using h2)
      (by simpa using h3) (by simpa using h4) with g | g
    · refine .inl fun v hv => ?_
      have := g (-v.1, -v.2) (by rw [rxy, rxy]; exact hv)
      simpa using this
    · refine .inr (.inr (.inl fun v hv => ?_))
      have := g (-v.1, -v.2) (by rw [rxy, rxy]; exact hv)
      simpa using this
  · rcases q1 (d.1, -d.2) (e.1, -e.2) (by rw [zy, zy]; exact h) h1 (by simpa using h2) h3 (by simpa using h4) with g | g
    · refine .inr (.inl fun v hv => ?_)
      exact g (v.1, -v.2) (by rw [ry, ry]; exact hv)
    · refine .inr (.inr (.inl fun v hv => ?_))
      have := g (v.1, -v.2) (by rw [ry, ry]; exact hv)
      simpa using this

/-- `v` is nearer to `x i` than to `c`, and `x i` is not a farthest point of `S` from `v` -/
def Counts {C : Type*} (x : C → ℝ × ℝ) (c : ℝ × ℝ) (S : Finset C) (i : C) (v : ℝ × ℝ) : Prop :=
  l1 v (x i) < l1 v c ∧ ∃ a ∈ S, l1 v (x i) < l1 v (x a)

/-- If every point of `S` is at most as far from `v` as the farthest of four points of `S`, then these four never all count
at `v`. -/
theorem not_all_count {C : Type*} (x : C → ℝ × ℝ) (S : Finset C) (v : ℝ × ℝ) (i₁ i₂ i₃ i₄ : C)
    (all : ∀ a ∈ S, l1 v (x a) ≤ max (max (l1 v (x i₁)) (l1 v (x i₂))) (max (l1 v (x i₃)) (l1 v (x i₄)))) :
    ¬ (Counts x c S i₁ v ∧ Counts x c S i₂ v ∧ Counts x c S i₃ v ∧ Counts x c S i₄ v) := by
  rintro ⟨⟨-, a1, m1, k1⟩, ⟨-, a2, m2, k2⟩, ⟨-, a3, m3, k3⟩, ⟨-, a4, m4, k4⟩⟩
  have b1 := all a1 m1; have b2 := all a2 m2; have b3 := all a3 m3; have b4 := all a4 m4
  rcases max_cases (max (l1 v (x i₁)) (l1 v (x i₂))) (max (l1 v (x i₃)) (l1 v (x i₄))) with ⟨e, -⟩ | ⟨e, -⟩
  · rcases max_cases (l1 v (x i₁)) (l1 v (x i₂)) with ⟨e', -⟩ | ⟨e', -⟩ <;> rw [e, e'] at b1 b2 <;> linarith
  · rcases max_cases (l1 v (x i₃)) (l1 v (x i₄)) with ⟨e', -⟩ | ⟨e', -⟩ <;> rw [e, e'] at b3 b4 <;> linarith

/-- of four statements never three hold, if the members of two disjoint pairs exclude each other -/
theorem never_three {p q r s : Prop} (h1 : ¬ (p ∧ q)) (h2 : ¬ (r ∧ s)) :
    ¬ (p ∧ q ∧ r) ∧ ¬ (p ∧ q ∧ s) ∧ ¬ (p ∧ r ∧ s) ∧ ¬ (q ∧ r ∧ s) :=
  ⟨fun h => h1 ⟨h.1, h.2.1⟩, fun h => h1 ⟨h.1, h.2.1⟩, fun h => h2 h.2, fun h => h2 h.2⟩

theorem never_three' {p q r s : Prop} (h1 : ¬ (p ∧ r)) (h2 : ¬ (q ∧ s)) :
    ¬ (p ∧ q ∧ r) ∧ ¬ (p ∧ q ∧ s) ∧ ¬ (p ∧ r ∧ s) ∧ ¬ (q ∧ r ∧ s) :=
  ⟨fun h => h1 ⟨h.1, h.2.2⟩, fun h => h2 h.2, fun h => h1 ⟨h.1, h.2.1⟩, fun h => h2 ⟨h.1, h.2.2⟩⟩

/-- Finitely many points in the arms, in at least two of them: there are four of them (repetitions allowed) and an open
half-plane `H` at the origin such that never all four count at `v`, and outside `H` never three of them. -/
theorem four_roles {C : Type*} (x : C → ℝ × ℝ) (ha : 0 ≤ c.1) (hb : 0 ≤ c.2) (S : Finset C) (hS : S.Nonempty)
    (harm : ∀ i ∈ S, Arm2 c (x i) ∨ Arm3 c (x i) ∨ Arm4 c (x i))
    (h2 : ¬ (∀ i ∈ S, Arm2 c (x i))) (h3 : ¬ (∀ i ∈ S, Arm3 c (x i))) (h4 : ¬ (∀ i ∈ S, Arm4 c (x i))) :
    ∃ i₁ ∈ S, ∃ i₂ ∈ S, ∃ i₃ ∈ S, ∃ i₄ ∈ S, ∃ H : ℝ × ℝ → Prop,
      (H = (fun v => v.1 < 0) ∨ H = fun v => v.2 < 0) ∧
      (∀ v, ¬ (Counts x c S i₁ v ∧ Counts x c S i₂ v ∧ Counts x c S i₃ v ∧ Counts x c S i₄ v)) ∧
      ∀ v, ¬ H v → ¬ (Counts x c S i₁ v ∧ Counts x c S i₂ v ∧ Counts x c S i₃ v) ∧
        ¬ (Counts x c S i₁ v ∧ Counts x c S i₂ v ∧ Counts x c S i₄ v) ∧
        ¬ (Counts x c S i₁ v ∧ Counts x c S i₃ v ∧ Counts x c S i₄ v) ∧
        ¬ (Counts x c S i₂ v ∧ Counts x c S i₃ v ∧ Counts x c S i₄ v) := by
  obtain ⟨b, hbS, hbm⟩ := S.exists_min_image (fun i => (x i).1 - (x i).2) hS
  obtain ⟨t, htS, htm⟩ := S.exists_max_image (fun i => (x i).1 - (x i).2) hS
  obtain ⟨l, hlS, hlm⟩ := S.exists_min_image (fun i => (x i).1 + (x i).2) hS
  obtain ⟨r, hrS, hrm⟩ := S.exists_max_image (fun i => (x i).1 + (x i).2) hS
  -- one of the four roles is farthest
  have far : ∀ v, ¬ (Counts x c S b v ∧ Counts x c S t v ∧ Counts x c S l v ∧ Counts x c S r v) := by
    intro v
    apply not_all_count
    intro a haS
    have fb := (l1_forms v (x b)).2.2.1
    have ft := (l1_forms v (x t)).2.2.2
    have fl := (l1_forms v (x l)).1
    have fr := (l1_forms v (x r)).2.1
    have e1 := hbm a haS; have e2 := htm a haS; have e3 := hlm a haS; have e4 := hrm a haS
    rw [l1_le_iff]
    simp only [le_max_iff]
    refine ⟨.inr (.inl ?_), .inr (.inr ?_), .inl (.inl ?_), .inl (.inr ?_)⟩ <;> linarith
  -- which roles count where
  have n3 : ∀ i v, Arm3 c (x i) → Counts x c S i v → ¬ (0 ≤ v.1 ∧ 0 ≤ v.2) := fun i v h k => arm3_not ha hb h k.1
  have n4 : ∀ i v, Arm4 c (x i) → Counts x c S i v → ¬ (v.1 ≤ 0 ∧ 0 ≤ v.2) := fun i v h k => arm4_not ha h k.1
  have n2 : ∀ i v, Arm2 c (x i) → Counts x c S i v → ¬ (0 ≤ v.1 ∧ v.2 ≤ 0) := fun i v h k => arm2_not hb h k.1
  have n24 : ∀ i j v, Arm2 c (x i) → Arm4 c (x j) → Counts x c S i v → Counts x c S j v → v.1 < 0 ∧ v.2 < 0 :=
    fun i j v h h' k k' => arm24 h h' k.1 k'.1
  by_cases m2 : ∃ i ∈ S, Arm2 c (x i)
  · obtain ⟨i2, i2S, i2A⟩ := m2
    have b2 : Arm2 c (x b) := by
      have e := hbm i2 i2S
      rcases harm b hbS with h | h | h
      · exact h
      · exact absurd h.2.1 (by linarith [i2A.1])
      · exact absurd h.1 (by linarith [i2A.1, i2A.2.1, i2A.2.2])
    by_cases m4 : ∃ i ∈ S, Arm4 c (x i)
    · obtain ⟨i4, i4S, i4A⟩ := m4
      have t4 : Arm4 c (x t) := by
        have e := htm i4 i4S
        rcases harm t htS with h | h | h
        · exact absurd h.1 (by linarith [i4A.1, i4A.2.1, i4A.2.2])
        · exact absurd h.2.2 (by linarith [i4A.1])
        · exact h
      by_cases m3 : ∃ i ∈ S, Arm3 c (x i)
      · -- all three arms
        obtain ⟨i3, i3S, i3A⟩ := m3
        have l3 : Arm3 c (x l) := by
          have e := hlm i3 i3S
          rcases harm l hlS with h | h | h
          · exact absurd h.2.1 (by linarith [i3A.1])
          · exact h
          · exact absurd h.2.1 (by linarith [i3A.1])
        have r24 : Arm2 c (x r) ∨ Arm4 c (x r) := by
          have e := hrm i2 i2S
          rcases harm r hrS with h | h | h
          · exact .inl h
          · exact absurd h.1 (by linarith [i2A.2.1])
          · exact .inr h
        rcases r24 with r2 | r4
        · refine ⟨b, hbS, t, htS, l, hlS, r, hrS, _, .inl rfl, far, fun v hv => ?_⟩
          rw [not_lt] at hv
          rcases le_total 0 v.2 with hy | hy
          · have a1 : ¬ Counts x c S l v := fun k => n3 l v l3 k ⟨hv, hy⟩
            have a2 : ¬ (Counts x c S b v ∧ Counts x c S t v) := fun k => absurd (n24 b t v b2 t4 k.1 k.2).1 hv.not_gt
            exact never_three a2 (fun k => a1 k.1)
          · have a1 : ¬ Counts x c S b v := fun k => n2 b v b2 k ⟨hv, hy⟩
            have a2 : ¬ Counts x c S r v := fun k => n2 r v r2 k ⟨hv, hy⟩
            exact never_three (fun k => a1 k.1) (fun k => a2 k.2)
        · refine ⟨b, hbS, t, htS, l, hlS, r, hrS, _, .inr rfl, far, fun v hv => ?_⟩
          rw [not_lt] at hv
          rcases le_total 0 v.1 with hx | hx
          · have a1 : ¬ Counts x c S l v := fun k => n3 l v l3 k ⟨hx, hv⟩
            have a2 : ¬ (Counts x c S b v ∧ Counts x c S t v) := fun k => absurd (n24 b t v b2 t4 k.1 k.2).2 hv.not_gt
            exact never_three a2 (fun k => a1 k.1)
          · have a1 : ¬ Counts x c S t v := fun k => n4 t v t4 k ⟨hx, hv⟩
            have a2 : ¬ Counts x c S r v := fun k => n4 r v r4 k ⟨hx, hv⟩
            exact never_three (fun k => a1 k.2) (fun k => a2 k.2)
      · -- arms 2 and 4
        have arm' : ∀ i ∈ S, Arm2 c (x i) ∨ Arm4 c (x i) := fun i hi =>
          (harm i hi).imp_right fun h => h.resolve_left fun h' => m3 ⟨i, hi, h'⟩
        rcases arm' l hlS with l2 | l4 <;> rcases arm' r hrS with r2 | r4
        · -- `l` and `r` in arm 2
          refine ⟨t, htS, t, htS, b, hbS, r, hrS, _, .inr rfl, ?_, fun v hv => ?_⟩
          · intro v hcount
            obtain ⟨v1, v2⟩ := n24 b t v b2 t4 hcount.2.2.1 hcount.1
            refine not_all_count x S v t t b r (fun a haS => ?_) hcount
            have fb := (l1_forms v (x b)).2.2.1
            have ft := (l1_forms v (x t)).2.2.2
            have fr := (l1_forms v (x r)).2.1
            have e1 := hbm a haS; have e2 := htm a haS; have e4 := hrm a haS
            have e3 := hlm a haS; have e5 := hbm l hlS
            rw [l1_le_iff]
            simp only [le_max_iff]
            refine ⟨.inr (.inl ?_), .inr (.inr ?_), .inr (.inl ?_), .inl (.inl ?_)⟩ <;>
              linarith [l2.1, l2.2.1, l2.2.2]
          · rw [not_lt] at hv
            have a1 : ¬ (Counts x c S b v ∧ Counts x c S t v) := fun k => absurd (n24 b t v b2 t4 k.1 k.2).2 hv.not_gt
            have a2 : ¬ (Counts x c S r v ∧ Counts x c S t v) := fun k => absurd (n24 r t v r2 t4 k.1 k.2).2 hv.not_gt
            exact never_three' (fun k => a1 k.symm) (fun k => a2 k.symm)
        · refine ⟨b, hbS, t, htS, l, hlS, r, hrS, _, .inl rfl, far, fun v hv => ?_⟩
          rw [not_lt] at hv
          have a1 : ¬ (Counts x c S b v ∧ Counts x c S t v) := fun k => absurd (n24 b t v b2 t4 k.1 k.2).1 hv.not_gt
          have a4 : ¬ (Counts x c S l v ∧ Counts x c S r v) := fun k => absurd (n24 l r v l2 r4 k.1 k.2).1 hv.not_gt
          exact never_three a1 a4
        · refine ⟨b, hbS, t, htS, l, hlS, r, hrS, _, .inl rfl, far, fun v hv => ?_⟩
          rw [not_lt] at hv
          have a1 : ¬ (Counts x c S b v ∧ Counts x c S t v) := fun k => absurd (n24 b t v b2 t4 k.1 k.2).1 hv.not_gt
          have a4 : ¬ (Counts x c S r v ∧ Counts x c S l v) := fun k => absurd (n24 r l v r2 l4 k.1 k.2).1 hv.not_gt
          exact never_three a1 (fun k => a4 k.symm)
        · -- `l` and `r` in arm 4
          refine ⟨b, hbS, b, hbS, t, htS, r, hrS, _, .inl rfl, ?_, fun v hv => ?_⟩
          · intro v hcount
            obtain ⟨v1, v2⟩ := n24 b t v b2 t4 hcount.1 hcount.2.2.1
            refine not_all_count x S v b b t r (fun a haS => ?_) hcount
            have fb := (l1_forms v (x b)).2.2.1
            have ft := (l1_forms v (x t)).2.2.2
            have fr := (l1_forms v (x r)).2.1
            have e1 := hbm a haS; have e2 := htm a haS; have e4 := hrm a haS
            have e3 := hlm a haS; have e5 := htm l hlS
            rw [l1_le_iff]
            simp only [le_max_iff]
            refine ⟨.inr (.inl ?_), .inr (.inr ?_), .inl (.inl ?_), .inr (.inl ?_)⟩ <;>
              linarith [l4.1, l4.2.1, l4.2.2]
          · rw [not_lt] at hv
            have a1 : ¬ (Counts x c S b v ∧ Counts x c S t v) := fun k => absurd (n24 b t v b2 t4 k.1 k.2).1 hv.not_gt
            have a2 : ¬ (Counts x c S b v ∧ Counts x c S r v) := fun k => absurd (n24 b r v b2 r4 k.1 k.2).1 hv.not_gt
            exact never_three' a1 a2
    · -- arms 2 and 3
      have arm' : ∀ i ∈ S, Arm2 c (x i) ∨ Arm3 c (x i) := fun i hi =>
        (harm i hi).imp_right fun h => h.resolve_right fun h' => m4 ⟨i, hi, h'⟩
      push Not at h2
      obtain ⟨i3, i3S, i3A⟩ := h2
      replace i3A := (arm' i3 i3S).resolve_left i3A
      have t3 : Arm3 c (x t) := by
        have e := htm i3 i3S
        exact (arm' t htS).resolve_left fun h => by linarith [h.1, i3A.2.1]
      have l3 : Arm3 c (x l) := by
        have e := hlm i3 i3S
        exact (arm' l hlS).resolve_left fun h => by linarith [h.2.1, i3A.1]
      have r2 : Arm2 c (x r) := by
        have e := hrm i2 i2S
        exact (arm' r hrS).resolve_right fun h => by linarith [h.1, i2A.2.1]
      refine ⟨b, hbS, t, htS, l, hlS, r, hrS, _, .inl rfl, far, fun v hv => ?_⟩
      rw [not_lt] at hv
      rcases le_total 0 v.2 with hy | hy
      · have a1 : ¬ Counts x c S l v := fun k => n3 l v l3 k ⟨hv, hy⟩
        have a2 : ¬ Counts x c S t v := fun k => n3 t v t3 k ⟨hv, hy⟩
        exact never_three (fun k => a2 k.2) (fun k => a1 k.1)
      · have a1 : ¬ Counts x c S b v := fun k => n2 b v b2 k ⟨hv, hy⟩
        have a2 : ¬ Counts x c S r v := fun k => n2 r v r2 k ⟨hv, hy⟩
        exact never_three (fun k => a1 k.1) (fun k => a2 k.2)
  · -- arms 3 and 4
    have arm' : ∀ i ∈ S, Arm3 c (x i) ∨ Arm4 c (x i) := fun i hi =>
      (harm i hi).resolve_left fun h' => m2 ⟨i, hi, h'⟩
    push Not at h3 h4
    obtain ⟨i3, i3S, i3A⟩ := h4
    replace i3A := (arm' i3 i3S).resolve_right i3A
    obtain ⟨i4, i4S, i4A⟩ := h3
    replace i4A := (arm' i4 i4S).resolve_left i4A
    have t4 : Arm4 c (x t) := by
      have e := htm i4 i4S
      exact (arm' t htS).resolve_left fun h => by linarith [h.2.2, i4A.1]
    have b3 : Arm3 c (x b) := by
      have e := hbm i3 i3S
      exact (arm' b hbS).resolve_right fun h => by linarith [h.1, i3A.2.2]
    have l3 : Arm3 c (x l) := by
      have e := hlm i3 i3S
      exact (arm' l hlS).resolve_right fun h => by linarith [h.2.1, i3A.1]
    have r4 : Arm4 c (x r) := by
      have e := hrm i4 i4S
      exact (arm' r hrS).resolve_left fun h => by linarith [h.1, i4A.2.1]
    refine ⟨b, hbS, t, htS, l, hlS, r, hrS, _, .inr rfl, far, fun v hv => ?_⟩
    rw [not_lt] at hv
    rcases le_total 0 v.1 with hx | hx
    · have a1 : ¬ Counts x c S l v := fun k => n3 l v l3 k ⟨hx, hv⟩
      have a2 : ¬ Counts x c S b v := fun k => n3 b v b3 k ⟨hx, hv⟩
      exact never_three (fun k => a2 k.1) (fun k => a1 k.1)
    · have a1 : ¬ Counts x c S t v := fun k => n4 t v t4 k ⟨hx, hv⟩
      have a2 : ¬ Counts x c S r v := fun k => n4 r v r4 k ⟨hx, hv⟩
      exact never_three (fun k => a1 k.2) (fun k => a2 k.2)

end Geometry

section Measure

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem prob_mono {A B : Set Ω} (h : ∀ ω, ω ∈ A → ω ∈ B) : μ.real A ≤ μ.real B :=
  measureReal_mono h (measure_ne_top μ B)

/-- Four events, never all four at once and outside an event of probability at most `1/2` never three of them:
one of them has probability at most `5/8`. -/
theorem one_of_four {G₁ G₂ G₃ G₄ H : Set Ω} (m₁ : MeasurableSet G₁) (m₂ : MeasurableSet G₂) (m₃ : MeasurableSet G₃)
    (m₄ : MeasurableSet G₄) (mH : MeasurableSet H) (hH : μ.real H ≤ 1 / 2)
    (h4 : ∀ ω, ¬ (ω ∈ G₁ ∧ ω ∈ G₂ ∧ ω ∈ G₃ ∧ ω ∈ G₄))
    (h3 : ∀ ω, ω ∉ H → ¬ (ω ∈ G₁ ∧ ω ∈ G₂ ∧ ω ∈ G₃) ∧ ¬ (ω ∈ G₁ ∧ ω ∈ G₂ ∧ ω ∈ G₄) ∧
      ¬ (ω ∈ G₁ ∧ ω ∈ G₃ ∧ ω ∈ G₄) ∧ ¬ (ω ∈ G₂ ∧ ω ∈ G₃ ∧ ω ∈ G₄)) :
    μ.real G₁ ≤ 5 / 8 ∨ μ.real G₂ ≤ 5 / 8 ∨ μ.real G₃ ≤ 5 / 8 ∨ μ.real G₄ ≤ 5 / 8 := by
  classical
  have ind : ∀ {A : Set Ω}, MeasurableSet A → Integrable (A.indicator (fun _ => (1 : ℝ))) μ :=
    fun h => (integrable_const 1).indicator h
  have int : ∀ {A : Set Ω}, MeasurableSet A → ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω ∂μ = μ.real A := by
    intro A h
    rw [integral_indicator_const _ h]; simp
  have key : ∫ ω, (G₁.indicator (fun _ => (1 : ℝ)) ω + G₂.indicator (fun _ => (1 : ℝ)) ω +
      (G₃.indicator (fun _ => (1 : ℝ)) ω + G₄.indicator (fun _ => (1 : ℝ)) ω)) ∂μ ≤
      ∫ ω, (2 + H.indicator (fun _ => (1 : ℝ)) ω) ∂μ := by
    apply integral_mono (((ind m₁).add (ind m₂)).add ((ind m₃).add (ind m₄))) ((integrable_const 2).add (ind mH))
    intro ω
    have a := h4 ω
    have b := h3 ω
    by_cases g1 : ω ∈ G₁ <;> by_cases g2 : ω ∈ G₂ <;> by_cases g3 : ω ∈ G₃ <;> by_cases g4 : ω ∈ G₄ <;>
      by_cases gH : ω ∈ H <;> simp [g1, g2, g3, g4, gH] at a b ⊢ <;> norm_num
  have e₁ := integral_add ((ind m₁).add (ind m₂)) ((ind m₃).add (ind m₄))
  have e₂ := integral_add (ind m₁) (ind m₂)
  have e₃ := integral_add (ind m₃) (ind m₄)
  have e₄ := integral_add (integrable_const (μ := μ) (2 : ℝ)) (ind mH)
  simp only [Pi.add_apply] at e₁
  rw [e₁, e₂, e₃, e₄, int m₁, int m₂, int m₃, int m₄, int mH] at key
  simp only [integral_const, probReal_univ, one_smul] at key
  by_contra h
  simp only [not_or, not_le] at h
  linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem measurable_l1 {X : Ω → ℝ × ℝ} (hX : Measurable X) (a : ℝ × ℝ) : Measurable fun ω => l1 (X ω) a := by
  have h : Continuous fun p : ℝ × ℝ => l1 p a := by unfold l1; fun_prop
  exact h.measurable.comp hX

theorem measurable_counts {C : Type*} (x : C → ℝ × ℝ) (c : ℝ × ℝ) (S : Finset C) (i : C) {X : Ω → ℝ × ℝ}
    (hX : Measurable X) : MeasurableSet {ω | Counts x c S i (X ω)} := by
  have h1 : MeasurableSet {ω | l1 (X ω) (x i) < l1 (X ω) c} :=
    measurableSet_lt (measurable_l1 hX _) (measurable_l1 hX _)
  have h2 : MeasurableSet (⋃ a ∈ S, {ω | l1 (X ω) (x i) < l1 (X ω) (x a)}) :=
    Finset.measurableSet_biUnion S fun a _ => measurableSet_lt (measurable_l1 hX _) (measurable_l1 hX _)
  have h3 : {ω | Counts x c S i (X ω)} =
      {ω | l1 (X ω) (x i) < l1 (X ω) c} ∩ ⋃ a ∈ S, {ω | l1 (X ω) (x i) < l1 (X ω) (x a)} := by
    ext ω; simp [Counts]
  rw [h3]; exact h1.inter h2

/-- the origin is a median point of the random voter `X` -/
def MedianZero (μ : Measure Ω) (X : Ω → ℝ × ℝ) : Prop :=
  μ.real {ω | (X ω).1 < 0} ≤ 1 / 2 ∧ μ.real {ω | 0 < (X ω).1} ≤ 1 / 2 ∧
  μ.real {ω | (X ω).2 < 0} ≤ 1 / 2 ∧ μ.real {ω | 0 < (X ω).2} ≤ 1 / 2

theorem le_half_of_inHalf {X : Ω → ℝ × ℝ} (hm : MedianZero μ X) {S : ℝ × ℝ → Prop} (hS : InHalf S) :
    μ.real {ω | S (X ω)} ≤ 1 / 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := hm
  rcases hS with h | h | h | h
  · exact (prob_mono (μ := μ) fun ω hω => h _ hω).trans h1
  · exact (prob_mono (μ := μ) fun ω hω => h _ hω).trans h2
  · exact (prob_mono (μ := μ) fun ω hω => h _ hω).trans h3
  · exact (prob_mono (μ := μ) fun ω hω => h _ hω).trans h4

/-- Finitely many candidates in the arms: some one of them, together with `c`, keeps all the others at `5/8`.
Induction on the number of candidates. -/
theorem elimination {C : Type*} (x : C → ℝ × ℝ) {c : ℝ × ℝ} (ha : 0 ≤ c.1) (hb : 0 ≤ c.2) {X : Ω → ℝ × ℝ}
    (hX : Measurable X) (hm : MedianZero μ X) (n : ℕ) : ∀ S : Finset C, S.card = n → S.Nonempty →
    (∀ i ∈ S, Arm2 c (x i) ∨ Arm3 c (x i) ∨ Arm4 c (x i)) →
    ∃ a ∈ S, ∀ d ∈ S, μ.real {ω | l1 (X ω) (x d) < l1 (X ω) c ∧ l1 (X ω) (x d) < l1 (X ω) (x a)} ≤ 5 / 8 := by
  classical
  induction n with
  | zero => intro S h hS; exact absurd hS (by rw [Finset.card_eq_zero.1 h]; simp)
  | succ n ih =>
  intro S hn hS harm
  -- the case of one arm
  have one : (∀ d ∈ S, ∀ e ∈ S, ((0 ≤ (x d).1 ∧ 0 ≤ (x d).2 ∧ 0 ≤ (x e).1 ∧ 0 ≤ (x e).2) ∨
      ((x d).1 ≤ 0 ∧ 0 ≤ (x d).2 ∧ (x e).1 ≤ 0 ∧ 0 ≤ (x e).2) ∨
      ((x d).1 ≤ 0 ∧ (x d).2 ≤ 0 ∧ (x e).1 ≤ 0 ∧ (x e).2 ≤ 0) ∨
      (0 ≤ (x d).1 ∧ (x d).2 ≤ 0 ∧ 0 ≤ (x e).1 ∧ (x e).2 ≤ 0))) →
      ∃ a ∈ S, ∀ d ∈ S, μ.real {ω | l1 (X ω) (x d) < l1 (X ω) c ∧ l1 (X ω) (x d) < l1 (X ω) (x a)} ≤ 5 / 8 := by
    intro hq
    obtain ⟨a, haS, ham⟩ := S.exists_min_image (fun i => l1 0 (x i)) hS
    refine ⟨a, haS, fun d hd => ?_⟩
    have h1 := le_half_of_inHalf hm (half_of_quadrant (ham d hd) (hq d hd a haS))
    have h2 : μ.real {ω | l1 (X ω) (x d) < l1 (X ω) c ∧ l1 (X ω) (x d) < l1 (X ω) (x a)} ≤
        μ.real {ω | l1 (X ω) (x d) < l1 (X ω) (x a)} := prob_mono fun ω hω => hω.2
    linarith
  by_cases h2 : ∀ i ∈ S, Arm2 c (x i)
  · apply one
    intro d hd e he
    have h3 := h2 d hd; have h4 := h2 e he
    unfold Arm2 at h3 h4
    exact .inr (.inl ⟨by linarith, by linarith, by linarith, by linarith⟩)
  by_cases h3 : ∀ i ∈ S, Arm3 c (x i)
  · apply one
    intro d hd e he
    have h4 := h3 e he; have h3 := h3 d hd
    unfold Arm3 at h3 h4
    exact .inr (.inr (.inl ⟨by linarith, by linarith, by linarith, by linarith⟩))
  by_cases h4 : ∀ i ∈ S, Arm4 c (x i)
  · apply one
    intro d hd e he
    have h3 := h4 d hd; have h4 := h4 e he
    unfold Arm4 at h3 h4
    exact .inr (.inr (.inr ⟨by linarith, by linarith, by linarith, by linarith⟩))
  obtain ⟨i₁, s₁, i₂, s₂, i₃, s₃, i₄, s₄, H, hH, k4, k3⟩ := four_roles x ha hb S hS harm h2 h3 h4
  have mH : MeasurableSet {ω | H (X ω)} ∧ μ.real {ω | H (X ω)} ≤ 1 / 2 := by
    rcases hH with rfl | rfl
    · exact ⟨measurableSet_lt (measurable_fst.comp hX) measurable_const, hm.1⟩
    · exact ⟨measurableSet_lt (measurable_snd.comp hX) measurable_const, hm.2.2.1⟩
  have h5 := one_of_four (μ := μ) (measurable_counts x c S i₁ hX) (measurable_counts x c S i₂ hX)
    (measurable_counts x c S i₃ hX) (measurable_counts x c S i₄ hX) mH.1 mH.2 (fun ω => k4 (X ω))
    (fun ω hω => k3 (X ω) hω)
  have h6 : ∃ i ∈ S, μ.real {ω | Counts x c S i (X ω)} ≤ 5 / 8 := by
    rcases h5 with h | h | h | h
    exacts [⟨i₁, s₁, h⟩, ⟨i₂, s₂, h⟩, ⟨i₃, s₃, h⟩, ⟨i₄, s₄, h⟩]
  obtain ⟨i, hi, hi'⟩ := h6
  have hne : (S.erase i).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have only : ∀ j ∈ S, j = i := by
      intro j hj
      by_contra hji
      exact absurd (Finset.mem_erase.2 ⟨hji, hj⟩) (by rw [h]; simp)
    rcases harm i hi with g | g | g
    · exact h2 fun j hj => by rw [only j hj]; exact g
    · exact h3 fun j hj => by rw [only j hj]; exact g
    · exact h4 fun j hj => by rw [only j hj]; exact g
  obtain ⟨a, haS, h7⟩ := ih (S.erase i) (by rw [Finset.card_erase_of_mem hi, hn]; rfl) hne
    (fun j hj => harm j (Finset.mem_of_mem_erase hj))
  refine ⟨a, Finset.mem_of_mem_erase haS, fun d hd => ?_⟩
  by_cases hdi : d = i
  · subst hdi
    refine le_trans (prob_mono fun ω hω => ?_) hi'
    exact ⟨hω.1, a, Finset.mem_of_mem_erase haS, hω.2⟩
  · exact h7 d (Finset.mem_erase.2 ⟨hdi, hd⟩)

/-- the theorem with the median point at the origin and the nearest candidate in the first closed quadrant -/
theorem pair_core {C : Type*} [Finite C] (x : C → ℝ × ℝ) (c₀ : C) (ha : 0 ≤ (x c₀).1) (hb : 0 ≤ (x c₀).2)
    {X : Ω → ℝ × ℝ} (hX : Measurable X) (hm : MedianZero μ X) (hc : ∀ d, l1 0 (x c₀) ≤ l1 0 (x d)) :
    ∃ T : Finset C, c₀ ∈ T ∧ T.card ≤ 2 ∧
      ∀ d, μ.real {ω | ∀ t ∈ T, l1 (X ω) (x d) < l1 (X ω) (x t)} ≤ 5 / 8 := by
  classical
  have := Fintype.ofFinite C
  let D : Finset C := univ.filter fun d => Arm2 (x c₀) (x d) ∨ Arm3 (x c₀) (x d) ∨ Arm4 (x c₀) (x d)
  have hD : ∀ d, d ∉ D → μ.real {ω | l1 (X ω) (x d) < l1 (X ω) (x c₀)} ≤ 1 / 2 := by
    intro d hd
    have h1 : ¬ (Arm2 (x c₀) (x d) ∨ Arm3 (x c₀) (x d) ∨ Arm4 (x c₀) (x d)) := by simpa [D] using hd
    exact le_half_of_inHalf hm ((arm_or_half ha hb (hc d)).resolve_left h1)
  rcases D.eq_empty_or_nonempty with h | h
  · refine ⟨{c₀}, by simp, by simp, fun d => ?_⟩
    have := hD d (by rw [h]; simp)
    simp only [Finset.mem_singleton, forall_eq]
    linarith
  · obtain ⟨a, -, h1⟩ := elimination (μ := μ) x ha hb hX hm _ D rfl h (fun i hi => by simpa [D] using hi)
    refine ⟨{c₀, a}, by simp, Finset.card_le_two, fun d => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    by_cases hd : d ∈ D
    · exact h1 d hd
    · have h2 := hD d hd
      have h3 : μ.real {ω | l1 (X ω) (x d) < l1 (X ω) (x c₀) ∧ l1 (X ω) (x d) < l1 (X ω) (x a)} ≤
          μ.real {ω | l1 (X ω) (x d) < l1 (X ω) (x c₀)} := prob_mono fun ω hω => hω.1
      linarith

/-- **The constant `5/8` for pairs.** `X` is a random voter in the plane, `p` a median point: each of the four open
half-planes given by the lines through `p` has probability at most `1/2`. Then every candidate `c₀` nearest to `p` lies in a
set `T` of at most two candidates such that every candidate is nearer than all of `T` with probability at most `5/8`. -/
theorem pair_five_eighths {C : Type*} [Finite C] (cand : C → ℝ × ℝ) {X : Ω → ℝ × ℝ} (hX : Measurable X) (p : ℝ × ℝ)
    (h1 : μ.real {ω | (X ω).1 < p.1} ≤ 1 / 2) (h2 : μ.real {ω | p.1 < (X ω).1} ≤ 1 / 2)
    (h3 : μ.real {ω | (X ω).2 < p.2} ≤ 1 / 2) (h4 : μ.real {ω | p.2 < (X ω).2} ≤ 1 / 2)
    (c₀ : C) (hc : ∀ d, l1 p (cand c₀) ≤ l1 p (cand d)) :
    ∃ T : Finset C, c₀ ∈ T ∧ T.card ≤ 2 ∧
      ∀ d, μ.real {ω | ∀ t ∈ T, l1 (X ω) (cand d) < l1 (X ω) (cand t)} ≤ 5 / 8 := by
  -- translate and reflect
  have main : ∀ s t : ℝ, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) → 0 ≤ s * ((cand c₀).1 - p.1) →
      0 ≤ t * ((cand c₀).2 - p.2) → ∃ T : Finset C, c₀ ∈ T ∧ T.card ≤ 2 ∧
      ∀ d, μ.real {ω | ∀ t ∈ T, l1 (X ω) (cand d) < l1 (X ω) (cand t)} ≤ 5 / 8 := by
    intro s t hs ht ha hb
    let φ : ℝ × ℝ → ℝ × ℝ := fun z => (s * (z.1 - p.1), t * (z.2 - p.2))
    have hs' : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    have ht' : |t| = 1 := by rcases ht with rfl | rfl <;> simp
    have hφ : ∀ y z, l1 (φ y) (φ z) = l1 y z := by
      intro y z
      simp only [l1, φ]
      rw [show s * (y.1 - p.1) - s * (z.1 - p.1) = s * (y.1 - z.1) by ring,
        show t * (y.2 - p.2) - t * (z.2 - p.2) = t * (y.2 - z.2) by ring, abs_mul, abs_mul, hs', ht', one_mul, one_mul]
    have hφ0 : φ p = 0 := by simp [φ]
    have mφ : Measurable φ := by
      have : Continuous φ := by fun_prop
      exact this.measurable
    have med : MedianZero μ (fun ω => φ (X ω)) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rcases hs with rfl | rfl
        · simpa [φ] using h1
        · simpa [φ] using h2
      · rcases hs with rfl | rfl
        · simpa [φ] using h2
        · simpa [φ] using h1
      · rcases ht with rfl | rfl
        · simpa [φ] using h3
        · simpa [φ] using h4
      · rcases ht with rfl | rfl
        · simpa [φ] using h4
        · simpa [φ] using h3
    have := pair_core (μ := μ) (fun i => φ (cand i)) c₀ ha hb (mφ.comp hX) med (by
      intro d
      rw [← hφ0, hφ, hφ]
      exact hc d)
    simpa only [Function.comp, hφ] using this
  rcases le_total p.1 (cand c₀).1 with a | a <;> rcases le_total p.2 (cand c₀).2 with b | b
  · exact main 1 1 (.inl rfl) (.inl rfl) (by linarith) (by linarith)
  · exact main 1 (-1) (.inl rfl) (.inr rfl) (by linarith) (by linarith)
  · exact main (-1) 1 (.inr rfl) (.inl rfl) (by linarith) (by linarith)
  · exact main (-1) (-1) (.inr rfl) (.inr rfl) (by linarith) (by linarith)

/-- The same for a Borel probability measure on the plane. -/
theorem pair_five_eighths_borel {C : Type*} [Finite C] (cand : C → ℝ × ℝ) (ν : Measure (ℝ × ℝ))
    [IsProbabilityMeasure ν] (p : ℝ × ℝ) (h1 : ν.real {v | v.1 < p.1} ≤ 1 / 2) (h2 : ν.real {v | p.1 < v.1} ≤ 1 / 2)
    (h3 : ν.real {v | v.2 < p.2} ≤ 1 / 2) (h4 : ν.real {v | p.2 < v.2} ≤ 1 / 2)
    (c₀ : C) (hc : ∀ d, l1 p (cand c₀) ≤ l1 p (cand d)) :
    ∃ T : Finset C, c₀ ∈ T ∧ T.card ≤ 2 ∧ ∀ d, ν.real {v | ∀ t ∈ T, l1 v (cand d) < l1 v (cand t)} ≤ 5 / 8 :=
  pair_five_eighths (μ := ν) cand measurable_id p h1 h2 h3 h4 c₀ hc

/-- the maximum distance -/
def linf (p q : ℝ × ℝ) : ℝ := max |p.1 - q.1| |p.2 - q.2|

/-- the coordinates `((x + y) / 2, (x - y) / 2)` turn the maximum distance into the city-block distance -/
theorem linf_eq (p q : ℝ × ℝ) :
    linf p q = l1 ((p.1 + p.2) / 2, (p.1 - p.2) / 2) ((q.1 + q.2) / 2, (q.1 - q.2) / 2) := by
  apply le_antisymm
  · have h := l1_forms ((p.1 + p.2) / 2, (p.1 - p.2) / 2) ((q.1 + q.2) / 2, (q.1 - q.2) / 2)
    simp only at h
    apply max_le <;> rw [abs_le] <;> constructor <;> linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]
  · have h1 := abs_le.1 (le_max_left |p.1 - q.1| |p.2 - q.2|)
    have h2 := abs_le.1 (le_max_right |p.1 - q.1| |p.2 - q.2|)
    rw [l1_le_iff]
    unfold linf
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The same for the maximum distance, with `p` a median point in the coordinates `x + y` and `x - y`. -/
theorem pair_five_eighths_max {C : Type*} [Finite C] (cand : C → ℝ × ℝ) (ν : Measure (ℝ × ℝ))
    [IsProbabilityMeasure ν] (p : ℝ × ℝ) (h1 : ν.real {v | v.1 + v.2 < p.1 + p.2} ≤ 1 / 2)
    (h2 : ν.real {v | p.1 + p.2 < v.1 + v.2} ≤ 1 / 2) (h3 : ν.real {v | v.1 - v.2 < p.1 - p.2} ≤ 1 / 2)
    (h4 : ν.real {v | p.1 - p.2 < v.1 - v.2} ≤ 1 / 2) (c₀ : C) (hc : ∀ d, linf p (cand c₀) ≤ linf p (cand d)) :
    ∃ T : Finset C, c₀ ∈ T ∧ T.card ≤ 2 ∧ ∀ d, ν.real {v | ∀ t ∈ T, linf v (cand d) < linf v (cand t)} ≤ 5 / 8 := by
  have two : ∀ a b : ℝ, a / 2 < b / 2 ↔ a < b := fun a b => div_lt_div_iff_of_pos_right two_pos
  have hX : Measurable fun v : ℝ × ℝ => (((v.1 + v.2) / 2, (v.1 - v.2) / 2) : ℝ × ℝ) := by
    have : Continuous fun v : ℝ × ℝ => (((v.1 + v.2) / 2, (v.1 - v.2) / 2) : ℝ × ℝ) := by fun_prop
    exact this.measurable
  simp only [linf_eq] at hc ⊢
  exact pair_five_eighths (μ := ν) (fun i => (((cand i).1 + (cand i).2) / 2, ((cand i).1 - (cand i).2) / 2)) hX
    ((p.1 + p.2) / 2, (p.1 - p.2) / 2) (by simpa only [two] using h1) (by simpa only [two] using h2)
    (by simpa only [two] using h3) (by simpa only [two] using h4) c₀ hc

end Measure

section Voters

/-- `o` is a median point: each of the four open half-planes given by the vertical and the horizontal line through `o`
contains at most half of the voters -/
def IsMedianPoint {V : Type*} [Fintype V] (voter : V → ℝ × ℝ) (o : ℝ × ℝ) : Prop :=
  2 * (univ.filter fun v => (voter v).1 < o.1).card ≤ Fintype.card V ∧
  2 * (univ.filter fun v => o.1 < (voter v).1).card ≤ Fintype.card V ∧
  2 * (univ.filter fun v => (voter v).2 < o.2).card ≤ Fintype.card V ∧
  2 * (univ.filter fun v => o.2 < (voter v).2).card ≤ Fintype.card V

open MeasureTheory in
/-- The same for finitely many voters: at most `5/8` of them prefer any candidate to both members of the pair. -/
theorem pair_five_eighths_voters {V C : Type*} [Fintype V] [Nonempty V] [Finite C] (voter : V → ℝ × ℝ)
    (cand : C → ℝ × ℝ) (o : ℝ × ℝ) (ho : IsMedianPoint voter o) (c₀ : C)
    (hc : ∀ d, l1 o (cand c₀) ≤ l1 o (cand d)) :
    ∃ T : Finset C, c₀ ∈ T ∧ T.card ≤ 2 ∧ ∀ d, 8 * capture (planePref voter cand) d T ≤ 5 * Fintype.card V := by
  classical
  let _ : MeasurableSpace V := ⊤
  have : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
  let μ : Measure V := ProbabilityTheory.uniformOn Set.univ
  have hμ : IsProbabilityMeasure μ := ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hr : ∀ q : V → Prop, μ.real {v | q v} = ((univ.filter q).card : ℝ) / Fintype.card V := by
    intro q
    rw [measureReal_def, ProbabilityTheory.uniformOn_univ, ENNReal.toReal_div, ENNReal.toReal_natCast]
    congr 1
    have : ({v | q v} : Set V) = ((univ.filter q : Finset V) : Set V) := by ext; simp
    rw [this, Measure.count_apply_finset, ENNReal.toReal_natCast]
  have half : ∀ q : V → Prop, 2 * (univ.filter q).card ≤ Fintype.card V → μ.real {v | q v} ≤ 1 / 2 := by
    intro q h
    have h' : (2 : ℝ) * (univ.filter q).card ≤ Fintype.card V := by exact_mod_cast h
    rw [hr, div_le_iff₀ hn]; linarith
  obtain ⟨h1, h2, h3, h4⟩ := ho
  obtain ⟨T, t1, t2, t3⟩ := pair_five_eighths (μ := μ) cand (X := voter) measurable_from_top o
    (half _ (by convert h1)) (half _ (by convert h2)) (half _ (by convert h3)) (half _ (by convert h4)) c₀ hc
  refine ⟨T, t1, t2, fun d => ?_⟩
  have h := t3 d
  rw [hr, div_le_iff₀ hn] at h
  have h5 : (capture (planePref voter cand) d T : ℝ) ≤ 5 / 8 * Fintype.card V := by
    unfold capture planePref; convert h
  have h' : (8 : ℝ) * capture (planePref voter cand) d T ≤ 5 * Fintype.card V := by linarith
  exact_mod_cast h'

end Voters

end HH03

#print axioms HH03.condorcetWinning_iff
#print axioms HH03.four_roles
#print axioms HH03.elimination
#print axioms HH03.pair_five_eighths
#print axioms HH03.pair_five_eighths_borel
#print axioms HH03.pair_five_eighths_max
#print axioms HH03.pair_five_eighths_voters
