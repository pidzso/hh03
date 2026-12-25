import Mathlib

/-!
Planar elections with 8 k + 1 voters in which every pair with the candidate nearest to the median point has a capture of at
least 5 k voters.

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

/-- the point of the plane with given integer coordinates -/
def pt (p : ℤ × ℤ) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

/-- the city-block distance of integer points -/
def dZ (p q : ℤ × ℤ) : ℕ := (p.1 - q.1).natAbs + (p.2 - q.2).natAbs

theorem l1_pt (p q : ℤ × ℤ) : l1 (pt p) (pt q) = dZ p q := by
  simp [l1, pt, dZ, Nat.cast_natAbs]

/-- A move by less than `1/2` keeps every strict comparison of integer distances. -/
theorem l1_near {x : ℝ × ℝ} {p a b : ℤ × ℤ} (hx : l1 x (pt p) < 1 / 2) (hne : dZ p a ≠ dZ p b) :
    l1 x (pt a) < l1 x (pt b) ↔ dZ p a < dZ p b := by
  have a1 := l1_triangle x (pt p) (pt a)
  have a2 := l1_triangle (pt p) x (pt a)
  have b1 := l1_triangle x (pt p) (pt b)
  have b2 := l1_triangle (pt p) x (pt b)
  rw [l1_comm (pt p) x] at a2 b2
  rw [l1_pt] at a1 a2 b1 b2
  constructor
  · intro h
    by_contra h1
    have h2 : dZ p b + 1 ≤ dZ p a := by omega
    have h3 : (dZ p b : ℝ) + 1 ≤ dZ p a := by exact_mod_cast h2
    linarith
  · intro h
    have h3 : (dZ p a : ℝ) + 1 ≤ dZ p b := by exact_mod_cast h
    linarith

/-- all distances from the positions to two different candidates differ -/
def NoTies {N M : ℕ} (pos : Fin N → ℤ × ℤ) (c : Fin M → ℤ × ℤ) : Prop :=
  ∀ p a b, a ≠ b → dZ (pos p) (c a) ≠ dZ (pos p) (c b)

instance {N M : ℕ} (pos : Fin N → ℤ × ℤ) (c : Fin M → ℤ × ℤ) : Decidable (NoTies pos c) := by
  unfold NoTies; infer_instance

/-- the total weight of the positions that are nearer to `d` than to every member of the list `T` -/
def cw {N M : ℕ} (pos : Fin N → ℤ × ℤ) (c : Fin M → ℤ × ℤ) (w : Fin N → ℕ) (d : Fin M) (T : List (Fin M)) : ℕ :=
  ∑ p, if (∀ t ∈ T, dZ (pos p) (c d) < dZ (pos p) (c t)) then w p else 0

variable {V : Type*} [Fintype V] {N M : ℕ} {pos : Fin N → ℤ × ℤ} {c : Fin M → ℤ × ℤ}
  {x : V → ℝ × ℝ} {π : V → Fin N}

omit [Fintype V] in
theorem planePref_iff (hs : NoTies pos c) (hx : ∀ v, l1 (x v) (pt (pos (π v))) < 1 / 2) (v : V) (a b : Fin M) :
    planePref x (fun i => pt (c i)) v a b ↔ dZ (pos (π v)) (c a) < dZ (pos (π v)) (c b) := by
  by_cases h : a = b
  · subst h; simp [planePref]
  · exact l1_near (hx v) (hs (π v) a b h)

omit [Fintype V] in
theorem strict_of_noTies (hs : NoTies pos c) (hx : ∀ v, l1 (x v) (pt (pos (π v))) < 1 / 2) :
    StrictPref (planePref x (fun i => pt (c i))) := by
  intro v
  refine { trichotomous := ?_, irrefl := ?_, trans := ?_ }
  · intro a b h1 h2
    by_contra h
    rw [planePref_iff hs hx] at h1 h2
    have := hs (π v) a b h
    omega
  · intro a h; exact lt_irrefl _ h
  · intro a b d h1 h2; exact lt_trans h1 h2

open Classical in
/-- Captures are weighted counts of positions. -/
theorem capture_eq_cw (hs : NoTies pos c) (hx : ∀ v, l1 (x v) (pt (pos (π v))) < 1 / 2)
    {w : Fin N → ℕ} (hw : ∀ p, (univ.filter fun v => π v = p).card = w p) (d : Fin M) (T : List (Fin M)) :
    capture (planePref x (fun i => pt (c i))) d T.toFinset = cw pos c w d T := by
  unfold capture cw
  rw [Finset.card_eq_sum_card_fiberwise (f := π) (t := univ) (fun _ _ => Finset.mem_coe.2 (mem_univ _))]
  apply Finset.sum_congr rfl
  intro p _
  rw [← hw p]
  split_ifs with h
  · apply congrArg Finset.card
    ext v
    simp only [mem_filter, mem_univ, true_and, planePref_iff hs hx, List.mem_toFinset]
    exact ⟨fun h1 => h1.2, fun h1 => ⟨by rw [h1]; exact h, h1⟩⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    simp only [mem_filter, mem_univ, true_and, planePref_iff hs hx, List.mem_toFinset]
    rintro v h1 h2
    rw [h2] at h1
    exact h h1

/-- Weighted counts add up over blocks of voters. -/
theorem cw_add (a : ℕ) (u v : Fin N → ℕ) (d : Fin M) (T : List (Fin M)) :
    cw pos c (fun p => a * u p + v p) d T = a * cw pos c u d T + cw pos c v d T := by
  unfold cw
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> simp

end Plane

section Copies

/-- the shift of the copy with number `i` -/
noncomputable def shift (i : ℕ) : ℝ := 1 / ((i : ℝ) + 3)

theorem shift_pos (i : ℕ) : 0 < shift i := by unfold shift; positivity

theorem shift_lt (i : ℕ) : shift i < 1 / 2 := by
  unfold shift
  apply one_div_lt_one_div_of_lt <;> [norm_num; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]]

theorem shift_inj {i j : ℕ} (h : shift i = shift j) : i = j := by
  unfold shift at h
  have h1 : (i : ℝ) + 3 = j + 3 := by simpa using h
  exact_mod_cast add_right_cancel h1

end Copies

section Median

/-- `o` is a median point: each of the four open half-planes given by the vertical and the horizontal line through `o`
contains at most half of the voters -/
def IsMedianPoint {V : Type*} [Fintype V] (voter : V → ℝ × ℝ) (o : ℝ × ℝ) : Prop :=
  2 * (univ.filter fun v => (voter v).1 < o.1).card ≤ Fintype.card V ∧
  2 * (univ.filter fun v => o.1 < (voter v).1).card ≤ Fintype.card V ∧
  2 * (univ.filter fun v => (voter v).2 < o.2).card ≤ Fintype.card V ∧
  2 * (univ.filter fun v => o.2 < (voter v).2).card ≤ Fintype.card V

variable {V : Type*} [Fintype V] {N : ℕ} {π : V → Fin N}

theorem card_fiber {w : Fin N → ℕ} (hw : ∀ p, (univ.filter fun v => π v = p).card = w p)
    (q : Fin N → Prop) [DecidablePred q] :
    (univ.filter fun v => q (π v)).card = ∑ p, if q p then w p else 0 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := π) (t := univ) (fun _ _ => Finset.mem_coe.2 (mem_univ _))]
  apply Finset.sum_congr rfl
  intro p _
  rw [← hw p]
  split_ifs with h
  · apply congrArg Finset.card
    ext v
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h1 => h1.2, fun h1 => ⟨by rw [h1]; exact h, h1⟩⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    simp only [mem_filter, mem_univ, true_and]
    rintro v h1 h2
    rw [h2] at h1
    exact h h1

/-- One coordinate: values `f v` near integers `g (π v)`, and exact where `g (π v) = o`; if fewer than half lie on either
side of `o`, and more than half lie on either closed side, then `o` is the only median. -/
theorem unique_median_line {w : Fin N → ℕ} (hw : ∀ p, (univ.filter fun v => π v = p).card = w p)
    (f : V → ℝ) (g : Fin N → ℤ) (o : ℤ) (hf : ∀ v, |f v - g (π v)| < 1 / 2) (he : ∀ v, g (π v) = o → f v = o)
    (h1 : 2 * (∑ p, if g p < o then w p else 0) ≤ Fintype.card V)
    (h2 : 2 * (∑ p, if o < g p then w p else 0) ≤ Fintype.card V)
    (h3 : Fintype.card V < 2 * ∑ p, if g p ≤ o then w p else 0)
    (h4 : Fintype.card V < 2 * ∑ p, if o ≤ g p then w p else 0) (m : ℝ) :
    (2 * (univ.filter fun v => f v < m).card ≤ Fintype.card V ∧
      2 * (univ.filter fun v => m < f v).card ≤ Fintype.card V) ↔ m = o := by
  have lt : ∀ v, g (π v) < o → f v < o := by
    intro v h
    have a := abs_lt.1 (hf v)
    have b : (g (π v) : ℝ) + 1 ≤ o := by exact_mod_cast h
    linarith [a.2]
  have gt : ∀ v, o < g (π v) → (o : ℝ) < f v := by
    intro v h
    have a := abs_lt.1 (hf v)
    have b : (o : ℝ) + 1 ≤ g (π v) := by exact_mod_cast h
    linarith [a.1]
  rw [← card_fiber hw (fun p => g p < o)] at h1
  rw [← card_fiber hw (fun p => o < g p)] at h2
  rw [← card_fiber hw (fun p => g p ≤ o)] at h3
  rw [← card_fiber hw (fun p => o ≤ g p)] at h4
  constructor
  · rintro ⟨a, b⟩
    rcases lt_trichotomy m o with h | h | h
    · exfalso
      have : (univ.filter fun v => o ≤ g (π v)).card ≤ (univ.filter fun v => m < f v).card := by
        apply Finset.card_le_card
        intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv ⊢
        rcases hv.lt_or_eq with h5 | h5
        · exact h.trans (gt v h5)
        · rw [he v h5.symm]; exact h
      omega
    · exact h
    · exfalso
      have : (univ.filter fun v => g (π v) ≤ o).card ≤ (univ.filter fun v => f v < m).card := by
        apply Finset.card_le_card
        intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv ⊢
        rcases hv.lt_or_eq with h5 | h5
        · exact (lt v h5).trans h
        · rw [he v h5]; exact h
      omega
  · rintro rfl
    have e1 : (univ.filter fun v => f v < o).card ≤ (univ.filter fun v => g (π v) < o).card := by
      apply Finset.card_le_card
      intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      by_contra h
      rcases (not_lt.1 h).lt_or_eq with h5 | h5
      · exact absurd (gt v h5) hv.asymm
      · rw [he v h5.symm] at hv; exact lt_irrefl _ hv
    have e2 : (univ.filter fun v => (o : ℝ) < f v).card ≤ (univ.filter fun v => o < g (π v)).card := by
      apply Finset.card_le_card
      intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      by_contra h
      rcases (not_lt.1 h).lt_or_eq with h5 | h5
      · exact absurd (lt v h5) hv.asymm
      · rw [he v h5] at hv; exact lt_irrefl _ hv
    omega

theorem unique_median {pos : Fin N → ℤ × ℤ} {x : V → ℝ × ℝ} (hx : ∀ v, l1 (x v) (pt (pos (π v))) < 1 / 2)
    {w : Fin N → ℕ} (hw : ∀ p, (univ.filter fun v => π v = p).card = w p) (o : ℤ × ℤ)
    (e1 : ∀ v, (pos (π v)).1 = o.1 → (x v).1 = o.1) (e2 : ∀ v, (pos (π v)).2 = o.2 → (x v).2 = o.2)
    (h1 : 2 * (∑ p, if (pos p).1 < o.1 then w p else 0) ≤ Fintype.card V)
    (h2 : 2 * (∑ p, if o.1 < (pos p).1 then w p else 0) ≤ Fintype.card V)
    (h3 : Fintype.card V < 2 * ∑ p, if (pos p).1 ≤ o.1 then w p else 0)
    (h4 : Fintype.card V < 2 * ∑ p, if o.1 ≤ (pos p).1 then w p else 0)
    (k1 : 2 * (∑ p, if (pos p).2 < o.2 then w p else 0) ≤ Fintype.card V)
    (k2 : 2 * (∑ p, if o.2 < (pos p).2 then w p else 0) ≤ Fintype.card V)
    (k3 : Fintype.card V < 2 * ∑ p, if (pos p).2 ≤ o.2 then w p else 0)
    (k4 : Fintype.card V < 2 * ∑ p, if o.2 ≤ (pos p).2 then w p else 0) (m : ℝ × ℝ) :
    IsMedianPoint x m ↔ m = pt o := by
  have a := unique_median_line hw (fun v => (x v).1) (fun p => (pos p).1) o.1
    (fun v => lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) (hx v)) e1 h1 h2 h3 h4 m.1
  have b := unique_median_line hw (fun v => (x v).2) (fun p => (pos p).2) o.2
    (fun v => lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) (hx v)) e2 k1 k2 k3 k4 m.2
  rw [IsMedianPoint, ← and_assoc, a, b, Prod.ext_iff]
  rfl

end Median

section Sharp

/-- `w p` voters near the position `pos p`, for every `p`, all at different points; copy `i` is moved by `mv p i`. -/
theorem exists_voters_mv {N n : ℕ} (pos : Fin N → ℤ × ℤ) (hpos : Function.Injective pos) (w : Fin N → ℕ)
    (hn : ∑ p, w p = n) (mv : Fin N → ℕ → ℝ × ℝ) (h1 : ∀ p i, i < w p → |(mv p i).1| + |(mv p i).2| < 1 / 2)
    (h2 : ∀ p i j, i < w p → j < w p → mv p i = mv p j → i = j) :
    ∃ (x : Fin n → ℝ × ℝ) (π : Fin n → Fin N), Function.Injective x ∧
      (∀ v, l1 (x v) (pt (pos (π v))) < 1 / 2) ∧ (∀ p, (univ.filter fun v => π v = p).card = w p) ∧
      ∀ v, ∃ i, x v = pt (pos (π v)) + mv (π v) i := by
  classical
  have hc : Fintype.card (Σ p, Fin (w p)) = n := by simp [hn]
  let e : Fin n ≃ Σ p, Fin (w p) := (Fintype.equivFinOfCardEq hc).symm
  have near : ∀ v, l1 (pt (pos (e v).1) + mv (e v).1 (e v).2) (pt (pos (e v).1)) < 1 / 2 := by
    intro v
    have := h1 (e v).1 (e v).2 (e v).2.isLt
    simpa [l1] using this
  refine ⟨fun v => pt (pos (e v).1) + mv (e v).1 (e v).2, fun v => (e v).1, ?_, near, ?_, fun v => ⟨_, rfl⟩⟩
  · intro u v h
    apply e.injective
    have n1 := near u
    have n2 := near v
    simp only at h
    rw [h, l1_comm] at n1
    have n3 := lt_of_le_of_lt (l1_triangle _ _ _) (add_lt_add n1 n2)
    rw [l1_pt] at n3
    have n4 : dZ (pos (e u).1) (pos (e v).1) < 1 := by
      have : ((dZ (pos (e u).1) (pos (e v).1) : ℕ) : ℝ) < (1 : ℕ) := by push_cast; linarith
      exact_mod_cast this
    have h5 : (e u).1 = (e v).1 := by
      apply hpos
      unfold dZ at n4
      exact Prod.ext (by omega) (by omega)
    clear n1 n2 n3 n4 near
    generalize e u = a at *
    generalize e v = b at *
    obtain ⟨p, i⟩ := a
    obtain ⟨q, j⟩ := b
    simp only at h5
    subst h5
    have h6 := h2 p i j i.isLt j.isLt (add_left_cancel h)
    rw [Fin.ext h6]
  · intro p
    have : (univ.filter fun v => (e v).1 = p).card = (univ.filter fun a : (Σ p, Fin (w p)) => a.1 = p).card := by
      apply Finset.card_bij (fun v _ => e v)
      · intro v hv; simpa using hv
      · intro u _ v _ h; exact e.injective h
      · intro a ha; exact ⟨e.symm a, by simpa using ha, by simp⟩
    rw [this]
    have h2 : (univ.filter fun a : (Σ p, Fin (w p)) => a.1 = p) = ({p} : Finset (Fin N)).sigma fun _ => univ := by
      ext a; simp
    rw [h2, Finset.card_sigma]; simp

/-- the eight positions that are repeated, and the position of the extra voter -/
def sharpPos : Fin 9 → ℤ × ℤ :=
  ![(-30043, -37988), (15048, 39042), (52037, -34052), (53972, -28045), (29003, -27963), (13997, 2000),
    (25023, 55988), (11040, -5034), (15048, -27963)]
/-- the eight candidates -/
def sharpCand : Fin 8 → ℤ × ℤ :=
  ![(9952, -105998), (47943, 47054), (-17954, 26989), (62995, 24017), (-42963, 18038), (59940, 17029),
    (-38003, 25974), (-50968, -7958)]

/-- weight 1 on the repeated positions -/
def uRep : Fin 9 → ℕ := ![1, 1, 1, 1, 1, 1, 1, 1, 0]
/-- weight 1 on the extra voter -/
def uExtra : Fin 9 → ℕ := ![0, 0, 0, 0, 0, 0, 0, 0, 1]

theorem sharp_noTies : NoTies sharpPos sharpCand := by decide +kernel
theorem sharp_pairs : ∀ j, ∃ d, 5 ≤ cw sharpPos sharpCand uRep d [0, j] := by decide +kernel
theorem sharp_other : ∀ d, cw sharpPos sharpCand uRep d [2, 5] + cw sharpPos sharpCand uExtra d [2, 5] ≤ 2 := by
  decide +kernel
theorem sharp_nearest : ∀ j, j ≠ 0 → dZ (15048, -27963) (sharpCand 0) < dZ (15048, -27963) (sharpCand j) := by
  decide +kernel

theorem sum_rep (k : ℕ) (q : Fin 9 → Prop) [DecidablePred q] :
    (∑ p, if q p then k * uRep p + uExtra p else 0) =
      k * (∑ p, if q p then uRep p else 0) + ∑ p, if q p then uExtra p else 0 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> simp

/-- The copies of position 1 are moved vertically, those of the other repeated positions horizontally, and the extra voter
is not moved. -/
noncomputable def sharpMove (p : Fin 9) (i : ℕ) : ℝ × ℝ :=
  if p = 8 then (0, 0) else if p = 1 then (0, shift i) else (shift i, 0)

/-- **`5/8` cannot be lowered for pairs with a candidate nearest to the median point.** For every `k ≥ 1` there are
`8 k + 1` voters at different points who rank the eight candidates strictly, such that: `(15048, -27963)` is the only
median point; candidate 0 is the only candidate nearest to it; against every set of at most two candidates that contains
candidate 0 some candidate captures at least `5 k` voters; and against the pair of the candidates 2, 5 no candidate captures
more than `2 k` voters. -/
theorem five_eighths_sharp (k : ℕ) (hk : 1 ≤ k) :
    ∃ voter : Fin (8 * k + 1) → ℝ × ℝ, Function.Injective voter ∧
      StrictPref (planePref voter (fun i => pt (sharpCand i))) ∧
      (∀ m, IsMedianPoint voter m ↔ m = pt (15048, -27963)) ∧
      (∀ j, j ≠ 0 → l1 (pt (15048, -27963)) (pt (sharpCand 0)) < l1 (pt (15048, -27963)) (pt (sharpCand j))) ∧
      (∀ T : Finset (Fin 8), 0 ∈ T → T.card ≤ 2 →
        ∃ d, 5 * k ≤ capture (planePref voter (fun i => pt (sharpCand i))) d T) ∧
      ∀ d, capture (planePref voter (fun i => pt (sharpCand i))) d {2, 5} ≤ 2 * k := by
  have hsum : ∑ p, (k * uRep p + uExtra p) = 8 * k + 1 := by
    have h1 : ∑ p, uRep p = 8 := by decide +kernel
    have h2 : ∑ p, uExtra p = 1 := by decide +kernel
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, mul_comm]
  obtain ⟨x, π, hinj, hx, hw, hmv⟩ := exists_voters_mv sharpPos (by decide +kernel) (fun p => k * uRep p + uExtra p)
    hsum sharpMove (by
      intro p i _
      have h1 := shift_pos i
      have h2 := shift_lt i
      unfold sharpMove
      split_ifs <;> simp only [abs_zero, add_zero, zero_add, abs_of_pos h1] <;> first | exact h2 | norm_num) (by
      intro p i j hi hj h
      unfold sharpMove at h
      split_ifs at h with h1 h2
      · subst h1
        have h3 : k * uRep 8 + uExtra 8 = 1 := by simp [uRep, uExtra]
        simp only [h3] at hi hj
        omega
      · exact shift_inj (congrArg Prod.snd h)
      · exact shift_inj (congrArg Prod.fst h))
  refine ⟨x, hinj, strict_of_noTies sharp_noTies hx, ?_, ?_, ?_, ?_⟩
  · have e1 : ∀ p, (sharpPos p).1 = 15048 → p = 8 ∨ p = 1 := by decide +kernel
    have e2 : ∀ p, (sharpPos p).2 = -27963 → p ≠ 1 := by decide +kernel
    refine unique_median hx hw (15048, -27963) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro v h
      obtain ⟨i, hi⟩ := hmv v
      rw [hi, Prod.fst_add]
      have h1 : (sharpMove (π v) i).1 = 0 := by
        unfold sharpMove
        rcases e1 _ h with h2 | h2 <;> simp [h2]
      rw [h1, add_zero]
      exact congrArg (Int.cast : ℤ → ℝ) h
    · intro v h
      obtain ⟨i, hi⟩ := hmv v
      rw [hi, Prod.snd_add]
      have h1 : (sharpMove (π v) i).2 = 0 := by
        unfold sharpMove
        rw [ite_eq_right (e2 _ h)]
        split_ifs <;> rfl
      rw [h1, add_zero]
      exact congrArg (Int.cast : ℤ → ℝ) h
    all_goals rw [Fintype.card_fin, sum_rep]
    · have a : (∑ p, if (sharpPos p).1 < 15048 then uRep p else 0) = 3 := by decide +kernel
      have b : (∑ p, if (sharpPos p).1 < 15048 then uExtra p else 0) = 0 := by decide +kernel
      simp only [a, b]; omega
    · have a : (∑ p, if 15048 < (sharpPos p).1 then uRep p else 0) = 4 := by decide +kernel
      have b : (∑ p, if 15048 < (sharpPos p).1 then uExtra p else 0) = 0 := by decide +kernel
      simp only [a, b]; omega
    · have a : (∑ p, if (sharpPos p).1 ≤ 15048 then uRep p else 0) = 4 := by decide +kernel
      have b : (∑ p, if (sharpPos p).1 ≤ 15048 then uExtra p else 0) = 1 := by decide +kernel
      simp only [a, b]; omega
    · have a : (∑ p, if 15048 ≤ (sharpPos p).1 then uRep p else 0) = 5 := by decide +kernel
      have b : (∑ p, if 15048 ≤ (sharpPos p).1 then uExtra p else 0) = 1 := by decide +kernel
      simp only [a, b]; omega
    · have a : (∑ p, if (sharpPos p).2 < -27963 then uRep p else 0) = 3 := by decide +kernel
      have b : (∑ p, if (sharpPos p).2 < -27963 then uExtra p else 0) = 0 := by decide +kernel
      simp only [a, b]; omega
    · have a : (∑ p, if -27963 < (sharpPos p).2 then uRep p else 0) = 4 := by decide +kernel
      have b : (∑ p, if -27963 < (sharpPos p).2 then uExtra p else 0) = 0 := by decide +kernel
      simp only [a, b]; omega
    · have a : (∑ p, if (sharpPos p).2 ≤ -27963 then uRep p else 0) = 4 := by decide +kernel
      have b : (∑ p, if (sharpPos p).2 ≤ -27963 then uExtra p else 0) = 1 := by decide +kernel
      simp only [a, b]; omega
    · have a : (∑ p, if -27963 ≤ (sharpPos p).2 then uRep p else 0) = 5 := by decide +kernel
      have b : (∑ p, if -27963 ≤ (sharpPos p).2 then uExtra p else 0) = 1 := by decide +kernel
      simp only [a, b]; omega
  · intro j hj
    rw [l1_pt, l1_pt]
    exact_mod_cast sharp_nearest j hj
  · intro T h0 hT
    have : ∃ j, T ⊆ [0, j].toFinset := by
      obtain ⟨j, hj⟩ := Finset.card_le_one_iff_subset_singleton.1
        (by rw [Finset.card_erase_of_mem h0]; omega : (T.erase 0).card ≤ 1)
      refine ⟨j, fun a ha => ?_⟩
      by_cases h : a = 0
      · simp [h]
      · have := Finset.mem_singleton.1 (hj (Finset.mem_erase.2 ⟨h, ha⟩))
        simp [this]
    obtain ⟨j, hj⟩ := this
    obtain ⟨d, hd⟩ := sharp_pairs j
    refine ⟨d, le_trans ?_ (capture_anti hj d)⟩
    rw [capture_eq_cw sharp_noTies hx hw, cw_add]
    have := Nat.mul_le_mul_left k hd
    omega
  · intro d
    have h7 : ({2, 5} : Finset (Fin 8)) = [2, 5].toFinset := by simp
    rw [h7, capture_eq_cw sharp_noTies hx hw, cw_add]
    have h1 := Nat.mul_le_mul_left k (sharp_other d)
    have h2 := Nat.mul_le_mul_right (cw sharpPos sharpCand uExtra d [2, 5]) hk
    rw [mul_add] at h1
    omega

/-- For every `δ < 5/8` some such election has, against every set of at most two candidates that contains the candidate
nearest to the median point, a capture of more than `δ` times the number of voters. -/
theorem five_eighths_optimal (δ : ℝ) (hδ : δ < 5 / 8) :
    ∃ (n : ℕ) (voter : Fin n → ℝ × ℝ) (o : ℝ × ℝ), Function.Injective voter ∧
      StrictPref (planePref voter (fun i => pt (sharpCand i))) ∧ (∀ m, IsMedianPoint voter m ↔ m = o) ∧
      (∀ j, j ≠ 0 → l1 o (pt (sharpCand 0)) < l1 o (pt (sharpCand j))) ∧
      ∀ T : Finset (Fin 8), 0 ∈ T → T.card ≤ 2 →
        ∃ d, δ * n < capture (planePref voter (fun i => pt (sharpCand i))) d T := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (5 / 8 - δ))
  have h1 : 0 < 5 / 8 - δ := by linarith
  have hk0 : (0 : ℝ) < k := (one_div_pos.2 h1).trans hk
  obtain ⟨x, a, b, c, d, e, -⟩ := five_eighths_sharp k (by exact_mod_cast hk0)
  refine ⟨8 * k + 1, x, _, a, b, c, d, fun T h0 hT => ?_⟩
  obtain ⟨d, hd⟩ := e T h0 hT
  refine ⟨d, lt_of_lt_of_le ?_ (Nat.cast_le.2 hd)⟩
  rw [div_lt_iff₀ h1] at hk
  push_cast
  nlinarith

end Sharp

section SharpMax

/-- the maximum distance -/
def linf (p q : ℝ × ℝ) : ℝ := max |p.1 - q.1| |p.2 - q.2|

/-- the map of the plane that turns the city-block distance into the maximum distance -/
def rot (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + p.2, p.1 - p.2)

theorem linf_rot (p q : ℝ × ℝ) : linf (rot p) (rot q) = l1 p q := by
  have h1 : (rot p).1 - (rot q).1 = (p.1 - q.1) + (p.2 - q.2) := by simp only [rot]; ring
  have h2 : (rot p).2 - (rot q).2 = (p.1 - q.1) - (p.2 - q.2) := by simp only [rot]; ring
  rw [linf, h1, h2, l1]
  generalize p.1 - q.1 = a
  generalize p.2 - q.2 = b
  rcases abs_cases a with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;> rcases abs_cases b with ⟨h4, h4'⟩ | ⟨h4, h4'⟩ <;>
    rcases abs_cases (a + b) with ⟨h5, h5'⟩ | ⟨h5, h5'⟩ <;> rcases abs_cases (a - b) with ⟨h6, h6'⟩ | ⟨h6, h6'⟩ <;>
    rw [h3, h4, h5, h6] <;> rcases max_cases (a + b) (a - b) with h | h <;> grind

/-- `o` is a median point for the maximum distance: each of the four open half-planes given by the two diagonal lines
through `o` contains at most half of the voters -/
def IsMedianPointMax {V : Type*} [Fintype V] (voter : V → ℝ × ℝ) (o : ℝ × ℝ) : Prop :=
  2 * (univ.filter fun v => (voter v).1 + (voter v).2 < o.1 + o.2).card ≤ Fintype.card V ∧
  2 * (univ.filter fun v => o.1 + o.2 < (voter v).1 + (voter v).2).card ≤ Fintype.card V ∧
  2 * (univ.filter fun v => (voter v).1 - (voter v).2 < o.1 - o.2).card ≤ Fintype.card V ∧
  2 * (univ.filter fun v => o.1 - o.2 < (voter v).1 - (voter v).2).card ≤ Fintype.card V

theorem isMedianPointMax_rot {V : Type*} [Fintype V] (x : V → ℝ × ℝ) (m : ℝ × ℝ) :
    IsMedianPointMax (fun v => rot (x v)) m ↔ IsMedianPoint x ((m.1 + m.2) / 2, (m.1 - m.2) / 2) := by
  have e1 : ∀ v, ((rot (x v)).1 + (rot (x v)).2 < m.1 + m.2) ↔ (x v).1 < (m.1 + m.2) / 2 := by
    intro v
    have h : (rot (x v)).1 + (rot (x v)).2 = 2 * (x v).1 := by simp only [rot]; ring
    rw [h]; constructor <;> intro h' <;> linarith
  have e2 : ∀ v, (m.1 + m.2 < (rot (x v)).1 + (rot (x v)).2) ↔ (m.1 + m.2) / 2 < (x v).1 := by
    intro v
    have h : (rot (x v)).1 + (rot (x v)).2 = 2 * (x v).1 := by simp only [rot]; ring
    rw [h]; constructor <;> intro h' <;> linarith
  have e3 : ∀ v, ((rot (x v)).1 - (rot (x v)).2 < m.1 - m.2) ↔ (x v).2 < (m.1 - m.2) / 2 := by
    intro v
    have h : (rot (x v)).1 - (rot (x v)).2 = 2 * (x v).2 := by simp only [rot]; ring
    rw [h]; constructor <;> intro h' <;> linarith
  have e4 : ∀ v, (m.1 - m.2 < (rot (x v)).1 - (rot (x v)).2) ↔ (m.1 - m.2) / 2 < (x v).2 := by
    intro v
    have h : (rot (x v)).1 - (rot (x v)).2 = 2 * (x v).2 := by simp only [rot]; ring
    rw [h]; constructor <;> intro h' <;> linarith
  have f1 : (univ.filter fun v => (rot (x v)).1 + (rot (x v)).2 < m.1 + m.2) =
      univ.filter fun v => (x v).1 < (m.1 + m.2) / 2 := Finset.filter_congr fun v _ => e1 v
  have f2 : (univ.filter fun v => m.1 + m.2 < (rot (x v)).1 + (rot (x v)).2) =
      univ.filter fun v => (m.1 + m.2) / 2 < (x v).1 := Finset.filter_congr fun v _ => e2 v
  have f3 : (univ.filter fun v => (rot (x v)).1 - (rot (x v)).2 < m.1 - m.2) =
      univ.filter fun v => (x v).2 < (m.1 - m.2) / 2 := Finset.filter_congr fun v _ => e3 v
  have f4 : (univ.filter fun v => m.1 - m.2 < (rot (x v)).1 - (rot (x v)).2) =
      univ.filter fun v => (m.1 - m.2) / 2 < (x v).2 := Finset.filter_congr fun v _ => e4 v
  show (2 * (univ.filter fun v => (rot (x v)).1 + (rot (x v)).2 < m.1 + m.2).card ≤ Fintype.card V ∧
      2 * (univ.filter fun v => m.1 + m.2 < (rot (x v)).1 + (rot (x v)).2).card ≤ Fintype.card V ∧
      2 * (univ.filter fun v => (rot (x v)).1 - (rot (x v)).2 < m.1 - m.2).card ≤ Fintype.card V ∧
      2 * (univ.filter fun v => m.1 - m.2 < (rot (x v)).1 - (rot (x v)).2).card ≤ Fintype.card V) ↔
    (2 * (univ.filter fun v => (x v).1 < (m.1 + m.2) / 2).card ≤ Fintype.card V ∧
      2 * (univ.filter fun v => (m.1 + m.2) / 2 < (x v).1).card ≤ Fintype.card V ∧
      2 * (univ.filter fun v => (x v).2 < (m.1 - m.2) / 2).card ≤ Fintype.card V ∧
      2 * (univ.filter fun v => (m.1 - m.2) / 2 < (x v).2).card ≤ Fintype.card V)
  rw [f1, f2, f3, f4]

theorem half_eq_iff (m o : ℝ × ℝ) : ((m.1 + m.2) / 2, (m.1 - m.2) / 2) = o ↔ m = rot o := by
  constructor
  · intro h
    have h1 : (m.1 + m.2) / 2 = o.1 := congrArg Prod.fst h
    have h2 : (m.1 - m.2) / 2 = o.2 := congrArg Prod.snd h
    exact Prod.ext (show m.1 = o.1 + o.2 by linarith) (show m.2 = o.1 - o.2 by linarith)
  · intro h
    have h1 : m.1 = o.1 + o.2 := congrArg Prod.fst h
    have h2 : m.2 = o.1 - o.2 := congrArg Prod.snd h
    exact Prod.ext (show (m.1 + m.2) / 2 = o.1 by linarith) (show (m.1 - m.2) / 2 = o.2 by linarith)

/-- **Theorem C(ii) and Proposition 6.2 for the maximum distance.** The images of the voters and candidates of
`five_eighths_sharp` under `(x, y) ↦ (x + y, x - y)`: `8 k + 1` voters at different points rank the eight candidates
strictly by the maximum distance; the image of `(15048, -27963)` is the only median point (for the diagonal lines);
candidate 0 is the only candidate nearest to it; against every set of at most two candidates that contains candidate 0
some candidate captures at least `5 k` voters; against the pair of the candidates 2, 5 no candidate captures more than
`2 k` voters. -/
theorem five_eighths_sharp_max (k : ℕ) (hk : 1 ≤ k) :
    ∃ voter : Fin (8 * k + 1) → ℝ × ℝ, Function.Injective voter ∧
      StrictPref (fun v a b => linf (voter v) (rot (pt (sharpCand a))) < linf (voter v) (rot (pt (sharpCand b)))) ∧
      (∀ m, IsMedianPointMax voter m ↔ m = rot (pt (15048, -27963))) ∧
      (∀ j, j ≠ 0 → linf (rot (pt (15048, -27963))) (rot (pt (sharpCand 0))) <
        linf (rot (pt (15048, -27963))) (rot (pt (sharpCand j)))) ∧
      (∀ T : Finset (Fin 8), 0 ∈ T → T.card ≤ 2 → ∃ d : Fin 8, 5 * k ≤ capture
        (fun v a b => linf (voter v) (rot (pt (sharpCand a))) < linf (voter v) (rot (pt (sharpCand b)))) d T) ∧
      ∀ d, capture
        (fun v a b => linf (voter v) (rot (pt (sharpCand a))) < linf (voter v) (rot (pt (sharpCand b)))) d {2, 5} ≤
          2 * k := by
  obtain ⟨x, h1, h2, h3, h4, h5, h6⟩ := five_eighths_sharp k hk
  refine ⟨fun v => rot (x v), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v h
    apply h1
    have a1 : (x u).1 + (x u).2 = (x v).1 + (x v).2 := congrArg Prod.fst h
    have a2 : (x u).1 - (x u).2 = (x v).1 - (x v).2 := congrArg Prod.snd h
    exact Prod.ext (by linarith) (by linarith)
  · simp only [linf_rot]; exact h2
  · intro m
    rw [isMedianPointMax_rot, h3, half_eq_iff]
  · simp only [linf_rot]; exact h4
  · simp only [linf_rot]; exact h5
  · simp only [linf_rot]; exact h6

end SharpMax

end HH03

#print axioms HH03.condorcetWinning_iff
#print axioms HH03.five_eighths_sharp
#print axioms HH03.five_eighths_optimal
#print axioms HH03.five_eighths_sharp_max
