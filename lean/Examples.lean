import Mathlib

/-!
Explicit planar elections: six voters and six candidates; eight voters and the constant 3/8 for triples; nine voters for which
the candidates nearest to the median point in the four quadrants contain no winning triple.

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

section Dimension

variable {V : Type*} [Fintype V] {N M : ℕ} {pos : Fin N → ℤ × ℤ} {c : Fin M → ℤ × ℤ}
  {x : V → ℝ × ℝ} {π : V → Fin N}

/-- Voters near the positions, `w p` of them near `pos p`. If for every pair some candidate is preferred to both members by
at least half of the total weight, and every candidate is preferred to all of `i0, j0, k0` by less than half, then the
Condorcet dimension is exactly 3. -/
theorem dim_three (hs : NoTies pos c) (hx : ∀ v, l1 (x v) (pt (pos (π v))) < 1 / 2)
    {w : Fin N → ℕ} (hw : ∀ p, (univ.filter fun v => π v = p).card = w p) (h0 : 0 < Fintype.card V)
    (h2 : ∀ i j, ∃ d, Fintype.card V ≤ 2 * cw pos c w d [i, j]) (i0 j0 k0 : Fin M)
    (hi : i0 ≠ j0 ∧ i0 ≠ k0 ∧ j0 ≠ k0) (h3 : ∀ d, 2 * cw pos c w d [i0, j0, k0] < Fintype.card V) :
    CondorcetDim (planePref x (fun i => pt (c i))) 3 := by
  have hne : Nonempty V := Fintype.card_pos_iff.1 h0
  have hP := strict_of_noTies hs hx
  constructor
  · refine ⟨[i0, j0, k0].toFinset, ?_, (condorcetWinning_iff hP _).2 fun d => ?_⟩
    · simp [Finset.card_insert_of_notMem, hi]
    · rw [capture_eq_cw hs hx hw]; exact h3 d
  · rintro m ⟨T, rfl, hT⟩
    by_contra h
    have : Nonempty (Fin M) := ⟨i0⟩
    obtain ⟨i, j, hij⟩ := exists_pair_superset (T := T) (by omega)
    obtain ⟨d, hd⟩ := h2 i j
    have h4 := (condorcetWinning_iff hP T).1 hT d
    have h5 := capture_anti (P := planePref x (fun i => pt (c i))) hij d
    have h6 := capture_eq_cw hs hx hw d [i, j]
    have h7 : [i, j].toFinset = {i, j} := by simp
    rw [h7] at h6
    omega

end Dimension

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

section Voters

/-- `w p` voters near the position `pos p`, for every `p`, all at different points: the copies are moved
to the right by less than `1/2`. -/
theorem exists_voters {N n : ℕ} (pos : Fin N → ℤ × ℤ) (hpos : Function.Injective pos) (w : Fin N → ℕ)
    (hn : ∑ p, w p = n) :
    ∃ (x : Fin n → ℝ × ℝ) (π : Fin n → Fin N), Function.Injective x ∧
      (∀ v, l1 (x v) (pt (pos (π v))) < 1 / 2) ∧ ∀ p, (univ.filter fun v => π v = p).card = w p := by
  classical
  have hc : Fintype.card (Σ p, Fin (w p)) = n := by simp [hn]
  let e : Fin n ≃ Σ p, Fin (w p) := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun v => (((pos (e v).1).1 : ℝ) + shift (e v).2, ((pos (e v).1).2 : ℝ)), fun v => (e v).1, ?_, ?_, ?_⟩
  · intro u v h
    apply e.injective
    have h1 : ((pos (e u).1).1 : ℝ) + shift (e u).2 = (pos (e v).1).1 + shift (e v).2 := congrArg Prod.fst h
    have h2 : ((pos (e u).1).2 : ℝ) = (pos (e v).1).2 := congrArg Prod.snd h
    generalize e u = a at *
    generalize e v = b at *
    obtain ⟨p, i⟩ := a
    obtain ⟨q, j⟩ := b
    simp only at h1 h2
    have g1 := shift_pos i
    have g2 := shift_pos j
    have g3 := shift_lt i
    have g4 := shift_lt j
    have h3 : (pos p).1 = (pos q).1 := by
      have a1 : ((pos p).1 : ℝ) < (pos q).1 + 1 := by linarith
      have a2 : ((pos q).1 : ℝ) < (pos p).1 + 1 := by linarith
      have b1 : (pos p).1 < (pos q).1 + 1 := by exact_mod_cast a1
      have b2 : (pos q).1 < (pos p).1 + 1 := by exact_mod_cast a2
      omega
    have h4 : (pos p).2 = (pos q).2 := by exact_mod_cast h2
    have h5 : p = q := hpos (Prod.ext h3 h4)
    subst h5
    have h6 : shift i = shift j := by linarith
    have h7 : i = j := Fin.ext (shift_inj h6)
    rw [h7]
  · intro v
    simp only [l1, pt, sub_self, abs_zero, add_zero, add_sub_cancel_left]
    rw [abs_of_pos (shift_pos _)]
    exact shift_lt _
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

end Voters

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

section Examples

theorem exists_triple_superset {C : Type*} [Nonempty C] [DecidableEq C] {T : Finset C} (h : T.card ≤ 3) :
    ∃ i j k, T ⊆ {i, j, k} := by
  rcases Nat.lt_or_ge T.card 3 with h1 | h1
  · obtain ⟨i, j, hij⟩ := exists_pair_superset (T := T) (by omega)
    exact ⟨i, i, j, hij.trans (by intro a; simp)⟩
  · obtain ⟨i, j, k, -, -, -, hT⟩ := Finset.card_eq_three.1 (le_antisymm h h1)
    exact ⟨i, j, k, hT.le⟩

theorem near_self {N : ℕ} (pos : Fin N → ℤ × ℤ) (v : Fin N) : l1 (pt (pos v)) (pt (pos (id v))) < 1 / 2 := by
  simp [l1]

theorem fiber_id {N : ℕ} (p : Fin N) : (univ.filter fun v => id v = p).card = (fun _ => 1 : Fin N → ℕ) p :=
  Finset.card_eq_one.2 ⟨p, by ext v; simp⟩

/-! ### Six voters and six candidates -/

/-- the six candidates -/
def sixCand : Fin 6 → ℤ × ℤ := ![(3400, 8800), (2400, 8600), (1100, 2000), (7500, 5500), (8300, 7300), (2900, 100)]
/-- the six voters -/
def sixPos : Fin 6 → ℤ × ℤ :=
  ![(3014, 5274), (5646, 7762), (3409, 4072), (2535, 4656), (6298, 4235), (10170, -203)]

theorem six_noTies : NoTies sixPos sixCand := by decide +kernel
theorem six_pairs : ∀ i j, (∃ d, 3 ≤ cw sixPos sixCand (fun _ => 1) d [i, j]) ∧
    (i ≠ j → ∀ d, cw sixPos sixCand (fun _ => 1) d [i, j] ≤ 3) := by decide +kernel
theorem six_triple : ∀ d, cw sixPos sixCand (fun _ => 1) d [0, 1, 3] ≤ 2 := by decide +kernel

/-- `m` voters at each of the six positions, or at distance less than `1/2` from it: the preferences are strict, the
Condorcet dimension is 3, and the largest capture of every pair is exactly half of the voters. -/
theorem six_six_elections {V : Type*} [Fintype V] {m : ℕ} (hm : 1 ≤ m) {x : V → ℝ × ℝ} {π : V → Fin 6}
    (hx : ∀ v, l1 (x v) (pt (sixPos (π v))) < 1 / 2) (hw : ∀ p, (univ.filter fun v => π v = p).card = m) :
    StrictPref (planePref x (fun i => pt (sixCand i))) ∧
      CondorcetDim (planePref x (fun i => pt (sixCand i))) 3 ∧
      ∀ T : Finset (Fin 6), T.card = 2 →
        (∀ d, 2 * capture (planePref x (fun i => pt (sixCand i))) d T ≤ Fintype.card V) ∧
        ∃ d, 2 * capture (planePref x (fun i => pt (sixCand i))) d T = Fintype.card V := by
  have hw' : ∀ p, (univ.filter fun v => π v = p).card = (fun _ => m * 1 + 0 : Fin 6 → ℕ) p := by simpa using hw
  have hc : Fintype.card V = 6 * m := by
    rw [← card_univ, Finset.card_eq_sum_card_fiberwise (f := π) (t := univ) (fun _ _ => Finset.mem_coe.2 (mem_univ _))]
    exact (Finset.sum_congr rfl fun p _ => hw p).trans (by simp)
  have z : ∀ d T, cw sixPos sixCand (fun _ => m * 1 + 0) d T = m * cw sixPos sixCand (fun _ => 1) d T := by
    intro d T
    rw [cw_add m (fun _ => 1) (fun _ => 0)]; simp [cw]
  refine ⟨strict_of_noTies six_noTies hx, ?_, ?_⟩
  · refine dim_three six_noTies hx hw' (by omega) (fun i j => ?_) 0 1 3 (by decide) (fun d => ?_)
    · obtain ⟨d, h⟩ := (six_pairs i j).1
      refine ⟨d, ?_⟩
      rw [z]; have := Nat.mul_le_mul_left m h; omega
    · rw [z]; have := Nat.mul_le_mul_left m (six_triple d); omega
  · intro T hT
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hT
    have h7 : ({i, j} : Finset (Fin 6)) = [i, j].toFinset := by simp
    rw [h7]
    have hle : ∀ d, 2 * capture (planePref x (fun i => pt (sixCand i))) d [i, j].toFinset ≤ Fintype.card V := by
      intro d
      rw [capture_eq_cw six_noTies hx hw', z]
      have := Nat.mul_le_mul_left m ((six_pairs i j).2 hij d); omega
    refine ⟨hle, ?_⟩
    obtain ⟨d, h⟩ := (six_pairs i j).1
    refine ⟨d, le_antisymm (hle d) ?_⟩
    rw [capture_eq_cw six_noTies hx hw', z]
    have := Nat.mul_le_mul_left m h; omega

/-- **Six voters and six candidates.** One voter at each of the six positions. -/
theorem six_six :
    StrictPref (planePref (fun v => pt (sixPos v)) (fun i => pt (sixCand i))) ∧
      CondorcetDim (planePref (fun v => pt (sixPos v)) (fun i => pt (sixCand i))) 3 ∧
      ∀ T : Finset (Fin 6), T.card = 2 →
        (∀ d, capture (planePref (fun v => pt (sixPos v)) (fun i => pt (sixCand i))) d T ≤ 3) ∧
        ∃ d, capture (planePref (fun v => pt (sixPos v)) (fun i => pt (sixCand i))) d T = 3 := by
  obtain ⟨h1, h2, h3⟩ := six_six_elections (m := 1) le_rfl (near_self sixPos) fiber_id
  refine ⟨h1, h2, fun T hT => ?_⟩
  obtain ⟨h4, d, h5⟩ := h3 T hT
  rw [Fintype.card_fin] at h5
  refine ⟨fun d => ?_, d, by omega⟩
  have := h4 d
  rw [Fintype.card_fin] at this
  omega

/-- The same candidates serve every number of voters divisible by 6, with voters at different points. -/
theorem six_six_copies (m : ℕ) (hm : 1 ≤ m) :
    ∃ voter : Fin (6 * m) → ℝ × ℝ, Function.Injective voter ∧
      StrictPref (planePref voter (fun i => pt (sixCand i))) ∧
      CondorcetDim (planePref voter (fun i => pt (sixCand i))) 3 := by
  obtain ⟨x, π, h1, h2, h3⟩ := exists_voters sixPos (by decide +kernel) (fun _ => m) (n := 6 * m) (by simp)
  obtain ⟨h4, h5, -⟩ := six_six_elections hm h2 h3
  exact ⟨x, h1, h4, h5⟩

/-! ### Eight voters: triples and `3/8` -/

/-- the eight voters -/
def eightPos : Fin 8 → ℤ × ℤ :=
  ![(158, 194), (170, 80), (230, 188), (62, 164), (658, 694), (670, 580), (730, 688), (562, 664)]
/-- the eight candidates -/
def eightCand : Fin 8 → ℤ × ℤ :=
  ![(200, 254), (110, 254), (146, 56), (236, 116), (700, 754), (610, 754), (646, 556), (736, 616)]

theorem eight_triples : ∀ i j k, ∃ d, 3 ≤ cw eightPos eightCand (fun _ => 1) d [i, j, k] := by decide +kernel

/-- **Three candidates and `3/8`.** Against every set of at most three of the eight candidates some candidate captures at
least 3 of the 8 voters; the preferences are strict. -/
theorem triple_three_eighths :
    StrictPref (planePref (fun v => pt (eightPos v)) (fun i => pt (eightCand i))) ∧
      ∀ T : Finset (Fin 8), T.card ≤ 3 →
        ∃ d, 3 ≤ capture (planePref (fun v => pt (eightPos v)) (fun i => pt (eightCand i))) d T := by
  have hs : NoTies eightPos eightCand := by decide +kernel
  refine ⟨strict_of_noTies hs (near_self eightPos), fun T hT => ?_⟩
  obtain ⟨i, j, k, h⟩ := exists_triple_superset hT
  obtain ⟨d, hd⟩ := eight_triples i j k
  refine ⟨d, hd.trans ?_⟩
  rw [← capture_eq_cw hs (near_self eightPos) fiber_id]
  exact capture_anti (h.trans (by intro a; simp)) d

/-! ### Nine voters: the four quadrant candidates -/

/-- the nine voters -/
def ninePos : Fin 9 → ℤ × ℤ :=
  ![(102, -1), (-154, -5), (26, 74), (25, 79), (-10, 95), (-11, 88), (4, -146), (6, -156), (3, -150)]
/-- the eight candidates; candidate `i < 4` lies in the closed quadrant with number `i` -/
def nineCand : Fin 8 → ℤ × ℤ :=
  ![(122, 12), (-109, 0), (-29, -47), (19, -56), (118, 106), (-89, 67), (-16, -72), (24, -77)]

/-- `p` lies in the closed quadrant with number `i` at the point `o` -/
def InQuadrant (o p : ℝ × ℝ) (i : Fin 4) : Prop :=
  (if i = 0 ∨ i = 3 then o.1 ≤ p.1 else p.1 ≤ o.1) ∧ (if i = 0 ∨ i = 1 then o.2 ≤ p.2 else p.2 ≤ o.2)

/-- the same for integer points -/
def InQuadrantZ (o p : ℤ × ℤ) (i : Fin 4) : Prop :=
  (if i = 0 ∨ i = 3 then o.1 ≤ p.1 else p.1 ≤ o.1) ∧ (if i = 0 ∨ i = 1 then o.2 ≤ p.2 else p.2 ≤ o.2)

instance (o p : ℤ × ℤ) (i : Fin 4) : Decidable (InQuadrantZ o p i) := by unfold InQuadrantZ; infer_instance

theorem inQuadrant_pt (o p : ℤ × ℤ) (i : Fin 4) : InQuadrant (pt o) (pt p) i ↔ InQuadrantZ o p i := by
  unfold InQuadrant InQuadrantZ pt
  split_ifs <;> simp only [Int.cast_le]

theorem nine_quadrants : ∀ i : Fin 4, InQuadrantZ (4, -1) (nineCand (Fin.castLE (by decide) i)) i ∧
    ∀ j, j ≠ Fin.castLE (by decide) i → InQuadrantZ (4, -1) (nineCand j) i →
      dZ (4, -1) (nineCand (Fin.castLE (by decide) i)) < dZ (4, -1) (nineCand j) := by decide +kernel

theorem nine_triples : ∀ i j k : Fin 8, i.val < 4 → j.val < 4 → k.val < 4 →
    ∃ d, 5 ≤ cw ninePos nineCand (fun _ => 1) d [i, j, k] := by decide +kernel

/-- **The quadrant rule fails.** Nine voters, eight candidates, strict preferences; `(4, -1)` is the only median point;
candidate `i < 4` is the only nearest one to it in the closed quadrant `i`; and against any three (or fewer) of these four
candidates some candidate is preferred to all of them by at least 5 of the 9 voters, so none of these sets is a Condorcet
winning set. -/
theorem quadrant_rule_fails :
    StrictPref (planePref (fun v => pt (ninePos v)) (fun i => pt (nineCand i))) ∧
      (∀ m, IsMedianPoint (fun v => pt (ninePos v)) m ↔ m = pt (4, -1)) ∧
      (∀ i : Fin 4, InQuadrant (pt (4, -1)) (pt (nineCand (Fin.castLE (by decide) i))) i ∧
        ∀ j, j ≠ Fin.castLE (by decide) i → InQuadrant (pt (4, -1)) (pt (nineCand j)) i →
          l1 (pt (4, -1)) (pt (nineCand (Fin.castLE (by decide) i))) < l1 (pt (4, -1)) (pt (nineCand j))) ∧
      ∀ T : Finset (Fin 8), T ⊆ {0, 1, 2, 3} → T.card ≤ 3 →
        (∃ d, 5 ≤ capture (planePref (fun v => pt (ninePos v)) (fun i => pt (nineCand i))) d T) ∧
        ¬ CondorcetWinning (planePref (fun v => pt (ninePos v)) (fun i => pt (nineCand i))) T := by
  have hs : NoTies ninePos nineCand := by decide +kernel
  have hP := strict_of_noTies hs (near_self ninePos)
  refine ⟨hP, ?_, ?_, fun T hT h3 => ?_⟩
  · refine unique_median (near_self ninePos) fiber_id (4, -1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro v h; exact congrArg (Int.cast : ℤ → ℝ) h
    · intro v h; exact congrArg (Int.cast : ℤ → ℝ) h
    all_goals decide +kernel
  · intro i
    obtain ⟨h1, h2⟩ := nine_quadrants i
    refine ⟨(inQuadrant_pt _ _ _).2 h1, fun j hj h => ?_⟩
    rw [l1_pt, l1_pt]
    exact_mod_cast h2 j hj ((inQuadrant_pt _ _ _).1 h)
  · have h5 : ∃ d, 5 ≤ capture (planePref (fun v => pt (ninePos v)) (fun i => pt (nineCand i))) d T := by
      have : ∃ i j k : Fin 8, i.val < 4 ∧ j.val < 4 ∧ k.val < 4 ∧ T ⊆ {i, j, k} := by
        revert T; decide +kernel
      obtain ⟨i, j, k, hi, hj, hk, h⟩ := this
      obtain ⟨d, hd⟩ := nine_triples i j k hi hj hk
      refine ⟨d, hd.trans ?_⟩
      rw [← capture_eq_cw hs (near_self ninePos) fiber_id]
      exact capture_anti (h.trans (by intro a; simp)) d
    refine ⟨h5, fun h => ?_⟩
    obtain ⟨d, hd⟩ := h5
    have := (condorcetWinning_iff hP T).1 h d
    rw [Fintype.card_fin] at this
    omega

end Examples

end HH03

#print axioms HH03.condorcetWinning_iff
#print axioms HH03.six_six_elections
#print axioms HH03.six_six
#print axioms HH03.six_six_copies
#print axioms HH03.triple_three_eighths
#print axioms HH03.quadrant_rule_fails
