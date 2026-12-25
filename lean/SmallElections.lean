import Mathlib

/-!
Four voters, at most five voters, and planar elections of Condorcet dimension 3 for every even number of voters from 6 on.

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

section FourVoters

/-- at most one of four statements holds -/
def AtMostOne (p q r s : Prop) : Prop :=
  ¬ (p ∧ q) ∧ ¬ (p ∧ r) ∧ ¬ (p ∧ s) ∧ ¬ (q ∧ r) ∧ ¬ (q ∧ s) ∧ ¬ (r ∧ s)

theorem AtMostOne.mono {p q r s p' q' r' s' : Prop} (h : AtMostOne p q r s) (hp : p' → p) (hq : q' → q)
    (hr : r' → r) (hs : s' → s) : AtMostOne p' q' r' s' :=
  ⟨fun k => h.1 ⟨hp k.1, hq k.2⟩, fun k => h.2.1 ⟨hp k.1, hr k.2⟩, fun k => h.2.2.1 ⟨hp k.1, hs k.2⟩,
    fun k => h.2.2.2.1 ⟨hq k.1, hr k.2⟩, fun k => h.2.2.2.2.1 ⟨hq k.1, hs k.2⟩,
    fun k => h.2.2.2.2.2 ⟨hr k.1, hs k.2⟩⟩

theorem AtMostOne.swap34 {p q r s : Prop} (h : AtMostOne p q r s) : AtMostOne p q s r :=
  ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.2.1, h.2.2.2.1, fun k => h.2.2.2.2.2 k.symm⟩

theorem AtMostOne.swap24 {p q r s : Prop} (h : AtMostOne p q r s) : AtMostOne p s r q :=
  ⟨h.2.2.1, h.2.1, h.1, fun k => h.2.2.2.2.2 k.symm, fun k => h.2.2.2.2.1 k.symm, fun k => h.2.2.2.1 k.symm⟩

/-- Four voters are given by ranks `Z A B D` (smaller is better). The sets `{c | Z c < z}`, `{c | A c < A a}`,
`{c | B c < B b}`, `{c | D c < D d}` are pairwise disjoint, and `a`, `b`, `d` lie in the first one. Then some `s`, `t`
are such that every candidate is preferred to both by at most one voter. Induction on `z`. -/
theorem four_core {C : Type*} [Finite C] (Z : C → ℕ) (hZ : Function.Injective Z) (z : ℕ) :
    ∀ (A B D : C → ℕ), Function.Injective A → Function.Injective B → Function.Injective D →
    ∀ a b d : C, Z a < z → Z b < z → Z d < z →
    (∀ c, AtMostOne (Z c < z) (A c < A a) (B c < B b) (D c < D d)) →
    ∃ s t, ∀ c, AtMostOne (Z c < Z s ∧ Z c < Z t) (A c < A s ∧ A c < A t) (B c < B s ∧ B c < B t)
      (D c < D s ∧ D c < D t) := by
  induction z using Nat.strong_induction_on with
  | _ z ih =>
  -- the case in which the central voter likes `d` least
  have main : ∀ (A B D : C → ℕ), Function.Injective A → Function.Injective B → Function.Injective D →
      ∀ a b d : C, Z a < z → Z b < z → Z d < z → Z a < Z d → Z b < Z d →
      (∀ c, AtMostOne (Z c < z) (A c < A a) (B c < B b) (D c < D d)) →
      ∃ s t, ∀ c, AtMostOne (Z c < Z s ∧ Z c < Z t) (A c < A s ∧ A c < A t) (B c < B s ∧ B c < B t)
        (D c < D s ∧ D c < D t) := by
    intro A B D hA hB hD a b d ha hb hd had hbd h
    have hne : ({c | D d < D c ∧ (Z c < Z d ∨ A c < A a ∨ B c < B b)} : Set C).Nonempty := by
      refine ⟨a, ?_, .inl had⟩
      rcases Nat.lt_trichotomy (D d) (D a) with h1 | h1 | h1
      · exact h1
      · rw [hD h1] at had; omega
      · exact absurd ⟨ha, h1⟩ (h a).2.2.1
    obtain ⟨e, ⟨he1, he2⟩, he3⟩ := Set.exists_min_image _ D (Set.toFinite _) hne
    have hnew : ∀ c, AtMostOne (Z c < Z d) (A c < A a) (B c < B b) (D c < D e) := by
      intro c
      have h1 := h c
      have h2 : Z c < Z d → Z c < z := fun h3 => h3.trans hd
      have h3 : D c < D e → Z c < Z d ∨ A c < A a ∨ B c < B b → D c < D d ∨ c = d := by
        intro h4 h5
        rcases Nat.lt_trichotomy (D c) (D d) with h6 | h6 | h6
        · exact .inl h6
        · exact .inr (hD h6)
        · have := he3 c ⟨h6, h5⟩; omega
      have h4 : c = d → ¬ Z c < Z d ∧ ¬ A c < A a ∧ ¬ B c < B b := by
        rintro rfl
        exact ⟨lt_irrefl _, fun h5 => h1.1 ⟨hd, h5⟩, fun h5 => h1.2.1 ⟨hd, h5⟩⟩
      refine ⟨fun k => h1.1 ⟨h2 k.1, k.2⟩, fun k => h1.2.1 ⟨h2 k.1, k.2⟩, fun k => ?_, fun k => h1.2.2.2.1 k,
        fun k => ?_, fun k => ?_⟩
      · rcases h3 k.2 (.inl k.1) with h5 | h5
        · exact h1.2.2.1 ⟨h2 k.1, h5⟩
        · exact (h4 h5).1 k.1
      · rcases h3 k.2 (.inr (.inl k.1)) with h5 | h5
        · exact h1.2.2.2.2.1 ⟨k.1, h5⟩
        · exact (h4 h5).2.1 k.1
      · rcases h3 k.2 (.inr (.inr k.1)) with h5 | h5
        · exact h1.2.2.2.2.2 ⟨k.1, h5⟩
        · exact (h4 h5).2.2 k.1
    rcases he2 with h1 | h1 | h1
    · exact ih (Z d) hd A B D hA hB hD a b e had hbd h1 hnew
    · exact ⟨e, b, fun c => (hnew c).mono (fun k => k.2.trans hbd) (fun k => k.1.trans h1) (fun k => k.2)
        (fun k => k.1)⟩
    · exact ⟨e, a, fun c => (hnew c).mono (fun k => k.2.trans had) (fun k => k.2) (fun k => k.1.trans h1)
        (fun k => k.1)⟩
  intro A B D hA hB hD a b d ha hb hd h
  have hs : ∀ c, Z c < Z a → Z c < z := fun c h1 => h1.trans ha
  by_cases hab : a = b
  · subst hab
    exact ⟨a, d, fun c => (h c).mono (fun k => hs c k.1) (fun k => k.1) (fun k => k.1) (fun k => k.2)⟩
  by_cases hadd : a = d
  · subst hadd
    exact ⟨a, b, fun c => (h c).mono (fun k => hs c k.1) (fun k => k.1) (fun k => k.2) (fun k => k.1)⟩
  by_cases hbd : b = d
  · subst hbd
    exact ⟨a, b, fun c => (h c).mono (fun k => hs c k.1) (fun k => k.1) (fun k => k.2) (fun k => k.2)⟩
  have n1 : Z a ≠ Z b := fun h => hab (hZ h)
  have n2 : Z a ≠ Z d := fun h => hadd (hZ h)
  have n3 : Z b ≠ Z d := fun h => hbd (hZ h)
  by_cases c1 : Z a < Z d ∧ Z b < Z d
  · exact main A B D hA hB hD a b d ha hb hd c1.1 c1.2 h
  by_cases c2 : Z a < Z b ∧ Z d < Z b
  · obtain ⟨s, t, h1⟩ := main A D B hA hD hB a d b ha hd hb c2.1 c2.2 (fun c => (h c).swap34)
    exact ⟨s, t, fun c => (h1 c).swap34⟩
  · obtain ⟨s, t, h1⟩ := main D B A hD hB hA d b a hd hb ha (by omega) (by omega) (fun c => (h c).swap24)
    exact ⟨s, t, fun c => (h1 c).swap24⟩

/-- a strict ranking of a finite set is given by ranks -/
theorem exists_rank {C : Type*} [Finite C] (r : C → C → Prop) (hr : IsStrictTotalOrder C r) :
    ∃ f : C → ℕ, Function.Injective f ∧ ∀ a b, r a b ↔ f a < f b := by
  classical
  have := Fintype.ofFinite C
  have hlt : ∀ a b, r a b → (univ.filter fun c => r c a).card < (univ.filter fun c => r c b).card := by
    intro a b h
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, by simpa using h, by simpa using irrefl_of r a⟩
    · intro c hc
      simp only [mem_filter, mem_univ, true_and] at hc ⊢
      exact trans_of r hc h
  have hiff : ∀ a b, r a b ↔ (univ.filter fun c => r c a).card < (univ.filter fun c => r c b).card := by
    intro a b
    refine ⟨hlt a b, fun h => ?_⟩
    rcases trichotomous_of r a b with h1 | h1 | h1
    · exact h1
    · subst h1; exact absurd h (lt_irrefl _)
    · exact absurd h (hlt b a h1).asymm
  refine ⟨fun a => (univ.filter fun c => r c a).card, ?_, hiff⟩
  intro a b h
  rcases trichotomous_of r a b with h1 | h1 | h1
  · exact absurd h (hlt a b h1).ne
  · exact h1
  · exact absurd h (hlt b a h1).ne'

/-- four strict rankings of a finite nonempty set, not necessarily different -/
theorem four_rankings {C : Type*} [Finite C] [Nonempty C] (r : Fin 4 → C → C → Prop)
    (hr : ∀ i, IsStrictTotalOrder C (r i)) :
    ∃ s t, ∀ c, AtMostOne (r 0 c s ∧ r 0 c t) (r 1 c s ∧ r 1 c t) (r 2 c s ∧ r 2 c t) (r 3 c s ∧ r 3 c t) := by
  choose f hf hr' using fun i => exists_rank (r i) (hr i)
  obtain ⟨m, hm⟩ := Finite.exists_max (f 0)
  obtain ⟨a, ha⟩ := Finite.exists_min (f 1)
  obtain ⟨b, hb⟩ := Finite.exists_min (f 2)
  obtain ⟨d, hd⟩ := Finite.exists_min (f 3)
  have := four_core (f 0) (hf 0) (f 0 m + 1) (f 1) (f 2) (f 3) (hf 1) (hf 2) (hf 3) a b d
    (Nat.lt_succ_of_le (hm a)) (Nat.lt_succ_of_le (hm b)) (Nat.lt_succ_of_le (hm d)) (by
      intro c
      have := ha c; have := hb c; have := hd c
      unfold AtMostOne; omega)
  simpa only [hr'] using this

variable {V C : Type*} [Fintype V]

theorem exists_two_superset [Finite C] (hC : 2 ≤ Nat.card C) (s t : C) :
    ∃ T : Finset C, T.card = 2 ∧ s ∈ T ∧ t ∈ T := by
  classical
  by_cases h : s = t
  · subst h
    have : Nontrivial C := Finite.one_lt_card_iff_nontrivial.1 hC
    obtain ⟨u, hu⟩ := exists_ne s
    exact ⟨{s, u}, Finset.card_pair hu.symm, by simp, by simp⟩
  · exact ⟨{s, t}, Finset.card_pair h, by simp, by simp⟩

/-- **Four voters.** Every election with four voters who rank strictly a finite set of at least two candidates has a pair
`T` such that every candidate is preferred to both members of `T` by at most one voter. -/
theorem four_voters [Finite C] (hV : Fintype.card V = 4) (hC : 2 ≤ Nat.card C) (P : V → C → C → Prop)
    (hP : StrictPref P) : ∃ T : Finset C, T.card = 2 ∧ ∀ d, capture P d T ≤ 1 := by
  classical
  have : Nonempty C := (Nat.card_pos_iff.1 (by omega)).1
  let e : Fin 4 ≃ V := (Fintype.equivFinOfCardEq hV).symm
  obtain ⟨s, t, h⟩ := four_rankings (fun i => P (e i)) (fun i => hP (e i))
  obtain ⟨T, hT, hs, ht⟩ := exists_two_superset hC s t
  refine ⟨T, hT, fun d => ?_⟩
  unfold capture
  rw [Finset.card_le_one]
  intro u hu v hv
  simp only [mem_filter, mem_univ, true_and] at hu hv
  obtain ⟨i, rfl⟩ := e.surjective u
  obtain ⟨j, rfl⟩ := e.surjective v
  have h1 := h d
  have u1 := hu s hs; have u2 := hu t ht; have v1 := hv s hs; have v2 := hv t ht
  unfold AtMostOne at h1
  congr 1
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp_all)

/-- **At most five voters.** Every election with at least one and at most five voters who rank strictly a finite set of at
least two candidates has a pair `T` such that every candidate is preferred to both members of `T` by fewer than half of the
voters. -/
theorem at_most_five_voters [Finite C] (hV0 : 0 < Fintype.card V) (hV : Fintype.card V ≤ 5) (hC : 2 ≤ Nat.card C)
    (P : V → C → C → Prop) (hP : StrictPref P) :
    ∃ T : Finset C, T.card = 2 ∧ ∀ d, 2 * capture P d T < Fintype.card V := by
  classical
  have : Nonempty C := (Nat.card_pos_iff.1 (by omega)).1
  -- it is enough to have four voters, repetitions allowed, such that the voters counted at most once suffice
  have red : ∀ g : Fin 4 → V, (∀ S : Finset V,
      (∀ i j, i ≠ j → ¬ (g i ∈ S ∧ g j ∈ S)) → 2 * S.card < Fintype.card V) →
      ∃ T : Finset C, T.card = 2 ∧ ∀ d, 2 * capture P d T < Fintype.card V := by
    intro g hg
    obtain ⟨s, t, h⟩ := four_rankings (fun i => P (g i)) (fun i => hP (g i))
    obtain ⟨T, hT, hs, ht⟩ := exists_two_superset hC s t
    refine ⟨T, hT, fun d => hg _ ?_⟩
    rintro i j hij ⟨hu, hv⟩
    simp only [mem_filter, mem_univ, true_and] at hu hv
    have h1 := h d
    have u1 := hu s hs; have u2 := hu t ht; have v1 := hv s hs; have v2 := hv t ht
    unfold AtMostOne at h1
    fin_cases i <;> fin_cases j <;> simp_all
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have key : ∀ n, 0 < n → n ≤ 5 → ∃ g : Fin 4 → Fin n, ∀ S : Finset (Fin n),
      (∀ i j, i ≠ j → ¬ (g i ∈ S ∧ g j ∈ S)) → 2 * S.card < n := by
    intro n h0 h5
    interval_cases n
    · exact ⟨![0, 0, 0, 0], by decide +kernel⟩
    · exact ⟨![0, 0, 1, 1], by decide +kernel⟩
    · exact ⟨![0, 1, 2, 2], by decide +kernel⟩
    · exact ⟨![0, 1, 2, 3], by decide +kernel⟩
    · exact ⟨![0, 1, 2, 3], by decide +kernel⟩
  obtain ⟨g, hg⟩ := key _ hV0 hV
  refine red (fun i => e (g i)) (fun S hS => ?_)
  have := hg (S.map e.symm.toEmbedding) (by
    intro i j hij h
    apply hS i j hij
    simpa [Finset.mem_map_equiv] using h)
  simpa using this

/-- With at most five voters a Condorcet winning set of at most two candidates exists. -/
theorem condorcetDim_le_two [Finite C] [Nonempty C] (hV0 : 0 < Fintype.card V) (hV : Fintype.card V ≤ 5)
    (P : V → C → C → Prop) (hP : StrictPref P) {k : ℕ} (hk : CondorcetDim P k) : k ≤ 2 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.1 hV0
  by_cases hC : 2 ≤ Nat.card C
  · obtain ⟨T, hT, h⟩ := at_most_five_voters hV0 hV hC P hP
    exact hk.2 ⟨T, hT, (condorcetWinning_iff hP T).2 h⟩
  · have := Fintype.ofFinite C
    rw [Nat.card_eq_fintype_card] at hC
    refine le_trans (hk.2 ⟨univ, rfl, fun d hd => absurd (mem_univ d) hd⟩) ?_
    rw [card_univ]; omega

/-- **Theorem B(ii) with the winning set.** With 1 to 5 voters and strict rankings some set of at most two candidates is a
Condorcet winning set; so the Condorcet dimension exists and is at most 2. -/
theorem exists_dim_le_two [Finite C] [Nonempty C] (hV0 : 0 < Fintype.card V) (hV : Fintype.card V ≤ 5)
    (P : V → C → C → Prop) (hP : StrictPref P) :
    (∃ T : Finset C, T.card ≤ 2 ∧ CondorcetWinning P T) ∧ ∃ k, CondorcetDim P k ∧ k ≤ 2 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.1 hV0
  have hex : ∃ T : Finset C, T.card ≤ 2 ∧ CondorcetWinning P T := by
    by_cases hC : 2 ≤ Nat.card C
    · obtain ⟨T, hT, h⟩ := at_most_five_voters hV0 hV hC P hP
      exact ⟨T, hT.le, (condorcetWinning_iff hP T).2 h⟩
    · have := Fintype.ofFinite C
      rw [Nat.card_eq_fintype_card] at hC
      exact ⟨univ, by rw [card_univ]; omega, fun d hd => absurd (mem_univ d) hd⟩
  refine ⟨hex, ?_⟩
  obtain ⟨T, hT, hw⟩ := hex
  have hne : ∃ m, ∃ T : Finset C, T.card = m ∧ CondorcetWinning P T := ⟨T.card, T, rfl, hw⟩
  refine ⟨Nat.find hne, ⟨Nat.find_spec hne, fun j hj => Nat.find_min' hne hj⟩, ?_⟩
  exact (Nat.find_min' hne ⟨T, rfl, hw⟩).trans hT

end FourVoters

section EvenElections

variable {V : Type*} [Fintype V] {x : V → ℝ × ℝ}

/-- the seven candidates -/
def evenCand : Fin 7 → ℤ × ℤ := ![(0, 77), (31, 118), (54, 22), (99, 88), (40, 21), (118, 78), (80, 4)]

/-- the eight positions of the voters -/
def evenPos : Fin 8 → ℤ × ℤ :=
  ![(119, 24), (59, 0), (60, 63), (78, 80), (78, 148), (33, 61), (61, 70), (48, 77)]

/-- 6 voters -/
def W6 : Fin 8 → ℕ := ![0, 1, 1, 1, 1, 1, 0, 1]
/-- 8 voters -/
def W8 : Fin 8 → ℕ := ![1, 1, 0, 1, 1, 2, 1, 1]
/-- 10 voters -/
def W10 : Fin 8 → ℕ := ![1, 1, 1, 2, 1, 2, 0, 2]

/-- For every pair one challenger has at least 3 of 6, 4 of 8 and 5 of 10 voters. -/
theorem even_challengers : ∀ i j, ∃ d, 3 ≤ cw evenPos evenCand W6 d [i, j] ∧ 4 ≤ cw evenPos evenCand W8 d [i, j] ∧
    5 ≤ cw evenPos evenCand W10 d [i, j] := by decide +kernel

/-- Against the candidates 0, 2, 3 nobody has more than 1 of 6, 2 of 8 and 2 of 10 voters. -/
theorem even_triple : ∀ d, cw evenPos evenCand W6 d [0, 2, 3] ≤ 1 ∧ cw evenPos evenCand W8 d [0, 2, 3] ≤ 2 ∧
    cw evenPos evenCand W10 d [0, 2, 3] ≤ 2 := by decide +kernel

theorem even_noTies : NoTies evenPos evenCand := by decide +kernel

/-- the three kinds of multiplicities -/
def EvenWeights (w : Fin 8 → ℕ) : Prop :=
  (∃ a, 1 ≤ a ∧ ∀ p, w p = a * W6 p) ∨ (∃ a, ∀ p, w p = a * W6 p + W8 p) ∨ (∃ a, ∀ p, w p = a * W6 p + W10 p)

/-- **Explicit elections.** Voters at the eight positions, or at distance less than `1/2` from them, with multiplicities
`a W6` (`a ≥ 1`), `a W6 + W8` or `a W6 + W10`, rank the seven candidates strictly, and the Condorcet dimension is 3. -/
theorem even_elections {w : Fin 8 → ℕ} (hw' : EvenWeights w) {π : V → Fin 8}
    (hx : ∀ v, l1 (x v) (pt (evenPos (π v))) < 1 / 2) (hw : ∀ p, (univ.filter fun v => π v = p).card = w p) :
    StrictPref (planePref x (fun i => pt (evenCand i))) ∧
      CondorcetDim (planePref x (fun i => pt (evenCand i))) 3 := by
  refine ⟨strict_of_noTies even_noTies hx, ?_⟩
  have hc : Fintype.card V = ∑ p, w p := by
    rw [← card_univ, Finset.card_eq_sum_card_fiberwise (f := π) (t := univ) (fun _ _ => Finset.mem_coe.2 (mem_univ _))]
    exact Finset.sum_congr rfl fun p _ => hw p
  have s6 : ∑ p, W6 p = 6 := by decide +kernel
  have s8 : ∑ p, W8 p = 8 := by decide +kernel
  have s10 : ∑ p, W10 p = 10 := by decide +kernel
  have hi : (0 : Fin 7) ≠ 2 ∧ (0 : Fin 7) ≠ 3 ∧ (2 : Fin 7) ≠ 3 := by decide
  rcases hw' with ⟨a, ha, h⟩ | ⟨a, h⟩ | ⟨a, h⟩
  · have hw0 : w = fun p => a * W6 p + (0 : Fin 8 → ℕ) p := funext fun p => by simp [h]
    have z : ∀ d T, cw evenPos evenCand (0 : Fin 8 → ℕ) d T = 0 := fun d T => by simp [cw]
    subst hw0
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, s6] at hc
    simp only [Pi.zero_apply, Finset.sum_const_zero] at hc
    refine dim_three even_noTies hx hw (by omega) (fun i j => ?_) 0 2 3 hi (fun d => ?_)
    · obtain ⟨d, h1, -, -⟩ := even_challengers i j
      refine ⟨d, ?_⟩
      rw [cw_add, z]; have := Nat.mul_le_mul_left a h1; omega
    · have h1 := (even_triple d).1
      rw [cw_add, z]; have := Nat.mul_le_mul_left a h1; omega
  · have hw0 : w = fun p => a * W6 p + W8 p := funext h
    subst hw0
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, s6, s8] at hc
    refine dim_three even_noTies hx hw (by omega) (fun i j => ?_) 0 2 3 hi (fun d => ?_)
    · obtain ⟨d, h1, h2, -⟩ := even_challengers i j
      refine ⟨d, ?_⟩
      rw [cw_add]; have := Nat.mul_le_mul_left a h1; omega
    · obtain ⟨h1, h2, -⟩ := even_triple d
      rw [cw_add]; have := Nat.mul_le_mul_left a h1; omega
  · have hw0 : w = fun p => a * W6 p + W10 p := funext h
    subst hw0
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, s6, s10] at hc
    refine dim_three even_noTies hx hw (by omega) (fun i j => ?_) 0 2 3 hi (fun d => ?_)
    · obtain ⟨d, h1, -, h2⟩ := even_challengers i j
      refine ⟨d, ?_⟩
      rw [cw_add]; have := Nat.mul_le_mul_left a h1; omega
    · obtain ⟨h1, -, h2⟩ := even_triple d
      rw [cw_add]; have := Nat.mul_le_mul_left a h1; omega

/-- **All even numbers of voters.** For every even `n ≥ 6` there are `n` voters at different points of the plane who rank the
seven candidates strictly by city-block distance, such that the Condorcet dimension is exactly 3. -/
theorem all_even_dim_three (n : ℕ) (hn : Even n) (h6 : 6 ≤ n) :
    ∃ voter : Fin n → ℝ × ℝ, Function.Injective voter ∧
      StrictPref (planePref voter (fun i => pt (evenCand i))) ∧
      CondorcetDim (planePref voter (fun i => pt (evenCand i))) 3 := by
  have s6 : ∑ p, W6 p = 6 := by decide +kernel
  have s8 : ∑ p, W8 p = 8 := by decide +kernel
  have s10 : ∑ p, W10 p = 10 := by decide +kernel
  have : ∃ w, EvenWeights w ∧ ∑ p, w p = n := by
    obtain ⟨m, rfl⟩ := hn
    have h : (∃ a, 1 ≤ a ∧ m + m = a * 6) ∨ (∃ a, m + m = a * 6 + 8) ∨ (∃ a, m + m = a * 6 + 10) := by
      have : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
      rcases this with h | h | h
      · exact .inl ⟨m / 3, by omega, by omega⟩
      · exact .inr (.inl ⟨m / 3 - 1, by omega⟩)
      · exact .inr (.inr ⟨m / 3 - 1, by omega⟩)
    rcases h with ⟨a, ha, h⟩ | ⟨a, h⟩ | ⟨a, h⟩
    · exact ⟨fun p => a * W6 p, .inl ⟨a, ha, fun _ => rfl⟩, by rw [← Finset.mul_sum, s6, h]⟩
    · exact ⟨fun p => a * W6 p + W8 p, .inr (.inl ⟨a, fun _ => rfl⟩),
        by rw [Finset.sum_add_distrib, ← Finset.mul_sum, s6, s8, h]⟩
    · exact ⟨fun p => a * W6 p + W10 p, .inr (.inr ⟨a, fun _ => rfl⟩),
        by rw [Finset.sum_add_distrib, ← Finset.mul_sum, s6, s10, h]⟩
  obtain ⟨w, hw, hsum⟩ := this
  obtain ⟨x, π, h1, h2, h3⟩ := exists_voters evenPos (by decide +kernel) w hsum
  exact ⟨x, h1, even_elections hw h2 h3⟩

/-- **Six is the least number of voters.** Every election with strict rankings, at least one voter and Condorcet dimension
at least 3 has at least 6 voters. -/
theorem six_le_of_dim_three {V C : Type*} [Fintype V] [Finite C] [Nonempty C] (h0 : 0 < Fintype.card V)
    (P : V → C → C → Prop) (hP : StrictPref P) {k : ℕ} (hk : CondorcetDim P k) (h3 : 3 ≤ k) : 6 ≤ Fintype.card V := by
  by_contra h
  have := condorcetDim_le_two h0 (by omega) P hP hk
  omega

/-- For even `n > 0` an election in the city-block plane with `n` voters, strict preferences and Condorcet dimension 3
exists if and only if `n ≥ 6`. -/
theorem even_dim_three_iff (n : ℕ) (hn : Even n) (h0 : 0 < n) :
    (∃ (m : ℕ) (cand : Fin m → ℝ × ℝ) (voter : Fin n → ℝ × ℝ),
      StrictPref (planePref voter cand) ∧ CondorcetDim (planePref voter cand) 3) ↔ 6 ≤ n := by
  constructor
  · rintro ⟨m, cand, voter, hP, hk⟩
    obtain ⟨T, hT, -⟩ := hk.1
    have hm : Nonempty (Fin m) := by
      obtain ⟨a, -⟩ := Finset.card_pos.1 (by omega : 0 < T.card)
      exact ⟨a⟩
    simpa using six_le_of_dim_three (by simpa using h0) _ hP hk le_rfl
  · intro h6
    obtain ⟨voter, -, h1, h2⟩ := all_even_dim_three n hn h6
    exact ⟨7, _, voter, h1, h2⟩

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

/-- The images under `rot` do the same for the maximum distance. -/
theorem all_even_dim_three_max (n : ℕ) (hn : Even n) (h6 : 6 ≤ n) :
    ∃ voter : Fin n → ℝ × ℝ, Function.Injective voter ∧
      StrictPref (fun v a b => linf (voter v) (rot (pt (evenCand a))) < linf (voter v) (rot (pt (evenCand b)))) ∧
      CondorcetDim
        (fun v a b => linf (voter v) (rot (pt (evenCand a))) < linf (voter v) (rot (pt (evenCand b)))) 3 := by
  obtain ⟨voter, h1, h2, h3⟩ := all_even_dim_three n hn h6
  refine ⟨fun v => rot (voter v), ?_, ?_, ?_⟩
  · intro u v h
    apply h1
    have a1 : (voter u).1 + (voter u).2 = (voter v).1 + (voter v).2 := congrArg Prod.fst h
    have a2 : (voter u).1 - (voter u).2 = (voter v).1 - (voter v).2 := congrArg Prod.snd h
    exact Prod.ext (by linarith) (by linarith)
  · simp only [linf_rot]; exact h2
  · simp only [linf_rot]; exact h3

/-- For even `n > 0` an election in the plane with the maximum distance, with `n` voters, strict preferences and
Condorcet dimension 3, exists if and only if `n ≥ 6`. -/
theorem even_dim_three_iff_max (n : ℕ) (hn : Even n) (h0 : 0 < n) :
    (∃ (m : ℕ) (cand : Fin m → ℝ × ℝ) (voter : Fin n → ℝ × ℝ),
      StrictPref (fun v a b => linf (voter v) (cand a) < linf (voter v) (cand b)) ∧
      CondorcetDim (fun v a b => linf (voter v) (cand a) < linf (voter v) (cand b)) 3) ↔ 6 ≤ n := by
  constructor
  · rintro ⟨m, cand, voter, hP, hk⟩
    obtain ⟨T, hT, -⟩ := hk.1
    have hm : Nonempty (Fin m) := by
      obtain ⟨a, -⟩ := Finset.card_pos.1 (by omega : 0 < T.card)
      exact ⟨a⟩
    simpa using six_le_of_dim_three (by simpa using h0) _ hP hk le_rfl
  · intro h6
    obtain ⟨voter, -, h1, h2⟩ := all_even_dim_three_max n hn h6
    exact ⟨7, fun a => rot (pt (evenCand a)), voter, h1, h2⟩

end EvenElections

end HH03

#print axioms HH03.condorcetWinning_iff
#print axioms HH03.four_core
#print axioms HH03.four_voters
#print axioms HH03.at_most_five_voters
#print axioms HH03.condorcetDim_le_two
#print axioms HH03.l1_near
#print axioms HH03.even_elections
#print axioms HH03.all_even_dim_three
#print axioms HH03.six_le_of_dim_three
#print axioms HH03.even_dim_three_iff
#print axioms HH03.linf_rot
#print axioms HH03.all_even_dim_three_max
#print axioms HH03.exists_dim_le_two
#print axioms HH03.even_dim_three_iff_max
