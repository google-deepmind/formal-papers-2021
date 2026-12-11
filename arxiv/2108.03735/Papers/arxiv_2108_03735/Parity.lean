module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: León Bohn, Christof Löding, "Constructing
   deterministic $\omega$-automata from examples by an extension of the RPNI algorithm",
   arXiv:2108.03735 (v1), https://arxiv.org/abs/2108.03735. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2108_03735.Basic

/-!
# Theorem 4: Parity consistency (`ParityCons`, Lemmas 2, 16–19)

The Zielonka path `Z₀ ⊇ Z₁ ⊇ …` of Algorithm 1 is the sequence `zs H σ₀`, defined for *all*
`i`: `Z₀ = Q × Σ` and `Z_{i+1}` is the union of all subsets of `Zᵢ` classified `1 - σᵢ`.
The algorithm succeeds iff some `Zₙ = ∅` and fails otherwise (the sequence is then
stationary at some nonempty `Zᵢ`).  Classifications: `true` = positive (paper's `0`).
-/

public section

namespace Papers.arxiv_2108_03735

namespace PartialCond
variable {α : Type*}

/-- Classification `σᵢ` of `Zᵢ`: alternates, starting with `σ₀`. -/
@[expose] def sg (σ0 : Bool) (i : ℕ) : Bool := if Even i then σ0 else !σ0

/-- The sets `Zᵢ` of `ParityCons`. -/
@[expose] def zs (H : PartialCond α) (σ0 : Bool) : ℕ → Set α
  | 0 => Set.univ
  | i + 1 => ⋃₀ {X | X ⊆ zs H σ0 i ∧ X ∈ H.cls (!sg σ0 i)}

/-- Smallest priority produced for a Zielonka path of length `n`: even iff `σ₀` positive. -/
@[expose] def base (σ0 : Bool) : ℕ := cond σ0 0 1

open Classical in
/-- The parity function read off the Zielonka path: `κ(x) = base + max {i | x ∈ Zᵢ}`. -/
@[expose] noncomputable def kappa (H : PartialCond α) (σ0 : Bool) (n : ℕ) (x : α) : ℕ :=
  base σ0 + Nat.findGreatest (fun i => x ∈ zs H σ0 i) (n - 1)

open Classical in
/-- `ParityCons` for a partial condition with `Q × Σ ∈ cls σ₀`. -/
@[expose] noncomputable def parityAux (H : PartialCond α) (σ0 : Bool) : Option (α → ℕ) :=
  if h : ∃ n, zs H σ0 n = ∅ then some (kappa H σ0 (Nat.find h)) else none

variable (H : PartialCond α) (σ0 : Bool)

lemma sg_succ (i : ℕ) : sg σ0 (i + 1) = !sg σ0 i := by
  unfold sg; by_cases h : Even i <;> simp [h, Nat.even_add_one]

lemma zs_succ (i : ℕ) :
    zs H σ0 (i + 1) = ⋃₀ {X | X ⊆ zs H σ0 i ∧ X ∈ H.cls (!sg σ0 i)} := rfl

lemma zs_succ_subset (i : ℕ) : zs H σ0 (i + 1) ⊆ zs H σ0 i :=
  Set.sUnion_subset fun _ hX => hX.1

lemma zs_anti : Antitone (zs H σ0) := antitone_nat_of_succ_le (zs_succ_subset H σ0)

variable {H σ0}

lemma mem_cls_or {X : Set α} (hX : X ∈ H.all) (b : Bool) : X ∈ H.cls b ∨ X ∈ H.cls (!b) := by
  cases b <;> simp_all [PartialCond.all, PartialCond.cls, or_comm]

/-- `Zᵢ` is the union of its `σᵢ`-classified subsets (needs `Q × Σ ∈ cls σ₀`). -/
lemma zs_eq_sUnion (hu : Set.univ ∈ H.cls σ0) (i : ℕ) :
    zs H σ0 i = ⋃₀ {X | X ⊆ zs H σ0 i ∧ X ∈ H.cls (sg σ0 i)} := by
  refine Set.Subset.antisymm ?_ (Set.sUnion_subset fun X hX => hX.1)
  cases i with
  | zero => exact fun x _ => ⟨Set.univ, ⟨subset_rfl, by simpa [sg] using hu⟩, trivial⟩
  | succ i =>
    intro x hx
    obtain ⟨X, hX, hxX⟩ := (show x ∈ ⋃₀ {X | X ⊆ zs H σ0 i ∧ X ∈ H.cls (!sg σ0 i)} from hx)
    exact ⟨X, ⟨Set.subset_sUnion_of_mem
      (show X ∈ {X | X ⊆ zs H σ0 i ∧ X ∈ H.cls (!sg σ0 i)} from hX),
      by rw [sg_succ]; exact hX.2⟩, hxX⟩

/-! ### Lemma 2 -/

lemma exists_argmin (κ : α → ℕ) {Y : Set α} (hY : Y.Nonempty) : ∃ p ∈ Y, ∀ q ∈ Y, κ p ≤ κ q := by
  obtain ⟨m, ⟨p, hp, rfl⟩, hm⟩ := WellFounded.has_min wellFounded_lt (κ '' Y) (hY.image κ)
  exact ⟨p, hp, fun q hq => not_lt.1 (hm _ ⟨q, hq, rfl⟩)⟩

lemma parity_sat_iff {κ : α → ℕ} {Y : Set α} {p : α} (hp : p ∈ Y) (hmin : ∀ q ∈ Y, κ p ≤ κ q) :
    ParitySat κ Y ↔ Even (κ p) := by
  refine ⟨fun ⟨p', hp', he, hm⟩ => ?_, fun he => ⟨p, hp, he, hmin⟩⟩
  rwa [le_antisymm (hm p hp) (hmin p' hp')] at he

/-- Lemma 2 (for arbitrary families of positive and negative sets). -/
theorem no_parity_of_union_eq {A B : Set (Set α)} (hA : A ⊆ H.pos) (hB : B ⊆ H.neg)
    (heq : ⋃₀ A = ⋃₀ B) (hne : (⋃₀ A).Nonempty) (κ : α → ℕ) : ¬ H.Fits (ParitySat κ) := by
  rintro ⟨hpos, hneg⟩
  obtain ⟨x, hxU, hmin⟩ := exists_argmin κ hne
  obtain ⟨Y, hY, hxY⟩ := hxU
  have h1 := (parity_sat_iff hxY fun q hq => hmin q ⟨Y, hY, hq⟩).1 (hpos Y (hA hY))
  have hxU' : x ∈ ⋃₀ B := heq ▸ (⟨Y, hY, hxY⟩ : x ∈ ⋃₀ A)
  obtain ⟨Y', hY', hxY'⟩ := hxU'
  exact hneg Y' (hB hY') <|
    (parity_sat_iff hxY' fun q hq => hmin q (heq ▸ (⟨Y', hY', hq⟩ : q ∈ ⋃₀ B))).2 h1

/-! ### Lemma 16: soundness -/

open Classical in
lemma lvl_eq {n k : ℕ} {x : α} (hk : k < n) (hx : x ∈ zs H σ0 k) (hx' : x ∉ zs H σ0 (k + 1)) :
    Nat.findGreatest (fun i => x ∈ zs H σ0 i) (n - 1) = k := by
  rw [Nat.findGreatest_eq_iff]
  exact ⟨by omega, fun _ => hx, fun j hj _ hjx => hx' (zs_anti H σ0 hj hjx)⟩

open Classical in
lemma kappa_fits (hcons : H.Consistent) (hne : ∀ X ∈ H.all, X.Nonempty) {n : ℕ}
    (hn : zs H σ0 n = ∅) : H.Fits (ParitySat (kappa H σ0 n)) := by
  have key : ∀ X ∈ H.all, ∃ i, X ∈ H.cls (sg σ0 i) ∧
      (ParitySat (kappa H σ0 n) X ↔ sg σ0 i = true) := by
    intro X hX
    obtain ⟨x0, hx0⟩ := hne X hX
    have hex : ∃ j, ¬ X ⊆ zs H σ0 j := ⟨n, fun h => by simpa [hn] using h hx0⟩
    have hj := Nat.find_spec hex
    have hjmin := fun m => Nat.find_min hex (m := m)
    obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h0 => hj ?_
      rw [h0]; exact fun _ _ => trivial
    rw [hi] at hj
    have hXi : X ⊆ zs H σ0 i := by
      have := hjmin i (by omega); simpa using this
    have hcl : X ∈ H.cls (sg σ0 i) := by
      rcases mem_cls_or hX (sg σ0 i) with h | h
      · exact h
      · exact absurd (Set.subset_sUnion_of_mem
          (show X ∈ {X | X ⊆ zs H σ0 i ∧ X ∈ H.cls (!sg σ0 i)} from ⟨hXi, h⟩)) hj
    have hin : i < n := by
      by_contra hni
      have := zs_anti H σ0 (not_lt.1 hni) (hXi hx0)
      simp [hn] at this
    obtain ⟨x, hxX, hx'⟩ := Set.not_subset.1 hj
    have hkx : kappa H σ0 n x = base σ0 + i := by
      unfold kappa; rw [lvl_eq hin (hXi hxX) hx']
    have hmin : ∀ y ∈ X, kappa H σ0 n x ≤ kappa H σ0 n y := fun y hy => by
      rw [hkx]; unfold kappa
      exact Nat.add_le_add_left (Nat.le_findGreatest (by omega) (hXi hy)) _
    refine ⟨i, hcl, ?_⟩
    rw [parity_sat_iff hxX hmin, hkx]
    unfold base sg
    cases σ0 <;> by_cases hi : Even i <;> simp [hi, Nat.even_add_one, Nat.even_add]
  refine ⟨fun X hX => ?_, fun X hX hsat => ?_⟩
  · obtain ⟨i, hcl, hiff⟩ := key X (Or.inl hX)
    refine hiff.2 ?_
    by_contra hb
    have : sg σ0 i = false := by simpa using hb
    rw [this] at hcl
    exact Set.disjoint_left.1 hcons hX hcl
  · obtain ⟨i, hcl, hiff⟩ := key X (Or.inr hX)
    have : sg σ0 i = true := hiff.1 hsat
    rw [this] at hcl
    exact Set.disjoint_left.1 hcons hcl hX

/-! ### Lemma 17: premature termination -/

lemma exists_stationary (hfin : H.all.Finite) (hu : Set.univ ∈ H.cls σ0) :
    ∃ i, zs H σ0 (i + 1) = zs H σ0 i := by
  by_contra hne
  push Not at hne
  have hanti : StrictAnti (zs H σ0) :=
    strictAnti_nat_of_succ_lt fun i => (zs_succ_subset H σ0 i).ssubset_of_ne (hne i)
  have hmem : ∀ i, zs H σ0 i ∈ (fun A : Set (Set α) => ⋃₀ A) '' {A | A ⊆ H.all} := by
    intro i
    cases i with
    | zero =>
      refine ⟨{Set.univ}, ?_, by simp [zs]⟩
      intro X hX
      cases σ0 <;> simp_all [PartialCond.all, PartialCond.cls]
    | succ i =>
      exact ⟨_, fun X hX => by
        obtain ⟨_, h⟩ := hX
        cases hb : sg σ0 i <;> simp_all [PartialCond.all, PartialCond.cls], rfl⟩
  exact ((Set.infinite_range_of_injective hanti.injective).mono
    (Set.range_subset_iff.2 hmem)) (hfin.finite_subsets.image _)

theorem parityAux_none (hfin : H.all.Finite) (hu : Set.univ ∈ H.cls σ0)
    (h : parityAux H σ0 = none) (κ : α → ℕ) : ¬ H.Fits (ParitySat κ) := by
  have hex : ¬ ∃ n, zs H σ0 n = ∅ := by
    intro hex; simp [parityAux, hex] at h
  obtain ⟨i, hi⟩ := exists_stationary hfin hu
  have hne : (zs H σ0 i).Nonempty := Set.nonempty_iff_ne_empty.2 fun h => hex ⟨i, h⟩
  have hA := zs_eq_sUnion hu i
  set A := {X | X ⊆ zs H σ0 i ∧ X ∈ H.cls (sg σ0 i)}
  set B := {X | X ⊆ zs H σ0 i ∧ X ∈ H.cls (!sg σ0 i)}
  have hB : ⋃₀ B = zs H σ0 i := by rw [← hi]; rfl
  cases hb : sg σ0 i
  · exact no_parity_of_union_eq (A := B) (B := A)
      (fun X hX => by have := hX.2; rwa [hb] at this)
      (fun X hX => by have := hX.2; rwa [hb] at this)
      (hB.trans hA) (hB ▸ hne) κ
  · exact no_parity_of_union_eq (A := A) (B := B)
      (fun X hX => by have := hX.2; rwa [hb] at this)
      (fun X hX => by have := hX.2; rwa [hb] at this)
      (hA.symm.trans hB.symm) (hA ▸ hne) κ

/-! ### Lemma 18: optimality -/

lemma cls_sat {κ : α → ℕ} (hfit : H.Fits (ParitySat κ)) {Y : Set α} {b : Bool}
    (hY : Y ∈ H.cls b) : ParitySat κ Y ↔ b = true := by
  cases b
  · simpa [PartialCond.cls] using hfit.2 Y hY
  · simpa [PartialCond.cls] using hfit.1 Y hY

lemma optimal_of (hu : Set.univ ∈ H.cls σ0) {n : ℕ} (hmin : ∀ m < n, zs H σ0 m ≠ ∅)
    {κ' : α → ℕ} (hfit : H.Fits (ParitySat κ')) : (n : ℕ∞) ≤ (Set.range κ').encard := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have key : ∀ k i, i + k + 1 = n → ∃ S : Finset ℕ, S.card = k + 1 ∧ (↑S ⊆ Set.range κ') ∧
      ∃ p, ∃ Y ∈ H.cls (sg σ0 i), Y ⊆ zs H σ0 i ∧ p ∈ Y ∧ (∀ q ∈ Y, κ' p ≤ κ' q) ∧
        κ' p ∈ S ∧ ∀ s ∈ S, κ' p ≤ s := by
    intro k
    induction k with
    | zero =>
      intro i hi
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 (hmin i (by omega))
      obtain ⟨Y, hY, hxY⟩ := (zs_eq_sUnion hu i).subset hx
      obtain ⟨p, hp, hpm⟩ := exists_argmin κ' ⟨x, hxY⟩
      exact ⟨{κ' p}, by simp, by simp, p, Y, hY.2, hY.1, hp, hpm, by simp, by simp⟩
    | succ k ih =>
      intro i hi
      obtain ⟨S, hS, hSr, p, Y, hYc, hYz, hpY, hpm, hpS, hSle⟩ := ih (i + 1) (by omega)
      obtain ⟨X, hX, hpX⟩ := (zs_eq_sUnion hu i).subset (zs_succ_subset H σ0 i (hYz hpY))
      obtain ⟨q, hq, hqm⟩ := exists_argmin κ' ⟨p, hpX⟩
      have hlt : κ' q < κ' p := by
        refine lt_of_le_of_ne (hqm p hpX) fun heq => ?_
        have h1 := (parity_sat_iff hq hqm).symm.trans (cls_sat hfit hX.2)
        have h2 := (parity_sat_iff hpY hpm).symm.trans (cls_sat hfit hYc)
        rw [sg_succ] at h2
        rw [heq] at h1
        cases hb : sg σ0 i <;> simp_all
      have hnot : κ' q ∉ S := fun h => absurd (hSle _ h) (by omega)
      refine ⟨insert (κ' q) S, by rw [Finset.card_insert_of_notMem hnot, hS], ?_, q, X, hX.2, hX.1,
        hq, hqm, Finset.mem_insert_self _ _, ?_⟩
      · intro s hs
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hs
        rcases hs with rfl | hs
        · exact ⟨q, rfl⟩
        · exact hSr hs
      · intro s hs
        rcases Finset.mem_insert.1 hs with rfl | hs
        · exact le_rfl
        · exact (hlt.trans_le (hSle s hs)).le
  obtain ⟨S, hS, hSr, -⟩ := key (n - 1) 0 (by omega)
  calc (n : ℕ∞) = (S : Set ℕ).encard := by
        rw [Set.encard_coe_eq_coe_finsetCard, hS]; congr 1; omega
    _ ≤ _ := Set.encard_le_encard hSr

open Classical in
lemma encard_range_kappa_le {n : ℕ} (hn : zs H σ0 n = ∅) :
    (Set.range (kappa H σ0 n)).encard ≤ n := by
  have : Set.range (kappa H σ0 n) ⊆ ↑((Finset.range n).image (base σ0 + ·)) := by
    rintro _ ⟨x, rfl⟩
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · have : x ∈ (∅ : Set α) := hn ▸ (show x ∈ zs H σ0 0 from trivial)
        exact this.elim
      · exact h
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨_, lt_of_le_of_lt (Nat.findGreatest_le _) (by omega), rfl⟩
  calc _ ≤ ((Finset.image (base σ0 + ·) (Finset.range n)) : Set ℕ).encard :=
        Set.encard_le_encard this
    _ = (Finset.image (base σ0 + ·) (Finset.range n)).card := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ n := by exact_mod_cast (Finset.card_image_le.trans (by simp))

/-- Correctness and optimality of `ParityCons` when `Q × Σ ∈ cls σ₀`. -/
theorem parityAux_spec (hfin : H.all.Finite) (hne : ∀ X ∈ H.all, X.Nonempty)
    (hcons : H.Consistent) (hu : Set.univ ∈ H.cls σ0) :
    (∀ κ, parityAux H σ0 = some κ → H.Fits (ParitySat κ) ∧
      ∀ κ', H.Fits (ParitySat κ') → (Set.range κ).encard ≤ (Set.range κ').encard) ∧
    (parityAux H σ0 = none → ∀ κ, ¬ H.Fits (ParitySat κ)) := by
  refine ⟨fun κ h => ?_, fun h κ => parityAux_none hfin hu h κ⟩
  by_cases hex : ∃ n, zs H σ0 n = ∅
  · simp only [parityAux, hex, dite_true, Option.some.injEq] at h
    subst h
    refine ⟨kappa_fits hcons hne (Nat.find_spec hex), fun κ' hfit => ?_⟩
    exact (encard_range_kappa_le (Nat.find_spec hex)).trans
      (optimal_of hu (fun m hm => Nat.find_min hex hm) hfit)
  · simp [parityAux, hex] at h

/-! ### Lemma 19 and Theorem 4: `Q × Σ` possibly unclassified -/

/-- Pick the result with fewer priorities (`none` is neutral). -/
@[expose] noncomputable def pick : Option (α → ℕ) → Option (α → ℕ) → Option (α → ℕ)
  | none, r => r
  | l, none => l
  | some a, some b => if (Set.range a).encard ≤ (Set.range b).encard then some a else some b

lemma pick_spec {a b : Option (α → ℕ)} {κ : α → ℕ} (h : pick a b = some κ) :
    (a = some κ ∨ b = some κ) ∧ (∀ x, a = some x → (Set.range κ).encard ≤ (Set.range x).encard) ∧
      (∀ y, b = some y → (Set.range κ).encard ≤ (Set.range y).encard) := by
  rcases a with _ | a <;> rcases b with _ | b <;> simp only [pick] at h
  · simp_all
  · simp_all
  · simp_all
  · split_ifs at h with hle
    · cases h; simp_all
    · cases h
      refine ⟨Or.inr rfl, fun x hx => ?_, fun y hy => ?_⟩
      · cases hx; exact (not_le.1 hle).le
      · cases hy; exact le_rfl

lemma pick_eq_none {a b : Option (α → ℕ)} : pick a b = none ↔ a = none ∧ b = none := by
  rcases a with _ | a <;> rcases b with _ | b <;> simp [pick]
  split_ifs <;> simp

open Classical in
/-- `ParityCons` in full: if `Q × Σ` is unclassified, try both classifications. -/
@[expose] noncomputable def parityCons (H : PartialCond α) : Option (α → ℕ) :=
  if Set.univ ∈ H.all then parityAux H (decide (Set.univ ∈ H.pos))
  else pick (parityAux ⟨insert Set.univ H.pos, H.neg⟩ true)
            (parityAux ⟨H.pos, insert Set.univ H.neg⟩ false)

open Classical in
/-- **Theorem 4** (correctness and optimality; polynomial running time is not formalised). -/
theorem parityCons_spec [Nonempty α] {H : PartialCond α} (hfin : H.all.Finite)
    (hne : ∀ X ∈ H.all, X.Nonempty) (hcons : H.Consistent) :
    (∀ κ, parityCons H = some κ → H.Fits (ParitySat κ) ∧
      ∀ κ', H.Fits (ParitySat κ') → (Set.range κ).encard ≤ (Set.range κ').encard) ∧
    (parityCons H = none ↔ ∀ κ, ¬ H.Fits (ParitySat κ)) := by
  unfold parityCons
  split_ifs with hall
  · have hu : Set.univ ∈ H.cls (decide (Set.univ ∈ H.pos)) := by
      by_cases hp : Set.univ ∈ H.pos
      · simp [hp, PartialCond.cls]
      · simpa [hp, PartialCond.cls] using hall.resolve_left hp
    have := parityAux_spec hfin hne hcons hu
    refine ⟨this.1, ⟨this.2, fun h => ?_⟩⟩
    by_contra hn
    obtain ⟨κ, hκ⟩ : ∃ κ, parityAux H (decide (Set.univ ∈ H.pos)) = some κ := by
      cases hx : parityAux H (decide (Set.univ ∈ H.pos)) with
      | none => exact absurd hx hn
      | some κ => exact ⟨κ, rfl⟩
    exact h κ (this.1 κ hκ).1
  · set Hp : PartialCond α := ⟨insert Set.univ H.pos, H.neg⟩
    set Hn : PartialCond α := ⟨H.pos, insert Set.univ H.neg⟩
    have hnn : Set.univ ∉ H.pos ∧ Set.univ ∉ H.neg := by simpa [PartialCond.all, not_or] using hall
    have hfp : Hp.all.Finite := by
      simpa [Hp, PartialCond.all, Set.insert_union] using hfin.insert Set.univ
    have hfn : Hn.all.Finite := by
      simpa [Hn, PartialCond.all, Set.union_insert] using hfin.insert Set.univ
    have hnep : ∀ X ∈ Hp.all, X.Nonempty := by
      intro X hX
      simp only [Hp, PartialCond.all, Set.mem_union, Set.mem_insert_iff] at hX
      rcases hX with (rfl | h) | h
      · exact Set.univ_nonempty
      · exact hne X (Or.inl h)
      · exact hne X (Or.inr h)
    have hnen : ∀ X ∈ Hn.all, X.Nonempty := by
      intro X hX
      simp only [Hn, PartialCond.all, Set.mem_union, Set.mem_insert_iff] at hX
      rcases hX with h | rfl | h
      · exact hne X (Or.inl h)
      · exact Set.univ_nonempty
      · exact hne X (Or.inr h)
    have hcp : Hp.Consistent := by
      simp only [PartialCond.Consistent, Hp, Set.disjoint_insert_left]
      exact ⟨hnn.2, hcons⟩
    have hcn : Hn.Consistent := by
      simp only [PartialCond.Consistent, Hn, Set.disjoint_insert_right]
      exact ⟨hnn.1, hcons⟩
    have sp := parityAux_spec hfp hnep hcp (σ0 := true) (Set.mem_insert _ _)
    have sn := parityAux_spec hfn hnen hcn (σ0 := false) (Set.mem_insert _ _)
    -- fits for the extensions give fits for `H`; conversely `H` fits one of them
    have fp : ∀ κ, Hp.Fits (ParitySat κ) → H.Fits (ParitySat κ) :=
      fun κ h => ⟨fun X hX => h.1 X (Set.mem_insert_of_mem _ hX), h.2⟩
    have fn : ∀ κ, Hn.Fits (ParitySat κ) → H.Fits (ParitySat κ) :=
      fun κ h => ⟨h.1, fun X hX => h.2 X (Set.mem_insert_of_mem _ hX)⟩
    have back : ∀ κ, H.Fits (ParitySat κ) → Hp.Fits (ParitySat κ) ∨ Hn.Fits (ParitySat κ) := by
      intro κ h
      by_cases hs : ParitySat κ Set.univ
      · exact Or.inl ⟨fun X hX => (Set.mem_insert_iff.1 hX).elim (fun h' => h' ▸ hs) (h.1 X), h.2⟩
      · exact Or.inr ⟨h.1, fun X hX => (Set.mem_insert_iff.1 hX).elim (fun h' => h' ▸ hs) (h.2 X)⟩
    refine ⟨fun κ hκ => ?_, ?_⟩
    · obtain ⟨hsrc, hp, hn⟩ := pick_spec hκ
      refine ⟨?_, fun κ' hfit => ?_⟩
      · rcases hsrc with h | h
        · exact fp κ (sp.1 κ h).1
        · exact fn κ (sn.1 κ h).1
      · rcases back κ' hfit with h | h
        · obtain ⟨x, hx⟩ : ∃ x, parityAux Hp true = some x := by
            cases hx : parityAux Hp true with
            | none => exact absurd h (sp.2 hx κ')
            | some x => exact ⟨x, rfl⟩
          exact (hp x hx).trans ((sp.1 x hx).2 κ' h)
        · obtain ⟨x, hx⟩ : ∃ x, parityAux Hn false = some x := by
            cases hx : parityAux Hn false with
            | none => exact absurd h (sn.2 hx κ')
            | some x => exact ⟨x, rfl⟩
          exact (hn x hx).trans ((sn.1 x hx).2 κ' h)
    · rw [pick_eq_none]
      constructor
      · rintro ⟨h1, h2⟩ κ hκ
        rcases back κ hκ with h | h
        · exact sp.2 h1 κ h
        · exact sn.2 h2 κ h
      · intro hno
        constructor
        · cases hx : parityAux Hp true with
          | none => rfl
          | some x => exact absurd (fp x (sp.1 x hx).1) (hno x)
        · cases hx : parityAux Hn false with
          | none => rfl
          | some x => exact absurd (fn x (sn.1 x hx).1) (hno x)

end PartialCond

end Papers.arxiv_2108_03735
