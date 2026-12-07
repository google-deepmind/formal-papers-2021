module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, "Urns & Tubes",
   arXiv:2110.02155, https://arxiv.org/abs/2110.02155, DOI:
   https://doi.org/10.32408/compositionality-4-4. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02155.FirstFullDefs

/-!
# First-Full Markov Models with Output and Normalization

Markov models with output (MMOs) and probability normalization theorems for the first-full
distributions in the multinomial, hypergeometric, and Pólya modes of Bart Jacobs, *Urns & Tubes*
(`arXiv:2110.02155v2`), covering Section 6.

## Main declarations

- **Multinomial first-full MMO**:
  - `TubeConfig`, `mnMMO`, `mnMMO_def`, `mnMMO_apply_inl`, `mnMMO_apply_inl_of_eq`,
    `mnMMO_apply_inr`.
  - `mnMMOIter_inl_seq`, `mnMMOIter_inl_multinomial`, `mnMMOIter_inr`: sequence and multiset
    formulas for Kleisli iterates `mmoIter (mnMMO ω) n`.
  - `mnMMOIter_support_inr`, `mnMMOIter_inr_eq_mnffProb`, `sum_mnffProb_eq_one`,
    `hasSum_mnffProb`, `mnffPMF`, `mnffPMF_apply`, `mnMMO_example_iterates`.
- **Hypergeometric first-full MMO**:
  - `HgUrnTubes`, `hgMMO`, `hgMMO_def`, `hgMMO_apply_inl`, `hgMMO_apply_inl_of_eq`,
    `hgMMO_apply_inr`.
  - `hgMMOIter_inl_seq`, `hgMMOIter_inl_seq_of_le`, `hgMMOIter_inl_multiset`,
    `hgMMOIter_inl_multiset_of_le`, `hgMMOIter_inr`.
  - `hgMMOIter_support_inr`, `hgMMOIter_inr_eq_hgffProb`, `sum_hgffProb_eq_one`,
    `hasSum_hgffProb`, `hgffPMF`, `hgffPMF_apply`, `hgMMO_example_iterates`.
- **Pólya first-full MMO**:
  - `PlUrnTubes`, `plMMO`, `plMMO_def`, `plMMO_apply_inl`, `plMMO_apply_inl_of_eq`,
    `plMMO_apply_inr`.
  - `plMMOIter_inl_seq`, `plMMOIter_inl_multiset`, `plMMOIter_inr` (for arbitrary
    `PlUrnTubes X`), plus `υ ≥ τ ≥ unitMultiset X` corollaries `plMMOIter_inl_seq_of_le`,
    `plMMOIter_inl_multiset_of_le`, and `plMMOIter_inr_of_le`.
  - `plMMOIter_support_inr`, `plMMOIter_inr_eq_plffProb`, `sum_plffProb_eq_one`,
    `hasSum_plffProb`, `plffPMF`, `plffPMF_apply`, `plMMO_example_iterates`.

## Source correspondence

- **Section 6.1**:
  `TubeConfig`, `mnMMO`, worked iterate calculation (`mnMMO_example_iterates`),
  Lemma `\label{MnclgLem}` (`\label{MnclgLemLst}`: `mnMMOIter_inl_seq`,
  `mnMMOIter_inl_multinomial`; `\label{MnclgLemMlt}`: `mnMMOIter_inr`), Theorem `\label{MnclgThm}`
  (`mnMMOIter_support_inr`, `mnMMOIter_inr_eq_mnffProb`, `sum_mnffProb_eq_one`, `mnffPMF`).
- **Section 6.2**:
  `HgUrnTubes`, `hgMMO`, worked iterate calculation (`hgMMO_example_iterates`),
  Lemma `\label{HgclgLem}` (`\label{HgclgLemLst}`: `hgMMOIter_inl_seq`,
  `hgMMOIter_inl_multiset`; `\label{HgclgLemMlt}`: `hgMMOIter_inr`), Theorem `\label{HgclgThm}`
  (`hgMMOIter_support_inr`, `hgMMOIter_inr_eq_hgffProb`, `sum_hgffProb_eq_one`, `hgffPMF`).
- **Section 6.3**:
  `PlUrnTubes`, `plMMO`, worked iterate calculation (`plMMO_example_iterates`),
  Lemma `\label{PoclgLem}` (`\label{PoclgLemLst}`: `plMMOIter_inl_seq`,
  `plMMOIter_inl_multiset` + `_of_le`; `\label{PoclgLemMlt}`: `plMMOIter_inr` + `_of_le`),
  Theorem `\label{PoclgThm}` (`plMMOIter_support_inr`, `plMMOIter_inr_eq_plffProb`,
  `sum_plffProb_eq_one`, `plffPMF`).

## Formalization Notes

None (Lemma `\label{PoclgLem}` states `υ ≥ τ ≥ 1`, which is stronger than needed since `plMMO`
only requires `υ ≥ 1` and `τ ≥ 1`; both the general `PlUrnTubes` version and the `υ ≥ τ`
corollaries are proved here).
-/

public section

namespace Papers.arxiv_2110_02155

open scoped ENNReal NNReal Finset

noncomputable section

section CommonHelpers

private def sigmaFinConsEquiv (X : Type*) (n : ℕ) :
    (Σ _ : X, (Fin n → X)) ≃ (Fin (n + 1) → X) where
  toFun p := Fin.cons p.1 p.2
  invFun w := ⟨w 0, Fin.tail w⟩
  left_inv p := by simp
  right_inv w := Fin.cons_self_tail w

private lemma sigmaFinConsEquiv_apply (X : Type*) (n : ℕ) (x : X) (v : Fin n → X) :
    sigmaFinConsEquiv X n ⟨x, v⟩ = Fin.cons x v := rfl

private lemma degree_tsub_unitMultiset {X : Type*} [Fintype X] {τ : X →₀ ℕ}
    (hτ : unitMultiset X ≤ τ) :
    (τ - unitMultiset X).degree = τ.degree - Fintype.card X := by
  rw [degree_tsub_of_le hτ, degree_unitMultiset]

private lemma le_degree_of_unitMultiset_le {X : Type*} [Fintype X] {τ : X →₀ ℕ}
    (hτ : unitMultiset X ≤ τ) : Fintype.card X ≤ τ.degree := by
  have hdeg := congr_arg Finsupp.degree (_root_.add_tsub_cancel_of_le hτ)
  rw [map_add, degree_unitMultiset] at hdeg
  omega

private lemma degree_tsub_single {X : Type*} {υ : X →₀ ℕ} {x : X} (hx : 1 ≤ υ x) :
    (υ - Finsupp.single x 1).degree = υ.degree - 1 := by
  have hle : Finsupp.single x 1 ≤ υ := Finsupp.single_le_iff.mpr hx
  have hdeg := congr_arg Finsupp.degree (_root_.add_tsub_cancel_of_le hle)
  rw [map_add, Finsupp.degree_single] at hdeg
  omega

/-- Any multiset bounded below by `unitMultiset X` over a nonempty finite type `X` is nonzero. -/
theorem ne_zero_of_unitMultiset_le {X : Type*} [Fintype X] [Nonempty X] {υ : X →₀ ℕ}
    (hυ : unitMultiset X ≤ υ) : υ ≠ 0 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  intro h0
  have hx : 1 ≤ υ x₀ := by simpa using hυ x₀
  simp [h0] at hx

private lemma unitMultiset_le_add_left {X : Type*} [Fintype X] {υ : X →₀ ℕ}
    (hυ : unitMultiset X ≤ υ) (χ : X →₀ ℕ) : unitMultiset X ≤ υ + χ :=
  fun y ↦ (hυ y).trans (Nat.le_add_right (υ y) (χ y))

private lemma tsub_acc_le_tsub_unitMultiset {X : Type*} [Fintype X] {φ τ χ : X →₀ ℕ}
    (hφ : unitMultiset X ≤ φ) (h : ∀ y : X, φ y = τ y - χ y) :
    χ ≤ τ - unitMultiset X := by
  intro y
  have h1 : 1 ≤ φ y := by simpa using hφ y
  have hy := h y
  rw [Finsupp.tsub_apply, unitMultiset_apply]
  omega

private lemma unitMultiset_le_tsub_of_le_tsub {X : Type*} [Fintype X] {τ χ : X →₀ ℕ}
    (hτ : unitMultiset X ≤ τ) (hχ : χ ≤ τ - unitMultiset X) :
    unitMultiset X ≤ τ - χ := by
  intro y
  have hy1 : 1 ≤ τ y := by simpa using hτ y
  have hy2 : χ y ≤ τ y - 1 := by simpa [Finsupp.tsub_apply] using hχ y
  rw [unitMultiset_apply, Finsupp.tsub_apply]
  omega

private lemma tsub_le_tsub_of_le {X : Type*} {υ τ χ : X →₀ ℕ} (hυ : τ ≤ υ) :
    τ - χ ≤ υ - χ := by
  intro y
  rw [Finsupp.tsub_apply, Finsupp.tsub_apply]
  exact Nat.sub_le_sub_right (hυ y) (χ y)

/-- A multiset with strictly positive degree is nonzero. -/
theorem ne_zero_of_degree_pos {X : Type*} {φ : X →₀ ℕ} (h : 0 < φ.degree) : φ ≠ 0 := by
  intro h0
  simp [h0] at h

private lemma eq_of_add_single_eq {X : Type*} {a : X →₀ ℕ} {x x' : X}
    (h : a + Finsupp.single x 1 = a + Finsupp.single x' 1) : x = x' := by
  have heq : (Finsupp.single x 1 : X →₀ ℕ) = Finsupp.single x' 1 := add_left_cancel h
  by_contra hxne
  have hx1 := DFunLike.congr_fun heq x
  simp [Finsupp.single_eq_of_ne hxne] at hx1

private lemma map_step_apply_inl {S X : Type*} [Fintype X] (μ : PMF X) (τ : X →₀ ℕ)
    (step : ∀ x : X, 1 < τ x → S) (q : S) (P : X → Prop) [DecidablePred P]
    (hiff : ∀ x (hx : 1 < τ x), q = step x hx ↔ P x)
    (hnot : ∀ x, ¬ 1 < τ x → ¬ P x) :
    (μ.map fun x ↦ if hx : 1 < τ x then Sum.inl (step x hx) else Sum.inr x) (Sum.inl q) =
      ∑ x : X, if P x then μ x else 0 := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : 1 < τ x
  · rw [dite_eq_left hx]
    have hsum : (Sum.inl q : S ⊕ X) = Sum.inl (step x hx) ↔ P x := by
      rw [Sum.inl.injEq]
      exact hiff x hx
    by_cases h1 : (Sum.inl q : S ⊕ X) = Sum.inl (step x hx)
    · rw [ite_eq_left h1, ite_eq_left (hsum.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (mt hsum.mpr h1)]
  · rw [dite_eq_right hx]
    simp [hnot x hx]

private lemma sum_ite_eq_single {X : Type*} [Fintype X] (μ : PMF X) (x : X)
    (P : X → Prop) [DecidablePred P] (hP : P x) (hinj : ∀ x', P x' → x' = x) :
    (∑ x' : X, if P x' then μ x' else 0) = μ x := by
  rw [Finset.sum_eq_single x]
  · exact ite_eq_left hP
  · intro x' _ hne
    exact ite_eq_right fun h ↦ hne (hinj x' h)
  · intro hx; exact absurd (Finset.mem_univ x) hx

private lemma map_step_apply_inr {S X : Type*} (μ : PMF X) (τ : X →₀ ℕ)
    (hτ : ∀ x : X, 1 ≤ τ x) (step : ∀ x : X, 1 < τ x → S) (z : X) :
    (μ.map fun x ↦ if hx : 1 < τ x then Sum.inl (step x hx) else Sum.inr x) (Sum.inr z) =
      if τ z = 1 then μ z else 0 := by
  classical
  rw [PMF.map_apply]
  by_cases hz : τ z = 1
  · rw [ite_eq_left hz, tsum_eq_single z]
    · have hnot : ¬ 1 < τ z := by omega
      rw [dite_eq_right hnot]
      simp
    · intro x' hne
      by_cases hx' : 1 < τ x'
      · rw [dite_eq_left hx']; simp
      · rw [dite_eq_right hx']; simp [Ne.symm hne]
  · rw [ite_eq_right hz]
    refine (tsum_congr fun x' ↦ ?_).trans tsum_zero
    by_cases hx' : 1 < τ x'
    · rw [dite_eq_left hx']; simp
    · rw [dite_eq_right hx']
      have hne : x' ≠ z := by
        intro heq; subst heq; have := hτ x'; omega
      simp [Ne.symm hne]

private lemma mmoIter_inl_seq_zero {S X : Type*} [Fintype (Fin 0 → X)] (c : S → PMF (S ⊕ X))
    (p q : S) (P : (Fin 0 → X) → Prop) [DecidablePred P] (hiff : P Fin.elim0 ↔ q = p)
    (f : (Fin 0 → X) → ℝ≥0∞) (hf : f Fin.elim0 = 1) :
    mmoIter c 0 p (Sum.inl q) = ∑ v ∈ (Finset.univ : Finset (Fin 0 → X)).filter P, f v := by
  classical
  rw [mmoIter_zero_inl, Finset.sum_filter, Finset.sum_eq_single Fin.elim0]
  · by_cases h1 : q = p
    · rw [ite_eq_left h1, ite_eq_left (hiff.mpr h1), hf]
    · rw [ite_eq_right h1, ite_eq_right (mt hiff.mp h1)]
  · intro v _ hv
    exact absurd (Subsingleton.elim v Fin.elim0) hv
  · intro hmem
    exact absurd (Finset.mem_univ Fin.elim0) hmem

private lemma mmoIter_succ_of_map {S X : Type*} [Fintype X] (c : S → PMF (S ⊕ X))
    (n : ℕ) (p q : S) (μ : PMF X) (τ : X →₀ ℕ) (step : ∀ x : X, 1 < τ x → S)
    (hcp : c p = μ.map fun x ↦ if hx : 1 < τ x then Sum.inl (step x hx) else Sum.inr x) :
    mmoIter c (n + 1) p (Sum.inl q) =
      ∑ x : X, if hx : 1 < τ x then μ x * mmoIter c n (step x hx) (Sum.inl q) else 0 := by
  rw [mmoIter_succ, hcp, PMF.bind_map, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  dsimp only [Function.comp_apply]
  by_cases hx : 1 < τ x
  · rw [dite_eq_left hx, dite_eq_left hx, Sum.elim_inl]
  · rw [dite_eq_right hx, dite_eq_right hx, Sum.elim_inr, PMF.pure_apply]
    simp

private lemma sum_filter_acc_eq_sum_drawsLeFinset {X : Type*} [Fintype X] (n : ℕ)
    (τ : X →₀ ℕ) (P : (X →₀ ℕ) → Prop) [DecidablePred P]
    (f : (Fin n → X) → ℝ≥0∞) (g : (X →₀ ℕ) → ℝ≥0∞)
    (hmap : ∀ v : Fin n → X, P (acc v) → acc v ≤ τ - unitMultiset X)
    (hfiber : ∀ χ ∈ (drawsLeFinset n (τ - unitMultiset X)).filter P,
      ∑ v ∈ accFiber n χ, f v = g χ) :
    ∑ v ∈ (Finset.univ : Finset (Fin n → X)).filter (fun v ↦ P (acc v)), f v =
      ∑ χ ∈ (drawsLeFinset n (τ - unitMultiset X)).filter P, g χ := by
  classical
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n → X)).filter (fun v ↦ P (acc v)))
    (t := (drawsLeFinset n (τ - unitMultiset X)).filter P)
    (g := acc) (f := f)
    (fun v hv ↦ by
      rw [Finset.mem_filter] at hv ⊢
      exact ⟨mem_drawsLeFinset_iff.mpr (drawsLe_iff.mpr ⟨degree_acc v, hmap v hv.2⟩), hv.2⟩)
  rw [← hfib]
  refine Finset.sum_congr rfl fun χ hχ ↦ ?_
  have hP : P χ := (Finset.mem_filter.mp hχ).2
  have heq : ((Finset.univ : Finset (Fin n → X)).filter (fun v ↦ P (acc v))).filter
      (fun v ↦ acc v = χ) = accFiber n χ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_accFiber_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by simpa [h] using hP, h⟩⟩
  rw [heq, hfiber χ hχ]

private lemma tsum_sum_filter_drawsLe_mul {S X : Type*} (K : ℕ) (b : X →₀ ℕ)
    (P : S → (X →₀ ℕ) → Prop) [∀ y' χ, Decidable (P y' χ)]
    (w : (X →₀ ℕ) → ℝ≥0∞) (lhs out : S → ℝ≥0∞)
    (hlhs : ∀ y', lhs y' = ∑ χ ∈ (drawsLeFinset K b).filter (P y'), w χ)
    (q : (X →₀ ℕ) → S) (hq : ∀ y' χ, χ ∈ drawsLeFinset K b → (P y' χ ↔ y' = q χ)) :
    (∑' y' : S, lhs y' * out y') = ∑ χ ∈ drawsLeFinset K b, w χ * out (q χ) := by
  have hcongr : ∀ y' : S,
      lhs y' * out y' = ∑ χ ∈ drawsLeFinset K b, if P y' χ then w χ * out y' else 0 := by
    intro y'
    rw [hlhs y', Finset.sum_filter, Finset.sum_mul]
    exact Finset.sum_congr rfl fun χ _ ↦ by split_ifs <;> simp
  simp_rw [hcongr]
  rw [Summable.tsum_finsetSum
    (f := fun χ y' ↦ if P y' χ then w χ * out y' else 0) (fun _ _ ↦ CompleteLattice.summable)]
  refine Finset.sum_congr rfl fun χ hχ ↦ ?_
  rw [tsum_eq_single (q χ)]
  · rw [ite_eq_left ((hq (q χ) χ hχ).mpr rfl)]
  · intro y' hy'
    exact ite_eq_right fun hP ↦ hy' ((hq y' χ hχ).mp hP)

private lemma sum_range_filter_drawsLeFinset_eq_firstFullDraws {X : Type*} [Fintype X]
    {τ : X →₀ ℕ} (hτ : unitMultiset X ≤ τ) (x : X) (f : (X →₀ ℕ) → ℝ≥0∞) :
    ∑ K ∈ Finset.range (τ.degree - Fintype.card X + 1),
      ∑ χ ∈ (drawsLeFinset K (τ - unitMultiset X)).filter (fun χ ↦ (τ - χ) x = 1), f χ =
      ∑ χ ∈ firstFullDraws τ x, f χ := by
  classical
  let S : ℕ → Finset (X →₀ ℕ) := fun K ↦
    (drawsLeFinset K (τ - unitMultiset X)).filter (fun χ ↦ (τ - χ) x = 1)
  have hdisj : (Finset.range (τ.degree - Fintype.card X + 1) : Set ℕ).PairwiseDisjoint S := by
    intro K₁ _ K₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro χ h1 h2
    simp only [S, Finset.mem_filter, mem_drawsLeFinset_iff, drawsLe_iff] at h1 h2
    exact hne (h1.1.1.symm.trans h2.1.1)
  have hbiU : (Finset.range (τ.degree - Fintype.card X + 1)).biUnion S = firstFullDraws τ x := by
    ext χ
    rw [Finset.mem_biUnion, mem_firstFullDraws_iff_le_tsub_unitMultiset hτ]
    refine ⟨?_, ?_⟩
    · rintro ⟨K, _, hχ⟩
      simp only [S, Finset.mem_filter, mem_drawsLeFinset_iff, drawsLe_iff] at hχ
      exact ⟨hχ.1.2, hχ.2⟩
    · rintro ⟨hle, hx1⟩
      refine ⟨χ.degree, Finset.mem_range.mpr ?_, ?_⟩
      · have hdeg := congr_arg Finsupp.degree (_root_.add_tsub_cancel_of_le hle)
        rw [map_add, degree_tsub_unitMultiset hτ] at hdeg
        omega
      · simp only [S, Finset.mem_filter, mem_drawsLeFinset_iff, drawsLe_iff]
        exact ⟨⟨trivial, hle⟩, hx1⟩
  rw [← Finset.sum_biUnion hdisj, hbiU]

private lemma sum_eq_one_of_mmoIter_support_inr {S X : Type*} [Fintype X]
    (c : S → PMF (S ⊕ X)) (N : ℕ) (s : S) (p : X → ℝ≥0∞)
    (hinl : ∀ y : S, mmoIter c N s (Sum.inl y) = 0)
    (hinr : ∀ x : X, mmoIter c N s (Sum.inr x) = p x) :
    ∑ x : X, p x = 1 := by
  have hsum : (∑' y : S, mmoIter c N s (Sum.inl y)) +
      (∑' x : X, mmoIter c N s (Sum.inr x)) = 1 := by
    rw [← Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable, PMF.tsum_coe]
  have hzero : (∑' y : S, mmoIter c N s (Sum.inl y)) = 0 :=
    (tsum_congr hinl).trans tsum_zero
  rw [hzero, zero_add, tsum_fintype] at hsum
  calc
    ∑ x : X, p x = ∑ x : X, mmoIter c N s (Sum.inr x) :=
      Finset.sum_congr rfl fun x _ ↦ (hinr x).symm
    _ = 1 := hsum

private lemma fin2_finsupp_ext {f g : Fin 2 →₀ ℕ} (h0 : f 0 = g 0) (h1 : f 1 = g 1) : f = g :=
  Finsupp.ext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)

private lemma fin2_sub_ext {P : (Fin 2 →₀ ℕ) → Prop} {p q : { x // P x }}
    (h0 : p.1 0 = q.1 0) (h1 : p.1 1 = q.1 1) : p = q :=
  Subtype.ext (fin2_finsupp_ext h0 h1)

private lemma fin2_pair_sub_ext {P : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) → Prop} {p q : { x // P x }}
    (h10 : p.1.1 0 = q.1.1 0) (h11 : p.1.1 1 = q.1.1 1)
    (h20 : p.1.2 0 = q.1.2 0) (h21 : p.1.2 1 = q.1.2 1) : p = q :=
  Subtype.ext (Prod.ext (fin2_finsupp_ext h10 h11) (fin2_finsupp_ext h20 h21))

private def IsBinStep {S : Type*} (c : S → PMF (S ⊕ Fin 2)) (p : S)
    (z₀ z₁ : S ⊕ Fin 2) (w₀ w₁ : ℝ≥0) : Prop :=
  ∀ n z, mmoIter c (n + 1) p z =
    (w₀ : ℝ≥0∞) * Sum.elim (mmoIter c n) (fun x ↦ PMF.pure (Sum.inr x)) z₀ z +
      (w₁ : ℝ≥0∞) * Sum.elim (mmoIter c n) (fun x ↦ PMF.pure (Sum.inr x)) z₁ z

private lemma isBinStep_of_map_step {S : Type*} {c : S → PMF (S ⊕ Fin 2)} {p : S}
    {μ : PMF (Fin 2)} {τ : Fin 2 →₀ ℕ} {step : ∀ x : Fin 2, 1 < τ x → S}
    (hcp : c p = μ.map fun x ↦ if hx : 1 < τ x then Sum.inl (step x hx) else Sum.inr x)
    {z₀ z₁ : S ⊕ Fin 2} {w₀ w₁ : ℝ≥0} (hw : μ 0 = w₀ ∧ μ 1 = w₁)
    (hz₀ : (if hx : 1 < τ 0 then Sum.inl (step 0 hx) else Sum.inr 0) = z₀ := by
      split_ifs with hx
      · first
        | refine congr_arg Sum.inl (fin2_sub_ext ?_ ?_) <;> simp +zetaDelta
        | refine congr_arg Sum.inl (fin2_pair_sub_ext ?_ ?_ ?_ ?_) <;> simp +zetaDelta
        | (exfalso; revert hx; simp +zetaDelta)
      · first | rfl | (exfalso; revert hx; simp +zetaDelta))
    (hz₁ : (if hx : 1 < τ 1 then Sum.inl (step 1 hx) else Sum.inr 1) = z₁ := by
      split_ifs with hx
      · first
        | refine congr_arg Sum.inl (fin2_sub_ext ?_ ?_) <;> simp +zetaDelta
        | refine congr_arg Sum.inl (fin2_pair_sub_ext ?_ ?_ ?_ ?_) <;> simp +zetaDelta
        | (exfalso; revert hx; simp +zetaDelta)
      · first | rfl | (exfalso; revert hx; simp +zetaDelta)) :
    IsBinStep c p z₀ z₁ w₀ w₁ := by
  intro n z
  rw [mmoIter_succ, hcp, PMF.bind_map, PMF.bind_apply, tsum_fintype, Fin.sum_univ_two]
  dsimp only [Function.comp_apply]
  rw [hw.1, hw.2, hz₀, hz₁]

private lemma flrnPMF_fin2_pair {a b : ℕ}
    (hne : (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) ≠ 0)
    (hab : a + b ≠ 0 := by decide) :
    flrnPMF (Finsupp.single 0 a + Finsupp.single 1 b) hne 0 =
        (((a : ℝ≥0) / (a + b) : ℝ≥0) : ℝ≥0∞) ∧
      flrnPMF (Finsupp.single 0 a + Finsupp.single 1 b) hne 1 =
        (((b : ℝ≥0) / (a + b) : ℝ≥0) : ℝ≥0∞) := by
  have h0 : ((a : ℝ≥0) + b) ≠ 0 := by exact_mod_cast hab
  simp [flrnPMF_apply, ENNReal.coe_div h0]

private lemma eq_of_coe_nnreal {z e : ℝ≥0∞} {x : ℝ≥0} (hz : z = x) (y : ℝ≥0)
    (hxy : x = y := by norm_num) (he : (y : ℝ≥0∞) = e := by simp) : z = e := by
  rw [hz, hxy, he]

private lemma two_three_mmoIter_trace {S : Type*} (c : S → PMF (S ⊕ Fin 2))
    (p₀ p₁ p₂ p₃ p₄ p₅ : S) (hp12 : p₁ ≠ p₂) (hp34 : p₃ ≠ p₄)
    {w₀₀ w₀₁ w₁₀ w₁₁ w₂₀ w₂₁ w₃₀ w₃₁ w₄₀ w₄₁ w₅₀ w₅₁ : ℝ≥0}
    (h0 : IsBinStep c p₀ (Sum.inl p₁) (Sum.inl p₂) w₀₀ w₀₁)
    (h1 : IsBinStep c p₁ (Sum.inr 0) (Sum.inl p₃) w₁₀ w₁₁)
    (h2 : IsBinStep c p₂ (Sum.inl p₃) (Sum.inl p₄) w₂₀ w₂₁)
    (h3 : IsBinStep c p₃ (Sum.inr 0) (Sum.inl p₅) w₃₀ w₃₁)
    (h4 : IsBinStep c p₄ (Sum.inl p₅) (Sum.inr 1) w₄₀ w₄₁)
    (h5 : IsBinStep c p₅ (Sum.inr 0) (Sum.inr 1) w₅₀ w₅₁) :
    mmoIter c 1 p₀ (Sum.inl p₁) = (w₀₀ : ℝ≥0∞) ∧
      mmoIter c 1 p₀ (Sum.inl p₂) = (w₀₁ : ℝ≥0∞) ∧
      mmoIter c 2 p₀ (Sum.inr 0) = ((w₀₀ * w₁₀ : ℝ≥0) : ℝ≥0∞) ∧
      mmoIter c 2 p₀ (Sum.inl p₃) = ((w₀₀ * w₁₁ + w₀₁ * w₂₀ : ℝ≥0) : ℝ≥0∞) ∧
      mmoIter c 2 p₀ (Sum.inl p₄) = ((w₀₁ * w₂₁ : ℝ≥0) : ℝ≥0∞) ∧
      mmoIter c 3 p₀ (Sum.inr 0) =
        ((w₀₀ * (w₁₀ + w₁₁ * w₃₀) + w₀₁ * (w₂₀ * w₃₀) : ℝ≥0) : ℝ≥0∞) ∧
      mmoIter c 3 p₀ (Sum.inl p₅) =
        ((w₀₀ * (w₁₁ * w₃₁) + w₀₁ * (w₂₀ * w₃₁ + w₂₁ * w₄₀) : ℝ≥0) : ℝ≥0∞) ∧
      mmoIter c 3 p₀ (Sum.inr 1) = ((w₀₁ * (w₂₁ * w₄₁) : ℝ≥0) : ℝ≥0∞) ∧
      mmoIter c 4 p₀ (Sum.inr 0) =
        ((w₀₀ * (w₁₀ + w₁₁ * (w₃₀ + w₃₁ * w₅₀)) +
          w₀₁ * (w₂₀ * (w₃₀ + w₃₁ * w₅₀) + w₂₁ * (w₄₀ * w₅₀)) : ℝ≥0) : ℝ≥0∞) ∧
      mmoIter c 4 p₀ (Sum.inr 1) =
        ((w₀₀ * (w₁₁ * (w₃₁ * w₅₁)) +
          w₀₁ * (w₂₀ * (w₃₁ * w₅₁) + w₂₁ * (w₄₀ * w₅₁ + w₄₁)) : ℝ≥0) : ℝ≥0∞) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [h0 0, hp12]
  · simp [h0 0, hp12.symm]
  · simp [h0 1, h1 0, h2 0, ← ENNReal.coe_mul]
  · simp [h0 1, h1 0, h2 0, hp34, ← ENNReal.coe_mul, ← ENNReal.coe_add]
  · simp [h0 1, h1 0, h2 0, hp34.symm, ← ENNReal.coe_mul]
  · simp [h0 2, h1 1, h2 1, h3 0, h4 0, ← ENNReal.coe_mul, ← ENNReal.coe_add]
  · simp [h0 2, h1 1, h2 1, h3 0, h4 0, ← ENNReal.coe_mul, ← ENNReal.coe_add]
  · simp [h0 2, h1 1, h2 1, h3 0, h4 0, ← ENNReal.coe_mul]
  · simp [h0 3, h1 2, h2 2, h3 1, h4 1, h5 0, ← ENNReal.coe_mul, ← ENNReal.coe_add]
  · simp [h0 3, h1 2, h2 2, h3 1, h4 1, h5 0, ← ENNReal.coe_mul, ← ENNReal.coe_add]

end CommonHelpers

section MultinomialMMO

/-- Configuration of tube lengths `τ : X →₀ ℕ` with `unitMultiset X ≤ τ` (every colour has a
tube of length at least `1`). -/
abbrev TubeConfig (X : Type*) [Fintype X] : Type _ :=
  { τ : X →₀ ℕ // unitMultiset X ≤ τ }

/-- Decrementing a tube coordinate `x` with `1 < τ.1 x` preserves `unitMultiset X ≤ τ`. -/
theorem tubeConfig_tsub_single {X : Type*} [Fintype X]
    (τ : TubeConfig X) {x : X} (hx : 1 < τ.1 x) :
    unitMultiset X ≤ τ.1 - Finsupp.single x 1 := by
  intro y
  rw [unitMultiset_apply, Finsupp.tsub_apply]
  by_cases hy : y = x
  · subst hy
    simp only [Finsupp.single_eq_same]
    omega
  · have hτy : 1 ≤ τ.1 y := by simpa using τ.2 y
    simp [Finsupp.single_eq_of_ne hy, hτy]

variable {X : Type*}

/-- Multinomial Markov model with output `MN(ω) : TubeConfig X → PMF (TubeConfig X ⊕ X)`:
draws a colour `x` according to `ω`, decrementing tube `x` when `τ x > 1` or emitting `x` when
`τ x = 1`. -/
def mnMMO [Fintype X] (ω : PMF X) (τ : TubeConfig X) : PMF (TubeConfig X ⊕ X) :=
  ω.map fun x ↦
    if hx : 1 < τ.1 x then Sum.inl ⟨τ.1 - Finsupp.single x 1, tubeConfig_tsub_single τ hx⟩
    else Sum.inr x

theorem mnMMO_def [Fintype X] (ω : PMF X) (τ : TubeConfig X) :
    mnMMO ω τ = ω.map fun x ↦
      if hx : 1 < τ.1 x then Sum.inl ⟨τ.1 - Finsupp.single x 1, tubeConfig_tsub_single τ hx⟩
      else Sum.inr x := by rfl

/-- Left-component (transition) probability of `mnMMO ω τ` at a successor configuration `φ`. -/
theorem mnMMO_apply_inl [Fintype X] (ω : PMF X) (τ φ : TubeConfig X) :
    mnMMO ω τ (Sum.inl φ) =
      ∑ x : X, if ∀ y : X, τ.1 y = φ.1 y + Finsupp.single x 1 y then ω x else 0 := by
  rw [mnMMO_def]
  refine map_step_apply_inl ω τ.1
    (fun x hx ↦ ⟨τ.1 - Finsupp.single x 1, tubeConfig_tsub_single τ hx⟩)
    φ (fun x ↦ ∀ y : X, τ.1 y = φ.1 y + Finsupp.single x 1 y) ?_ ?_
  · intro x hx
    rw [Subtype.ext_iff, Finsupp.ext_iff]
    refine forall_congr' fun y ↦ ?_
    by_cases hy : y = x
    · subst hy; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    · simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hy, tsub_zero]; exact eq_comm
  · intro x hx h
    have hxx := h x
    have hφx : 1 ≤ φ.1 x := by simpa using φ.2 x
    simp only [Finsupp.single_eq_same] at hxx
    omega

/-- Single-step transition probability of `mnMMO ω τ` when `τ.1 = φ.1 + Finsupp.single x 1`. -/
theorem mnMMO_apply_inl_of_eq [Fintype X] (ω : PMF X) {τ φ : TubeConfig X} {x : X}
    (h : τ.1 = φ.1 + Finsupp.single x 1) :
    mnMMO ω τ (Sum.inl φ) = ω x := by
  rw [mnMMO_apply_inl]
  exact sum_ite_eq_single ω x _ (fun y ↦ by simpa using DFunLike.congr_fun h y)
    fun x' h' ↦ (eq_of_add_single_eq
      (h.symm.trans (Finsupp.ext fun y ↦ (h' y).trans (Finsupp.add_apply _ _ y).symm))).symm

/-- Right-component (output) probability of `mnMMO ω τ` at colour `x`. -/
@[simp]
theorem mnMMO_apply_inr [Fintype X] (ω : PMF X) (τ : TubeConfig X) (x : X) :
    mnMMO ω τ (Sum.inr x) = if τ.1 x = 1 then ω x else 0 := by
  rw [mnMMO_def]
  exact map_step_apply_inr ω τ.1 (fun y ↦ by simpa using τ.2 y) _ x

/-- Sequence-level formula for the `n`-step transition probability of `mnMMO ω`. -/
theorem mnMMOIter_inl_seq [Fintype X] (ω : PMF X) (n : ℕ) (τ φ : TubeConfig X) :
    mmoIter (mnMMO ω) n τ (Sum.inl φ) =
      ∑ v ∈ (Finset.univ : Finset (Fin n → X)).filter
        (fun v ↦ ∀ y : X, φ.1 y = τ.1 y - acc v y), iidPMF n ω v := by
  induction n generalizing τ with
  | zero =>
    refine mmoIter_inl_seq_zero (mnMMO ω) τ φ
      (fun v ↦ ∀ y : X, φ.1 y = τ.1 y - acc v y) ?_ (iidPMF 0 ω) ?_
    · simp [acc_zero, Subtype.ext_iff, Finsupp.ext_iff]
    · simp [iidPMF_apply]
  | succ n ih =>
    rw [mmoIter_succ_of_map (mnMMO ω) n τ φ ω τ.1 _ (mnMMO_def ω τ), Finset.sum_filter,
      ← Equiv.sum_comp (sigmaFinConsEquiv X n), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : 1 < τ.1 x
    · rw [dite_eq_left hx, ih ⟨τ.1 - Finsupp.single x 1, tubeConfig_tsub_single τ hx⟩,
        Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hiff : (∀ y : X, φ.1 y = τ.1 y - acc (Fin.cons x v) y) ↔
          (∀ y : X, φ.1 y = (τ.1 - Finsupp.single x 1 : X →₀ ℕ) y - acc v y) := by
        refine forall_congr' fun y ↦ ?_
        rw [acc_cons, Finsupp.add_apply, Finsupp.tsub_apply, Nat.sub_add_eq]
      split_ifs with h1 h2 h3
      · simp [sigmaFinConsEquiv_apply, iidPMF_apply, Fin.prod_univ_succ]
      · simp only [sigmaFinConsEquiv_apply] at h2
        exact absurd (hiff.mpr h1) h2
      · simp only [sigmaFinConsEquiv_apply] at h3
        exact absurd (hiff.mp h3) h1
      · rw [mul_zero]
    · rw [dite_eq_right hx]
      symm
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      split_ifs with h
      · simp only [sigmaFinConsEquiv_apply] at h
        have hfx := h x
        rw [acc_cons, Finsupp.add_apply, Finsupp.single_eq_same] at hfx
        have hφx : 1 ≤ φ.1 x := by simpa using φ.2 x
        omega
      · rfl

/-- Multiset-level formula for the `n`-step transition probability of `mnMMO ω`. -/
theorem mnMMOIter_inl_multinomial [Fintype X] (ω : PMF X) (n : ℕ) (τ φ : TubeConfig X) :
    mmoIter (mnMMO ω) n τ (Sum.inl φ) =
      ∑ χ ∈ (drawsLeFinset n (τ.1 - unitMultiset X)).filter
        (fun χ ↦ ∀ y : X, φ.1 y = τ.1 y - χ y), multinomialPMF n ω χ := by
  rw [mnMMOIter_inl_seq]
  refine sum_filter_acc_eq_sum_drawsLeFinset n τ.1 (fun χ ↦ ∀ y : X, φ.1 y = τ.1 y - χ y)
    (iidPMF n ω) (multinomialPMF n ω)
    (fun v hv ↦ tsub_acc_le_tsub_unitMultiset φ.2 hv)
    (fun χ _ ↦ (multinomialPMF_apply_eq_sum_accFiber_iidPMF n ω χ).symm)

/-- Cumulative output formula for `mmoIter (mnMMO ω) (n + 1) τ (Sum.inr x)`. -/
theorem mnMMOIter_inr [Fintype X] (ω : PMF X) (n : ℕ) (τ : TubeConfig X) (x : X) :
    mmoIter (mnMMO ω) (n + 1) τ (Sum.inr x) =
      ∑ K ∈ Finset.range (n + 1),
        ∑ χ ∈ (drawsLeFinset K (τ.1 - unitMultiset X)).filter
          (fun χ ↦ (τ.1 - χ) x = 1), multinomialPMF K ω χ * ω x := by
  rw [mmoIter_succ_inr_eq_sum_range]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  classical
  let q : (X →₀ ℕ) → TubeConfig X := fun χ ↦
    if h : χ ≤ τ.1 - unitMultiset X then ⟨τ.1 - χ, unitMultiset_le_tsub_of_le_tsub τ.2 h⟩ else τ
  rw [tsum_sum_filter_drawsLe_mul K (τ.1 - unitMultiset X)
    (fun y' χ ↦ ∀ y : X, y'.1 y = τ.1 y - χ y) (multinomialPMF K ω)
    (fun y' ↦ mmoIter (mnMMO ω) K τ (Sum.inl y')) (fun y' ↦ mnMMO ω y' (Sum.inr x))
    (fun y' ↦ mnMMOIter_inl_multinomial ω K τ y') q (fun y' χ hχ ↦ by
      have hle : χ ≤ τ.1 - unitMultiset X := (drawsLe_iff.mp (mem_drawsLeFinset_iff.mp hχ)).2
      simp only [q, dite_eq_left hle, Subtype.ext_iff, Finsupp.ext_iff]; rfl),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun χ hχ ↦ ?_
  have hle : χ ≤ τ.1 - unitMultiset X := (drawsLe_iff.mp (mem_drawsLeFinset_iff.mp hχ)).2
  simp only [q, dite_eq_left hle, mnMMO_apply_inr]
  split_ifs <;> simp

/-- After `τ.1.degree - Fintype.card X + 1` steps, the multinomial MMO assigns zero mass to all
non-terminal tube configurations. -/
theorem mnMMOIter_support_inr [Fintype X] (ω : PMF X) (τ φ : TubeConfig X) :
    mmoIter (mnMMO ω) (τ.1.degree - Fintype.card X + 1) τ (Sum.inl φ) = 0 := by
  rw [mnMMOIter_inl_multinomial]
  have hlt : (τ.1 - unitMultiset X).degree < τ.1.degree - Fintype.card X + 1 := by
    rw [degree_tsub_unitMultiset τ.2]
    omega
  rw [drawsLeFinset_eq_empty_of_lt hlt, Finset.filter_empty, Finset.sum_empty]

/-- At `τ.1.degree - Fintype.card X + 1` steps, the multinomial MMO output on `Sum.inr x` equals
`mnffProb ω τ.1 x`. -/
theorem mnMMOIter_inr_eq_mnffProb [Fintype X] (ω : PMF X) (τ : TubeConfig X) (x : X) :
    mmoIter (mnMMO ω) (τ.1.degree - Fintype.card X + 1) τ (Sum.inr x) = mnffProb ω τ.1 x := by
  rw [mnMMOIter_inr]
  have hcongr : (∑ K ∈ Finset.range (τ.1.degree - Fintype.card X + 1),
      ∑ χ ∈ (drawsLeFinset K (τ.1 - unitMultiset X)).filter (fun χ ↦ (τ.1 - χ) x = 1),
        multinomialPMF K ω χ * ω x) =
      ∑ K ∈ Finset.range (τ.1.degree - Fintype.card X + 1),
        ∑ χ ∈ (drawsLeFinset K (τ.1 - unitMultiset X)).filter (fun χ ↦ (τ.1 - χ) x = 1),
          multinomialPMF χ.degree ω χ * ω x := by
    refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun χ hχ ↦ ?_
    rw [Finset.mem_filter, mem_drawsLeFinset_iff, drawsLe_iff] at hχ
    rw [hχ.1.1]
  rw [hcongr, sum_range_filter_drawsLeFinset_eq_firstFullDraws τ.2 x
    (fun χ ↦ multinomialPMF χ.degree ω χ * ω x), mnffProb_def]

/-- The multinomial first-full probabilities sum to `1` over all colours `x : X` whenever
`unitMultiset X ≤ τ`. -/
theorem sum_mnffProb_eq_one [Fintype X] (ω : PMF X) {τ : X →₀ ℕ} (hτ : unitMultiset X ≤ τ) :
    ∑ x : X, mnffProb ω τ x = 1 :=
  sum_eq_one_of_mmoIter_support_inr (mnMMO ω) (τ.degree - Fintype.card X + 1) ⟨τ, hτ⟩
    (mnffProb ω τ) (mnMMOIter_support_inr ω ⟨τ, hτ⟩) (mnMMOIter_inr_eq_mnffProb ω ⟨τ, hτ⟩)

/-- `HasSum` normalization for `mnffProb ω τ`. -/
theorem hasSum_mnffProb [Fintype X] (ω : PMF X) {τ : X →₀ ℕ} (hτ : unitMultiset X ≤ τ) :
    HasSum (mnffProb ω τ) 1 := by
  simpa only [sum_mnffProb_eq_one ω hτ] using hasSum_fintype (mnffProb ω τ)

/-- Multinomial first-full probability distribution on `X` for a colour distribution `ω : PMF X`
and tube configuration `τ` with `unitMultiset X ≤ τ`. -/
def mnffPMF [Fintype X] (ω : PMF X) (τ : X →₀ ℕ) (hτ : unitMultiset X ≤ τ) : PMF X :=
  PMF.ofFintype (mnffProb ω τ) (sum_mnffProb_eq_one ω hτ)

theorem mnffPMF_def [Fintype X] (ω : PMF X) (τ : X →₀ ℕ) (hτ : unitMultiset X ≤ τ) :
    mnffPMF ω τ hτ = PMF.ofFintype (mnffProb ω τ) (sum_mnffProb_eq_one ω hτ) := by rfl

@[simp]
theorem mnffPMF_apply [Fintype X] (ω : PMF X) (τ : X →₀ ℕ) (hτ : unitMultiset X ≤ τ) (x : X) :
    mnffPMF ω τ hτ x = mnffProb ω τ x := by rfl

@[grind =]
theorem toReal_mnffPMF_apply [Fintype X] (ω : PMF X) (τ : X →₀ ℕ) (hτ : unitMultiset X ≤ τ)
    (x : X) :
    (mnffPMF ω τ hτ x).toReal = (mnffProb ω τ x).toReal := by rfl

/-- Step-by-step Kleisli iteration probabilities (`n = 1, 2, 3, 4`) of the multinomial first-full
Markov model with output for `ω = (1/3)|0⟩ + (2/3)|1⟩` and initial tubes `2|0⟩ + 3|1⟩`. -/
theorem mnMMO_example_iterates :
    let ω : PMF (Fin 2) := binaryPMF (1 / 3) (by norm_num)
    let τ₀ : TubeConfig (Fin 2) :=
      ⟨Finsupp.single 0 2 + Finsupp.single 1 3, Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩
    let τ₁₃ : TubeConfig (Fin 2) :=
      ⟨Finsupp.single 0 1 + Finsupp.single 1 3, Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩
    let τ₂₂ : TubeConfig (Fin 2) :=
      ⟨Finsupp.single 0 2 + Finsupp.single 1 2, Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩
    let τ₁₂ : TubeConfig (Fin 2) :=
      ⟨Finsupp.single 0 1 + Finsupp.single 1 2, Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩
    let τ₂₁ : TubeConfig (Fin 2) :=
      ⟨Finsupp.single 0 2 + Finsupp.single 1 1, Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩
    let τ₁₁ : TubeConfig (Fin 2) :=
      ⟨Finsupp.single 0 1 + Finsupp.single 1 1, Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩
    (mmoIter (mnMMO ω) 1 τ₀ (Sum.inl τ₁₃) = 1 / 3 ∧
      mmoIter (mnMMO ω) 1 τ₀ (Sum.inl τ₂₂) = 2 / 3) ∧
    (mmoIter (mnMMO ω) 2 τ₀ (Sum.inr 0) = 1 / 9 ∧
      mmoIter (mnMMO ω) 2 τ₀ (Sum.inl τ₁₂) = 4 / 9 ∧
      mmoIter (mnMMO ω) 2 τ₀ (Sum.inl τ₂₁) = 4 / 9) ∧
    (mmoIter (mnMMO ω) 3 τ₀ (Sum.inr 0) = 7 / 27 ∧
      mmoIter (mnMMO ω) 3 τ₀ (Sum.inl τ₁₁) = 12 / 27 ∧
      mmoIter (mnMMO ω) 3 τ₀ (Sum.inr 1) = 8 / 27) ∧
    (mmoIter (mnMMO ω) 4 τ₀ (Sum.inr 0) = 11 / 27 ∧
      mmoIter (mnMMO ω) 4 τ₀ (Sum.inr 1) = 16 / 27) := by
  intro ω τ₀ τ₁₃ τ₂₂ τ₁₂ τ₂₁ τ₁₁
  have hω : ω 0 = ((1 / 3 : ℝ≥0) : ℝ≥0∞) ∧ ω 1 = ((2 / 3 : ℝ≥0) : ℝ≥0∞) := by
    dsimp only [ω]
    rw [binaryPMF_zero, binaryPMF_one]
    refine ⟨by simp, (ENNReal.eq_sub_of_add_eq (by simp) ?_).symm⟩
    rw [show (1 / 3 : ℝ≥0∞) = ((1 / 3 : ℝ≥0) : ℝ≥0∞) by simp, ← ENNReal.coe_add]
    exact congr_arg _ (by norm_num)
  have h := two_three_mmoIter_trace (mnMMO ω) τ₀ τ₁₃ τ₂₂ τ₁₂ τ₂₁ τ₁₁
    (fun heq ↦ by simpa +zetaDelta using DFunLike.congr_fun (congr_arg Subtype.val heq) 0)
    (fun heq ↦ by simpa +zetaDelta using DFunLike.congr_fun (congr_arg Subtype.val heq) 0)
    (isBinStep_of_map_step (mnMMO_def ω τ₀) hω) (isBinStep_of_map_step (mnMMO_def ω τ₁₃) hω)
    (isBinStep_of_map_step (mnMMO_def ω τ₂₂) hω) (isBinStep_of_map_step (mnMMO_def ω τ₁₂) hω)
    (isBinStep_of_map_step (mnMMO_def ω τ₂₁) hω) (isBinStep_of_map_step (mnMMO_def ω τ₁₁) hω)
  exact ⟨⟨eq_of_coe_nnreal h.1 (1 / 3), eq_of_coe_nnreal h.2.1 (2 / 3)⟩,
    ⟨eq_of_coe_nnreal h.2.2.1 (1 / 9), eq_of_coe_nnreal h.2.2.2.1 (4 / 9),
      eq_of_coe_nnreal h.2.2.2.2.1 (4 / 9)⟩,
    ⟨eq_of_coe_nnreal h.2.2.2.2.2.1 (7 / 27), eq_of_coe_nnreal h.2.2.2.2.2.2.1 (12 / 27),
      eq_of_coe_nnreal h.2.2.2.2.2.2.2.1 (8 / 27)⟩,
    ⟨eq_of_coe_nnreal h.2.2.2.2.2.2.2.2.1 (11 / 27),
      eq_of_coe_nnreal h.2.2.2.2.2.2.2.2.2 (16 / 27)⟩⟩

end MultinomialMMO

section HypergeometricMMO

/-- State space `(υ, τ)` for the hypergeometric first-full MMO, consisting of urn and tube
multisets satisfying `unitMultiset X ≤ τ ≤ υ`. -/
abbrev HgUrnTubes (X : Type*) [Fintype X] : Type _ :=
  { p : (X →₀ ℕ) × (X →₀ ℕ) // unitMultiset X ≤ p.2 ∧ p.2 ≤ p.1 }

/-- The urn component of an `HgUrnTubes X` state over a nonempty finite type `X` is nonzero. -/
theorem hgUrnTubes_fst_ne_zero {X : Type*} [Fintype X] [Nonempty X] (p : HgUrnTubes X) :
    p.1.1 ≠ 0 :=
  ne_zero_of_unitMultiset_le (p.2.1.trans p.2.2)

/-- Decrementing both urn and tube coordinates at `x` with `1 < p.1.2 x` preserves the
`HgUrnTubes X` invariant. -/
theorem hgUrnTubes_tsub_single {X : Type*} [Fintype X]
    (p : HgUrnTubes X) {x : X} (hx : 1 < p.1.2 x) :
    unitMultiset X ≤ p.1.2 - Finsupp.single x 1 ∧
      p.1.2 - Finsupp.single x 1 ≤ p.1.1 - Finsupp.single x 1 := by
  refine ⟨?_, tsub_le_tsub_of_le p.2.2⟩
  intro y
  rw [unitMultiset_apply, Finsupp.tsub_apply]
  by_cases hy : y = x
  · subst hy; simp only [Finsupp.single_eq_same]; omega
  · have hp2 : 1 ≤ p.1.2 y := by simpa using p.2.1 y
    simp [Finsupp.single_eq_of_ne hy, hp2]

variable {X : Type*}

/-- Hypergeometric Markov model with output `HG : HgUrnTubes X → PMF (HgUrnTubes X ⊕ X)`:
draws a colour `x` proportionally to `p.1.1`, removing it from both urn and tubes when
`p.1.2 x > 1` and emitting `x` when `p.1.2 x = 1`. -/
def hgMMO [Fintype X] [Nonempty X] (p : HgUrnTubes X) : PMF (HgUrnTubes X ⊕ X) :=
  (flrnPMF p.1.1 (hgUrnTubes_fst_ne_zero p)).map fun x ↦
    if hx : 1 < p.1.2 x then
      Sum.inl ⟨(p.1.1 - Finsupp.single x 1, p.1.2 - Finsupp.single x 1),
        hgUrnTubes_tsub_single p hx⟩
    else Sum.inr x

theorem hgMMO_def [Fintype X] [Nonempty X] (p : HgUrnTubes X) :
    hgMMO p = (flrnPMF p.1.1 (hgUrnTubes_fst_ne_zero p)).map fun x ↦
      if hx : 1 < p.1.2 x then
        Sum.inl ⟨(p.1.1 - Finsupp.single x 1, p.1.2 - Finsupp.single x 1),
          hgUrnTubes_tsub_single p hx⟩
      else Sum.inr x := by rfl

/-- Left-component (transition) probability of `hgMMO p` at a successor state `q`. -/
theorem hgMMO_apply_inl [Fintype X] [Nonempty X] (p q : HgUrnTubes X) :
    hgMMO p (Sum.inl q) =
      ∑ x : X,
        if (∀ y : X, p.1.1 y = q.1.1 y + Finsupp.single x 1 y) ∧
            (∀ y : X, p.1.2 y = q.1.2 y + Finsupp.single x 1 y) then
          flrnPMF p.1.1 (hgUrnTubes_fst_ne_zero p) x
        else 0 := by
  rw [hgMMO_def]
  refine map_step_apply_inl (flrnPMF p.1.1 (hgUrnTubes_fst_ne_zero p)) p.1.2
    (fun x hx ↦ ⟨(p.1.1 - Finsupp.single x 1, p.1.2 - Finsupp.single x 1),
      hgUrnTubes_tsub_single p hx⟩)
    q (fun x ↦ (∀ y : X, p.1.1 y = q.1.1 y + Finsupp.single x 1 y) ∧
      (∀ y : X, p.1.2 y = q.1.2 y + Finsupp.single x 1 y)) ?_ ?_
  · intro x hx
    rw [Subtype.ext_iff, Prod.ext_iff, Finsupp.ext_iff, Finsupp.ext_iff]
    refine and_congr (forall_congr' fun y ↦ ?_) (forall_congr' fun y ↦ ?_)
    · by_cases hy : y = x
      · subst y
        have hp1x : 1 < p.1.1 x := hx.trans_le (p.2.2 x)
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hy, tsub_zero]; exact eq_comm
    · by_cases hy : y = x
      · subst y; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hy, tsub_zero]; exact eq_comm
  · rintro x hx ⟨_, h2⟩
    have h2x := h2 x
    have hqx : 1 ≤ q.1.2 x := by simpa using q.2.1 x
    simp only [Finsupp.single_eq_same] at h2x
    omega

/-- Single-step transition probability of `hgMMO p` when both `υ` and `τ` decrement at `x`. -/
theorem hgMMO_apply_inl_of_eq [Fintype X] [Nonempty X] {p q : HgUrnTubes X} {x : X}
    (h1 : p.1.1 = q.1.1 + Finsupp.single x 1) (h2 : p.1.2 = q.1.2 + Finsupp.single x 1) :
    hgMMO p (Sum.inl q) = flrnPMF p.1.1 (hgUrnTubes_fst_ne_zero p) x := by
  rw [hgMMO_apply_inl]
  exact sum_ite_eq_single (flrnPMF p.1.1 (hgUrnTubes_fst_ne_zero p)) x _
    ⟨fun y ↦ by simpa using DFunLike.congr_fun h1 y,
      fun y ↦ by simpa using DFunLike.congr_fun h2 y⟩
    fun x' ⟨h1', _⟩ ↦ (eq_of_add_single_eq
      (h1.symm.trans (Finsupp.ext fun y ↦ (h1' y).trans (Finsupp.add_apply _ _ y).symm))).symm

/-- Right-component (output) probability of `hgMMO p` at colour `x`. -/
@[simp]
theorem hgMMO_apply_inr [Fintype X] [Nonempty X] (p : HgUrnTubes X) (x : X) :
    hgMMO p (Sum.inr x) =
      if p.1.2 x = 1 then flrnPMF p.1.1 (hgUrnTubes_fst_ne_zero p) x else 0 := by
  rw [hgMMO_def]
  exact map_step_apply_inr (flrnPMF p.1.1 (hgUrnTubes_fst_ne_zero p)) p.1.2
    (fun y ↦ by simpa using p.2.1 y) _ x

/-- Sequence-level formula for the `n`-step transition probability of `hgMMO`. -/
theorem hgMMOIter_inl_seq [Fintype X] [Nonempty X] (n : ℕ) (p q : HgUrnTubes X) :
    mmoIter hgMMO n p (Sum.inl q) =
      if hn : n ≤ p.1.1.degree then
        ∑ v ∈ (Finset.univ : Finset (Fin n → X)).filter
          (fun v ↦ (∀ y : X, q.1.1 y = p.1.1 y - acc v y) ∧
            (∀ y : X, q.1.2 y = p.1.2 y - acc v y)),
          ∏ i : Fin n, flrnPMF (p.1.1 - accPrefix v i) (tsub_accPrefix_ne_zero hn v i) (v i)
      else 0 := by
  induction n generalizing p with
  | zero =>
    have hn0 : 0 ≤ p.1.1.degree := Nat.zero_le _
    rw [dite_eq_left hn0]
    refine mmoIter_inl_seq_zero hgMMO p q
      (fun v ↦ (∀ y : X, q.1.1 y = p.1.1 y - acc v y) ∧
        (∀ y : X, q.1.2 y = p.1.2 y - acc v y)) ?_
      (fun v ↦ ∏ i : Fin 0,
        flrnPMF (p.1.1 - accPrefix v i) (tsub_accPrefix_ne_zero hn0 v i) (v i))
      (by simp)
    simp [acc_zero, Subtype.ext_iff, Prod.ext_iff, Finsupp.ext_iff]
  | succ n ih =>
    rw [mmoIter_succ_of_map hgMMO n p q (flrnPMF p.1.1 (hgUrnTubes_fst_ne_zero p)) p.1.2 _
      (hgMMO_def p)]
    by_cases hn : n + 1 ≤ p.1.1.degree
    · rw [dite_eq_left hn, Finset.sum_filter,
        ← Equiv.sum_comp (sigmaFinConsEquiv X n), Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : 1 < p.1.2 x
      · have hp1x : 1 ≤ p.1.1 x := (le_of_lt hx).trans (p.2.2 x)
        have hdeg := degree_tsub_single hp1x
        have hn' : n ≤ (p.1.1 - Finsupp.single x 1).degree := by omega
        rw [dite_eq_left hx,
          ih ⟨(p.1.1 - Finsupp.single x 1, p.1.2 - Finsupp.single x 1),
            hgUrnTubes_tsub_single p hx⟩,
          dite_eq_left hn', Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hiff : ((∀ y : X, q.1.1 y = p.1.1 y - acc (Fin.cons x v) y) ∧
            (∀ y : X, q.1.2 y = p.1.2 y - acc (Fin.cons x v) y)) ↔
            ((∀ y : X, q.1.1 y = (p.1.1 - Finsupp.single x 1 : X →₀ ℕ) y - acc v y) ∧
              (∀ y : X, q.1.2 y = (p.1.2 - Finsupp.single x 1 : X →₀ ℕ) y - acc v y)) := by
          refine and_congr (forall_congr' fun y ↦ ?_) (forall_congr' fun y ↦ ?_) <;>
            rw [acc_cons, Finsupp.add_apply, Finsupp.tsub_apply, Nat.sub_add_eq]
        split_ifs with h1 h2 h3
        · simp only [sigmaFinConsEquiv_apply, flrnPMF_apply, Fin.prod_univ_succ,
            Fin.cons_zero, Fin.cons_succ, accPrefix_zero, accPrefix_cons_succ, tsub_zero]
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [tsub_add_eq_tsub_tsub]
        · simp only [sigmaFinConsEquiv_apply] at h2
          exact absurd (hiff.mpr h1) h2
        · simp only [sigmaFinConsEquiv_apply] at h3
          exact absurd (hiff.mp h3) h1
        · rw [mul_zero]
      · rw [dite_eq_right hx]
        symm
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        split_ifs with h
        · simp only [sigmaFinConsEquiv_apply] at h
          have hfx := h.2 x
          rw [acc_cons, Finsupp.add_apply, Finsupp.single_eq_same] at hfx
          have hqx : 1 ≤ q.1.2 x := by simpa using q.2.1 x
          omega
        · rfl
    · rw [dite_eq_right hn]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      split_ifs with hx
      · have hp1x : 1 ≤ p.1.1 x := (le_of_lt hx).trans (p.2.2 x)
        have hsum_deg := congr_arg Finsupp.degree
          (_root_.add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr hp1x))
        rw [map_add, Finsupp.degree_single] at hsum_deg
        have hnot : ¬ n ≤ (p.1.1 - Finsupp.single x 1).degree := by omega
        rw [ih ⟨(p.1.1 - Finsupp.single x 1, p.1.2 - Finsupp.single x 1),
          hgUrnTubes_tsub_single p hx⟩, dite_eq_right hnot, mul_zero]
      · rfl

/-- Sequence-level formula for `hgMMO` when `n ≤ p.1.1.degree`. -/
theorem hgMMOIter_inl_seq_of_le [Fintype X] [Nonempty X] {n : ℕ} {p : HgUrnTubes X}
    (hn : n ≤ p.1.1.degree) (q : HgUrnTubes X) :
    mmoIter hgMMO n p (Sum.inl q) =
      ∑ v ∈ (Finset.univ : Finset (Fin n → X)).filter
        (fun v ↦ (∀ y : X, q.1.1 y = p.1.1 y - acc v y) ∧
          (∀ y : X, q.1.2 y = p.1.2 y - acc v y)),
        ∏ i : Fin n, flrnPMF (p.1.1 - accPrefix v i) (tsub_accPrefix_ne_zero hn v i) (v i) := by
  rw [hgMMOIter_inl_seq, dite_eq_left hn]

/-- Multiset-level formula for the `n`-step transition probability of `hgMMO`. -/
theorem hgMMOIter_inl_multiset [Fintype X] [Nonempty X] (n : ℕ) (p q : HgUrnTubes X) :
    mmoIter hgMMO n p (Sum.inl q) =
      if hn : n ≤ p.1.1.degree then
        ∑ χ ∈ (drawsLeFinset n (p.1.2 - unitMultiset X)).filter
          (fun χ ↦ (∀ y : X, q.1.1 y = p.1.1 y - χ y) ∧
            (∀ y : X, q.1.2 y = p.1.2 y - χ y)),
          hypergeometricPMF n p.1.1 hn χ
      else 0 := by
  rw [hgMMOIter_inl_seq]
  split_ifs with hn
  · refine sum_filter_acc_eq_sum_drawsLeFinset n p.1.2
      (fun χ ↦ (∀ y : X, q.1.1 y = p.1.1 y - χ y) ∧
        (∀ y : X, q.1.2 y = p.1.2 y - χ y))
      (fun v ↦ ∏ i : Fin n,
        flrnPMF (p.1.1 - accPrefix v i) (tsub_accPrefix_ne_zero hn v i) (v i))
      (hypergeometricPMF n p.1.1 hn)
      (fun v hv ↦ tsub_acc_le_tsub_unitMultiset q.2.1 hv.2)
      (fun χ hχ ↦ by
        have h1 := drawsLe_iff.mp (mem_drawsLeFinset_iff.mp (Finset.mem_filter.mp hχ).1)
        exact (hypergeometricPMF_apply_eq_sum_accFiber
          (drawsLe_iff.mpr ⟨h1.1, h1.2.trans (tsub_le_self.trans p.2.2)⟩)).symm)
  · rfl

/-- Multiset-level formula for `hgMMO` when `n ≤ p.1.1.degree`. -/
theorem hgMMOIter_inl_multiset_of_le [Fintype X] [Nonempty X] {n : ℕ} {p : HgUrnTubes X}
    (hn : n ≤ p.1.1.degree) (q : HgUrnTubes X) :
    mmoIter hgMMO n p (Sum.inl q) =
      ∑ χ ∈ (drawsLeFinset n (p.1.2 - unitMultiset X)).filter
        (fun χ ↦ (∀ y : X, q.1.1 y = p.1.1 y - χ y) ∧
          (∀ y : X, q.1.2 y = p.1.2 y - χ y)),
        hypergeometricPMF n p.1.1 hn χ := by
  rw [hgMMOIter_inl_multiset, dite_eq_left hn]

/-- Cumulative output formula for `mmoIter hgMMO (n + 1) p (Sum.inr x)`. -/
theorem hgMMOIter_inr [Fintype X] [Nonempty X] (n : ℕ) (p : HgUrnTubes X) (x : X) :
    mmoIter hgMMO (n + 1) p (Sum.inr x) =
      ∑ K ∈ Finset.range (n + 1),
        if hK : K ≤ p.1.1.degree then
          ∑ χ ∈ (drawsLeFinset K (p.1.2 - unitMultiset X)).filter
            (fun χ ↦ (p.1.2 - χ) x = 1),
            if hne : 0 < (p.1.1 - χ).degree then
              hypergeometricPMF K p.1.1 hK χ * flrnPMF (p.1.1 - χ) (ne_zero_of_degree_pos hne) x
            else 0
        else 0 := by
  rw [mmoIter_succ_inr_eq_sum_range]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  classical
  by_cases hK : K ≤ p.1.1.degree
  · rw [dite_eq_left hK]
    let q : (X →₀ ℕ) → HgUrnTubes X := fun χ ↦
      if h : χ ≤ p.1.2 - unitMultiset X then
        ⟨(p.1.1 - χ, p.1.2 - χ), unitMultiset_le_tsub_of_le_tsub p.2.1 h,
          tsub_le_tsub_of_le p.2.2⟩
      else p
    rw [tsum_sum_filter_drawsLe_mul K (p.1.2 - unitMultiset X)
      (fun y' χ ↦ (∀ y : X, y'.1.1 y = p.1.1 y - χ y) ∧
        (∀ y : X, y'.1.2 y = p.1.2 y - χ y))
      (hypergeometricPMF K p.1.1 hK) (fun y' ↦ mmoIter hgMMO K p (Sum.inl y'))
      (fun y' ↦ hgMMO y' (Sum.inr x)) (fun y' ↦ hgMMOIter_inl_multiset_of_le hK y') q
      (fun y' χ hχ ↦ by
        have hle : χ ≤ p.1.2 - unitMultiset X := (drawsLe_iff.mp (mem_drawsLeFinset_iff.mp hχ)).2
        simp only [q, dite_eq_left hle, Subtype.ext_iff, Prod.ext_iff, Finsupp.ext_iff]; rfl),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun χ hχ ↦ ?_
    have hle : χ ≤ p.1.2 - unitMultiset X := (drawsLe_iff.mp (mem_drawsLeFinset_iff.mp hχ)).2
    have hsub := unitMultiset_le_tsub_of_le_tsub p.2.1 hle
    have hpos : 0 < (p.1.1 - χ).degree := by
      have h1 : 1 ≤ (p.1.1 - χ) x := by
        simpa using (hsub x).trans (tsub_le_tsub_of_le p.2.2 x)
      rw [Finsupp.degree_apply]
      exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
        ⟨x, Finsupp.mem_support_iff.mpr (by omega), by omega⟩
    simp only [q, dite_eq_left hle, hgMMO_apply_inr, dite_eq_left hpos]
    split_ifs <;> simp
  · rw [dite_eq_right hK]
    refine (tsum_congr fun y' ↦ ?_).trans tsum_zero
    rw [hgMMOIter_inl_multiset, dite_eq_right hK, zero_mul]

/-- After `p.1.2.degree - Fintype.card X + 1` steps, the hypergeometric MMO assigns zero mass to
all non-terminal states. -/
theorem hgMMOIter_support_inr [Fintype X] [Nonempty X] (p q : HgUrnTubes X) :
    mmoIter hgMMO (p.1.2.degree - Fintype.card X + 1) p (Sum.inl q) = 0 := by
  rw [hgMMOIter_inl_multiset]
  split_ifs with hn
  · have hlt : (p.1.2 - unitMultiset X).degree < p.1.2.degree - Fintype.card X + 1 := by
      rw [degree_tsub_unitMultiset p.2.1]
      omega
    rw [drawsLeFinset_eq_empty_of_lt hlt, Finset.filter_empty, Finset.sum_empty]
  · rfl

/-- At `p.1.2.degree - Fintype.card X + 1` steps, the hypergeometric MMO output on `Sum.inr x`
equals `hgffProb p.1.1 p.1.2 p.2.1 p.2.2 x`. -/
theorem hgMMOIter_inr_eq_hgffProb [Fintype X] [Nonempty X] (p : HgUrnTubes X) (x : X) :
    mmoIter hgMMO (p.1.2.degree - Fintype.card X + 1) p (Sum.inr x) =
      hgffProb p.1.1 p.1.2 p.2.1 p.2.2 x := by
  rw [hgMMOIter_inr, hgffProb_apply]
  have hcard : 0 < Fintype.card X := Fintype.card_pos
  have hp2_le : p.1.2.degree ≤ p.1.1.degree := by
    have hdeg := congr_arg Finsupp.degree (_root_.add_tsub_cancel_of_le p.2.2)
    rw [map_add] at hdeg
    omega
  have hp2_ge : Fintype.card X ≤ p.1.2.degree := le_degree_of_unitMultiset_le p.2.1
  let S : ℕ → Finset (X →₀ ℕ) := fun K ↦
    (drawsLeFinset K (p.1.2 - unitMultiset X)).filter (fun χ ↦ (p.1.2 - χ) x = 1)
  have hcongr : (∑ K ∈ Finset.range (p.1.2.degree - Fintype.card X + 1),
      if hK : K ≤ p.1.1.degree then
        ∑ χ ∈ S K,
          if hne : 0 < (p.1.1 - χ).degree then
            hypergeometricPMF K p.1.1 hK χ * flrnPMF (p.1.1 - χ) (ne_zero_of_degree_pos hne) x
          else 0
      else 0) =
      ∑ K ∈ Finset.range (p.1.2.degree - Fintype.card X + 1), ∑ χ ∈ S K,
        ((multisetChoose p.1.1 χ : ℝ≥0∞) / (p.1.1.degree.choose χ.degree : ℝ≥0∞)) *
          (((p.1.1 - χ) x : ℝ≥0∞) / ((p.1.1 - χ).degree : ℝ≥0∞)) := by
    refine Finset.sum_congr rfl fun K hKmem ↦ ?_
    have hK_lt : K < p.1.2.degree - Fintype.card X + 1 := Finset.mem_range.mp hKmem
    have hK_le : K ≤ p.1.1.degree := by omega
    rw [dite_eq_left hK_le]
    refine Finset.sum_congr rfl fun χ hχ ↦ ?_
    simp only [S, Finset.mem_filter, mem_drawsLeFinset_iff, drawsLe_iff] at hχ
    have hsub : unitMultiset X ≤ p.1.1 - χ :=
      (unitMultiset_le_tsub_of_le_tsub p.2.1 hχ.1.2).trans (tsub_le_tsub_of_le p.2.2)
    have hpos : 0 < (p.1.1 - χ).degree := by
      have hx1 : 1 ≤ (p.1.1 - χ) x := by simpa using hsub x
      rw [Finsupp.degree_apply]
      exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
        ⟨x, Finsupp.mem_support_iff.mpr (by omega), by omega⟩
    rw [dite_eq_left hpos, hypergeometricPMF_apply, ite_eq_left hχ.1.1, hχ.1.1, flrnPMF_apply]
  rw [hcongr, sum_range_filter_drawsLeFinset_eq_firstFullDraws p.2.1 x
    (fun χ ↦ ((multisetChoose p.1.1 χ : ℝ≥0∞) / (p.1.1.degree.choose χ.degree : ℝ≥0∞)) *
      (((p.1.1 - χ) x : ℝ≥0∞) / ((p.1.1 - χ).degree : ℝ≥0∞)))]

/-- The hypergeometric first-full probabilities sum to `1` over all colours `x : X` whenever
`[Nonempty X]` and `unitMultiset X ≤ τ ≤ υ`. -/
theorem sum_hgffProb_eq_one [Fintype X] [Nonempty X] (υ τ : X →₀ ℕ)
    (hτ : unitMultiset X ≤ τ) (hυ : τ ≤ υ) :
    ∑ x : X, hgffProb υ τ hτ hυ x = 1 :=
  sum_eq_one_of_mmoIter_support_inr hgMMO (τ.degree - Fintype.card X + 1) ⟨(υ, τ), hτ, hυ⟩
    (hgffProb υ τ hτ hυ) (hgMMOIter_support_inr ⟨(υ, τ), hτ, hυ⟩)
    (hgMMOIter_inr_eq_hgffProb ⟨(υ, τ), hτ, hυ⟩)

/-- `HasSum` normalization for `hgffProb υ τ hτ hυ`. -/
theorem hasSum_hgffProb [Fintype X] [Nonempty X] (υ τ : X →₀ ℕ)
    (hτ : unitMultiset X ≤ τ) (hυ : τ ≤ υ) :
    HasSum (hgffProb υ τ hτ hυ) 1 := by
  simpa only [sum_hgffProb_eq_one υ τ hτ hυ] using hasSum_fintype (hgffProb υ τ hτ hυ)

/-- Hypergeometric first-full probability distribution on a nonempty finite colour type `X` for
urn `υ` and tubes `τ` satisfying `unitMultiset X ≤ τ ≤ υ`. -/
def hgffPMF [Fintype X] [Nonempty X] (υ τ : X →₀ ℕ)
    (hτ : unitMultiset X ≤ τ) (hυ : τ ≤ υ) : PMF X :=
  PMF.ofFintype (hgffProb υ τ hτ hυ) (sum_hgffProb_eq_one υ τ hτ hυ)

theorem hgffPMF_def [Fintype X] [Nonempty X] (υ τ : X →₀ ℕ)
    (hτ : unitMultiset X ≤ τ) (hυ : τ ≤ υ) :
    hgffPMF υ τ hτ hυ = PMF.ofFintype (hgffProb υ τ hτ hυ) (sum_hgffProb_eq_one υ τ hτ hυ) := by
  rfl

@[simp]
theorem hgffPMF_apply [Fintype X] [Nonempty X] (υ τ : X →₀ ℕ)
    (hτ : unitMultiset X ≤ τ) (hυ : τ ≤ υ) (x : X) :
    hgffPMF υ τ hτ hυ x = hgffProb υ τ hτ hυ x := by rfl

@[grind =]
theorem toReal_hgffPMF_apply [Fintype X] [Nonempty X] (υ τ : X →₀ ℕ)
    (hτ : unitMultiset X ≤ τ) (hυ : τ ≤ υ) (x : X) :
    (hgffPMF υ τ hτ hυ x).toReal = (hgffProb υ τ hτ hυ x).toReal := by rfl

/-- Step-by-step Kleisli iteration probabilities (`n = 1, 2, 3, 4`) of the hypergeometric
first-full Markov model with output starting from urn `3|0⟩ + 6|1⟩` and tubes `2|0⟩ + 3|1⟩`. -/
theorem hgMMO_example_iterates :
    let p₀ : HgUrnTubes (Fin 2) :=
      ⟨(Finsupp.single 0 3 + Finsupp.single 1 6, Finsupp.single 0 2 + Finsupp.single 1 3),
        Fin.forall_fin_two.mpr ⟨by simp, by simp⟩, Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩
    let p₁ : HgUrnTubes (Fin 2) :=
      ⟨(Finsupp.single 0 2 + Finsupp.single 1 6, Finsupp.single 0 1 + Finsupp.single 1 3),
        Fin.forall_fin_two.mpr ⟨by simp, by simp⟩, Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩
    let p₂ : HgUrnTubes (Fin 2) :=
      ⟨(Finsupp.single 0 3 + Finsupp.single 1 5, Finsupp.single 0 2 + Finsupp.single 1 2),
        Fin.forall_fin_two.mpr ⟨by simp, by simp⟩, Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩
    let p₃ : HgUrnTubes (Fin 2) :=
      ⟨(Finsupp.single 0 2 + Finsupp.single 1 5, Finsupp.single 0 1 + Finsupp.single 1 2),
        Fin.forall_fin_two.mpr ⟨by simp, by simp⟩, Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩
    let p₄ : HgUrnTubes (Fin 2) :=
      ⟨(Finsupp.single 0 3 + Finsupp.single 1 4, Finsupp.single 0 2 + Finsupp.single 1 1),
        Fin.forall_fin_two.mpr ⟨by simp, by simp⟩, Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩
    let p₅ : HgUrnTubes (Fin 2) :=
      ⟨(Finsupp.single 0 2 + Finsupp.single 1 4, Finsupp.single 0 1 + Finsupp.single 1 1),
        Fin.forall_fin_two.mpr ⟨by simp, by simp⟩, Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩
    (mmoIter hgMMO 1 p₀ (Sum.inl p₁) = 3 / 9 ∧
      mmoIter hgMMO 1 p₀ (Sum.inl p₂) = 6 / 9) ∧
    (mmoIter hgMMO 2 p₀ (Sum.inr 0) = 1 / 12 ∧
      mmoIter hgMMO 2 p₀ (Sum.inl p₃) = 1 / 2 ∧
      mmoIter hgMMO 2 p₀ (Sum.inl p₄) = 5 / 12) ∧
    (mmoIter hgMMO 3 p₀ (Sum.inr 0) = 19 / 84 ∧
      mmoIter hgMMO 3 p₀ (Sum.inl p₅) = 15 / 28 ∧
      mmoIter hgMMO 3 p₀ (Sum.inr 1) = 5 / 21) ∧
    (mmoIter hgMMO 4 p₀ (Sum.inr 0) = 17 / 42 ∧
      mmoIter hgMMO 4 p₀ (Sum.inr 1) = 25 / 42) := by
  intro p₀ p₁ p₂ p₃ p₄ p₅
  have h := two_three_mmoIter_trace hgMMO p₀ p₁ p₂ p₃ p₄ p₅
    (fun heq ↦ by simpa +zetaDelta using DFunLike.congr_fun (congr_arg (·.1.2) heq) 0)
    (fun heq ↦ by simpa +zetaDelta using DFunLike.congr_fun (congr_arg (·.1.2) heq) 0)
    (isBinStep_of_map_step (hgMMO_def p₀) (flrnPMF_fin2_pair _))
    (isBinStep_of_map_step (hgMMO_def p₁) (flrnPMF_fin2_pair _))
    (isBinStep_of_map_step (hgMMO_def p₂) (flrnPMF_fin2_pair _))
    (isBinStep_of_map_step (hgMMO_def p₃) (flrnPMF_fin2_pair _))
    (isBinStep_of_map_step (hgMMO_def p₄) (flrnPMF_fin2_pair _))
    (isBinStep_of_map_step (hgMMO_def p₅) (flrnPMF_fin2_pair _))
  exact ⟨⟨eq_of_coe_nnreal h.1 (3 / 9), eq_of_coe_nnreal h.2.1 (6 / 9)⟩,
    ⟨eq_of_coe_nnreal h.2.2.1 (1 / 12), eq_of_coe_nnreal h.2.2.2.1 (1 / 2),
      eq_of_coe_nnreal h.2.2.2.2.1 (5 / 12)⟩,
    ⟨eq_of_coe_nnreal h.2.2.2.2.2.1 (19 / 84), eq_of_coe_nnreal h.2.2.2.2.2.2.1 (15 / 28),
      eq_of_coe_nnreal h.2.2.2.2.2.2.2.1 (5 / 21)⟩,
    ⟨eq_of_coe_nnreal h.2.2.2.2.2.2.2.2.1 (17 / 42),
      eq_of_coe_nnreal h.2.2.2.2.2.2.2.2.2 (25 / 42)⟩⟩

end HypergeometricMMO

section PolyaMMO

/-- State space `(υ, τ)` for the Pólya first-full MMO, consisting of urn and tube multisets
satisfying `unitMultiset X ≤ υ` and `unitMultiset X ≤ τ`. -/
abbrev PlUrnTubes (X : Type*) [Fintype X] : Type _ :=
  { p : (X →₀ ℕ) × (X →₀ ℕ) // unitMultiset X ≤ p.1 ∧ unitMultiset X ≤ p.2 }

/-- The urn component of a `PlUrnTubes X` state over a nonempty finite type `X` is nonzero. -/
theorem plUrnTubes_fst_ne_zero {X : Type*} [Fintype X] [Nonempty X] (p : PlUrnTubes X) :
    p.1.1 ≠ 0 :=
  ne_zero_of_unitMultiset_le p.2.1

/-- Incrementing the urn and decrementing the tube at `x` with `1 < p.1.2 x` preserves the
`PlUrnTubes X` invariant. -/
theorem plUrnTubes_step {X : Type*} [Fintype X]
    (p : PlUrnTubes X) {x : X} (hx : 1 < p.1.2 x) :
    unitMultiset X ≤ p.1.1 + Finsupp.single x 1 ∧
      unitMultiset X ≤ p.1.2 - Finsupp.single x 1 := by
  refine ⟨unitMultiset_le_add_left p.2.1 _, fun y ↦ ?_⟩
  rw [unitMultiset_apply, Finsupp.tsub_apply]
  by_cases hy : y = x
  · subst hy; simp only [Finsupp.single_eq_same]; omega
  · have hp2 : 1 ≤ p.1.2 y := by simpa using p.2.2 y
    simp [Finsupp.single_eq_of_ne hy, hp2]

variable {X : Type*}

/-- Pólya Markov model with output `PL : PlUrnTubes X → PMF (PlUrnTubes X ⊕ X)`:
draws a colour `x` proportionally to `p.1.1`, adding one ball of colour `x` to the urn and
decrementing tube `x` when `p.1.2 x > 1`, or emitting `x` when `p.1.2 x = 1`. -/
def plMMO [Fintype X] [Nonempty X] (p : PlUrnTubes X) : PMF (PlUrnTubes X ⊕ X) :=
  (flrnPMF p.1.1 (plUrnTubes_fst_ne_zero p)).map fun x ↦
    if hx : 1 < p.1.2 x then
      Sum.inl ⟨(p.1.1 + Finsupp.single x 1, p.1.2 - Finsupp.single x 1), plUrnTubes_step p hx⟩
    else Sum.inr x

theorem plMMO_def [Fintype X] [Nonempty X] (p : PlUrnTubes X) :
    plMMO p = (flrnPMF p.1.1 (plUrnTubes_fst_ne_zero p)).map fun x ↦
      if hx : 1 < p.1.2 x then
        Sum.inl ⟨(p.1.1 + Finsupp.single x 1, p.1.2 - Finsupp.single x 1), plUrnTubes_step p hx⟩
      else Sum.inr x := by rfl

/-- Left-component (transition) probability of `plMMO p` at a successor state `q`. -/
theorem plMMO_apply_inl [Fintype X] [Nonempty X] (p q : PlUrnTubes X) :
    plMMO p (Sum.inl q) =
      ∑ x : X,
        if (∀ y : X, q.1.1 y = p.1.1 y + Finsupp.single x 1 y) ∧
            (∀ y : X, p.1.2 y = q.1.2 y + Finsupp.single x 1 y) then
          flrnPMF p.1.1 (plUrnTubes_fst_ne_zero p) x
        else 0 := by
  rw [plMMO_def]
  refine map_step_apply_inl (flrnPMF p.1.1 (plUrnTubes_fst_ne_zero p)) p.1.2
    (fun x hx ↦ ⟨(p.1.1 + Finsupp.single x 1, p.1.2 - Finsupp.single x 1), plUrnTubes_step p hx⟩)
    q (fun x ↦ (∀ y : X, q.1.1 y = p.1.1 y + Finsupp.single x 1 y) ∧
      (∀ y : X, p.1.2 y = q.1.2 y + Finsupp.single x 1 y)) ?_ ?_
  · intro x _
    rw [Subtype.ext_iff, Prod.ext_iff, Finsupp.ext_iff, Finsupp.ext_iff]
    refine and_congr (forall_congr' fun y ↦ by simp) (forall_congr' fun y ↦ ?_)
    by_cases hy : y = x
    · subst y; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    · simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hy, tsub_zero]; exact eq_comm
  · rintro x hx ⟨_, h2⟩
    have h2x := h2 x
    have hqx : 1 ≤ q.1.2 x := by simpa using q.2.2 x
    simp only [Finsupp.single_eq_same] at h2x
    omega

/-- Single-step transition probability of `plMMO p` when `υ` increments and `τ` decrements
at `x`. -/
theorem plMMO_apply_inl_of_eq [Fintype X] [Nonempty X] {p q : PlUrnTubes X} {x : X}
    (h1 : q.1.1 = p.1.1 + Finsupp.single x 1) (h2 : p.1.2 = q.1.2 + Finsupp.single x 1) :
    plMMO p (Sum.inl q) = flrnPMF p.1.1 (plUrnTubes_fst_ne_zero p) x := by
  rw [plMMO_apply_inl]
  exact sum_ite_eq_single (flrnPMF p.1.1 (plUrnTubes_fst_ne_zero p)) x _
    ⟨fun y ↦ by simpa using DFunLike.congr_fun h1 y,
      fun y ↦ by simpa using DFunLike.congr_fun h2 y⟩
    fun x' ⟨h1', _⟩ ↦ (eq_of_add_single_eq
      (h1.symm.trans (Finsupp.ext fun y ↦ (h1' y).trans (Finsupp.add_apply _ _ y).symm))).symm

/-- Right-component (output) probability of `plMMO p` at colour `x`. -/
@[simp]
theorem plMMO_apply_inr [Fintype X] [Nonempty X] (p : PlUrnTubes X) (x : X) :
    plMMO p (Sum.inr x) =
      if p.1.2 x = 1 then flrnPMF p.1.1 (plUrnTubes_fst_ne_zero p) x else 0 := by
  rw [plMMO_def]
  exact map_step_apply_inr (flrnPMF p.1.1 (plUrnTubes_fst_ne_zero p)) p.1.2
    (fun y ↦ by simpa using p.2.2 y) _ x

/-- Sequence-level formula for the `n`-step transition probability of `plMMO` for arbitrary
`p q : PlUrnTubes X`. -/
theorem plMMOIter_inl_seq [Fintype X] [Nonempty X] (n : ℕ) (p q : PlUrnTubes X) :
    mmoIter plMMO n p (Sum.inl q) =
      ∑ v ∈ (Finset.univ : Finset (Fin n → X)).filter
        (fun v ↦ (∀ y : X, q.1.1 y = p.1.1 y + acc v y) ∧
          (∀ y : X, q.1.2 y = p.1.2 y - acc v y)),
        ∏ i : Fin n,
          flrnPMF (p.1.1 + accPrefix v i)
            (add_accPrefix_ne_zero (plUrnTubes_fst_ne_zero p) v i) (v i) := by
  induction n generalizing p with
  | zero =>
    refine mmoIter_inl_seq_zero plMMO p q
      (fun v ↦ (∀ y : X, q.1.1 y = p.1.1 y + acc v y) ∧
        (∀ y : X, q.1.2 y = p.1.2 y - acc v y)) ?_
      (fun v ↦ ∏ i : Fin 0,
        flrnPMF (p.1.1 + accPrefix v i)
          (add_accPrefix_ne_zero (plUrnTubes_fst_ne_zero p) v i) (v i))
      (by simp)
    simp [acc_zero, Subtype.ext_iff, Prod.ext_iff, Finsupp.ext_iff]
  | succ n ih =>
    rw [mmoIter_succ_of_map plMMO n p q (flrnPMF p.1.1 (plUrnTubes_fst_ne_zero p)) p.1.2 _
        (plMMO_def p),
      Finset.sum_filter, ← Equiv.sum_comp (sigmaFinConsEquiv X n), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : 1 < p.1.2 x
    · rw [dite_eq_left hx,
        ih ⟨(p.1.1 + Finsupp.single x 1, p.1.2 - Finsupp.single x 1), plUrnTubes_step p hx⟩,
        Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hiff : ((∀ y : X, q.1.1 y = p.1.1 y + acc (Fin.cons x v) y) ∧
          (∀ y : X, q.1.2 y = p.1.2 y - acc (Fin.cons x v) y)) ↔
          ((∀ y : X, q.1.1 y = (p.1.1 + Finsupp.single x 1 : X →₀ ℕ) y + acc v y) ∧
            (∀ y : X, q.1.2 y = (p.1.2 - Finsupp.single x 1 : X →₀ ℕ) y - acc v y)) := by
        refine and_congr (forall_congr' fun y ↦ ?_) (forall_congr' fun y ↦ ?_)
        · rw [acc_cons, Finsupp.add_apply, Finsupp.add_apply, add_assoc]
        · rw [acc_cons, Finsupp.add_apply, Finsupp.tsub_apply, Nat.sub_add_eq]
      split_ifs with h1 h2 h3
      · simp only [sigmaFinConsEquiv_apply, flrnPMF_apply, Fin.prod_univ_succ,
          Fin.cons_zero, Fin.cons_succ, accPrefix_zero, accPrefix_cons_succ, add_zero]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [add_assoc]
      · simp only [sigmaFinConsEquiv_apply] at h2
        exact absurd (hiff.mpr h1) h2
      · simp only [sigmaFinConsEquiv_apply] at h3
        exact absurd (hiff.mp h3) h1
      · rw [mul_zero]
    · rw [dite_eq_right hx]
      symm
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      split_ifs with h
      · simp only [sigmaFinConsEquiv_apply] at h
        have hfx := h.2 x
        rw [acc_cons, Finsupp.add_apply, Finsupp.single_eq_same] at hfx
        have hqx : 1 ≤ q.1.2 x := by simpa using q.2.2 x
        omega
      · rfl

/-- Multiset-level formula for the `n`-step transition probability of `plMMO` for arbitrary
`p q : PlUrnTubes X`. -/
theorem plMMOIter_inl_multiset [Fintype X] [Nonempty X] (n : ℕ) (p q : PlUrnTubes X) :
    mmoIter plMMO n p (Sum.inl q) =
      ∑ χ ∈ (drawsLeFinset n (p.1.2 - unitMultiset X)).filter
        (fun χ ↦ (∀ y : X, q.1.1 y = p.1.1 y + χ y) ∧
          (∀ y : X, q.1.2 y = p.1.2 y - χ y)),
        polyaPMF n p.1.1 (plUrnTubes_fst_ne_zero p) χ := by
  rw [plMMOIter_inl_seq]
  refine sum_filter_acc_eq_sum_drawsLeFinset n p.1.2
    (fun χ ↦ (∀ y : X, q.1.1 y = p.1.1 y + χ y) ∧ (∀ y : X, q.1.2 y = p.1.2 y - χ y))
    (fun v ↦ ∏ i : Fin n,
      flrnPMF (p.1.1 + accPrefix v i)
        (add_accPrefix_ne_zero (plUrnTubes_fst_ne_zero p) v i) (v i))
    (polyaPMF n p.1.1 (plUrnTubes_fst_ne_zero p))
    (fun v hv ↦ tsub_acc_le_tsub_unitMultiset q.2.2 hv.2)
    (fun χ hχ ↦ by
      have hdeg : χ.degree = n :=
        (drawsLe_iff.mp (mem_drawsLeFinset_iff.mp (Finset.mem_filter.mp hχ).1)).1
      have hsupp : χ.support ⊆ p.1.1.support := fun y _ ↦ by
        have hy : 1 ≤ p.1.1 y := by simpa using p.2.1 y
        exact Finsupp.mem_support_iff.mpr (by omega)
      exact (polyaPMF_apply_eq_sum_accFiber hdeg hsupp).symm)

/-- Cumulative output formula for `mmoIter plMMO (n + 1) p (Sum.inr x)` for arbitrary
`p : PlUrnTubes X`. -/
theorem plMMOIter_inr [Fintype X] [Nonempty X] (n : ℕ) (p : PlUrnTubes X) (x : X) :
    mmoIter plMMO (n + 1) p (Sum.inr x) =
      ∑ K ∈ Finset.range (n + 1),
        ∑ χ ∈ (drawsLeFinset K (p.1.2 - unitMultiset X)).filter
          (fun χ ↦ (p.1.2 - χ) x = 1),
          polyaPMF K p.1.1 (plUrnTubes_fst_ne_zero p) χ *
            flrnPMF (p.1.1 + χ) (add_ne_zero_left (plUrnTubes_fst_ne_zero p) χ) x := by
  rw [mmoIter_succ_inr_eq_sum_range]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  classical
  let q : (X →₀ ℕ) → PlUrnTubes X := fun χ ↦
    if h : χ ≤ p.1.2 - unitMultiset X then
      ⟨(p.1.1 + χ, p.1.2 - χ), unitMultiset_le_add_left p.2.1 χ,
        unitMultiset_le_tsub_of_le_tsub p.2.2 h⟩
    else p
  rw [tsum_sum_filter_drawsLe_mul K (p.1.2 - unitMultiset X)
    (fun y' χ ↦ (∀ y : X, y'.1.1 y = p.1.1 y + χ y) ∧ (∀ y : X, y'.1.2 y = p.1.2 y - χ y))
    (polyaPMF K p.1.1 (plUrnTubes_fst_ne_zero p)) (fun y' ↦ mmoIter plMMO K p (Sum.inl y'))
    (fun y' ↦ plMMO y' (Sum.inr x)) (fun y' ↦ plMMOIter_inl_multiset K p y') q (fun y' χ hχ ↦ by
      have hle : χ ≤ p.1.2 - unitMultiset X := (drawsLe_iff.mp (mem_drawsLeFinset_iff.mp hχ)).2
      simp only [q, dite_eq_left hle, Subtype.ext_iff, Prod.ext_iff, Finsupp.ext_iff]; rfl),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun χ hχ ↦ ?_
  have hle : χ ≤ p.1.2 - unitMultiset X := (drawsLe_iff.mp (mem_drawsLeFinset_iff.mp hχ)).2
  simp only [q, dite_eq_left hle, plMMO_apply_inr]
  split_ifs <;> simp

/-- Sequence-level specialization of `plMMOIter_inl_seq` under `υ ≥ τ ≥ unitMultiset X`. -/
theorem plMMOIter_inl_seq_of_le [Fintype X] [Nonempty X] (n : ℕ) (υ τ : X →₀ ℕ)
    (hτ : unitMultiset X ≤ τ) (hυ : τ ≤ υ) (q : PlUrnTubes X) :
    mmoIter plMMO n ⟨(υ, τ), hτ.trans hυ, hτ⟩ (Sum.inl q) =
      ∑ v ∈ (Finset.univ : Finset (Fin n → X)).filter
        (fun v ↦ (∀ y : X, q.1.1 y = υ y + acc v y) ∧
          (∀ y : X, q.1.2 y = τ y - acc v y)),
        ∏ i : Fin n,
          flrnPMF (υ + accPrefix v i)
            (add_accPrefix_ne_zero (ne_zero_of_unitMultiset_le (hτ.trans hυ)) v i) (v i) :=
  plMMOIter_inl_seq n ⟨(υ, τ), hτ.trans hυ, hτ⟩ q

/-- Multiset-level specialization of `plMMOIter_inl_multiset` under `υ ≥ τ ≥ unitMultiset X`. -/
theorem plMMOIter_inl_multiset_of_le [Fintype X] [Nonempty X] (n : ℕ) (υ τ : X →₀ ℕ)
    (hτ : unitMultiset X ≤ τ) (hυ : τ ≤ υ) (q : PlUrnTubes X) :
    mmoIter plMMO n ⟨(υ, τ), hτ.trans hυ, hτ⟩ (Sum.inl q) =
      ∑ χ ∈ (drawsLeFinset n (τ - unitMultiset X)).filter
        (fun χ ↦ (∀ y : X, q.1.1 y = υ y + χ y) ∧
          (∀ y : X, q.1.2 y = τ y - χ y)),
        polyaPMF n υ (ne_zero_of_unitMultiset_le (hτ.trans hυ)) χ :=
  plMMOIter_inl_multiset n ⟨(υ, τ), hτ.trans hυ, hτ⟩ q

/-- Output probability specialization of `plMMOIter_inr` under `υ ≥ τ ≥ unitMultiset X`. -/
theorem plMMOIter_inr_of_le [Fintype X] [Nonempty X] (n : ℕ) (υ τ : X →₀ ℕ)
    (hτ : unitMultiset X ≤ τ) (hυ : τ ≤ υ) (x : X) :
    mmoIter plMMO (n + 1) ⟨(υ, τ), hτ.trans hυ, hτ⟩ (Sum.inr x) =
      ∑ K ∈ Finset.range (n + 1),
        ∑ χ ∈ (drawsLeFinset K (τ - unitMultiset X)).filter
          (fun χ ↦ (τ - χ) x = 1),
          polyaPMF K υ (ne_zero_of_unitMultiset_le (hτ.trans hυ)) χ *
            flrnPMF (υ + χ)
              (add_ne_zero_left (ne_zero_of_unitMultiset_le (hτ.trans hυ)) χ) x :=
  plMMOIter_inr n ⟨(υ, τ), hτ.trans hυ, hτ⟩ x

/-- After `p.1.2.degree - Fintype.card X + 1` steps, the Pólya MMO assigns zero mass to all
non-terminal states. -/
theorem plMMOIter_support_inr [Fintype X] [Nonempty X] (p q : PlUrnTubes X) :
    mmoIter plMMO (p.1.2.degree - Fintype.card X + 1) p (Sum.inl q) = 0 := by
  rw [plMMOIter_inl_multiset]
  have hlt : (p.1.2 - unitMultiset X).degree < p.1.2.degree - Fintype.card X + 1 := by
    rw [degree_tsub_unitMultiset p.2.2]
    omega
  rw [drawsLeFinset_eq_empty_of_lt hlt, Finset.filter_empty, Finset.sum_empty]

/-- At `p.1.2.degree - Fintype.card X + 1` steps, the Pólya MMO output on `Sum.inr x` equals
`plffProb p.1.1 p.1.2 _ x`. -/
theorem plMMOIter_inr_eq_plffProb [Fintype X] [Nonempty X] (p : PlUrnTubes X) (x : X) :
    mmoIter plMMO (p.1.2.degree - Fintype.card X + 1) p (Sum.inr x) =
      plffProb p.1.1 p.1.2 (plUrnTubes_fst_ne_zero p) x := by
  rw [plMMOIter_inr]
  have hcongr : (∑ K ∈ Finset.range (p.1.2.degree - Fintype.card X + 1),
      ∑ χ ∈ (drawsLeFinset K (p.1.2 - unitMultiset X)).filter (fun χ ↦ (p.1.2 - χ) x = 1),
        polyaPMF K p.1.1 (plUrnTubes_fst_ne_zero p) χ *
          flrnPMF (p.1.1 + χ) (add_ne_zero_left (plUrnTubes_fst_ne_zero p) χ) x) =
      ∑ K ∈ Finset.range (p.1.2.degree - Fintype.card X + 1),
        ∑ χ ∈ (drawsLeFinset K (p.1.2 - unitMultiset X)).filter (fun χ ↦ (p.1.2 - χ) x = 1),
          polyaPMF χ.degree p.1.1 (plUrnTubes_fst_ne_zero p) χ *
            flrnPMF (p.1.1 + χ) (add_ne_zero_left (plUrnTubes_fst_ne_zero p) χ) x := by
    refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun χ hχ ↦ ?_
    rw [Finset.mem_filter, mem_drawsLeFinset_iff, drawsLe_iff] at hχ
    rw [hχ.1.1]
  rw [hcongr, sum_range_filter_drawsLeFinset_eq_firstFullDraws p.2.2 x
    (fun χ ↦ polyaPMF χ.degree p.1.1 (plUrnTubes_fst_ne_zero p) χ *
      flrnPMF (p.1.1 + χ) (add_ne_zero_left (plUrnTubes_fst_ne_zero p) χ) x),
    plffProb_def]

/-- The Pólya first-full probabilities sum to `1` over all colours `x : X` whenever
`[Nonempty X]`, `unitMultiset X ≤ υ`, and `unitMultiset X ≤ τ`. -/
theorem sum_plffProb_eq_one [Fintype X] [Nonempty X] (υ τ : X →₀ ℕ)
    (hυ : unitMultiset X ≤ υ) (hτ : unitMultiset X ≤ τ) :
    ∑ x : X, plffProb υ τ (ne_zero_of_unitMultiset_le hυ) x = 1 :=
  sum_eq_one_of_mmoIter_support_inr plMMO (τ.degree - Fintype.card X + 1) ⟨(υ, τ), hυ, hτ⟩
    (plffProb υ τ (ne_zero_of_unitMultiset_le hυ)) (plMMOIter_support_inr ⟨(υ, τ), hυ, hτ⟩)
    (plMMOIter_inr_eq_plffProb ⟨(υ, τ), hυ, hτ⟩)

/-- `HasSum` normalization for `plffProb υ τ _`. -/
theorem hasSum_plffProb [Fintype X] [Nonempty X] (υ τ : X →₀ ℕ)
    (hυ : unitMultiset X ≤ υ) (hτ : unitMultiset X ≤ τ) :
    HasSum (plffProb υ τ (ne_zero_of_unitMultiset_le hυ)) 1 := by
  simpa only [sum_plffProb_eq_one υ τ hυ hτ] using
    hasSum_fintype (plffProb υ τ (ne_zero_of_unitMultiset_le hυ))

/-- Pólya first-full probability distribution on a nonempty finite colour type `X` for urn `υ`
and tubes `τ` satisfying `unitMultiset X ≤ υ` and `unitMultiset X ≤ τ`. -/
def plffPMF [Fintype X] [Nonempty X] (υ τ : X →₀ ℕ)
    (hυ : unitMultiset X ≤ υ) (hτ : unitMultiset X ≤ τ) : PMF X :=
  PMF.ofFintype (plffProb υ τ (ne_zero_of_unitMultiset_le hυ)) (sum_plffProb_eq_one υ τ hυ hτ)

theorem plffPMF_def [Fintype X] [Nonempty X] (υ τ : X →₀ ℕ)
    (hυ : unitMultiset X ≤ υ) (hτ : unitMultiset X ≤ τ) :
    plffPMF υ τ hυ hτ =
      PMF.ofFintype (plffProb υ τ (ne_zero_of_unitMultiset_le hυ))
        (sum_plffProb_eq_one υ τ hυ hτ) := by rfl

@[simp]
theorem plffPMF_apply [Fintype X] [Nonempty X] (υ τ : X →₀ ℕ)
    (hυ : unitMultiset X ≤ υ) (hτ : unitMultiset X ≤ τ) (x : X) :
    plffPMF υ τ hυ hτ x = plffProb υ τ (ne_zero_of_unitMultiset_le hυ) x := by rfl

@[grind =]
theorem toReal_plffPMF_apply [Fintype X] [Nonempty X] (υ τ : X →₀ ℕ)
    (hυ : unitMultiset X ≤ υ) (hτ : unitMultiset X ≤ τ) (x : X) :
    (plffPMF υ τ hυ hτ x).toReal =
      (plffProb υ τ (ne_zero_of_unitMultiset_le hυ) x).toReal := by rfl

/-- Step-by-step Kleisli iteration probabilities (`n = 1, 2, 3, 4`) of the Pólya first-full
Markov model with output starting from urn `1|0⟩ + 1|1⟩` and tubes `2|0⟩ + 3|1⟩`. -/
theorem plMMO_example_iterates :
    let p₀ : PlUrnTubes (Fin 2) :=
      ⟨(Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 0 2 + Finsupp.single 1 3),
        Fin.forall_fin_two.mpr ⟨by simp, by simp⟩, Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩
    let p₁ : PlUrnTubes (Fin 2) :=
      ⟨(Finsupp.single 0 2 + Finsupp.single 1 1, Finsupp.single 0 1 + Finsupp.single 1 3),
        Fin.forall_fin_two.mpr ⟨by simp, by simp⟩, Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩
    let p₂ : PlUrnTubes (Fin 2) :=
      ⟨(Finsupp.single 0 1 + Finsupp.single 1 2, Finsupp.single 0 2 + Finsupp.single 1 2),
        Fin.forall_fin_two.mpr ⟨by simp, by simp⟩, Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩
    let p₃ : PlUrnTubes (Fin 2) :=
      ⟨(Finsupp.single 0 2 + Finsupp.single 1 2, Finsupp.single 0 1 + Finsupp.single 1 2),
        Fin.forall_fin_two.mpr ⟨by simp, by simp⟩, Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩
    let p₄ : PlUrnTubes (Fin 2) :=
      ⟨(Finsupp.single 0 1 + Finsupp.single 1 3, Finsupp.single 0 2 + Finsupp.single 1 1),
        Fin.forall_fin_two.mpr ⟨by simp, by simp⟩, Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩
    let p₅ : PlUrnTubes (Fin 2) :=
      ⟨(Finsupp.single 0 2 + Finsupp.single 1 3, Finsupp.single 0 1 + Finsupp.single 1 1),
        Fin.forall_fin_two.mpr ⟨by simp, by simp⟩, Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩
    (mmoIter plMMO 1 p₀ (Sum.inl p₁) = 1 / 2 ∧
      mmoIter plMMO 1 p₀ (Sum.inl p₂) = 1 / 2) ∧
    (mmoIter plMMO 2 p₀ (Sum.inr 0) = 1 / 3 ∧
      mmoIter plMMO 2 p₀ (Sum.inl p₃) = 1 / 3 ∧
      mmoIter plMMO 2 p₀ (Sum.inl p₄) = 1 / 3) ∧
    (mmoIter plMMO 3 p₀ (Sum.inr 0) = 1 / 2 ∧
      mmoIter plMMO 3 p₀ (Sum.inl p₅) = 1 / 4 ∧
      mmoIter plMMO 3 p₀ (Sum.inr 1) = 1 / 4) ∧
    (mmoIter plMMO 4 p₀ (Sum.inr 0) = 3 / 5 ∧
      mmoIter plMMO 4 p₀ (Sum.inr 1) = 2 / 5) := by
  intro p₀ p₁ p₂ p₃ p₄ p₅
  have h := two_three_mmoIter_trace plMMO p₀ p₁ p₂ p₃ p₄ p₅
    (fun heq ↦ by simpa +zetaDelta using DFunLike.congr_fun (congr_arg (·.1.2) heq) 0)
    (fun heq ↦ by simpa +zetaDelta using DFunLike.congr_fun (congr_arg (·.1.2) heq) 0)
    (isBinStep_of_map_step (plMMO_def p₀) (flrnPMF_fin2_pair _))
    (isBinStep_of_map_step (plMMO_def p₁) (flrnPMF_fin2_pair _))
    (isBinStep_of_map_step (plMMO_def p₂) (flrnPMF_fin2_pair _))
    (isBinStep_of_map_step (plMMO_def p₃) (flrnPMF_fin2_pair _))
    (isBinStep_of_map_step (plMMO_def p₄) (flrnPMF_fin2_pair _))
    (isBinStep_of_map_step (plMMO_def p₅) (flrnPMF_fin2_pair _))
  exact ⟨⟨eq_of_coe_nnreal h.1 (1 / 2), eq_of_coe_nnreal h.2.1 (1 / 2)⟩,
    ⟨eq_of_coe_nnreal h.2.2.1 (1 / 3), eq_of_coe_nnreal h.2.2.2.1 (1 / 3),
      eq_of_coe_nnreal h.2.2.2.2.1 (1 / 3)⟩,
    ⟨eq_of_coe_nnreal h.2.2.2.2.2.1 (1 / 2), eq_of_coe_nnreal h.2.2.2.2.2.2.1 (1 / 4),
      eq_of_coe_nnreal h.2.2.2.2.2.2.2.1 (1 / 4)⟩,
    ⟨eq_of_coe_nnreal h.2.2.2.2.2.2.2.2.1 (3 / 5),
      eq_of_coe_nnreal h.2.2.2.2.2.2.2.2.2 (2 / 5)⟩⟩

end PolyaMMO

end

end Papers.arxiv_2110_02155
