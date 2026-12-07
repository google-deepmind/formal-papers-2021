module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabella Panaccione, "Attaining Sudan's
   decoding radius with no genus penalty for algebraic geometry codes", arXiv:2103.11188 (v2),
   https://arxiv.org/abs/2103.11188. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11188.Basic

/-!
# Ehrhard's Unique Decoding Algorithm up to Half the Designed Distance

This module formalizes Section 2 and `[E92, Proposition 1]`
(`\label{rem:9293}`, Appendix B `\label{sec:appendix}`) of Isabella Panaccione, *"Attaining Sudan's
decoding radius with no genus penalty for algebraic geometry codes"* (`arXiv:2103.11188v2`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_11188.riemannRochSpace_sub_errorDivisor_le_locatorStepSpace`,
  `Papers.arxiv_2103_11188.riemannRochSpace_sub_errorDivisor_le_locatorStepSpace_one`:
  inclusion `L(F₀ - D_e) ≤ S_m(F₀)` for all `1 ≤ m`, without assuming `supp(F₀) ∩ P = ∅`.
- `Papers.arxiv_2103_11188.recoverErrorSection`,
  `Papers.arxiv_2103_11188.recoverErrorSection_of_support_subset`,
  `Papers.arxiv_2103_11188.riemannRochSpace_sub_errorDivisor_eq_bot_of_designedDistance_le`:
  error recovery `fe = π(Λ * fy) / Λ` from any nonzero `Λ ∈ L(F₀ - D_e)`
  and triviality when `d^* ≤ wt(e')`.
- `Papers.arxiv_2103_11188.exactSeqBridgeMap`,
  `Papers.arxiv_2103_11188.ker_exactSeqBridgeMap`,
  `Papers.arxiv_2103_11188.locatorStepSpace_one_finrank_bounds`: exact sequence
  `0 → L(F₀ - D_e) → S_1(F₀) → L(G + F₀ - D + D_e)` and dimension sandwich.
- `Papers.arxiv_2103_11188.locatorStepSpace_one_bad_point_card_le`,
  `Papers.arxiv_2103_11188.locatorStepSpace_one_eq_inter_bad_point_card_le`,
  `Papers.arxiv_2103_11188.ehrhard_dichotomy`: proofs of `[E93, Lemmas 1–2]` and
  `\label{prop:chiave}` for `S_1(F₀)`.
- `Papers.arxiv_2103_11188.ehrhardAdapt`,
  `Papers.arxiv_2103_11188.ehrhard_unique_decoding_termination`,
  `Papers.arxiv_2103_11188.ehrhard_unique_decoding_correct`,
  `Papers.arxiv_2103_11188.ehrhard_unique_decoding_from_receivedWord`,
  `Papers.arxiv_2103_11188.ehrhard_unique_decoding`: Ehrhard's divisor-adaptation
  algorithm, termination in `m ≤ g` steps, and unique recovery.
- `Papers.arxiv_2103_11188.`
  `locatorStepSpace_one_eq_riemannRochSpace_sub_errorDivisor_of_deg_add_lt`:
  Ehrhard's 1992 sufficient condition `deg F₀ + t < d^* → S_1(F₀) = L(F₀ - D_e)`
  (`\label{rem:9293}`, `[E92, Prop. 1]`).

## Source correspondence

- `ms.tex` (`arXiv:2103.11188v2`):
  - Section 2.1 (`ms.tex:350–367`): `recoverErrorSection`,
    `recoverErrorSection_of_support_subset`,
    `riemannRochSpace_sub_errorDivisor_eq_bot_of_designedDistance_le`.
  - Section 2.2 (`ms.tex:370–485`): `ehrhard_dichotomy`, `exactSeqBridgeMap`,
    `locatorStepSpace_one_finrank_bounds`, `ehrhardAdapt`, `ehrhard_unique_decoding_correct`.
  - Appendix B (`ms.tex:1061–1081`, `[E92, Proposition 1]`):
    `locatorStepSpace_one_eq_riemannRochSpace_sub_errorDivisor_of_deg_add_lt`.

## Formalization Notes

None in Section 2 or `[E92, Prop. 1]`.
-/

public section

namespace Papers.arxiv_2103_11188

open scoped BigOperators
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Divisor

/-! ### Part 1: Inclusion `L(F₀ - D_e) ≤ S_m(F₀)` and Main Recovery Theorem -/

section ErrorLocatorInclusion

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]

private lemma finiteDimensional_rr_sub {D : Divisor k F} {S : Submodule k F}
    (hF : IsFunctionField k F) (hS : S ≤ riemannRochSpace D) : FiniteDimensional k S := by
  have := finiteDimensional_riemannRochSpace hF D
  exact Module.Finite.of_injective (Submodule.inclusion hS) (Submodule.inclusion_injective hS)

private lemma mul_fe_mem_sub {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {G' : Divisor k F} (hG' : ∀ i, G'.coeff (P i) = 0)
    {fe : riemannRochSpace G'} {e : ι → k} (hfe : goppaEvalLinearMap hP hG' fe = e)
    {A : Divisor k F} {Λ : F} (hΛ : Λ ∈ riemannRochSpace (A - errorDivisor P e)) :
    Λ * fe.1 ∈ riemannRochSpace (A + G' - goppaEvalDivisor P) := by
  have hprod := mul_mem_riemannRochSpace_add hΛ
    (mem_riemannRochSpace_sub_add_errorDivisor hPinj hP hG' hfe)
  rwa [show A - errorDivisor P e + (G' - goppaEvalDivisor P + errorDivisor P e) =
      A + G' - goppaEvalDivisor P by abel] at hprod

private lemma mul_fe_mem_add_errorDivisor {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {G' : Divisor k F} (hG' : ∀ i, G'.coeff (P i) = 0)
    {fe : riemannRochSpace G'} {e : ι → k} (hfe : goppaEvalLinearMap hP hG' fe = e)
    {A : Divisor k F} {Λ : F} (hΛ : Λ ∈ riemannRochSpace A) :
    Λ * fe.1 ∈ riemannRochSpace (A + G' - goppaEvalDivisor P + errorDivisor P e) := by
  have hprod := mul_mem_riemannRochSpace_add hΛ
    (mem_riemannRochSpace_sub_add_errorDivisor hPinj hP hG' hfe)
  rwa [show A + (G' - goppaEvalDivisor P + errorDivisor P e) =
      A + G' - goppaEvalDivisor P + errorDivisor P e by abel] at hprod

private lemma mul_fy_eq_add {fc fe fy Λ : F} (hfy : fy = fc + fe) :
    Λ * fy = Λ * fc + Λ * fe :=
  (congrArg (Λ * ·) hfy).trans (mul_add Λ fc fe)

/-- If `supp(e) ⊆ supp(e')`, then `D_e ≤ D_{e'}`. -/
theorem errorDivisor_mono_of_support_subset (P : ι → Place k F) {e e' : ι → k}
    (hsupp : ∀ i, e i ≠ 0 → e' i ≠ 0) : errorDivisor P e ≤ errorDivisor P e' := by
  classical
  rw [errorDivisor_def, errorDivisor_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_)
    fun i _ _ ↦ WeilDivisor.ofPoint_nonneg (P i)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hsupp i hi

/-- For any `1 ≤ m` and `Λ ∈ L(F₀ - D_e)`, `Λ * fy ^ m ∈ L(F₀ + m • G) ⊔ L(F₀ + m • G' - D)`,
without requiring `supp(F₀) ∩ P = ∅`. -/
theorem mul_mem_sup_of_mem_sub_errorDivisor {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F} (hG' : ∀ i, G'.coeff (P i) = 0)
    (hGG' : G ≤ G') {fc : riemannRochSpace G} {fe : riemannRochSpace G'} {e : ι → k}
    (hfe : goppaEvalLinearMap hP hG' fe = e) {fy : F} (hfy : fy = fc.1 + fe.1)
    (m : ℕ) {Λ : F} (hΛ : Λ ∈ riemannRochSpace (F₀ - errorDivisor P e)) :
    Λ * fy ^ m ∈
      riemannRochSpace (F₀ + m • G) ⊔ riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P) := by
  have hfc_pow : fc.1 ^ m ∈ riemannRochSpace (m • G) := by
    simpa [natCast_zsmul] using pow_mem_riemannRochSpace_zsmul fc.2 m
  have hΛfc : Λ * fc.1 ^ m ∈ riemannRochSpace (F₀ + m • G) :=
    riemannRochSpace_mono (add_le_add_left (sub_le_self F₀ (errorDivisor_nonneg P e)) (m • G))
      (mul_mem_riemannRochSpace_add hΛ hfc_pow)
  have hfe_sub := mem_riemannRochSpace_sub_add_errorDivisor hPinj hP hG' hfe
  have hfcG' : fc.1 ∈ riemannRochSpace G' := riemannRochSpace_mono hGG' fc.2
  have hterm : ∀ j ∈ Finset.range m, Λ * (fc.1 ^ j * fe.1 ^ (m - j) * (m.choose j : F)) ∈
      riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P) := by
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    have hprod : Λ * (fc.1 ^ j * fe.1 ^ (m - j)) ∈
        riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P) := by
      rw [show m - j = 1 + (m - j - 1) by omega, pow_add, pow_one]
      have hmem := mul_mem_riemannRochSpace_add hΛ
        (mul_mem_riemannRochSpace_add (pow_mem_riemannRochSpace_zsmul hfcG' j)
          (mul_mem_riemannRochSpace_add hfe_sub (pow_mem_riemannRochSpace_zsmul fe.2 (m - j - 1))))
      have hdiv : F₀ - errorDivisor P e + ((j : ℤ) • G' +
          (G' - goppaEvalDivisor P + errorDivisor P e + ((m - j - 1 : ℕ) : ℤ) • G')) =
          F₀ + m • G' - goppaEvalDivisor P := by
        have hsum : (j : ℤ) + 1 + ((m - j - 1 : ℕ) : ℤ) = (m : ℤ) := by omega
        ext Q
        simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
          WeilDivisor.coeff_nsmul]
        linear_combination (G'.coeff Q) * hsum
      rwa [hdiv] at hmem
    rw [show Λ * (fc.1 ^ j * fe.1 ^ (m - j) * (m.choose j : F)) =
        (m.choose j : k) • (Λ * (fc.1 ^ j * fe.1 ^ (m - j))) by
      simp [Algebra.smul_def, mul_comm, mul_assoc]]
    exact Submodule.smul_mem _ _ hprod
  have hexpand : Λ * fy ^ m = Λ * fc.1 ^ m +
      ∑ j ∈ Finset.range m, Λ * (fc.1 ^ j * fe.1 ^ (m - j) * (m.choose j : F)) := by
    rw [hfy, add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
      Nat.cast_one, mul_one, mul_add, add_comm (Λ * fc.1 ^ m), Finset.mul_sum]
  rw [hexpand]
  exact Submodule.add_mem_sup hΛfc (Submodule.sum_mem _ hterm)

/-- For all `m : ℕ`, `L(F₀ - D_e) ≤ S_m(F₀)` unconditionally on `supp(F₀)`. -/
theorem riemannRochSpace_sub_errorDivisor_le_locatorStepSpace {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) (F₀ : Divisor k F)
    {G G' : Divisor k F} (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G')
    {fc : riemannRochSpace G} {fe : riemannRochSpace G'} {e : ι → k}
    (hfe : goppaEvalLinearMap hP hG' fe = e) {fy : F} (hfy : fy = fc.1 + fe.1)
    (m : ℕ) :
    riemannRochSpace (F₀ - errorDivisor P e) ≤ locatorStepSpace P G G' fy m F₀ := fun _ hΛ ↦
  mem_locatorStepSpace_iff.mpr
    ⟨riemannRochSpace_mono (sub_le_self F₀ (errorDivisor_nonneg P e)) hΛ,
      mul_mem_sup_of_mem_sub_errorDivisor hPinj hP hG' hGG' hfe hfy m hΛ⟩

/-- For `m = 1`, `L(F₀ - D_e) ≤ S_1(F₀)`. -/
theorem riemannRochSpace_sub_errorDivisor_le_locatorStepSpace_one {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) (F₀ : Divisor k F)
    {G G' : Divisor k F} (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G')
    {fc : riemannRochSpace G} {fe : riemannRochSpace G'} {e : ι → k}
    (hfe : goppaEvalLinearMap hP hG' fe = e) {fy : F} (hfy : fy = fc.1 + fe.1) :
    riemannRochSpace (F₀ - errorDivisor P e) ≤ locatorStepSpace P G G' fy 1 F₀ :=
  riemannRochSpace_sub_errorDivisor_le_locatorStepSpace hPinj hP F₀ hG' hGG' hfe hfy 1

end ErrorLocatorInclusion

section MainRecoveryTheorem

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]

/-- **Theorem**: Under `IsAmbientSplitting P F₀ G G' 1 Z`, any nonzero
`Λ ∈ L(F₀ - D_e)` satisfies `Λ * fy ∈ L(F₀ + 1 • G) ⊔ L(F₀ + 1 • G' - D)`,
`π(Λ * fy) = Λ * fe`, and hence `π(Λ * fy) / Λ = fe`. -/
theorem recoverErrorSection {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F} (hG' : ∀ i, G'.coeff (P i) = 0)
    (hGG' : G ≤ G') {Z : Submodule k F} (hZ : IsAmbientSplitting P F₀ G G' 1 Z)
    {fc : riemannRochSpace G} {fe : riemannRochSpace G'} {e : ι → k}
    (hfe : goppaEvalLinearMap hP hG' fe = e) {fy : F} (hfy : fy = fc.1 + fe.1) {Λ : F}
    (hΛ : Λ ∈ riemannRochSpace (F₀ - errorDivisor P e)) (hΛ0 : Λ ≠ 0) :
    ∃ hmem : Λ * fy ∈ riemannRochSpace (F₀ + 1 • G'),
      Λ * fy ∈
          riemannRochSpace (F₀ + 1 • G) ⊔ riemannRochSpace (F₀ + 1 • G' - goppaEvalDivisor P) ∧
        (projErrorSummand hZ ⟨Λ * fy, hmem⟩ : F) = Λ * fe.1 ∧
        (projErrorSummand hZ ⟨Λ * fy, hmem⟩ : F) / Λ = fe.1 := by
  have hΛF₀ := riemannRochSpace_mono (sub_le_self F₀ (errorDivisor_nonneg P e)) hΛ
  have hfyG' : fy ∈ riemannRochSpace G' :=
    hfy ▸ add_mem (riemannRochSpace_mono hGG' fc.2) fe.2
  have hmem : Λ * fy ∈ riemannRochSpace (F₀ + 1 • G') := by
    rw [one_nsmul]; exact mul_mem_riemannRochSpace_add hΛF₀ hfyG'
  have hsup : Λ * fy ∈
      riemannRochSpace (F₀ + 1 • G) ⊔ riemannRochSpace (F₀ + 1 • G' - goppaEvalDivisor P) := by
    simpa only [pow_one] using
      mul_mem_sup_of_mem_sub_errorDivisor hPinj hP hG' hGG' hfe hfy 1 hΛ
  have hΛfc : Λ * fc.1 ∈ riemannRochSpace (F₀ + 1 • G) := by
    rw [one_nsmul]; exact mul_mem_riemannRochSpace_add hΛF₀ fc.2
  have hΛfe : Λ * fe.1 ∈ riemannRochSpace (F₀ + 1 • G' - goppaEvalDivisor P) := by
    rw [one_nsmul]; exact mul_fe_mem_sub hPinj hP hG' hfe hΛ
  have hproj : (projErrorSummand hZ ⟨Λ * fy, hmem⟩ : F) = Λ * fe.1 :=
    projErrorSummand_eq_of_add hZ hmem hΛfc hΛfe (mul_fy_eq_add hfy)
  exact ⟨hmem, hsup, hproj, by rw [hproj, mul_div_cancel_left₀ _ hΛ0]⟩

/-- Remark (`ms.tex:361–363`): error recovery also succeeds from any nonzero `Λ ∈ L(F₀ - D_{e'})`
whenever `supp(e) ⊆ supp(e')`. -/
theorem recoverErrorSection_of_support_subset {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F}
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G') {Z : Submodule k F}
    (hZ : IsAmbientSplitting P F₀ G G' 1 Z) {fc : riemannRochSpace G} {fe : riemannRochSpace G'}
    {e e' : ι → k} (hfe : goppaEvalLinearMap hP hG' fe = e) {fy : F} (hfy : fy = fc.1 + fe.1)
    (hsupp : ∀ i, e i ≠ 0 → e' i ≠ 0) {Λ : F}
    (hΛ : Λ ∈ riemannRochSpace (F₀ - errorDivisor P e')) (hΛ0 : Λ ≠ 0) :
    ∃ hmem : Λ * fy ∈ riemannRochSpace (F₀ + 1 • G'),
      (projErrorSummand hZ ⟨Λ * fy, hmem⟩ : F) / Λ = fe.1 := by
  obtain ⟨hmem, _, _, hdiv⟩ := recoverErrorSection hPinj hP hG' hGG' hZ hfe hfy
    (riemannRochSpace_mono (sub_le_sub_left (errorDivisor_mono_of_support_subset P hsupp) F₀) hΛ)
    hΛ0
  exact ⟨hmem, hdiv⟩

/-- Remark (`ms.tex:364–367`): under `(F₀ + G).degree < n`, if `d^* ≤ wt(e')`, then
`L(F₀ - D_{e'}) = ⊥`. -/
theorem riemannRochSpace_sub_errorDivisor_eq_bot_of_designedDistance_le [DecidableEq k]
    (hF : IsFunctionField k F) {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {F₀ G : Divisor k F} (hdeg : (F₀ + G).degree < Fintype.card ι) {e' : ι → k}
    (hwt : designedDistance P G ≤ (hammingNorm e' : ℤ)) :
    riemannRochSpace (F₀ - errorDivisor P e') = ⊥ := by
  apply riemannRochSpace_eq_bot_of_neg_deg hF
  rw [designedDistance_eq] at hwt; rw [map_sub, degree_errorDivisor hP]; rw [map_add] at hdeg
  omega

end MainRecoveryTheorem

/-! ### Part 2: Exact Sequence and Dimension Bound -/

section ExactSequenceAndDimension

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]

/-- Divisor lattice identity `(F₀ + G) ⊓ (F₀ + G' - D + D_e) = G + F₀ - D + D_e` when `G ≤ G'`
and both avoid `P`. -/
theorem inf_add_goppaEvalDivisor_sub_add_errorDivisor {P : ι → Place k F}
    (hPinj : Function.Injective P) (F₀ : Divisor k F) {G G' : Divisor k F}
    (hG : ∀ i, G.coeff (P i) = 0) (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G')
    (e : ι → k) :
    (F₀ + G) ⊓ (F₀ + G' - goppaEvalDivisor P + errorDivisor P e) =
      G + F₀ - goppaEvalDivisor P + errorDivisor P e := by
  classical
  ext Q
  by_cases hQ : ∃ i, P i = Q
  · obtain ⟨i, rfl⟩ := hQ
    change min ((F₀ + G).coeff (P i))
        ((F₀ + G' - goppaEvalDivisor P + errorDivisor P e).coeff (P i)) =
      (G + F₀ - goppaEvalDivisor P + errorDivisor P e).coeff (P i)
    simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, hG i, hG' i,
      coeff_goppaEvalDivisor_apply hPinj i, coeff_errorDivisor_apply hPinj e i]
    split_ifs <;> omega
  · push Not at hQ
    change min ((F₀ + G).coeff Q)
        ((F₀ + G' - goppaEvalDivisor P + errorDivisor P e).coeff Q) =
      (G + F₀ - goppaEvalDivisor P + errorDivisor P e).coeff Q
    simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_sub,
      coeff_goppaEvalDivisor_of_forall_ne fun i ↦ (hQ i).symm,
      coeff_errorDivisor_of_forall_ne e fun i ↦ (hQ i).symm, sub_zero, add_zero]
    have hle : G.coeff Q ≤ G'.coeff Q := hGG' Q
    rw [min_eq_left (by omega), add_comm]

/-- For `Γ ∈ S_1(F₀)`, subtracting `π(Γ * fy)` leaves `Γ * fy - π(Γ * fy)` in `L(F₀ + G)`. -/
theorem sub_projErrorSummand_mem_of_mem_locatorStepSpace {P : ι → Place k F}
    {F₀ G G' : Divisor k F} {fy : F} (hfy : fy ∈ riemannRochSpace G')
    {Z : Submodule k F} (hZ : IsAmbientSplitting P F₀ G G' 1 Z)
    {Γ : F} (hΓ : Γ ∈ locatorStepSpace P G G' fy 1 F₀) :
    Γ * fy -
        (projErrorSummand hZ
          (mulPowLinearMap hfy 1 F₀ ⟨Γ, (mem_locatorStepSpace_iff.mp hΓ).1⟩) : F) ∈
      riemannRochSpace (F₀ + G) := by
  have hΓF₀ := (mem_locatorStepSpace_iff.mp hΓ).1
  have hmul : Γ * fy ∈
      riemannRochSpace (F₀ + 1 • G) ⊔ riemannRochSpace (F₀ + 1 • G' - goppaEvalDivisor P) := by
    simpa [pow_one] using (mem_locatorStepSpace_iff.mp hΓ).2
  obtain ⟨g, hg, h, hh, hgh⟩ := Submodule.mem_sup.mp hmul
  have hproj : (projErrorSummand hZ (mulPowLinearMap hfy 1 F₀ ⟨Γ, hΓF₀⟩) : F) = h :=
    projErrorSummand_eq_of_add hZ (mulPowLinearMap hfy 1 F₀ ⟨Γ, hΓF₀⟩).2 hg hh
      (by simp [coe_mulPowLinearMap_apply, hgh.symm])
  rw [hproj, ← hgh, add_sub_cancel_right]
  rwa [one_nsmul] at hg

private lemma exactSeqBridgeMap_mem {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G') {Z : Submodule k F}
    (hZ : IsAmbientSplitting P F₀ G G' 1 Z) {fc : riemannRochSpace G}
    {fe : riemannRochSpace G'} {e : ι → k} (hfe : goppaEvalLinearMap hP hG' fe = e)
    {fy : F} (hfy : fy = fc.1 + fe.1) (hfy_mem : fy ∈ riemannRochSpace G')
    (Γ : locatorStepSpace P G G' fy 1 F₀) :
    Γ.1 * fe.1 -
        (projErrorSummand hZ
          (mulPowLinearMap hfy_mem 1 F₀ ⟨Γ.1, (mem_locatorStepSpace_iff.mp Γ.2).1⟩) : F) ∈
      riemannRochSpace (G + F₀ - goppaEvalDivisor P + errorDivisor P e) := by
  have hΓF₀ := (mem_locatorStepSpace_iff.mp Γ.2).1
  set h : F := (projErrorSummand hZ (mulPowLinearMap hfy_mem 1 F₀ ⟨Γ.1, hΓF₀⟩) : F)
  have hsub := sub_projErrorSummand_mem_of_mem_locatorStepSpace hfy_mem hZ Γ.2
  have h1 : Γ.1 * fe.1 - h ∈ riemannRochSpace (F₀ + G) := by
    have hmul := mul_fy_eq_add (Λ := Γ.1) hfy
    rw [show Γ.1 * fe.1 - h = (Γ.1 * fy - h) - Γ.1 * fc.1 by linear_combination -hmul]
    exact sub_mem hsub (mul_mem_riemannRochSpace_add hΓF₀ fc.2)
  have hh_mem : h ∈ riemannRochSpace (F₀ + G' - goppaEvalDivisor P + errorDivisor P e) :=
    riemannRochSpace_mono (by
      rw [one_nsmul]; exact le_add_of_nonneg_right (errorDivisor_nonneg P e))
      (projErrorSummand hZ (mulPowLinearMap hfy_mem 1 F₀ ⟨Γ.1, hΓF₀⟩)).2
  have hinter : Γ.1 * fe.1 - h ∈
      riemannRochSpace ((F₀ + G) ⊓ (F₀ + G' - goppaEvalDivisor P + errorDivisor P e)) := by
    rw [riemannRochSpace_inf]
    exact ⟨h1, sub_mem (mul_fe_mem_add_errorDivisor hPinj hP hG' hfe hΓF₀) hh_mem⟩
  rwa [inf_add_goppaEvalDivisor_sub_add_errorDivisor hPinj F₀ hG hG' hGG' e] at hinter

/-- The bridge homomorphism `Φ : S_1(F₀) →ₗ[k] L(G + F₀ - D + D_e)` given by
`Γ ↦ Γ * fe - π(Γ * fy)`. -/
noncomputable def exactSeqBridgeMap {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G') {Z : Submodule k F}
    (hZ : IsAmbientSplitting P F₀ G G' 1 Z) {fc : riemannRochSpace G}
    {fe : riemannRochSpace G'} {e : ι → k} (hfe : goppaEvalLinearMap hP hG' fe = e)
    {fy : F} (hfy : fy = fc.1 + fe.1) :
    locatorStepSpace P G G' fy 1 F₀ →ₗ[k]
      riemannRochSpace (G + F₀ - goppaEvalDivisor P + errorDivisor P e) :=
  have hfy_mem : fy ∈ riemannRochSpace G' :=
    hfy ▸ add_mem (riemannRochSpace_mono hGG' fc.2) fe.2
  have hle := locatorStepSpace_le_riemannRochSpace P G G' fy 1 F₀
  let rawMap : locatorStepSpace P G G' fy 1 F₀ →ₗ[k] F :=
    ((LinearMap.mulRight k fe.1).comp (Submodule.subtype _)) -
      ((Submodule.subtype _).comp
        ((projErrorSummand hZ).comp
          ((mulPowLinearMap hfy_mem 1 F₀).comp (Submodule.inclusion hle))))
  rawMap.codRestrict _ (exactSeqBridgeMap_mem hPinj hP hG hG' hGG' hZ hfe hfy hfy_mem)

@[simp]
theorem coe_exactSeqBridgeMap_apply {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G') {Z : Submodule k F}
    (hZ : IsAmbientSplitting P F₀ G G' 1 Z) {fc : riemannRochSpace G}
    {fe : riemannRochSpace G'} {e : ι → k} (hfe : goppaEvalLinearMap hP hG' fe = e)
    {fy : F} (hfy : fy = fc.1 + fe.1) (Γ : locatorStepSpace P G G' fy 1 F₀) :
    (exactSeqBridgeMap hPinj hP hG hG' hGG' hZ hfe hfy Γ : F) =
      Γ.1 * fe.1 -
        (projErrorSummand hZ
          (mulPowLinearMap (hfy ▸ add_mem (riemannRochSpace_mono hGG' fc.2) fe.2) 1 F₀
            ⟨Γ.1, (mem_locatorStepSpace_iff.mp Γ.2).1⟩) : F) :=
  (rfl)

/-- **Proposition (`\label{prop:exact_seq}`, exactness at `S_1(F₀)`)**:
`ker Φ = L(F₀ - D_e)` inside `S_1(F₀)`. -/
theorem ker_exactSeqBridgeMap {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G') {Z : Submodule k F}
    (hZ : IsAmbientSplitting P F₀ G G' 1 Z) {fc : riemannRochSpace G}
    {fe : riemannRochSpace G'} {e : ι → k} (hfe : goppaEvalLinearMap hP hG' fe = e)
    {fy : F} (hfy : fy = fc.1 + fe.1) :
    LinearMap.ker (exactSeqBridgeMap hPinj hP hG hG' hGG' hZ hfe hfy) =
      (riemannRochSpace (F₀ - errorDivisor P e)).submoduleOf
        (locatorStepSpace P G G' fy 1 F₀) := by
  have hfy_mem : fy ∈ riemannRochSpace G' :=
    hfy ▸ add_mem (riemannRochSpace_mono hGG' fc.2) fe.2
  ext Γ
  have hΓF₀ := (mem_locatorStepSpace_iff.mp Γ.2).1
  rw [LinearMap.mem_ker, Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply,
    Subtype.ext_iff, Submodule.coe_zero, coe_exactSeqBridgeMap_apply, sub_eq_zero]
  refine ⟨fun hEq ↦ ?_, fun hmem ↦ ?_⟩
  · have hproj_mem :
        (projErrorSummand hZ (mulPowLinearMap hfy_mem 1 F₀ ⟨Γ.1, hΓF₀⟩) : F) ∈
          riemannRochSpace (F₀ + G' - goppaEvalDivisor P) := by
      simpa only [one_nsmul] using
        (projErrorSummand hZ (mulPowLinearMap hfy_mem 1 F₀ ⟨Γ.1, hΓF₀⟩)).2
    exact mem_riemannRochSpace_sub_errorDivisor_of_mul_mem hPinj hP hG' hfe hΓF₀
      (hEq ▸ hproj_mem)
  · have hΓfc : Γ.1 * fc.1 ∈ riemannRochSpace (F₀ + 1 • G) := by
      rw [one_nsmul]; exact mul_mem_riemannRochSpace_add hΓF₀ fc.2
    have hΓfe : Γ.1 * fe.1 ∈ riemannRochSpace (F₀ + 1 • G' - goppaEvalDivisor P) := by
      rw [one_nsmul]; exact mul_fe_mem_sub hPinj hP hG' hfe hmem
    exact (projErrorSummand_eq_of_add hZ (mulPowLinearMap hfy_mem 1 F₀ ⟨Γ.1, hΓF₀⟩).2
      hΓfc hΓfe (by simp [coe_mulPowLinearMap_apply, mul_fy_eq_add hfy])).symm

/-- Exactness of `0 → L(F₀ - D_e) → S_1(F₀) → L(G + F₀ - D + D_e)`:
the inclusion from `L(F₀ - D_e)` is injective and its range equals `ker Φ`. -/
theorem range_inclusion_eq_ker_exactSeqBridgeMap {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F}
    (hG : ∀ i, G.coeff (P i) = 0) (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G')
    {Z : Submodule k F} (hZ : IsAmbientSplitting P F₀ G G' 1 Z) {fc : riemannRochSpace G}
    {fe : riemannRochSpace G'} {e : ι → k} (hfe : goppaEvalLinearMap hP hG' fe = e)
    {fy : F} (hfy : fy = fc.1 + fe.1) :
    let hle := riemannRochSpace_sub_errorDivisor_le_locatorStepSpace_one
      hPinj hP F₀ hG' hGG' hfe hfy
    Function.Injective (Submodule.inclusion hle) ∧
      LinearMap.range (Submodule.inclusion hle) =
        LinearMap.ker (exactSeqBridgeMap hPinj hP hG hG' hGG' hZ hfe hfy) := by
  intro hle
  refine ⟨Submodule.inclusion_injective hle, ?_⟩
  rw [Submodule.range_inclusion, ker_exactSeqBridgeMap]; rfl

/-- **Corollary**: Under `(F₀ + G).degree < n`,
`ℓ(F₀ - D_e) ≤ dim S_1(F₀) ≤ ℓ(F₀ - D_e) + ℓ(G + F₀ - D + D_e)`. -/
theorem locatorStepSpace_one_finrank_bounds (hF : IsFunctionField k F) {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F}
    (hG : ∀ i, G.coeff (P i) = 0) (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G')
    (hdeg : (F₀ + G).degree < Fintype.card ι) {fc : riemannRochSpace G}
    {fe : riemannRochSpace G'} {e : ι → k} (hfe : goppaEvalLinearMap hP hG' fe = e)
    {fy : F} (hfy : fy = fc.1 + fe.1) :
    (F₀ - errorDivisor P e).dim ≤ Module.finrank k (locatorStepSpace P G G' fy 1 F₀) ∧
      Module.finrank k (locatorStepSpace P G G' fy 1 F₀) ≤
        (F₀ - errorDivisor P e).dim +
          (G + F₀ - goppaEvalDivisor P + errorDivisor P e).dim := by
  have : Module.Finite k (locatorStepSpace P G G' fy 1 F₀) :=
    finiteDimensional_locatorStepSpace hF P G G' fy 1 F₀
  have : Module.Finite k (riemannRochSpace (G + F₀ - goppaEvalDivisor P + errorDivisor P e)) :=
    finiteDimensional_riemannRochSpace hF _
  have hle := riemannRochSpace_sub_errorDivisor_le_locatorStepSpace_one
    hPinj hP F₀ hG' hGG' hfe hfy
  refine ⟨by rw [Divisor.dim_def]; exact Submodule.finrank_mono hle, ?_⟩
  obtain ⟨Z, hZ⟩ := exists_ambientSplitting hF hPinj hP hG hG' hGG' (m := 1)
    (by simpa only [one_nsmul] using hdeg)
  let Φ := exactSeqBridgeMap hPinj hP hG hG' hGG' hZ hfe hfy
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  have hker : Module.finrank k (LinearMap.ker Φ) = (F₀ - errorDivisor P e).dim := by
    rw [ker_exactSeqBridgeMap, (Submodule.submoduleOfEquivOfLe hle).finrank_eq, Divisor.dim_def]
  have hrange : Module.finrank k (LinearMap.range Φ) ≤
      (G + F₀ - goppaEvalDivisor P + errorDivisor P e).dim := by
    rw [Divisor.dim_def]; exact Submodule.finrank_le _
  omega

end ExactSequenceAndDimension

/-! ### Part 3: Ehrhard's Lemmas 1–2 and Dichotomy -/

section EhrhardDichotomy

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]

/-- **`[E93, Lemma 1]` for `S_1(F₀)`**: when `L(F₀ - D_e) ≠ S_1(F₀)` and `(F₀ + G).degree < n`,
at most `deg(F₀ + D_e) - d^*` indices `i` with `e i ≠ 0` satisfy `S_1(F₀) ≤ L(F₀ - P_i)`. -/
theorem locatorStepSpace_one_bad_point_card_le (hF : IsFunctionField k F) {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F}
    (hG : ∀ i, G.coeff (P i) = 0) (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G')
    (hdeg : (F₀ + G).degree < Fintype.card ι) {fc : riemannRochSpace G}
    {fe : riemannRochSpace G'} {e : ι → k} (hfe : goppaEvalLinearMap hP hG' fe = e)
    {fy : F} (hfy : fy = fc.1 + fe.1)
    (hne : riemannRochSpace (F₀ - errorDivisor P e) ≠ locatorStepSpace P G G' fy 1 F₀) :
    (Nat.card {i : ι // e i ≠ 0 ∧
        locatorStepSpace P G G' fy 1 F₀ ≤ riemannRochSpace (F₀ - WeilDivisor.ofPoint (P i))} :
        ℤ) ≤ (F₀ + errorDivisor P e).degree - designedDistance P G := by
  classical
  have hle := riemannRochSpace_sub_errorDivisor_le_locatorStepSpace_one
    hPinj hP F₀ hG' hGG' hfe hfy
  obtain ⟨Γ, hΓS, hΓnot⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hle hne)
  have hΓF₀ := (mem_locatorStepSpace_iff.mp hΓS).1
  obtain ⟨Z, hZ⟩ := exists_ambientSplitting hF hPinj hP hG hG' hGG' (m := 1)
    (by simpa only [one_nsmul] using hdeg)
  let Φ := exactSeqBridgeMap hPinj hP hG hG' hGG' hZ hfe hfy
  have hΦne : (Φ ⟨Γ, hΓS⟩ : F) ≠ 0 := fun h0 ↦ hΓnot <| by
    have hker : (⟨Γ, hΓS⟩ : locatorStepSpace P G G' fy 1 F₀) ∈ LinearMap.ker Φ :=
      LinearMap.mem_ker.mpr (Subtype.ext h0)
    rwa [ker_exactSeqBridgeMap] at hker
  let T : Finset ι := Finset.univ.filter fun i : ι ↦
    e i ≠ 0 ∧ locatorStepSpace P G G' fy 1 F₀ ≤ riemannRochSpace (F₀ - WeilDivisor.ofPoint (P i))
  let D_T : Divisor k F := ∑ i ∈ T, WeilDivisor.ofPoint (P i)
  have hDT_le : D_T ≤ errorDivisor P e := by
    rw [errorDivisor_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩)
      fun i _ _ ↦ WeilDivisor.ofPoint_nonneg (P i)
  have hΓ_DT : Γ ∈ riemannRochSpace (F₀ - D_T) := by
    rw [mem_riemannRochSpace_iff]
    intro Q
    by_cases hQ : ∃ i ∈ T, P i = Q
    · obtain ⟨i, hiT, rfl⟩ := hQ
      have hDTi : D_T.coeff (P i) = 1 := by
        rw [WeilDivisor.coeff, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
        · exact WeilDivisor.coeff_ofPoint_self (P i)
        · exact fun j _ hji ↦ WeilDivisor.coeff_ofPoint_of_ne (hPinj.ne hji.symm)
        · exact fun hnot ↦ absurd hiT hnot
      rw [WeilDivisor.coeff_sub, hDTi, ← WeilDivisor.coeff_ofPoint_self (P i),
        ← WeilDivisor.coeff_sub]
      exact mem_riemannRochSpace_iff.mp ((Finset.mem_filter.mp hiT).2.2 hΓS) (P i)
    · push Not at hQ
      have hDTQ : D_T.coeff Q = 0 := by
        rw [WeilDivisor.coeff, Finsupp.finsetSum_apply]
        exact Finset.sum_eq_zero fun i hi ↦ WeilDivisor.coeff_ofPoint_of_ne (hQ i hi).symm
      rw [WeilDivisor.coeff_sub, hDTQ, sub_zero]
      exact mem_riemannRochSpace_iff.mp hΓF₀ Q
  have hfy_mem : fy ∈ riemannRochSpace G' :=
    hfy ▸ add_mem (riemannRochSpace_mono hGG' fc.2) fe.2
  have hΦ_mem2 : (Φ ⟨Γ, hΓS⟩ : F) ∈
      riemannRochSpace (F₀ + G' - goppaEvalDivisor P + errorDivisor P e - D_T) := by
    rw [coe_exactSeqBridgeMap_apply]
    have hΓfe : Γ * fe.1 ∈
        riemannRochSpace (F₀ + G' - goppaEvalDivisor P + errorDivisor P e - D_T) := by
      have hmem := mul_fe_mem_add_errorDivisor hPinj hP hG' hfe hΓ_DT
      rwa [show F₀ - D_T + G' - goppaEvalDivisor P + errorDivisor P e =
        F₀ + G' - goppaEvalDivisor P + errorDivisor P e - D_T by abel] at hmem
    have hle_div : F₀ + 1 • G' - goppaEvalDivisor P ≤
        F₀ + G' - goppaEvalDivisor P + errorDivisor P e - D_T := by
      rw [one_nsmul]
      simpa only [add_sub_assoc] using le_add_of_nonneg_right (sub_nonneg.mpr hDT_le)
    exact sub_mem hΓfe (riemannRochSpace_mono hle_div
      (projErrorSummand hZ (mulPowLinearMap hfy_mem 1 F₀ ⟨Γ, hΓF₀⟩)).2)
  have hΦ_bot : (Φ ⟨Γ, hΓS⟩ : F) ∈
      riemannRochSpace (G + F₀ - goppaEvalDivisor P + errorDivisor P e - D_T) := by
    have hinter : (Φ ⟨Γ, hΓS⟩ : F) ∈
        riemannRochSpace ((G + F₀ - goppaEvalDivisor P + errorDivisor P e) ⊓
          (F₀ + G' - goppaEvalDivisor P + errorDivisor P e - D_T)) := by
      rw [riemannRochSpace_inf]; exact ⟨(Φ ⟨Γ, hΓS⟩).2, hΦ_mem2⟩
    refine riemannRochSpace_mono (fun Q ↦ ?_) hinter
    by_cases hQ : ∃ i, P i = Q
    · obtain ⟨i, rfl⟩ := hQ
      change min ((G + F₀ - goppaEvalDivisor P + errorDivisor P e).coeff (P i))
          ((F₀ + G' - goppaEvalDivisor P + errorDivisor P e - D_T).coeff (P i)) ≤
        (G + F₀ - goppaEvalDivisor P + errorDivisor P e - D_T).coeff (P i)
      simp only [WeilDivisor.coeff_sub, WeilDivisor.coeff_add, hG i, hG' i]; omega
    · push Not at hQ
      have hDTQ : D_T.coeff Q = 0 := by
        rw [WeilDivisor.coeff, Finsupp.finsetSum_apply]
        exact Finset.sum_eq_zero fun i _ ↦ WeilDivisor.coeff_ofPoint_of_ne (hQ i).symm
      change min ((G + F₀ - goppaEvalDivisor P + errorDivisor P e).coeff Q)
          ((F₀ + G' - goppaEvalDivisor P + errorDivisor P e - D_T).coeff Q) ≤
        (G + F₀ - goppaEvalDivisor P + errorDivisor P e - D_T).coeff Q
      simp only [WeilDivisor.coeff_sub, WeilDivisor.coeff_add, hDTQ, sub_zero]
      have hleG : G.coeff Q ≤ G'.coeff Q := hGG' Q
      exact min_le_of_left_le (by omega)
  have hnonneg_deg : 0 ≤ (G + F₀ - goppaEvalDivisor P + errorDivisor P e - D_T).degree := by
    by_contra hneg
    push Not at hneg
    have hbot := riemannRochSpace_eq_bot_of_neg_deg hF hneg
    rw [hbot, Submodule.mem_bot] at hΦ_bot
    exact hΦne hΦ_bot
  have hDT_deg : D_T.degree = (T.card : ℤ) := by
    rw [map_sum]; simp [Divisor.degree_ofPoint, hP]
  simp only [map_sub, map_add, degree_goppaEvalDivisor hP, hDT_deg] at hnonneg_deg
  have hcard : Nat.card {i : ι // e i ≠ 0 ∧
      locatorStepSpace P G G' fy 1 F₀ ≤ riemannRochSpace (F₀ - WeilDivisor.ofPoint (P i))} =
      T.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard, designedDistance_eq, map_add]; omega

/-- **`[E93, Lemma 2]` for `S_1(F₀)`**: when `L(F₀ - D_e) ≠ ⊥` and `(F₀ + G).degree < n`, at most
`g` indices `i` with `e i ≠ 0` satisfy `S_1(F₀ - P_i) = S_1(F₀) ⊓ L(F₀ - P_i)`. -/
theorem locatorStepSpace_one_eq_inter_bad_point_card_le (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G')
    (hdeg : (F₀ + G).degree < Fintype.card ι) {fc : riemannRochSpace G}
    {fe : riemannRochSpace G'} {e : ι → k} (hfe : goppaEvalLinearMap hP hG' fe = e)
    {fy : F} (hfy : fy = fc.1 + fe.1)
    (hLne : riemannRochSpace (F₀ - errorDivisor P e) ≠ ⊥) :
    Nat.card {i : ι // e i ≠ 0 ∧
        locatorStepSpace P G G' fy 1 (F₀ - WeilDivisor.ofPoint (P i)) =
          locatorStepSpace P G G' fy 1 F₀ ⊓ riemannRochSpace (F₀ - WeilDivisor.ofPoint (P i))} ≤
      genus k F := by
  classical
  let T : Finset ι := Finset.univ.filter fun i : ι ↦
    e i ≠ 0 ∧ locatorStepSpace P G G' fy 1 (F₀ - WeilDivisor.ofPoint (P i)) =
      locatorStepSpace P G G' fy 1 F₀ ⊓ riemannRochSpace (F₀ - WeilDivisor.ofPoint (P i))
  have hdisj := disjoint_riemannRochSpace_of_degree_lt hF hPinj hP hG hG' hGG'
    (m := 1) (by simpa only [one_nsmul] using hdeg)
  have hS_P : ∀ Q ∈ T.image P,
      riemannRochSpace (F₀ - errorDivisor P e - WeilDivisor.ofPoint Q) =
        riemannRochSpace (F₀ - errorDivisor P e) := by
    intro Q hQ
    obtain ⟨i, hiT, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨hei, hEq⟩ := (Finset.mem_filter.mp hiT).2
    refine le_antisymm (riemannRochSpace_mono (sub_le_self _ (WeilDivisor.ofPoint_nonneg (P i)))) ?_
    by_contra hnotle
    have hlt : riemannRochSpace (F₀ - errorDivisor P e - WeilDivisor.ofPoint (P i)) <
        riemannRochSpace (F₀ - errorDivisor P e) :=
      lt_of_le_of_ne (riemannRochSpace_mono (sub_le_self _ (WeilDivisor.ofPoint_nonneg (P i))))
        (fun heq ↦ hnotle heq.symm.le)
    obtain ⟨Γ, hΓ_mem, hΓ_not⟩ := IsConcreteLE.exists_of_lt hlt
    have hΓ_sub : Γ ∈ locatorStepSpace P G G' fy 1 (F₀ - WeilDivisor.ofPoint (P i)) := by
      rw [hEq]
      exact ⟨riemannRochSpace_sub_errorDivisor_le_locatorStepSpace_one
          hPinj hP F₀ hG' hGG' hfe hfy hΓ_mem,
        riemannRochSpace_mono (sub_le_sub_left (ofPoint_le_errorDivisor e hei) F₀) hΓ_mem⟩
    have hmul : Γ * fy ∈
        riemannRochSpace (F₀ - WeilDivisor.ofPoint (P i) + 1 • G) ⊔
          riemannRochSpace (F₀ - WeilDivisor.ofPoint (P i) + 1 • G' - goppaEvalDivisor P) := by
      simpa only [pow_one] using (mem_locatorStepSpace_iff.mp hΓ_sub).2
    obtain ⟨g, hg, h, hh, hgh⟩ := Submodule.mem_sup.mp hmul
    have hg_up := riemannRochSpace_mono
      (add_le_add_left (sub_le_self F₀ (WeilDivisor.ofPoint_nonneg (P i))) (1 • G)) hg
    have hh_up := riemannRochSpace_mono
      (sub_le_sub_right
        (add_le_add_left (sub_le_self F₀ (WeilDivisor.ofPoint_nonneg (P i))) (1 • G')) _) hh
    have hΓfc : Γ * fc.1 ∈ riemannRochSpace (F₀ + 1 • G) := by
      rw [one_nsmul]
      exact mul_mem_riemannRochSpace_add
        (riemannRochSpace_mono (sub_le_self F₀ (errorDivisor_nonneg P e)) hΓ_mem) fc.2
    have hΓfe : Γ * fe.1 ∈ riemannRochSpace (F₀ + 1 • G' - goppaEvalDivisor P) := by
      rw [one_nsmul]; exact mul_fe_mem_sub hPinj hP hG' hfe hΓ_mem
    have hdiff : g - Γ * fc.1 = Γ * fe.1 - h := by
      have hfy_eq : g + h = Γ * fc.1 + Γ * fe.1 := hgh.trans (mul_fy_eq_add hfy)
      linear_combination hfy_eq
    have hh_eq : Γ * fe.1 = h :=
      sub_eq_zero.mp (hdisj.le_bot ⟨hdiff ▸ sub_mem hg_up hΓfc, sub_mem hΓfe hh_up⟩)
    have hΓ_ne0 : Γ ≠ 0 := fun h0 ↦ hΓ_not (h0 ▸ zero_mem _)
    have hord_Γ := Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint hΓ_mem hΓ_not
    rw [WeilDivisor.coeff_sub, coeff_errorDivisor_apply hPinj e i,
      ite_eq_left_iff.mpr fun h ↦ absurd hei h] at hord_Γ
    obtain ⟨hfe_ne0, hord_fe, _⟩ := ord_and_valuation_eq_of_eval_ne_zero hP hG' hfe hei
    have hord_mul : (P i).ord (Γ * fe.1) = -F₀.coeff (P i) + 1 := by
      rw [(P i).ord_mul hΓ_ne0 hfe_ne0, hord_Γ, hord_fe]; omega
    have hh_ord := (mem_riemannRochSpace_iff_neg_le_ord (mul_ne_zero hΓ_ne0 hfe_ne0)).mp
      (hh_eq ▸ hh) (P i)
    rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_add, WeilDivisor.coeff_sub,
      WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_nsmul, hG' i, mul_zero, add_zero,
      coeff_goppaEvalDivisor_apply hPinj i] at hh_ord
    omega
  let D_S : Divisor k F := WeilDivisor.ofFinset (T.image P)
  have hdim_eq : (F₀ - errorDivisor P e - D_S).dim = (F₀ - errorDivisor P e).dim := by
    rw [Divisor.dim_def, riemannRochSpace_sub_ofFinset_eq hS_P, ← Divisor.dim_def]
  have hpos : 1 ≤ (F₀ - errorDivisor P e).dim :=
    (Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF _).mpr hLne
  have hbound := dim_sub_le_max_dim_sub_dim_add_one hF hex (A := F₀ - errorDivisor P e)
    (B := D_S) (WeilDivisor.ofFinset_nonneg (T.image P))
  rw [hdim_eq] at hbound
  have hdim_ofFinset : D_S.dim ≤ 1 := by omega
  have hdeg_ofFinset : D_S.degree = (T.card : ℤ) := by
    dsimp only [D_S]
    rw [WeilDivisor.ofFinset_eq_sum, map_sum, Finset.sum_image fun i _ j _ hij ↦ hPinj hij]
    simp [hP]
  have hrr := degree_sub_genus_add_one_le_dim hF D_S
  have hcard : Nat.card {i : ι // e i ≠ 0 ∧
      locatorStepSpace P G G' fy 1 (F₀ - WeilDivisor.ofPoint (P i)) =
        locatorStepSpace P G G' fy 1 F₀ ⊓ riemannRochSpace (F₀ - WeilDivisor.ofPoint (P i))} =
      T.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  omega

/-- **Proposition**: Under `L(F₀ - D_e) ≠ ⊥` and `deg F₀ ≤ d^* - g - 1`,
either `S_1(F₀) = L(F₀ - D_e)` or there exists `i : ι` such that
`dim S_1(F₀ - P_i) + 2 ≤ dim S_1(F₀)`, and never both. -/
theorem ehrhard_dichotomy (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {F₀ G G' : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) (hG' : ∀ i, G'.coeff (P i) = 0)
    (hGG' : G ≤ G') {fc : riemannRochSpace G} {fe : riemannRochSpace G'} {e : ι → k}
    (hfe : goppaEvalLinearMap hP hG' fe = e) {fy : F} (hfy : fy = fc.1 + fe.1)
    (hLne : riemannRochSpace (F₀ - errorDivisor P e) ≠ ⊥)
    (hdegF₀ : F₀.degree ≤ designedDistance P G - (genus k F : ℤ) - 1) :
    Xor (locatorStepSpace P G G' fy 1 F₀ = riemannRochSpace (F₀ - errorDivisor P e))
      (∃ i : ι,
        Module.finrank k (locatorStepSpace P G G' fy 1 (F₀ - WeilDivisor.ofPoint (P i))) + 2 ≤
          Module.finrank k (locatorStepSpace P G G' fy 1 F₀)) := by
  classical
  have hdegNB : (F₀ + G).degree < Fintype.card ι := by
    rw [map_add]; rw [designedDistance_eq] at hdegF₀; omega
  by_cases heq : locatorStepSpace P G G' fy 1 F₀ = riemannRochSpace (F₀ - errorDivisor P e)
  · refine Or.inl ⟨heq, fun ⟨i, hi⟩ ↦ ?_⟩
    have : Module.Finite k (locatorStepSpace P G G' fy 1 (F₀ - WeilDivisor.ofPoint (P i))) :=
      finiteDimensional_locatorStepSpace hF P G G' fy 1 _
    have hlow : (F₀ - WeilDivisor.ofPoint (P i) - errorDivisor P e).dim ≤
        Module.finrank k (locatorStepSpace P G G' fy 1 (F₀ - WeilDivisor.ofPoint (P i))) := by
      rw [Divisor.dim_def]
      exact Submodule.finrank_mono (riemannRochSpace_sub_errorDivisor_le_locatorStepSpace_one
        hPinj hP _ hG' hGG' hfe hfy)
    have hdrop := (dim_sub_ofPoint_bounds hF (F₀ - errorDivisor P e) (hP i)).1
    rw [sub_right_comm] at hdrop; rw [heq, ← Divisor.dim_def] at hi; omega
  · refine Or.inr ⟨?_, heq⟩
    let T_e : Finset ι := Finset.univ.filter fun i : ι ↦ e i ≠ 0
    let T₁ : Finset ι := Finset.univ.filter fun i : ι ↦ e i ≠ 0 ∧
      locatorStepSpace P G G' fy 1 F₀ ≤ riemannRochSpace (F₀ - WeilDivisor.ofPoint (P i))
    let T₂ : Finset ι := Finset.univ.filter fun i : ι ↦
      e i ≠ 0 ∧ locatorStepSpace P G G' fy 1 (F₀ - WeilDivisor.ofPoint (P i)) =
        locatorStepSpace P G G' fy 1 F₀ ⊓ riemannRochSpace (F₀ - WeilDivisor.ofPoint (P i))
    have h1 := locatorStepSpace_one_bad_point_card_le hF hPinj hP hG hG' hGG' hdegNB hfe hfy
      (Ne.symm heq)
    have h2 := locatorStepSpace_one_eq_inter_bad_point_card_le hF hex hPinj hP hG hG' hGG'
      hdegNB hfe hfy hLne
    have h1c : (T₁.card : ℤ) ≤ F₀.degree + (hammingNorm e : ℤ) - designedDistance P G := by
      rw [map_add, degree_errorDivisor hP] at h1
      calc (T₁.card : ℤ)
          = (Nat.card {i : ι // e i ≠ 0 ∧
              locatorStepSpace P G G' fy 1 F₀ ≤ riemannRochSpace (F₀ - WeilDivisor.ofPoint (P i))} :
              ℤ) := by congr 1; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        _ ≤ F₀.degree + (hammingNorm e : ℤ) - designedDistance P G := h1
    have h2c : (T₂.card : ℤ) ≤ (genus k F : ℤ) := by
      calc (T₂.card : ℤ)
          = (Nat.card {i : ι // e i ≠ 0 ∧
              locatorStepSpace P G G' fy 1 (F₀ - WeilDivisor.ofPoint (P i)) =
                locatorStepSpace P G G' fy 1 F₀ ⊓
                  riemannRochSpace (F₀ - WeilDivisor.ofPoint (P i))} : ℤ) := by
            congr 1; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        _ ≤ (genus k F : ℤ) := by exact_mod_cast h2
    have hTe_eq : T_e.card = hammingNorm e := support_card_eq_hammingNorm e
    have hcard_le := Finset.card_union_le T₁ T₂
    obtain ⟨i, hi_Te, hi_not⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card (show (T₁ ∪ T₂).card < T_e.card by omega)
    have hi_e : e i ≠ 0 := (Finset.mem_filter.mp hi_Te).2
    have hi_1 : ¬ (locatorStepSpace P G G' fy 1 F₀ ≤
        riemannRochSpace (F₀ - WeilDivisor.ofPoint (P i))) := fun hle ↦
      hi_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_e, hle⟩))
    have hi_2 : locatorStepSpace P G G' fy 1 (F₀ - WeilDivisor.ofPoint (P i)) ≠
        locatorStepSpace P G G' fy 1 F₀ ⊓ riemannRochSpace (F₀ - WeilDivisor.ofPoint (P i)) :=
      fun hEq ↦
        hi_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_e, hEq⟩))
    have hlt1 := lt_of_le_of_ne
      (le_inf (locatorStepSpace_mono (sub_le_self F₀ (WeilDivisor.ofPoint_nonneg (P i))))
        (locatorStepSpace_le_riemannRochSpace P G G' fy 1 (F₀ - WeilDivisor.ofPoint (P i))))
      hi_2
    have hlt2 : locatorStepSpace P G G' fy 1 F₀ ⊓
        riemannRochSpace (F₀ - WeilDivisor.ofPoint (P i)) < locatorStepSpace P G G' fy 1 F₀ :=
      lt_of_le_of_ne inf_le_left fun heq_inf ↦ hi_1 (heq_inf ▸ inf_le_right)
    have : Module.Finite k (locatorStepSpace P G G' fy 1 F₀) :=
      finiteDimensional_locatorStepSpace hF P G G' fy 1 F₀
    have : Module.Finite k
        ↥(locatorStepSpace P G G' fy 1 F₀ ⊓ riemannRochSpace (F₀ - WeilDivisor.ofPoint (P i))) :=
      finiteDimensional_rr_sub hF
        (inf_le_left.trans (locatorStepSpace_le_riemannRochSpace P G G' fy 1 F₀))
    have hd1 := Submodule.finrank_lt_finrank_of_lt hlt1
    have hd2 := Submodule.finrank_lt_finrank_of_lt hlt2
    exact ⟨i, by omega⟩

/-- Subtraction form of the second branch of `ehrhard_dichotomy`:
`dim S_1(F₀ - P_i) + 2 ≤ dim S_1(F₀)` implies `dim S_1(F₀ - P_i) ≤ dim S_1(F₀) - 2`. -/
theorem finrank_sub_ofPoint_le_sub_two {P : ι → Place k F} {G G' : Divisor k F} {fy : F}
    {F₀ : Divisor k F} {i : ι}
    (h : Module.finrank k (locatorStepSpace P G G' fy 1 (F₀ - WeilDivisor.ofPoint (P i))) + 2 ≤
      Module.finrank k (locatorStepSpace P G G' fy 1 F₀)) :
    Module.finrank k (locatorStepSpace P G G' fy 1 (F₀ - WeilDivisor.ofPoint (P i))) ≤
      Module.finrank k (locatorStepSpace P G G' fy 1 F₀) - 2 := by
  omega

end EhrhardDichotomy

/-! ### Part 4: Adaptation Sequence, Termination, and Unique Decoding -/

section EhrhardAlgorithm

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]

/-- Single adaptation step of Ehrhard's algorithm: if there exists `i : ι` with
`dim S_1(F_curr - P_i) + 2 ≤ dim S_1(F_curr)`, subtract `P_i`; otherwise stabilize at `F_curr`. -/
noncomputable def ehrhardAdaptStep (P : ι → Place k F) (G G' : Divisor k F) (fy : F)
    (F_curr : Divisor k F) : Divisor k F := by
  classical
  exact if h : ∃ i : ι,
      Module.finrank k
        (locatorStepSpace P G G' fy 1 (F_curr - WeilDivisor.ofPoint (P i))) + 2 ≤
        Module.finrank k (locatorStepSpace P G G' fy 1 F_curr) then
    F_curr - WeilDivisor.ofPoint (P h.choose)
  else F_curr

/-- When an adaptation index exists at `F_curr`, `ehrhardAdaptStep` subtracts some qualifying
`WeilDivisor.ofPoint (P i)`. -/
theorem ehrhardAdaptStep_of_exists (P : ι → Place k F) (G G' : Divisor k F) (fy : F)
    {F_curr : Divisor k F}
    (h : ∃ i : ι,
      Module.finrank k (locatorStepSpace P G G' fy 1 (F_curr - WeilDivisor.ofPoint (P i))) + 2 ≤
        Module.finrank k (locatorStepSpace P G G' fy 1 F_curr)) :
    ∃ i : ι,
      Module.finrank k (locatorStepSpace P G G' fy 1 (F_curr - WeilDivisor.ofPoint (P i))) + 2 ≤
        Module.finrank k (locatorStepSpace P G G' fy 1 F_curr) ∧
      ehrhardAdaptStep P G G' fy F_curr = F_curr - WeilDivisor.ofPoint (P i) := by
  classical
  refine ⟨h.choose, h.choose_spec, ?_⟩
  unfold ehrhardAdaptStep
  exact dite_eq_left h

/-- When no adaptation index exists at `F_curr`, `ehrhardAdaptStep` stabilizes at `F_curr`. -/
theorem ehrhardAdaptStep_eq_self (P : ι → Place k F) (G G' : Divisor k F) (fy : F)
    {F_curr : Divisor k F}
    (h : ¬ ∃ i : ι,
      Module.finrank k (locatorStepSpace P G G' fy 1 (F_curr - WeilDivisor.ofPoint (P i))) + 2 ≤
        Module.finrank k (locatorStepSpace P G G' fy 1 F_curr)) :
    ehrhardAdaptStep P G G' fy F_curr = F_curr := by
  classical
  unfold ehrhardAdaptStep
  exact dite_eq_right h

/-- The divisor sequence `F₀, F₁, ...` generated by iterating `ehrhardAdaptStep`. -/
noncomputable def ehrhardAdapt (P : ι → Place k F) (G G' : Divisor k F) (fy : F)
    (F₀ : Divisor k F) : ℕ → Divisor k F
  | 0 => F₀
  | m + 1 => ehrhardAdaptStep P G G' fy (ehrhardAdapt P G G' fy F₀ m)

@[simp]
theorem ehrhardAdapt_zero (P : ι → Place k F) (G G' : Divisor k F) (fy : F)
    (F₀ : Divisor k F) : ehrhardAdapt P G G' fy F₀ 0 = F₀ := (rfl)

@[simp]
theorem ehrhardAdapt_succ (P : ι → Place k F) (G G' : Divisor k F) (fy : F)
    (F₀ : Divisor k F) (m : ℕ) :
    ehrhardAdapt P G G' fy F₀ (m + 1) = ehrhardAdaptStep P G G' fy (ehrhardAdapt P G G' fy F₀ m) :=
  (rfl)

private lemma ehrhardAdaptStep_le (P : ι → Place k F) (G G' : Divisor k F) (fy : F)
    (F_curr : Divisor k F) : ehrhardAdaptStep P G G' fy F_curr ≤ F_curr := by
  by_cases h : ∃ i : ι,
      Module.finrank k (locatorStepSpace P G G' fy 1 (F_curr - WeilDivisor.ofPoint (P i))) + 2 ≤
        Module.finrank k (locatorStepSpace P G G' fy 1 F_curr)
  · obtain ⟨i, _, heq⟩ := ehrhardAdaptStep_of_exists P G G' fy h
    rw [heq]; exact sub_le_self F_curr (WeilDivisor.ofPoint_nonneg _)
  · rw [ehrhardAdaptStep_eq_self P G G' fy h]

/-- Each adapted divisor satisfies `F_m ≤ F₀`. -/
theorem ehrhardAdapt_le (P : ι → Place k F) (G G' : Divisor k F) (fy : F)
    (F₀ : Divisor k F) (m : ℕ) : ehrhardAdapt P G G' fy F₀ m ≤ F₀ := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact (ehrhardAdaptStep_le P G G' fy _).trans ih

/-- Degree invariant along `ehrhardAdapt`: `deg F₀ - m ≤ deg F_m ≤ deg F₀`. -/
theorem ehrhardAdapt_degree_bounds {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    (G G' : Divisor k F) (fy : F) (F₀ : Divisor k F) (m : ℕ) :
    F₀.degree - (m : ℤ) ≤ (ehrhardAdapt P G G' fy F₀ m).degree ∧
      (ehrhardAdapt P G G' fy F₀ m).degree ≤ F₀.degree := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ehrhardAdapt_succ]
    by_cases h : ∃ i : ι,
        Module.finrank k
          (locatorStepSpace P G G' fy 1
            (ehrhardAdapt P G G' fy F₀ m - WeilDivisor.ofPoint (P i))) + 2 ≤
          Module.finrank k (locatorStepSpace P G G' fy 1 (ehrhardAdapt P G G' fy F₀ m))
    · obtain ⟨i, _, heq⟩ := ehrhardAdaptStep_of_exists P G G' fy h
      rw [heq, map_sub, Divisor.degree_ofPoint, hP i]; omega
    · rw [ehrhardAdaptStep_eq_self P G G' fy h]; exact ⟨by omega, ih.2⟩

/-- Under `6 * g ≤ d^*`, `2 * t ≤ d^* - 1`, and `deg F₀ = t + 2 * g`, every `F_m` satisfies
`deg F_m ≤ d^* - g - 1` and `(F_m + G).degree < n`. -/
theorem ehrhardAdapt_degree_le_designedDistance_sub {P : ι → Place k F}
    (hP : ∀ i, (P i).degree = 1) (F₀ G G' : Divisor k F) (fy : F) {t : ℕ}
    (hd : 6 * (genus k F : ℤ) ≤ designedDistance P G)
    (ht : 2 * (t : ℤ) ≤ designedDistance P G - 1)
    (hF₀deg : F₀.degree = (t : ℤ) + 2 * (genus k F : ℤ)) (m : ℕ) :
    (ehrhardAdapt P G G' fy F₀ m).degree ≤ designedDistance P G - (genus k F : ℤ) - 1 ∧
      (ehrhardAdapt P G G' fy F₀ m + G).degree < Fintype.card ι := by
  have hle := (ehrhardAdapt_degree_bounds hP G G' fy F₀ m).2
  have h1 : (ehrhardAdapt P G G' fy F₀ m).degree ≤
      designedDistance P G - (genus k F : ℤ) - 1 := by omega
  have h2 : (ehrhardAdapt P G G' fy F₀ m + G).degree < Fintype.card ι := by
    rw [map_add]; rw [designedDistance_eq] at h1; omega
  exact ⟨h1, h2⟩

/-- For all `m ≤ g`, `(F_m - D_e).dim ≥ 1` (hence `L(F_m - D_e) ≠ ⊥`). -/
theorem one_le_dim_ehrhardAdapt_sub_errorDivisor [DecidableEq k] (hF : IsFunctionField k F)
    {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1) (F₀ G G' : Divisor k F) (fy : F)
    {e : ι → k} {t : ℕ} (hwt : hammingNorm e = t)
    (hF₀deg : F₀.degree = (t : ℤ) + 2 * (genus k F : ℤ)) {m : ℕ} (hm : m ≤ genus k F) :
    1 ≤ (ehrhardAdapt P G G' fy F₀ m - errorDivisor P e).dim ∧
      riemannRochSpace (ehrhardAdapt P G G' fy F₀ m - errorDivisor P e) ≠ ⊥ := by
  have hlow := (ehrhardAdapt_degree_bounds hP G G' fy F₀ m).1
  have hrr := degree_sub_genus_add_one_le_dim hF (ehrhardAdapt P G G' fy F₀ m - errorDivisor P e)
  rw [map_sub, degree_errorDivisor hP, hwt] at hrr
  have hdim : 1 ≤ (ehrhardAdapt P G G' fy F₀ m - errorDivisor P e).dim := by omega
  exact ⟨hdim, (Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF _).mp hdim⟩

/-- Initial gap bound `Δ_0 ≤ g` (`ms.tex:437–448`). -/
theorem locatorGap_one_zero_le_genus [DecidableEq k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G') {fc : riemannRochSpace G}
    {fe : riemannRochSpace G'} {e : ι → k} (hfe : goppaEvalLinearMap hP hG' fe = e)
    {fy : F} (hfy : fy = fc.1 + fe.1) {t : ℕ} (hwt : hammingNorm e = t)
    (hd : 6 * (genus k F : ℤ) ≤ designedDistance P G)
    (ht : 2 * (t : ℤ) ≤ designedDistance P G - 1)
    (hF₀deg : F₀.degree = (t : ℤ) + 2 * (genus k F : ℤ)) :
    locatorGap P G G' fy e 1 F₀ ≤ genus k F := by
  have hdegNB : (F₀ + G).degree < Fintype.card ι := by
    simpa only [ehrhardAdapt_zero] using
      (ehrhardAdapt_degree_le_designedDistance_sub hP F₀ G G' fy hd ht hF₀deg 0).2
  have hcor := (locatorStepSpace_one_finrank_bounds hF hPinj hP hG hG' hGG' hdegNB hfe hfy).2
  have hgap : locatorGap P G G' fy e 1 F₀ ≤
      (G + F₀ - goppaEvalDivisor P + errorDivisor P e).dim := by
    rw [locatorGap_def, powerLocatorSpace_one]; omega
  have hHdeg : (G + F₀ - goppaEvalDivisor P + errorDivisor P e).degree ≤
      2 * (genus k F : ℤ) - 1 := by
    rw [map_add, map_sub, map_add, degree_goppaEvalDivisor hP, degree_errorDivisor hP, hwt, hF₀deg]
    rw [designedDistance_eq] at ht; omega
  exact hgap.trans (dim_le_genus_of_degree_le_two_mul_genus_sub_one hF hex hHdeg)

/-- Strict gap decrease `Δ_{m+1} + 1 ≤ Δ_m` whenever step `m` finds an adaptation point `P_i`. -/
theorem locatorGap_one_ehrhardAdapt_step_le (hF : IsFunctionField k F) {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) (F₀ : Divisor k F)
    {G G' : Divisor k F} (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G')
    {fc : riemannRochSpace G} {fe : riemannRochSpace G'} {e : ι → k}
    (hfe : goppaEvalLinearMap hP hG' fe = e) {fy : F} (hfy : fy = fc.1 + fe.1) (m : ℕ)
    (hstep : ∃ i : ι,
      Module.finrank k
        (locatorStepSpace P G G' fy 1 (ehrhardAdapt P G G' fy F₀ m - WeilDivisor.ofPoint (P i))) +
          2 ≤
        Module.finrank k (locatorStepSpace P G G' fy 1 (ehrhardAdapt P G G' fy F₀ m))) :
    locatorGap P G G' fy e 1 (ehrhardAdapt P G G' fy F₀ (m + 1)) + 1 ≤
      locatorGap P G G' fy e 1 (ehrhardAdapt P G G' fy F₀ m) := by
  obtain ⟨i, hi_drop, heq⟩ := ehrhardAdaptStep_of_exists P G G' fy hstep
  have hnext : ehrhardAdapt P G G' fy F₀ (m + 1) =
      ehrhardAdapt P G G' fy F₀ m - WeilDivisor.ofPoint (P i) := by rw [ehrhardAdapt_succ, heq]
  have hfin_drop :
      Module.finrank k (locatorStepSpace P G G' fy 1 (ehrhardAdapt P G G' fy F₀ (m + 1))) + 2 ≤
        Module.finrank k (locatorStepSpace P G G' fy 1 (ehrhardAdapt P G G' fy F₀ m)) := by
    rw [hnext]; exact hi_drop
  have hdrop := (dim_sub_ofPoint_bounds hF (ehrhardAdapt P G G' fy F₀ m - errorDivisor P e)
    (hP i)).1
  rw [sub_right_comm, ← hnext] at hdrop
  have : Module.Finite k (locatorStepSpace P G G' fy 1 (ehrhardAdapt P G G' fy F₀ m)) :=
    finiteDimensional_locatorStepSpace hF P G G' fy 1 _
  have : Module.Finite k (locatorStepSpace P G G' fy 1 (ehrhardAdapt P G G' fy F₀ (m + 1))) :=
    finiteDimensional_locatorStepSpace hF P G G' fy 1 _
  have hle1 : (ehrhardAdapt P G G' fy F₀ m - errorDivisor P e).dim ≤
      Module.finrank k (locatorStepSpace P G G' fy 1 (ehrhardAdapt P G G' fy F₀ m)) := by
    rw [Divisor.dim_def]
    exact Submodule.finrank_mono
      (riemannRochSpace_sub_errorDivisor_le_locatorStepSpace_one hPinj hP _ hG' hGG' hfe hfy)
  have hle2 : (ehrhardAdapt P G G' fy F₀ (m + 1) - errorDivisor P e).dim ≤
      Module.finrank k (locatorStepSpace P G G' fy 1 (ehrhardAdapt P G G' fy F₀ (m + 1))) := by
    rw [Divisor.dim_def]
    exact Submodule.finrank_mono
      (riemannRochSpace_sub_errorDivisor_le_locatorStepSpace_one hPinj hP _ hG' hGG' hfe hfy)
  rw [locatorGap_def, locatorGap_def, powerLocatorSpace_one, powerLocatorSpace_one]
  omega

/-- Termination of Ehrhard's adaptation loop within `m ≤ g` steps: there exists `m ≤ g` such
that every step `j < m` has an adaptation point and
reduces `Δ_j` by at least `1`, at `m` no adaptation point exists and `ehrhardAdaptStep` stabilizes,
`deg F_m ≤ d^* - g - 1`, `L(F_m - D_e) ≠ ⊥`, and `S_1(F_m) = L(F_m - D_e)`. -/
theorem ehrhard_unique_decoding_termination [DecidableEq k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G') {fc : riemannRochSpace G}
    {fe : riemannRochSpace G'} {e : ι → k} (hfe : goppaEvalLinearMap hP hG' fe = e)
    {fy : F} (hfy : fy = fc.1 + fe.1) {t : ℕ} (hwt : hammingNorm e = t)
    (hd : 6 * (genus k F : ℤ) ≤ designedDistance P G)
    (ht : 2 * (t : ℤ) ≤ designedDistance P G - 1)
    (hF₀deg : F₀.degree = (t : ℤ) + 2 * (genus k F : ℤ)) :
    ∃ m ≤ genus k F,
      (∀ j ≤ m,
        (ehrhardAdapt P G G' fy F₀ j).degree ≤ designedDistance P G - (genus k F : ℤ) - 1 ∧
        (ehrhardAdapt P G G' fy F₀ j + G).degree < Fintype.card ι ∧
        1 ≤ (ehrhardAdapt P G G' fy F₀ j - errorDivisor P e).dim) ∧
      (∀ j < m,
        (∃ i : ι,
          Module.finrank k
            (locatorStepSpace P G G' fy 1
              (ehrhardAdapt P G G' fy F₀ j - WeilDivisor.ofPoint (P i))) + 2 ≤
            Module.finrank k (locatorStepSpace P G G' fy 1 (ehrhardAdapt P G G' fy F₀ j))) ∧
        locatorGap P G G' fy e 1 (ehrhardAdapt P G G' fy F₀ (j + 1)) + 1 ≤
          locatorGap P G G' fy e 1 (ehrhardAdapt P G G' fy F₀ j)) ∧
      (¬ ∃ i : ι,
        Module.finrank k
          (locatorStepSpace P G G' fy 1
            (ehrhardAdapt P G G' fy F₀ m - WeilDivisor.ofPoint (P i))) + 2 ≤
          Module.finrank k (locatorStepSpace P G G' fy 1 (ehrhardAdapt P G G' fy F₀ m))) ∧
      ehrhardAdaptStep P G G' fy (ehrhardAdapt P G G' fy F₀ m) = ehrhardAdapt P G G' fy F₀ m ∧
      riemannRochSpace (ehrhardAdapt P G G' fy F₀ m - errorDivisor P e) ≠ ⊥ ∧
      locatorStepSpace P G G' fy 1 (ehrhardAdapt P G G' fy F₀ m) =
        riemannRochSpace (ehrhardAdapt P G G' fy F₀ m - errorDivisor P e) := by
  classical
  have hinv : ∀ j ≤ genus k F,
      (ehrhardAdapt P G G' fy F₀ j).degree ≤ designedDistance P G - (genus k F : ℤ) - 1 ∧
      (ehrhardAdapt P G G' fy F₀ j + G).degree < Fintype.card ι ∧
      1 ≤ (ehrhardAdapt P G G' fy F₀ j - errorDivisor P e).dim := fun j hj ↦
    ⟨(ehrhardAdapt_degree_le_designedDistance_sub hP F₀ G G' fy hd ht hF₀deg j).1,
     (ehrhardAdapt_degree_le_designedDistance_sub hP F₀ G G' fy hd ht hF₀deg j).2,
     (one_le_dim_ehrhardAdapt_sub_errorDivisor hF hP F₀ G G' fy hwt hF₀deg hj).1⟩
  have hstep_of_ne : ∀ j ≤ genus k F,
      locatorStepSpace P G G' fy 1 (ehrhardAdapt P G G' fy F₀ j) ≠
        riemannRochSpace (ehrhardAdapt P G G' fy F₀ j - errorDivisor P e) →
      ∃ i : ι,
        Module.finrank k
          (locatorStepSpace P G G' fy 1
            (ehrhardAdapt P G G' fy F₀ j - WeilDivisor.ofPoint (P i))) + 2 ≤
          Module.finrank k (locatorStepSpace P G G' fy 1 (ehrhardAdapt P G G' fy F₀ j)) := by
    intro j hj hne
    have hLne := (Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF _).mp (hinv j hj).2.2
    rcases ehrhard_dichotomy hF hex hPinj hP hG hG' hGG' hfe hfy hLne (hinv j hj).1 with
      ⟨heq, _⟩ | ⟨hstep, _⟩
    · exact absurd heq hne
    · exact hstep
  have hex_stop : ∃ m ≤ genus k F,
      locatorStepSpace P G G' fy 1 (ehrhardAdapt P G G' fy F₀ m) =
        riemannRochSpace (ehrhardAdapt P G G' fy F₀ m - errorDivisor P e) := by
    by_contra hnone; push Not at hnone
    have hdec : ∀ n ≤ genus k F,
        locatorGap P G G' fy e 1 (ehrhardAdapt P G G' fy F₀ n) + n ≤
          locatorGap P G G' fy e 1 F₀ := by
      intro n; induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        have hstep := hstep_of_ne n (by omega) (hnone n (by omega))
        have hdrop := locatorGap_one_ehrhardAdapt_step_le hF hPinj hP F₀ hG' hGG' hfe hfy n hstep
        have ihn := ih (by omega); omega
    have hg0 := hdec (genus k F) le_rfl
    have h0le := locatorGap_one_zero_le_genus hF hex hPinj hP hG hG' hGG' hfe hfy hwt hd ht hF₀deg
    have hgap0 : locatorGap P G G' fy e 1 (ehrhardAdapt P G G' fy F₀ (genus k F)) = 0 := by omega
    have hle := riemannRochSpace_sub_errorDivisor_le_locatorStepSpace_one
      hPinj hP (ehrhardAdapt P G G' fy F₀ (genus k F)) hG' hGG' hfe hfy
    rw [← powerLocatorSpace_one] at hle
    have hS_eq := (locatorGap_eq_zero_iff hF hle).mp hgap0
    rw [powerLocatorSpace_one] at hS_eq
    exact hnone (genus k F) le_rfl hS_eq
  let m := Nat.find hex_stop
  have hm_spec := Nat.find_spec hex_stop
  have hLne : riemannRochSpace (ehrhardAdapt P G G' fy F₀ m - errorDivisor P e) ≠ ⊥ :=
    (one_le_dim_ehrhardAdapt_sub_errorDivisor hF hP F₀ G G' fy hwt hF₀deg hm_spec.1).2
  have hhalt : ¬ ∃ i : ι,
      Module.finrank k
        (locatorStepSpace P G G' fy 1
          (ehrhardAdapt P G G' fy F₀ m - WeilDivisor.ofPoint (P i))) + 2 ≤
        Module.finrank k (locatorStepSpace P G G' fy 1 (ehrhardAdapt P G G' fy F₀ m)) := by
    rcases ehrhard_dichotomy hF hex hPinj hP hG hG' hGG' hfe hfy hLne
        (hinv m hm_spec.1).1 with ⟨_, hno⟩ | ⟨_, hne⟩
    · exact hno
    · exact absurd hm_spec.2 hne
  have hfix : ehrhardAdaptStep P G G' fy (ehrhardAdapt P G G' fy F₀ m) =
      ehrhardAdapt P G G' fy F₀ m :=
    ehrhardAdaptStep_eq_self P G G' fy hhalt
  refine ⟨m, hm_spec.1, fun j hj ↦ hinv j (hj.trans hm_spec.1), fun j hj ↦ ?_,
    hhalt, hfix, hLne, hm_spec.2⟩
  have hstep := hstep_of_ne j (hj.le.trans hm_spec.1) fun hEq ↦
    Nat.find_min hex_stop hj ⟨hj.le.trans hm_spec.1, hEq⟩
  exact ⟨hstep, locatorGap_one_ehrhardAdapt_step_le hF hPinj hP F₀ hG' hGG' hfe hfy j hstep⟩

/-- **Theorem**: For any AG code `C_L(P, G)` with
`6g ≤ d^*`, any received word `y = c + e` with `wt(e) = t ≤ (d^* - 1) / 2`, and any divisor
`F₀` with `deg F₀ = t + 2g`, Ehrhard's adaptation continues strictly for `j < m` and terminates
and stabilizes at `m ≤ g` with `S_1(F_m) = L(F_m - D_e) ≠ ⊥`, an ambient splitting `Z` exists,
and for every ambient splitting `Z` and every nonzero `Λ ∈ S_1(F_m)`, projection recovers `fe`
(`ev_P(fe) = e`) and `fc = fy - fe` (`ev_P(fc) = c`). -/
theorem ehrhard_unique_decoding_correct [DecidableEq k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G') {y c e : ι → k} {t : ℕ}
    (hy : IsReceivedWord (goppaEvalCode hP hG) y c e t)
    {fc : riemannRochSpace G} {fe : riemannRochSpace G'}
    (hfc : goppaEvalLinearMap hP hG fc = c) (hfe : goppaEvalLinearMap hP hG' fe = e)
    {fy : F} (hfy : fy = fc.1 + fe.1) (hd : 6 * (genus k F : ℤ) ≤ designedDistance P G)
    (ht : 2 * (t : ℤ) ≤ designedDistance P G - 1)
    (hF₀deg : F₀.degree = (t : ℤ) + 2 * (genus k F : ℤ)) :
    ∃ m ≤ genus k F,
      let Fm := ehrhardAdapt P G G' fy F₀ m
      (∀ j < m, ∃ i : ι,
        Module.finrank k
          (locatorStepSpace P G G' fy 1
            (ehrhardAdapt P G G' fy F₀ j - WeilDivisor.ofPoint (P i))) + 2 ≤
          Module.finrank k (locatorStepSpace P G G' fy 1 (ehrhardAdapt P G G' fy F₀ j))) ∧
      (¬ ∃ i : ι,
        Module.finrank k
          (locatorStepSpace P G G' fy 1 (Fm - WeilDivisor.ofPoint (P i))) + 2 ≤
          Module.finrank k (locatorStepSpace P G G' fy 1 Fm)) ∧
      ehrhardAdaptStep P G G' fy Fm = Fm ∧
      locatorStepSpace P G G' fy 1 Fm = riemannRochSpace (Fm - errorDivisor P e) ∧
      locatorStepSpace P G G' fy 1 Fm ≠ ⊥ ∧
      (Fm + 1 • G).degree < Fintype.card ι ∧
      (∃ Z : Submodule k F, IsAmbientSplitting P Fm G G' 1 Z) ∧
      ∀ {Z : Submodule k F} (hZ : IsAmbientSplitting P Fm G G' 1 Z) {Λ : F},
        Λ ∈ locatorStepSpace P G G' fy 1 Fm → Λ ≠ 0 →
          ∃ hmem : Λ * fy ∈ riemannRochSpace (Fm + 1 • G'),
            let fe_rec : F := (projErrorSummand hZ ⟨Λ * fy, hmem⟩ : F) / Λ
            fe_rec = fe.1 ∧ fy - fe_rec = fc.1 ∧
              ∃ (hfe_mem : fe_rec ∈ riemannRochSpace G')
                (hfc_mem : fy - fe_rec ∈ riemannRochSpace G),
                goppaEvalLinearMap hP hG' ⟨fe_rec, hfe_mem⟩ = e ∧
                  goppaEvalLinearMap hP hG ⟨fy - fe_rec, hfc_mem⟩ = c := by
  obtain ⟨m, hm, hinv, hsteps, hhalt, hfix, hLne, hSeq⟩ := ehrhard_unique_decoding_termination
    hF hex hPinj hP hG hG' hGG' hfe hfy (isReceivedWord_iff.mp hy).2.1 hd ht hF₀deg
  have hNB : (ehrhardAdapt P G G' fy F₀ m + 1 • G).degree < Fintype.card ι := by
    rw [one_nsmul]; exact (hinv m le_rfl).2.1
  refine ⟨m, hm, fun j hj ↦ (hsteps j hj).1, hhalt, hfix, hSeq, hSeq ▸ hLne, hNB,
    exists_ambientSplitting hF hPinj hP hG hG' hGG' hNB, ?_⟩
  intro Z hZ Λ hΛ hΛ0
  have hΛe : Λ ∈ riemannRochSpace (ehrhardAdapt P G G' fy F₀ m - errorDivisor P e) := by
    rwa [← hSeq]
  obtain ⟨hmem, _, _, hdiv⟩ :=
    recoverErrorSection hPinj hP hG' hGG' hZ hfe hfy hΛe hΛ0
  have hfc_eq : fy - (projErrorSummand hZ ⟨Λ * fy, hmem⟩ : F) / Λ = fc.1 := by
    rw [hdiv, hfy, add_sub_cancel_right]
  exact ⟨hmem, hdiv, hfc_eq, hdiv ▸ fe.2, hfc_eq ▸ fc.2,
    (congrArg (goppaEvalLinearMap hP hG') (Subtype.ext hdiv)).trans hfe,
    (congrArg (goppaEvalLinearMap hP hG) (Subtype.ext hfc_eq)).trans hfc⟩

/-- Pure received-word wrapper for `ehrhard_unique_decoding_correct`: given only
`IsReceivedWord (goppaEvalCode hP hG) y c e t` and `fy ∈ L(G')` with `ev_P(fy) = y`,
Ehrhard's Algorithm 1 continues strictly for `j < m` and halts/stabilizes at `m ≤ g` with
`S_1(F_m) = L(F_m - D_e) ≠ ⊥`, an ambient splitting `Z` exists, and every ambient splitting `Z`
and every nonzero `Λ ∈ S_1(F_m)` recover `fe_rec ∈ L(G')` (`ev_P(fe_rec) = e`) and
`fc_rec = fy - fe_rec ∈ L(G)` (`ev_P(fc_rec) = c`). -/
theorem ehrhard_unique_decoding_from_receivedWord [DecidableEq k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G') {y c e : ι → k} {t : ℕ}
    (hy : IsReceivedWord (goppaEvalCode hP hG) y c e t)
    {fy : riemannRochSpace G'} (hfy : goppaEvalLinearMap hP hG' fy = y)
    (hd : 6 * (genus k F : ℤ) ≤ designedDistance P G)
    (ht : 2 * (t : ℤ) ≤ designedDistance P G - 1)
    (hF₀deg : F₀.degree = (t : ℤ) + 2 * (genus k F : ℤ)) :
    ∃ m ≤ genus k F,
      let Fm := ehrhardAdapt P G G' fy.1 F₀ m
      (∀ j < m, ∃ i : ι,
        Module.finrank k
          (locatorStepSpace P G G' fy.1 1
            (ehrhardAdapt P G G' fy.1 F₀ j - WeilDivisor.ofPoint (P i))) + 2 ≤
          Module.finrank k (locatorStepSpace P G G' fy.1 1 (ehrhardAdapt P G G' fy.1 F₀ j))) ∧
      (¬ ∃ i : ι,
        Module.finrank k
          (locatorStepSpace P G G' fy.1 1 (Fm - WeilDivisor.ofPoint (P i))) + 2 ≤
          Module.finrank k (locatorStepSpace P G G' fy.1 1 Fm)) ∧
      ehrhardAdaptStep P G G' fy.1 Fm = Fm ∧
      locatorStepSpace P G G' fy.1 1 Fm = riemannRochSpace (Fm - errorDivisor P e) ∧
      locatorStepSpace P G G' fy.1 1 Fm ≠ ⊥ ∧
      (Fm + 1 • G).degree < Fintype.card ι ∧
      (∃ Z : Submodule k F, IsAmbientSplitting P Fm G G' 1 Z) ∧
      ∀ {Z : Submodule k F} (hZ : IsAmbientSplitting P Fm G G' 1 Z) {Λ : F},
        Λ ∈ locatorStepSpace P G G' fy.1 1 Fm → Λ ≠ 0 →
          ∃ hmem : Λ * fy.1 ∈ riemannRochSpace (Fm + 1 • G'),
            let fe_rec : F := (projErrorSummand hZ ⟨Λ * fy.1, hmem⟩ : F) / Λ
            ∃ (hfe_mem : fe_rec ∈ riemannRochSpace G')
              (hfc_mem : fy.1 - fe_rec ∈ riemannRochSpace G),
              goppaEvalLinearMap hP hG' ⟨fe_rec, hfe_mem⟩ = e ∧
                goppaEvalLinearMap hP hG ⟨fy.1 - fe_rec, hfc_mem⟩ = c := by
  obtain ⟨fc, hfc⟩ := (mem_goppaEvalCode_iff (hP := hP) (hG := hG)).mp
    (isReceivedWord_iff.mp hy).1
  let fe : riemannRochSpace G' := fy - ⟨fc.1, riemannRochSpace_mono hGG' fc.2⟩
  have hfe : goppaEvalLinearMap hP hG' fe = e := by
    ext i
    have h1 := congrFun hfy i; have h2 := congrFun hfc i
    have hyce := congrFun (isReceivedWord_iff.mp hy).2.2 i
    simp only [goppaEvalLinearMap_apply, Pi.add_apply] at h1 h2 hyce
    rw [map_sub, Pi.sub_apply, goppaEvalLinearMap_apply, goppaEvalLinearMap_apply]
    change (P i).evalAtRational (hP i) ⟨fy.1, _⟩ -
        (P i).evalAtRational (hP i) ⟨fc.1, _⟩ = e i
    rw [h1, h2, hyce, add_sub_cancel_left]
  have hfy_sum : fy.1 = fc.1 + fe.1 := by change fy.1 = fc.1 + (fy.1 - fc.1); ring
  obtain ⟨m, hm, hsteps, hhalt, hfix, hSeq, hSne, hNB, hZex, hrec⟩ :=
    ehrhard_unique_decoding_correct hF hex hPinj hP hG hG' hGG' hy hfc hfe hfy_sum hd ht hF₀deg
  refine ⟨m, hm, hsteps, hhalt, hfix, hSeq, hSne, hNB, hZex, ?_⟩
  intro Z hZ Λ hΛ hΛ0
  obtain ⟨hmem, _, _, hfe_mem, hfc_mem, hfe_eq, hfc_eq⟩ := hrec hZ hΛ hΛ0
  exact ⟨hmem, hfe_mem, hfc_mem, hfe_eq, hfc_eq⟩

/-- **Top-level Theorem (`\label{thm:halfmd}`, `ms.tex:419–421`)**: given only an AG code
`C = C_L(P, G)` with `6g ≤ d^*`, a divisor `F₀` with `deg F₀ = t + 2g`, and a received word
`y = c + e` (`c ∈ C`, `wt(e) = t ≤ (d^* - 1) / 2`), there exist an ambient divisor `G' ≥ G`,
an interpolation subspace `L(G) ≤ V ≤ L(G')` with `ev : V ≃ₗ[k] (ι → k)`, and an interpolating
section `fy ∈ V ⊆ L(G')` (`ev_P(fy) = y`) such that Ehrhard's Algorithm 1 continues strictly for
`j < m` and terminates and stabilizes at `m ≤ g` with `S_1(F_m) = L(F_m - D_e) ≠ ⊥`, an ambient
splitting `Z` exists, every ambient splitting `Z` and every nonzero `Λ ∈ S_1(F_m)` recover
`fe_rec ∈ L(G')` (`ev_P(fe_rec) = e`) and `fc_rec = fy - fe_rec ∈ L(G)` (`ev_P(fc_rec) = c`),
and `c` is the unique bounded-distance decoding solution in `boundedDecodingSolutions C y t`. -/
theorem ehrhard_unique_decoding [DecidableEq k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {F₀ G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    {y c e : ι → k} {t : ℕ} (hy : IsReceivedWord (goppaEvalCode hP hG) y c e t)
    (hd : 6 * (genus k F : ℤ) ≤ designedDistance P G)
    (ht : 2 * (t : ℤ) ≤ designedDistance P G - 1)
    (hF₀deg : F₀.degree = (t : ℤ) + 2 * (genus k F : ℤ)) :
    ∃ (G' : Divisor k F) (hG' : ∀ i, G'.coeff (P i) = 0)
      (V : Submodule k F) (hVG' : V ≤ riemannRochSpace G')
      (ev : V ≃ₗ[k] (ι → k)) (fy : riemannRochSpace G'),
      G ≤ G' ∧
      riemannRochSpace G ≤ V ∧
      fy.1 ∈ V ∧
      (∀ v : V, ev v = goppaEvalLinearMap hP hG' ⟨v.1, hVG' v.2⟩) ∧
      goppaEvalLinearMap hP hG' fy = y ∧
      (∃ m ≤ genus k F,
        let Fm := ehrhardAdapt P G G' fy.1 F₀ m
        (∀ j < m, ∃ i : ι,
          Module.finrank k
            (locatorStepSpace P G G' fy.1 1
              (ehrhardAdapt P G G' fy.1 F₀ j - WeilDivisor.ofPoint (P i))) + 2 ≤
            Module.finrank k (locatorStepSpace P G G' fy.1 1 (ehrhardAdapt P G G' fy.1 F₀ j))) ∧
        (¬ ∃ i : ι,
          Module.finrank k
            (locatorStepSpace P G G' fy.1 1 (Fm - WeilDivisor.ofPoint (P i))) + 2 ≤
            Module.finrank k (locatorStepSpace P G G' fy.1 1 Fm)) ∧
        ehrhardAdaptStep P G G' fy.1 Fm = Fm ∧
        locatorStepSpace P G G' fy.1 1 Fm = riemannRochSpace (Fm - errorDivisor P e) ∧
        locatorStepSpace P G G' fy.1 1 Fm ≠ ⊥ ∧
        (Fm + 1 • G).degree < Fintype.card ι ∧
        (∃ Z : Submodule k F, IsAmbientSplitting P Fm G G' 1 Z) ∧
        ∀ {Z : Submodule k F} (hZ : IsAmbientSplitting P Fm G G' 1 Z) {Λ : F},
          Λ ∈ locatorStepSpace P G G' fy.1 1 Fm → Λ ≠ 0 →
            ∃ hmem : Λ * fy.1 ∈ riemannRochSpace (Fm + 1 • G'),
              let fe_rec : F := (projErrorSummand hZ ⟨Λ * fy.1, hmem⟩ : F) / Λ
              ∃ (hfe_mem : fe_rec ∈ riemannRochSpace G')
                (hfc_mem : fy.1 - fe_rec ∈ riemannRochSpace G),
                goppaEvalLinearMap hP hG' ⟨fe_rec, hfe_mem⟩ = e ∧
                  goppaEvalLinearMap hP hG ⟨fy.1 - fe_rec, hfc_mem⟩ = c) ∧
      (boundedDecodingSolutions (goppaEvalCode hP hG : Set (ι → k)) y t).Subsingleton := by
  obtain ⟨ω, hωmem, hω0, _, _⟩ :=
    exists_weilDifferential_order_neg_one_residue_one hF hex hPinj hP
  let W := weilDifferentialDivisor hF hex hωmem hω0
  have hWrr : W.IsRiemannRochDivisor (genus k F) :=
    isRiemannRochDivisor_weilDifferentialDivisor hF hex hωmem hω0
  obtain ⟨G', hGG', hG', hdimG'⟩ := exists_ambientDivisor hF hex hP hWrr hG
  have hGdeg : G.degree < Fintype.card ι := by
    rw [designedDistance_eq] at ht
    omega
  obtain ⟨V, hVG', hGV, ev, hev_V, _⟩ :=
    exists_interpolationSubspace_of_degree_lt hF hex hPinj hP hWrr hG hG' hGG' hGdeg hdimG'
  let fy : riemannRochSpace G' := ⟨(ev.symm y).1, hVG' (ev.symm y).2⟩
  have hfy : goppaEvalLinearMap hP hG' fy = y :=
    (hev_V (ev.symm y)).symm.trans (ev.apply_symm_apply y)
  have hrun := ehrhard_unique_decoding_from_receivedWord hF hex hPinj hP hG hG' hGG' hy hfy
    hd ht hF₀deg
  have huniq : (boundedDecodingSolutions (goppaEvalCode hP hG : Set (ι → k)) y t).Subsingleton := by
    by_cases hCbot : goppaEvalCode hP hG = ⊥
    · intro c₁ hc₁ c₂ hc₂
      rw [mem_boundedDecodingSolutions_iff, SetLike.mem_coe, hCbot, Submodule.mem_bot] at hc₁ hc₂
      exact hc₁.1.trans hc₂.1.symm
    · have hdist := (goppaEvalCode_parameters hF hex hPinj hP hG hGdeg).2.2.1 hCbot
      exact subsingleton_boundedDecodingSolutions (by omega)
  exact ⟨G', hG', V, hVG', ev, fy, hGG', hGV, (ev.symm y).2, hev_V, hfy, hrun, huniq⟩

end EhrhardAlgorithm

/-! ### Part 5: `[E92, Proposition 1]` (`\label{rem:9293}`, Appendix B) -/

section Ehrhard1992Comparison

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]

/-- **`[E92, Proposition 1]` (Function version, `ms.tex:461–463, 1061–1081`)**:
if `deg F₀ + t < d^*`, then `S_1(F₀) = L(F₀ - D_e)`. -/
theorem locatorStepSpace_one_eq_riemannRochSpace_sub_errorDivisor_of_deg_add_lt [DecidableEq k]
    (hF : IsFunctionField k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G') {fc : riemannRochSpace G}
    {fe : riemannRochSpace G'} {e : ι → k} (hfe : goppaEvalLinearMap hP hG' fe = e)
    {fy : F} (hfy : fy = fc.1 + fe.1)
    (hdeg : F₀.degree + (hammingNorm e : ℤ) < designedDistance P G) :
    locatorStepSpace P G G' fy 1 F₀ = riemannRochSpace (F₀ - errorDivisor P e) := by
  refine le_antisymm ?_
    (riemannRochSpace_sub_errorDivisor_le_locatorStepSpace_one hPinj hP F₀ hG' hGG' hfe hfy)
  intro Λ hΛ
  have hΛF₀ := (mem_locatorStepSpace_iff.mp hΛ).1
  have hmul : Λ * fy ∈
      riemannRochSpace (F₀ + 1 • G) ⊔ riemannRochSpace (F₀ + 1 • G' - goppaEvalDivisor P) := by
    simpa only [pow_one] using (mem_locatorStepSpace_iff.mp hΛ).2
  obtain ⟨g, hg, h, hh, hgh⟩ := Submodule.mem_sup.mp hmul
  rw [one_nsmul] at hg hh
  have hdiff : Λ * fc.1 - g = h - Λ * fe.1 := by
    have hfy_eq : g + h = Λ * fc.1 + Λ * fe.1 := hgh.trans (mul_fy_eq_add hfy)
    linear_combination -hfy_eq
  have h1 : h - Λ * fe.1 ∈ riemannRochSpace (F₀ + G) :=
    hdiff ▸ sub_mem (mul_mem_riemannRochSpace_add hΛF₀ fc.2) hg
  have h2 : h - Λ * fe.1 ∈ riemannRochSpace (F₀ + G' - goppaEvalDivisor P + errorDivisor P e) :=
    sub_mem (riemannRochSpace_mono (le_add_of_nonneg_right (errorDivisor_nonneg P e)) hh)
      (mul_fe_mem_add_errorDivisor hPinj hP hG' hfe hΛF₀)
  have hinter : h - Λ * fe.1 ∈
      riemannRochSpace ((F₀ + G) ⊓ (F₀ + G' - goppaEvalDivisor P + errorDivisor P e)) := by
    rw [riemannRochSpace_inf]; exact ⟨h1, h2⟩
  rw [inf_add_goppaEvalDivisor_sub_add_errorDivisor hPinj F₀ hG hG' hGG' e] at hinter
  have hneg : (G + F₀ - goppaEvalDivisor P + errorDivisor P e).degree < 0 := by
    rw [map_add, map_sub, map_add, degree_goppaEvalDivisor hP, degree_errorDivisor hP]
    rw [designedDistance_eq] at hdeg; omega
  rw [riemannRochSpace_eq_bot_of_neg_deg hF hneg, Submodule.mem_bot] at hinter
  have hΛfe_eq : Λ * fe.1 = h := (sub_eq_zero.mp hinter).symm
  exact mem_riemannRochSpace_sub_errorDivisor_of_mul_mem hPinj hP hG' hfe hΛF₀ (hΛfe_eq ▸ hh)

/-- Remark (`ms.tex:459–460`): combining `t + g ≤ deg F₀` with `deg F₀ + t < d^*` restricts the
decoding radius in `[E92]` to `2 * t ≤ d^* - 1 - g`. -/
theorem two_mul_weight_le_designedDistance_sub_one_sub_genus {P : ι → Place k F}
    {F₀ G : Divisor k F} {t : ℕ}
    (hlow : (t : ℤ) + (genus k F : ℤ) ≤ F₀.degree)
    (hhigh : F₀.degree + (t : ℤ) < designedDistance P G) :
    2 * (t : ℤ) ≤ designedDistance P G - 1 - (genus k F : ℤ) := by
  omega

end Ehrhard1992Comparison

end Papers.arxiv_2103_11188
