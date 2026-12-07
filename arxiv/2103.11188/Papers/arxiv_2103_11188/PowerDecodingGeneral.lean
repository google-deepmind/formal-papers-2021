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

public import Papers.arxiv_2103_11188.PowerDecodingTwo

/-!
# General Power Decoding ($\ell \ge 2$): Drop Chain, Radius, and Parameter Regime

This module formalizes Section 4 and Section 5.1 of
Isabella Panaccione, *"Attaining Sudan's decoding radius with no genus penalty for algebraic
geometry codes"* (`arXiv:2103.11188v2`), building on the arbitrary-`ℓ` error-locator inclusion,
`lem1`, `lem2`, and `prop:chiave2` established in `Papers.arxiv_2103_11188.PowerDecodingTwo`.

## Main declarations

- `Papers.arxiv_2103_11188.deg_add_nsmul_lt_of_le`,
  `Papers.arxiv_2103_11188.ambientSplitting_finrank_of_le`,
  `Papers.arxiv_2103_11188.locatorStepSpace_map_eq_powerErrorLocatingKernel_of_standing`,
  `Papers.arxiv_2103_11188.`
  `locatorStepSpace_map_eq_powerErrorLocatingKernel_of_standing_of_perfectField`,
  `Papers.arxiv_2103_11188.locatorStepSpace_map_eq_powerErrorLocatingKernel_of_weilDifferential`,
  `Papers.arxiv_2103_11188.`
  `locatorStepSpace_map_eq_powerErrorLocatingKernel_of_weilDifferential_of_perfectField`:
  Section 4 degree monotonicity, repaired complementary dimensions, and `ev_P(S_i(F₀)) =
  K_y^{(i)}` for arbitrary `1 ≤ i`.
- `Papers.arxiv_2103_11188.locatorChainSpace`,
  `Papers.arxiv_2103_11188.finrank_powerLocatorSpace_add_succ_le_of_strict`,
  `Papers.arxiv_2103_11188.locatorGap_sub_ofPoint_add_one_le`,
  `Papers.arxiv_2103_11188.locatorGap_sub_ofPoint_add_le`: the `(ℓ + 1)`-step filtration chain
  between `S(F₀ - P₀)` and `S(F₀)` (`ms.tex:893–897`), `prop:chiave2` gap drop `Δ_{j+1} + 1 ≤ Δ_j`,
  and empirical gap reduction `Δ_j + ℓ ≤ Δ₀`.
- `Papers.arxiv_2103_11188.powerDecodingGeneral_termination_of_empirical_drop`,
  `Papers.arxiv_2103_11188.powerDecodingGeneral_decoding_radius_bound`,
  `Papers.arxiv_2103_11188.powerDecodingGeneral_decoding_radius_bound_of_pos_genus`,
  `Papers.arxiv_2103_11188.locatorGap_gt_of_decoding_radius_lt`,
  `Papers.arxiv_2103_11188.powerDecodingGeneral_theorem`:
  termination in `≤ g` adaptation steps and the general decoding-radius bound `2 * (ℓ + 1) * t ≤
  2 * ℓ * n - ℓ * (ℓ + 1) * deg G - 2 * ℓ`
  together with its `Δ₀ > ℓg` radius-exceeded contrapositive.
- `Papers.arxiv_2103_11188.powerDecoding_param_ii_iff`,
  `Papers.arxiv_2103_11188.powerDecoding_param_iii_iff`,
  `Papers.arxiv_2103_11188.powerDecoding_param_iv_iff`,
  `Papers.arxiv_2103_11188.powerDecoding_param_ii_implies_iv`,
  `Papers.arxiv_2103_11188.powerDecoding_param_ii_implies_iii_repair`,
  `Papers.arxiv_2103_11188.powerDecoding_param_intervals_two_and_three`,
  `Papers.arxiv_2103_11188.powerDecoding_star_regime_termination`: Section 5.1 parameter
  equivalences, sharp `(ii') → (iii')` repair, `ℓ = 2, 3` intervals, and the `(*)` sum-space
  regime (`ms.tex:985–990`).

## Source correspondence

- `ms.tex` (`arXiv:2103.11188v2`):
  - Section 4.1 (`ms.tex:818–835`):
    `deg_add_nsmul_lt_of_le`, `ambientSplitting_finrank_of_le`.
  - Section 4.2 (`ms.tex:844–915`):
    `locatorStepSpace_map_eq_powerErrorLocatingKernel_of_standing`, `locatorChainSpace`,
    `finrank_powerLocatorSpace_add_succ_le_of_strict`,
    `powerDecodingGeneral_termination_of_empirical_drop`,
    `powerDecodingGeneral_decoding_radius_bound`, `locatorGap_gt_of_decoding_radius_lt`,
    `powerDecodingGeneral_theorem` (with `LFDeInSi`, `lem1`, `lem2>2`, and `prop:chiave2` already
    proved for all `1 ≤ ℓ` in `PowerDecodingTwo`).
  - Section 5.1 (`ms.tex:919–943, 985–990`): `powerDecoding_param_ii_iff`,
    `powerDecoding_param_iii_iff`, `powerDecoding_param_iv_iff`,
    `powerDecoding_param_ii_implies_iv`, `powerDecoding_param_ii_implies_iii_repair`,
    `powerDecoding_param_intervals_two_and_three`, `powerDecoding_star_regime_termination`.

## Formalization Notes

Section 4.1–4.2 statement repairs (`lem:dimZ>2`, `def:Si`, `def:Kyi`) and Section 5.1
`(ii') → (iii')` (`ms.tex:936`) are implemented here and attested by concrete counterexamples in
`Papers.arxiv_2103_11188.Errata` and `Papers.arxiv_2103_11188.ErrataDivisor`.
-/

public section

namespace Papers.arxiv_2103_11188

open scoped BigOperators
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Divisor

/-! ### Part 1: Section 4 Foundations, Complementary Dimensions, and `S_i(F₀) = K_y^{(i)}` -/

section GeneralFoundations

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]

/-- Under `0 ≤ deg G` and `deg(F₀ + ℓ • G) < n`, every `i ≤ ℓ` satisfies `deg(F₀ + i • G) < n`
(`ms.tex:822`, following Assumption `\label{NB>2}`). -/
theorem deg_add_nsmul_lt_of_le {F₀ G : Divisor k F} (hGdeg : 0 ≤ G.degree) {ℓ i : ℕ} (hi : i ≤ ℓ)
    (hdeg : (F₀ + ℓ • G).degree < Fintype.card ι) :
    (F₀ + i • G).degree < Fintype.card ι := by
  rw [map_add, map_nsmul, nsmul_eq_mul] at hdeg ⊢
  have hle : (i : ℤ) * G.degree ≤ (ℓ : ℤ) * G.degree :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hGdeg
  omega

/-- Repaired **Lemma `\label{lem:dimZ>2}`** (`ms.tex:829–835`): for `1 ≤ i` with
`i ≤ 2 ∨ 0 ≤ deg G`, every complement `Z_i` satisfies `dim Z_i = deg(D - F₀ - i • G) + g - 1`. -/
theorem ambientSplitting_finrank_of_le (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ j, (P j).degree = 1)
    {W F₀ G G' : Divisor k F} (hW : W.IsRiemannRochDivisor (genus k F))
    (hG' : ∀ j, G'.coeff (P j) = 0) (hdimG' : (W + goppaEvalDivisor P - G').dim = 0)
    {t i : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ Fintype.card ι)
    (hF₀deg : (t : ℤ) + (genus k F : ℤ) ≤ F₀.degree) (hGdeg : (genus k F : ℤ) - 1 ≤ G.degree)
    (hi1 : 1 ≤ i) (hiG : i ≤ 2 ∨ 0 ≤ G.degree) {Z : Submodule k F}
    (hZ : IsAmbientSplitting P F₀ G G' i Z) :
    (Module.finrank k Z : ℤ) =
      (goppaEvalDivisor P - F₀ - i • G).degree + (genus k F : ℤ) - 1 :=
  hZ.finrank_eq_of_bounds hF hex hPinj hP hW hG' hdimG' ht hn hF₀deg hGdeg hi1 hiG

/-- Section 4 duality theorem (`ms.tex:853–859`): under `supp(F₀) ∩ P = ∅`, `2g ≤ deg G`,
`(W + D - G').dim = 0`, `1 ≤ t`, `t + g ≤ deg F₀`, `1 ≤ i`, and `deg(F₀ + i • G) < n`, we have
`ev_P(S_i(F₀)) = K_y^{(i)}`. -/
theorem locatorStepSpace_map_eq_powerErrorLocatingKernel_of_standing
    [Algebra.IsGeometricallyReduced k F] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ j, (P j).degree = 1) {W F₀ G G' : Divisor k F}
    (hW : W.IsRiemannRochDivisor (genus k F)) (hF₀ : ∀ j, F₀.coeff (P j) = 0)
    (hG : ∀ j, G.coeff (P j) = 0) (hG' : ∀ j, G'.coeff (P j) = 0) (hGG' : G ≤ G')
    (hdimG' : (W + goppaEvalDivisor P - G').dim = 0) {fy : riemannRochSpace G'} {y : ι → k}
    (hfy : goppaEvalLinearMap hP hG' fy = y) {t i : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ Fintype.card ι)
    (hF₀deg : (t : ℤ) + (genus k F : ℤ) ≤ F₀.degree) (hGdeg : 2 * (genus k F : ℤ) ≤ G.degree)
    (hi1 : 1 ≤ i) (hdeg : (F₀ + i • G).degree < Fintype.card ι) {B : LinearCode k ι}
    (hB : B.euclideanDual = goppaEvalCode hP (coeff_add_nsmul_eq_zero hF₀ hG 1)) :
    ((locatorStepSpace P G G' fy.1 i F₀).submoduleOf (riemannRochSpace F₀)).map
        (goppaEvalLinearMap hP hF₀) =
      (goppaEvalCode hP hF₀).powerErrorLocatingKernel B (goppaEvalCode hP hG) i y := by
  have hGdeg' : (genus k F : ℤ) - 1 ≤ G.degree := by
    have : (0 : ℤ) ≤ genus k F := Nat.cast_nonneg _
    omega
  have hGnn : 0 ≤ G.degree := by
    have : (0 : ℤ) ≤ genus k F := Nat.cast_nonneg _
    omega
  obtain ⟨hnsG, hnsG'⟩ := nonspecial_bounds_of_bounds hF hex hPinj hP hW hG' hdimG' ht hn hF₀deg
    hGdeg' hi1 (Or.inr hGnn)
  have hmum : i = 1 ∨
      (2 * (genus k F : ℤ) ≤ G.degree ∧ 2 * (genus k F : ℤ) + 1 ≤ (F₀ + G).degree) ∨
      (2 * (genus k F : ℤ) + 1 ≤ G.degree ∧ 2 * (genus k F : ℤ) ≤ (F₀ + G).degree) :=
    Or.inr (Or.inl ⟨hGdeg, by rw [map_add]; omega⟩)
  exact locatorStepSpace_map_eq_powerErrorLocatingKernel_of_goppaDiffCode_eq hF hex hPinj hP hF₀
    hG hG' hGG' hfy hdeg hnsG hnsG'
    (goppaDiffCode_add_nsmul_eq hF hex hPinj hP hF₀ hG hB hi1 hmum)

/-- Canonical `\eqref{def:AB}` realization of Section 4 duality (`ms.tex:500, 853–859`): with
`W = (ω)` for a normalized canonical differential `ω` and `B = C_L(P, W + D - G - F₀)`,
`ev_P(S_i(F₀)) = K_y^{(i)}` holds for all `1 ≤ i` without an auxiliary code hypothesis `B`. -/
theorem locatorStepSpace_map_eq_powerErrorLocatingKernel_of_weilDifferential
    [Algebra.IsGeometricallyReduced k F] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ j, (P j).degree = 1) {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hωmem : ω ∈ weilDifferentialSpace k F) (hω0 : ω ≠ 0)
    (hW : ∀ j, weilDifferentialOrder hF hex hωmem hω0 (P j) = -1)
    (hres : ∀ j, repartitionDualComponent ω (P j) 1 = 1) {F₀ G G' : Divisor k F}
    (hF₀ : ∀ j, F₀.coeff (P j) = 0) (hG : ∀ j, G.coeff (P j) = 0)
    (hG' : ∀ j, G'.coeff (P j) = 0) (hGG' : G ≤ G')
    (hdimG' : (weilDifferentialDivisor hF hex hωmem hω0 + goppaEvalDivisor P - G').dim = 0)
    {fy : riemannRochSpace G'} {y : ι → k} (hfy : goppaEvalLinearMap hP hG' fy = y)
    {t i : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ Fintype.card ι)
    (hF₀deg : (t : ℤ) + (genus k F : ℤ) ≤ F₀.degree) (hGdeg : 2 * (genus k F : ℤ) ≤ G.degree)
    (hi1 : 1 ≤ i) (hdeg : (F₀ + i • G).degree < Fintype.card ι) :
    let hWDGF := coeff_weilDifferentialDivisor_add_sub_sub_eq_zero hF hex hPinj hωmem hω0 hW hG hF₀
    ((locatorStepSpace P G G' fy.1 i F₀).submoduleOf (riemannRochSpace F₀)).map
        (goppaEvalLinearMap hP hF₀) =
      (goppaEvalCode hP hF₀).powerErrorLocatingKernel (goppaEvalCode hP hWDGF)
        (goppaEvalCode hP hG) i y := by
  have hGdeg' : (genus k F : ℤ) - 1 ≤ G.degree := by
    have : (0 : ℤ) ≤ genus k F := Nat.cast_nonneg _
    omega
  have hGnn : 0 ≤ G.degree := by
    have : (0 : ℤ) ≤ genus k F := Nat.cast_nonneg _
    omega
  have hWrr : (weilDifferentialDivisor hF hex hωmem hω0).IsRiemannRochDivisor (genus k F) :=
    isRiemannRochDivisor_weilDifferentialDivisor hF hex hωmem hω0
  obtain ⟨hnsG, hnsG'⟩ := nonspecial_bounds_of_bounds hF hex hPinj hP hWrr hG' hdimG' ht hn
    hF₀deg hGdeg' hi1 (Or.inr hGnn)
  have hdiff := goppaDiffCode_add_nsmul_eq_of_weilDifferential hF hex hPinj hP hωmem hω0 hW hres
    hF₀ hG hi1 (Or.inr (Or.inl ⟨hGdeg, by rw [map_add]; omega⟩))
  exact locatorStepSpace_map_eq_powerErrorLocatingKernel_of_goppaDiffCode_eq hF hex hPinj hP hF₀
    hG hG' hGG' hfy hdeg hnsG hnsG' hdiff

end GeneralFoundations

/-! ### Part 2: Empirical $(\ell + 1)$-Drop Chain, Termination, and Decoding Radius -/

section EmpiricalDropAndRadius

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]

/-- Intermediate filtration subspace `C_r` in the Section 4 empirical drop chain (`ms.tex:897`):
`(⨅ i ∈ Icc 1 r, S_i(F₀ - P₀)) ⊓ (⨅ i ∈ Icc (r + 1) ℓ, S_i(F₀))`. -/
noncomputable def locatorChainSpace (P : ι → Place k F) (G G' : Divisor k F) (fy : F) (ℓ : ℕ)
    (F₀ : Divisor k F) (P₀ : Place k F) (r : ℕ) : Submodule k F :=
  (⨅ i ∈ Finset.Icc 1 r, locatorStepSpace P G G' fy i (F₀ - WeilDivisor.ofPoint P₀)) ⊓
    (⨅ i ∈ Finset.Icc (r + 1) ℓ, locatorStepSpace P G G' fy i F₀)

/-- Unapplied definitional equality for `locatorChainSpace`. -/
theorem locatorChainSpace_def (P : ι → Place k F) (G G' : Divisor k F) (fy : F) (ℓ : ℕ)
    (F₀ : Divisor k F) (P₀ : Place k F) (r : ℕ) :
    locatorChainSpace P G G' fy ℓ F₀ P₀ r =
      (⨅ i ∈ Finset.Icc 1 r, locatorStepSpace P G G' fy i (F₀ - WeilDivisor.ofPoint P₀)) ⊓
        (⨅ i ∈ Finset.Icc (r + 1) ℓ, locatorStepSpace P G G' fy i F₀) :=
  (rfl)

@[simp]
theorem locatorChainSpace_zero (P : ι → Place k F) (G G' : Divisor k F) (fy : F) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (F₀ : Divisor k F) (P₀ : Place k F) :
    locatorChainSpace P G G' fy ℓ F₀ P₀ 0 = powerLocatorSpace P G G' fy ℓ F₀ := by
  have hIcc : Finset.Icc 1 0 = ∅ := by decide
  rw [locatorChainSpace_def, hIcc]
  simp [powerLocatorSpace_eq_biInf_of_one_le P G G' fy hℓ]

@[simp]
theorem locatorChainSpace_self (P : ι → Place k F) (G G' : Divisor k F) (fy : F) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (F₀ : Divisor k F) (P₀ : Place k F) :
    locatorChainSpace P G G' fy ℓ F₀ P₀ ℓ =
      powerLocatorSpace P G G' fy ℓ (F₀ - WeilDivisor.ofPoint P₀) := by
  have hIcc : Finset.Icc (ℓ + 1) ℓ = ∅ := by
    ext i; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  rw [locatorChainSpace_def, hIcc]
  simp [powerLocatorSpace_eq_biInf_of_one_le P G G' fy hℓ]

/-- Monotonicity step `C_{r + 1} ≤ C_r` in the empirical drop chain. -/
theorem locatorChainSpace_succ_le (P : ι → Place k F) (G G' : Divisor k F) (fy : F) (ℓ : ℕ)
    (F₀ : Divisor k F) (P₀ : Place k F) (r : ℕ) :
    locatorChainSpace P G G' fy ℓ F₀ P₀ (r + 1) ≤ locatorChainSpace P G G' fy ℓ F₀ P₀ r := by
  refine le_inf ?_ ?_
  · refine le_iInf₂ fun i hi ↦ inf_le_of_left_le (iInf₂_le i ?_)
    simp only [Finset.mem_Icc] at hi ⊢
    omega
  · refine le_iInf₂ fun i hi ↦ ?_
    simp only [Finset.mem_Icc] at hi
    rcases eq_or_lt_of_le hi.1 with h_eq | h_lt
    · have hi1 : i ∈ Finset.Icc 1 (r + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact inf_le_of_left_le ((iInf₂_le i hi1).trans
        (locatorStepSpace_mono (sub_le_self F₀ (WeilDivisor.ofPoint_nonneg P₀))))
    · exact inf_le_of_right_le (iInf₂_le i (Finset.mem_Icc.mpr ⟨by omega, hi.2⟩))

/-- `C₁ ≤ S(F₀) ⊓ L(F₀ - P₀)` for all `1 ≤ ℓ` (`ms.tex:890`). -/
theorem locatorChainSpace_one_le_inf_riemannRochSpace (P : ι → Place k F) (G G' : Divisor k F)
    (fy : F) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (F₀ : Divisor k F) (P₀ : Place k F) :
    locatorChainSpace P G G' fy ℓ F₀ P₀ 1 ≤
      powerLocatorSpace P G G' fy ℓ F₀ ⊓ riemannRochSpace (F₀ - WeilDivisor.ofPoint P₀) := by
  refine le_inf ?_ ?_
  · rw [← locatorChainSpace_zero P G G' fy hℓ F₀ P₀]
    exact locatorChainSpace_succ_le P G G' fy ℓ F₀ P₀ 0
  · refine inf_le_of_left_le ((iInf₂_le 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)).trans ?_)
    exact locatorStepSpace_le_riemannRochSpace P G G' fy 1 (F₀ - WeilDivisor.ofPoint P₀)

/-- General empirical `(ℓ + 1)`-drop (`ms.tex:893–897`): when all `ℓ + 1` inclusions in the
filtration chain from `S(F₀ - P₀)` to `S(F₀)` are strict, `dim S(F₀ - P₀) + (ℓ + 1) ≤ dim S(F₀)`. -/
theorem finrank_powerLocatorSpace_add_succ_le_of_strict (hF : IsFunctionField k F)
    {P : ι → Place k F} {F₀ G G' : Divisor k F} {fy : F} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (P₀ : Place k F)
    (hchain : ∀ r ∈ Finset.Icc 2 ℓ,
      locatorChainSpace P G G' fy ℓ F₀ P₀ r < locatorChainSpace P G G' fy ℓ F₀ P₀ (r - 1))
    (h1 : locatorChainSpace P G G' fy ℓ F₀ P₀ 1 <
      powerLocatorSpace P G G' fy ℓ F₀ ⊓ riemannRochSpace (F₀ - WeilDivisor.ofPoint P₀))
    (h0 : powerLocatorSpace P G G' fy ℓ F₀ ⊓ riemannRochSpace (F₀ - WeilDivisor.ofPoint P₀) <
      powerLocatorSpace P G G' fy ℓ F₀) :
    Module.finrank k (powerLocatorSpace P G G' fy ℓ (F₀ - WeilDivisor.ofPoint P₀)) + (ℓ + 1) ≤
      Module.finrank k (powerLocatorSpace P G G' fy ℓ F₀) := by
  have := finiteDimensional_powerLocatorSpace hF P G G' fy ℓ F₀
  have hCD : powerLocatorSpace P G G' fy ℓ F₀ ⊓ riemannRochSpace (F₀ - WeilDivisor.ofPoint P₀) ≤
      powerLocatorSpace P G G' fy ℓ F₀ := inf_le_left
  have hC_fin : FiniteDimensional k
      ↥(powerLocatorSpace P G G' fy ℓ F₀ ⊓ riemannRochSpace (F₀ - WeilDivisor.ofPoint P₀)) :=
    Module.Finite.of_injective (Submodule.inclusion hCD) (Submodule.inclusion_injective hCD)
  have hchain_le_S : ∀ r : ℕ, 1 ≤ r →
      locatorChainSpace P G G' fy ℓ F₀ P₀ r ≤ powerLocatorSpace P G G' fy ℓ F₀ := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      rcases eq_or_lt_of_le hr with h1r | hgt
      · have hr0 : r = 0 := by omega
        subst hr0
        exact (locatorChainSpace_one_le_inf_riemannRochSpace P G G' fy hℓ F₀ P₀).trans hCD
      · exact (locatorChainSpace_succ_le P G G' fy ℓ F₀ P₀ r).trans (ih (by omega))
  have hfin_chain : ∀ r : ℕ, 1 ≤ r → FiniteDimensional k ↥(locatorChainSpace P G G' fy ℓ F₀ P₀ r) :=
    fun r hr ↦ Module.Finite.of_injective (Submodule.inclusion (hchain_le_S r hr))
      (Submodule.inclusion_injective (hchain_le_S r hr))
  have hstep_drop : ∀ r : ℕ, 1 ≤ r → r ≤ ℓ →
      Module.finrank k (locatorChainSpace P G G' fy ℓ F₀ P₀ r) + (r - 1) ≤
        Module.finrank k (locatorChainSpace P G G' fy ℓ F₀ P₀ 1) := by
    intro r hr1 hrℓ
    induction r with
    | zero => omega
    | succ r ih =>
      rcases eq_or_lt_of_le hr1 with h1r | hgt
      · have hr0 : r = 0 := by omega
        subst hr0
        simp
      · have ih' := ih (by omega) (by omega)
        have hlt := hchain (r + 1) (Finset.mem_Icc.mpr ⟨by omega, hrℓ⟩)
        simp only [Nat.add_sub_cancel] at hlt
        have _ := hfin_chain r (by omega)
        have hf := Submodule.finrank_lt_finrank_of_lt hlt
        omega
  have _ := hfin_chain 1 le_rfl
  have hf1 := Submodule.finrank_lt_finrank_of_lt h1
  have hf0 := Submodule.finrank_lt_finrank_of_lt h0
  have hmain := hstep_drop ℓ hℓ le_rfl
  rw [locatorChainSpace_self P G G' fy hℓ F₀ P₀] at hmain
  omega

/-- Under `dim S(F₀ - P₀) + 2 ≤ dim S(F₀)` (`\label{prop:chiave2}`, `ms.tex:676, 887, 1012`),
the dimension gap decreases by at least `1`: `Δ(F₀ - P₀) + 1 ≤ Δ(F₀)`. -/
theorem locatorGap_sub_ofPoint_add_one_le (hF : IsFunctionField k F) {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F}
    (hG : ∀ i, G.coeff (P i) = 0) (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G')
    {y c e : ι → k} (hc : c ∈ goppaEvalCode hP hG) (hy : y = c + e)
    {fy : riemannRochSpace G'} (hfy : goppaEvalLinearMap hP hG' fy = y) (P₀ : Place k F)
    (hP₀ : P₀.degree = 1) {ℓ : ℕ}
    (hdrop : Module.finrank k (powerLocatorSpace P G G' fy.1 ℓ (F₀ - WeilDivisor.ofPoint P₀)) +
        2 ≤
      Module.finrank k (powerLocatorSpace P G G' fy.1 ℓ F₀)) :
    locatorGap P G G' fy.1 e ℓ (F₀ - WeilDivisor.ofPoint P₀) + 1 ≤
      locatorGap P G G' fy.1 e ℓ F₀ := by
  have := finiteDimensional_powerLocatorSpace hF P G G' fy.1 ℓ F₀
  have := finiteDimensional_powerLocatorSpace hF P G G' fy.1 ℓ (F₀ - WeilDivisor.ofPoint P₀)
  have hdim1 : (F₀ - errorDivisor P e).dim ≤
      Module.finrank k (powerLocatorSpace P G G' fy.1 ℓ F₀) := by
    rw [Divisor.dim_def]
    exact Submodule.finrank_mono
      (riemannRochSpace_sub_errorDivisor_le_powerLocatorSpace hPinj hP hG hG' hGG' hc hy hfy ℓ F₀)
  have hdim2 : (F₀ - WeilDivisor.ofPoint P₀ - errorDivisor P e).dim ≤
      Module.finrank k (powerLocatorSpace P G G' fy.1 ℓ (F₀ - WeilDivisor.ofPoint P₀)) := by
    rw [Divisor.dim_def]
    exact Submodule.finrank_mono
      (riemannRochSpace_sub_errorDivisor_le_powerLocatorSpace hPinj hP hG hG' hGG' hc hy hfy ℓ
        (F₀ - WeilDivisor.ofPoint P₀))
  have hbd := (dim_sub_ofPoint_bounds hF (F₀ - errorDivisor P e) hP₀).1
  rw [← sub_right_comm F₀ (WeilDivisor.ofPoint P₀) (errorDivisor P e)] at hbd
  rw [locatorGap_def, locatorGap_def]
  omega

/-- Under `dim S(F₀ - P₀) + (ℓ + 1) ≤ dim S(F₀)`, the gap decreases by at least `ℓ`:
`Δ(F₀ - P₀) + ℓ ≤ Δ(F₀)` (`ms.tex:896`). -/
theorem locatorGap_sub_ofPoint_add_le (hF : IsFunctionField k F) {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F}
    (hG : ∀ i, G.coeff (P i) = 0) (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G')
    {y c e : ι → k} (hc : c ∈ goppaEvalCode hP hG) (hy : y = c + e)
    {fy : riemannRochSpace G'} (hfy : goppaEvalLinearMap hP hG' fy = y) (P₀ : Place k F)
    (hP₀ : P₀.degree = 1) {ℓ : ℕ}
    (hdrop : Module.finrank k (powerLocatorSpace P G G' fy.1 ℓ (F₀ - WeilDivisor.ofPoint P₀)) +
        (ℓ + 1) ≤
      Module.finrank k (powerLocatorSpace P G G' fy.1 ℓ F₀)) :
    locatorGap P G G' fy.1 e ℓ (F₀ - WeilDivisor.ofPoint P₀) + ℓ ≤
      locatorGap P G G' fy.1 e ℓ F₀ := by
  have := finiteDimensional_powerLocatorSpace hF P G G' fy.1 ℓ F₀
  have := finiteDimensional_powerLocatorSpace hF P G G' fy.1 ℓ (F₀ - WeilDivisor.ofPoint P₀)
  have hdim1 : (F₀ - errorDivisor P e).dim ≤
      Module.finrank k (powerLocatorSpace P G G' fy.1 ℓ F₀) := by
    rw [Divisor.dim_def]
    exact Submodule.finrank_mono
      (riemannRochSpace_sub_errorDivisor_le_powerLocatorSpace hPinj hP hG hG' hGG' hc hy hfy ℓ F₀)
  have hdim2 : (F₀ - WeilDivisor.ofPoint P₀ - errorDivisor P e).dim ≤
      Module.finrank k (powerLocatorSpace P G G' fy.1 ℓ (F₀ - WeilDivisor.ofPoint P₀)) := by
    rw [Divisor.dim_def]
    exact Submodule.finrank_mono
      (riemannRochSpace_sub_errorDivisor_le_powerLocatorSpace hPinj hP hG hG' hGG' hc hy hfy ℓ
        (F₀ - WeilDivisor.ofPoint P₀))
  have hbd := (dim_sub_ofPoint_bounds hF (F₀ - errorDivisor P e) hP₀).1
  rw [← sub_right_comm F₀ (WeilDivisor.ofPoint P₀) (errorDivisor P e)] at hbd
  rw [locatorGap_def, locatorGap_def]
  omega

omit [Fintype ι] in
private lemma degree_list_sum_ofPoint (P : ι → Place k F) (hP : ∀ i, (P i).degree = 1)
    (s : List ι) :
    Divisor.degree (s.map fun i ↦ WeilDivisor.ofPoint (P i)).sum = s.length := by
  induction s with
  | nil => simp
  | cons i s ih =>
    simp only [List.map_cons, List.sum_cons, map_add, ih, List.length_cons, Nat.cast_succ]
    rw [Divisor.degree_ofPoint, hP]
    ring

/-- **Theorem `\label{thm:dec_rad}` (a) for general `1 ≤ ℓ`** (`ms.tex:901–915`): under
`deg F₀ = t + 2g`, `t ≤ d^* - 3g - 1`, `Δ₀ ≤ ℓ * g`, and the empirical `(ℓ + 1)`-drop property,
the adaptation terminates in `m ≤ g` steps with `S(F_m) = L(F_m - D_e)` and `L(F_m - D_e) ≠ ⊥`,
recovering `fe` and `fc`. -/
theorem powerDecodingGeneral_termination_of_empirical_drop [DecidableEq k]
    (hF : IsFunctionField k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G') {fc : riemannRochSpace G}
    {fe : riemannRochSpace G'} {y c e : ι → k} (hfc : goppaEvalLinearMap hP hG fc = c)
    (hfe : goppaEvalLinearMap hP hG' fe = e) (hy : y = c + e) {fy : riemannRochSpace G'}
    (hfy_eq : fy.1 = fc.1 + fe.1) {ℓ t : ℕ} (he : hammingNorm e = t)
    (hF₀deg : F₀.degree = (t : ℤ) + 2 * (genus k F : ℤ))
    (ht : (t : ℤ) ≤ designedDistance P G - 3 * (genus k F : ℤ) - 1)
    (hgap : locatorGap P G G' fy.1 e ℓ F₀ ≤ ℓ * genus k F)
    (hemp : ∀ F' : Divisor k F,
      (∃ s : List ι, s.length < genus k F ∧
        F' = F₀ - (s.map fun i ↦ WeilDivisor.ofPoint (P i)).sum) →
      powerLocatorSpace P G G' fy.1 ℓ F' ≠ riemannRochSpace (F' - errorDivisor P e) →
      ∃ i : ι,
        Module.finrank k (powerLocatorSpace P G G' fy.1 ℓ (F' - WeilDivisor.ofPoint (P i))) +
            (ℓ + 1) ≤
          Module.finrank k (powerLocatorSpace P G G' fy.1 ℓ F')) :
    ∃ (s : List ι), s.length ≤ genus k F ∧
      let Fm := F₀ - (s.map fun i ↦ WeilDivisor.ofPoint (P i)).sum
      powerLocatorSpace P G G' fy.1 ℓ Fm = riemannRochSpace (Fm - errorDivisor P e) ∧
      riemannRochSpace (Fm - errorDivisor P e) ≠ ⊥ ∧
      ∃ (Z : Submodule k F) (hZ : IsAmbientSplitting P Fm G G' 1 Z) (Λ : F),
        Λ ∈ powerLocatorSpace P G G' fy.1 ℓ Fm ∧ Λ ≠ 0 ∧
        (∃ hprod : Λ * fy.1 ∈ riemannRochSpace (Fm + 1 • G'),
          (projErrorSummand hZ ⟨Λ * fy.1, hprod⟩ : F) / Λ = fe.1) ∧
        goppaEvalLinearMap hP hG' (fy - fe) = c := by
  classical
  have hc : c ∈ goppaEvalCode hP hG := mem_goppaEvalCode_iff.mpr ⟨fc, hfc⟩
  have hfy : goppaEvalLinearMap hP hG' fy = y := by
    ext i
    rw [goppaEvalLinearMap_apply]
    have hfy_val : (⟨fy.1, mem_integers_of_mem_riemannRochSpace (hG' i) fy.2⟩ : (P i).integers) =
        ⟨fc.1, mem_integers_of_mem_riemannRochSpace (hG i) fc.2⟩ +
          ⟨fe.1, mem_integers_of_mem_riemannRochSpace (hG' i) fe.2⟩ := Subtype.ext hfy_eq
    rw [hfy_val, map_add, ← goppaEvalLinearMap_apply hP hG fc i,
      ← goppaEvalLinearMap_apply hP hG' fe i, hfc, hfe, hy, Pi.add_apply]
  have hstep : ∀ m : ℕ, m ≤ genus k F →
      ∃ s : List ι, s.length ≤ m ∧
        let Fm := F₀ - (s.map fun i ↦ WeilDivisor.ofPoint (P i)).sum
        (powerLocatorSpace P G G' fy.1 ℓ Fm = riemannRochSpace (Fm - errorDivisor P e) ∨
          (s.length = m ∧
            locatorGap P G G' fy.1 e ℓ Fm + ℓ * m ≤ locatorGap P G G' fy.1 e ℓ F₀)) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨[], rfl.le, Or.inr ⟨rfl, by simp⟩⟩
    | succ m ih =>
      intro hm1
      obtain ⟨s, hslen, ih_prop⟩ := ih (Nat.le_of_succ_le hm1)
      rcases ih_prop with heq | ⟨rfl, hgap_m⟩
      · exact ⟨s, hslen.trans (Nat.le_succ m), Or.inl heq⟩
      · by_cases heq : powerLocatorSpace P G G' fy.1 ℓ
            (F₀ - (s.map fun i ↦ WeilDivisor.ofPoint (P i)).sum) =
            riemannRochSpace
              (F₀ - (s.map fun i ↦ WeilDivisor.ofPoint (P i)).sum - errorDivisor P e)
        · exact ⟨s, Nat.le_succ _, Or.inl heq⟩
        · obtain ⟨i, hdrop⟩ := hemp _ ⟨s, by omega, rfl⟩ heq
          refine ⟨i :: s, le_rfl, Or.inr ⟨by simp, ?_⟩⟩
          have hsub_eq : F₀ - ((i :: s).map fun j ↦ WeilDivisor.ofPoint (P j)).sum =
              (F₀ - (s.map fun j ↦ WeilDivisor.ofPoint (P j)).sum) - WeilDivisor.ofPoint (P i) := by
            simp only [List.map_cons, List.sum_cons]; abel
          rw [hsub_eq]
          have hgap1 := locatorGap_sub_ofPoint_add_le hF hPinj hP hG hG' hGG' hc hy hfy
            (P i) (hP i) hdrop
          rw [Nat.mul_succ]
          omega
  obtain ⟨s, hslen, hfin⟩ := hstep (genus k F) le_rfl
  let Fm := F₀ - (s.map fun i ↦ WeilDivisor.ofPoint (P i)).sum
  have hS_eq : powerLocatorSpace P G G' fy.1 ℓ Fm = riemannRochSpace (Fm - errorDivisor P e) := by
    rcases hfin with heq | ⟨hslen_eq, hgap_g⟩
    · exact heq
    · have hgap0 : locatorGap P G G' fy.1 e ℓ Fm = 0 := by
        dsimp only [Fm] at *
        omega
      exact (locatorGap_eq_zero_iff hF (riemannRochSpace_sub_errorDivisor_le_powerLocatorSpace
        hPinj hP hG hG' hGG' hc hy hfy ℓ Fm)).mp hgap0
  have hsum_deg := degree_list_sum_ofPoint P hP s
  have hdim_pos : 1 ≤ (Fm - errorDivisor P e).dim := by
    have hrr := degree_sub_genus_add_one_le_dim hF (Fm - errorDivisor P e)
    rw [map_sub, map_sub, hF₀deg, hsum_deg, degree_errorDivisor hP, he] at hrr
    omega
  have hbot : riemannRochSpace (Fm - errorDivisor P e) ≠ ⊥ :=
    (Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF _).mp hdim_pos
  have hsum_nn : 0 ≤ (s.map fun i ↦ WeilDivisor.ofPoint (P i)).sum :=
    List.sum_nonneg fun x hx ↦ by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      exact WeilDivisor.ofPoint_nonneg (P j)
  have hdeg_Fm : (Fm + 1 • G).degree < Fintype.card ι := by
    have hle_deg : Fm.degree ≤ F₀.degree := Divisor.degree_le_of_le (sub_le_self F₀ hsum_nn)
    rw [one_nsmul, map_add]
    rw [designedDistance_def] at ht
    omega
  obtain ⟨Z, hZ⟩ := exists_ambientSplitting hF hPinj hP hG hG' hGG' hdeg_Fm
  obtain ⟨Λ, hΛmem, hΛ0⟩ := (Submodule.ne_bot_iff _).mp hbot
  obtain ⟨hrec, hfc_eq⟩ := recoverErrorSection_of_mem_sub_errorDivisor hPinj hP hG hG' hfc hfe
    hfy_eq hZ hΛmem hΛ0
  exact ⟨s, hslen, hS_eq, hbot, Z, hZ, Λ, hS_eq ▸ hΛmem, hΛ0, ⟨_, hrec⟩, hfc_eq⟩

private lemma two_mul_sum_Icc_eq (ℓ : ℕ) :
    2 * ∑ m ∈ Finset.Icc 1 ℓ, (m : ℤ) = (ℓ : ℤ) * ((ℓ : ℤ) + 1) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have hIcc : Finset.Icc 1 (ℓ + 1) = insert (ℓ + 1) (Finset.Icc 1 ℓ) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : ℓ + 1 ∉ Finset.Icc 1 ℓ := by simp
    rw [hIcc, Finset.sum_insert hnot, mul_add, ih, Nat.cast_succ]
    ring

/-- **Theorem `\label{thm:dec_rad}` (b) for general `1 ≤ ℓ`** (`ms.tex:901–915`): when
`deg F₀ = t + 2g`, `deg(F₀ + ℓG) < n`, `g - 1 ≤ deg G`, `(ℓ ≤ 2 ∨ 0 ≤ deg G)`, `ℓ(W + D - G') = 0`,
and `Δ₀ ≤ ℓg`, we have `2 * (ℓ + 1) * t ≤ 2 * ℓ * n - ℓ * (ℓ + 1) * deg G - 2 * ℓ`. -/
theorem powerDecodingGeneral_decoding_radius_bound [DecidableEq k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {W F₀ G G' : Divisor k F}
    (hW : W.IsRiemannRochDivisor (genus k F)) (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G')
    (hdimG' : (W + goppaEvalDivisor P - G').dim = 0) {fy : riemannRochSpace G'}
    {e : ι → k} {ℓ t : ℕ} (hℓ : 1 ≤ ℓ) (he : hammingNorm e = t)
    (hF₀deg : F₀.degree = (t : ℤ) + 2 * (genus k F : ℤ))
    (hdegℓ : (F₀ + ℓ • G).degree < Fintype.card ι) (hGdeg : (genus k F : ℤ) - 1 ≤ G.degree)
    (hℓG : ℓ ≤ 2 ∨ 0 ≤ G.degree) (hgap : locatorGap P G G' fy.1 e ℓ F₀ ≤ ℓ * genus k F) :
    2 * ((ℓ : ℤ) + 1) * (t : ℤ) ≤
      2 * (ℓ : ℤ) * (Fintype.card ι : ℤ) - (ℓ : ℤ) * ((ℓ : ℤ) + 1) * G.degree - 2 * (ℓ : ℤ) := by
  classical
  by_cases ht0 : t = 0
  · rw [ht0, Nat.cast_zero] at hF₀deg ⊢
    rw [mul_zero]
    rw [map_add, map_nsmul, nsmul_eq_mul, hF₀deg, zero_add] at hdegℓ
    have hgnn : (0 : ℤ) ≤ genus k F := Nat.cast_nonneg _
    have hn0 : (0 : ℤ) ≤ Fintype.card ι := Nat.cast_nonneg _
    rcases hℓG with hℓ2 | hGnn
    · have : ℓ = 1 ∨ ℓ = 2 := by omega
      rcases this with rfl | rfl
      · omega
      · by_cases hG0 : 0 ≤ G.degree
        · omega
        · have hg0 : genus k F = 0 := by omega
          rw [hg0] at hGdeg hdegℓ
          omega
    · have h1 : (ℓ : ℤ) * G.degree + 1 ≤ (Fintype.card ι : ℤ) := by omega
      have h2 : 2 * (ℓ : ℤ) * ((ℓ : ℤ) * G.degree + 1) ≤ 2 * (ℓ : ℤ) * (Fintype.card ι : ℤ) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : 0 ≤ (ℓ : ℤ) * ((ℓ : ℤ) - 1) * G.degree :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by omega)) hGnn
      linarith [show 2 * (ℓ : ℤ) * ((ℓ : ℤ) * G.degree + 1) -
          (ℓ : ℤ) * ((ℓ : ℤ) + 1) * G.degree - 2 * (ℓ : ℤ) =
          (ℓ : ℤ) * ((ℓ : ℤ) - 1) * G.degree by ring]
  · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
    have htn : t ≤ Fintype.card ι := by
      rw [← he, ← support_card_eq_hammingNorm]
      exact Finset.card_filter_le Finset.univ _
    have hn1 : 1 ≤ Fintype.card ι := by omega
    have hdeg_m : ∀ m ∈ Finset.Icc 1 ℓ, (F₀ + m • G).degree < Fintype.card ι := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      rcases hℓG with hℓ2 | hGnn
      · have hcases : (m = 1 ∧ ℓ = 1) ∨ (m = 1 ∧ ℓ = 2) ∨ (m = 2 ∧ ℓ = 2) := by omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hdegℓ
        · rw [map_add, map_nsmul, nsmul_eq_mul] at hdegℓ ⊢
          by_cases hG0 : 0 ≤ G.degree
          · omega
          · have hg0 : genus k F = 0 := by omega
            rw [hF₀deg, hg0] at hdegℓ ⊢
            omega
        · exact hdegℓ
      · exact deg_add_nsmul_lt_of_le hGnn hm.2 hdegℓ
    have hexZ : ∀ m ∈ Finset.Icc 1 ℓ, ∃ Z : Submodule k F, IsAmbientSplitting P F₀ G G' m Z :=
      fun m hm ↦ exists_ambientSplitting hF hPinj hP hG hG' hGG' (hdeg_m m hm)
    let Z : ℕ → Submodule k F := fun m ↦
      if hm : m ∈ Finset.Icc 1 ℓ then Classical.choose (hexZ m hm) else ⊥
    have hZ : ∀ m ∈ Finset.Icc 1 ℓ, IsAmbientSplitting P F₀ G G' m (Z m) := fun m hm ↦ by
      dsimp only [Z]
      split_ifs
      exact Classical.choose_spec (hexZ m hm)
    have hmain := finrank_le_finrank_powerLocatorSpace_add_sum hF fy.2 hZ
    have hdimZm : ∀ m ∈ Finset.Icc 1 ℓ,
        (Module.finrank k (Z m) : ℤ) =
          (Fintype.card ι : ℤ) - (t : ℤ) - (genus k F : ℤ) - 1 - (m : ℤ) * G.degree := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmG : m ≤ 2 ∨ 0 ≤ G.degree := hℓG.imp (fun h ↦ (Finset.mem_Icc.mp hm).2.trans h) id
      have hdim := (hZ m hm).finrank_eq_of_bounds hF hex hPinj hP hW hG' hdimG' ht1 hn1
        (by omega) hGdeg hm1 hmG
      rw [hdim, map_sub, map_sub, map_nsmul, nsmul_eq_mul, degree_goppaEvalDivisor hP, hF₀deg]
      ring
    have hsum_eq :
        ∑ m ∈ Finset.Icc 1 ℓ, (Module.finrank k (Z m) : ℤ) =
          (ℓ : ℤ) * ((Fintype.card ι : ℤ) - (t : ℤ) - (genus k F : ℤ) - 1) -
            (∑ m ∈ Finset.Icc 1 ℓ, (m : ℤ)) * G.degree := by
      calc
        ∑ m ∈ Finset.Icc 1 ℓ, (Module.finrank k (Z m) : ℤ)
            = ∑ m ∈ Finset.Icc 1 ℓ,
                (((Fintype.card ι : ℤ) - (t : ℤ) - (genus k F : ℤ) - 1) - (m : ℤ) * G.degree) :=
              Finset.sum_congr rfl fun m hm ↦ hdimZm m hm
        _ = (∑ _ ∈ Finset.Icc 1 ℓ, ((Fintype.card ι : ℤ) - (t : ℤ) - (genus k F : ℤ) - 1)) -
              ∑ m ∈ Finset.Icc 1 ℓ, (m : ℤ) * G.degree := Finset.sum_sub_distrib _ _
        _ = (ℓ : ℤ) * ((Fintype.card ι : ℤ) - (t : ℤ) - (genus k F : ℤ) - 1) -
              (∑ m ∈ Finset.Icc 1 ℓ, (m : ℤ)) * G.degree := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
              ← Finset.sum_mul]
    have hF₀_rr : (F₀.dim : ℤ) = (t : ℤ) + (genus k F : ℤ) + 1 := by
      have hrr := dim_eq_degree_sub_genus_add_one hF hex (G := F₀) (by omega)
      omega
    have hF₀e_rr : ((F₀ - errorDivisor P e).dim : ℤ) = (genus k F : ℤ) + 1 := by
      have hdeg_e : (errorDivisor P e).degree = t := by rw [degree_errorDivisor hP, he]
      have hrr := dim_eq_degree_sub_genus_add_one hF hex (G := F₀ - errorDivisor P e)
        (by rw [map_sub, hF₀deg, hdeg_e]; omega)
      rw [map_sub, hF₀deg, hdeg_e] at hrr
      omega
    have hS_le : (Module.finrank k (powerLocatorSpace P G G' fy.1 ℓ F₀) : ℤ) ≤
        ((F₀ - errorDivisor P e).dim : ℤ) + (ℓ : ℤ) * (genus k F : ℤ) := by
      rw [locatorGap_def] at hgap
      have : (ℓ * genus k F : ℕ) = (ℓ : ℤ) * (genus k F : ℤ) := by push_cast; rfl
      omega
    have hmain_z : (F₀.dim : ℤ) ≤
        (Module.finrank k (powerLocatorSpace P G G' fy.1 ℓ F₀) : ℤ) +
          ∑ m ∈ Finset.Icc 1 ℓ, (Module.finrank k (Z m) : ℤ) := by
      exact_mod_cast hmain
    have h2sum := two_mul_sum_Icc_eq ℓ
    rw [hF₀_rr, hsum_eq] at hmain_z
    nlinarith [hF₀e_rr, hS_le, hmain_z, h2sum]

/-- Positive-genus specialization of `powerDecodingGeneral_decoding_radius_bound`: when
`1 ≤ genus k F`, `g - 1 ≤ deg G` automatically yields `0 ≤ deg G`. -/
theorem powerDecodingGeneral_decoding_radius_bound_of_pos_genus [DecidableEq k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {W F₀ G G' : Divisor k F}
    (hW : W.IsRiemannRochDivisor (genus k F)) (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G')
    (hdimG' : (W + goppaEvalDivisor P - G').dim = 0) {fy : riemannRochSpace G'}
    {e : ι → k} {ℓ t : ℕ} (hℓ : 1 ≤ ℓ) (hg : 1 ≤ genus k F) (he : hammingNorm e = t)
    (hF₀deg : F₀.degree = (t : ℤ) + 2 * (genus k F : ℤ))
    (hdegℓ : (F₀ + ℓ • G).degree < Fintype.card ι) (hGdeg : (genus k F : ℤ) - 1 ≤ G.degree)
    (hgap : locatorGap P G G' fy.1 e ℓ F₀ ≤ ℓ * genus k F) :
    2 * ((ℓ : ℤ) + 1) * (t : ℤ) ≤
      2 * (ℓ : ℤ) * (Fintype.card ι : ℤ) - (ℓ : ℤ) * ((ℓ : ℤ) + 1) * G.degree - 2 * (ℓ : ℤ) :=
  powerDecodingGeneral_decoding_radius_bound hF hex hPinj hP hW hG hG' hGG' hdimG' hℓ he hF₀deg
    hdegℓ hGdeg (Or.inr (by omega)) hgap

/-- Contrapositive of `powerDecodingGeneral_decoding_radius_bound`
(`ms.tex:908–915, 1010–1011`): when `t` exceeds
`(2ℓn - ℓ(ℓ + 1) deg G - 2ℓ) / (2(ℓ + 1))`, the initial gap `Δ₀` satisfies `Δ₀ > ℓg`. -/
theorem locatorGap_gt_of_decoding_radius_lt [DecidableEq k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {W F₀ G G' : Divisor k F}
    (hW : W.IsRiemannRochDivisor (genus k F)) (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G')
    (hdimG' : (W + goppaEvalDivisor P - G').dim = 0) {fy : riemannRochSpace G'}
    {e : ι → k} {ℓ t : ℕ} (hℓ : 1 ≤ ℓ) (he : hammingNorm e = t)
    (hF₀deg : F₀.degree = (t : ℤ) + 2 * (genus k F : ℤ))
    (hdegℓ : (F₀ + ℓ • G).degree < Fintype.card ι) (hGdeg : (genus k F : ℤ) - 1 ≤ G.degree)
    (hℓG : ℓ ≤ 2 ∨ 0 ≤ G.degree)
    (hexceed : 2 * (ℓ : ℤ) * (Fintype.card ι : ℤ) - (ℓ : ℤ) * ((ℓ : ℤ) + 1) * G.degree -
      2 * (ℓ : ℤ) < 2 * ((ℓ : ℤ) + 1) * (t : ℤ)) :
    ℓ * genus k F < locatorGap P G G' fy.1 e ℓ F₀ := by
  by_contra hle
  push Not at hle
  have hrad := powerDecodingGeneral_decoding_radius_bound hF hex hPinj hP hW hG hG' hGG' hdimG' hℓ
    he hF₀deg hdegℓ hGdeg hℓG hle
  omega

/-- **Combined Theorem `thm:dec_rad` (`ms.tex:901–915`)**: for arbitrary `1 ≤ ℓ` and
`deg F₀ = t + 2g`:
1. If `t ≤ d^* - 3g - 1`, `Δ₀ ≤ ℓg`, and `S(F)` verifies the empirical `(ℓ + 1)`-drop property,
   the algorithm terminates in `≤ g` steps with `S(F_m) = L(F_m - D_e) ≠ ⊥` and recovers `fe, fc`.
2. Under `deg(F₀ + ℓG) < n`, `g - 1 ≤ deg G`, `(ℓ ≤ 2 ∨ 0 ≤ deg G)`, and `(W + D - G').dim = 0`,
   `Δ₀ ≤ ℓg` entails `2(ℓ + 1)t ≤ 2ℓn - ℓ(ℓ + 1) deg G - 2ℓ` (equivalently, exceeding the
   decoding radius entails `Δ₀ > ℓg`). -/
theorem powerDecodingGeneral_theorem [DecidableEq k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {W F₀ G G' : Divisor k F}
    (hW : W.IsRiemannRochDivisor (genus k F)) (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G')
    (hdimG' : (W + goppaEvalDivisor P - G').dim = 0) {fc : riemannRochSpace G}
    {fe : riemannRochSpace G'} {y c e : ι → k} (hfc : goppaEvalLinearMap hP hG fc = c)
    (hfe : goppaEvalLinearMap hP hG' fe = e) (hy : y = c + e) {fy : riemannRochSpace G'}
    (hfy_eq : fy.1 = fc.1 + fe.1) {ℓ t : ℕ} (hℓ : 1 ≤ ℓ) (he : hammingNorm e = t)
    (hF₀deg : F₀.degree = (t : ℤ) + 2 * (genus k F : ℤ))
    (hGdeg : (genus k F : ℤ) - 1 ≤ G.degree) :
    ((t : ℤ) ≤ designedDistance P G - 3 * (genus k F : ℤ) - 1 →
      locatorGap P G G' fy.1 e ℓ F₀ ≤ ℓ * genus k F →
      (∀ F' : Divisor k F,
        (∃ s : List ι, s.length < genus k F ∧
          F' = F₀ - (s.map fun i ↦ WeilDivisor.ofPoint (P i)).sum) →
        powerLocatorSpace P G G' fy.1 ℓ F' ≠ riemannRochSpace (F' - errorDivisor P e) →
        ∃ i : ι,
          Module.finrank k (powerLocatorSpace P G G' fy.1 ℓ (F' - WeilDivisor.ofPoint (P i))) +
              (ℓ + 1) ≤
            Module.finrank k (powerLocatorSpace P G G' fy.1 ℓ F')) →
      ∃ (s : List ι), s.length ≤ genus k F ∧
        let Fm := F₀ - (s.map fun i ↦ WeilDivisor.ofPoint (P i)).sum
        powerLocatorSpace P G G' fy.1 ℓ Fm = riemannRochSpace (Fm - errorDivisor P e) ∧
        riemannRochSpace (Fm - errorDivisor P e) ≠ ⊥ ∧
        ∃ (Z : Submodule k F) (hZ : IsAmbientSplitting P Fm G G' 1 Z) (Λ : F),
          Λ ∈ powerLocatorSpace P G G' fy.1 ℓ Fm ∧ Λ ≠ 0 ∧
          (∃ hprod : Λ * fy.1 ∈ riemannRochSpace (Fm + 1 • G'),
            (projErrorSummand hZ ⟨Λ * fy.1, hprod⟩ : F) / Λ = fe.1) ∧
          goppaEvalLinearMap hP hG' (fy - fe) = c) ∧
    ((F₀ + ℓ • G).degree < Fintype.card ι → (ℓ ≤ 2 ∨ 0 ≤ G.degree) →
      (locatorGap P G G' fy.1 e ℓ F₀ ≤ ℓ * genus k F →
        2 * ((ℓ : ℤ) + 1) * (t : ℤ) ≤
          2 * (ℓ : ℤ) * (Fintype.card ι : ℤ) - (ℓ : ℤ) * ((ℓ : ℤ) + 1) * G.degree -
            2 * (ℓ : ℤ)) ∧
      (2 * (ℓ : ℤ) * (Fintype.card ι : ℤ) - (ℓ : ℤ) * ((ℓ : ℤ) + 1) * G.degree - 2 * (ℓ : ℤ) <
          2 * ((ℓ : ℤ) + 1) * (t : ℤ) →
        ℓ * genus k F < locatorGap P G G' fy.1 e ℓ F₀)) := by
  refine ⟨fun ht hgap hemp ↦ powerDecodingGeneral_termination_of_empirical_drop hF hPinj hP hG hG'
      hGG' hfc hfe hy hfy_eq he hF₀deg ht hgap hemp,
    fun hdegℓ hℓG ↦ ⟨fun hgap ↦ powerDecodingGeneral_decoding_radius_bound hF hex hPinj hP hW hG hG'
        hGG' hdimG' hℓ he hF₀deg hdegℓ hGdeg hℓG hgap,
      fun hexceed ↦ locatorGap_gt_of_decoding_radius_lt hF hex hPinj hP hW hG hG' hGG' hdimG' hℓ
        he hF₀deg hdegℓ hGdeg hℓG hexceed⟩⟩

end EmpiricalDropAndRadius

/-! ### Part 3: Section 5.1 Parameter Regime and the `(*)` Sum-Space Case -/

section ParameterRegime

/-- Section 5.1 `(ii) ↔ (ii')` (`ms.tex:922, 928, 932`): when
`2 * (ℓ + 1) * t = 2 * ℓ * n - ℓ * (ℓ + 1) * dG - 2 * ℓ`, the degree condition
`(t + 2g) + ℓ * dG < n` holds over `ℤ` if and only if `2n - ℓ(ℓ + 1) dG - 4g(ℓ + 1) ≥ 0`. -/
theorem powerDecoding_param_ii_iff {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n g dG t : ℤ)
    (ht : 2 * ((ℓ : ℤ) + 1) * t = 2 * (ℓ : ℤ) * n - (ℓ : ℤ) * ((ℓ : ℤ) + 1) * dG - 2 * (ℓ : ℤ)) :
    (t + 2 * g) + (ℓ : ℤ) * dG < n ↔
      2 * n - (ℓ : ℤ) * ((ℓ : ℤ) + 1) * dG - 4 * g * ((ℓ : ℤ) + 1) ≥ 0 := by
  have hℓz : (1 : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast hℓ
  have hid :
      2 * ((ℓ : ℤ) + 1) * (n - ((t + 2 * g) + (ℓ : ℤ) * dG)) =
        (2 * n - (ℓ : ℤ) * ((ℓ : ℤ) + 1) * dG - 4 * g * ((ℓ : ℤ) + 1)) + 2 * (ℓ : ℤ) := by
    calc
      2 * ((ℓ : ℤ) + 1) * (n - ((t + 2 * g) + (ℓ : ℤ) * dG))
          = 2 * ((ℓ : ℤ) + 1) * n - 2 * ((ℓ : ℤ) + 1) * t -
              4 * g * ((ℓ : ℤ) + 1) - 2 * (ℓ : ℤ) * ((ℓ : ℤ) + 1) * dG := by ring
      _ = 2 * ((ℓ : ℤ) + 1) * n -
              (2 * (ℓ : ℤ) * n - (ℓ : ℤ) * ((ℓ : ℤ) + 1) * dG - 2 * (ℓ : ℤ)) -
              4 * g * ((ℓ : ℤ) + 1) - 2 * (ℓ : ℤ) * ((ℓ : ℤ) + 1) * dG := by rw [ht]
      _ = (2 * n - (ℓ : ℤ) * ((ℓ : ℤ) + 1) * dG - 4 * g * ((ℓ : ℤ) + 1)) + 2 * (ℓ : ℤ) := by
          ring
  refine ⟨fun hlt ↦ ?_, fun hge ↦ ?_⟩
  · have h1 : 1 ≤ n - ((t + 2 * g) + (ℓ : ℤ) * dG) := by omega
    have hmul : 2 * ((ℓ : ℤ) + 1) ≤
        2 * ((ℓ : ℤ) + 1) * (n - ((t + 2 * g) + (ℓ : ℤ) * dG)) := by nlinarith
    linarith
  · have hpos : 0 < 2 * ((ℓ : ℤ) + 1) * (n - ((t + 2 * g) + (ℓ : ℤ) * dG)) := by linarith
    have hdiff : 0 < n - ((t + 2 * g) + (ℓ : ℤ) * dG) := by nlinarith
    omega

/-- Section 5.1 `(iii) ↔ (iii')` (`ms.tex:923, 928, 933`): when
`2 * (ℓ + 1) * t = 2 * ℓ * n - ℓ * (ℓ + 1) * dG - 2 * ℓ`, `t + 2g ≤ (n - dG) - g - 1` holds over
`ℤ` if and only if `2n + (ℓ - 2)(ℓ + 1) dG - 6gℓ - 6g - 2 ≥ 0`. -/
theorem powerDecoding_param_iii_iff {ℓ : ℕ} (n g dG t : ℤ)
    (ht : 2 * ((ℓ : ℤ) + 1) * t = 2 * (ℓ : ℤ) * n - (ℓ : ℤ) * ((ℓ : ℤ) + 1) * dG - 2 * (ℓ : ℤ)) :
    t + 2 * g ≤ (n - dG) - g - 1 ↔
      2 * n + ((ℓ : ℤ) - 2) * ((ℓ : ℤ) + 1) * dG - 6 * g * (ℓ : ℤ) - 6 * g - 2 ≥ 0 := by
  have hid :
      2 * ((ℓ : ℤ) + 1) * ((n - dG) - g - 1 - (t + 2 * g)) =
        2 * n + ((ℓ : ℤ) - 2) * ((ℓ : ℤ) + 1) * dG - 6 * g * (ℓ : ℤ) - 6 * g - 2 := by
    calc
      2 * ((ℓ : ℤ) + 1) * ((n - dG) - g - 1 - (t + 2 * g))
          = 2 * ((ℓ : ℤ) + 1) * (n - dG - 3 * g - 1) - 2 * ((ℓ : ℤ) + 1) * t := by ring
      _ = 2 * ((ℓ : ℤ) + 1) * (n - dG - 3 * g - 1) -
            (2 * (ℓ : ℤ) * n - (ℓ : ℤ) * ((ℓ : ℤ) + 1) * dG - 2 * (ℓ : ℤ)) := by rw [ht]
      _ = 2 * n + ((ℓ : ℤ) - 2) * ((ℓ : ℤ) + 1) * dG - 6 * g * (ℓ : ℤ) - 6 * g - 2 := by ring
  have hℓpos : (0 : ℤ) < 2 * ((ℓ : ℤ) + 1) := by positivity
  refine ⟨fun hle ↦ ?_, fun hge ↦ ?_⟩
  · have hmul : 0 ≤ 2 * ((ℓ : ℤ) + 1) * ((n - dG) - g - 1 - (t + 2 * g)) :=
      mul_nonneg hℓpos.le (by omega)
    linarith
  · have hmul : 0 ≤ 2 * ((ℓ : ℤ) + 1) * ((n - dG) - g - 1 - (t + 2 * g)) := by linarith
    have hdiff : 0 ≤ (n - dG) - g - 1 - (t + 2 * g) := by nlinarith
    omega

/-- Section 5.1 `(iv)` and unit-margin `(iv')` (`ms.tex:924, 934`): strict radius improvement
`dec_rad(ℓ - 1) < dec_rad(ℓ)` is `2n - ℓ(ℓ + 1) dG - 2 > 0`, while the paper's `(iv')`
`2n - ℓ(ℓ + 1) dG - 2(ℓ^2 + ℓ + 1) ≥ 0` is exact unit-margin improvement
`dec_rad(ℓ - 1) + 1 ≤ dec_rad(ℓ)`. -/
theorem powerDecoding_param_iv_iff (ℓ : ℕ) (n dG : ℤ) :
    ((2 * ((ℓ : ℤ) - 1) * n - (ℓ : ℤ) * ((ℓ : ℤ) - 1) * dG - 2 * ((ℓ : ℤ) - 1)) *
          ((ℓ : ℤ) + 1) <
        (2 * (ℓ : ℤ) * n - (ℓ : ℤ) * ((ℓ : ℤ) + 1) * dG - 2 * (ℓ : ℤ)) * (ℓ : ℤ) ↔
      2 * n - (ℓ : ℤ) * ((ℓ : ℤ) + 1) * dG - 2 > 0) ∧
    ((2 * ((ℓ : ℤ) - 1) * n - (ℓ : ℤ) * ((ℓ : ℤ) - 1) * dG - 2 * ((ℓ : ℤ) - 1)) *
          ((ℓ : ℤ) + 1) + 2 * (ℓ : ℤ) * ((ℓ : ℤ) + 1) ≤
        (2 * (ℓ : ℤ) * n - (ℓ : ℤ) * ((ℓ : ℤ) + 1) * dG - 2 * (ℓ : ℤ)) * (ℓ : ℤ) ↔
      2 * n - (ℓ : ℤ) * ((ℓ : ℤ) + 1) * dG - 2 * ((ℓ : ℤ) ^ 2 + (ℓ : ℤ) + 1) ≥ 0) := by
  have h1 :
      (2 * (ℓ : ℤ) * n - (ℓ : ℤ) * ((ℓ : ℤ) + 1) * dG - 2 * (ℓ : ℤ)) * (ℓ : ℤ) -
        (2 * ((ℓ : ℤ) - 1) * n - (ℓ : ℤ) * ((ℓ : ℤ) - 1) * dG - 2 * ((ℓ : ℤ) - 1)) *
          ((ℓ : ℤ) + 1) =
        2 * n - (ℓ : ℤ) * ((ℓ : ℤ) + 1) * dG - 2 := by ring
  constructor <;> constructor <;> intro h <;> linarith

/-- Section 5.1 implication `(ii') → (iv')` when `ℓ < 2 * g` (`ms.tex:936`). -/
theorem powerDecoding_param_ii_implies_iv {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n g dG : ℤ) (hℓg : (ℓ : ℤ) < 2 * g)
    (hii : 2 * n - (ℓ : ℤ) * ((ℓ : ℤ) + 1) * dG - 4 * g * ((ℓ : ℤ) + 1) ≥ 0) :
    2 * n - (ℓ : ℤ) * ((ℓ : ℤ) + 1) * dG - 2 * ((ℓ : ℤ) ^ 2 + (ℓ : ℤ) + 1) ≥ 0 := by
  have hℓz : (1 : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast hℓ
  have h2g : (ℓ : ℤ) + 1 ≤ 2 * g := by omega
  nlinarith

/-- Sharp repair of Section 5.1 `(ii') → (iii')` (`ms.tex:936`): `(ii')` implies `(iii')` whenever
`2 * (ℓ - 1) * (ℓ + 1) * dG ≥ 2 * g * (ℓ + 1) + 2` (in particular whenever `2 ≤ ℓ`, `0 ≤ g`, and
`g + 1 ≤ dG`). -/
theorem powerDecoding_param_ii_implies_iii_repair {ℓ : ℕ} (n g dG : ℤ)
    (hii : 2 * n - (ℓ : ℤ) * ((ℓ : ℤ) + 1) * dG - 4 * g * ((ℓ : ℤ) + 1) ≥ 0)
    (hsuff : 2 * ((ℓ : ℤ) - 1) * ((ℓ : ℤ) + 1) * dG ≥ 2 * g * ((ℓ : ℤ) + 1) + 2) :
    2 * n + ((ℓ : ℤ) - 2) * ((ℓ : ℤ) + 1) * dG - 6 * g * (ℓ : ℤ) - 6 * g - 2 ≥ 0 := by
  linarith

/-- Concrete intervals for `ℓ = 2` (`3 * dG ≤ n - 6 * g`) and `ℓ = 3` (`6 * dG ≤ n - 8 * g`)
from `(v)` and `(ii')` (`ms.tex:937–943`). -/
theorem powerDecoding_param_intervals_two_and_three (n g dG : ℤ) :
    (2 * n - 2 * (2 + 1) * dG - 4 * g * (2 + 1) ≥ 0 ↔ 3 * dG ≤ n - 6 * g) ∧
    (2 * n - 3 * (3 + 1) * dG - 4 * g * (3 + 1) ≥ 0 ↔ 6 * dG ≤ n - 8 * g) := by
  constructor <;> constructor <;> intro h <;> omega

/-- Modified `(*)` regime (`ms.tex:985–990`): even when `n ≤ deg(F₀ + ℓ • G)` (so
`L(F₀ + ℓ • G)` and `L(F₀ + ℓ • G' - D)` need not be disjoint and `locatorStepSpace` models
`S_ℓ^{mod}(F₀)` with sum `⊔`), under `t ≤ d^* - 3g - 1`, `deg F₀ = t + 2g`, `Δ₀ ≤ ℓg`, and the
empirical `(ℓ + 1)`-drop, Ehrhard adaptation still succeeds in `≤ g` steps; moreover, for any step
`m` with `deg(F₀ + m • G) < n`, the two summands remain `Disjoint`. -/
theorem powerDecoding_star_regime_termination {k F ι : Type*} [Field k] [Field F] [Algebra k F]
    [Fintype ι] [DecidableEq k] (hF : IsFunctionField k F) {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F}
    (hG : ∀ i, G.coeff (P i) = 0) (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G')
    {fc : riemannRochSpace G} {fe : riemannRochSpace G'} {y c e : ι → k}
    (hfc : goppaEvalLinearMap hP hG fc = c) (hfe : goppaEvalLinearMap hP hG' fe = e)
    (hy : y = c + e) {fy : riemannRochSpace G'} (hfy_eq : fy.1 = fc.1 + fe.1) {ℓ t : ℕ}
    (he : hammingNorm e = t) (hF₀deg : F₀.degree = (t : ℤ) + 2 * (genus k F : ℤ))
    (ht : (t : ℤ) ≤ designedDistance P G - 3 * (genus k F : ℤ) - 1)
    (hgap : locatorGap P G G' fy.1 e ℓ F₀ ≤ ℓ * genus k F)
    (hemp : ∀ F' : Divisor k F,
      (∃ s : List ι, s.length < genus k F ∧
        F' = F₀ - (s.map fun i ↦ WeilDivisor.ofPoint (P i)).sum) →
      powerLocatorSpace P G G' fy.1 ℓ F' ≠ riemannRochSpace (F' - errorDivisor P e) →
      ∃ i : ι,
        Module.finrank k (powerLocatorSpace P G G' fy.1 ℓ (F' - WeilDivisor.ofPoint (P i))) +
            (ℓ + 1) ≤
          Module.finrank k (powerLocatorSpace P G G' fy.1 ℓ F')) :
    (∀ m : ℕ, (F₀ + m • G).degree < Fintype.card ι →
      Disjoint (riemannRochSpace (F₀ + m • G))
        (riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P))) ∧
    (∃ (s : List ι), s.length ≤ genus k F ∧
      let Fm := F₀ - (s.map fun i ↦ WeilDivisor.ofPoint (P i)).sum
      powerLocatorSpace P G G' fy.1 ℓ Fm = riemannRochSpace (Fm - errorDivisor P e) ∧
      riemannRochSpace (Fm - errorDivisor P e) ≠ ⊥ ∧
      ∃ (Z : Submodule k F) (hZ : IsAmbientSplitting P Fm G G' 1 Z) (Λ : F),
        Λ ∈ powerLocatorSpace P G G' fy.1 ℓ Fm ∧ Λ ≠ 0 ∧
        (∃ hprod : Λ * fy.1 ∈ riemannRochSpace (Fm + 1 • G'),
          (projErrorSummand hZ ⟨Λ * fy.1, hprod⟩ : F) / Λ = fe.1) ∧
        goppaEvalLinearMap hP hG' (fy - fe) = c) :=
  ⟨fun _ hdeg ↦ disjoint_riemannRochSpace_of_degree_lt hF hPinj hP hG hG' hGG' hdeg,
    powerDecodingGeneral_termination_of_empirical_drop hF hPinj hP hG hG' hGG' hfc hfe hy hfy_eq
      he hF₀deg ht hgap hemp⟩

end ParameterRegime

end Papers.arxiv_2103_11188
