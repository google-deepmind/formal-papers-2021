module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salman Ashraf, Qaiser Jahan, "Dilation
   Operators in Besov Spaces over Local Fields", arXiv:2111.10741,
   https://arxiv.org/abs/2111.10741. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10741.CosetGeometry
public import Papers.arxiv_2111_10741.FrequencySeries

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Topology.Algebra.Support
import Papers.arxiv_2111_10741.LittlewoodPaley

/-!
# Coset Localization Operators and Frequency-Block $L^r$ Bounds (`Section 4`)

This module defines the coset indicator multipliers $\mathbf{1}_{z + \mathfrak{P}^i}$, the
coset-localized distributions $u_{z,i} = \mathbf{1}_{z + \mathfrak{P}^i} u$, and the
localized translate-dilate pieces $u^j_{z,i} = T_j(\tau_{-z} u_{z,i})$ from Section 4
(`main.tex` lines 677--685) of Ashraf and Jahan (`arXiv:2111.10741`), establishes their support
and translation-equivariance properties, and proves the dyadic block $L^r$ localization estimates
used in the proof of `Theorem 4.1`, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_10741.isLocallyConstant_indicator_coset`,
  `Papers.arxiv_2111_10741.cosetLocalize`,
  `Papers.arxiv_2111_10741.localizedDilatePiece`: coset indicator multipliers,
  coset-localized distributions, and localized translate-dilate pieces (`Section 4`,
  lines 677--685).
* `Papers.arxiv_2111_10741.hasDistSupportIn_cosetLocalize`,
  `Papers.arxiv_2111_10741.hasDistSupportIn_localizedDilatePiece`,
  `Papers.arxiv_2111_10741.hasDistSupportIn_dilateDist_cosetLocalize`,
  `Papers.arxiv_2111_10741.pairwise_disjoint_smul_coset`,
  `Papers.arxiv_2111_10741.dilateDist_translateDist_neg`,
  `Papers.arxiv_2111_10741.besovENorm_localizedDilatePiece_eq`: support localization, pairwise
  disjoint supports across dilated cosets, and Besov norm invariance under pre-dilation shifts.
* `Papers.arxiv_2111_10741.lpProjFn_cosetLocalize_high`,
  `Papers.arxiv_2111_10741.eLpNorm_coset_indicator_mul_count_le`,
  `Papers.arxiv_2111_10741.lpProjFn_cosetLocalize_eq_sum_low`,
  `Papers.arxiv_2111_10741.eLpNorm_lpProjFn_cosetLocalize_lpProjDist_count_le`: high-frequency
  commutation and low-frequency block $\ell^r(L^r(K))$ localization bounds.

## Source correspondence

* `main.tex` (`arXiv:2111.10741`):
  - `Section 4` (lines 677--685): `isLocallyConstant_indicator_coset`, `cosetLocalize`,
    `localizedDilatePiece`, `hasDistSupportIn_cosetLocalize`,
    `hasDistSupportIn_localizedDilatePiece`, `hasDistSupportIn_dilateDist_cosetLocalize`,
    `pairwise_disjoint_smul_coset`, `besovENorm_localizedDilatePiece_eq`.
  - `Section 4` (lines 748--795): `lpProjFn_cosetLocalize_high`,
    `eLpNorm_coset_indicator_mul_count_le`, `lpProjFn_cosetLocalize_eq_sum_low`,
    `eLpNorm_lpProjFn_cosetLocalize_lpProjDist_count_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2111_10741

/-! ### Coset Localization and Localized Translate-Dilate Pieces (`Section 4`, lines 677--685) -/

section CosetLocalizationDefs

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private lemma valuationBall_antitone_loc : Antitone (TauCeti.valuationBall K) :=
  fun _ _ hmn _ hx ↦ hx.elim Or.inl fun h ↦ Or.inr ((WithZero.exp_le_exp.mpr hmn).trans h)

/-- The indicator function $\mathbf{1}_{x_0 + \mathfrak{P}^i} : K \to \mathbb{C}$ of any coset
of $\mathfrak{P}^i$ is locally constant, since $x_0 + \mathfrak{P}^i$ is clopen in $K$. -/
theorem isLocallyConstant_indicator_coset (i : ℤ) (x₀ : K) :
    IsLocallyConstant ((x₀ +ᵥ TauCeti.valuationBall K i).indicator (1 : K → ℂ)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  let S : Set K := x₀ +ᵥ TauCeti.valuationBall K i
  by_cases hx : x ∈ S
  · filter_upwards [((isOpen_valuationBall i).vadd x₀).mem_nhds hx] with y hy
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx, Pi.one_apply, Pi.one_apply]
  · have hclosed : IsClosed S := ((isCompact_valuationBall i).vadd x₀).isClosed
    filter_upwards [hclosed.isOpen_compl.mem_nhds hx] with y hy
    rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]

/-- Localization of a distribution $u \in S'(K)$ to the coset $z + \mathfrak{P}^i$:
$u_{z,i} = \mathbf{1}_{z + \mathfrak{P}^i} u$. -/
@[expose] noncomputable def cosetLocalize (i : ℤ) (z : K) (u : DistributionSpace K) :
    DistributionSpace K :=
  mulDist (isLocallyConstant_indicator_coset i z) u

theorem cosetLocalize_def (i : ℤ) (z : K) (u : DistributionSpace K) :
    cosetLocalize i z u = mulDist (isLocallyConstant_indicator_coset i z) u := rfl

@[simp]
theorem cosetLocalize_apply (i : ℤ) (z : K) (u : DistributionSpace K) (φ : TestSpace K) :
    cosetLocalize i z u φ =
      u (mulLocallyConstantTest (isLocallyConstant_indicator_coset i z) φ) := by
  rw [cosetLocalize_def, mulDist_apply]

/-- The coset-localized distribution $\mathbf{1}_{z + \mathfrak{P}^i} u$ is supported inside
$z + \mathfrak{P}^i$. -/
theorem hasDistSupportIn_cosetLocalize (i : ℤ) (z : K) (u : DistributionSpace K) :
    HasDistSupportIn (cosetLocalize i z u) (z +ᵥ TauCeti.valuationBall K i) := by
  intro φ hdisj
  rw [cosetLocalize_apply]
  have hzero : mulLocallyConstantTest (isLocallyConstant_indicator_coset i z) φ = 0 := by
    ext x
    rw [mulLocallyConstantTest_apply, Submodule.coe_zero, Pi.zero_apply]
    by_cases hx : x ∈ z +ᵥ TauCeti.valuationBall K i
    · have hnot : x ∉ tsupport φ.1 := Set.disjoint_right.mp hdisj hx
      rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
    · rw [Set.indicator_of_notMem hx, zero_mul]
  rw [hzero, map_zero]

/-- The localized translate-dilate piece
$(u_{z,i})^j = T_j(\tau_{-z}(\mathbf{1}_{z + \mathfrak{P}^i} u))$ (`Section 4`, line 681),
corresponding to $x \mapsto (\mathbf{1}_{z + \mathfrak{P}^i} u)(\mathfrak{p}^{-j}(x - z))$. -/
@[expose] noncomputable def localizedDilatePiece (ϖ : Kˣ) (i : ℤ) (z : K) (j : ℤ)
    (u : DistributionSpace K) : DistributionSpace K :=
  dilateDist ϖ j (translateDist (-z) (cosetLocalize i z u))

theorem localizedDilatePiece_def (ϖ : Kˣ) (i : ℤ) (z : K) (j : ℤ)
    (u : DistributionSpace K) :
    localizedDilatePiece ϖ i z j u =
      dilateDist ϖ j (translateDist (-z) (cosetLocalize i z u)) := rfl

@[simp]
theorem localizedDilatePiece_apply (ϖ : Kˣ) (i : ℤ) (z : K) (j : ℤ)
    (u : DistributionSpace K) (φ : TestSpace K) :
    localizedDilatePiece ϖ i z j u φ =
      ((residueCard K ^ (-j : ℤ) : ℝ) : ℂ) *
        cosetLocalize i z u (translateTest (-(-z)) (dilateTest ϖ j φ)) := by
  rw [localizedDilatePiece_def, dilateDist_apply, translateDist_apply]

private lemma uniformizer_zpow_mul_mem_valuationBall {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (j i : ℤ) {v : K}
    (hv : v ∈ TauCeti.valuationBall K i) :
    ((ϖ ^ j : Kˣ) : K) * v ∈ TauCeti.valuationBall K (i + j) := by
  rw [TauCeti.mem_valuationBall_iff] at hv ⊢
  rcases hv with rfl | hv
  · left; simp
  · right
    rw [map_mul, TauCeti.normalizedValuationWithZero_coe,
      TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ, ← WithZero.exp_eq_coe_ofAdd,
      WithZero.exp_add, mul_comm (WithZero.exp i) (WithZero.exp j)]
    exact mul_le_mul_of_nonneg_left hv zero_le

/-- Each localized translate-dilate piece $T_j(\tau_{-z}(\mathbf{1}_{z + \mathfrak{P}^i} u))$
is supported inside $\mathfrak{P}^{i + j}$. -/
theorem hasDistSupportIn_localizedDilatePiece {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (i : ℤ) (z : K) (j : ℤ)
    (u : DistributionSpace K) :
    HasDistSupportIn (localizedDilatePiece ϖ i z j u) (TauCeti.valuationBall K (i + j)) := by
  intro φ hdisj
  rw [localizedDilatePiece_apply, cosetLocalize_apply]
  have hzero :
      mulLocallyConstantTest (isLocallyConstant_indicator_coset i z)
        (translateTest (-(-z)) (dilateTest ϖ j φ)) = 0 := by
    ext x
    rw [mulLocallyConstantTest_apply, translateTest_apply, dilateTest_apply,
      Submodule.coe_zero, Pi.zero_apply, neg_neg]
    by_cases hx : x ∈ z +ᵥ TauCeti.valuationBall K i
    · rcases hx with ⟨v, hv, rfl⟩
      dsimp only
      rw [vadd_eq_add, add_sub_cancel_left]
      have hmem : ((ϖ ^ j : Kˣ) : K) * v ∈ TauCeti.valuationBall K (i + j) :=
        uniformizer_zpow_mul_mem_valuationBall hϖ j i hv
      have hnot : ((ϖ ^ j : Kˣ) : K) * v ∉ tsupport φ.1 := Set.disjoint_right.mp hdisj hmem
      rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
    · rw [Set.indicator_of_notMem hx, zero_mul]
  rw [hzero, map_zero, mul_zero]

/-- Without the pre-dilation shift $-z$, the dilated localized piece
$T_j(\mathbf{1}_{z + \mathfrak{P}^i} u)$ is supported in
$\mathfrak{p}^j (z + \mathfrak{P}^i)$. -/
theorem hasDistSupportIn_dilateDist_cosetLocalize (ϖ : Kˣ) (i : ℤ) (z : K) (j : ℤ)
    (u : DistributionSpace K) :
    HasDistSupportIn (dilateDist ϖ j (cosetLocalize i z u))
      (((ϖ ^ j : Kˣ) : K) • (z +ᵥ TauCeti.valuationBall K i)) := by
  intro φ hdisj
  rw [dilateDist_apply, cosetLocalize_apply]
  have hzero :
      mulLocallyConstantTest (isLocallyConstant_indicator_coset i z) (dilateTest ϖ j φ) = 0 := by
    ext x
    rw [mulLocallyConstantTest_apply, dilateTest_apply, Submodule.coe_zero, Pi.zero_apply]
    by_cases hx : x ∈ z +ᵥ TauCeti.valuationBall K i
    · have hmem : ((ϖ ^ j : Kˣ) : K) * x ∈
          ((ϖ ^ j : Kˣ) : K) • (z +ᵥ TauCeti.valuationBall K i) :=
        ⟨x, hx, rfl⟩
      have hnot : ((ϖ ^ j : Kˣ) : K) * x ∉ tsupport φ.1 := Set.disjoint_right.mp hdisj hmem
      rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
    · rw [Set.indicator_of_notMem hx, zero_mul]
  rw [hzero, map_zero, mul_zero]

/-- The dilated cosets $\mathfrak{p}^j (z^{k,i} + \mathfrak{P}^i)$ ($k \in \mathbb{N}_0$)
are pairwise disjoint (`Section 4`, line 684). -/
theorem pairwise_disjoint_smul_coset {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (i j : ℤ) :
    Pairwise fun k l ↦
      Disjoint
        (((ϖ ^ j : Kˣ) : K) • (cosetReps ϖ hϖ i k +ᵥ TauCeti.valuationBall K i))
        (((ϖ ^ j : Kˣ) : K) • (cosetReps ϖ hϖ i l +ᵥ TauCeti.valuationBall K i)) := by
  intro k l hkl
  rw [Set.disjoint_left]
  intro y hyk hyl
  rcases hyk with ⟨xk, hxk, rfl⟩
  rcases hyl with ⟨xl, hxl, heq⟩
  have hxeq : xk = xl := mul_left_cancel₀ (ϖ ^ j).ne_zero heq.symm
  exact Set.disjoint_left.mp (cosetReps_pairwiseDisjoint ϖ hϖ i hkl) hxk (hxeq ▸ hxl)

/-- Commutation identity
$T_j(\tau_{-z} v) = \tau_{-\mathfrak{p}^j z}(T_j v)$ in $S'(K)$. -/
theorem dilateDist_translateDist_neg (ϖ : Kˣ) (z : K) (j : ℤ) (v : DistributionSpace K) :
    dilateDist ϖ j (translateDist (-z) v) =
      translateDist (-(((ϖ ^ j : Kˣ) : K) * z)) (dilateDist ϖ j v) := by
  ext φ
  rw [dilateDist_apply, translateDist_apply, translateDist_apply, dilateDist_apply]
  congr 2
  ext x
  simp only [translateTest_apply, dilateTest_apply, neg_neg, mul_sub]

section BesovTranslationEquiv

variable [MeasurableSpace K] [BorelSpace K]

/-- Removing the pre-dilation translation $-z$ preserves the extended Besov quasi-norm of each
localized piece (`Section 4`, line 739). -/
theorem besovENorm_localizedDilatePiece_eq (fc : FundamentalChar K) (s : ℝ) (r t : ℝ≥0∞)
    (ϖ : Kˣ) (i : ℤ) (z : K) (j : ℤ) (u : DistributionSpace K) :
    besovENorm fc s r t (localizedDilatePiece ϖ i z j u) =
      besovENorm fc s r t (dilateDist ϖ j (cosetLocalize i z u)) := by
  rw [localizedDilatePiece_def, dilateDist_translateDist_neg, besovENorm_translateDist fc]

end BesovTranslationEquiv

end CosetLocalizationDefs

/-! ### Frequency-Block $L^r$ Coset Localization Estimates -/

section CosetLocalizationHelpers

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

private lemma invFourierTest_canonicalDyadic_eq_zero_of_notMem (fc : FundamentalChar K)
    (m : ℕ) {w : K} (hw : w ∉ TauCeti.valuationBall K (max ((m : ℤ) - 1) 0)) :
    invFourierTest fc (canonicalDyadic K m) w = 0 := by
  cases m with
  | zero =>
    have hw0 : w ∉ TauCeti.valuationBall K 0 := by
      have hmax : max (((0 : ℕ) : ℤ) - 1) 0 = 0 := by omega
      rwa [hmax] at hw
    rw [canonicalDyadic_zero, invFourierTest_indicator_valuationBall, Pi.smul_apply,
      smul_eq_mul, neg_zero, Set.indicator_of_notMem hw0, mul_zero]
  | succ n =>
    have hwn : w ∉ TauCeti.valuationBall K (n : ℤ) := by
      have hmax : max (((n + 1 : ℕ) : ℤ) - 1) 0 = (n : ℤ) := by omega
      rwa [hmax] at hw
    have hwn1 : w ∉ TauCeti.valuationBall K ((n + 1 : ℕ) : ℤ) := fun h ↦
      hwn (valuationBall_antitone_loc (by omega) h)
    have hsphere : canonicalDyadic K (n + 1) =
        (TauCeti.valuationBall K (-((n + 1 : ℕ) : ℤ))).indicator 1 -
          (TauCeti.valuationBall K (-(n : ℤ))).indicator 1 := by
      ext ξ
      rw [canonicalDyadic_succ, Pi.sub_apply, TauCeti.valuationSphere_eq_sdiff]
      have hball_eq :
          TauCeti.valuationBall K (-((n + 1 : ℕ) : ℤ) + 1) =
            TauCeti.valuationBall K (-(n : ℤ)) := by
        congr 1; push_cast; ring
      rw [hball_eq]
      by_cases h1 : ξ ∈ TauCeti.valuationBall K (-((n + 1 : ℕ) : ℤ))
      · by_cases h2 : ξ ∈ TauCeti.valuationBall K (-(n : ℤ))
        · rw [Set.indicator_of_notMem (fun h : ξ ∈ _ ∧ ξ ∉ _ ↦ h.2 h2),
            Set.indicator_of_mem h1, Set.indicator_of_mem h2, Pi.one_apply, sub_self]
        · rw [Set.indicator_of_mem (show ξ ∈ _ ∧ ξ ∉ _ from ⟨h1, h2⟩),
            Set.indicator_of_mem h1, Set.indicator_of_notMem h2, sub_zero]
      · have h2 : ξ ∉ TauCeti.valuationBall K (-(n : ℤ)) := fun h ↦
          h1 (valuationBall_antitone_loc (by push_cast; omega) h)
        rw [Set.indicator_of_notMem (fun h : ξ ∈ _ ∧ ξ ∉ _ ↦ h1 h.1),
          Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, sub_zero]
    rw [hsphere, invFourierTest_def]
    simp_rw [Pi.sub_apply, sub_mul]
    have hc : Continuous (fun ξ : K ↦ fc.χ (w * ξ)) :=
      fc.isSmoothUnitary.1.comp (continuous_const.mul continuous_id)
    have hi (k : ℤ) : Integrable
        (fun ξ ↦ (TauCeti.valuationBall K k).indicator (1 : K → ℂ) ξ * fc.χ (w * ξ))
        (TauCeti.localAddHaar K) := by
      have hmem := TauCeti.mem_localSchwartz_iff.mp
        (TauCeti.localSchwartz_indicator_isCompact_isOpen
          (isCompact_valuationBall (K := K) k) (isOpen_valuationBall (K := K) k) (1 : ℂ))
      exact (hmem.1.continuous.mul hc).integrable_of_hasCompactSupport hmem.2.mul_right
    rw [integral_sub (hi _) (hi _)]
    have h1 := congrFun (invFourierTest_indicator_valuationBall fc (-((n + 1 : ℕ) : ℤ))) w
    have h2 := congrFun (invFourierTest_indicator_valuationBall fc (-(n : ℤ))) w
    rw [invFourierTest_def, Pi.smul_apply, smul_eq_mul, neg_neg,
      Set.indicator_of_notMem hwn1, mul_zero] at h1
    rw [invFourierTest_def, Pi.smul_apply, smul_eq_mul, neg_neg,
      Set.indicator_of_notMem hwn, mul_zero] at h2
    rw [h1, h2, sub_self]

private lemma norm_invFourierTest_canonicalDyadic_le (fc : FundamentalChar K) (m : ℕ) (w : K) :
    ‖invFourierTest fc (canonicalDyadic K m) w‖ ≤ residueCard K ^ (m : ℝ) := by
  rw [invFourierTest_def]
  let μ := TauCeti.localAddHaar K
  let B : Set K := TauCeti.valuationBall K (-(m : ℤ))
  have hB_meas : MeasurableSet B := (isOpen_valuationBall (K := K) (-(m : ℤ))).measurableSet
  have hint_lhs : Integrable (fun ξ ↦ ‖canonicalDyadic K m ξ * fc.χ (w * ξ)‖) μ := by
    have hmem := TauCeti.mem_localSchwartz_iff.mp (canonicalDyadic_mem_testSpace K m)
    have hc : Continuous (fun ξ : K ↦ fc.χ (w * ξ)) :=
      fc.isSmoothUnitary.1.comp (continuous_const.mul continuous_id)
    exact ((hmem.1.continuous.mul hc).integrable_of_hasCompactSupport hmem.2.mul_right).norm
  have hpt (ξ : K) :
      ‖canonicalDyadic K m ξ * fc.χ (w * ξ)‖ ≤ B.indicator (fun _ ↦ (1 : ℝ)) ξ := by
    rw [norm_mul, fc.isSmoothUnitary.2.1 (w * ξ), mul_one]
    cases m with
    | zero =>
      rw [canonicalDyadic_zero]
      by_cases hξ : ξ ∈ TauCeti.valuationBall K 0
      · have hξB : ξ ∈ B := by simpa [B] using hξ
        rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξB]; norm_num
      · have hξB : ξ ∉ B := by simpa [B] using hξ
        rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξB]; norm_num
    | succ n =>
      rw [canonicalDyadic_succ]
      by_cases hξ : ξ ∈ TauCeti.valuationSphere K (-((n + 1 : ℕ) : ℤ))
      · have hξB : ξ ∈ B := by
          dsimp only [B]
          rw [TauCeti.valuationSphere_eq_sdiff] at hξ
          exact hξ.1
        rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξB]; norm_num
      · rw [Set.indicator_of_notMem hξ, norm_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hint_rhs : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrableOn_const (isCompact_valuationBall (K := K) _).measure_ne_top).integrable_indicator
      hB_meas
  calc ‖∫ ξ, canonicalDyadic K m ξ * fc.χ (w * ξ) ∂μ‖
    _ ≤ ∫ ξ, ‖canonicalDyadic K m ξ * fc.χ (w * ξ)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ξ, B.indicator (fun _ ↦ (1 : ℝ)) ξ ∂μ := integral_mono hint_lhs hint_rhs hpt
    _ = residueCard K ^ (m : ℝ) := by
          rw [integral_indicator_const _ hB_meas, smul_eq_mul, mul_one,
            localAddHaar_real_valuationBall, neg_neg, zpow_natCast, Real.rpow_natCast]

/-- High-frequency commutation: for $m \ge \max(i, 0) + 1$,
$\Delta_m(\mathbf{1}_{z + \mathfrak{P}^i} u) = \mathbf{1}_{z + \mathfrak{P}^i} \Delta_m u$. -/
theorem lpProjFn_cosetLocalize_high (fc : FundamentalChar K) (i : ℤ) (z : K)
    {m : ℕ} (hm : max i 0 + 1 ≤ (m : ℤ)) (u : DistributionSpace K) (x : K) :
    lpProjFn fc m (cosetLocalize i z u) x =
      (z +ᵥ TauCeti.valuationBall K i).indicator (1 : K → ℂ) x * lpProjFn fc m u x := by
  rw [lpProjFn_def, cosetLocalize_apply, lpProjFn_def]
  let P : Set K := z +ᵥ TauCeti.valuationBall K i
  let η := invFourierTestElem fc (canonicalDyadicElem K m)
  have htest_eq :
      mulLocallyConstantTest (isLocallyConstant_indicator_coset i z) (translateTest x η) =
        P.indicator (1 : K → ℂ) x • translateTest x η := by
    ext y
    rw [mulLocallyConstantTest_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
      translateTest_apply]
    by_cases hyx : y - x ∈ TauCeti.valuationBall K i
    · have hmem_iff : y ∈ P ↔ x ∈ P := by
        simp only [P, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
        refine ⟨fun hy ↦ ?_, fun hx ↦ ?_⟩
        · have heq : -z + x = (-z + y) + (-(y - x)) := by abel
          rw [heq]
          exact TauCeti.add_mem_valuationBall hy (TauCeti.neg_mem_valuationBall hyx)
        · have heq : -z + y = (-z + x) + (y - x) := by abel
          rw [heq]
          exact TauCeti.add_mem_valuationBall hx hyx
      by_cases hx : x ∈ P
      · rw [Set.indicator_of_mem (hmem_iff.mpr hx), Set.indicator_of_mem hx,
          Pi.one_apply, Pi.one_apply]
      · rw [Set.indicator_of_notMem (mt hmem_iff.mp hx), Set.indicator_of_notMem hx]
    · have hnot_max : y - x ∉ TauCeti.valuationBall K (max ((m : ℤ) - 1) 0) := fun h ↦
        hyx (valuationBall_antitone_loc (by omega) h)
      have hη0 : η.1 (y - x) = 0 :=
        invFourierTest_canonicalDyadic_eq_zero_of_notMem fc m hnot_max
      rw [hη0, mul_zero, mul_zero]
  rw [htest_eq, map_smul, smul_eq_mul]

/-- Coset tiling isometry in $\ell^r(L^r(K))$ for all $0 \le r \le \infty$. -/
theorem eLpNorm_coset_indicator_mul_count_le (r : ℝ≥0∞) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (i : ℤ) {g : K → ℂ}
    (hg : AEStronglyMeasurable g (TauCeti.localAddHaar K)) :
    MeasureTheory.eLpNorm
        (fun k : ℕ ↦
          MeasureTheory.eLpNorm
            (fun x ↦ (cosetReps ϖ hϖ i k +ᵥ TauCeti.valuationBall K i).indicator (1 : K → ℂ) x *
              g x)
            r (TauCeti.localAddHaar K))
        r Measure.count ≤
      MeasureTheory.eLpNorm g r (TauCeti.localAddHaar K) := by
  let μ := TauCeti.localAddHaar K
  let P : ℕ → Set K := fun k ↦ cosetReps ϖ hϖ i k +ᵥ TauCeti.valuationBall K i
  have hP_meas (k : ℕ) : MeasurableSet (P k) :=
    ((isOpen_valuationBall (K := K) i).vadd (cosetReps ϖ hϖ i k)).measurableSet
  have hind_eq (k : ℕ) :
      (fun x ↦ (cosetReps ϖ hϖ i k +ᵥ TauCeti.valuationBall K i).indicator (1 : K → ℂ) x * g x) =
        (P k).indicator g := by
    ext x
    by_cases hx : x ∈ P k <;> simp [P, hx]
  by_cases hr0 : r = 0
  · subst hr0
    rw [MeasureTheory.eLpNorm_exponent_zero Measurable.of_discrete.aestronglyMeasurable,
      MeasureTheory.eLpNorm_exponent_zero hg]
  · by_cases hr_top : r = ⊤
    · subst hr_top
      rw [MeasureTheory.eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable,
        MeasureTheory.eLpNormEssSup_count]
      simp only [eNorm_eq_self]
      refine iSup_le fun k ↦ ?_
      rw [hind_eq k]
      refine MeasureTheory.eLpNorm_mono_eNorm (hg.indicator (hP_meas k)) fun x ↦ ?_
      by_cases hx : x ∈ P k <;> simp [hx]
    · have hρ_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
      set ρ : ℝ := r.toReal
      have hterm (k : ℕ) :
          (MeasureTheory.eLpNorm
            (fun x ↦ (cosetReps ϖ hϖ i k +ᵥ TauCeti.valuationBall K i).indicator
              (1 : K → ℂ) x * g x) r μ) ^ r.toReal =
            ∫⁻ x in P k, ‖g x‖ₑ ^ r.toReal ∂μ := by
        rw [hind_eq k,
          MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict (hP_meas k).nullMeasurableSet,
          MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top hg.restrict,
          ← ENNReal.rpow_mul, one_div_mul_cancel hρ_pos.ne', ENNReal.rpow_one]
      rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top
            Measurable.of_discrete.aestronglyMeasurable,
          lintegral_count]
      simp only [eNorm_eq_self]
      rw [tsum_congr hterm, ← lintegral_iUnion hP_meas (cosetReps_pairwiseDisjoint ϖ hϖ i)]
      dsimp only [P]
      rw [cosetReps_iUnion_eq, Measure.restrict_univ,
        ← MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top hg]

omit [MeasurableSpace K] [BorelSpace K] in
private lemma exists_mem_valuationBall_char_ne_one (fc : FundamentalChar K) (M : ℕ)
    {ξ : K} (hξ : ξ ∉ TauCeti.valuationBall K (-(M : ℤ))) :
    ∃ v ∈ TauCeti.valuationBall K (M : ℤ), fc.χ (ξ * v) ≠ 1 := by
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ hξ (h0 ▸ TauCeti.zero_mem_valuationBall _)
  set k : ℤ := (TauCeti.normalizedValuation K (Units.mk0 ξ hξ_ne)).toAdd
  have hk_lt : k < -(M : ℤ) := by
    by_contra hge
    push Not at hge
    refine hξ (Or.inr ?_)
    have hc := TauCeti.normalizedValuationWithZero_coe (Units.mk0 ξ hξ_ne)
    rw [Units.val_mk0] at hc
    rw [hc, ← ofAdd_toAdd (TauCeti.normalizedValuation K (Units.mk0 ξ hξ_ne)),
      ← WithZero.exp_eq_coe_ofAdd]
    exact WithZero.exp_le_exp.mpr hge
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := fc.nontrivial_on_inv_prime
  set v : K := x₀ * ((Units.mk0 ξ hξ_ne)⁻¹ : Kˣ)
  have hinv_mem : (((Units.mk0 ξ hξ_ne)⁻¹ : Kˣ) : K) ∈ TauCeti.valuationBall K (-k) := by
    rw [TauCeti.mem_valuationBall_iff]
    right
    rw [TauCeti.normalizedValuationWithZero_coe, map_inv,
      ← ofAdd_toAdd (TauCeti.normalizedValuation K _),
      ← ofAdd_neg, ← WithZero.exp_eq_coe_ofAdd]
  have hv_mem : v ∈ TauCeti.valuationBall K (M : ℤ) :=
    (TauCeti.mul_mem_valuationBall hx₀_mem hinv_mem).imp id
      (WithZero.exp_le_exp.mpr (by omega : (M : ℤ) ≤ (-1) + (-k))).trans
  refine ⟨v, hv_mem, ?_⟩
  have hξv : ξ * v = x₀ := by
    dsimp only [v]
    rw [mul_comm ξ, mul_assoc]
    change x₀ * (((Units.mk0 ξ hξ_ne)⁻¹ : Kˣ) * (Units.mk0 ξ hξ_ne : Kˣ) : K) = x₀
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  rwa [hξv]

private lemma invFourierTest_cosetIndicator_mul_translate_eq_zero (fc : FundamentalChar K)
    (i : ℤ) (z : K) {m : ℕ} (hm : (m : ℤ) ≤ max i 0) (x : K)
    {ξ : K} (hξ : ξ ∉ TauCeti.valuationBall K (-((max i 0).toNat : ℤ))) :
    invFourierTest fc
      (mulLocallyConstantTest (isLocallyConstant_indicator_coset i z)
        (translateTest x (invFourierTestElem fc (canonicalDyadicElem K m)))).1 ξ = 0 := by
  let M : ℕ := (max i 0).toNat
  have hM_eq : (M : ℤ) = max i 0 := Int.toNat_of_nonneg (le_max_right i 0)
  obtain ⟨v, hv_mem, hχv_ne⟩ := exists_mem_valuationBall_char_ne_one fc M hξ
  have hv_i : v ∈ TauCeti.valuationBall K i :=
    valuationBall_antitone_loc (by omega : i ≤ (M : ℤ)) hv_mem
  let φ := mulLocallyConstantTest (isLocallyConstant_indicator_coset i z)
    (translateTest x (invFourierTestElem fc (canonicalDyadicElem K m)))
  have hφ_inv (y : K) : φ.1 (y + v) = φ.1 y := by
    dsimp only [φ]
    rw [mulLocallyConstantTest_apply, mulLocallyConstantTest_apply,
      translateTest_apply, translateTest_apply]
    have hmem_iff : y + v ∈ z +ᵥ TauCeti.valuationBall K i ↔
        y ∈ z +ᵥ TauCeti.valuationBall K i := by
      simp only [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
      refine ⟨fun hyv ↦ ?_, fun hy ↦ ?_⟩
      · have heq : -z + y = (-z + (y + v)) + (-v) := by abel
        rw [heq]
        exact TauCeti.add_mem_valuationBall hyv (TauCeti.neg_mem_valuationBall hv_i)
      · have heq : -z + (y + v) = (-z + y) + v := by abel
        rw [heq]
        exact TauCeti.add_mem_valuationBall hy hv_i
    have hη_eq : (invFourierTestElem fc (canonicalDyadicElem K m)).1 (y + v - x) =
        (invFourierTestElem fc (canonicalDyadicElem K m)).1 (y - x) := by
      simp only [coe_invFourierTestElem, coe_canonicalDyadicElem, invFourierTest_def]
      refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
      dsimp only
      by_cases hη : η ∈ TauCeti.valuationBall K (-(m : ℤ))
      · have hη_M : η ∈ TauCeti.valuationBall K (-(M : ℤ)) :=
          valuationBall_antitone_loc (by omega : -(M : ℤ) ≤ -(m : ℤ)) hη
        have hvη : v * η ∈ TauCeti.valuationBall K 0 := by
          have hmul := TauCeti.mul_mem_valuationBall hv_mem hη_M
          rwa [add_neg_cancel] at hmul
        have harg : (y + v - x) * η = (y - x) * η + v * η := by ring
        rw [harg, AddChar.map_add_eq_mul, fc.trivial_on_integer _ hvη, mul_one]
      · cases m with
        | zero =>
          have hη0 : η ∉ TauCeti.valuationBall K 0 := by simpa using hη
          rw [canonicalDyadic_zero, Set.indicator_of_notMem hη0, zero_mul, zero_mul]
        | succ n =>
          have hnot_s : η ∉ TauCeti.valuationSphere K (-((n + 1 : ℕ) : ℤ)) := by
            rw [TauCeti.valuationSphere_eq_sdiff]
            exact fun hs ↦ hη hs.1
          rw [canonicalDyadic_succ, Set.indicator_of_notMem hnot_s, zero_mul, zero_mul]
    by_cases hy : y ∈ z +ᵥ TauCeti.valuationBall K i
    · rw [Set.indicator_of_mem (hmem_iff.mpr hy), Set.indicator_of_mem hy,
        Pi.one_apply, Pi.one_apply, hη_eq]
    · rw [Set.indicator_of_notMem (mt hmem_iff.mp hy), Set.indicator_of_notMem hy,
        zero_mul, zero_mul]
  let I : ℂ := invFourierTest fc φ.1 ξ
  have hshift : fc.χ (ξ * v) * I = I := by
    have hmul :
        fc.χ (ξ * v) * (∫ y, φ.1 y * fc.χ (ξ * y) ∂(TauCeti.localAddHaar K)) =
          ∫ y, fc.χ (ξ * v) * (φ.1 y * fc.χ (ξ * y)) ∂(TauCeti.localAddHaar K) :=
      (integral_const_mul (fc.χ (ξ * v)) (fun y ↦ φ.1 y * fc.χ (ξ * y))).symm
    have h1 : (∫ y, fc.χ (ξ * v) * (φ.1 y * fc.χ (ξ * y)) ∂(TauCeti.localAddHaar K)) =
        ∫ y, φ.1 (y + v) * fc.χ (ξ * (y + v)) ∂(TauCeti.localAddHaar K) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [hφ_inv y, mul_add, AddChar.map_add_eq_mul]
      ring
    calc fc.χ (ξ * v) * I
      _ = fc.χ (ξ * v) * (∫ y, φ.1 y * fc.χ (ξ * y) ∂(TauCeti.localAddHaar K)) := rfl
      _ = ∫ y, fc.χ (ξ * v) * (φ.1 y * fc.χ (ξ * y)) ∂(TauCeti.localAddHaar K) := hmul
      _ = ∫ y, φ.1 (y + v) * fc.χ (ξ * (y + v)) ∂(TauCeti.localAddHaar K) := h1
      _ = ∫ y, φ.1 y * fc.χ (ξ * y) ∂(TauCeti.localAddHaar K) :=
          integral_add_right_eq_self (μ := TauCeti.localAddHaar K)
            (fun y ↦ φ.1 y * fc.χ (ξ * y)) v
      _ = I := rfl
  exact (mul_eq_zero.mp (show (fc.χ (ξ * v) - 1) * I = 0 by linear_combination hshift)).resolve_left
    (sub_ne_zero.mpr hχv_ne)

/-- Low-frequency finite Littlewood--Paley expansion: for $m \le \max(i, 0)$,
$\Delta_m(\mathbf{1}_{z + \mathfrak{P}^i} u) =
\sum_{l = 0}^{\max(i, 0)} \Delta_m(\mathbf{1}_{z + \mathfrak{P}^i} \Delta_l u)$. -/
theorem lpProjFn_cosetLocalize_eq_sum_low (fc : FundamentalChar K) (i : ℤ) (z : K)
    {m : ℕ} (hm : (m : ℤ) ≤ max i 0) (u : DistributionSpace K) (x : K) :
    lpProjFn fc m (cosetLocalize i z u) x =
      ∑ l ∈ Finset.range ((max i 0).toNat + 1),
        lpProjFn fc m (cosetLocalize i z (lpProjDist fc l u)) x := by
  let M : ℕ := (max i 0).toNat
  have hM_eq : (M : ℤ) = max i 0 := Int.toNat_of_nonneg (le_max_right i 0)
  let φ := mulLocallyConstantTest (isLocallyConstant_indicator_coset i z)
    (translateTest x (invFourierTestElem fc (canonicalDyadicElem K m)))
  have hlim := tendsto_partialSum_lpProjDist fc u φ
  have hhigh : ∀ l : ℕ, M + 1 ≤ l → lpProjDist fc l u φ = 0 := by
    intro l hl
    rw [lpProjDist_apply]
    have hmul_zero :
        mulLocallyConstantTest
          (TauCeti.mem_localSchwartz_iff.mp (canonicalDyadic_mem_testSpace K l)).1
          (invFourierTestElem fc φ) = 0 := by
      ext ξ
      rw [mulLocallyConstantTest_apply, coe_invFourierTestElem, Submodule.coe_zero, Pi.zero_apply]
      by_cases hξ : ξ ∈ TauCeti.valuationBall K (-(M : ℤ))
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
        have hnot_s : ξ ∉ TauCeti.valuationSphere K (-((n + 1 : ℕ) : ℤ)) := by
          rw [TauCeti.valuationSphere_eq_sdiff, Set.mem_sdiff, not_and_or]
          right; push Not
          exact valuationBall_antitone_loc (by omega) hξ
        rw [canonicalDyadic_succ, Set.indicator_of_notMem hnot_s, zero_mul]
      · rw [invFourierTest_cosetIndicator_mul_translate_eq_zero fc i z hm x hξ, mul_zero]
    rw [hmul_zero]
    have hft0 : fourierTestElem fc 0 = 0 := by
      ext ξ
      rw [coe_fourierTestElem, fourierTest_def, Submodule.coe_zero, Pi.zero_apply]
      simp
    rw [hft0, map_zero]
  have hev_const :
      Tendsto (fun N : ℕ ↦ (∑ l ∈ Finset.range (N + 1), lpProjDist fc l u) φ)
        atTop (𝓝 (∑ l ∈ Finset.range (M + 1), lpProjDist fc l u φ)) := by
    refine tendsto_atTop_of_eventually_const (i₀ := M) fun N hNM ↦ ?_
    rw [LinearMap.sum_apply, ← Finset.sum_subset (Finset.range_mono (by omega : M + 1 ≤ N + 1))]
    intro l _ hl_not
    rw [Finset.mem_range, not_lt] at hl_not
    exact hhigh l hl_not
  have heq := tendsto_nhds_unique hlim hev_const
  simpa [lpProjFn_def, cosetLocalize_apply, φ] using heq

private lemma lpProjFn_cosetLocalize_lpProjDist_eq_setIntegral (fc : FundamentalChar K)
    (i : ℤ) (z : K) (m l : ℕ) (u : DistributionSpace K) (x : K) :
    lpProjFn fc m (cosetLocalize i z (lpProjDist fc l u)) x =
      ∫ y in (z +ᵥ TauCeti.valuationBall K i),
        lpProjFn fc l u y * invFourierTest fc (canonicalDyadic K m) (y - x)
        ∂(TauCeti.localAddHaar K) := by
  rw [lpProjFn_def, cosetLocalize_apply, ← lpProjFn_represents_lpProjDist,
    ofLocallyIntegrable_apply]
  have hmeas : MeasurableSet (z +ᵥ TauCeti.valuationBall K i) :=
    ((isOpen_valuationBall (K := K) i).vadd z).measurableSet
  rw [← integral_indicator hmeas]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [mulLocallyConstantTest_apply, translateTest_apply, coe_invFourierTestElem,
    coe_canonicalDyadicElem]
  have hneg : y - x = -(x - y) := by abel
  by_cases hy : y ∈ z +ᵥ TauCeti.valuationBall K i
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Pi.one_apply, one_mul, hneg,
      invFourierTest_canonicalDyadic_neg]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul, mul_zero]

private lemma lpProjFn_eq_of_mem_vadd_valuationBall (fc : FundamentalChar K) (l : ℕ)
    (u : DistributionSpace K) {y t : K}
    (ht : t ∈ y +ᵥ TauCeti.valuationBall K (l : ℤ)) :
    lpProjFn fc l u t = lpProjFn fc l u y := by
  rcases ht with ⟨v, hv, rfl⟩
  dsimp only
  rw [vadd_eq_add, lpProjFn_def, lpProjFn_def]
  congr 1
  ext w
  simp only [translateTest_apply, coe_invFourierTestElem, coe_canonicalDyadicElem,
    invFourierTest_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  by_cases hξ : ξ ∈ TauCeti.valuationBall K (-(l : ℤ))
  · have hvξ : (-v) * ξ ∈ TauCeti.valuationBall K 0 := by
      have hmul := TauCeti.mul_mem_valuationBall (TauCeti.neg_mem_valuationBall hv) hξ
      rwa [add_neg_cancel] at hmul
    have harg : (w - (y + v)) * ξ = (w - y) * ξ + (-v) * ξ := by ring
    rw [harg, AddChar.map_add_eq_mul, fc.trivial_on_integer _ hvξ, mul_one]
  · cases l with
    | zero =>
      have hξ0 : ξ ∉ TauCeti.valuationBall K 0 := by simpa using hξ
      rw [canonicalDyadic_zero, Set.indicator_of_notMem hξ0, zero_mul, zero_mul]
    | succ n =>
      have hnot_s : ξ ∉ TauCeti.valuationSphere K (-((n + 1 : ℕ) : ℤ)) := by
        rw [TauCeti.valuationSphere_eq_sdiff]
        exact fun hs ↦ hξ hs.1
      rw [canonicalDyadic_succ, Set.indicator_of_notMem hnot_s, zero_mul, zero_mul]

private lemma enorm_lpProjFn_le_of_mem_vadd_valuationBall_zero (fc : FundamentalChar K)
    {r : ℝ≥0∞} (hr : 0 < r) (l : ℕ) (u : DistributionSpace K) {x y : K}
    (hy : y ∈ x +ᵥ TauCeti.valuationBall K 0) :
    ‖lpProjFn fc l u y‖ₑ ≤
      ENNReal.ofReal (residueCard K ^ ((l : ℝ) * invParam r)) *
        MeasureTheory.eLpNorm ((x +ᵥ TauCeti.valuationBall K 0).indicator (lpProjFn fc l u))
          r (TauCeti.localAddHaar K) := by
  let μ := TauCeti.localAddHaar K
  let Bl : Set K := y +ᵥ TauCeti.valuationBall K (l : ℤ)
  let B0 : Set K := x +ᵥ TauCeti.valuationBall K 0
  have hBl_meas : MeasurableSet Bl := ((isOpen_valuationBall (K := K) (l : ℤ)).vadd y).measurableSet
  have hBl_sub : Bl ⊆ B0 := by
    rintro t ⟨v, hv, hvt⟩
    rcases hy with ⟨w, hw, hyw⟩
    dsimp only at hvt hyw
    rw [vadd_eq_add] at hvt hyw
    refine ⟨w + v, TauCeti.add_mem_valuationBall hw
      (valuationBall_antitone_loc (by omega : (0 : ℤ) ≤ (l : ℤ)) hv), ?_⟩
    dsimp only
    rw [vadd_eq_add, ← hvt, ← hyw, add_assoc]
  have hBl_vol : μ Bl = ENNReal.ofReal (residueCard K ^ (-(l : ℝ))) := by
    dsimp only [Bl]
    have hcard_pos : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) := by
      exact_mod_cast (Nat.card_pos : 0 < Nat.card 𝓀[K])
    rw [measure_vadd, TauCeti.localAddHaar_valuationBall, residueCard_def, ENNReal.zpow_neg,
      zpow_natCast, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast,
      ENNReal.ofReal_inv_of_pos (pow_pos hcard_pos l),
      ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hBl_ne_zero : μ Bl ≠ 0 := by
    rw [hBl_vol]
    exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (residueCard_pos K) _)).ne'
  have hBl_ne_top : μ Bl ≠ ⊤ := by
    rw [hBl_vol]
    exact ENNReal.ofReal_ne_top
  have hpt (t : K) :
      ‖Bl.indicator (fun _ ↦ lpProjFn fc l u y) t‖ₑ ≤ ‖B0.indicator (lpProjFn fc l u) t‖ₑ := by
    by_cases ht : t ∈ Bl
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hBl_sub ht),
        lpProjFn_eq_of_mem_vadd_valuationBall fc l u ht]
    · rw [Set.indicator_of_notMem ht, eNorm_zero]
      exact zero_le
  have hmono :
      MeasureTheory.eLpNorm (Bl.indicator (fun _ ↦ lpProjFn fc l u y)) r μ ≤
        MeasureTheory.eLpNorm (B0.indicator (lpProjFn fc l u)) r μ :=
    MeasureTheory.eLpNorm_mono_eNorm
      (aestronglyMeasurable_const (μ := μ) |>.indicator hBl_meas) hpt
  rw [MeasureTheory.eLpNorm_indicator_const' hBl_meas.nullMeasurableSet hBl_ne_zero hr.ne',
    hBl_vol, one_div, ← ENNReal.toReal_inv, ← invParam_def,
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (residueCard_pos K) _),
    ← Real.rpow_mul (residueCard_pos K).le] at hmono
  have hmul := mul_le_mul_right hmono (ENNReal.ofReal (residueCard K ^ ((l : ℝ) * invParam r)))
  rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg (residueCard_pos K).le _),
    ← Real.rpow_add (residueCard_pos K)] at hmul
  have hexp : (l : ℝ) * invParam r + -(l : ℝ) * invParam r = 0 := by ring
  rw [hexp, Real.rpow_zero, ENNReal.ofReal_one, mul_one] at hmul
  exact hmul

private lemma enorm_lpProjFn_cosetLocalize_lpProjDist_le (fc : FundamentalChar K)
    {r : ℝ≥0∞} (hr : 0 < r) (i : ℤ) (z : K) (m l : ℕ) (u : DistributionSpace K) (x : K) :
    ‖lpProjFn fc m (cosetLocalize i z (lpProjDist fc l u)) x‖ₑ ≤
      (z +ᵥ TauCeti.valuationBall K (min i 0)).indicator (fun _ ↦ 1) x *
        ENNReal.ofReal (residueCard K ^ ((m : ℝ) + (l : ℝ) * invParam r)) *
        MeasureTheory.eLpNorm ((x +ᵥ TauCeti.valuationBall K 0).indicator (lpProjFn fc l u))
          r (TauCeti.localAddHaar K) := by
  let μ := TauCeti.localAddHaar K
  let Pi_set : Set K := z +ᵥ TauCeti.valuationBall K i
  let Pov : Set K := z +ᵥ TauCeti.valuationBall K (min i 0)
  let B0 : Set K := x +ᵥ TauCeti.valuationBall K 0
  have hB0_meas : MeasurableSet B0 := ((isOpen_valuationBall (K := K) 0).vadd x).measurableSet
  by_cases hx : x ∈ Pov
  · rw [Set.indicator_of_mem hx, one_mul, lpProjFn_cosetLocalize_lpProjDist_eq_setIntegral]
    let C : ℝ≥0∞ :=
      ENNReal.ofReal (residueCard K ^ ((m : ℝ) + (l : ℝ) * invParam r)) *
        MeasureTheory.eLpNorm (B0.indicator (lpProjFn fc l u)) r μ
    have hpt (y : K) :
        ‖lpProjFn fc l u y * invFourierTest fc (canonicalDyadic K m) (y - x)‖ₑ ≤
          B0.indicator (fun _ ↦ C) y := by
      by_cases hy : y ∈ B0
      · rw [Set.indicator_of_mem hy, eNorm_mul]
        have h1 := enorm_lpProjFn_le_of_mem_vadd_valuationBall_zero fc hr l u hy
        have h2 : ‖invFourierTest fc (canonicalDyadic K m) (y - x)‖ₑ ≤
            ENNReal.ofReal (residueCard K ^ (m : ℝ)) := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (norm_invFourierTest_canonicalDyadic_le fc m (y - x))
        calc ‖lpProjFn fc l u y‖ₑ * ‖invFourierTest fc (canonicalDyadic K m) (y - x)‖ₑ
          _ ≤ (ENNReal.ofReal (residueCard K ^ ((l : ℝ) * invParam r)) *
                MeasureTheory.eLpNorm (B0.indicator (lpProjFn fc l u)) r μ) *
                ENNReal.ofReal (residueCard K ^ (m : ℝ)) := mul_le_mul' h1 h2
          _ = (ENNReal.ofReal (residueCard K ^ (m : ℝ)) *
                ENNReal.ofReal (residueCard K ^ ((l : ℝ) * invParam r))) *
                MeasureTheory.eLpNorm (B0.indicator (lpProjFn fc l u)) r μ := by ring
          _ = C := by
                dsimp only [C]
                rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (residueCard_pos K).le _),
                  ← Real.rpow_add (residueCard_pos K)]
      · have hyx : y - x ∉ TauCeti.valuationBall K 0 := fun h ↦
          hy ⟨y - x, h, by simp⟩
        have hnot_max : y - x ∉ TauCeti.valuationBall K (max ((m : ℤ) - 1) 0) := fun h ↦
          hyx (valuationBall_antitone_loc (by omega) h)
        rw [Set.indicator_of_notMem hy,
          invFourierTest_canonicalDyadic_eq_zero_of_notMem fc m hnot_max, mul_zero, eNorm_zero]
    calc ‖∫ y in Pi_set,
            lpProjFn fc l u y * invFourierTest fc (canonicalDyadic K m) (y - x) ∂μ‖ₑ
      _ ≤ ∫⁻ y in Pi_set,
            ‖lpProjFn fc l u y * invFourierTest fc (canonicalDyadic K m) (y - x)‖ₑ ∂μ :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ y,
            ‖lpProjFn fc l u y * invFourierTest fc (canonicalDyadic K m) (y - x)‖ₑ ∂μ :=
          setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ y, B0.indicator (fun _ ↦ C) y ∂μ := lintegral_mono hpt
      _ = C := by
          rw [lintegral_indicator_const hB0_meas]
          have hvol : μ B0 = 1 := by
            dsimp only [B0]
            rw [measure_vadd, TauCeti.localAddHaar_valuationBall, neg_zero, zpow_zero]
          rw [hvol, mul_one]
  · rw [Set.indicator_of_notMem hx, zero_mul, zero_mul, nonpos_iff_eq_zero, eNorm_eq_zero,
      lpProjFn_cosetLocalize_lpProjDist_eq_setIntegral]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    have hyx : y - x ∉ TauCeti.valuationBall K 0 := by
      intro hyx0
      apply hx
      change x ∈ z +ᵥ TauCeti.valuationBall K (min i 0)
      rcases hy with ⟨b, hb, rfl⟩
      dsimp only at hyx0 ⊢
      rw [vadd_eq_add] at hyx0
      rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
      have heq : -z + x = b + (-(z + b - x)) := by abel
      rw [heq]
      exact TauCeti.add_mem_valuationBall
        (valuationBall_antitone_loc (min_le_left i 0) hb)
        (TauCeti.neg_mem_valuationBall
          (valuationBall_antitone_loc (min_le_right i 0) hyx0))
    have hnot_max : y - x ∉ TauCeti.valuationBall K (max ((m : ℤ) - 1) 0) := fun h ↦
      hyx (valuationBall_antitone_loc (by omega) h)
    rw [invFourierTest_canonicalDyadic_eq_zero_of_notMem fc m hnot_max, mul_zero]

/-- Pairwise frequency-block $\ell^r(L^r(K))$ localization estimate across cosets:
$\| (\| \Delta_m(\mathbf{1}_{\mathfrak{P}^{k,i}} \Delta_l u) \|_{L^r(K)})_{k \in \mathbb{N}_0}
\|_{\ell^r} \le N_{\mathrm{ov}}^{1/r} q^{m + l/r} \|\Delta_l u\|_{L^r(K)}$. -/
theorem eLpNorm_lpProjFn_cosetLocalize_lpProjDist_count_le (fc : FundamentalChar K)
    {r : ℝ≥0∞} (hr : 0 < r) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (i : ℤ) (m l : ℕ)
    (u : DistributionSpace K) :
    MeasureTheory.eLpNorm
        (fun k : ℕ ↦
          MeasureTheory.eLpNorm
            (lpProjFn fc m (cosetLocalize i (cosetReps ϖ hϖ i k) (lpProjDist fc l u)))
            r (TauCeti.localAddHaar K))
        r Measure.count ≤
      ENNReal.ofReal
          (((max 1 (Nat.card 𝓀[K] ^ (i - min i 0).toNat) : ℕ) : ℝ) ^ invParam r *
            residueCard K ^ ((m : ℝ) + (l : ℝ) * invParam r)) *
        MeasureTheory.eLpNorm (lpProjFn fc l u) r (TauCeti.localAddHaar K) := by
  let μ := TauCeti.localAddHaar K
  let N_ov : ℕ := max 1 (Nat.card 𝓀[K] ^ (i - min i 0).toNat)
  have hN_pos : (0 : ℝ) < (N_ov : ℝ) := by
    dsimp only [N_ov]
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
  by_cases hr_top : r = ⊤
  · subst hr_top
    rw [MeasureTheory.eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable,
      MeasureTheory.eLpNormEssSup_count]
    simp only [eNorm_eq_self, invParam_top, mul_zero, add_zero, Real.rpow_zero, one_mul]
    refine iSup_le fun k ↦ ?_
    rw [MeasureTheory.eLpNorm_exponent_top (continuous_lpProjFn fc m _).aestronglyMeasurable,
      MeasureTheory.eLpNormEssSup_eq_essSup_eNorm]
    refine essSup_le_of_ae_le _ (Filter.Eventually.of_forall fun x ↦ ?_)
    refine (enorm_lpProjFn_cosetLocalize_lpProjDist_le fc (by simp : (0 : ℝ≥0∞) < ⊤) i
      (cosetReps ϖ hϖ i k) m l u x).trans ?_
    simp only [invParam_top, mul_zero, add_zero]
    have hind_le :
        (cosetReps ϖ hϖ i k +ᵥ TauCeti.valuationBall K (min i 0)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ≤
          1 := by
      by_cases hx : x ∈ cosetReps ϖ hϖ i k +ᵥ TauCeti.valuationBall K (min i 0) <;> simp [hx]
    have hloc_le :
        MeasureTheory.eLpNorm ((x +ᵥ TauCeti.valuationBall K 0).indicator (lpProjFn fc l u)) ⊤ μ ≤
          MeasureTheory.eLpNorm (lpProjFn fc l u) ⊤ μ := by
      refine MeasureTheory.eLpNorm_mono_eNorm
        ((continuous_lpProjFn fc l u).aestronglyMeasurable (μ := μ) |>.indicator
          ((isOpen_valuationBall (K := K) 0).vadd x).measurableSet) fun t ↦ ?_
      by_cases ht : t ∈ x +ᵥ TauCeti.valuationBall K 0
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht, eNorm_zero]
        exact zero_le
    calc (cosetReps ϖ hϖ i k +ᵥ TauCeti.valuationBall K (min i 0)).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) x *
          ENNReal.ofReal (residueCard K ^ (m : ℝ)) *
          MeasureTheory.eLpNorm ((x +ᵥ TauCeti.valuationBall K 0).indicator (lpProjFn fc l u)) ⊤ μ
      _ ≤ 1 * ENNReal.ofReal (residueCard K ^ (m : ℝ)) *
            MeasureTheory.eLpNorm (lpProjFn fc l u) ⊤ μ :=
          mul_le_mul' (mul_le_mul_left hind_le _) hloc_le
      _ = ENNReal.ofReal (residueCard K ^ (m : ℝ)) *
            MeasureTheory.eLpNorm (lpProjFn fc l u) ⊤ μ := by rw [one_mul]
  · have hr0 : r ≠ 0 := hr.ne'
    set ρ : ℝ := r.toReal
    have hρ_pos : 0 < ρ := ENNReal.toReal_pos hr0 hr_top
    have hB0_meas (x : K) : MeasurableSet (x +ᵥ TauCeti.valuationBall K 0) :=
      ((isOpen_valuationBall (K := K) 0).vadd x).measurableSet
    let C₀ : ℝ := residueCard K ^ ((m : ℝ) + (l : ℝ) * invParam r)
    have hC₀_pos : 0 < C₀ := Real.rpow_pos_of_pos (residueCard_pos K) _
    have hpt_rpow (k : ℕ) (x : K) :
        ‖lpProjFn fc m (cosetLocalize i (cosetReps ϖ hϖ i k) (lpProjDist fc l u)) x‖ₑ ^ ρ ≤
          (cosetReps ϖ hϖ i k +ᵥ TauCeti.valuationBall K (min i 0)).indicator (fun _ ↦ 1) x *
            ENNReal.ofReal (C₀ ^ ρ) *
            ∫⁻ t in (x +ᵥ TauCeti.valuationBall K 0), ‖lpProjFn fc l u t‖ₑ ^ ρ ∂μ := by
      have h1 := ENNReal.rpow_le_rpow
        (enorm_lpProjFn_cosetLocalize_lpProjDist_le fc hr i (cosetReps ϖ hϖ i k) m l u x)
        hρ_pos.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hρ_pos.le,
        ENNReal.mul_rpow_of_nonneg _ _ hρ_pos.le,
        ENNReal.ofReal_rpow_of_pos hC₀_pos] at h1
      have hind_pow :
          ((cosetReps ϖ hϖ i k +ᵥ TauCeti.valuationBall K (min i 0)).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) x) ^ ρ =
            (cosetReps ϖ hϖ i k +ᵥ TauCeti.valuationBall K (min i 0)).indicator (fun _ ↦ 1) x := by
        by_cases hx : x ∈ cosetReps ϖ hϖ i k +ᵥ TauCeti.valuationBall K (min i 0)
        · simp [hx]
        · rw [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hρ_pos]
      have hloc_pow :
          (MeasureTheory.eLpNorm
            ((x +ᵥ TauCeti.valuationBall K 0).indicator (lpProjFn fc l u)) r μ) ^ ρ =
            ∫⁻ t in (x +ᵥ TauCeti.valuationBall K 0), ‖lpProjFn fc l u t‖ₑ ^ ρ ∂μ := by
        rw [MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict (hB0_meas x).nullMeasurableSet,
          MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top
            (continuous_lpProjFn fc l u).aestronglyMeasurable,
          ← ENNReal.rpow_mul, one_div_mul_cancel hρ_pos.ne', ENNReal.rpow_one]
      rw [hind_pow, hloc_pow] at h1
      exact h1
    have hsum_lint :
        (∑' k : ℕ, (MeasureTheory.eLpNorm
            (lpProjFn fc m (cosetLocalize i (cosetReps ϖ hϖ i k) (lpProjDist fc l u))) r μ) ^ ρ) ≤
          ENNReal.ofReal ((N_ov : ℝ) * C₀ ^ ρ) * ∫⁻ t, ‖lpProjFn fc l u t‖ₑ ^ ρ ∂μ := by
      have hterm_eq (k : ℕ) :
          (MeasureTheory.eLpNorm
              (lpProjFn fc m (cosetLocalize i (cosetReps ϖ hϖ i k) (lpProjDist fc l u))) r μ) ^ ρ =
            ∫⁻ x, ‖lpProjFn fc m
              (cosetLocalize i (cosetReps ϖ hϖ i k) (lpProjDist fc l u)) x‖ₑ ^ ρ ∂μ := by
        rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top
              (continuous_lpProjFn fc m _).aestronglyMeasurable,
          ← ENNReal.rpow_mul, one_div_mul_cancel hρ_pos.ne', ENNReal.rpow_one]
      simp_rw [hterm_eq]
      have hmeas_term (k : ℕ) :
          Measurable fun x ↦ ‖lpProjFn fc m
            (cosetLocalize i (cosetReps ϖ hϖ i k) (lpProjDist fc l u)) x‖ₑ ^ ρ :=
        ((continuous_lpProjFn fc m _).measurable.eNorm).pow_const ρ
      rw [← lintegral_tsum fun k ↦ (hmeas_term k).aemeasurable]
      have hH_meas : Measurable (fun t : K ↦ ‖lpProjFn fc l u t‖ₑ ^ ρ) :=
        ((continuous_lpProjFn fc l u).measurable.eNorm).pow_const ρ
      have hinner_meas :
          Measurable fun x : K ↦
            ∫⁻ t in (x +ᵥ TauCeti.valuationBall K 0), ‖lpProjFn fc l u t‖ₑ ^ ρ ∂μ := by
        let S₀ : Set (K × K) := {p : K × K | p.2 - p.1 ∈ TauCeti.valuationBall K 0}
        have hrew : (fun x : K ↦
            ∫⁻ t in (x +ᵥ TauCeti.valuationBall K 0), ‖lpProjFn fc l u t‖ₑ ^ ρ ∂μ) =
            fun x : K ↦ ∫⁻ t,
              S₀.indicator (fun p ↦ ‖lpProjFn fc l u p.2‖ₑ ^ ρ) (x, t) ∂μ := by
          ext x
          rw [← lintegral_indicator (hB0_meas x)]
          refine lintegral_congr fun t ↦ ?_
          by_cases ht : t ∈ x +ᵥ TauCeti.valuationBall K 0
          · have hsub : (x, t) ∈ S₀ := by
              rcases ht with ⟨v, hv, rfl⟩
              simpa [S₀] using hv
            rw [Set.indicator_of_mem ht, Set.indicator_of_mem hsub]
          · have hnot_sub : (x, t) ∉ S₀ := fun h ↦ ht ⟨t - x, h, by simp⟩
            rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hnot_sub]
        rw [hrew]
        have hset_meas : MeasurableSet S₀ :=
          (isOpen_valuationBall (K := K) 0).measurableSet.preimage
            (continuous_snd.sub continuous_fst).measurable
        exact (hH_meas.comp measurable_snd).indicator hset_meas |>.lintegral_prod_right'
      have hsum_x (x : K) :
          (∑' k : ℕ, ‖lpProjFn fc m
              (cosetLocalize i (cosetReps ϖ hϖ i k) (lpProjDist fc l u)) x‖ₑ ^ ρ) ≤
            ENNReal.ofReal ((N_ov : ℝ) * C₀ ^ ρ) *
              ∫⁻ t in (x +ᵥ TauCeti.valuationBall K 0), ‖lpProjFn fc l u t‖ₑ ^ ρ ∂μ := by
        calc (∑' k : ℕ, ‖lpProjFn fc m
                (cosetLocalize i (cosetReps ϖ hϖ i k) (lpProjDist fc l u)) x‖ₑ ^ ρ)
          _ ≤ ∑' k : ℕ,
                ((cosetReps ϖ hϖ i k +ᵥ TauCeti.valuationBall K (min i 0)).indicator
                  (fun _ ↦ 1) x *
                  (ENNReal.ofReal (C₀ ^ ρ) *
                    ∫⁻ t in (x +ᵥ TauCeti.valuationBall K 0), ‖lpProjFn fc l u t‖ₑ ^ ρ ∂μ)) :=
              tsum_le_tsum fun k ↦ (hpt_rpow k x).trans_eq (mul_assoc _ _ _)
          _ = (∑' k : ℕ,
                (cosetReps ϖ hϖ i k +ᵥ TauCeti.valuationBall K (min i 0)).indicator
                  (fun _ ↦ 1) x) *
                (ENNReal.ofReal (C₀ ^ ρ) *
                  ∫⁻ t in (x +ᵥ TauCeti.valuationBall K 0), ‖lpProjFn fc l u t‖ₑ ^ ρ ∂μ) :=
              ENNReal.tsum_mul_right
          _ ≤ (N_ov : ℝ≥0∞) *
                (ENNReal.ofReal (C₀ ^ ρ) *
                  ∫⁻ t in (x +ᵥ TauCeti.valuationBall K 0), ‖lpProjFn fc l u t‖ₑ ^ ρ ∂μ) := by
              refine mul_le_mul_left ?_ _
              exact_mod_cast tsum_indicator_cosetReps_vadd_valuationBall_le ϖ hϖ (min i 0) i x
          _ = ENNReal.ofReal ((N_ov : ℝ) * C₀ ^ ρ) *
                ∫⁻ t in (x +ᵥ TauCeti.valuationBall K 0), ‖lpProjFn fc l u t‖ₑ ^ ρ ∂μ := by
              rw [← mul_assoc, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      have htonelli :
          (∫⁻ x, ∫⁻ t in (x +ᵥ TauCeti.valuationBall K 0), ‖lpProjFn fc l u t‖ₑ ^ ρ ∂μ ∂μ) =
            ∫⁻ t, ‖lpProjFn fc l u t‖ₑ ^ ρ ∂μ := by
        let S : Set (K × K) := {p : K × K | p.2 - p.1 ∈ TauCeti.valuationBall K 0}
        have hS_meas : MeasurableSet S :=
          (isOpen_valuationBall (K := K) 0).measurableSet.preimage
            (continuous_snd.sub continuous_fst).measurable
        have hF_meas : AEMeasurable (Function.uncurry fun x t : K ↦
            S.indicator (fun p : K × K ↦ ‖lpProjFn fc l u p.2‖ₑ ^ ρ) (x, t)) (μ.prod μ) :=
          ((hH_meas.comp measurable_snd).indicator hS_meas).aemeasurable
        have hlhs_eq :
            (∫⁻ x, ∫⁻ t in (x +ᵥ TauCeti.valuationBall K 0), ‖lpProjFn fc l u t‖ₑ ^ ρ ∂μ ∂μ) =
              ∫⁻ x, ∫⁻ t,
                S.indicator (fun p : K × K ↦ ‖lpProjFn fc l u p.2‖ₑ ^ ρ) (x, t) ∂μ ∂μ := by
          refine lintegral_congr fun x ↦ ?_
          rw [← lintegral_indicator (hB0_meas x)]
          refine lintegral_congr fun t ↦ ?_
          by_cases ht : t ∈ x +ᵥ TauCeti.valuationBall K 0
          · have hsub : (x, t) ∈ S := by
              rcases ht with ⟨v, hv, rfl⟩
              simpa [S] using hv
            rw [Set.indicator_of_mem ht, Set.indicator_of_mem hsub]
          · have hnot_sub : (x, t) ∉ S := fun h ↦ ht ⟨t - x, h, by simp⟩
            rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hnot_sub]
        rw [hlhs_eq, MeasureTheory.lintegral_lintegral_swap hF_meas]
        refine lintegral_congr fun t ↦ ?_
        have hinner_t :
            (∫⁻ x, S.indicator (fun p : K × K ↦ ‖lpProjFn fc l u p.2‖ₑ ^ ρ) (x, t) ∂μ) =
              (∫⁻ x, (t +ᵥ TauCeti.valuationBall K 0).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ) *
                ‖lpProjFn fc l u t‖ₑ ^ ρ := by
          rw [← lintegral_mul_const _
            (measurable_const.indicator ((isOpen_valuationBall (K := K) 0).vadd t).measurableSet)]
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : x ∈ t +ᵥ TauCeti.valuationBall K 0
          · have hmemS : (x, t) ∈ S := by
              rcases hx with ⟨v, hv, rfl⟩
              dsimp only [S]
              rw [Set.mem_ofPred_eq, vadd_eq_add, show t - (t + v) = -v by abel]
              exact TauCeti.neg_mem_valuationBall hv
            rw [Set.indicator_of_mem hmemS, Set.indicator_of_mem hx, one_mul]
          · have hnotS : (x, t) ∉ S := by
              intro hmemS
              apply hx
              refine ⟨x - t, ?_, by simp⟩
              rw [show x - t = -(t - x) by abel]
              exact TauCeti.neg_mem_valuationBall hmemS
            rw [Set.indicator_of_notMem hnotS, Set.indicator_of_notMem hx, zero_mul]
        rw [hinner_t, lintegral_indicator_const
          ((isOpen_valuationBall (K := K) 0).vadd t).measurableSet]
        have hvol_t : μ (t +ᵥ TauCeti.valuationBall K 0) = 1 := by
          rw [measure_vadd, TauCeti.localAddHaar_valuationBall, neg_zero, zpow_zero]
        rw [hvol_t, one_mul, one_mul]
      calc (∫⁻ x, ∑' k : ℕ, ‖lpProjFn fc m
              (cosetLocalize i (cosetReps ϖ hϖ i k) (lpProjDist fc l u)) x‖ₑ ^ ρ ∂μ)
        _ ≤ ∫⁻ x, ENNReal.ofReal ((N_ov : ℝ) * C₀ ^ ρ) *
              ∫⁻ t in (x +ᵥ TauCeti.valuationBall K 0), ‖lpProjFn fc l u t‖ₑ ^ ρ ∂μ ∂μ :=
            lintegral_mono hsum_x
        _ = ENNReal.ofReal ((N_ov : ℝ) * C₀ ^ ρ) *
              ∫⁻ x, ∫⁻ t in (x +ᵥ TauCeti.valuationBall K 0), ‖lpProjFn fc l u t‖ₑ ^ ρ ∂μ ∂μ :=
            lintegral_const_mul _ hinner_meas
        _ = ENNReal.ofReal ((N_ov : ℝ) * C₀ ^ ρ) * ∫⁻ t, ‖lpProjFn fc l u t‖ₑ ^ ρ ∂μ := by
            rw [htonelli]
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top
          Measurable.of_discrete.aestronglyMeasurable,
        MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top
          (continuous_lpProjFn fc l u).aestronglyMeasurable,
        lintegral_count]
    simp only [eNorm_eq_self]
    calc (∑' k : ℕ, (MeasureTheory.eLpNorm
            (lpProjFn fc m (cosetLocalize i (cosetReps ϖ hϖ i k) (lpProjDist fc l u))) r μ) ^ ρ) ^
          (1 / ρ)
      _ ≤ (ENNReal.ofReal ((N_ov : ℝ) * C₀ ^ ρ) * ∫⁻ t, ‖lpProjFn fc l u t‖ₑ ^ ρ ∂μ) ^ (1 / ρ) :=
          ENNReal.rpow_le_rpow hsum_lint (by positivity)
      _ = ENNReal.ofReal ((N_ov : ℝ) ^ invParam r * C₀) *
            (∫⁻ t, ‖lpProjFn fc l u t‖ₑ ^ ρ ∂μ) ^ (1 / ρ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.ofReal_rpow_of_pos (mul_pos hN_pos (Real.rpow_pos_of_pos hC₀_pos _)),
            Real.mul_rpow hN_pos.le (Real.rpow_nonneg hC₀_pos.le _),
            ← Real.rpow_mul hC₀_pos.le, mul_one_div_cancel hρ_pos.ne', Real.rpow_one]
          congr 2
          dsimp only [ρ]
          rw [invParam_def, ENNReal.toReal_inv, one_div]

end CosetLocalizationHelpers

end Papers.arxiv_2111_10741
