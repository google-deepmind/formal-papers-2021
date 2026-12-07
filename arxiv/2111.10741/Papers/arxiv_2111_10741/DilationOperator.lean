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

public import Papers.arxiv_2111_10741.BandLimitedMultiplier
public import Papers.arxiv_2111_10741.LittlewoodPaley

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Support
import Papers.arxiv_2111_10741.FrequencySeries

/-!
# Dilation Operators in Besov Spaces over Local Fields (`Theorem 3.1` and `Theorem 1.1`)

This module formalizes Section 3 (`Theorem 3.1`, `main.tex` lines 555--674) and
Introduction `Theorem 1.1` (`main.tex` lines 262--274) of Ashraf and Jahan (`arXiv:2111.10741`),
establishing the boundedness and growth rate of the dilation operator $(T_k f)(x) =
f(\mathfrak{p}^{-k} x)$ on non-homogeneous Besov spaces $B_{rt}^s(K)$ over a nonarchimedean
local field $K$ for all $0 < r, t \le \infty$, $s > \sigma_r = \max(\frac{1}{r} - 1, 0)$, and
$k \ge 1$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_10741.fourierDist_dilateDist`: distributional Fourier scaling
  $\mathcal{F}(T_k u) = q^{-k} T_{-k}(\mathcal{F} u)$.
* `Papers.arxiv_2111_10741.lpProjFn_dilateDist`,
  `Papers.arxiv_2111_10741.lpProjFn_dilateDist_high`,
  `Papers.arxiv_2111_10741.eLpNorm_lpProjFn_dilateDist_high`: Littlewood--Paley scaling
  identity and high-frequency shift (`j ≥ k + 1`).
* `Papers.arxiv_2111_10741.lpProjFn_dilateDist_low_ae_eq_fourierMultiplierFn`,
  `Papers.arxiv_2111_10741.eLpNorm_lpProjFn_dilateDist_zero_le`,
  `Papers.arxiv_2111_10741.eLpNorm_lpProjFn_dilateDist_succ_le`: low-frequency multiplier
  representation (`0 ≤ j ≤ k`) and $L^r(K)$ estimates via band-limited Fourier multipliers.
* `Papers.arxiv_2111_10741.dilationOperator_besovENorm_bound`,
  `Papers.arxiv_2111_10741.dilationOperator_besovNorm_bound`: boundedness of $T_k$ on
  $B_{rt}^s(K)$ (`Theorem 3.1`).
* `Papers.arxiv_2111_10741.dilationOperator_besovNorm_ofLocallyIntegrable`: specialization to
  regular distributions $u = \Lambda_f$ with $(T_k f)(x) = f(\mathfrak{p}^{-k} x)$
  (`Theorem 1.1`).

## Source correspondence

* `main.tex` (`arXiv:2111.10741`):
  - `Section 3` (lines 577--583): `fourierDist_dilateDist`.
  - `Section 3` (`Eq. (3.2)`, lines 586--608): `lpProjFn_dilateDist`,
    `lpProjFn_dilateDist_high`, `eLpNorm_lpProjFn_dilateDist_high`.
  - `Section 3` (`Eq. (3.5)`--`Eq. (3.9)`,
    lines 610--667): `lpProjFn_dilateDist_low_ae_eq_fourierMultiplierFn`,
    `eLpNorm_lpProjFn_dilateDist_zero_le`, `eLpNorm_lpProjFn_dilateDist_succ_le`.
  - `Section 3` (`Theorem 3.1`, lines 559--565) and `Section 1` (`Theorem 1.1`,
    lines 268--274): `dilationOperator_besovENorm_bound`, `dilationOperator_besovNorm_bound`,
    `dilationOperator_besovNorm_ofLocallyIntegrable`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2111_10741

section DilationOperators

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-! ### Private Local-Constancy, Support, and Measure Helpers -/

omit [MeasurableSpace K] [BorelSpace K] in
private lemma valuationBall_antitone_dil : Antitone (TauCeti.valuationBall K) :=
  fun _ _ hmn _ hx ↦ hx.elim Or.inl fun h ↦ Or.inr ((WithZero.exp_le_exp.mpr hmn).trans h)

omit [MeasurableSpace K] [BorelSpace K] in
private lemma exists_valuationBall_subset_nhds_zero {U : Set K} (hU : U ∈ 𝓝 (0 : K)) :
    ∃ m : ℤ, TauCeti.valuationBall K m ⊆ U := by
  let e : K ≃ₜ (Fin 1 → K) := (Homeomorph.funUnique (Fin 1) K).symm
  obtain ⟨m, hm⟩ := TauCeti.exists_localLatticeBox_subset_of_mem_nhds_zero
    (e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa [e] using hU))
  exact ⟨m, fun x hx ↦ by simpa [e] using hm (TauCeti.mem_localLatticeBox_iff.mpr fun _ ↦ hx)⟩

omit [MeasurableSpace K] [BorelSpace K] in
private lemma exists_valuationBall_invariant_test {φ : K → ℂ} (hφ : φ ∈ TestSpace K) :
    ∃ m : ℤ, ∀ (z : K) {u : K}, u ∈ TauCeti.valuationBall K m → φ (z + u) = φ z := by
  classical
  rcases TauCeti.mem_localSchwartz_iff.mp hφ with ⟨hφ_lc, hφ_supp⟩
  have hconst_nhds (z : K) : ∃ m : ℤ, ∀ u ∈ TauCeti.valuationBall K m, φ (z + u) = φ z := by
    have hev : {y : K | φ y = φ z} ∈ 𝓝 (z + 0) := by
      rw [add_zero]; exact hφ_lc.eventually_eq z
    have hcont : ContinuousAt (fun u : K ↦ z + u) 0 :=
      (continuous_const.add continuous_id).continuousAt
    obtain ⟨m, hm⟩ := exists_valuationBall_subset_nhds_zero (hcont.preimage_mem_nhds hev)
    exact ⟨m, fun u hu ↦ hm hu⟩
  choose m hm using hconst_nhds
  obtain ⟨t₀, -, ht₀_cov⟩ := hφ_supp.isCompact.elim_nhds_subcover
    (fun z ↦ z +ᵥ TauCeti.valuationBall K (m z)) fun z _ ↦
    ((isOpen_valuationBall (m z)).vadd z).mem_nhds ⟨0, TauCeti.zero_mem_valuationBall _, add_zero z⟩
  let n : ℤ := (insert (0 : K) t₀).sup' (Finset.insert_nonempty _ t₀) m
  refine ⟨n, fun z {u} hu ↦ ?_⟩
  by_cases hz_cov : ∃ w ∈ t₀, z ∈ w +ᵥ TauCeti.valuationBall K (m w)
  · rcases hz_cov with ⟨w, hw, v, hv, rfl⟩
    have hu_mw : u ∈ TauCeti.valuationBall K (m w) :=
      valuationBall_antitone_dil (Finset.le_sup' m (Finset.mem_insert_of_mem hw)) hu
    dsimp only; rw [vadd_eq_add, add_assoc]
    rw [hm w (v + u) (TauCeti.add_mem_valuationBall hv hu_mw), hm w v hv]
  · have hz0 : φ z = 0 := by_contra fun hfz ↦ by
      rcases mem_iUnion₂.mp (ht₀_cov (subset_tsupport φ hfz)) with ⟨w, hw, hzw⟩
      exact hz_cov ⟨w, hw, hzw⟩
    have hzu0 : φ (z + u) = 0 := by_contra fun hfzu ↦ by
      rcases mem_iUnion₂.mp (ht₀_cov (subset_tsupport φ hfzu)) with ⟨w, hw, v, hv, hwv⟩
      have hu_mw : u ∈ TauCeti.valuationBall K (m w) :=
        valuationBall_antitone_dil (Finset.le_sup' m (Finset.mem_insert_of_mem hw)) hu
      refine hz_cov ⟨w, hw, v - u, ?_, ?_⟩
      · rw [sub_eq_add_neg]
        exact TauCeti.add_mem_valuationBall hv (TauCeti.neg_mem_valuationBall hu_mw)
      · dsimp only at hwv ⊢; rw [vadd_eq_add] at hwv ⊢
        calc w + (v - u) = (w + v) - u := by abel
          _ = (z + u) - u := by rw [hwv]
          _ = z := by abel
    rw [hzu0, hz0]

omit [MeasurableSpace K] [BorelSpace K] in
private lemma isLocallyConstant_eval_translateTest (u : DistributionSpace K) (η : TestSpace K) :
    IsLocallyConstant (fun y : K ↦ u (translateTest y η)) := by
  obtain ⟨m, hm⟩ := exists_valuationBall_invariant_test η.2
  rw [IsLocallyConstant.iff_eventually_eq]
  intro y₀
  filter_upwards [((isOpen_valuationBall m).vadd y₀).mem_nhds
    ⟨0, TauCeti.zero_mem_valuationBall _, by simp⟩] with y ⟨v, hv, hyv⟩
  have hy_eq : y = y₀ + v := by
    have := hyv; dsimp only at this; rw [vadd_eq_add] at this; exact this.symm
  have heq : translateTest y η = translateTest y₀ η := by
    ext t
    rw [translateTest_apply, translateTest_apply, hy_eq,
      show t - (y₀ + v) = (t - y₀) + (-v) by abel]
    exact hm (t - y₀) (TauCeti.neg_mem_valuationBall hv)
  rw [heq]

private lemma isLocallyConstant_fourierMultiplierFn (N : ℕ) (mHat f : K → ℂ) :
    IsLocallyConstant (fourierMultiplierFn N mHat f) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x₀
  filter_upwards [((isOpen_valuationBall (N : ℤ)).vadd x₀).mem_nhds
    ⟨0, TauCeti.zero_mem_valuationBall _, by simp⟩] with x ⟨v, hv, hxv⟩
  have hx_eq : x = x₀ + v := by
    have := hxv; dsimp only at this; rw [vadd_eq_add] at this; exact this.symm
  rw [fourierMultiplierFn_def, fourierMultiplierFn_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  congr 1
  rw [multiplierKernel_def, multiplierKernel_def]
  congr 1
  have hvadd : (x - t) +ᵥ TauCeti.valuationBall K (N : ℤ) =
      (x₀ - t) +ᵥ TauCeti.valuationBall K (N : ℤ) := by
    ext y
    simp only [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, hx_eq]
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · rw [show -(x₀ - t) + y = v + (-(x₀ + v - t) + y) by abel]
      exact TauCeti.add_mem_valuationBall hv hy
    · rw [show -(x₀ + v - t) + y = (-v) + (-(x₀ - t) + y) by abel]
      exact TauCeti.add_mem_valuationBall (TauCeti.neg_mem_valuationBall hv) hy
  rw [hvadd]

private lemma integral_mul_left_localAddHaar_dil (u : Kˣ) (f : K → ℂ) :
    ∫ x, f ((u : K) * x) ∂(TauCeti.localAddHaar K) =
      (localAbs K ((u⁻¹ : Kˣ) : K) : ℂ) * ∫ y, f y ∂(TauCeti.localAddHaar K) := by
  let e : K ≃ₜ K := Homeomorph.mulLeft₀ (u : K) u.ne_zero
  change ∫ x, f (e x) ∂(TauCeti.localAddHaar K) = _
  rw [← e.measurableEmbedding.integral_map, map_mulLeft_localAddHaar, integral_smul_measure,
    ENNReal.toReal_ofReal (localAbs_nonneg K _), Complex.real_smul]

omit [MeasurableSpace K] [BorelSpace K] in
private lemma dilateFn_canonicalDyadic_neg (ϖ : Kˣ) (m : ℤ) (j : ℕ) (ξ : K) :
    dilateFn ϖ m (canonicalDyadic K j) (-ξ) = dilateFn ϖ m (canonicalDyadic K j) ξ := by
  rw [dilateFn_apply, dilateFn_apply, mul_neg]
  cases j with
  | zero =>
    rw [canonicalDyadic_zero]
    by_cases h : (((ϖ ^ (-m : ℤ) : Kˣ) : K) * ξ) ∈ TauCeti.valuationBall K 0
    · rw [Set.indicator_of_mem (TauCeti.neg_mem_valuationBall h), Set.indicator_of_mem h]; rfl
    · rw [Set.indicator_of_notMem fun hn ↦ h (by simpa using TauCeti.neg_mem_valuationBall hn),
        Set.indicator_of_notMem h]
  | succ n =>
    rw [canonicalDyadic_succ]
    have hmem : -(((ϖ ^ (-m : ℤ) : Kˣ) : K) * ξ) ∈
        TauCeti.valuationSphere K (-((n + 1 : ℕ) : ℤ)) ↔
        (((ϖ ^ (-m : ℤ) : Kˣ) : K) * ξ) ∈ TauCeti.valuationSphere K (-((n + 1 : ℕ) : ℤ)) := by
      have hneg_abs : TauCeti.normalizedAbsoluteValue K (-(((ϖ ^ (-m : ℤ) : Kˣ) : K) * ξ)) =
          TauCeti.normalizedAbsoluteValue K (((ϖ ^ (-m : ℤ) : Kˣ) : K) * ξ) :=
        NNRat.cast_injective (α := ℝ) (by simpa only [localAbs_def] using localAbs_neg K _)
      rw [TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq,
        TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq, hneg_abs]
    by_cases h : (((ϖ ^ (-m : ℤ) : Kˣ) : K) * ξ) ∈ TauCeti.valuationSphere K (-((n + 1 : ℕ) : ℤ))
    · rw [Set.indicator_of_mem (hmem.mpr h), Set.indicator_of_mem h]; rfl
    · rw [Set.indicator_of_notMem (mt hmem.mp h), Set.indicator_of_notMem h]

private lemma invFourierTest_dilateFn_canonicalDyadic_neg (fc : FundamentalChar K) (ϖ : Kˣ)
    (m : ℤ) (j : ℕ) (x : K) :
    invFourierTest fc (dilateFn ϖ m (canonicalDyadic K j)) (-x) =
      invFourierTest fc (dilateFn ϖ m (canonicalDyadic K j)) x := by
  rw [invFourierTest_def, invFourierTest_def, ← integral_neg_eq_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [dilateFn_canonicalDyadic_neg, show (-x) * (-ξ) = x * ξ by ring]

private lemma lpProjDist_zero_fourierTestElem_eq_zero (fc : FundamentalChar K)
    (u : DistributionSpace K) {φ : TestSpace K}
    (hdisj : Disjoint (tsupport φ.1) (TauCeti.valuationBall K 0)) :
    lpProjDist fc 0 u (fourierTestElem fc φ) = 0 := by
  rw [lpProjDist_apply, invFourierTestElem_fourierTestElem]
  have hzero_test : mulLocallyConstantTest
      (TauCeti.mem_localSchwartz_iff.mp (canonicalDyadic_mem_testSpace K 0)).1 φ = 0 := by
    ext ξ
    rw [mulLocallyConstantTest_apply, Submodule.coe_zero, Pi.zero_apply, canonicalDyadic_zero]
    by_cases hξ : ξ ∈ TauCeti.valuationBall K 0
    · have hφ_zero : φ.1 ξ = 0 := image_eq_zero_of_notMem_tsupport
        (Set.disjoint_right.mp hdisj hξ)
      rw [hφ_zero, mul_zero]
    · rw [Set.indicator_of_notMem hξ, zero_mul]
  have hfourier_zero : fourierTestElem fc 0 = 0 := by
    ext ξ
    rw [coe_fourierTestElem, Submodule.coe_zero, Pi.zero_apply, fourierTest_def]
    simp
  rw [hzero_test, hfourier_zero, map_zero]

private lemma bandLimitedLr_lpProjDist_zero (fc : FundamentalChar K) {r : ℝ≥0∞}
    {u : DistributionSpace K}
    (hh_lt : MeasureTheory.eLpNorm (lpProjFn fc 0 u) r (TauCeti.localAddHaar K) < ⊤) :
    BandLimitedLr fc (TauCeti.valuationBall K 0) r (lpProjDist fc 0 u) :=
  ⟨lpProjFn fc 0 u, locallyIntegrable_lpProjFn fc 0 u,
    (lpProjFn_represents_lpProjDist fc 0 u).symm, hh_lt,
    fun _ hdisj ↦ lpProjDist_zero_fourierTestElem_eq_zero fc u hdisj⟩

/-! ### Distributional Fourier Scaling and Littlewood--Paley Scaling -/

/-- Distributional Fourier scaling (`Section 3`, `main.tex` lines 577--583):
$\mathcal{F}(T_k u) = q^{-k} T_{-k}(\mathcal{F} u)$ for every $k \in \mathbb{Z}$, uniformizer
$\mathfrak{p}$, and $u \in S'(K)$. -/
theorem fourierDist_dilateDist (fc : FundamentalChar K) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (k : ℤ) (u : DistributionSpace K) :
    fourierDist fc (dilateDist ϖ k u) =
      ((residueCard K ^ (-k : ℤ) : ℝ) : ℂ) • dilateDist ϖ (-k) (fourierDist fc u) := by
  ext φ
  rw [fourierDist_apply, dilateDist_apply, LinearMap.smul_apply, dilateDist_apply,
    fourierDist_apply, smul_eq_mul]
  have htest : fourierTestElem fc (dilateTest ϖ (-k) φ) =
      ((residueCard K ^ (-k : ℤ) : ℝ) : ℂ) • dilateTest ϖ k (fourierTestElem fc φ) := by
    ext ξ
    rw [coe_fourierTestElem, SetLike.val_smul, Pi.smul_apply, dilateTest_apply,
      coe_fourierTestElem, smul_eq_mul]
    have hdil_eq : (dilateTest ϖ (-k) φ).1 = dilateFn ϖ k φ.1 := by
      ext x; rw [dilateTest_apply, dilateFn_apply]
    rw [hdil_eq, fourierTest_dilate fc hϖ k]
  rw [htest, map_smul, smul_eq_mul]
  have hpow : (residueCard K ^ (-(-k : ℤ) : ℤ) : ℝ) * (residueCard K ^ (-k : ℤ) : ℝ) = 1 := by
    rw [← zpow_add₀ (residueCard_pos K).ne', neg_add_cancel, zpow_zero]
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_comm (residueCard K ^ (-k : ℤ)), hpow,
    Complex.ofReal_one, one_mul]

/-- Littlewood--Paley dilation formula (`Section 3`, `main.tex` lines 586--592):
$(\Delta_j(T_k u))(x) = \langle u, \tau_{\mathfrak{p}^{-k} x} \mathcal{F}^{-1}
(D_{\mathfrak{p}^{-k}} \phi_j) \rangle$ for all $k \in \mathbb{Z}$, $j \in \mathbb{N}_0$, and
$x \in K$. -/
theorem lpProjFn_dilateDist (fc : FundamentalChar K) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (k : ℤ)
    (u : DistributionSpace K) (j : ℕ) (x : K) :
    lpProjFn fc j (dilateDist ϖ k u) x =
      u (translateTest (((ϖ ^ (-k : ℤ) : Kˣ) : K) * x)
        (invFourierTestElem fc (dilateTest ϖ (-k) (canonicalDyadicElem K j)))) := by
  rw [lpProjFn_def, dilateDist_apply]
  have htest : dilateTest ϖ k (translateTest x (invFourierTestElem fc (canonicalDyadicElem K j))) =
      ((residueCard K ^ k : ℝ) : ℂ) •
        translateTest (((ϖ ^ (-k : ℤ) : Kˣ) : K) * x)
          (invFourierTestElem fc (dilateTest ϖ (-k) (canonicalDyadicElem K j))) := by
    ext t
    rw [dilateTest_apply, translateTest_apply, coe_invFourierTestElem, coe_canonicalDyadicElem,
      SetLike.val_smul, Pi.smul_apply, translateTest_apply, coe_invFourierTestElem, smul_eq_mul]
    have hdil_eq : (dilateTest ϖ (-k) (canonicalDyadicElem K j)).1 =
        dilateFn ϖ k (canonicalDyadic K j) := by
      ext ξ; rw [dilateTest_apply, coe_canonicalDyadicElem, dilateFn_apply]
    rw [hdil_eq, invFourierTest_dilate fc hϖ k]
    have harg : ((ϖ ^ k : Kˣ) : K) * (t - ((ϖ ^ (-k : ℤ) : Kˣ) : K) * x) =
        ((ϖ ^ k : Kˣ) : K) * t - x := by
      rw [mul_sub, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel,
        zpow_zero, Units.val_one, one_mul]
    have hpow : (residueCard K ^ (-k : ℤ) : ℝ) * (residueCard K ^ k : ℝ) = 1 := by
      rw [← zpow_add₀ (residueCard_pos K).ne', neg_add_cancel, zpow_zero]
    rw [harg, ← mul_assoc, ← Complex.ofReal_mul, mul_comm (residueCard K ^ k), hpow,
      Complex.ofReal_one, one_mul]
  rw [htest, map_smul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul]
  have hpow2 : (residueCard K ^ (-k : ℤ) : ℝ) * (residueCard K ^ k : ℝ) = 1 := by
    rw [← zpow_add₀ (residueCard_pos K).ne', neg_add_cancel, zpow_zero]
  rw [hpow2, Complex.ofReal_one, one_mul]

/-- High-frequency Littlewood--Paley shift (`Section 3`, `main.tex` line 601): for
$k \in \mathbb{N}$ and $j \ge k + 1$, $\Delta_j(T_k u) = T_k(\Delta_{j - k} u)$. -/
theorem lpProjFn_dilateDist_high (fc : FundamentalChar K) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) {k j : ℕ} (hjk : k + 1 ≤ j)
    (u : DistributionSpace K) :
    lpProjFn fc j (dilateDist ϖ (k : ℤ) u) =
      dilateFn ϖ (k : ℤ) (lpProjFn fc (j - k) u) := by
  ext x
  rw [lpProjFn_dilateDist fc hϖ (k : ℤ) u j x, dilateFn_apply, lpProjFn_def]
  congr 3
  ext ξ
  rw [dilateTest_apply, coe_canonicalDyadicElem, coe_canonicalDyadicElem,
    canonicalDyadic_scaling (by omega : 1 ≤ j) hϖ,
    canonicalDyadic_scaling (by omega : 1 ≤ j - k) hϖ]
  congr 1
  rw [← mul_assoc, ← Units.val_mul, ← zpow_add]
  congr 3
  have hsub : ((j - k : ℕ) : ℤ) = (j : ℤ) - (k : ℤ) := Nat.cast_sub (by omega)
  rw [hsub]
  omega

/-- High-frequency $L^r(K)$ scaling identity (`Section 3`, `main.tex`
lines 601--608): for $0 < r \le \infty$, $k \in \mathbb{N}$, and $j \ge k + 1$,
$\|\Delta_j(T_k u)\|_{L^r(K)} = q^{-k/r} \|\Delta_{j - k} u\|_{L^r(K)}$. -/
theorem eLpNorm_lpProjFn_dilateDist_high (fc : FundamentalChar K) (r : ℝ≥0∞) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) {k j : ℕ} (hjk : k + 1 ≤ j)
    (u : DistributionSpace K) :
    MeasureTheory.eLpNorm (lpProjFn fc j (dilateDist ϖ (k : ℤ) u)) r (TauCeti.localAddHaar K) =
      ENNReal.ofReal (residueCard K ^ (-(k : ℝ) * invParam r)) *
        MeasureTheory.eLpNorm (lpProjFn fc (j - k) u) r (TauCeti.localAddHaar K) := by
  rw [lpProjFn_dilateDist_high fc hϖ hjk u, eLpNorm_dilateFn r hϖ (k : ℤ), Int.cast_natCast]

/-! ### Low-Frequency Support and Multiplier Representation (`0 ≤ j ≤ k`) -/

omit [MeasurableSpace K] [BorelSpace K] in
/-- Support containment for low-frequency dilated dyadic cutoffs (`Section 3`, `main.tex`
lines 610--614): for $0 \le j \le k$,
$\mathrm{supp}\,\phi_j(\mathfrak{p}^{-k} \cdot) \subseteq \mathfrak{P}^0 = \Gamma^0$. -/
theorem tsupport_dilateFn_canonicalDyadic_subset_zero {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) {j k : ℕ} (hjk : j ≤ k) :
    tsupport (dilateFn ϖ (k : ℤ) (canonicalDyadic K j)) ⊆ TauCeti.valuationBall K 0 := by
  refine closure_minimal (fun ξ hξ ↦ ?_) (isCompact_valuationBall (K := K) 0).isClosed
  rw [Function.mem_support, dilateFn_apply] at hξ
  have hball_j : (((ϖ ^ (-(k : ℤ)) : Kˣ) : K) * ξ) ∈ TauCeti.valuationBall K (-(j : ℤ)) := by
    cases j with
    | zero =>
      rw [canonicalDyadic_zero] at hξ
      by_contra hnot
      rw [Set.indicator_of_notMem (by simpa using hnot)] at hξ
      exact hξ rfl
    | succ n =>
      rw [canonicalDyadic_succ] at hξ
      have hsphere : (((ϖ ^ (-(k : ℤ)) : Kˣ) : K) * ξ) ∈
          TauCeti.valuationSphere K (-((n + 1 : ℕ) : ℤ)) := by
        by_contra hnot
        rw [Set.indicator_of_notMem hnot] at hξ
        exact hξ rfl
      rw [TauCeti.valuationSphere_eq_sdiff] at hsphere
      exact hsphere.1
  rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, map_mul,
    TauCeti.normalizedAbsoluteValue_coe, TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ,
    toAdd_ofAdd, neg_neg] at hball_j
  rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, neg_zero, zpow_zero]
  have hq_pos : (0 : ℚ≥0) < (Nat.card 𝓀[K] : ℚ≥0) := by
    exact_mod_cast (Nat.card_pos : 0 < Nat.card 𝓀[K])
  have hq_ge1 : (1 : ℚ≥0) ≤ (Nat.card 𝓀[K] : ℚ≥0) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne')
  have hmul := mul_le_mul_of_nonneg_left hball_j (zpow_nonneg hq_pos.le (-(k : ℤ)))
  rw [← mul_assoc, ← zpow_add₀ hq_pos.ne', neg_add_cancel, zpow_zero, one_mul,
    ← zpow_add₀ hq_pos.ne'] at hmul
  exact hmul.trans (zpow_le_one_of_nonpos₀ hq_ge1 (by omega))

omit [MeasurableSpace K] [BorelSpace K] in
/-- Absorption identity (`Eq. (3.5)`, `main.tex` line 612): for $0 \le j \le k$,
$\phi_j(\mathfrak{p}^{-k} \xi) \phi_0(\xi) = \phi_j(\mathfrak{p}^{-k} \xi)$. -/
theorem dilateFn_canonicalDyadic_mul_zero {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) {j k : ℕ} (hjk : j ≤ k) :
    dilateFn ϖ (k : ℤ) (canonicalDyadic K j) * canonicalDyadic K 0 =
      dilateFn ϖ (k : ℤ) (canonicalDyadic K j) := by
  ext ξ
  rw [Pi.mul_apply]
  by_cases hξ : ξ ∈ TauCeti.valuationBall K 0
  · rw [canonicalDyadic_zero, Set.indicator_of_mem hξ, Pi.one_apply, mul_one]
  · have hzero : dilateFn ϖ (k : ℤ) (canonicalDyadic K j) ξ = 0 :=
      image_eq_zero_of_notMem_tsupport
        fun h ↦ hξ (tsupport_dilateFn_canonicalDyadic_subset_zero hϖ hjk h)
    rw [hzero, zero_mul]

/-- Low-frequency Fourier multiplier representation (`Section 3`, `Eq. (3.5)` and
`Eq. (3.9)`, `main.tex` lines 610--614 and 637--642): for $0 \le j \le k$, $u \in S'(K)$, and
every truncation level $N_0 \in \mathbb{N}$,
$$\Delta_j(T_k u) = T_k\big(T_{m_{j,k}, N_0}(\Delta_0 u)\big) \quad \text{a.e. on } K,$$
where $m_{j,k}(\xi) = \phi_j(\mathfrak{p}^{-k} \xi)$ is
`dilateTest ϖ (-k) (canonicalDyadicElem K j)`. -/
theorem lpProjFn_dilateDist_low_ae_eq_fourierMultiplierFn (fc : FundamentalChar K) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) {j k : ℕ} (hjk : j ≤ k)
    (u : DistributionSpace K) (N₀ : ℕ) :
    lpProjFn fc j (dilateDist ϖ (k : ℤ) u) =ᵐ[TauCeti.localAddHaar K]
      dilateFn ϖ (k : ℤ)
        (fourierMultiplierFn N₀
          (fourierTest fc (dilateTest ϖ (-(k : ℤ)) (canonicalDyadicElem K j)).1)
          (lpProjFn fc 0 u)) := by
  let μ := TauCeti.localAddHaar K
  let M : TestSpace K := dilateTest ϖ (-(k : ℤ)) (canonicalDyadicElem K j)
  let ψ : TestSpace K := invFourierTestElem fc M
  let h : K → ℂ := lpProjFn fc 0 u
  let g : K → ℂ := fun y ↦ u (translateTest y ψ)
  have hg_loc : LocallyIntegrable g μ :=
    (isLocallyConstant_eval_translateTest u ψ).continuous.locallyIntegrable
  have hfm_loc : LocallyIntegrable (fourierMultiplierFn N₀ (fourierTest fc M.1) h) μ :=
    (isLocallyConstant_fourierMultiplierFn N₀ (fourierTest fc M.1) h).continuous.locallyIntegrable
  have hM_eq : M.1 = dilateFn ϖ (k : ℤ) (canonicalDyadic K j) := by
    ext ξ; rw [dilateTest_apply, coe_canonicalDyadicElem, dilateFn_apply]
  have hrep_fm := fourierMultiplierFn_represents_invFourierDist_mulDist fc
    (valuationBall_antitone_dil (by omega : -(N₀ : ℤ) ≤ 0)) M
    (locallyIntegrable_lpProjFn fc 0 u)
    (fun φ hdisj ↦ by
      rw [lpProjFn_represents_lpProjDist]
      exact lpProjDist_zero_fourierTestElem_eq_zero fc u hdisj)
    hfm_loc
  have hrep_g : ofLocallyIntegrable g hg_loc =
      invFourierDist fc
        (mulDist (TauCeti.mem_localSchwartz_iff.mp M.2).1
          (fourierDist fc (ofLocallyIntegrable h (locallyIntegrable_lpProjFn fc 0 u)))) := by
    ext φ
    rw [ofLocallyIntegrable_apply, invFourierDist_apply, mulDist_apply, fourierDist_apply,
      lpProjFn_represents_lpProjDist, lpProjDist_apply]
    have hM_mul : mulLocallyConstantTest (TauCeti.mem_localSchwartz_iff.mp M.2).1
        (invFourierTestElem fc φ) =
        mulLocallyConstantTest
          (TauCeti.mem_localSchwartz_iff.mp (canonicalDyadic_mem_testSpace K 0)).1
          (invFourierTestElem fc
            (fourierTestElem fc (mulLocallyConstantTest
              (TauCeti.mem_localSchwartz_iff.mp M.2).1 (invFourierTestElem fc φ)))) := by
      ext ξ
      rw [mulLocallyConstantTest_apply, coe_invFourierTestElem, mulLocallyConstantTest_apply,
        coe_invFourierTestElem, coe_fourierTestElem,
        invFourierTest_fourierTest fc
          (mulLocallyConstantTest (TauCeti.mem_localSchwartz_iff.mp M.2).1
            (invFourierTestElem fc φ)).2,
        mulLocallyConstantTest_apply, coe_invFourierTestElem, ← mul_assoc,
        mul_comm (canonicalDyadic K 0 ξ)]
      congr 1
      have hmul0 := dilateFn_canonicalDyadic_mul_zero hϖ hjk
      rw [← hM_eq] at hmul0
      exact (congrFun hmul0 ξ).symm
    rw [← hM_mul]
    let η : TestSpace K := ψ
    obtain ⟨m₁, hm₁⟩ := exists_valuationBall_invariant_test η.2
    obtain ⟨m₂, hm₂⟩ := exists_valuationBall_invariant_test φ.2
    let m : ℤ := max m₁ m₂
    have hm₁' : ∀ (z : K) {v : K}, v ∈ TauCeti.valuationBall K m → η.1 (z + v) = η.1 z :=
      fun z {_} hv ↦ hm₁ z (valuationBall_antitone_dil (le_max_left m₁ m₂) hv)
    have hm₂' : ∀ (z : K) {v : K}, v ∈ TauCeti.valuationBall K m → φ.1 (z + v) = φ.1 z :=
      fun z {_} hv ↦ hm₂ z (valuationBall_antitone_dil (le_max_right m₁ m₂) hv)
    classical
    let L := TauCeti.valuationBallAddSubgroup K m
    let q : K → K ⧸ L := QuotientAddGroup.mk
    have hdisc : DiscreteTopology (K ⧸ L) := by
      rw [discreteTopology_iff_isOpen_singleton_zero]
      have himg : q '' (L : Set K) = {(0 : K ⧸ L)} := by
        ext y; simp only [mem_image, SetLike.mem_coe, mem_singleton_iff]
        exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ (QuotientAddGroup.eq_zero_iff x).mpr hx,
          fun hy ↦ hy ▸ ⟨0, L.zero_mem, rfl⟩⟩
      rw [← himg]; exact QuotientAddGroup.isOpenMap_coe _ (isOpen_valuationBall m)
    have hfin_q : (q '' tsupport φ.1).Finite :=
      ((TauCeti.mem_localSchwartz_iff.mp φ.2).2.isCompact.image
        continuous_quotient_mk').finite_of_discrete
    choose rep hrep_spec using (Quotient.exists_rep : ∀ c : K ⧸ L, ∃ a : K, q a = c)
    let s : Finset K := hfin_q.toFinset.image rep
    have hdisj_s : ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
        Disjoint (a +ᵥ TauCeti.valuationBall K m) (b +ᵥ TauCeti.valuationBall K m) := by
      intro a ha b hb hab
      rw [Set.disjoint_left]; intro x hxa hxb
      rcases Finset.mem_image.mp ha with ⟨ca, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨cb, _, rfl⟩
      rcases hxa with ⟨u₁, hu₁, hux₁⟩
      rcases hxb with ⟨u₂, hu₂, hux₂⟩
      have hdiff : rep cb - rep ca ∈ L := by
        have hsub : rep cb - rep ca = u₁ - u₂ := by
          dsimp only at hux₁ hux₂; rw [vadd_eq_add] at hux₁ hux₂; linear_combination hux₂ - hux₁
        rw [hsub]; exact L.sub_mem hu₁ hu₂
      have hcab : ca = cb := by
        rw [← hrep_spec ca, ← hrep_spec cb]
        refine QuotientAddGroup.eq.mpr ?_
        rwa [← sub_eq_neg_add]
      exact hab (congrArg rep hcab)
    have hcov_s : tsupport φ.1 ⊆ ⋃ a ∈ s, (a +ᵥ TauCeti.valuationBall K m) := by
      intro x hxC
      refine mem_iUnion₂.mpr ⟨rep (q x),
        Finset.mem_image_of_mem rep (hfin_q.mem_toFinset.mpr ⟨x, hxC, rfl⟩), ?_⟩
      have hdiff : -rep (q x) + x ∈ L := QuotientAddGroup.eq.mp (hrep_spec (q x))
      refine ⟨-rep (q x) + x, hdiff, ?_⟩
      dsimp only; rw [vadd_eq_add]; abel
    have hcoset_int (w : K → ℂ)
        (hw : ∀ (z : K) {v : K}, v ∈ TauCeti.valuationBall K m → w (z + v) = w z) :
        ∫ x, w x * φ.1 x ∂μ =
          ∑ a ∈ s, ((μ.real (TauCeti.valuationBall K m) : ℂ) * φ.1 a) * w a := by
      have hpt (x : K) : w x * φ.1 x =
          ∑ a ∈ s, (w a * φ.1 a) *
            (a +ᵥ TauCeti.valuationBall K m).indicator (fun _ ↦ (1 : ℂ)) x := by
        by_cases hxs : ∃ a ∈ s, x ∈ a +ᵥ TauCeti.valuationBall K m
        · rcases hxs with ⟨a, ha, hxa⟩
          rcases hxa with ⟨v, hv, hvx⟩
          have hx_eq : x = a + v := by
            have := hvx; dsimp only at this; rw [vadd_eq_add] at this; exact this.symm
          rw [hx_eq, hw a hv, hm₂' a hv, Finset.sum_eq_single a]
          · rw [Set.indicator_of_mem (⟨v, hv, rfl⟩ : a + v ∈ a +ᵥ TauCeti.valuationBall K m),
              mul_one]
          · intro b hb hba
            have hv_mem : a + v ∈ (a +ᵥ TauCeti.valuationBall K m : Set K) := ⟨v, hv, rfl⟩
            have hnot : a + v ∉ (b +ᵥ TauCeti.valuationBall K m : Set K) :=
              Set.disjoint_left.mp (hdisj_s a ha b hb hba.symm) hv_mem
            rw [Set.indicator_of_notMem hnot, mul_zero]
          · intro ha'; exact (ha' ha).elim
        · push Not at hxs
          have hφ0 : φ.1 x = 0 := image_eq_zero_of_notMem_tsupport fun hx ↦ by
            rcases mem_iUnion₂.mp (hcov_s hx) with ⟨a, ha, hxa⟩; exact hxs a ha hxa
          rw [hφ0, mul_zero, Eq.comm]
          exact Finset.sum_eq_zero fun a ha ↦ by rw [Set.indicator_of_notMem (hxs a ha), mul_zero]
      have hint_term (a : K) (_ : a ∈ s) :
          Integrable (fun x ↦ (w a * φ.1 a) *
            (a +ᵥ TauCeti.valuationBall K m).indicator (fun _ ↦ (1 : ℂ)) x) μ :=
        Integrable.const_mul ((integrableOn_const
          ((isCompact_valuationBall m).vadd a).measure_ne_top).integrable_indicator
          ((isOpen_valuationBall m).vadd a).measurableSet) _
      rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_finsetSum s hint_term]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_const_mul,
        integral_indicator_const _ ((isOpen_valuationBall m).vadd a).measurableSet,
        Complex.real_smul, mul_one, measureReal_def, measure_vadd, ← measureReal_def]
      ring
    have hlhs : ∫ x, g x * φ.1 x ∂μ =
        u (∑ a ∈ s, ((μ.real (TauCeti.valuationBall K m) : ℂ) * φ.1 a) • translateTest a η) := by
      have hinv_g : ∀ (z : K) {v : K}, v ∈ TauCeti.valuationBall K m → g (z + v) = g z := by
        intro z v hv
        have heq : translateTest (z + v) η = translateTest z η := by
          ext t; simp only [translateTest_apply]
          rw [show t - (z + v) = (t - z) + (-v) by abel]
          exact hm₁' (t - z) (TauCeti.neg_mem_valuationBall hv)
        dsimp only [g]; rw [heq]
      rw [hcoset_int g hinv_g, _root_.map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    rw [hlhs]
    congr 1
    ext t
    rw [Submodule.coe_sum, Finset.sum_apply]
    have hrhs_sum :
        (∑ a ∈ s, (((μ.real (TauCeti.valuationBall K m) : ℂ) * φ.1 a) • translateTest a η).1 t) =
          ∫ x, η.1 (t - x) * φ.1 x ∂μ := by
      have hinv_η : ∀ (z : K) {v : K}, v ∈ TauCeti.valuationBall K m →
          η.1 (t - (z + v)) = η.1 (t - z) := by
        intro z v hv
        rw [show t - (z + v) = (t - z) + (-v) by abel]
        exact hm₁' (t - z) (TauCeti.neg_mem_valuationBall hv)
      rw [hcoset_int (fun x ↦ η.1 (t - x)) hinv_η]
      rfl
    rw [hrhs_sum, coe_fourierTestElem, fourierTest_def]
    simp_rw [mulLocallyConstantTest_apply, coe_invFourierTestElem, invFourierTest_def]
    have hint_expand :
        (∫ ξ, M.1 ξ * (∫ x, φ.1 x * fc.χ (ξ * x) ∂μ) * star (fc.χ (t * ξ)) ∂μ) =
          ∫ ξ, ∫ x, M.1 ξ * (φ.1 x * fc.χ (ξ * x)) * star (fc.χ (t * ξ)) ∂μ ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [← integral_const_mul, ← integral_mul_const]
    rw [hint_expand]
    have hM_int := (TauCeti.localSchwartz_integrable μ M.2).norm
    have hφ_int := (TauCeti.localSchwartz_integrable μ φ.2).norm
    have hM_cont := (TauCeti.mem_localSchwartz_iff.mp M.2).1.continuous
    have hφ_cont := (TauCeti.mem_localSchwartz_iff.mp φ.2).1.continuous
    have hχ1_cont : Continuous (fun p : K × K ↦ fc.χ (p.1 * p.2)) :=
      fc.isSmoothUnitary.1.comp (continuous_fst.mul continuous_snd)
    have hχ2_cont : Continuous (fun p : K × K ↦ star (fc.χ (t * p.1))) :=
      continuous_star.comp (fc.isSmoothUnitary.1.comp (continuous_const.mul continuous_fst))
    have hint_prod : Integrable
        (Function.uncurry fun ξ x ↦
          M.1 ξ * (φ.1 x * fc.χ (ξ * x)) * star (fc.χ (t * ξ))) (μ.prod μ) := by
      refine (hM_int.mul_prod hφ_int).mono'
        (((hM_cont.comp continuous_fst).mul
          ((hφ_cont.comp continuous_snd).mul hχ1_cont)).mul hχ2_cont |>.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only [Function.uncurry]
      have hunit2 : ‖star (fc.χ (t * p.1))‖ = 1 := by
        rw [norm_star]; exact fc.isSmoothUnitary.2.1 (t * p.1)
      rw [norm_mul, norm_mul, norm_mul, fc.isSmoothUnitary.2.1 (p.1 * p.2), hunit2,
        mul_one, mul_one]
    rw [integral_integral_swap hint_prod]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hinner_eq :
        (∫ ξ, M.1 ξ * (φ.1 x * fc.χ (ξ * x)) * star (fc.χ (t * ξ)) ∂μ) =
          φ.1 x * invFourierTest fc M.1 (x - t) := by
      rw [invFourierTest_def, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      have hphase : fc.χ (ξ * x) * star (fc.χ (t * ξ)) = fc.χ ((x - t) * ξ) := by
        rw [← fc.isSmoothUnitary.apply_neg, ← AddChar.map_add_eq_mul]
        congr 1; ring
      calc M.1 ξ * (φ.1 x * fc.χ (ξ * x)) * star (fc.χ (t * ξ))
        _ = φ.1 x * (M.1 ξ * (fc.χ (ξ * x) * star (fc.χ (t * ξ)))) := by ring
        _ = φ.1 x * (M.1 ξ * fc.χ ((x - t) * ξ)) := by rw [hphase]
    rw [hinner_eq, mul_comm]
    dsimp only [η, ψ]
    rw [coe_invFourierTestElem, hM_eq, show x - t = -(t - x) by abel,
      invFourierTest_dilateFn_canonicalDyadic_neg]
  have hae_g := ae_eq_of_ofLocallyIntegrable_eq hg_loc hfm_loc (hrep_g.trans hrep_fm.symm)
  let e : K ≃ₜ K := Homeomorph.mulLeft₀ (((ϖ ^ (-(k : ℤ)) : Kˣ) : K)) (ϖ ^ (-(k : ℤ))).ne_zero
  have hcomp_lhs : lpProjFn fc j (dilateDist ϖ (k : ℤ) u) = g ∘ e := by
    ext x
    exact lpProjFn_dilateDist fc hϖ (k : ℤ) u j x
  have hcomp_rhs : dilateFn ϖ (k : ℤ)
      (fourierMultiplierFn N₀ (fourierTest fc M.1) h) =
      (fourierMultiplierFn N₀ (fourierTest fc M.1) h) ∘ e := rfl
  rw [hcomp_lhs, hcomp_rhs]
  refine (e.measurableEmbedding.ae_map_iff
    (p := fun y ↦ g y = fourierMultiplierFn N₀ (fourierTest fc M.1) h y)).mp ?_
  rw [map_mulLeft_localAddHaar]
  exact Measure.ae_smul_measure hae_g _

/-! ### Low-Frequency $L^r(K)$ Estimates (`Eq. (3.7)` and `Eq. (3.11)`) -/

private lemma eLpNorm_lpProjFn_zero_le_besovENorm (fc : FundamentalChar K) (s : ℝ)
    {r t : ℝ≥0∞} (ht : 0 < t) (u : DistributionSpace K) :
    MeasureTheory.eLpNorm (lpProjFn fc 0 u) r (TauCeti.localAddHaar K) ≤
      besovENorm fc s r t u := by
  rw [besovENorm_def]
  let seq : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (residueCard K ^ (s * (j : ℝ))) *
    MeasureTheory.eLpNorm (lpProjFn fc j u) r (TauCeti.localAddHaar K)
  have h0 : seq 0 = MeasureTheory.eLpNorm (lpProjFn fc 0 u) r (TauCeti.localAddHaar K) := by
    simp [seq]
  rw [← h0]
  change seq 0 ≤ MeasureTheory.eLpNorm seq t Measure.count
  by_cases ht_top : t = ⊤
  · subst ht_top
    rw [MeasureTheory.eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable,
      MeasureTheory.eLpNormEssSup_eq_essSup_eNorm]
    have hae : ∀ᵐ i ∂Measure.count, ‖seq i‖ₑ ≤ essSup (fun a : ℕ ↦ ‖seq a‖ₑ) Measure.count :=
      ae_le_essSup
    rw [ae_iff, Measure.count_eq_zero_iff] at hae
    have h0_not : (0 : ℕ) ∉ {i : ℕ | ¬‖seq i‖ₑ ≤ essSup (fun a : ℕ ↦ ‖seq a‖ₑ) Measure.count} := by
      rw [hae]; exact Set.notMem_empty 0
    rw [Set.mem_ofPred_eq, not_not, eNorm_eq_self] at h0_not
    exact h0_not
  · have ht_pos : 0 < t.toReal := ENNReal.toReal_pos ht.ne' ht_top
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal ht.ne' ht_top
      Measurable.of_discrete.aestronglyMeasurable, lintegral_count]
    simp only [eNorm_eq_self]
    rw [← ENNReal.rpow_le_rpow_iff ht_pos, ← ENNReal.rpow_mul,
      one_div_mul_cancel ht_pos.ne', ENNReal.rpow_one]
    exact le_tsum (fun i : ℕ ↦ (seq i) ^ t.toReal) 0

private lemma sobolevH2ENorm_lt_top_of_mem_testSpace (σ : ℝ) {φ : K → ℂ} (hφ : φ ∈ TestSpace K) :
    sobolevH2ENorm σ φ < ⊤ := by
  rw [sobolevH2ENorm_def]
  rcases TauCeti.mem_localSchwartz_iff.mp hφ with ⟨hφ_lc, hφ_supp⟩
  obtain ⟨B, hB⟩ := hφ_supp.isCompact.exists_bound_of_continuousOn hφ_lc.continuous.continuousOn
  have hjb_cont : Continuous (japaneseBracket K) :=
    continuous_const.max continuous_localAbs
  obtain ⟨B_jb, hB_jb⟩ := hφ_supp.isCompact.exists_bound_of_continuousOn
    (hjb_cont.rpow_const fun ξ ↦ Or.inl (japaneseBracket_pos K ξ).ne').continuousOn
  let C : ℝ := max B_jb 0 * max B 0
  have hpt (ξ : K) : ‖((japaneseBracket K ξ ^ σ : ℝ) : ℂ) * φ ξ‖ₑ ≤
      ‖(tsupport φ).indicator (fun _ ↦ C) ξ‖ₑ := by
    by_cases hξ : ξ ∈ tsupport φ
    · have hjb_le : japaneseBracket K ξ ^ σ ≤ max B_jb 0 := by
        have h1 := hB_jb ξ hξ
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos K ξ).le σ)] at h1
        exact h1.trans (le_max_left _ _)
      rw [Set.indicator_of_mem hξ, eNorm_le_iff_norm_le, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos K ξ).le σ),
        Real.norm_of_nonneg (by dsimp only [C]; positivity)]
      exact mul_le_mul hjb_le ((hB ξ hξ).trans (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _)
    · simp [image_eq_zero_of_notMem_tsupport hξ, hξ]
  have haes : AEStronglyMeasurable (fun ξ : K ↦ ((japaneseBracket K ξ ^ σ : ℝ) : ℂ) * φ ξ)
      (TauCeti.localAddHaar K) :=
    ((Complex.continuous_ofReal.comp
      (hjb_cont.rpow_const fun ξ ↦ Or.inl (japaneseBracket_pos K ξ).ne')).mul
      hφ_lc.continuous).aestronglyMeasurable
  exact (MeasureTheory.eLpNorm_mono_eNorm haes hpt).trans_lt
    ((MeasureTheory.eLpNorm_indicator_const_le C 2
      hφ_supp.isClosed.nullMeasurableSet).trans_lt
      (ENNReal.mul_lt_top eNorm_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hφ_supp.isCompact.measure_ne_top)))

private lemma memSobolevH2_ofLocallyIntegrable_testSpace (fc : FundamentalChar K) (σ : ℝ)
    (φ : TestSpace K) :
    MemSobolevH2 fc σ
      (ofLocallyIntegrable φ.1
        (TauCeti.mem_localSchwartz_iff.mp φ.2).1.continuous.locallyIntegrable) := by
  have hφ_loc : LocallyIntegrable φ.1 (TauCeti.localAddHaar K) :=
    (TauCeti.mem_localSchwartz_iff.mp φ.2).1.continuous.locallyIntegrable
  have hFφ_loc : LocallyIntegrable (fourierTest fc φ.1) (TauCeti.localAddHaar K) :=
    (TauCeti.mem_localSchwartz_iff.mp (fourierTest_mem fc φ.2)).1.continuous.locallyIntegrable
  rw [memSobolevH2_def]
  exact ⟨fourierTest fc φ.1, hFφ_loc,
    fourierDist_ofLocallyIntegrable_testSpace fc φ hφ_loc hFφ_loc,
    sobolevH2ENorm_lt_top_of_mem_testSpace σ (fourierTest_mem fc φ.2)⟩

/-- Low-frequency $j = 0$ $L^r(K)$ estimate (`Section 3`, `main.tex`
lines 616--635): for $0 < r, t \le \infty$, $\sigma > \frac{1}{\min(r, 1)} - \frac{1}{2}$ with
$\sigma \ge 0$ and $\sigma - \frac{1}{2} \le s$, and $N_0, c_0$ from `Theorem 2.1` on
$\Omega = \mathfrak{P}^0$,
$$q^{-k/r} \|\Delta_0(T_k u)\|_{L^r(K)} \le c_0 q^{k(s - 1/r)} \|u\|_{B_{rt}^s(K)}$$
for all $k \in \mathbb{N}_0$ and $u \in B_{rt}^s(K)$. -/
theorem eLpNorm_lpProjFn_dilateDist_zero_le (fc : FundamentalChar K) {s σ c₀ : ℝ}
    {r t : ℝ≥0∞} (ht : 0 < t) (hσ0 : 0 ≤ σ) (hσs : σ - 1 / 2 ≤ s)
    {N₀ : ℕ} (hc₀ : 0 < c₀)
    (hmult : ∀ {v M : DistributionSpace K} {f : K → ℂ}
      {hf : LocallyIntegrable f (TauCeti.localAddHaar K)}
      {mHat : K → ℂ} {hmHat : LocallyIntegrable mHat (TauCeti.localAddHaar K)},
      BandLimitedLr fc (TauCeti.valuationBall K 0) r v →
      v = ofLocallyIntegrable f hf →
      MemSobolevH2 fc σ M →
      fourierDist fc M = ofLocallyIntegrable mHat hmHat →
      MeasureTheory.eLpNorm (fourierMultiplierFn N₀ mHat f) r (TauCeti.localAddHaar K) ≤
        ENNReal.ofReal c₀ * sobolevH2ENorm σ mHat *
          MeasureTheory.eLpNorm f r (TauCeti.localAddHaar K))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (k : ℕ) {u : DistributionSpace K} (hu : MemBesov fc s r t u) :
    MeasureTheory.eLpNorm (lpProjFn fc 0 (dilateDist ϖ (k : ℤ) u)) r (TauCeti.localAddHaar K) ≤
      ENNReal.ofReal (c₀ * residueCard K ^ ((k : ℝ) * (s - invParam r))) *
        besovENorm fc s r t u := by
  let μ := TauCeti.localAddHaar K
  let M : TestSpace K := dilateTest ϖ (-(k : ℤ)) (canonicalDyadicElem K 0)
  have hM_eq : M.1 = dilateFn ϖ (k : ℤ) (canonicalDyadic K 0) := by
    ext ξ; rw [dilateTest_apply, coe_canonicalDyadicElem, dilateFn_apply]
  have hae := lpProjFn_dilateDist_low_ae_eq_fourierMultiplierFn fc hϖ (Nat.zero_le k) u N₀
  rw [MeasureTheory.eLpNorm_congr_ae hae, eLpNorm_dilateFn r hϖ (k : ℤ), Int.cast_natCast]
  have hh_lt : MeasureTheory.eLpNorm (lpProjFn fc 0 u) r μ < ⊤ :=
    (eLpNorm_lpProjFn_zero_le_besovENorm fc s ht u).trans_lt (memBesov_def fc s r t u ▸ hu)
  have hM_loc : LocallyIntegrable M.1 μ :=
    (TauCeti.mem_localSchwartz_iff.mp M.2).1.continuous.locallyIntegrable
  have hFM_loc : LocallyIntegrable (fourierTest fc M.1) μ :=
    (TauCeti.mem_localSchwartz_iff.mp (fourierTest_mem fc M.2)).1.continuous.locallyIntegrable
  have hfm_bound := hmult (bandLimitedLr_lpProjDist_zero fc hh_lt)
    (lpProjFn_represents_lpProjDist fc 0 u).symm
    (memSobolevH2_ofLocallyIntegrable_testSpace fc σ M)
    (fourierDist_ofLocallyIntegrable_testSpace fc M hM_loc hFM_loc)
  have hsob_le : sobolevH2ENorm σ (fourierTest fc M.1) ≤
      ENNReal.ofReal (residueCard K ^ ((k : ℝ) * (σ - 1 / 2))) := by
    have hfin := sobolevH2ENorm_lt_top_of_mem_testSpace σ (fourierTest_mem fc M.2)
    rw [← ENNReal.ofReal_toReal hfin.ne, ← sobolevH2Norm_def]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hM_eq]
    exact sobolevH2Norm_dilate_canonicalDyadic_zero_le fc hϖ hσ0 k
  have hrpow_le : residueCard K ^ ((k : ℝ) * (σ - 1 / 2)) ≤ residueCard K ^ ((k : ℝ) * s) :=
    Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard K).le
      (mul_le_mul_of_nonneg_left hσs (Nat.cast_nonneg k))
  calc ENNReal.ofReal (residueCard K ^ (-(k : ℝ) * invParam r)) *
        MeasureTheory.eLpNorm (fourierMultiplierFn N₀ (fourierTest fc M.1) (lpProjFn fc 0 u)) r μ
    _ ≤ ENNReal.ofReal (residueCard K ^ (-(k : ℝ) * invParam r)) *
          (ENNReal.ofReal c₀ * sobolevH2ENorm σ (fourierTest fc M.1) *
            MeasureTheory.eLpNorm (lpProjFn fc 0 u) r μ) :=
        mul_le_mul_right hfm_bound _
    _ ≤ ENNReal.ofReal (residueCard K ^ (-(k : ℝ) * invParam r)) *
          (ENNReal.ofReal c₀ * ENNReal.ofReal (residueCard K ^ ((k : ℝ) * s)) *
            besovENorm fc s r t u) :=
        mul_le_mul_right (mul_le_mul'
          (mul_le_mul_right (hsob_le.trans (ENNReal.ofReal_le_ofReal hrpow_le)) _)
          (eLpNorm_lpProjFn_zero_le_besovENorm fc s ht u)) _
    _ = ENNReal.ofReal (c₀ * residueCard K ^ ((k : ℝ) * (s - invParam r))) *
          besovENorm fc s r t u := by
        rw [← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (residueCard_pos K).le _),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (residueCard_pos K).le _) hc₀.le)]
        refine congrArg (· * _) (congrArg ENNReal.ofReal ?_)
        rw [mul_right_comm, ← Real.rpow_add (residueCard_pos K), mul_comm _ c₀]
        refine congrArg (c₀ * ·) (congrArg (Real.rpow (residueCard K)) ?_)
        ring

/-- Low-frequency $1 \le j \le k$ weighted $L^r(K)$ estimate (`Section 3`,
`main.tex` lines 637--667): for $1 \le j \le k$,
$$q^{sj} \|\Delta_j(T_k u)\|_{L^r(K)} \le
c_0 (q - 1)^{1/2} q^s q^{k(s - 1/r)} \|u\|_{B_{rt}^s(K)}.$$ -/
theorem eLpNorm_lpProjFn_dilateDist_succ_le (fc : FundamentalChar K) {s σ c₀ : ℝ}
    {r t : ℝ≥0∞} (ht : 0 < t) (hσ0 : 0 ≤ σ) (hσs : σ - 1 / 2 ≤ s)
    {N₀ : ℕ} (hc₀ : 0 < c₀)
    (hmult : ∀ {v M : DistributionSpace K} {f : K → ℂ}
      {hf : LocallyIntegrable f (TauCeti.localAddHaar K)}
      {mHat : K → ℂ} {hmHat : LocallyIntegrable mHat (TauCeti.localAddHaar K)},
      BandLimitedLr fc (TauCeti.valuationBall K 0) r v →
      v = ofLocallyIntegrable f hf →
      MemSobolevH2 fc σ M →
      fourierDist fc M = ofLocallyIntegrable mHat hmHat →
      MeasureTheory.eLpNorm (fourierMultiplierFn N₀ mHat f) r (TauCeti.localAddHaar K) ≤
        ENNReal.ofReal c₀ * sobolevH2ENorm σ mHat *
          MeasureTheory.eLpNorm f r (TauCeti.localAddHaar K))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) {u : DistributionSpace K} (hu : MemBesov fc s r t u) :
    ENNReal.ofReal (residueCard K ^ (s * (j : ℝ))) *
        MeasureTheory.eLpNorm (lpProjFn fc j (dilateDist ϖ (k : ℤ) u)) r (TauCeti.localAddHaar K) ≤
      ENNReal.ofReal (c₀ * (residueCard K - 1) ^ (1 / 2 : ℝ) * residueCard K ^ s *
          residueCard K ^ ((k : ℝ) * (s - invParam r))) *
        besovENorm fc s r t u := by
  let μ := TauCeti.localAddHaar K
  let M : TestSpace K := dilateTest ϖ (-(k : ℤ)) (canonicalDyadicElem K j)
  have hM_eq : M.1 = dilateFn ϖ ((k : ℤ) - (j : ℤ) + 1) (canonicalDyadic K 1) := by
    ext ξ
    rw [dilateTest_apply, coe_canonicalDyadicElem, dilateFn_apply,
      canonicalDyadic_scaling (by omega : 1 ≤ j) hϖ]
    congr 1
    rw [← mul_assoc, ← Units.val_mul, ← zpow_add]
    congr 3
    omega
  have hae := lpProjFn_dilateDist_low_ae_eq_fourierMultiplierFn fc hϖ hjk u N₀
  rw [MeasureTheory.eLpNorm_congr_ae hae, eLpNorm_dilateFn r hϖ (k : ℤ), Int.cast_natCast]
  have hh_lt : MeasureTheory.eLpNorm (lpProjFn fc 0 u) r μ < ⊤ :=
    (eLpNorm_lpProjFn_zero_le_besovENorm fc s ht u).trans_lt (memBesov_def fc s r t u ▸ hu)
  have hM_loc : LocallyIntegrable M.1 μ :=
    (TauCeti.mem_localSchwartz_iff.mp M.2).1.continuous.locallyIntegrable
  have hFM_loc : LocallyIntegrable (fourierTest fc M.1) μ :=
    (TauCeti.mem_localSchwartz_iff.mp (fourierTest_mem fc M.2)).1.continuous.locallyIntegrable
  have hfm_bound := hmult (bandLimitedLr_lpProjDist_zero fc hh_lt)
    (lpProjFn_represents_lpProjDist fc 0 u).symm
    (memSobolevH2_ofLocallyIntegrable_testSpace fc σ M)
    (fourierDist_ofLocallyIntegrable_testSpace fc M hM_loc hFM_loc)
  have hsob_le : sobolevH2ENorm σ (fourierTest fc M.1) ≤
      ENNReal.ofReal ((residueCard K - 1) ^ (1 / 2 : ℝ) *
        residueCard K ^ (((k - j + 1 : ℕ) : ℝ) * (σ - 1 / 2))) := by
    have hfin := sobolevH2ENorm_lt_top_of_mem_testSpace σ (fourierTest_mem fc M.2)
    rw [← ENNReal.ofReal_toReal hfin.ne, ← sobolevH2Norm_def]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hM_eq]
    exact sobolevH2Norm_dilate_canonicalDyadic_succ_le fc hϖ hσ0 hjk
  have hrpow_le : residueCard K ^ (((k - j + 1 : ℕ) : ℝ) * (σ - 1 / 2)) ≤
      residueCard K ^ (((k - j + 1 : ℕ) : ℝ) * s) :=
    Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard K).le
      (mul_le_mul_of_nonneg_left hσs (Nat.cast_nonneg _))
  have hq1_nonneg : 0 ≤ (residueCard K - 1) ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (sub_nonneg.mpr (one_lt_residueCard K).le) _
  calc ENNReal.ofReal (residueCard K ^ (s * (j : ℝ))) *
        (ENNReal.ofReal (residueCard K ^ (-(k : ℝ) * invParam r)) *
          MeasureTheory.eLpNorm (fourierMultiplierFn N₀ (fourierTest fc M.1) (lpProjFn fc 0 u)) r μ)
    _ ≤ ENNReal.ofReal (residueCard K ^ (s * (j : ℝ))) *
          (ENNReal.ofReal (residueCard K ^ (-(k : ℝ) * invParam r)) *
            (ENNReal.ofReal c₀ * sobolevH2ENorm σ (fourierTest fc M.1) *
              MeasureTheory.eLpNorm (lpProjFn fc 0 u) r μ)) :=
        mul_le_mul_right (mul_le_mul_right hfm_bound _) _
    _ ≤ ENNReal.ofReal (residueCard K ^ (s * (j : ℝ))) *
          (ENNReal.ofReal (residueCard K ^ (-(k : ℝ) * invParam r)) *
            (ENNReal.ofReal c₀ *
              ENNReal.ofReal ((residueCard K - 1) ^ (1 / 2 : ℝ) *
                residueCard K ^ (((k - j + 1 : ℕ) : ℝ) * s)) *
              besovENorm fc s r t u)) :=
        mul_le_mul_right (mul_le_mul_right (mul_le_mul'
          (mul_le_mul_right (hsob_le.trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left hrpow_le hq1_nonneg))) _)
          (eLpNorm_lpProjFn_zero_le_besovENorm fc s ht u)) _) _
    _ = ENNReal.ofReal (c₀ * (residueCard K - 1) ^ (1 / 2 : ℝ) * residueCard K ^ s *
          residueCard K ^ ((k : ℝ) * (s - invParam r))) *
          besovENorm fc s r t u := by
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (residueCard_pos K).le _),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (residueCard_pos K).le _)
            (Real.rpow_nonneg (residueCard_pos K).le _)),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.rpow_nonneg (residueCard_pos K).le _)
            (Real.rpow_nonneg (residueCard_pos K).le _)) hc₀.le)]
        congr 2
        have hcast : ((k - j + 1 : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) + 1 := by
          rw [Nat.cast_add, Nat.cast_sub hjk, Nat.cast_one]
        rw [hcast]
        calc residueCard K ^ (s * (j : ℝ)) * residueCard K ^ (-(k : ℝ) * invParam r) * c₀ *
              ((residueCard K - 1) ^ (1 / 2 : ℝ) *
                residueCard K ^ (((k : ℝ) - (j : ℝ) + 1) * s))
          _ = c₀ * (residueCard K - 1) ^ (1 / 2 : ℝ) *
                (residueCard K ^ (s * (j : ℝ)) * residueCard K ^ (-(k : ℝ) * invParam r) *
                  residueCard K ^ (((k : ℝ) - (j : ℝ) + 1) * s)) := by ring
          _ = c₀ * (residueCard K - 1) ^ (1 / 2 : ℝ) *
                (residueCard K ^ s * residueCard K ^ ((k : ℝ) * (s - invParam r))) := by
              congr 1
              rw [← Real.rpow_add (residueCard_pos K), ← Real.rpow_add (residueCard_pos K),
                ← Real.rpow_add (residueCard_pos K)]
              congr 1
              ring
          _ = c₀ * (residueCard K - 1) ^ (1 / 2 : ℝ) * residueCard K ^ s *
                residueCard K ^ ((k : ℝ) * (s - invParam r)) := by ring

/-! ### $\ell^t$ Quasi-Triangle and Index-Shift Helpers -/

omit [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K] in
private lemma eLpNorm_count_add_le_const {t : ℝ≥0∞} (ht : 0 < t) :
    ∃ c_tri : ℝ, 1 ≤ c_tri ∧ ∀ f g : ℕ → ℝ≥0∞,
      MeasureTheory.eLpNorm (f + g) t Measure.count ≤
        ENNReal.ofReal c_tri *
          (MeasureTheory.eLpNorm f t Measure.count + MeasureTheory.eLpNorm g t Measure.count) := by
  by_cases ht1 : 1 ≤ t
  · refine ⟨1, le_rfl, fun f g ↦ ?_⟩
    rw [ENNReal.ofReal_one, one_mul]
    exact MeasureTheory.eLpNorm_add_le ht1
  · push Not at ht1
    have ht_top : t ≠ ⊤ := (lt_trans ht1 ENNReal.one_lt_top).ne
    let p : ℝ := t.toReal
    have hp0 : 0 < p := ENNReal.toReal_pos ht.ne' ht_top
    have hp1 : p ≤ 1 := by
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_le_toReal ht_top ENNReal.one_ne_top).mpr ht1.le
    refine ⟨(2 : ℝ) ^ (1 / p), Real.one_le_rpow (by norm_num) (by positivity), fun f g ↦ ?_⟩
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal ht.ne' ht_top
          Measurable.of_discrete.aestronglyMeasurable,
        MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal ht.ne' ht_top
          Measurable.of_discrete.aestronglyMeasurable,
        MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal ht.ne' ht_top
          Measurable.of_discrete.aestronglyMeasurable,
        lintegral_count, lintegral_count, lintegral_count]
    simp only [Pi.add_apply, eNorm_eq_self]
    have hsum_le : (∑' j : ℕ, (f j + g j) ^ p) ≤ (∑' j : ℕ, f j ^ p) + (∑' j : ℕ, g j ^ p) :=
      (tsum_le_tsum fun j ↦ ENNReal.rpow_add_le_add_rpow (f j) (g j) hp0.le hp1).trans_eq tsum_add
    have htwo : (∑' j : ℕ, f j ^ p) + (∑' j : ℕ, g j ^ p) ≤
        2 * max (∑' j : ℕ, f j ^ p) (∑' j : ℕ, g j ^ p) := by
      calc (∑' j : ℕ, f j ^ p) + (∑' j : ℕ, g j ^ p)
        _ ≤ max (∑' j : ℕ, f j ^ p) (∑' j : ℕ, g j ^ p) +
              max (∑' j : ℕ, f j ^ p) (∑' j : ℕ, g j ^ p) :=
            add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * max (∑' j : ℕ, f j ^ p) (∑' j : ℕ, g j ^ p) := (two_mul _).symm
    have htwo_real : (2 : ℝ≥0∞) ^ (1 / p) = ENNReal.ofReal ((2 : ℝ) ^ (1 / p)) := by
      have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [h2, ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc (∑' j : ℕ, (f j + g j) ^ p) ^ (1 / p)
      _ ≤ (2 * max (∑' j : ℕ, f j ^ p) (∑' j : ℕ, g j ^ p)) ^ (1 / p) :=
          ENNReal.rpow_le_rpow (hsum_le.trans htwo) (by positivity)
      _ = ENNReal.ofReal ((2 : ℝ) ^ (1 / p)) *
            max ((∑' j : ℕ, f j ^ p) ^ (1 / p)) ((∑' j : ℕ, g j ^ p) ^ (1 / p)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), htwo_real,
            Monotone.map_max (fun _ _ hab ↦ ENNReal.rpow_le_rpow hab (by positivity))]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 / p)) *
            ((∑' j : ℕ, f j ^ p) ^ (1 / p) + (∑' j : ℕ, g j ^ p) ^ (1 / p)) :=
          mul_le_mul_right (max_le (le_add_right le_rfl) (le_add_left le_rfl)) _

omit [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K] in
private lemma eLpNorm_count_const_mul_le {t : ℝ≥0∞} (ht : 0 < t) (c : ℝ≥0∞) (a : ℕ → ℝ≥0∞) :
    MeasureTheory.eLpNorm (fun j : ℕ ↦ c * a j) t Measure.count ≤
      c * MeasureTheory.eLpNorm a t Measure.count := by
  by_cases ht_top : t = ⊤
  · subst ht_top
    rw [MeasureTheory.eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable,
      MeasureTheory.eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable,
      MeasureTheory.eLpNormEssSup_eq_essSup_eNorm, MeasureTheory.eLpNormEssSup_eq_essSup_eNorm]
    have hae : ∀ᵐ i ∂Measure.count, ‖a i‖ₑ ≤ essSup (fun m : ℕ ↦ ‖a m‖ₑ) Measure.count :=
      ae_le_essSup
    rw [ae_iff, Measure.count_eq_zero_iff] at hae
    refine essSup_le_of_ae_le _ (Filter.Eventually.of_forall fun j ↦ ?_)
    have hnot : j ∉ {i : ℕ | ¬‖a i‖ₑ ≤ essSup (fun m : ℕ ↦ ‖a m‖ₑ) Measure.count} := by
      rw [hae]; exact Set.notMem_empty _
    rw [Set.mem_ofPred_eq, not_not, eNorm_eq_self] at hnot
    simp only [eNorm_eq_self]
    exact mul_le_mul_right hnot c
  · have ht_pos : 0 < t.toReal := ENNReal.toReal_pos ht.ne' ht_top
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal ht.ne' ht_top
          Measurable.of_discrete.aestronglyMeasurable,
        MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal ht.ne' ht_top
          Measurable.of_discrete.aestronglyMeasurable,
        lintegral_count, lintegral_count]
    simp only [eNorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ ht_pos.le, ENNReal.tsum_mul_left]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel ht_pos.ne', ENNReal.rpow_one]

omit [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K] in
private lemma eLpNorm_count_shift_high_le {t : ℝ≥0∞} (ht : 0 < t) (k : ℕ) (a : ℕ → ℝ≥0∞) :
    MeasureTheory.eLpNorm (fun j : ℕ ↦ if k + 1 ≤ j then a (j - k) else 0) t Measure.count ≤
      MeasureTheory.eLpNorm a t Measure.count := by
  by_cases ht_top : t = ⊤
  · subst ht_top
    rw [MeasureTheory.eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable,
      MeasureTheory.eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable,
      MeasureTheory.eLpNormEssSup_eq_essSup_eNorm, MeasureTheory.eLpNormEssSup_eq_essSup_eNorm]
    have hae : ∀ᵐ i ∂Measure.count, ‖a i‖ₑ ≤ essSup (fun m : ℕ ↦ ‖a m‖ₑ) Measure.count :=
      ae_le_essSup
    rw [ae_iff, Measure.count_eq_zero_iff] at hae
    refine essSup_le_of_ae_le _ (Filter.Eventually.of_forall fun j ↦ ?_)
    simp only [eNorm_eq_self]
    split_ifs
    · have hnot : (j - k) ∉ {i : ℕ | ¬‖a i‖ₑ ≤ essSup (fun m : ℕ ↦ ‖a m‖ₑ) Measure.count} := by
        rw [hae]; exact Set.notMem_empty _
      rw [Set.mem_ofPred_eq, not_not, eNorm_eq_self] at hnot
      exact hnot
    · exact zero_le
  · have ht_pos : 0 < t.toReal := ENNReal.toReal_pos ht.ne' ht_top
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal ht.ne' ht_top
          Measurable.of_discrete.aestronglyMeasurable,
        MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal ht.ne' ht_top
          Measurable.of_discrete.aestronglyMeasurable,
        lintegral_count, lintegral_count]
    simp only [eNorm_eq_self]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun F ↦ ?_
    have hinj : Set.InjOn (fun j : ℕ ↦ j - k) (F.filter fun j ↦ k + 1 ≤ j) := by
      intro j₁ hj₁ j₂ hj₂ hsub
      rw [Finset.coe_filter, Set.mem_ofPred_eq] at hj₁ hj₂
      have h1 : k + 1 ≤ j₁ := hj₁.2
      have h2 : k + 1 ≤ j₂ := hj₂.2
      dsimp only at hsub
      omega
    calc ∑ j ∈ F, (if k + 1 ≤ j then a (j - k) else 0) ^ t.toReal
      _ = ∑ j ∈ F.filter fun j ↦ k + 1 ≤ j, a (j - k) ^ t.toReal := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : k + 1 ≤ j
          · rw [ite_eq_left_iff.mpr fun h ↦ (h hj).elim, ite_eq_left_iff.mpr fun h ↦ (h hj).elim]
          · rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim, ite_eq_right_iff.mpr fun h ↦ (hj h).elim,
              ENNReal.zero_rpow_of_pos ht_pos]
      _ = ∑ l ∈ (F.filter fun j ↦ k + 1 ≤ j).image (fun j ↦ j - k), a l ^ t.toReal := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑' l : ℕ, a l ^ t.toReal := sum_le_tsum _

/-! ### Main Theorems (`Theorem 3.1`, and `Theorem 1.1`) -/

/-- **Theorem 3.1 (`main.tex` lines 559--565, extended-real Besov norm)**:
for every $0 < r, t \le \infty$, $s > \sigma_r = \max(\frac{1}{r} - 1, 0)$, and uniformizer
$\mathfrak{p}$ of $K$, there exists $c > 0$ (independent of $k$ and $u$) such that for all
$k \in \mathbb{N}$ with $k \ge 1$ and all $u \in S'(K)$,
$$\|T_k u\|_{B_{rt}^s(K)} \le c\,k^{1/t}\,q^{k(s - 1/r)}\,\|u\|_{B_{rt}^s(K)}.$$ -/
theorem dilationOperator_besovENorm_bound (fc : FundamentalChar K) {s : ℝ} {r t : ℝ≥0∞}
    (hr : 0 < r) (ht : 0 < t) (hs : sigmaCrit r < s) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ), 1 ≤ k → ∀ (u : DistributionSpace K),
      besovENorm fc s r t (dilateDist ϖ (k : ℤ) u) ≤
        ENNReal.ofReal (c * (k : ℝ) ^ invParam t * residueCard K ^ ((k : ℝ) * (s - invParam r))) *
          besovENorm fc s r t u := by
  let σ : ℝ := (multiplierThreshold r + (s + 1 / 2)) / 2
  have hthresh : multiplierThreshold r = sigmaCrit r + 1 / 2 :=
    multiplierThreshold_eq_sigmaCrit_add_half hr
  have hσ_gt : multiplierThreshold r < σ := by dsimp only [σ]; linarith
  have hσ_lt : σ - 1 / 2 < s := by dsimp only [σ]; linarith
  have hσ0 : 0 ≤ σ := by
    have := sigmaCrit_nonneg r
    dsimp only [σ]; linarith
  obtain ⟨N₀, c₀, _, hc₀, hmult⟩ :=
    bandLimited_fourierMultiplier_bound fc (isCompact_valuationBall 0) hr hσ_gt
  obtain ⟨c_tri, hc_tri1, htri⟩ := eLpNorm_count_add_le_const ht
  have hq1_pos : 0 < residueCard K - 1 := sub_pos.mpr (one_lt_residueCard K)
  let C_mid : ℝ := c₀ * (residueCard K - 1) ^ (1 / 2 : ℝ) * residueCard K ^ s
  have hC_mid_pos : 0 < C_mid :=
    mul_pos (mul_pos hc₀ (Real.rpow_pos_of_pos hq1_pos _))
      (Real.rpow_pos_of_pos (residueCard_pos K) _)
  let c : ℝ := c_tri * c_tri * (1 + c₀ + C_mid)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  refine ⟨c, hc_pos, fun k hk u ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_rpow_ge1 : 1 ≤ (k : ℝ) ^ invParam t := by
    rw [invParam_def]
    exact Real.one_le_rpow (by exact_mod_cast hk) ENNReal.toReal_nonneg
  have hscale_pos : 0 < c * (k : ℝ) ^ invParam t * residueCard K ^ ((k : ℝ) * (s - invParam r)) :=
    mul_pos (mul_pos hc_pos (by linarith)) (Real.rpow_pos_of_pos (residueCard_pos K) _)
  by_cases hu_top : besovENorm fc s r t u = ⊤
  · rw [hu_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hscale_pos).ne']
    exact le_top
  · have hu_mem : MemBesov fc s r t u := by
      rw [memBesov_def]; exact lt_top_iff_ne_top.mpr hu_top
    rw [besovENorm_def]
    set μ := TauCeti.localAddHaar K
    set seq_u : ℕ → ℝ≥0∞ := fun l ↦ ENNReal.ofReal (residueCard K ^ (s * (l : ℝ))) *
      MeasureTheory.eLpNorm (lpProjFn fc l u) r μ
    set hi : ℕ → ℝ≥0∞ := fun j ↦ if k + 1 ≤ j then
      ENNReal.ofReal (residueCard K ^ (s * (j : ℝ))) *
        MeasureTheory.eLpNorm (lpProjFn fc j (dilateDist ϖ (k : ℤ) u)) r μ else 0
    set low0 : ℕ → ℝ≥0∞ := fun j ↦ if j = 0 then
      ENNReal.ofReal (residueCard K ^ (s * (j : ℝ))) *
        MeasureTheory.eLpNorm (lpProjFn fc j (dilateDist ϖ (k : ℤ) u)) r μ else 0
    set mid : ℕ → ℝ≥0∞ := fun j ↦ if 1 ≤ j ∧ j ≤ k then
      ENNReal.ofReal (residueCard K ^ (s * (j : ℝ))) *
        MeasureTheory.eLpNorm (lpProjFn fc j (dilateDist ϖ (k : ℤ) u)) r μ else 0
    have hdecomp :
        (fun j : ℕ ↦ ENNReal.ofReal (residueCard K ^ (s * (j : ℝ))) *
          MeasureTheory.eLpNorm (lpProjFn fc j (dilateDist ϖ (k : ℤ) u)) r μ) =
          (hi + low0) + mid := by
      ext j
      simp only [Pi.add_apply, hi, low0, mid]
      by_cases h1 : k + 1 ≤ j
      · have h2 : ¬(j = 0) := by omega
        have h3 : ¬(1 ≤ j ∧ j ≤ k) := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim,
          ite_eq_right_iff.mpr fun h ↦ (h2 h).elim,
          ite_eq_right_iff.mpr fun h ↦ (h3 h).elim, add_zero, add_zero]
      · by_cases h2 : j = 0
        · have h3 : ¬(1 ≤ j ∧ j ≤ k) := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
            ite_eq_left_iff.mpr fun h ↦ (h h2).elim,
            ite_eq_right_iff.mpr fun h ↦ (h3 h).elim, zero_add, add_zero]
        · have h3 : 1 ≤ j ∧ j ≤ k := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
            ite_eq_right_iff.mpr fun h ↦ (h2 h).elim,
            ite_eq_left_iff.mpr fun h ↦ (h h3).elim, zero_add, zero_add]
    have hhi_bound : MeasureTheory.eLpNorm hi t Measure.count ≤
        ENNReal.ofReal (1 * (k : ℝ) ^ invParam t *
          residueCard K ^ ((k : ℝ) * (s - invParam r))) * besovENorm fc s r t u := by
      let c_hi : ℝ≥0∞ := ENNReal.ofReal (residueCard K ^ ((k : ℝ) * (s - invParam r)))
      have hhi_eq : hi = fun j : ℕ ↦ c_hi * (if k + 1 ≤ j then seq_u (j - k) else 0) := by
        ext j
        simp only [hi, seq_u, c_hi]
        by_cases hjk : k + 1 ≤ j
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hjk).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hjk).elim,
            eLpNorm_lpProjFn_dilateDist_high fc r hϖ hjk u,
            ← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (residueCard_pos K).le _),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (residueCard_pos K).le _),
            ← Real.rpow_add (residueCard_pos K), ← Real.rpow_add (residueCard_pos K)]
          congr 2
          congr 1
          have hcast : ((j - k : ℕ) : ℝ) = (j : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
          rw [hcast]
          ring
        · rw [ite_eq_right_iff.mpr fun h ↦ (hjk h).elim,
            ite_eq_right_iff.mpr fun h ↦ (hjk h).elim, mul_zero]
      rw [hhi_eq]
      calc MeasureTheory.eLpNorm (fun j : ℕ ↦ c_hi * (if k + 1 ≤ j then seq_u (j - k) else 0))
              t Measure.count
        _ ≤ c_hi * MeasureTheory.eLpNorm (fun j : ℕ ↦ if k + 1 ≤ j then seq_u (j - k) else 0)
              t Measure.count :=
            eLpNorm_count_const_mul_le ht c_hi _
        _ ≤ c_hi * MeasureTheory.eLpNorm seq_u t Measure.count :=
            mul_le_mul_right (eLpNorm_count_shift_high_le ht k seq_u) _
        _ ≤ ENNReal.ofReal (1 * (k : ℝ) ^ invParam t *
              residueCard K ^ ((k : ℝ) * (s - invParam r))) * besovENorm fc s r t u := by
            rw [besovENorm_def]
            refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
            rw [one_mul]
            exact le_mul_of_one_le_left (Real.rpow_nonneg (residueCard_pos K).le _) hk_rpow_ge1
    have hlow0_bound : MeasureTheory.eLpNorm low0 t Measure.count ≤
        ENNReal.ofReal (c₀ * (k : ℝ) ^ invParam t *
          residueCard K ^ ((k : ℝ) * (s - invParam r))) * besovENorm fc s r t u := by
      have hlow0_eq : low0 = fun j : ℕ ↦ if j ∈ ({0} : Finset ℕ) then low0 j else 0 := by
        ext j; by_cases hj : j = 0 <;> simp [hj, low0]
      have hlow0_at0 : ({0} : Finset ℕ).sup low0 =
          MeasureTheory.eLpNorm (lpProjFn fc 0 (dilateDist ϖ (k : ℤ) u)) r μ := by
        rw [Finset.sup_singleton]
        dsimp only [low0]
        simp
      rw [hlow0_eq]
      calc MeasureTheory.eLpNorm (fun j : ℕ ↦ if j ∈ ({0} : Finset ℕ) then low0 j else 0)
            t Measure.count
        _ ≤ ENNReal.ofReal ((({0} : Finset ℕ).card : ℝ) ^ invParam t) *
              ({0} : Finset ℕ).sup low0 :=
            eLpNorm_count_finset_le_card_rpow ht ({0} : Finset ℕ) low0
        _ = MeasureTheory.eLpNorm (lpProjFn fc 0 (dilateDist ϖ (k : ℤ) u)) r μ := by
            rw [Finset.card_singleton, Nat.cast_one, Real.one_rpow, ENNReal.ofReal_one, one_mul,
              hlow0_at0]
        _ ≤ ENNReal.ofReal (c₀ * residueCard K ^ ((k : ℝ) * (s - invParam r))) *
              besovENorm fc s r t u :=
            eLpNorm_lpProjFn_dilateDist_zero_le fc ht hσ0 hσ_lt.le hc₀ hmult hϖ k hu_mem
        _ ≤ ENNReal.ofReal (c₀ * (k : ℝ) ^ invParam t *
              residueCard K ^ ((k : ℝ) * (s - invParam r))) * besovENorm fc s r t u := by
            refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
            calc c₀ * residueCard K ^ ((k : ℝ) * (s - invParam r))
              _ = c₀ * 1 * residueCard K ^ ((k : ℝ) * (s - invParam r)) := by ring
              _ ≤ c₀ * (k : ℝ) ^ invParam t *
                    residueCard K ^ ((k : ℝ) * (s - invParam r)) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hk_rpow_ge1 hc₀.le)
                    (Real.rpow_nonneg (residueCard_pos K).le _)
    have hmid_bound : MeasureTheory.eLpNorm mid t Measure.count ≤
        ENNReal.ofReal (C_mid * (k : ℝ) ^ invParam t *
          residueCard K ^ ((k : ℝ) * (s - invParam r))) * besovENorm fc s r t u := by
      set S : Finset ℕ := Finset.Icc 1 k
      have hmid_eq : mid = fun j : ℕ ↦ if j ∈ S then mid j else 0 := by
        ext j
        by_cases hj : 1 ≤ j ∧ j ≤ k
        · have hjS : j ∈ S := Finset.mem_Icc.mpr hj
          rw [ite_eq_left_iff.mpr fun h ↦ (h hjS).elim]
        · have hjS : j ∉ S := fun h ↦ hj (Finset.mem_Icc.mp h)
          rw [ite_eq_right_iff.mpr fun h ↦ (hjS h).elim]
          dsimp only [mid]
          rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim]
      rw [hmid_eq]
      have hsup_le : S.sup mid ≤
          ENNReal.ofReal (C_mid * residueCard K ^ ((k : ℝ) * (s - invParam r))) *
            besovENorm fc s r t u := by
        refine Finset.sup_le fun j hjS ↦ ?_
        obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hjS
        dsimp only [mid]
        rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hj1, hjk⟩).elim]
        exact eLpNorm_lpProjFn_dilateDist_succ_le fc ht hσ0 hσ_lt.le hc₀ hmult hϖ hj1 hjk hu_mem
      have hcard_S : (S.card : ℝ) = (k : ℝ) := by
        dsimp only [S]
        rw [Nat.card_Icc]
        have hsub : k + 1 - 1 = k := by omega
        rw [hsub]
      calc MeasureTheory.eLpNorm (fun j : ℕ ↦ if j ∈ S then mid j else 0) t Measure.count
        _ ≤ ENNReal.ofReal ((S.card : ℝ) ^ invParam t) * S.sup mid :=
            eLpNorm_count_finset_le_card_rpow ht S mid
        _ ≤ ENNReal.ofReal ((k : ℝ) ^ invParam t) *
              (ENNReal.ofReal (C_mid * residueCard K ^ ((k : ℝ) * (s - invParam r))) *
                besovENorm fc s r t u) := by
            rw [hcard_S]
            exact mul_le_mul_right hsup_le _
        _ = ENNReal.ofReal (C_mid * (k : ℝ) ^ invParam t *
              residueCard K ^ ((k : ℝ) * (s - invParam r))) * besovENorm fc s r t u := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hk_pos.le _)]
            congr 2
            ring
    set B : ℝ≥0∞ := ENNReal.ofReal ((k : ℝ) ^ invParam t *
      residueCard K ^ ((k : ℝ) * (s - invParam r))) * besovENorm fc s r t u
    have hhi_B : MeasureTheory.eLpNorm hi t Measure.count ≤ ENNReal.ofReal 1 * B := by
      refine hhi_bound.trans_eq ?_
      dsimp only [B]; rw [← mul_assoc, ← ENNReal.ofReal_mul zero_le_one, mul_assoc]
    have hlow0_B : MeasureTheory.eLpNorm low0 t Measure.count ≤ ENNReal.ofReal c₀ * B := by
      refine hlow0_bound.trans_eq ?_
      dsimp only [B]; rw [← mul_assoc, ← ENNReal.ofReal_mul hc₀.le]; congr 2; ring
    have hmid_B : MeasureTheory.eLpNorm mid t Measure.count ≤ ENNReal.ofReal C_mid * B := by
      refine hmid_bound.trans_eq ?_
      dsimp only [B]; rw [← mul_assoc, ← ENNReal.ofReal_mul hC_mid_pos.le]; congr 2; ring
    rw [hdecomp]
    calc MeasureTheory.eLpNorm ((hi + low0) + mid) t Measure.count
      _ ≤ ENNReal.ofReal c_tri *
            (MeasureTheory.eLpNorm (hi + low0) t Measure.count +
              MeasureTheory.eLpNorm mid t Measure.count) := htri (hi + low0) mid
      _ ≤ ENNReal.ofReal c_tri *
            (ENNReal.ofReal c_tri *
              (MeasureTheory.eLpNorm hi t Measure.count +
                MeasureTheory.eLpNorm low0 t Measure.count) +
              MeasureTheory.eLpNorm mid t Measure.count) :=
          mul_le_mul_right (add_le_add_left (htri hi low0) _) _
      _ ≤ ENNReal.ofReal c_tri *
            (ENNReal.ofReal c_tri * (ENNReal.ofReal 1 * B + ENNReal.ofReal c₀ * B) +
              ENNReal.ofReal C_mid * B) :=
          mul_le_mul_right (add_le_add (mul_le_mul_right (add_le_add hhi_B hlow0_B) _) hmid_B) _
      _ ≤ ENNReal.ofReal c_tri *
            (ENNReal.ofReal c_tri * (ENNReal.ofReal 1 * B + ENNReal.ofReal c₀ * B) +
              ENNReal.ofReal c_tri * (ENNReal.ofReal C_mid * B)) := by
          refine mul_le_mul_right (add_le_add_right ?_ _) _
          exact le_mul_of_one_le_left'
            (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hc_tri1)
      _ = ENNReal.ofReal (c * (k : ℝ) ^ invParam t *
            residueCard K ^ ((k : ℝ) * (s - invParam r))) * besovENorm fc s r t u := by
          dsimp only [c, B]
          rw [← mul_add, ← mul_assoc, ← add_mul, ← add_mul, ← mul_assoc,
            ← ENNReal.ofReal_add zero_le_one hc₀.le,
            ← ENNReal.ofReal_add (by positivity) hC_mid_pos.le,
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity),
            ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          ring

/-- **Theorem 3.1 (`main.tex` lines 559--565, real-valued Besov norm)**:
for every $0 < r, t \le \infty$, $s > \sigma_r = \max(\frac{1}{r} - 1, 0)$, and uniformizer
$\mathfrak{p}$ of $K$, there exists $c > 0$ (independent of $k$ and $u$) such that for all
$k \in \mathbb{N}$ with $k \ge 1$ and all $u \in B_{rt}^s(K)$,
$$\|T_k u\|_{B_{rt}^s(K)} \le c\,k^{1/t}\,q^{k(s - 1/r)}\,\|u\|_{B_{rt}^s(K)}.$$ -/
theorem dilationOperator_besovNorm_bound (fc : FundamentalChar K) {s : ℝ} {r t : ℝ≥0∞}
    (hr : 0 < r) (ht : 0 < t) (hs : sigmaCrit r < s) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ), 1 ≤ k → ∀ (u : DistributionSpace K),
      MemBesov fc s r t u →
        besovNorm fc s r t (dilateDist ϖ (k : ℤ) u) ≤
          c * (k : ℝ) ^ invParam t * residueCard K ^ ((k : ℝ) * (s - invParam r)) *
            besovNorm fc s r t u := by
  obtain ⟨c, hc, hbound⟩ := dilationOperator_besovENorm_bound fc hr ht hs hϖ
  refine ⟨c, hc, fun k hk u hu ↦ ?_⟩
  rw [besovNorm_def, besovNorm_def]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_nonneg : 0 ≤ c * (k : ℝ) ^ invParam t *
      residueCard K ^ ((k : ℝ) * (s - invParam r)) :=
    mul_nonneg (mul_nonneg hc.le (Real.rpow_nonneg hk_pos.le _))
      (Real.rpow_nonneg (residueCard_pos K).le _)
  have hrhs_ne_top :
      ENNReal.ofReal (c * (k : ℝ) ^ invParam t *
        residueCard K ^ ((k : ℝ) * (s - invParam r))) * besovENorm fc s r t u ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (memBesov_def fc s r t u ▸ hu).ne
  calc (besovENorm fc s r t (dilateDist ϖ (k : ℤ) u)).toReal
    _ ≤ (ENNReal.ofReal (c * (k : ℝ) ^ invParam t *
          residueCard K ^ ((k : ℝ) * (s - invParam r))) * besovENorm fc s r t u).toReal :=
        ENNReal.toReal_mono hrhs_ne_top (hbound k hk u)
    _ = c * (k : ℝ) ^ invParam t * residueCard K ^ ((k : ℝ) * (s - invParam r)) *
          (besovENorm fc s r t u).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hfac_nonneg]

omit [MeasurableSpace K] [BorelSpace K] in
private lemma homeomorph_mulLeft₀_preimage_image (u : Kˣ) (U : Set K) :
    (Homeomorph.mulLeft₀ (u : K) u.ne_zero) ⁻¹'
      ((Homeomorph.mulLeft₀ (u : K) u.ne_zero) '' U) = U :=
  (Homeomorph.mulLeft₀ (u : K) u.ne_zero).preimage_image U

/-- Local integrability is preserved under dilation $(T_k f)(x) = f(\mathfrak{p}^{-k} x)$. -/
theorem locallyIntegrable_dilateFn (ϖ : Kˣ) (k : ℤ) {f : K → ℂ}
    (hf : LocallyIntegrable f (TauCeti.localAddHaar K)) :
    LocallyIntegrable (dilateFn ϖ k f) (TauCeti.localAddHaar K) := by
  let μ := TauCeti.localAddHaar K
  let u : Kˣ := ϖ ^ (-k : ℤ)
  let e : K ≃ₜ K := Homeomorph.mulLeft₀ (u : K) u.ne_zero
  intro x₀
  let U : Set K := x₀ +ᵥ TauCeti.valuationBall K 0
  have hU_nhds : U ∈ 𝓝 x₀ :=
    ((isOpen_valuationBall (K := K) 0).vadd x₀).mem_nhds
      ⟨0, TauCeti.zero_mem_valuationBall 0, by simp⟩
  have hU_comp : IsCompact U := (isCompact_valuationBall (K := K) 0).vadd x₀
  refine ⟨U, hU_nhds, ?_⟩
  have heU_comp : IsCompact (e '' U) := hU_comp.image e.continuous
  have hf_on : IntegrableOn f (e '' U) μ := hf.integrableOn_isCompact heU_comp
  have hmap_restr : (μ.restrict U).map e =
      ENNReal.ofReal (localAbs K ((u⁻¹ : Kˣ) : K)) • (μ.restrict (e '' U)) := by
    have hpre : e ⁻¹' (e '' U) = U := e.preimage_image U
    have hrm : (μ.restrict (e ⁻¹' (e '' U))).map e = (μ.map e).restrict (e '' U) :=
      (e.measurableEmbedding.restrict_map μ (e '' U)).symm
    rw [hpre, map_mulLeft_localAddHaar, Measure.restrict_smul] at hrm
    exact hrm
  have hint_map : Integrable f ((μ.restrict U).map e) := by
    rw [hmap_restr]
    exact hf_on.smul_measure ENNReal.ofReal_ne_top
  exact (e.measurableEmbedding.integrable_map_iff.mp hint_map).congr
    (Filter.Eventually.of_forall fun x ↦ rfl)

/-- Distributional compatibility of $(T_k f)(x) = f(\mathfrak{p}^{-k} x)$: for every
$f \in L^1_{\mathrm{loc}}(K)$, $\Lambda_{T_k f} = T_k \Lambda_f$ in $S'(K)$. -/
theorem ofLocallyIntegrable_dilateFn {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (k : ℤ) {f : K → ℂ}
    (hf : LocallyIntegrable f (TauCeti.localAddHaar K))
    (hfk : LocallyIntegrable (dilateFn ϖ k f) (TauCeti.localAddHaar K)) :
    ofLocallyIntegrable (dilateFn ϖ k f) hfk = dilateDist ϖ k (ofLocallyIntegrable f hf) := by
  ext φ
  rw [ofLocallyIntegrable_apply, dilateDist_apply, ofLocallyIntegrable_apply]
  let u : Kˣ := ϖ ^ (-k : ℤ)
  have hu_inv : u⁻¹ = ϖ ^ k := by dsimp only [u]; rw [← zpow_neg, neg_neg]
  have harg (x : K) :
      dilateFn ϖ k f x * φ.1 x = f ((u : K) * x) * (dilateTest ϖ k φ).1 ((u : K) * x) := by
    rw [dilateFn_apply, dilateTest_apply]
    congr 2
    rw [← mul_assoc, ← Units.val_mul, ← hu_inv, inv_mul_cancel, Units.val_one, one_mul]
  simp_rw [harg]
  rw [integral_mul_left_localAddHaar_dil u (fun y ↦ f y * (dilateTest ϖ k φ).1 y),
    hu_inv, localAbs_zpow_uniformizer hϖ k]

/-- **Introduction `Theorem 1.1` (`main.tex` lines 268--274)**: for every $0 < r, t \le \infty$,
$s > \sigma_r = \max(\frac{1}{r} - 1, 0)$, and uniformizer $\mathfrak{p}$ of $K$, there exists
$c > 0$ such that for all $k \in \mathbb{N}$ with $k \ge 1$ and every locally integrable function
$f \in B_{rt}^s(K)$, $(T_k f)(x) = f(\mathfrak{p}^{-k} x)$ satisfies
$$\|T_k f\|_{B_{rt}^s(K)} \le c\,k^{1/t}\,q^{k(s - 1/r)}\,\|f\|_{B_{rt}^s(K)}.$$ -/
theorem dilationOperator_besovNorm_ofLocallyIntegrable (fc : FundamentalChar K) {s : ℝ}
    {r t : ℝ≥0∞} (hr : 0 < r) (ht : 0 < t) (hs : sigmaCrit r < s) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ), 1 ≤ k →
      ∀ (f : K → ℂ) (hf : LocallyIntegrable f (TauCeti.localAddHaar K)),
        MemBesov fc s r t (ofLocallyIntegrable f hf) →
          besovNorm fc s r t
              (ofLocallyIntegrable (dilateFn ϖ (k : ℤ) f)
                (locallyIntegrable_dilateFn ϖ (k : ℤ) hf)) ≤
            c * (k : ℝ) ^ invParam t * residueCard K ^ ((k : ℝ) * (s - invParam r)) *
              besovNorm fc s r t (ofLocallyIntegrable f hf) := by
  obtain ⟨c, hc, hbound⟩ := dilationOperator_besovNorm_bound fc hr ht hs hϖ
  refine ⟨c, hc, fun k hk f hf hu ↦ ?_⟩
  rw [ofLocallyIntegrable_dilateFn hϖ (k : ℤ) hf]
  exact hbound k hk (ofLocallyIntegrable f hf) hu

end DilationOperators

end Papers.arxiv_2111_10741
