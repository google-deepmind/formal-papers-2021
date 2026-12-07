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
public import Papers.arxiv_2111_10741.FourierAnalysis

import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Topology.Algebra.Support
import Papers.arxiv_2111_10741.FrequencySeries
import Papers.arxiv_2111_10741.LittlewoodPaley

/-!
# $H^s_2(K)$ Sobolev Spaces, Test-Space Besov Embedding, and Dyadic Dilation $H^\sigma_2$ Bounds

This module formalizes the $H^s_2(K)$ Bessel-potential characterization (`Section 2.4`), the
test-space Besov embedding (`Remark 2.12`), and the sharp $H^\sigma_2(K)$ upper bounds (plus
counterexamples to the printed equalities) for dilated canonical dyadic functions (`Section 3`)
from Ashraf and Jahan (`arXiv:2111.10741`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_10741.exists_valuationBall_superset_of_isCompact`: every compact subset of
  $K$ lies in some fractional ideal $\mathfrak{P}^{-N}$.
* `Papers.arxiv_2111_10741.ofLocallyIntegrable_ae_eq`: uniqueness of $L^1_{\mathrm{loc}}(K)$
  representatives in $S'(K)$.
* `Papers.arxiv_2111_10741.MemSobolevH2`, `Papers.arxiv_2111_10741.distSobolevH2ENorm`,
  `Papers.arxiv_2111_10741.distSobolevH2Norm`: $H^s_2(K)$ membership and norms on $S'(K)$.
* `Papers.arxiv_2111_10741.fourierDist_ofLocallyIntegrable_testSpace`:
  $\mathcal{F}(\Lambda_\phi) = \Lambda_{\mathcal{F}\phi}$ for $\phi \in S(K)$.
* `Papers.arxiv_2111_10741.ofLocallyIntegrable_memBesov_of_mem_testSpace`:
  $S(K) \subset B_{rt}^s(K)$ for all $0 < r, t \le \infty$ and $s \in \mathbb{R}$ (`Remark 2.12`).
* `Papers.arxiv_2111_10741.continuous_localAbs`: continuity of $|\cdot|_K$ on $K$.
* `Papers.arxiv_2111_10741.sobolevH2Norm_dilate_canonicalDyadic_zero_le`,
  `Papers.arxiv_2111_10741.sobolevH2Norm_dilate_canonicalDyadic_succ_le`: sharp $H^\sigma_2(K)$
  upper bounds for dilated canonical dyadic functions (`Section 3`).
* `Papers.arxiv_2111_10741.erratum_sobolevH2Norm_dilate_zero_ne`,
  `Papers.arxiv_2111_10741.erratum_sobolevH2Norm_dilate_succ_ne`: counterexamples to the
  printed $H^\sigma_2(K)$ equalities in `Section 3`.

## Source correspondence

* `main.tex` (`arXiv:2111.10741`):
  - `Section 2.4` (`Remark 2.12`, line 514): `ofLocallyIntegrable_memBesov_of_mem_testSpace`.
  - `Section 2.4` (lines 533--541): `MemSobolevH2`, `distSobolevH2ENorm`, `distSobolevH2Norm`,
    `fourierDist_ofLocallyIntegrable_testSpace`.
  - `Section 3` (lines 622--656): `sobolevH2Norm_dilate_canonicalDyadic_zero_le`,
    `sobolevH2Norm_dilate_canonicalDyadic_succ_le`, `erratum_sobolevH2Norm_dilate_zero_ne`,
    `erratum_sobolevH2Norm_dilate_succ_ne`.

## Formalization Notes

* In `Section 3` (lines 628 and 656), the identities
  ($\|\phi_0(\mathfrak{p}^{-k}\cdot) \mid H_2^\sigma\| = q^{k(\sigma - 1/2)}$ and
  $\|\phi_1(\mathfrak{p}^{j-k-1}\cdot) \mid H_2^\sigma\| =
  (q-1)^{1/2} q^{(k-j+1)(\sigma - 1/2)}$)
  are stated as equalities for $\sigma > \frac{1}{\min(r,1)} - \frac{1}{2} > 0$, whereas on
  $\mathfrak{P}^1 \subset \mathcal{O}_K$ one has $|\mathfrak{p}^{-m}\xi|_K \le q^{m-1} < q^m$
  (so $\langle \mathfrak{p}^{-1}\xi \rangle = 1 < q$ for $m = 1$). For $k = j = 1$, $\sigma = 1$,
  the true squared norms are $q - 1 + q^{-2}$ and $(q - 1)(1 + (q - 1)/q^2)$, strictly smaller
  than $q$ and $(q - 1)q$ (`erratum_sobolevH2Norm_dilate_zero_ne`,
  `erratum_sobolevH2Norm_dilate_succ_ne`). The sharp upper bounds hold for all $\sigma \ge 0$
  (`sobolevH2Norm_dilate_canonicalDyadic_zero_le`, `sobolevH2Norm_dilate_canonicalDyadic_succ_le`),
  which suffices for the Section 3 estimates.
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2111_10741

section CompactCoveringAndUniqueness

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private lemma valuationBall_antitone : Antitone (TauCeti.valuationBall K) :=
  fun _ _ hmn _ hx ↦ hx.elim Or.inl fun h ↦ Or.inr ((WithZero.exp_le_exp.mpr hmn).trans h)

private lemma mem_valuationBall_of_nonzero (x : K) : ∃ m : ℤ, x ∈ TauCeti.valuationBall K m := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, TauCeti.zero_mem_valuationBall 0⟩
  · refine ⟨(TauCeti.normalizedValuation K (Units.mk0 x hx)).toAdd, Or.inr ?_⟩
    have hc := TauCeti.normalizedValuationWithZero_coe (Units.mk0 x hx)
    rw [Units.val_mk0] at hc; rw [hc, WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]

/-- Every compact subset $\Omega \subseteq K$ is contained in some ball $\mathfrak{P}^{-N}$
with $N \in \mathbb{N}$. -/
theorem exists_valuationBall_superset_of_isCompact {Ω : Set K} (hΩ : IsCompact Ω) :
    ∃ N : ℕ, Ω ⊆ TauCeti.valuationBall K (-(N : ℤ)) := by
  classical
  obtain ⟨t₀, -, ht₀_cov⟩ := hΩ.elim_nhds_subcover (fun x ↦ x +ᵥ TauCeti.valuationBall K 0)
    fun x _ ↦ ((isOpen_valuationBall 0).vadd x).mem_nhds
      ⟨0, TauCeti.zero_mem_valuationBall _, add_zero x⟩
  by_cases hne : t₀.Nonempty
  · choose mx hmx using mem_valuationBall_of_nonzero (K := K)
    set N : ℕ := (-min 0 (t₀.inf' hne mx)).toNat
    refine ⟨N, fun ξ hξ ↦ ?_⟩
    rcases mem_iUnion₂.mp (ht₀_cov hξ) with ⟨x, hx, u, hu, rfl⟩
    dsimp only; rw [vadd_eq_add]
    exact TauCeti.add_mem_valuationBall
      (valuationBall_antitone (by dsimp only [N]; have := Finset.inf'_le mx hx; omega) (hmx x))
      (valuationBall_antitone (by dsimp only [N]; omega) hu)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
    exact ⟨0, fun ξ hξ ↦ False.elim (by simpa using ht₀_cov hξ)⟩

private lemma exists_valuationBall_subset_of_mem_nhds_zero {U : Set K} (hU : U ∈ 𝓝 (0 : K)) :
    ∃ m : ℤ, TauCeti.valuationBall K m ⊆ U := by
  let e : K ≃ₜ (Fin 1 → K) := (Homeomorph.funUnique (Fin 1) K).symm
  obtain ⟨m, hm⟩ := TauCeti.exists_localLatticeBox_subset_of_mem_nhds_zero
    (e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa [e] using hU))
  exact ⟨m, fun x hx ↦ by simpa [e] using hm (TauCeti.mem_localLatticeBox_iff.mpr fun _ ↦ hx)⟩

variable [MeasurableSpace K] [BorelSpace K]

/-- Two locally integrable functions that induce the same distribution in $S'(K)$ agree almost
everywhere with respect to $\mu_K$. -/
theorem ofLocallyIntegrable_ae_eq {f g : K → ℂ}
    (hf : LocallyIntegrable f (TauCeti.localAddHaar K))
    (hg : LocallyIntegrable g (TauCeti.localAddHaar K))
    (heq : ofLocallyIntegrable f hf = ofLocallyIntegrable g hg) :
    f =ᵐ[TauCeti.localAddHaar K] g :=
  ae_eq_of_ofLocallyIntegrable_eq hf hg heq

end CompactCoveringAndUniqueness

/-! ### Bessel-Potential Sobolev Space $H^s_2(K)$ and Distributional Fourier Transform -/

section SobolevH2

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- Membership $M \in H^s_2(K)$ (`Section 2.4`, line 535): $M \in S'(K)$ whose distributional
Fourier transform $\mathcal{F}M$ is represented by a locally integrable function $\widehat{M}$
with $\|\langle \cdot \rangle^s \widehat{M}\|_{L^2(K)} < \infty$. -/
def MemSobolevH2 (fc : FundamentalChar K) (s : ℝ) (M : DistributionSpace K) : Prop :=
  ∃ (mHat : K → ℂ) (hmHat : LocallyIntegrable mHat (TauCeti.localAddHaar K)),
    fourierDist fc M = ofLocallyIntegrable mHat hmHat ∧ sobolevH2ENorm s mHat < ⊤

theorem memSobolevH2_def (fc : FundamentalChar K) (s : ℝ) (M : DistributionSpace K) :
    MemSobolevH2 fc s M =
      ∃ (mHat : K → ℂ) (hmHat : LocallyIntegrable mHat (TauCeti.localAddHaar K)),
        fourierDist fc M = ofLocallyIntegrable mHat hmHat ∧ sobolevH2ENorm s mHat < ⊤ :=
  (by rw [MemSobolevH2] : MemSobolevH2 fc s M = _)

/-- The extended $H^s_2(K)$ Sobolev norm $\|M \mid H^s_2\| \in [0, \infty]$ for $M \in S'(K)$. -/
noncomputable def distSobolevH2ENorm (fc : FundamentalChar K) (s : ℝ)
    (M : DistributionSpace K) : ℝ≥0∞ := by
  classical
  exact if h : MemSobolevH2 fc s M then sobolevH2ENorm s h.choose else ⊤

/-- The real-valued $H^s_2(K)$ Sobolev norm $\|M \mid H^s_2\| \in \mathbb{R}$ for $M \in S'(K)$. -/
noncomputable def distSobolevH2Norm (fc : FundamentalChar K) (s : ℝ)
    (M : DistributionSpace K) : ℝ :=
  (distSobolevH2ENorm fc s M).toReal

theorem distSobolevH2Norm_def (fc : FundamentalChar K) (s : ℝ) (M : DistributionSpace K) :
    distSobolevH2Norm fc s M = (distSobolevH2ENorm fc s M).toReal :=
  (by rw [distSobolevH2Norm] : distSobolevH2Norm fc s M = _)

/-- Any $L^1_{\mathrm{loc}}(K)$ representative $\widehat{M}$ of $\mathcal{F}M$ with finite
$H^s_2(K)$ norm determines `distSobolevH2ENorm fc s M`. -/
theorem distSobolevH2ENorm_eq_of_fourierDist_eq (fc : FundamentalChar K) (s : ℝ)
    {M : DistributionSpace K} {mHat : K → ℂ}
    {hmHat : LocallyIntegrable mHat (TauCeti.localAddHaar K)}
    (hM : fourierDist fc M = ofLocallyIntegrable mHat hmHat)
    (hfin : sobolevH2ENorm s mHat < ⊤) :
    distSobolevH2ENorm fc s M = sobolevH2ENorm s mHat := by
  classical
  have hmem : MemSobolevH2 fc s M := ⟨mHat, hmHat, hM, hfin⟩
  rw [distSobolevH2ENorm]; split_ifs
  obtain ⟨hm₀, hM₀, _⟩ := hmem.choose_spec
  exact MeasureTheory.eLpNorm_congr_ae
    ((ofLocallyIntegrable_ae_eq hm₀ hmHat (hM₀.symm.trans hM)).mono fun ξ hξ ↦ by simp [hξ])

/-- For every test function $\phi \in S(K)$, the distributional Fourier transform of
$\Lambda_\phi$ coincides with $\Lambda_{\mathcal{F}\phi}$. -/
theorem fourierDist_ofLocallyIntegrable_testSpace (fc : FundamentalChar K) (φ : TestSpace K)
    (hφ : LocallyIntegrable φ.1 (TauCeti.localAddHaar K))
    (hFφ : LocallyIntegrable (fourierTest fc φ.1) (TauCeti.localAddHaar K)) :
    fourierDist fc (ofLocallyIntegrable φ.1 hφ) =
      ofLocallyIntegrable (fourierTest fc φ.1) hFφ := by
  ext ψ; rw [fourierDist_apply, ofLocallyIntegrable_apply, ofLocallyIntegrable_apply,
    coe_fourierTestElem]
  exact (fourierTest_adjoint fc φ.2 ψ.2).symm

end SobolevH2

/-! ### Test-Space Besov Embedding $S(K) \subset B_{rt}^s(K)$ (`Remark 2.12`) -/

section TestSpaceBesov

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

private lemma eLpNorm_lt_top_of_mem_testSpace (r : ℝ≥0∞) {φ : K → ℂ} (hφ : φ ∈ TestSpace K) :
    MeasureTheory.eLpNorm φ r (TauCeti.localAddHaar K) < ⊤ := by
  rcases TauCeti.mem_localSchwartz_iff.mp hφ with ⟨hφ_lc, hφ_supp⟩
  obtain ⟨B, hB⟩ := hφ_supp.isCompact.exists_bound_of_continuousOn hφ_lc.continuous.continuousOn
  have hpt (x : K) : ‖φ x‖ₑ ≤ ‖(tsupport φ).indicator (fun _ ↦ max B 0) x‖ₑ := by
    by_cases hx : x ∈ tsupport φ
    · rw [Set.indicator_of_mem hx, eNorm_le_iff_norm_le, Real.norm_of_nonneg (le_max_right B 0)]
      exact (hB x hx).trans (le_max_left B 0)
    · simp [image_eq_zero_of_notMem_tsupport hx, hx]
  exact (MeasureTheory.eLpNorm_mono_eNorm hφ_lc.continuous.aestronglyMeasurable hpt).trans_lt
    ((MeasureTheory.eLpNorm_indicator_const_le (max B 0) r
      hφ_supp.isClosed.nullMeasurableSet).trans_lt
      (ENNReal.mul_lt_top eNorm_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hφ_supp.isCompact.measure_ne_top)))

/-- `Remark 2.12` (line 514): every Bruhat--Schwartz test function $\phi \in S(K)$ belongs to
$B_{rt}^s(K)$ for all $0 < r, t \le \infty$ and $s \in \mathbb{R}$. -/
theorem ofLocallyIntegrable_memBesov_of_mem_testSpace (fc : FundamentalChar K)
    (s : ℝ) {r t : ℝ≥0∞} (ht : 0 < t) (φ : TestSpace K)
    (hφ : LocallyIntegrable φ.1 (TauCeti.localAddHaar K)) :
    MemBesov fc s r t (ofLocallyIntegrable φ.1 hφ) := by
  rw [memBesov_def, besovENorm_def]
  let Fφ : TestSpace K := fourierTestElem fc φ
  obtain ⟨N, hN⟩ := exists_valuationBall_superset_of_isCompact
    (TauCeti.mem_localSchwartz_iff.mp Fφ.2).2.isCompact
  have hlp_eq (j : ℕ) (x : K) : lpProjFn fc j (ofLocallyIntegrable φ.1 hφ) x =
      invFourierTest fc (fun ξ ↦ canonicalDyadic K j ξ * Fφ.1 ξ) x := by
    rw [lpProjFn_ofLocallyIntegrable]
    have hprod_mem : (fun ξ ↦ canonicalDyadic K j ξ * fc.χ (x * ξ)) ∈ TestSpace K := by
      rcases TauCeti.mem_localSchwartz_iff.mp (canonicalDyadic_mem_testSpace K j) with ⟨hlc, hsupp⟩
      have hχ_lc : IsLocallyConstant (fun ξ : K ↦ fc.χ (x * ξ)) := by
        rw [IsLocallyConstant.iff_eventually_eq]; intro ξ₀
        have hcont : ContinuousAt (fun u : K ↦ x * u) 0 :=
          (continuous_const.mul continuous_id).continuousAt
        obtain ⟨m, hm⟩ := exists_valuationBall_subset_of_mem_nhds_zero (hcont.preimage_mem_nhds (by
          rw [mul_zero]; exact (isOpen_valuationBall (K := K) 0).mem_nhds
            (TauCeti.zero_mem_valuationBall 0)))
        filter_upwards [((isOpen_valuationBall m).vadd ξ₀).mem_nhds
          ⟨0, TauCeti.zero_mem_valuationBall _, by simp⟩] with ξ ⟨u, hu, hξu⟩
        have hξ_eq : ξ = ξ₀ + u := by dsimp only at hξu; rw [vadd_eq_add] at hξu; exact hξu.symm
        rw [hξ_eq, mul_add, AddChar.map_add_eq_mul, fc.trivial_on_integer _ (hm hu), mul_one]
      exact TauCeti.mem_localSchwartz_iff.mpr ⟨hlc.mul hχ_lc, hsupp.mul_right⟩
    rw [invFourierTest_def, show (∫ ξ, (canonicalDyadic K j ξ * Fφ.1 ξ) * fc.χ (x * ξ)
      ∂(TauCeti.localAddHaar K)) = ∫ ξ, Fφ.1 ξ * (canonicalDyadic K j ξ * fc.χ (x * ξ))
        ∂(TauCeti.localAddHaar K) from integral_congr_ae (Filter.Eventually.of_forall fun _ ↦
          by ring)]
    change _ = ∫ ξ, fourierTest fc φ.1 ξ * (canonicalDyadic K j ξ * fc.χ (x * ξ))
      ∂(TauCeti.localAddHaar K)
    rw [fourierTest_adjoint fc φ.2 hprod_mem]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_); dsimp only
    rw [fourierTest_def, invFourierTest_def, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_); dsimp only
    have hphase : star (fc.χ (t * ξ)) * fc.χ (x * ξ) = fc.χ ((x - t) * ξ) := by
      rw [← fc.isSmoothUnitary.apply_neg, ← AddChar.map_add_eq_mul]; congr 1; ring
    rw [← hphase]; ring
  have hvanish : ∀ j ∉ Finset.range (N + 1),
      lpProjFn fc j (ofLocallyIntegrable φ.1 hφ) = 0 := by
    intro j hj; rw [Finset.mem_range, not_lt] at hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    ext x; rw [hlp_eq, invFourierTest_def, Pi.zero_apply]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ξ ↦ ?_); dsimp only
    by_cases hξ : ξ ∈ TauCeti.valuationBall K (-(N : ℤ))
    · have hnot_s : ξ ∉ TauCeti.valuationSphere K (-((m + 1 : ℕ) : ℤ)) := by
        rw [TauCeti.valuationSphere_eq_sdiff, Set.mem_sdiff, not_and_or]; right; push Not
        exact valuationBall_antitone (by omega) hξ
      rw [canonicalDyadic_succ, Set.indicator_of_notMem hnot_s]; simp
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hξ (hN h)]; simp
  let seq : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (residueCard K ^ (s * (j : ℝ))) *
    MeasureTheory.eLpNorm (lpProjFn fc j (ofLocallyIntegrable φ.1 hφ)) r (TauCeti.localAddHaar K)
  have hseq_eq : seq = fun j : ℕ ↦ if j ∈ Finset.range (N + 1) then seq j else 0 := by
    ext j; by_cases hj : j ∈ Finset.range (N + 1)
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hj).elim]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim]; simp [seq, hvanish j hj]
  change MeasureTheory.eLpNorm seq t Measure.count < ⊤
  rw [hseq_eq]
  refine (eLpNorm_count_finset_le_card_rpow ht (Finset.range (N + 1)) seq).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((Finset.sup_lt_iff WithTop.top_pos).mpr fun j _
      ↦ ?_))
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  rw [show lpProjFn fc j (ofLocallyIntegrable φ.1 hφ) =
    invFourierTest fc (fun ξ ↦ canonicalDyadic K j ξ * Fφ.1 ξ) from funext (hlp_eq j)]
  exact eLpNorm_lt_top_of_mem_testSpace r (invFourierTest_mem fc (mulLocallyConstantTest
    (TauCeti.mem_localSchwartz_iff.mp (canonicalDyadic_mem_testSpace K j)).1 Fφ).2)

end TestSpaceBesov

/-! ### $H^\sigma_2(K)$ Estimates for Dilated Canonical Dyadic Functions (`Section 3`) -/

section Section3H2Bounds

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

omit [MeasurableSpace K] [BorelSpace K] in
private lemma uniformizer_zpow_mul_mem_valuationBall_zero_iff {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (m : ℤ) (ξ : K) :
    ((ϖ ^ m : Kˣ) : K) * ξ ∈ TauCeti.valuationBall K 0 ↔ ξ ∈ TauCeti.valuationBall K (-m) := by
  rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le,
    TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, map_mul, neg_zero, zpow_zero, neg_neg,
    TauCeti.normalizedAbsoluteValue_coe, TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ,
    toAdd_ofAdd]
  have hq : (0 : ℚ≥0) < (Nat.card 𝓀[K] : ℚ≥0) := by
    exact_mod_cast (Nat.card_pos : 0 < Nat.card 𝓀[K])
  refine ⟨fun h ↦ ?_, fun h ↦ (mul_le_mul_of_nonneg_left h (zpow_nonneg hq.le (-m))).trans_eq
    (by rw [← zpow_add₀ hq.ne', neg_add_cancel, zpow_zero])⟩
  have hm := mul_le_mul_of_nonneg_left h (zpow_nonneg hq.le m)
  rwa [← mul_assoc, ← zpow_add₀ hq.ne', add_neg_cancel, zpow_zero, one_mul, mul_one] at hm

omit [MeasurableSpace K] [BorelSpace K] in
private lemma japaneseBracket_rpow_le_of_mem_valuationBall_neg {σ : ℝ} (hσ : 0 ≤ σ) (m : ℕ)
    {ξ : K} (hξ : ξ ∈ TauCeti.valuationBall K (-(m : ℤ))) :
    japaneseBracket K ξ ^ σ ≤ residueCard K ^ ((m : ℝ) * σ) := by
  have habs : localAbs K ξ ≤ residueCard K ^ (m : ℝ) := by
    have hle := TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le.mp hξ
    rw [neg_neg, zpow_natCast] at hle; rw [localAbs_def, residueCard_def, Real.rpow_natCast]
    exact_mod_cast hle
  exact (Real.rpow_le_rpow (japaneseBracket_pos K ξ).le
    (max_le (Real.one_le_rpow (one_lt_residueCard K).le (Nat.cast_nonneg m)) habs) hσ).trans_eq
    (Real.rpow_mul (residueCard_pos K).le (m : ℝ) σ).symm

omit [MeasurableSpace K] [BorelSpace K] in
theorem continuous_localAbs : Continuous (localAbs K) := by
  rw [continuous_iff_continuousAt]; intro x₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε
    ((div_lt_one (residueCard_pos K)).mpr (one_lt_residueCard K))
  refine Filter.mem_of_superset (((isOpen_valuationBall (m : ℤ)).vadd x₀).mem_nhds
    ⟨0, TauCeti.zero_mem_valuationBall (m : ℤ), by simp⟩) fun x ⟨u, hu, hxu⟩ ↦ ?_
  have hxu' : x = x₀ + u := by dsimp only at hxu; rw [vadd_eq_add] at hxu; exact hxu.symm
  have hu_le : localAbs K u ≤ (1 / residueCard K) ^ m := by
    have hle := TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le.mp hu
    rw [localAbs_def, residueCard_def, one_div, inv_pow]
    simpa [zpow_neg, zpow_natCast] using (show (TauCeti.normalizedAbsoluteValue K u : ℝ) ≤
      (((Nat.card 𝓀[K] : ℚ≥0) ^ (-(m : ℤ)) : ℚ≥0) : ℝ) by exact_mod_cast hle)
  have htri (a b : K) : localAbs K (a + b) ≤ localAbs K a + localAbs K b :=
    (localAbs_add_le_max K a b).trans (max_le
      (le_add_of_nonneg_right (localAbs_nonneg K _)) (le_add_of_nonneg_left (localAbs_nonneg K _)))
  rw [hxu']; change dist (localAbs K (x₀ + u)) (localAbs K x₀) < ε; rw [Real.dist_eq, abs_lt]
  exact ⟨by have h1 := htri (x₀ + u) (-u); rw [add_neg_cancel_right, localAbs_neg] at h1
            linarith [lt_of_le_of_lt hu_le hm],
    by have h1 := htri x₀ u; linarith [lt_of_le_of_lt hu_le hm]⟩

omit [MeasurableSpace K] [BorelSpace K] in
private lemma continuous_japaneseBracket_rpow (σ : ℝ) :
    Continuous (fun ξ : K ↦ ((japaneseBracket K ξ ^ σ : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.comp
    ((continuous_const.max continuous_localAbs).rpow_const fun ξ ↦
      Or.inl (japaneseBracket_pos K ξ).ne')

private lemma continuous_fourierTest_dilate_canonicalDyadic (fc : FundamentalChar K)
    (ϖ : Kˣ) (m : ℤ) (j : ℕ) :
    Continuous (fourierTest fc (dilateFn ϖ m (canonicalDyadic K j))) := by
  have heq : dilateFn ϖ m (canonicalDyadic K j) =
      (dilateTest ϖ (-m) (canonicalDyadicElem K j)).1 := by
    ext ξ; simp [dilateFn_apply, dilateTest_apply, coe_canonicalDyadicElem]
  rw [heq]
  exact (TauCeti.mem_localSchwartz_iff.mp
    (fourierTest_mem fc (dilateTest ϖ (-m) (canonicalDyadicElem K j)).2)).1.continuous

private lemma localAddHaar_valuationSphere_neg_one :
    TauCeti.localAddHaar K (TauCeti.valuationSphere K (-1)) =
      ENNReal.ofReal (residueCard K - 1) := by
  let S : Set K := TauCeti.valuationSphere K (-1)
  have hball_eq : TauCeti.valuationBall K (-1) = S ∪ TauCeti.valuationBall K 0 := by
    dsimp only [S]; rw [TauCeti.valuationSphere_eq_sdiff, neg_add_cancel]
    exact (Set.sdiff_union_of_subset (valuationBall_antitone (by omega : (-1 : ℤ) ≤ 0))).symm
  have hdisj : Disjoint S (TauCeti.valuationBall K 0) := by
    dsimp only [S]; rw [TauCeti.valuationSphere_eq_sdiff, neg_add_cancel]; exact
      disjoint_sdiff_self_left
  have hvol_eq := measure_union (μ := TauCeti.localAddHaar K)
    hdisj (isOpen_valuationBall (K := K) 0).measurableSet
  rw [← hball_eq, TauCeti.localAddHaar_valuationBall, TauCeti.localAddHaar_valuationBall,
    neg_neg, zpow_one, neg_zero, zpow_zero] at hvol_eq
  rw [ENNReal.eq_sub_of_add_eq ENNReal.one_ne_top hvol_eq.symm, ENNReal.ofReal_sub _ zero_le_one,
    ENNReal.ofReal_one, residueCard_def, ENNReal.ofReal_natCast]

private lemma sobolevH2Norm_le_of_enorm_bound {σ : ℝ} {g : K → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (h : sobolevH2ENorm σ g ≤ ENNReal.ofReal B) : sobolevH2Norm σ g ≤ B := by
  rw [sobolevH2Norm_def]
  have hto := (ENNReal.toReal_le_toReal
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h) ENNReal.ofReal_ne_top).mpr h
  rwa [ENNReal.toReal_ofReal hB] at hto

private lemma eLpNorm_two_eq_ofReal_sqrt_integral {g : K → ℂ}
    (hg_meas : AEStronglyMeasurable g (TauCeti.localAddHaar K))
    (hg_int : Integrable (fun x ↦ ‖g x‖ ^ 2) (TauCeti.localAddHaar K)) :
    MeasureTheory.eLpNorm g 2 (TauCeti.localAddHaar K) =
      ENNReal.ofReal ((∫ x, ‖g x‖ ^ 2 ∂(TauCeti.localAddHaar K)) ^ (1 / 2 : ℝ)) := by
  let μ := TauCeti.localAddHaar K
  have hlint : (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ) = ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ :=
    lintegral_congr fun x ↦ by
      rw [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num, ENNReal.rpow_two, sq, sq,
        ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  rw [MeasureTheory.eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hg_meas,
    MeasureTheory.eLpNorm'_eq_lintegral_eNorm, hlint,
    ← ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
    show (1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num)]

private lemma fourierTest_dilate_canonicalDyadic_zero_eq (fc : FundamentalChar K) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (m : ℤ) (ξ : K) :
    fourierTest fc (dilateFn ϖ m (canonicalDyadic K 0)) ξ =
      ((residueCard K ^ (-m : ℤ) : ℝ) : ℂ) *
        (TauCeti.valuationBall K (-m)).indicator (fun _ ↦ (1 : ℂ)) ξ := by
  rw [fourierTest_dilate fc hϖ m, canonicalDyadic_zero, fourierTest_indicator_valuationBall]
  simp only [Pi.smul_apply, smul_eq_mul, neg_zero, zpow_zero, Complex.ofReal_one, one_mul]
  congr 1
  by_cases hξ : ξ ∈ TauCeti.valuationBall K (-m)
  · rw [Set.indicator_of_mem ((uniformizer_zpow_mul_mem_valuationBall_zero_iff hϖ m ξ).mpr hξ),
      Set.indicator_of_mem hξ]; rfl
  · rw [Set.indicator_of_notMem (mt (uniformizer_zpow_mul_mem_valuationBall_zero_iff hϖ m ξ).mp hξ),
      Set.indicator_of_notMem hξ]

/-- Sharp `Section 3` (line 628) $H^\sigma_2(K)$ upper bound for $\phi_0(\mathfrak{p}^{-k}\cdot)$:
$\|\phi_0(\mathfrak{p}^{-k}\cdot) \mid H_2^\sigma\| \le q^{k(\sigma - 1/2)}$ for all
$k \in \mathbb{N}_0$ and $\sigma \ge 0$. -/
theorem sobolevH2Norm_dilate_canonicalDyadic_zero_le (fc : FundamentalChar K) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) {σ : ℝ} (hσ : 0 ≤ σ) (k : ℕ) :
    sobolevH2Norm σ (fourierTest fc (dilateFn ϖ (k : ℤ) (canonicalDyadic K 0))) ≤
      residueCard K ^ ((k : ℝ) * (σ - 1 / 2)) := by
  refine sobolevH2Norm_le_of_enorm_bound (Real.rpow_nonneg (residueCard_pos K).le _) ?_
  rw [sobolevH2ENorm_def]
  let B : Set K := TauCeti.valuationBall K (-(k : ℤ))
  have hpt (ξ : K) : ‖((japaneseBracket K ξ ^ σ : ℝ) : ℂ) *
        fourierTest fc (dilateFn ϖ (k : ℤ) (canonicalDyadic K 0)) ξ‖ₑ ≤
      ‖B.indicator (fun _ ↦ residueCard K ^ (-(k : ℝ) + (k : ℝ) * σ)) ξ‖ₑ := by
    rw [fourierTest_dilate_canonicalDyadic_zero_eq fc hϖ (k : ℤ) ξ]
    by_cases hξ : ξ ∈ B
    · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, mul_one, eNorm_le_iff_norm_le,
        norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos K ξ).le σ),
        Real.norm_of_nonneg (zpow_nonneg (residueCard_pos K).le _),
        Real.norm_of_nonneg (Real.rpow_nonneg (residueCard_pos K).le _),
        ← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast, mul_comm,
        Real.rpow_add (residueCard_pos K)]
      exact mul_le_mul_of_nonneg_left
        (japaneseBracket_rpow_le_of_mem_valuationBall_neg hσ k hξ)
        (Real.rpow_nonneg (residueCard_pos K).le _)
    · simp [B] at hξ; simp [B, hξ]
  refine (MeasureTheory.eLpNorm_mono_eNorm
    ((continuous_japaneseBracket_rpow σ).mul
      (continuous_fourierTest_dilate_canonicalDyadic fc ϖ (k : ℤ) 0)).aestronglyMeasurable
    hpt).trans ((MeasureTheory.eLpNorm_indicator_const_le
      (residueCard K ^ (-(k : ℝ) + (k : ℝ) * σ)) 2
      (isOpen_valuationBall (-(k : ℤ))).measurableSet.nullMeasurableSet).trans ?_)
  rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (residueCard_pos K).le _),
    show (1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num]
  have hvol : TauCeti.localAddHaar K B = ENNReal.ofReal (residueCard K ^ (k : ℝ)) := by
    dsimp only [B]; rw [TauCeti.localAddHaar_valuationBall, neg_neg, zpow_natCast, residueCard_def,
      Real.rpow_natCast, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [hvol, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (residueCard_pos K) _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (residueCard_pos K).le _),
    ← Real.rpow_mul (residueCard_pos K).le, ← Real.rpow_add (residueCard_pos K)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by congr 1; ring))

private lemma fourierTest_canonicalDyadic_one_eq (fc : FundamentalChar K) (η : K) :
    fourierTest fc (canonicalDyadic K 1) η =
      ((residueCard K : ℝ) : ℂ) *
        (TauCeti.valuationBall K 1).indicator (fun _ ↦ (1 : ℂ)) η -
        (TauCeti.valuationBall K 0).indicator (fun _ ↦ (1 : ℂ)) η := by
  have hsphere : canonicalDyadic K 1 =
      (TauCeti.valuationBall K (-1)).indicator (1 : K → ℂ) -
        (TauCeti.valuationBall K 0).indicator (1 : K → ℂ) := by
    ext ξ; rw [canonicalDyadic_succ, Pi.sub_apply, TauCeti.valuationSphere_eq_sdiff]
    simp only [Nat.cast_one, zero_add, neg_add_cancel]
    by_cases h1 : ξ ∈ TauCeti.valuationBall K (-1)
    · by_cases h2 : ξ ∈ TauCeti.valuationBall K 0
      · rw [Set.indicator_of_notMem (fun hs : ξ ∈ _ \ _ ↦ ((Set.mem_sdiff _).mp hs).2 h2),
          Set.indicator_of_mem h1, Set.indicator_of_mem h2]; simp
      · have hs : ξ ∈ TauCeti.valuationBall K (-1) \ TauCeti.valuationBall K 0 := ⟨h1, h2⟩
        rw [Set.indicator_of_mem hs, Set.indicator_of_mem h1, Set.indicator_of_notMem h2]; simp
    · have h2 : ξ ∉ TauCeti.valuationBall K 0 := fun h ↦
        h1 (valuationBall_antitone (by omega : (-1 : ℤ) ≤ 0) h)
      rw [Set.indicator_of_notMem (fun hs : ξ ∈ _ \ _ ↦ h1 ((Set.mem_sdiff _).mp hs).1),
        Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]; simp
  rw [hsphere, fourierTest_def]; simp_rw [Pi.sub_apply, sub_mul]
  have hc : Continuous (fun ξ : K ↦ star (fc.χ (η * ξ))) :=
    continuous_star.comp (fc.isSmoothUnitary.1.comp (continuous_const.mul continuous_id))
  have hi (m : ℤ) : Integrable
      (fun ξ ↦ (TauCeti.valuationBall K m).indicator (1 : K → ℂ) ξ * star (fc.χ (η * ξ)))
      (TauCeti.localAddHaar K) := by
    have hm := TauCeti.mem_localSchwartz_iff.mp (TauCeti.localSchwartz_indicator_isCompact_isOpen
      (isCompact_valuationBall (K := K) m) (isOpen_valuationBall (K := K) m) (1 : ℂ))
    exact (hm.1.continuous.mul hc).integrable_of_hasCompactSupport hm.2.mul_right
  rw [integral_sub (hi _) (hi _)]
  have hft1 := congrFun (fourierTest_indicator_valuationBall fc (-1)) η
  have hft0 := congrFun (fourierTest_indicator_valuationBall fc 0) η
  rw [fourierTest_def, Pi.smul_apply, smul_eq_mul, neg_neg, zpow_one] at hft1
  rw [fourierTest_def, Pi.smul_apply, smul_eq_mul, neg_zero, zpow_zero,
    Complex.ofReal_one, one_mul] at hft0
  rw [hft1, hft0]; rfl

private lemma eLpNorm_fourierTest_canonicalDyadic_one (fc : FundamentalChar K) :
    MeasureTheory.eLpNorm (fourierTest fc (canonicalDyadic K 1)) 2 (TauCeti.localAddHaar K) =
      ENNReal.ofReal ((residueCard K - 1) ^ (1 / 2 : ℝ)) := by
  let μ := TauCeti.localAddHaar K
  have hint {φ : K → ℂ} (hφ : φ ∈ TestSpace K) : Integrable (fun x ↦ ‖φ x‖ ^ 2) μ := by
    have hm := TauCeti.mem_localSchwartz_iff.mp hφ
    exact (hm.1.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hm.2.norm.comp_left (zero_pow (by norm_num : 2 ≠ 0)))
  rw [eLpNorm_two_eq_ofReal_sqrt_integral (TauCeti.mem_localSchwartz_iff.mp
      (fourierTest_mem fc (canonicalDyadic_mem_testSpace K 1))).1.continuous.aestronglyMeasurable
      (hint (fourierTest_mem fc (canonicalDyadic_mem_testSpace K 1))),
    fourierTest_plancherel fc (canonicalDyadic_mem_testSpace K 1),
    ← eLpNorm_two_eq_ofReal_sqrt_integral (TauCeti.mem_localSchwartz_iff.mp
      (canonicalDyadic_mem_testSpace K 1)).1.continuous.aestronglyMeasurable
      (hint (canonicalDyadic_mem_testSpace K 1))]
  let S : Set K := TauCeti.valuationSphere K (-1)
  have hS_meas : MeasurableSet S :=
    ((isOpen_valuationBall (-1)).sdiff (isCompact_valuationBall 0).isClosed).measurableSet.congr
      (by dsimp only [S]; rw [TauCeti.valuationSphere_eq_sdiff, neg_add_cancel])
  have hS_ne : μ S ≠ 0 := by
    rw [localAddHaar_valuationSphere_neg_one]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (one_lt_residueCard K))).ne'
  rw [show canonicalDyadic K 1 = S.indicator (fun _ ↦ (1 : ℂ)) from rfl,
    MeasureTheory.eLpNorm_indicator_const' hS_meas.nullMeasurableSet hS_ne (by norm_num),
    eNorm_one, one_mul, show (1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num,
    localAddHaar_valuationSphere_neg_one,
    ENNReal.ofReal_rpow_of_pos (sub_pos.mpr (one_lt_residueCard K))]

/-- Sharp `Section 3` (line 656) $H^\sigma_2(K)$ upper bound for
$\phi_1(\mathfrak{p}^{j-k-1}\cdot)$:
$\|\phi_1(\mathfrak{p}^{j-k-1}\cdot) \mid H_2^\sigma\| \le
(q - 1)^{1/2} q^{(k-j+1)(\sigma - 1/2)}$ for all $j \le k$ and $\sigma \ge 0$. -/
theorem sobolevH2Norm_dilate_canonicalDyadic_succ_le (fc : FundamentalChar K) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) {σ : ℝ} (hσ : 0 ≤ σ)
    {j k : ℕ} (hjk : j ≤ k) :
    sobolevH2Norm σ
        (fourierTest fc (dilateFn ϖ ((k : ℤ) - (j : ℤ) + 1) (canonicalDyadic K 1))) ≤
      (residueCard K - 1) ^ (1 / 2 : ℝ) *
        residueCard K ^ (((k - j + 1 : ℕ) : ℝ) * (σ - 1 / 2)) := by
  let m : ℕ := k - j + 1
  have hm_eq : (k : ℤ) - (j : ℤ) + 1 = (m : ℤ) := by dsimp only [m]; omega
  rw [hm_eq]
  refine sobolevH2Norm_le_of_enorm_bound (mul_nonneg
    (Real.rpow_nonneg (sub_nonneg.mpr (one_lt_residueCard K).le) _)
    (Real.rpow_nonneg (residueCard_pos K).le _)) ?_
  rw [sobolevH2ENorm_def]
  let C : ℝ := residueCard K ^ (-(m : ℝ) + (m : ℝ) * σ)
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (residueCard_pos K) _
  have hpt (ξ : K) : ‖((japaneseBracket K ξ ^ σ : ℝ) : ℂ) *
        fourierTest fc (dilateFn ϖ (m : ℤ) (canonicalDyadic K 1)) ξ‖ₑ ≤
      ‖(C : ℂ) * dilateFn ϖ (-(m : ℤ)) (fourierTest fc (canonicalDyadic K 1)) ξ‖ₑ := by
    rw [fourierTest_dilate fc hϖ (m : ℤ), dilateFn_apply, neg_neg]
    by_cases hξ : ξ ∈ TauCeti.valuationBall K (-(m : ℤ))
    · rw [eNorm_le_iff_norm_le, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos K ξ).le σ),
        Real.norm_of_nonneg (zpow_nonneg (residueCard_pos K).le _),
        Real.norm_of_nonneg hC_pos.le, ← mul_assoc]
      have hprod_le : japaneseBracket K ξ ^ σ * residueCard K ^ (-(m : ℤ)) ≤ C := by
        dsimp only [C]; rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast, mul_comm,
          Real.rpow_add (residueCard_pos K)]
        exact mul_le_mul_of_nonneg_left
          (japaneseBracket_rpow_le_of_mem_valuationBall_neg hσ m hξ)
          (Real.rpow_nonneg (residueCard_pos K).le _)
      exact mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
    · have hnot : ((ϖ ^ (m : ℤ) : Kˣ) : K) * ξ ∉ TauCeti.valuationBall K 0 :=
        mt (uniformizer_zpow_mul_mem_valuationBall_zero_iff hϖ (m : ℤ) ξ).mp hξ
      have hnot1 : ((ϖ ^ (m : ℤ) : Kˣ) : K) * ξ ∉ TauCeti.valuationBall K 1 := fun h1 ↦
        hnot (valuationBall_antitone (by omega : (0 : ℤ) ≤ 1) h1)
      rw [fourierTest_canonicalDyadic_one_eq, Set.indicator_of_notMem hnot1,
        Set.indicator_of_notMem hnot]; simp
  refine (MeasureTheory.eLpNorm_mono_eNorm
    ((continuous_japaneseBracket_rpow σ).mul
      (continuous_fourierTest_dilate_canonicalDyadic fc ϖ (m : ℤ) 1)).aestronglyMeasurable
    hpt).trans ?_
  have hsmul_eq :
      (fun ξ : K ↦ (C : ℂ) * dilateFn ϖ (-(m : ℤ)) (fourierTest fc (canonicalDyadic K 1)) ξ) =
        (C : ℂ) • dilateFn ϖ (-(m : ℤ)) (fourierTest fc (canonicalDyadic K 1)) := rfl
  have hC_enorm : ‖(C : ℂ)‖ₑ = ENNReal.ofReal C := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hC_pos.le]
  rw [hsmul_eq, MeasureTheory.eLpNorm_const_smul, eLpNorm_dilateFn 2 hϖ (-(m : ℤ)),
    eLpNorm_fourierTest_canonicalDyadic_one fc, hC_enorm, Int.cast_neg, Int.cast_natCast,
    neg_neg, invParam_def, show (2 : ℝ≥0∞)⁻¹.toReal = (1 / 2 : ℝ) by norm_num,
    ← mul_assoc, ← ENNReal.ofReal_mul hC_pos.le,
    ← ENNReal.ofReal_mul (mul_nonneg hC_pos.le (Real.rpow_nonneg (residueCard_pos K).le _)),
    mul_comm ((residueCard K - 1) ^ (1 / 2 : ℝ))]
  dsimp only [C, m]; rw [← Real.rpow_add (residueCard_pos K)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by congr 2; push_cast; ring))

private lemma sobolevH2Norm_one_le_of_two_step_bound {g : K → ℂ} (hg_cont : Continuous g)
    (hg_supp : ∀ ξ, ξ ∉ TauCeti.valuationBall K (-1) → g ξ = 0) {a : ℝ} (ha0 : 0 ≤ a)
    (hg_b0 : ∀ ξ ∈ TauCeti.valuationBall K 0, ‖g ξ‖ ≤ a)
    (hg_s : ∀ ξ ∈ TauCeti.valuationBall K (-1) \ TauCeti.valuationBall K 0,
      ‖g ξ‖ ≤ (residueCard K)⁻¹) :
    sobolevH2Norm 1 g ≤ (a ^ 2 + (residueCard K - 1)) ^ (1 / 2 : ℝ) := by
  let μ := TauCeti.localAddHaar K
  let B0 : Set K := TauCeti.valuationBall K 0
  let B1 : Set K := TauCeti.valuationBall K (-1)
  let S : Set K := B1 \ B0
  have hB0_meas : MeasurableSet B0 := (isOpen_valuationBall (K := K) 0).measurableSet
  have hS_meas : MeasurableSet S := ((isOpen_valuationBall (K := K) (-1)).measurableSet).diff
    hB0_meas
  have hB0_vol : μ B0 = 1 := by
    dsimp only [B0, μ]; rw [TauCeti.localAddHaar_valuationBall, neg_zero, zpow_zero]
  have hS_vol : μ S = ENNReal.ofReal (residueCard K - 1) := by
    rw [show S = TauCeti.valuationSphere K (-1) from by
      dsimp only [S, B1, B0]; rw [TauCeti.valuationSphere_eq_sdiff, neg_add_cancel]]
    exact localAddHaar_valuationSphere_neg_one
  let h : K → ℂ := fun ξ ↦ ((B0.indicator (fun _ ↦ a) ξ + S.indicator (fun _ ↦ (1 : ℝ)) ξ : ℝ) : ℂ)
  have hh_nonneg (ξ : K) : 0 ≤ B0.indicator (fun _ ↦ a) ξ + S.indicator (fun _ ↦ (1 : ℝ)) ξ :=
    add_nonneg (Set.indicator_nonneg (fun _ _ ↦ ha0) _)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hpt (ξ : K) : ‖((japaneseBracket K ξ ^ (1 : ℝ) : ℝ) : ℂ) * g ξ‖ₑ ≤ ‖h ξ‖ₑ := by
    rw [eNorm_le_iff_norm_le, norm_mul, Complex.norm_real, Complex.norm_real, Real.rpow_one,
      Real.norm_of_nonneg (japaneseBracket_pos K ξ).le, Real.norm_of_nonneg (hh_nonneg ξ)]
    by_cases h0 : ξ ∈ B0
    · have hjb1 : japaneseBracket K ξ = 1 := by
        rw [japaneseBracket_def, max_eq_left]
        have hle := TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le.mp h0
        rw [neg_zero, zpow_zero] at hle; rw [localAbs_def]; exact_mod_cast hle
      rw [Set.indicator_of_mem h0, Set.indicator_of_notMem (fun hs : ξ ∈ S ↦ hs.2 h0),
        add_zero, hjb1, one_mul]; exact hg_b0 ξ h0
    · by_cases h1 : ξ ∈ B1
      · have hs : ξ ∈ S := ⟨h1, h0⟩
        have hjbq : japaneseBracket K ξ ≤ residueCard K := by
          have hle := japaneseBracket_rpow_le_of_mem_valuationBall_neg zero_le_one 1 h1
          rwa [Real.rpow_one, Nat.cast_one, one_mul, Real.rpow_one] at hle
        rw [Set.indicator_of_notMem h0, Set.indicator_of_mem hs, zero_add]
        exact (mul_le_mul hjbq (hg_s ξ hs) (norm_nonneg _) (residueCard_pos K).le).trans_eq
          (mul_inv_cancel₀ (residueCard_pos K).ne')
      · rw [hg_supp ξ h1, norm_zero, mul_zero, Set.indicator_of_notMem h0,
          Set.indicator_of_notMem (fun hs : ξ ∈ S ↦ h1 hs.1), add_zero]
  have hsq_eq (ξ : K) :
      ‖h ξ‖ ^ 2 = B0.indicator (fun _ ↦ a ^ 2) ξ + S.indicator (fun _ ↦ (1 : ℝ)) ξ := by
    dsimp only [h]; rw [Complex.norm_real, Real.norm_of_nonneg (hh_nonneg ξ)]
    by_cases h0 : ξ ∈ B0
    · simp [h0, show ξ ∉ S from fun hs ↦ hs.2 h0]
    · by_cases h1 : ξ ∈ B1
      · have hs : ξ ∈ S := ⟨h1, h0⟩
        simp [h0, Set.indicator_of_mem hs]
      · simp [h0, show ξ ∉ S from fun hs ↦ h1 hs.1]
  have hint_B0 : Integrable (B0.indicator (fun _ ↦ a ^ 2)) μ :=
    (integrableOn_const (by rw [hB0_vol]; exact ENNReal.one_ne_top)).integrable_indicator hB0_meas
  have hint_S : Integrable (S.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrableOn_const (by rw [hS_vol]; exact ENNReal.ofReal_ne_top)).integrable_indicator hS_meas
  have hh_meas : Measurable h := Complex.measurable_ofReal.comp
    ((measurable_const.indicator hB0_meas).add (measurable_const.indicator hS_meas))
  refine sobolevH2Norm_le_of_enorm_bound (Real.rpow_nonneg
    (by have := two_le_residueCard K; nlinarith [sq_nonneg a]) _) ?_
  rw [sobolevH2ENorm_def]
  refine (MeasureTheory.eLpNorm_mono_eNorm
    ((continuous_japaneseBracket_rpow 1).mul hg_cont).aestronglyMeasurable hpt).trans ?_
  rw [eLpNorm_two_eq_ofReal_sqrt_integral hh_meas.aestronglyMeasurable
    (by rw [funext hsq_eq]; exact hint_B0.add hint_S), funext hsq_eq, integral_add hint_B0 hint_S,
    integral_indicator_const _ hB0_meas, integral_indicator_const _ hS_meas,
    Measure.real, Measure.real, hB0_vol, hS_vol, ENNReal.toReal_one,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (one_lt_residueCard K).le),
    smul_eq_mul, smul_eq_mul, one_mul, mul_one]

/-- Counterexample refuting the printed equality in `Section 3` (line 628) for every
nonarchimedean local field $K$ at $k = 1$, $\sigma = 1$:
$\|\phi_0(\mathfrak{p}^{-1}\cdot) \mid H_2^1\| \le (q - 1 + q^{-2})^{1/2} < q^{1/2} =
q^{1 \cdot (1 - 1/2)}$. -/
theorem erratum_sobolevH2Norm_dilate_zero_ne (fc : FundamentalChar K) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    sobolevH2Norm 1 (fourierTest fc (dilateFn ϖ (1 : ℤ) (canonicalDyadic K 0))) ≠
      residueCard K ^ ((1 : ℝ) * (1 - 1 / 2)) := by
  have hq2 := two_le_residueCard K
  have hft_eq := fourierTest_dilate_canonicalDyadic_zero_eq fc hϖ (1 : ℤ)
  have ha0 : 0 ≤ (residueCard K)⁻¹ := inv_nonneg.mpr (residueCard_pos K).le
  have ha1 : (residueCard K)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_residueCard K)
  have hle := sobolevH2Norm_one_le_of_two_step_bound
    (continuous_fourierTest_dilate_canonicalDyadic fc ϖ 1 0)
    (fun ξ hξ ↦ by rw [hft_eq ξ, Set.indicator_of_notMem hξ, mul_zero]) ha0
    (fun ξ h0 ↦ by
      rw [hft_eq ξ, Set.indicator_of_mem (valuationBall_antitone (by omega : (-1 : ℤ) ≤ 0) h0),
        mul_one, Complex.norm_real, zpow_neg_one, Real.norm_of_nonneg ha0])
    (fun ξ hs ↦ by
      rw [hft_eq ξ, Set.indicator_of_mem hs.1, mul_one, Complex.norm_real, zpow_neg_one,
        Real.norm_of_nonneg ha0])
  have hlt : ((residueCard K)⁻¹ ^ 2 + (residueCard K - 1)) ^ (1 / 2 : ℝ) <
      residueCard K ^ ((1 : ℝ) * (1 - 1 / 2)) := by
    rw [show ((1 : ℝ) * (1 - 1 / 2)) = (1 / 2 : ℝ) by norm_num]
    exact Real.rpow_lt_rpow (add_nonneg (sq_nonneg _) (by linarith))
      (by nlinarith [sq_nonneg (residueCard K)⁻¹]) (by norm_num)
  exact (lt_of_le_of_lt hle hlt).ne

/-- Counterexample refuting the printed equality in `Section 3` (line 656) for every
nonarchimedean local field $K$ at $k = j = 1$, $\sigma = 1$:
$\|\phi_1(\mathfrak{p}^{-1}\cdot) \mid H_2^1\| \le (q - 2q^{-1} + q^{-2})^{1/2} <
(q - 1)^{1/2} q^{1 \cdot (1 - 1/2)}$. -/
theorem erratum_sobolevH2Norm_dilate_succ_ne (fc : FundamentalChar K) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    sobolevH2Norm 1
        (fourierTest fc (dilateFn ϖ ((1 : ℤ) - (1 : ℤ) + 1) (canonicalDyadic K 1))) ≠
      (residueCard K - 1) ^ (1 / 2 : ℝ) *
        residueCard K ^ (((1 - 1 + 1 : ℕ) : ℝ) * (1 - 1 / 2)) := by
  rw [show (1 : ℤ) - (1 : ℤ) + 1 = (1 : ℤ) by norm_num]
  have hmem0 := uniformizer_zpow_mul_mem_valuationBall_zero_iff hϖ (1 : ℤ)
  have hmem1 (ξ : K) : ((ϖ ^ (1 : ℤ) : Kˣ) : K) * ξ ∈ TauCeti.valuationBall K 1 ↔
      ξ ∈ TauCeti.valuationBall K 0 := by
    rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le,
      TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, map_mul, neg_zero, zpow_zero,
      TauCeti.normalizedAbsoluteValue_coe, TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ,
      toAdd_ofAdd, zpow_neg_one]
    have hq_pos : (0 : ℚ≥0) < (Nat.card 𝓀[K] : ℚ≥0) := by
      exact_mod_cast (Nat.card_pos : 0 < Nat.card 𝓀[K])
    exact ⟨fun h ↦ by
      have hm := mul_le_mul_of_nonneg_left h hq_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hq_pos.ne', one_mul] at hm,
      fun h ↦ (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hq_pos.le)).trans_eq (mul_one _)⟩
  have hft_eq (ξ : K) : fourierTest fc (dilateFn ϖ (1 : ℤ) (canonicalDyadic K 1)) ξ =
      ((residueCard K ^ (-1 : ℤ) : ℝ) : ℂ) *
        (((residueCard K : ℝ) : ℂ) *
            (TauCeti.valuationBall K 0).indicator (fun _ ↦ (1 : ℂ)) ξ -
          (TauCeti.valuationBall K (-1)).indicator (fun _ ↦ (1 : ℂ)) ξ) := by
    rw [fourierTest_dilate fc hϖ (1 : ℤ), fourierTest_canonicalDyadic_one_eq]
    by_cases h0 : ξ ∈ TauCeti.valuationBall K 0
    · have h1 : ξ ∈ TauCeti.valuationBall K (-1) :=
        valuationBall_antitone (by omega : (-1 : ℤ) ≤ 0) h0
      rw [Set.indicator_of_mem ((hmem1 ξ).mpr h0), Set.indicator_of_mem ((hmem0 ξ).mpr h1),
        Set.indicator_of_mem h0, Set.indicator_of_mem h1]
    · rw [Set.indicator_of_notMem (mt (hmem1 ξ).mp h0), Set.indicator_of_notMem h0]
      by_cases h1 : ξ ∈ TauCeti.valuationBall K (-1)
      · rw [Set.indicator_of_mem ((hmem0 ξ).mpr h1), Set.indicator_of_mem h1]
      · rw [Set.indicator_of_notMem (mt (hmem0 ξ).mp h1), Set.indicator_of_notMem h1]
  have ha0 : 0 ≤ 1 - (residueCard K)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_lt_residueCard K).le)
  have hle := sobolevH2Norm_one_le_of_two_step_bound
    (continuous_fourierTest_dilate_canonicalDyadic fc ϖ 1 1)
    (fun ξ hξ ↦ by
      rw [hft_eq ξ, Set.indicator_of_notMem fun h0 ↦
        hξ (valuationBall_antitone (by omega : (-1 : ℤ) ≤ 0) h0),
        Set.indicator_of_notMem hξ]; simp) ha0
    (fun ξ h0 ↦ by
      rw [hft_eq ξ, Set.indicator_of_mem h0,
        Set.indicator_of_mem (valuationBall_antitone (by omega : (-1 : ℤ) ≤ 0) h0),
        zpow_neg_one, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
        Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (residueCard_pos K).le)
          (sub_nonneg.mpr (one_lt_residueCard K).le)),
        mul_sub, inv_mul_cancel₀ (residueCard_pos K).ne', mul_one])
    (fun ξ hs ↦ by
      rw [hft_eq ξ, Set.indicator_of_notMem hs.2, Set.indicator_of_mem hs.1, mul_zero,
        zero_sub, mul_neg_one, norm_neg, zpow_neg_one, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (residueCard_pos K).le)])
  have hlt : ((1 - (residueCard K)⁻¹) ^ 2 + (residueCard K - 1)) ^ (1 / 2 : ℝ) <
      (residueCard K - 1) ^ (1 / 2 : ℝ) *
        residueCard K ^ (((1 - 1 + 1 : ℕ) : ℝ) * (1 - 1 / 2)) := by
    have hq2 := two_le_residueCard K
    have h1_lt : (1 - (residueCard K)⁻¹) ^ 2 < 1 := by
      nlinarith [inv_pos.mpr (residueCard_pos K), inv_le_one_of_one_le₀ (one_lt_residueCard K).le]
    have hprod_ge : 2 * (residueCard K - 1) ≤ (residueCard K - 1) * residueCard K := by nlinarith
    rw [show (((1 - 1 + 1 : ℕ) : ℝ) * (1 - 1 / 2)) = (1 / 2 : ℝ) by norm_num,
      ← Real.mul_rpow (sub_nonneg.mpr (one_lt_residueCard K).le) (residueCard_pos K).le]
    exact Real.rpow_lt_rpow (add_nonneg (sq_nonneg _) (by linarith)) (by linarith) (by norm_num)
  exact (lt_of_le_of_lt hle hlt).ne

end Section3H2Bounds

end Papers.arxiv_2111_10741
