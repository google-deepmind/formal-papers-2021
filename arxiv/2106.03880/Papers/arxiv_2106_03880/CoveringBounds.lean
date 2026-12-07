module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias C. Caro, Elies Gil-Fuster,
   Johannes Jakob Meyer, Jens Eisert, Ryan Sweke, "Encoding-dependent generalization bounds for
   parametrized quantum circuits", arXiv:2106.03880 (v3), https://arxiv.org/abs/2106.03880, DOI:
   https://doi.org/10.22331/q-2021-11-17-582. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.RademacherGeneralization
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2106_03880.Defs
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Covering Number, Dudley Chaining, and Hölder Generalization Bounds for GTPs

Covering-number, metric-entropy, Dudley chaining, sample-complexity, $\ell^p$-coefficient, and
Hölder-loss generalization bounds for generalized trigonometric polynomial (GTP) classes on
$[0, 2\pi)^d$, developed under standard Lean axioms.

## Source correspondence

- `draft.tex` Section 5 (``, lines 596–607) and Appendix A
  (``, lines 1411–1417): `metricEntropy`,
  `dudley_empiricalRademacher_bound_Ioo`, `dudley_empiricalRademacher_bound`,
  `empiricalRademacherComplexity_le_dudley_zero`.
- `draft.tex` Section 5.2 (``, lines 903–1001):
  `supBoundedGtpClass_eq_coe_toBoundedContinuousSet`,
  `l2BoundedGtpClass_eq_coe_toBoundedContinuousSet`, `norm_sub_realGtpBoundedContinuous_le_l1`,
  `gtpCoeffL1Norm_le_sqrt_card_mul_l2`, `coveringNumber_l2BoundedGtpClass_le`,
  `coveringNumber_supBoundedGtpClass_subset_le`, `coveringNumber_supBoundedGtpClass_le`,
  `coveringNumber_supBoundedGtpClass_le_max`, `metricEntropy_supBoundedGtpClass_le`.
- `draft.tex` Section 5.2 (``, lines 1004–1108, and
  ``, lines 1112–1127):
  `le_mul_sqrt_card_of_supBoundedGtpClass_subset`, `hasDerivAt_mul_sqrt_log_inv_sub_erf`,
  `integral_sqrt_log_div_le`, `empiricalRademacherComplexity_supBoundedGtpClass_le_covering`,
  `covering_generalization_bound_gtp`, `covering_generalization_bound_gtp_of_one_le`,
  `covering_sample_complexity_gtp`, `covering_sample_complexity_gtp_of_one_le`.
- `draft.tex` Section 5.2 (``, lines 1129–1132, and
  ``, lines 1134–1150): `gtpCoeffL1Norm_le_card_rpow_mul_lp`,
  `coveringNumber_lpBoundedGtpClass_le`, `metricEntropy_lpBoundedGtpClass_le`,
  `covering_generalization_bound_gtp_lp`, `empiricalHolderSemiDist`,
  `empiricalL2Dist_loss_le_holder`, `empiricalHolderSemiDist_le_norm_rpow`,
  `coveringNumber_lossClass_supBoundedGtpClass_le_holder`,
  `empiricalRademacherComplexity_lossClass_holder_le`,
  `empiricalRademacherComplexity_lossClass_holder_le_min`,
  `holder_covering_generalization_bound_gtp`, `supBoundedGtpClass_unitFreq_subset_l2`.

## Formalization Notes

- In `draft.tex` Section 5.2 (``, Eq. (30)), the upper bound
  $(6 \tilde{B} \sqrt{|\Omega|} / \varepsilon)^{|\Omega|}$ is stated for all $\varepsilon > 0$.
  For $\varepsilon > 6 \tilde{B} \sqrt{|\Omega|}$ this value is strictly below $1$ whereas
  $\mathcal{F}_\Omega^B$ contains $0$ and has covering number $1$
  (`exists_counterexample_covering_large_eps`). The exact bound holds for
  $0 < \varepsilon \le 6 \tilde{B} \sqrt{|\Omega|}$ (`coveringNumber_supBoundedGtpClass_le`) and
  globally via $\max(1, (6 \tilde{B} \sqrt{|\Omega|} / \varepsilon)^{|\Omega|})$
  (`coveringNumber_supBoundedGtpClass_le_max`); since $\mathcal{F}_\Omega^B \subseteq
  \mathcal{H}_\Omega^{\tilde{B}}$ forces $B \le \tilde{B} \sqrt{|\Omega|}$, all Dudley integration
  scales $\beta \in (0, B]$ lie inside the valid regime.
-/

public section

namespace Papers.arxiv_2106_03880

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal BoundedContinuousFunction Topology

/-! ### 1. Metric Entropy and Empirical-$L^2$ Dudley Chaining -/

/-- Base-$2$ metric entropy $\log_2 \mathcal{N}(K, d, \varepsilon)$ at radius $\varepsilon$. -/
noncomputable def metricEntropy (ε : ℝ≥0) {X : Type*} [PseudoMetricSpace X] (K : Set X) : ℝ :=
  Real.logb 2 ((Metric.coveringNumber ε K).toNat : ℝ)
/-- Unapplied definitional expansion of `metricEntropy`. -/
theorem metricEntropy_def (ε : ℝ≥0) {X : Type*} [PseudoMetricSpace X] :
    metricEntropy (X := X) ε = fun K ↦ Real.logb 2 ((Metric.coveringNumber ε K).toNat : ℝ) := by
  rfl
/-- Evaluation of `metricEntropy`. -/
@[simp] theorem metricEntropy_apply (ε : ℝ≥0) {X : Type*} [PseudoMetricSpace X] (K : Set X) :
    metricEntropy ε K = Real.logb 2 ((Metric.coveringNumber ε K).toNat : ℝ) := by rfl

private lemma metricEntropy_le_logb_of_le {X : Type*} [PseudoMetricSpace X] {ε : ℝ≥0} {K : Set X}
    {M : ℝ} (hM : 1 ≤ M) (hle : ((Metric.coveringNumber ε K).toNat : ℝ) ≤ M) :
    metricEntropy ε K ≤ Real.logb 2 M := by
  rw [metricEntropy_apply]
  rcases Nat.eq_zero_or_pos (Metric.coveringNumber ε K).toNat with hz | hpos
  · rw [hz, Nat.cast_zero, Real.logb_zero]; exact Real.logb_nonneg (by norm_num) hM
  · exact Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hpos) hle

private lemma empiricalL2Dist_le_of_forall {α : Type*} {m : ℕ} (x : Fin m → α) {f g : α → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ i : Fin m, |f (x i) - g (x i)| ≤ M) :
    ProbabilityTheory.empiricalL2Dist x f g ≤ M := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rwa [ProbabilityTheory.empiricalL2Dist_of_isEmpty]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [ProbabilityTheory.empiricalL2Dist_def, ProbabilityTheory.empiricalExpectation_def,
    Fintype.card_fin]
  refine Real.sqrt_le_iff.mpr ⟨hM, ?_⟩
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
    (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (h i) 2))
    (inv_nonneg.mpr hm_pos.le)).trans_eq (by simp [hm_pos.ne'])

/-- Infimum-truncated empirical-$L^2$ Dudley bound over $\varepsilon \in (0, \gamma_0 / 2)$
requiring no integrability assumptions on the covering-number integrand. -/
theorem dudley_empiricalRademacher_bound_Ioo {𝒵 : Type*} {m : ℕ} (hm : 0 < m) (z : Fin m → 𝒵)
    {𝒢 : Set (𝒵 → ℝ)} (hne : 𝒢.Nonempty) {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hrad : ∀ g ∈ 𝒢, ProbabilityTheory.empiricalL2Dist z g 0 ≤ γ₀) :
    ProbabilityTheory.empiricalRademacherComplexity 𝒢 z ≤
      sInf ((fun ε ↦ 4 * ε + (12 / √(m : ℝ)) * ∫ β in ε..γ₀,
        √(Real.log ((Metric.coveringNumber (Real.toNNReal β)
          (ProbabilityTheory.toEmpiricalL2 z '' 𝒢)).toNat : ℝ))) '' Set.Ioo 0 (γ₀ / 2)) := by
  refine le_csInf (Set.Nonempty.image _ ⟨γ₀ / 4, by linarith, by linarith⟩) fun _ ⟨ε, hε, hEq⟩ ↦ ?_
  exact hEq ▸ ProbabilityTheory.empiricalRademacherComplexity_le_dudley_empiricalL2_truncated_of_pos
    hm z hne hγ₀ hrad hε.1 (hε.2.le.trans (by linarith))

/-- Infimum-truncated empirical-$L^2$ Dudley bound over $\varepsilon \in [0, \gamma_0 / 2)$ when
the empirical metric-entropy integrand is interval-integrable on $[0, \gamma_0]$. -/
theorem dudley_empiricalRademacher_bound {𝒵 : Type*} {m : ℕ} (hm : 0 < m) (z : Fin m → 𝒵)
    {𝒢 : Set (𝒵 → ℝ)} (hne : 𝒢.Nonempty) {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hrad : ∀ g ∈ 𝒢, ProbabilityTheory.empiricalL2Dist z g 0 ≤ γ₀)
    (hint : IntervalIntegrable (fun β ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal β)
      (ProbabilityTheory.toEmpiricalL2 z '' 𝒢)).toNat : ℝ))) volume 0 γ₀) :
    ProbabilityTheory.empiricalRademacherComplexity 𝒢 z ≤
      sInf ((fun ε ↦ 4 * ε + (12 / √(m : ℝ)) * ∫ β in ε..γ₀,
        √(Real.log ((Metric.coveringNumber (Real.toNNReal β)
          (ProbabilityTheory.toEmpiricalL2 z '' 𝒢)).toNat : ℝ))) '' Set.Ico 0 (γ₀ / 2)) := by
  refine le_csInf (Set.Nonempty.image _ ⟨0, le_rfl, half_pos hγ₀⟩) fun _ ⟨ε, hε, hEq⟩ ↦ ?_
  have hε_Icc : ε ∈ Set.Icc 0 γ₀ := ⟨hε.1, hε.2.le.trans (by linarith)⟩
  exact hEq ▸ ProbabilityTheory.empiricalRademacherComplexity_le_dudley_empiricalL2_truncated
    hm z hne hγ₀ hrad hε_Icc (hint.mono_set (by
      rw [uIcc_of_le hε_Icc.2, uIcc_of_le hγ₀.le]; exact Set.Icc_subset_Icc hε.1 le_rfl))

/-- Untruncated ($\varepsilon = 0$) empirical-$L^2$ Dudley entropy integral bound for any antitone
upper envelope $N(\beta) \ge \mathcal{N}(\mathcal{G}, \|\cdot\|_{2, z}, \beta)$ on
$(0, \gamma_0)$. -/
theorem empiricalRademacherComplexity_le_dudley_zero {𝒵 : Type*} {m : ℕ} (hm : 0 < m)
    (z : Fin m → 𝒵) {𝒢 : Set (𝒵 → ℝ)} (hne : 𝒢.Nonempty) {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hrad : ∀ g ∈ 𝒢, ProbabilityTheory.empiricalL2Dist z g 0 ≤ γ₀) {N : ℝ → ℝ}
    (hN_anti : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < γ₀ → N b ≤ N a)
    (hN_ge : ∀ β ∈ Set.Ioo 0 γ₀, 1 ≤ N β)
    (hN_cov : ∀ β ∈ Set.Ioo 0 γ₀, ((Metric.coveringNumber (Real.toNNReal β)
      (ProbabilityTheory.toEmpiricalL2 z '' 𝒢)).toNat : ℝ) ≤ N β)
    (hint : IntervalIntegrable (fun β ↦ √(Real.log (N β))) volume 0 γ₀) :
    ProbabilityTheory.empiricalRademacherComplexity 𝒢 z ≤
      (12 / √(m : ℝ)) * ∫ β in (0 : ℝ)..γ₀, √(Real.log (N β)) := by
  linarith [ProbabilityTheory.empiricalRademacherComplexity_le_dudley_empiricalL2_envelope
    hm z hne hγ₀ hrad hN_anti hN_ge hN_cov (ε := 0) ⟨le_rfl, hγ₀.le⟩ hint]

/-! ### 2. Realization in `InputDomain d →ᵇ ℝ` and Covering Numbers of GTP Classes -/

private lemma coveringNumber_image_le_of_dist {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {A : Set X} {Φ : X → Y} {δ ε : ℝ≥0}
    (hΦ : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ δ → dist (Φ x) (Φ y) ≤ ε) :
    Metric.coveringNumber ε (Φ '' A) ≤ Metric.coveringNumber δ A := by
  simp only [Metric.coveringNumber, le_iInf_iff]; intro C hC_sub hC_cov
  have himg_cov : Metric.IsCover ε (Φ '' A) (Φ '' C) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall] at hC_cov ⊢; rintro _ ⟨x, hxA, rfl⟩
    obtain ⟨y, hyC, hxy⟩ := Set.mem_iUnion₂.mp (hC_cov hxA)
    exact Set.mem_iUnion₂.mpr ⟨Φ y, Set.mem_image_of_mem Φ hyC,
      Metric.mem_closedBall.mpr (hΦ x hxA y (hC_sub hyC) (Metric.mem_closedBall.mp hxy))⟩
  exact (Metric.IsCover.coveringNumber_le_encard (Set.image_mono hC_sub) himg_cov).trans
    (Set.encard_image_le Φ C)

/-- Coercing `toBoundedContinuousSet (supBoundedGtpClass Ω B)` over a half-spectrum $\Omega_+$
recovers `supBoundedGtpClass Ω B`. -/
theorem supBoundedGtpClass_eq_coe_toBoundedContinuousSet {d : ℕ} {Ω Ωpos : Finset (Fin d → ℝ)}
    (hHalf : IsHalfSpectrum Ω Ωpos) (B : ℝ) :
    ((↑) : (InputDomain d →ᵇ ℝ) → (InputDomain d → ℝ)) ''
        toBoundedContinuousSet (supBoundedGtpClass Ω B) = supBoundedGtpClass Ω B := by
  ext f; simp only [Set.mem_image, mem_toBoundedContinuousSet_iff]
  refine ⟨by rintro ⟨g, hg, rfl⟩; exact hg, fun hf ↦ ?_⟩
  obtain ⟨_, a₀, a, b, hfEq⟩ := (mem_supBoundedGtpClass_iff_realGtp hHalf).mp hf
  have hcoe : (realGtpBoundedContinuous Ωpos a₀ a b : InputDomain d → ℝ) = f :=
    funext fun x ↦ by simp [hfEq x]
  exact ⟨realGtpBoundedContinuous Ωpos a₀ a b, hcoe.symm ▸ hf, hcoe⟩

/-- Coercing `toBoundedContinuousSet (lpBoundedGtpClass Ωpos Btilde p)` recovers
`lpBoundedGtpClass Ωpos Btilde p`. -/
theorem lpBoundedGtpClass_eq_coe_toBoundedContinuousSet {d : ℕ} (Ωpos : Finset (Fin d → ℝ))
    (Btilde : ℝ) (p : ℝ≥0∞) :
    ((↑) : (InputDomain d →ᵇ ℝ) → (InputDomain d → ℝ)) ''
        toBoundedContinuousSet (lpBoundedGtpClass Ωpos Btilde p) =
      lpBoundedGtpClass Ωpos Btilde p := by
  ext f; simp only [Set.mem_image, mem_toBoundedContinuousSet_iff]
  refine ⟨by rintro ⟨g, hg, rfl⟩; exact hg, fun hf ↦ ?_⟩
  obtain ⟨a₀, a, b, _, hfEq⟩ := (lpBoundedGtpClass_def Ωpos Btilde p ▸ hf :)
  have hcoe : (realGtpBoundedContinuous Ωpos a₀ a b : InputDomain d → ℝ) = f :=
    funext fun x ↦ by simp [hfEq x]
  exact ⟨realGtpBoundedContinuous Ωpos a₀ a b, hcoe.symm ▸ hf, hcoe⟩

/-- Coercing `toBoundedContinuousSet (l2BoundedGtpClass Ωpos Btilde)` recovers
`l2BoundedGtpClass Ωpos Btilde`. -/
theorem l2BoundedGtpClass_eq_coe_toBoundedContinuousSet {d : ℕ} (Ωpos : Finset (Fin d → ℝ))
    (Btilde : ℝ) :
    ((↑) : (InputDomain d →ᵇ ℝ) → (InputDomain d → ℝ)) ''
        toBoundedContinuousSet (l2BoundedGtpClass Ωpos Btilde) =
      l2BoundedGtpClass Ωpos Btilde := by
  simpa using lpBoundedGtpClass_eq_coe_toBoundedContinuousSet Ωpos Btilde 2

private lemma zero_mem_supBoundedGtpClass {d : ℕ} (Ω : Finset (Fin d → ℝ)) {B : ℝ} (hB : 0 ≤ B) :
    (0 : InputDomain d → ℝ) ∈ supBoundedGtpClass Ω B :=
  mem_supBoundedGtpClass_iff.mpr ⟨fun _ ↦ by simpa using hB, 0,
    isConjSymmetricCoeff_iff.mpr fun _ _ ↦ by simp, fun _ ↦ by simp⟩

private lemma norm_realGtpBoundedContinuous_le_l1 {d : ℕ} (Ωpos : Finset (Fin d → ℝ))
    (a₀ : ℝ) (a b : (Fin d → ℝ) → ℝ) :
    ‖realGtpBoundedContinuous Ωpos a₀ a b‖ ≤ gtpCoeffL1Norm Ωpos a₀ a b := by
  refine (BoundedContinuousFunction.norm_le (gtpCoeffL1Norm_nonneg Ωpos a₀ a b)).mpr fun x ↦ ?_
  rw [Real.norm_eq_abs, coe_realGtpBoundedContinuous]; dsimp only
  rw [realGtp_apply, gtpCoeffL1Norm_apply]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_nonneg a₀]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ ↦ ?_)
    exact (abs_add_le _ _).trans (add_le_add
      (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
      (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)))

private lemma realGtpBoundedContinuous_sub {d : ℕ} (Ωpos : Finset (Fin d → ℝ))
    (a₀ a₀' : ℝ) (a a' b b' : (Fin d → ℝ) → ℝ) :
    realGtpBoundedContinuous Ωpos a₀ a b - realGtpBoundedContinuous Ωpos a₀' a' b' =
      realGtpBoundedContinuous Ωpos (a₀ - a₀') (a - a') (b - b') := by
  ext x; simp only [FunLike.coe_sub, Pi.sub_apply, coe_realGtpBoundedContinuous, realGtp_apply]
  rw [add_sub_add_comm, ← sub_div, ← Finset.sum_sub_distrib]
  exact congrArg ((a₀ - a₀') / 2 + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Supremum-norm Lipschitz bound between two real GTPs in terms of the $\ell^1$-norm of their
Fourier coefficient difference. -/
theorem norm_sub_realGtpBoundedContinuous_le_l1 {d : ℕ} (Ωpos : Finset (Fin d → ℝ))
    (a₀ a₀' : ℝ) (a a' b b' : (Fin d → ℝ) → ℝ) :
    ‖realGtpBoundedContinuous Ωpos a₀ a b - realGtpBoundedContinuous Ωpos a₀' a' b'‖ ≤
      gtpCoeffL1Norm Ωpos (a₀ - a₀') (a - a') (b - b') := by
  rw [realGtpBoundedContinuous_sub]
  exact norm_realGtpBoundedContinuous_le_l1 Ωpos (a₀ - a₀') (a - a') (b - b')

private abbrev CoeffIdx {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) : Type := Unit ⊕ (↥Ωpos ⊕ ↥Ωpos)

private lemma card_coeffIdx {d : ℕ} {Ω Ωpos : Finset (Fin d → ℝ)} (hHalf : IsHalfSpectrum Ω Ωpos) :
    Fintype.card (CoeffIdx Ωpos) = Ω.card := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_coe, hHalf.card_eq]
  omega

private def encodeCoeff {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (a₀ : ℝ) (a b : (Fin d → ℝ) → ℝ) :
    CoeffIdx Ωpos → ℝ
  | Sum.inl () => a₀
  | Sum.inr (Sum.inl ω) => a ω.1
  | Sum.inr (Sum.inr ω) => b ω.1

private noncomputable def extendPos {d : ℕ} {Ωpos : Finset (Fin d → ℝ)} (w : ↥Ωpos → ℝ)
    (ω : Fin d → ℝ) : ℝ :=
  if h : ω ∈ Ωpos then w ⟨ω, h⟩ else 0

private lemma extendPos_mem {d : ℕ} {Ωpos : Finset (Fin d → ℝ)} (w : ↥Ωpos → ℝ)
    {ω : Fin d → ℝ} (hω : ω ∈ Ωpos) : extendPos w ω = w ⟨ω, hω⟩ := by
  dsimp only [extendPos]; split_ifs; rfl

private lemma extendPos_sub {d : ℕ} {Ωpos : Finset (Fin d → ℝ)} (w₁ w₂ : ↥Ωpos → ℝ) :
    extendPos (w₁ - w₂) = extendPos w₁ - extendPos w₂ := by
  ext ω; dsimp only [extendPos, Pi.sub_apply]; split_ifs <;> simp

private lemma sum_coeffIdx_eq {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (F : ℝ → ℝ)
    (a₀ : ℝ) (a b : (Fin d → ℝ) → ℝ) :
    (∑ idx : CoeffIdx Ωpos, F (encodeCoeff Ωpos a₀ a b idx)) =
      F a₀ + ∑ ω ∈ Ωpos, (F (a ω) + F (b ω)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type]; dsimp only [encodeCoeff]
  rw [← Finset.sum_add_distrib, Finset.sum_coe_sort Ωpos (fun ω ↦ F (a ω) + F (b ω))]

/-- Hölder inequality bounding `gtpCoeffL1Norm` by $|\Omega|^{1 - 1 / p} \cdot
\mathrm{gtpCoeffLpNorm}$ for all $p \ge 1$ (including $p = \infty$, where $1 - 1 / 0 = 1$). -/
theorem gtpCoeffL1Norm_le_card_rpow_mul_lp {d : ℕ} {Ω Ωpos : Finset (Fin d → ℝ)}
    (hHalf : IsHalfSpectrum Ω Ωpos) (a₀ : ℝ) (a b : (Fin d → ℝ) → ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    gtpCoeffL1Norm Ωpos a₀ a b ≤
      (Ω.card : ℝ) ^ (1 - 1 / p.toReal) * gtpCoeffLpNorm Ωpos a₀ a b p := by
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · simp
  rcases eq_or_ne p ⊤ with rfl | hpt
  · simp only [ENNReal.toReal_top, div_zero, sub_zero, Real.rpow_one, gtpCoeffLpNorm_top,
      gtpCoeffL1Norm_apply]
    let M : ℝ :=
      if h : Ωpos.Nonempty then max |a₀| (Ωpos.sup' h (fun ω ↦ max |a ω| |b ω|)) else |a₀|
    change |a₀| + (∑ ω ∈ Ωpos, (|a ω| + |b ω|)) ≤ (Ω.card : ℝ) * M
    have ha0 : |a₀| ≤ M := by dsimp [M]; split_ifs <;> simp
    have hsum : (∑ ω ∈ Ωpos, (|a ω| + |b ω|)) ≤ 2 * (Ωpos.card : ℝ) * M := by
      rcases Ωpos.eq_empty_or_nonempty with hEmpty | hne
      · simp [hEmpty]
      · refine (Finset.sum_le_sum (g := fun _ ↦ 2 * M) fun ω hω ↦ ?_).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
        have hωM : max |a ω| |b ω| ≤ M := by
          dsimp only [M]; split_ifs
          exact (Finset.le_sup' (fun ν ↦ max |a ν| |b ν|) hω).trans (le_max_right _ _)
        linarith [le_max_left |a ω| |b ω|, le_max_right |a ω| |b ω|]
    rw [hHalf.card_eq]; push_cast; linarith
  · have hp0 : p ≠ 0 := (zero_lt_one.trans hp_gt).ne'
    have hr_gt : 1 < p.toReal :=
      ENNReal.toReal_one ▸ (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).mpr hp_gt
    let r : ℝ := p.toReal
    let q : ℝ := r / (r - 1)
    let v : CoeffIdx Ωpos → ℝ := fun idx ↦ |encodeCoeff Ωpos a₀ a b idx|
    have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
      ((Real.holderConjugate_iff_eq_conjExponent hr_gt).mpr rfl) (f := v) (g := fun _ ↦ (1 : ℝ))
      (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ zero_le_one)
    have hlhs : (∑ idx : CoeffIdx Ωpos, v idx * 1) = gtpCoeffL1Norm Ωpos a₀ a b := by
      simp only [mul_one, v, sum_coeffIdx_eq Ωpos abs, gtpCoeffL1Norm_apply]
    have hrhs1 : (∑ idx : CoeffIdx Ωpos, v idx ^ r) ^ (1 / r) =
        gtpCoeffLpNorm Ωpos a₀ a b p := by
      rw [gtpCoeffLpNorm_of_ne Ωpos a₀ a b hp0 hpt]
      dsimp only [v, r]; rw [sum_coeffIdx_eq Ωpos (fun t ↦ |t| ^ p.toReal)]
    have h1q : 1 / q = 1 - 1 / r := by
      dsimp [q]; have : r - 1 ≠ 0 := by linarith
      have : r ≠ 0 := by linarith
      field_simp
    have hrhs2 : (∑ _idx : CoeffIdx Ωpos, (1 : ℝ) ^ q) ^ (1 / q) =
        (Ω.card : ℝ) ^ (1 - 1 / p.toReal) := by
      simp only [Real.one_rpow, Finset.sum_const, Finset.card_univ, card_coeffIdx hHalf,
        nsmul_eq_mul, mul_one, h1q, r]
    rw [hlhs, hrhs1, hrhs2, mul_comm] at hhold; exact hhold

/-- Cauchy–Schwarz bound $\mathrm{gtpCoeffL1Norm} \le \sqrt{|\Omega|} \cdot
\mathrm{gtpCoeffL2Norm}$ over any half-spectrum $\Omega_+$. -/
theorem gtpCoeffL1Norm_le_sqrt_card_mul_l2 {d : ℕ} {Ω Ωpos : Finset (Fin d → ℝ)}
    (hHalf : IsHalfSpectrum Ω Ωpos) (a₀ : ℝ) (a b : (Fin d → ℝ) → ℝ) :
    gtpCoeffL1Norm Ωpos a₀ a b ≤ √(Ω.card : ℝ) * gtpCoeffL2Norm Ωpos a₀ a b := by
  have h := gtpCoeffL1Norm_le_card_rpow_mul_lp hHalf a₀ a b (p := 2) (by norm_num)
  rwa [ENNReal.toReal_ofNat, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, gtpCoeffLpNorm_two] at h

private noncomputable def evalLpCoeff {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (p : ℝ≥0∞)
    (v : PiLp p (fun _ : CoeffIdx Ωpos ↦ ℝ)) : InputDomain d →ᵇ ℝ :=
  realGtpBoundedContinuous Ωpos (v (Sum.inl ()))
    (extendPos fun ω ↦ v (Sum.inr (Sum.inl ω))) (extendPos fun ω ↦ v (Sum.inr (Sum.inr ω)))

private lemma gtpCoeffLpNorm_congr {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (a₀ : ℝ)
    {a a' b b' : (Fin d → ℝ) → ℝ} (ha : ∀ ω ∈ Ωpos, a ω = a' ω) (hb : ∀ ω ∈ Ωpos, b ω = b' ω)
    (p : ℝ≥0∞) : gtpCoeffLpNorm Ωpos a₀ a b p = gtpCoeffLpNorm Ωpos a₀ a' b' p := by
  rw [gtpCoeffLpNorm_def, gtpCoeffLpNorm_def]; split_ifs with hp0 hpt hne
  · rfl
  · exact congrArg (max |a₀|) (Finset.sup'_congr hne rfl fun ω hω ↦ by rw [ha ω hω, hb ω hω])
  · rfl
  · exact congrArg (· ^ (1 / p.toReal)) (congrArg (|a₀| ^ p.toReal + ·)
      (Finset.sum_congr rfl fun ω hω ↦ by rw [ha ω hω, hb ω hω]))

private lemma norm_piLp_eq_gtpCoeffLpNorm {d : ℕ} (Ωpos : Finset (Fin d → ℝ))
    {p : ℝ≥0∞} (hp : 1 ≤ p) (v : PiLp p (fun _ : CoeffIdx Ωpos ↦ ℝ)) :
    ‖v‖ = gtpCoeffLpNorm Ωpos (v (Sum.inl ()))
      (extendPos fun ω ↦ v (Sum.inr (Sum.inl ω)))
      (extendPos fun ω ↦ v (Sum.inr (Sum.inr ω))) p := by
  let aF := extendPos fun ω : ↥Ωpos ↦ v (Sum.inr (Sum.inl ω))
  let bF := extendPos fun ω : ↥Ωpos ↦ v (Sum.inr (Sum.inr ω))
  have hbd : BddAbove (Set.range fun j : CoeffIdx Ωpos ↦ ‖v j‖) := Finite.bddAbove_range _
  rcases eq_or_ne p ⊤ with rfl | hpt
  · rw [PiLp.norm_eq_ciSup, gtpCoeffLpNorm_top]; split_ifs with hne
    · refine le_antisymm (ciSup_le fun idx ↦ ?_) (max_le
        ((Real.norm_eq_abs _).symm.trans_le (le_ciSup hbd (Sum.inl ())))
        (Finset.sup'_le hne _ fun ω hω ↦ max_le
          (by rw [extendPos_mem _ hω, ← Real.norm_eq_abs]
              exact le_ciSup hbd (Sum.inr (Sum.inl ⟨ω, hω⟩)))
          (by rw [extendPos_mem _ hω, ← Real.norm_eq_abs]
              exact le_ciSup hbd (Sum.inr (Sum.inr ⟨ω, hω⟩)))))
      rw [Real.norm_eq_abs]; rcases idx with ⟨⟩ | (⟨ω, hω⟩ | ⟨ω, hω⟩)
      · exact le_max_left _ _
      · exact (show |v (Sum.inr (Sum.inl ⟨ω, hω⟩))| = |aF ω| by
            rw [show aF ω = _ from extendPos_mem _ hω]).trans_le
          ((le_max_left _ _).trans ((Finset.le_sup' (fun ν ↦ max |aF ν| |bF ν|) hω).trans
            (le_max_right _ _)))
      · exact (show |v (Sum.inr (Sum.inr ⟨ω, hω⟩))| = |bF ω| by
            rw [show bF ω = _ from extendPos_mem _ hω]).trans_le
          ((le_max_right _ _).trans ((Finset.le_sup' (fun ν ↦ max |aF ν| |bF ν|) hω).trans
            (le_max_right _ _)))
    · have hEmpty : Ωpos = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      refine le_antisymm (ciSup_le fun idx ↦ ?_)
        ((Real.norm_eq_abs _).symm.trans_le (le_ciSup hbd (Sum.inl ())))
      rw [Real.norm_eq_abs]; rcases idx with ⟨⟩ | (⟨ω, hω⟩ | ⟨ω, hω⟩)
      · exact le_rfl
      · exact False.elim (by simp [hEmpty] at hω)
      · exact False.elim (by simp [hEmpty] at hω)
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    rw [PiLp.norm_eq_sum (ENNReal.toReal_pos hp0 hpt), gtpCoeffLpNorm_of_ne _ _ _ _ hp0 hpt]
    congr 1; rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type]
    simp only [Real.norm_eq_abs]; congr 1
    rw [← Finset.sum_add_distrib, ← Finset.sum_coe_sort Ωpos]
    exact Finset.sum_congr rfl fun ⟨ω, hω⟩ _ ↦ by
      dsimp only; rw [extendPos_mem _ hω, extendPos_mem _ hω]

private lemma image_evalLpCoeff_closedBall {d : ℕ} (Ωpos : Finset (Fin d → ℝ))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (Btilde : ℝ) :
    evalLpCoeff Ωpos p '' Metric.closedBall (0 : PiLp p (fun _ : CoeffIdx Ωpos ↦ ℝ)) Btilde =
      toBoundedContinuousSet (lpBoundedGtpClass Ωpos Btilde p) := by
  have hp : 1 ≤ p := Fact.out
  ext g; simp only [Set.mem_image, mem_toBoundedContinuousSet_iff, lpBoundedGtpClass_def,
    Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨v, hv, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_piLp_eq_gtpCoeffLpNorm Ωpos hp v] at hv
    exact ⟨_, _, _, hv, fun x ↦ by simp [evalLpCoeff]⟩
  · rintro ⟨a₀, a, b, hnorm, hgEq⟩
    let v : PiLp p (fun _ : CoeffIdx Ωpos ↦ ℝ) := WithLp.toLp p (encodeCoeff Ωpos a₀ a b)
    have hv : ‖v‖ = gtpCoeffLpNorm Ωpos a₀ a b p :=
      (norm_piLp_eq_gtpCoeffLpNorm Ωpos hp v).trans (gtpCoeffLpNorm_congr Ωpos a₀
        (fun _ hω ↦ extendPos_mem _ hω) (fun _ hω ↦ extendPos_mem _ hω) p)
    refine ⟨v, Metric.mem_closedBall.mpr (by rw [dist_zero_right, hv]; exact hnorm), ?_⟩
    ext x; rw [hgEq x]; simp only [evalLpCoeff, coe_realGtpBoundedContinuous, realGtp_apply]
    exact congrArg (a₀ / 2 + ·) (Finset.sum_congr rfl fun _ hω ↦ by
      rw [extendPos_mem _ hω, extendPos_mem _ hω]; rfl)

private lemma dist_evalLpCoeff_le {d : ℕ} {Ω Ωpos : Finset (Fin d → ℝ)}
    (hHalf : IsHalfSpectrum Ω Ωpos) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : PiLp p (fun _ : CoeffIdx Ωpos ↦ ℝ)) :
    dist (evalLpCoeff Ωpos p u) (evalLpCoeff Ωpos p v) ≤
      (Ω.card : ℝ) ^ (1 - 1 / p.toReal) * dist u v := by
  have hp : 1 ≤ p := Fact.out
  have hsub : evalLpCoeff Ωpos p u - evalLpCoeff Ωpos p v = evalLpCoeff Ωpos p (u - v) := by
    dsimp only [evalLpCoeff]; rw [realGtpBoundedContinuous_sub, ← extendPos_sub, ← extendPos_sub]
    rfl
  rw [dist_eq_norm, dist_eq_norm, hsub, norm_piLp_eq_gtpCoeffLpNorm Ωpos hp (u - v)]
  exact (norm_realGtpBoundedContinuous_le_l1 Ωpos _ _ _).trans
    (gtpCoeffL1Norm_le_card_rpow_mul_lp hHalf _ _ _ hp)

/-- Supremum-norm covering number bound for the $\ell^p$-bounded GTP class
$\mathcal{H}_\Omega^{\tilde{B}, p}$ ($1 \le p \le \infty$) at all scales
$0 < \varepsilon \le 3 \tilde{B} |\Omega|^{1 - 1 / p}$. -/
theorem coveringNumber_lpBoundedGtpClass_le {d : ℕ} {Ω Ωpos : Finset (Fin d → ℝ)}
    (hHalf : IsHalfSpectrum Ω Ωpos) {p : ℝ≥0∞} (hp : 1 ≤ p) {Btilde : ℝ} (hBtilde : 0 < Btilde)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 3 * Btilde * (Ω.card : ℝ) ^ (1 - 1 / p.toReal)) :
    Metric.coveringNumber (Real.toNNReal ε)
        (toBoundedContinuousSet (lpBoundedGtpClass Ωpos Btilde p)) < ⊤ ∧
      ((Metric.coveringNumber (Real.toNNReal ε)
        (toBoundedContinuousSet (lpBoundedGtpClass Ωpos Btilde p))).toNat : ℝ) ≤
        (3 * Btilde * (Ω.card : ℝ) ^ (1 - 1 / p.toReal) / ε) ^ Ω.card := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  let E := PiLp p (fun _ : CoeffIdx Ωpos ↦ ℝ)
  have hfin_eq : Module.finrank ℝ E = Ω.card := by
    have heq := LinearEquiv.finrank_eq (WithLp.linearEquiv p ℝ (CoeffIdx Ωpos → ℝ))
    rwa [Module.finrank_pi, card_coeffIdx hHalf] at heq
  have : FiniteDimensional ℝ E :=
    Module.Finite.equiv (WithLp.linearEquiv p ℝ (CoeffIdx Ωpos → ℝ)).symm
  let S : ℝ := (Ω.card : ℝ) ^ (1 - 1 / p.toReal)
  have hS_pos : 0 < S :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hHalf.isSymmetricSpectrum.card_pos) _
  rw [← image_evalLpCoeff_closedBall Ωpos Btilde]
  by_cases hε_small : ε ≤ Btilde * S
  · let εt : ℝ := ε / S
    have hεt_pos : 0 < εt := div_pos hε_pos hS_pos
    have hεt_nn_ne : Real.toNNReal εt ≠ 0 := (Real.toNNReal_pos.mpr hεt_pos).ne'
    have hcov_img : Metric.coveringNumber (Real.toNNReal ε)
          (evalLpCoeff Ωpos p '' Metric.closedBall (0 : E) Btilde) ≤
        Metric.coveringNumber (Real.toNNReal εt) (Metric.closedBall (0 : E) Btilde) :=
      coveringNumber_image_le_of_dist fun u _ v _ huv ↦ by
        rw [Real.coe_toNNReal ε hε_pos.le]; rw [Real.coe_toNNReal εt hεt_pos.le] at huv
        exact (dist_evalLpCoeff_le hHalf u v).trans
          ((mul_le_mul_of_nonneg_left huv hS_pos.le).trans_eq (mul_div_cancel₀ ε hS_pos.ne'))
    have hvol := TauCeti.coveringNumber_le_of_subset_closedBall (ε := Real.toNNReal εt)
      (x := (0 : E)) (r := Real.toNNReal Btilde) hεt_nn_ne
      (by rw [Real.coe_toNNReal Btilde hBtilde.le])
    rw [hfin_eq] at hvol
    have hcov_enn : (Metric.coveringNumber (Real.toNNReal ε)
          (evalLpCoeff Ωpos p '' Metric.closedBall (0 : E) Btilde) : ℝ≥0∞) ≤
        ENNReal.ofReal ((3 * Btilde * S / ε) ^ Ω.card) := by
      refine (ENat.toENNReal_le.mpr hcov_img).trans (hvol.trans ?_)
      have h1 : (1 + 2 * (Real.toNNReal Btilde : ℝ≥0∞) / Real.toNNReal εt) =
          ENNReal.ofReal (1 + 2 * Btilde / εt) := by
        have hcoe : (1 + 2 * Btilde / εt : ℝ) =
            ((1 + 2 * Real.toNNReal Btilde / Real.toNNReal εt : ℝ≥0) : ℝ) := by
          push_cast; rw [Real.coe_toNNReal Btilde hBtilde.le, Real.coe_toNNReal εt hεt_pos.le]
        rw [hcoe, ENNReal.ofReal_coe_nnreal]; simp [ENNReal.coe_div hεt_nn_ne]
      rw [h1, ← ENNReal.ofReal_pow (by positivity)]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ _)
      have h1le : 1 ≤ Btilde * S / ε := (one_le_div hε_pos).mpr hε_small
      have h2eq : 2 * Btilde / εt = 2 * (Btilde * S / ε) := by
        dsimp [εt]; rw [div_div_eq_mul_div]; ring
      have h3eq : 3 * Btilde * S / ε = 3 * (Btilde * S / ε) := by ring
      rw [h2eq, h3eq]; linarith
    have hlt_top : Metric.coveringNumber (Real.toNNReal ε)
        (evalLpCoeff Ωpos p '' Metric.closedBall (0 : E) Btilde) < ⊤ := by
      rw [← ENat.toENNReal_lt, ENat.toENNReal_top]; exact hcov_enn.trans_lt ENNReal.ofReal_lt_top
    refine ⟨hlt_top, ?_⟩
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcov_enn
    rw [ENNReal.toReal_ofReal (by positivity)] at hreal
    rwa [← ENat.natCast_toNat hlt_top.ne, ENat.toENNReal_coe, ENNReal.toReal_natCast] at hreal
  · push Not at hε_small
    let A := evalLpCoeff Ωpos p '' Metric.closedBall (0 : E) Btilde
    have h0_mem : evalLpCoeff Ωpos p 0 ∈ A := ⟨0, by simp [hBtilde.le], rfl⟩
    have hcov_one : Metric.IsCover (Real.toNNReal ε) A {evalLpCoeff Ωpos p 0} := by
      rw [Metric.isCover_iff_subset_iUnion_closedBall]; rintro _ ⟨v, hv, rfl⟩
      refine Set.mem_iUnion₂.mpr ⟨evalLpCoeff Ωpos p 0, Set.mem_singleton _, ?_⟩
      rw [Metric.mem_closedBall, Real.coe_toNNReal ε hε_pos.le]
      exact (dist_evalLpCoeff_le hHalf v 0).trans
        ((mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hv) hS_pos.le).trans (by linarith))
    have hle_one : Metric.coveringNumber (Real.toNNReal ε) A ≤ 1 :=
      (hcov_one.coveringNumber_le_encard (Set.singleton_subset_iff.mpr h0_mem)).trans_eq
        (Set.encard_singleton _)
    exact ⟨hle_one.trans_lt (by simp),
      ((Nat.cast_le.mpr (ENat.toNat_le_of_le_natCast hle_one)).trans_eq Nat.cast_one).trans
        (one_le_pow₀ ((one_le_div hε_pos).mpr hε_le))⟩

/-- Supremum-norm covering number bound for the $\ell^2$-bounded GTP class
$\mathcal{H}_\Omega^{\tilde{B}}$ at all scales $0 < \varepsilon \le 3 \tilde{B} \sqrt{|\Omega|}$. -/
theorem coveringNumber_l2BoundedGtpClass_le {d : ℕ} {Ω Ωpos : Finset (Fin d → ℝ)}
    (hHalf : IsHalfSpectrum Ω Ωpos) {Btilde : ℝ} (hBtilde : 0 < Btilde)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 3 * Btilde * √(Ω.card : ℝ)) :
    Metric.coveringNumber (Real.toNNReal ε)
        (toBoundedContinuousSet (l2BoundedGtpClass Ωpos Btilde)) < ⊤ ∧
      ((Metric.coveringNumber (Real.toNNReal ε)
        (toBoundedContinuousSet (l2BoundedGtpClass Ωpos Btilde))).toNat : ℝ) ≤
        (3 * Btilde * √(Ω.card : ℝ) / ε) ^ Ω.card := by
  have hrpow : (Ω.card : ℝ) ^ (1 - 1 / (2 : ℝ≥0∞).toReal) = √(Ω.card : ℝ) := by
    rw [ENNReal.toReal_ofNat, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  rw [← lpBoundedGtpClass_two, ← hrpow]
  exact coveringNumber_lpBoundedGtpClass_le hHalf (p := 2) (by norm_num) hBtilde
    hε_pos (hrpow.symm ▸ hε_le)

/-- Approximate monotonicity of uniform-norm covering numbers under the inclusion
$\mathcal{F}_\Omega^B \subseteq \mathcal{H}_\Omega^{\tilde{B}}$. -/
theorem coveringNumber_supBoundedGtpClass_subset_le {d : ℕ} {Ω Ωpos : Finset (Fin d → ℝ)}
    {B Btilde : ℝ} (hSub : supBoundedGtpClass Ω B ⊆ l2BoundedGtpClass Ωpos Btilde) (ε : ℝ≥0) :
    Metric.coveringNumber ε (toBoundedContinuousSet (supBoundedGtpClass Ω B)) ≤
      Metric.coveringNumber (ε / 2) (toBoundedContinuousSet (l2BoundedGtpClass Ωpos Btilde)) :=
  Metric.coveringNumber_subset_le fun _ hg ↦
    mem_toBoundedContinuousSet_iff.mpr (hSub (mem_toBoundedContinuousSet_iff.mp hg))

/-- Supremum-norm covering number bound $(6 \tilde{B} \sqrt{|\Omega|} / \varepsilon)^{|\Omega|}$
for $\mathcal{F}_\Omega^B \subseteq \mathcal{H}_\Omega^{\tilde{B}}$ at all scales
$0 < \varepsilon \le 6 \tilde{B} \sqrt{|\Omega|}$. -/
theorem coveringNumber_supBoundedGtpClass_le {d : ℕ} {Ω Ωpos : Finset (Fin d → ℝ)}
    (hHalf : IsHalfSpectrum Ω Ωpos) {Btilde : ℝ} (hBtilde : 0 < Btilde) {B : ℝ}
    (hSub : supBoundedGtpClass Ω B ⊆ l2BoundedGtpClass Ωpos Btilde)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 6 * Btilde * √(Ω.card : ℝ)) :
    Metric.coveringNumber (Real.toNNReal ε)
        (toBoundedContinuousSet (supBoundedGtpClass Ω B)) < ⊤ ∧
      ((Metric.coveringNumber (Real.toNNReal ε)
        (toBoundedContinuousSet (supBoundedGtpClass Ω B))).toNat : ℝ) ≤
        (6 * Btilde * √(Ω.card : ℝ) / ε) ^ Ω.card := by
  have hhalf_pos : 0 < ε / 2 := half_pos hε_pos
  have hl2 := coveringNumber_l2BoundedGtpClass_le hHalf hBtilde hhalf_pos (by linarith)
  have hsub := coveringNumber_supBoundedGtpClass_subset_le hSub (Real.toNNReal ε)
  have hnn_div : Real.toNNReal ε / 2 = Real.toNNReal (ε / 2) := by
    ext; push_cast; rw [Real.coe_toNNReal ε hε_pos.le, Real.coe_toNNReal (ε / 2) hhalf_pos.le]
  rw [hnn_div] at hsub
  exact ⟨hsub.trans_lt hl2.1, (Nat.cast_le.mpr (ENat.toNat_le_toNat hsub hl2.1.ne)).trans
    (hl2.2.trans_eq (by congr 1; field_simp; ring))⟩

/-- Global all-$\varepsilon > 0$ uniform-norm covering number bound
$\max\bigl(1, (6 \tilde{B} \sqrt{|\Omega|} / \varepsilon)^{|\Omega|}\bigr)$ for
$\mathcal{F}_\Omega^B \subseteq \mathcal{H}_\Omega^{\tilde{B}}$. -/
theorem coveringNumber_supBoundedGtpClass_le_max {d : ℕ} {Ω Ωpos : Finset (Fin d → ℝ)}
    (hHalf : IsHalfSpectrum Ω Ωpos) {Btilde : ℝ} (hBtilde : 0 < Btilde) {B : ℝ}
    (hSub : supBoundedGtpClass Ω B ⊆ l2BoundedGtpClass Ωpos Btilde) {ε : ℝ} (hε_pos : 0 < ε) :
    Metric.coveringNumber (Real.toNNReal ε)
        (toBoundedContinuousSet (supBoundedGtpClass Ω B)) < ⊤ ∧
      ((Metric.coveringNumber (Real.toNNReal ε)
        (toBoundedContinuousSet (supBoundedGtpClass Ω B))).toNat : ℝ) ≤
        max 1 ((6 * Btilde * √(Ω.card : ℝ) / ε) ^ Ω.card) := by
  let ε₀ : ℝ := 6 * Btilde * √(Ω.card : ℝ)
  have hcard_pos : 0 < (Ω.card : ℝ) := Nat.cast_pos.mpr hHalf.isSymmetricSpectrum.card_pos
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; positivity
  rcases le_or_gt ε ε₀ with hle | hgt
  · obtain ⟨hlt, hbd⟩ := coveringNumber_supBoundedGtpClass_le hHalf hBtilde hSub hε_pos hle
    exact ⟨hlt, hbd.trans (le_max_right _ _)⟩
  · obtain ⟨hlt₀, hbd₀⟩ := coveringNumber_supBoundedGtpClass_le hHalf hBtilde hSub hε₀_pos le_rfl
    have hanti := Metric.coveringNumber_anti
      (A := toBoundedContinuousSet (supBoundedGtpClass Ω B)) (Real.toNNReal_mono hgt.le)
    have hbd_one : (6 * Btilde * √(Ω.card : ℝ) / ε₀) ^ Ω.card = 1 := by
      change (ε₀ / ε₀) ^ Ω.card = 1; rw [div_self hε₀_pos.ne', one_pow]
    exact ⟨hanti.trans_lt hlt₀, (Nat.cast_le.mpr (ENat.toNat_le_toNat hanti hlt₀.ne)).trans
      ((hbd₀.trans_eq hbd_one).trans (le_max_left _ _))⟩

/-- Base-$2$ metric entropy bound for $\mathcal{F}_\Omega^B \subseteq
\mathcal{H}_\Omega^{\tilde{B}}$ at all scales $0 < \varepsilon \le 6 \tilde{B} \sqrt{|\Omega|}$. -/
theorem metricEntropy_supBoundedGtpClass_le {d : ℕ} {Ω Ωpos : Finset (Fin d → ℝ)}
    (hHalf : IsHalfSpectrum Ω Ωpos) {Btilde : ℝ} (hBtilde : 0 < Btilde) {B : ℝ}
    (hSub : supBoundedGtpClass Ω B ⊆ l2BoundedGtpClass Ωpos Btilde)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 6 * Btilde * √(Ω.card : ℝ)) :
    metricEntropy (Real.toNNReal ε) (toBoundedContinuousSet (supBoundedGtpClass Ω B)) ≤
      (Ω.card : ℝ) * (Real.logb 2 (6 * Btilde) + (1 / 2) * Real.logb 2 (Ω.card : ℝ) +
        Real.logb 2 (1 / ε)) := by
  have hcard_pos : 0 < (Ω.card : ℝ) := Nat.cast_pos.mpr hHalf.isSymmetricSpectrum.card_pos
  have hpow_ge : 1 ≤ (6 * Btilde * √(Ω.card : ℝ) / ε) ^ Ω.card :=
    one_le_pow₀ ((one_le_div hε_pos).mpr hε_le)
  refine (metricEntropy_le_logb_of_le hpow_ge
    (coveringNumber_supBoundedGtpClass_le hHalf hBtilde hSub hε_pos hε_le).2).trans_eq ?_
  rw [Real.logb_pow, show 6 * Btilde * √(Ω.card : ℝ) / ε =
      (6 * Btilde) * √(Ω.card : ℝ) * (1 / ε) by ring,
    Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos hcard_pos]

/-- Counterexample at $\varepsilon = 12 \tilde{B} \sqrt{|\Omega|}$ showing that for every
half-spectrum $\Omega_+$, $B \ge 0$, and $\tilde{B} > 0$, the unguarded expression
$(6 \tilde{B} \sqrt{|\Omega|} / \varepsilon)^{|\Omega|}$ is strictly smaller than the true covering
number $\mathcal{N}(\mathcal{F}_\Omega^B, \|\cdot\|_\infty, \varepsilon) = 1$. -/
theorem exists_counterexample_covering_large_eps {d : ℕ} {Ω Ωpos : Finset (Fin d → ℝ)}
    (hHalf : IsHalfSpectrum Ω Ωpos) {B : ℝ} (hB : 0 ≤ B) {Btilde : ℝ} (hBtilde : 0 < Btilde)
    (hSub : supBoundedGtpClass Ω B ⊆ l2BoundedGtpClass Ωpos Btilde) :
    ∃ ε : ℝ, 0 < ε ∧
      Metric.coveringNumber (Real.toNNReal ε)
        (toBoundedContinuousSet (supBoundedGtpClass Ω B)) = 1 ∧
      (6 * Btilde * √(Ω.card : ℝ) / ε) ^ Ω.card <
        ((Metric.coveringNumber (Real.toNNReal ε)
          (toBoundedContinuousSet (supBoundedGtpClass Ω B))).toNat : ℝ) := by
  have hcard_pos_nat : 0 < Ω.card := hHalf.isSymmetricSpectrum.card_pos
  have hcard_pos : 0 < (Ω.card : ℝ) := Nat.cast_pos.mpr hcard_pos_nat
  let ε : ℝ := 12 * Btilde * √(Ω.card : ℝ)
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨hlt, hle_max⟩ := coveringNumber_supBoundedGtpClass_le_max hHalf hBtilde hSub hε_pos
  have hpow_lt : (6 * Btilde * √(Ω.card : ℝ) / ε) ^ Ω.card < 1 := by
    have hratio : 6 * Btilde * √(Ω.card : ℝ) / ε = 1 / 2 := by
      dsimp [ε]; have : Btilde ≠ 0 := hBtilde.ne'; have : √(Ω.card : ℝ) ≠ 0 := by positivity
      field_simp; norm_num
    rw [hratio]; exact pow_lt_one₀ (by norm_num) (by norm_num) hcard_pos_nat.ne'
  rw [max_eq_left hpow_lt.le] at hle_max
  have hpos_cov : 0 < Metric.coveringNumber (Real.toNNReal ε)
      (toBoundedContinuousSet (supBoundedGtpClass Ω B)) :=
    Metric.coveringNumber_pos_iff.mpr
      ⟨0, mem_toBoundedContinuousSet_iff.mpr (zero_mem_supBoundedGtpClass Ω hB)⟩
  have hnat_eq : (Metric.coveringNumber (Real.toNNReal ε)
      (toBoundedContinuousSet (supBoundedGtpClass Ω B))).toNat = 1 :=
    le_antisymm (by exact_mod_cast hle_max) (Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun hz ↦
      hpos_cov.ne' ((ENat.natCast_toNat hlt.ne).symm.trans (by simp [hz]))))
  exact ⟨ε, hε_pos, by rw [← ENat.natCast_toNat hlt.ne, hnat_eq]; rfl,
    by rw [hnat_eq, Nat.cast_one]; exact hpow_lt⟩

/-! ### 3. Scale Comparison, Error Function, Entropy Integral, and PAC Generalization Bounds -/

/-- Inclusion $\mathcal{F}_\Omega^B \subseteq \mathcal{H}_\Omega^{\tilde{B}, p}$ ($p \ge 1$,
$B \ge 0$) forces $B \le \tilde{B} |\Omega|^{1 - 1 / p}$. -/
theorem le_mul_card_rpow_of_supBoundedGtpClass_subset {d : ℕ} {Ω Ωpos : Finset (Fin d → ℝ)}
    (hHalf : IsHalfSpectrum Ω Ωpos) {p : ℝ≥0∞} (hp : 1 ≤ p) {B Btilde : ℝ} (hB : 0 ≤ B)
    (hSub : supBoundedGtpClass Ω B ⊆ lpBoundedGtpClass Ωpos Btilde p) :
    B ≤ Btilde * (Ω.card : ℝ) ^ (1 - 1 / p.toReal) := by
  have hf_mem : (fun _ : InputDomain d ↦ B) ∈ supBoundedGtpClass Ω B :=
    (mem_supBoundedGtpClass_iff_realGtp hHalf).mpr
      ⟨fun _ ↦ by simp [abs_of_nonneg hB], 2 * B, 0, 0, fun _ ↦ by simp⟩
  obtain ⟨a₀, a, b, hnorm, hEq⟩ := (lpBoundedGtpClass_def Ωpos Btilde p ▸ hSub hf_mem :)
  have h0 := hEq ⟨0, zero_mem_inputCube d⟩
  simp only [realGtp_apply, freqDot_zero_right, Real.cos_zero, mul_one, Real.sin_zero, mul_zero,
    add_zero] at h0
  have hl1 : B ≤ gtpCoeffL1Norm Ωpos a₀ a b := by
    rw [h0, gtpCoeffL1Norm_apply]
    exact add_le_add (by linarith [le_abs_self a₀, abs_nonneg a₀])
      (Finset.sum_le_sum fun ω _ ↦
        (le_abs_self (a ω)).trans (le_add_of_nonneg_right (abs_nonneg _)))
  have hS_nn : 0 ≤ (Ω.card : ℝ) ^ (1 - 1 / p.toReal) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact hl1.trans ((gtpCoeffL1Norm_le_card_rpow_mul_lp hHalf a₀ a b hp).trans
    ((mul_le_mul_of_nonneg_left hnorm hS_nn).trans_eq (mul_comm _ _)))

/-- Inclusion $\mathcal{F}_\Omega^B \subseteq \mathcal{H}_\Omega^{\tilde{B}}$ ($B \ge 0$) forces
$B \le \tilde{B} \sqrt{|\Omega|}$. -/
theorem le_mul_sqrt_card_of_supBoundedGtpClass_subset {d : ℕ} {Ω Ωpos : Finset (Fin d → ℝ)}
    (hHalf : IsHalfSpectrum Ω Ωpos) {B Btilde : ℝ} (hB : 0 ≤ B)
    (hSub : supBoundedGtpClass Ω B ⊆ l2BoundedGtpClass Ωpos Btilde) :
    B ≤ Btilde * √(Ω.card : ℝ) := by
  have h := le_mul_card_rpow_of_supBoundedGtpClass_subset hHalf (p := 2) (by norm_num) hB
    (by simpa using hSub)
  rwa [ENNReal.toReal_ofNat, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow] at h

/-- Antiderivative identity $\frac{\mathrm{d}}{\mathrm{d}x}\bigl(x \sqrt{\log(1 / x)} -
\frac{\sqrt{\pi}}{2}\,\mathrm{erf}(\sqrt{\log(1 / x)})\bigr) = \sqrt{\log(1 / x)}$ on $(0, 1)$. -/
theorem hasDerivAt_mul_sqrt_log_inv_sub_erf {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    HasDerivAt
      (fun y ↦ y * √(Real.log (1 / y)) - (√Real.pi / 2) * TauCeti.Real.erf (√(Real.log (1 / y))))
      (√(Real.log (1 / x))) x := by
  have hlog_pos : 0 < Real.log (1 / x) := Real.log_pos ((one_lt_div hx.1).mpr hx.2)
  let u : ℝ → ℝ := fun y ↦ √(Real.log (1 / y))
  have hu_pos : 0 < u x := Real.sqrt_pos.mpr hlog_pos
  have hd_log : HasDerivAt (fun y : ℝ ↦ Real.log (1 / y)) (-x⁻¹) x := by
    rw [show (fun y : ℝ ↦ Real.log (1 / y)) = fun y ↦ -Real.log y from
      funext fun y ↦ by rw [one_div, Real.log_inv]]
    exact (Real.hasDerivAt_log hx.1.ne').neg
  have hd_u : HasDerivAt u (1 / (2 * u x) * (-x⁻¹)) x :=
    (Real.hasDerivAt_sqrt hlog_pos.ne').comp x hd_log
  have hexp : Real.exp (-(u x) ^ 2) = x := by
    dsimp [u]; rw [Real.sq_sqrt hlog_pos.le, one_div, Real.log_inv, neg_neg, Real.exp_log hx.1]
  refine (((hasDerivAt_id x).mul hd_u).sub
    (((TauCeti.Real.hasDerivAt_erf (u x)).comp x hd_u).const_mul (√Real.pi / 2))).congr_deriv ?_
  dsimp only [id_eq]; rw [hexp]
  have : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have : x ≠ 0 := hx.1.ne'
  have : u x ≠ 0 := hu_pos.ne'
  field_simp; ring

/-- Interval integrability and sharp Cauchy–Schwarz / AM–GM upper bound
$\int_0^B \sqrt{\log(A / \beta)}\,\mathrm{d}\beta \le B \sqrt{\log(A / B) + 1}$ for
$0 < B \le A$. -/
theorem integral_sqrt_log_div_le {A B : ℝ} (hB : 0 < B) (hBA : B ≤ A) :
    IntervalIntegrable (fun β ↦ √(Real.log (A / β))) volume 0 B ∧
      (∫ β in (0 : ℝ)..B, √(Real.log (A / β))) ≤ B * √(Real.log (A / B) + 1) := by
  have hA : 0 < A := hB.trans_le hBA
  have hAB : 1 ≤ A / B := (one_le_div hB).mpr hBA
  let μ : ℝ := √(Real.log (A / B) + 1)
  have hμ_sq : μ ^ 2 = Real.log (A / B) + 1 := Real.sq_sqrt (by linarith [Real.log_nonneg hAB])
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr (by linarith [Real.log_nonneg hAB])
  let f : ℝ → ℝ := fun β ↦ √(Real.log (A / β))
  let dom : ℝ → ℝ := fun β ↦ (2 * μ)⁻¹ * (Real.log A - Real.log β + μ ^ 2)
  have hdom_int : IntervalIntegrable dom volume 0 B :=
    ((intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log').add
      intervalIntegrable_const).const_mul (2 * μ)⁻¹
  have hpt : ∀ β ∈ Set.Ioc 0 B, f β ≤ dom β := fun β hβ ↦ by
    have hlog_nn : 0 ≤ Real.log (A / β) := Real.log_nonneg ((one_le_div hβ.1).mpr (hβ.2.trans hBA))
    have hexp : (f β - μ) ^ 2 = Real.log A - Real.log β - 2 * μ * f β + μ ^ 2 := by
      calc (f β - μ) ^ 2 = (f β) ^ 2 - 2 * μ * f β + μ ^ 2 := by ring
        _ = Real.log A - Real.log β - 2 * μ * f β + μ ^ 2 := by
            rw [Real.sq_sqrt hlog_nn, Real.log_div hA.ne' hβ.1.ne']
    exact (le_inv_mul_iff₀ (by positivity : 0 < 2 * μ)).mpr (by linarith [sq_nonneg (f β - μ)])
  have hf_meas : Measurable f :=
    (Real.measurable_log.comp (measurable_const.div measurable_id)).sqrt
  have hdom_on := (intervalIntegrable_iff_integrableOn_Ioc_of_le hB.le).mp hdom_int
  have hf_on : IntegrableOn f (Set.Ioc 0 B) volume :=
    hdom_on.mono' hf_meas.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioc
      fun β hβ ↦ by rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact hpt β hβ)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hB.le).mpr hf_on, ?_⟩
  have hmono : (∫ β in (0 : ℝ)..B, f β) ≤ ∫ β in (0 : ℝ)..B, dom β := by
    rw [intervalIntegral.integral_of_le hB.le, intervalIntegral.integral_of_le hB.le]
    exact setIntegral_mono_on hf_on hdom_on measurableSet_Ioc hpt
  refine hmono.trans_eq ?_; dsimp only [dom]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add
      (intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log')
      intervalIntegrable_const,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_log',
    intervalIntegral.integral_const, intervalIntegral.integral_const, integral_log_from_zero]
  simp only [sub_zero, smul_eq_mul]
  have hlog_AB : Real.log A - Real.log B + 1 = μ ^ 2 := by
    rw [hμ_sq, Real.log_div hA.ne' hB.ne']
  have : μ ≠ 0 := hμ_pos.ne'
  calc (2 * μ)⁻¹ * (B * Real.log A - (B * Real.log B - B) + B * μ ^ 2)
      = (2 * μ)⁻¹ * (B * (Real.log A - Real.log B + 1) + B * μ ^ 2) := by ring
    _ = (2 * μ)⁻¹ * (2 * B * μ ^ 2) := by rw [hlog_AB]; ring
    _ = B * μ := by field_simp

private lemma coveringNumber_empiricalL2_le_bcf {d m : ℕ} (x : Fin m → InputDomain d)
    {ℱ : Set (InputDomain d → ℝ)}
    (hcoe : ((↑) : (InputDomain d →ᵇ ℝ) → (InputDomain d → ℝ)) '' toBoundedContinuousSet ℱ = ℱ)
    (β : ℝ≥0) :
    Metric.coveringNumber β (ProbabilityTheory.toEmpiricalL2 x '' ℱ) ≤
      Metric.coveringNumber β (toBoundedContinuousSet ℱ) := by
  let Φ : (InputDomain d →ᵇ ℝ) → ProbabilityTheory.EmpiricalL2 x :=
    fun g ↦ ProbabilityTheory.toEmpiricalL2 x g
  have himg : Φ '' toBoundedContinuousSet ℱ = ProbabilityTheory.toEmpiricalL2 x '' ℱ := by
    conv_rhs => rw [← hcoe]
    rw [Set.image_image]
  rw [← himg]
  refine coveringNumber_image_le_of_dist fun g₁ _ g₂ _ hdist ↦ ?_
  rw [ProbabilityTheory.dist_toEmpiricalL2]
  refine (empiricalL2Dist_le_of_forall x (norm_nonneg (g₁ - g₂)) fun i ↦ ?_).trans
    (dist_eq_norm g₁ g₂ ▸ hdist)
  simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (g₁ - g₂) (x i)

private lemma empiricalRademacherComplexity_supBoundedGtpClass_le_covering_lp {d m : ℕ}
    (hm : 0 < m) {Ω Ωpos : Finset (Fin d → ℝ)} (hHalf : IsHalfSpectrum Ω Ωpos)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {B Btilde : ℝ} (hB : 0 < B) (hBtilde : 0 < Btilde)
    (hSub : supBoundedGtpClass Ω B ⊆ lpBoundedGtpClass Ωpos Btilde p)
    (x : Fin m → InputDomain d) :
    ProbabilityTheory.empiricalRademacherComplexity (supBoundedGtpClass Ω B) x ≤
      (12 * B / √(m : ℝ)) *
        √((Ω.card : ℝ) *
          (Real.log (6 * Btilde * (Ω.card : ℝ) ^ (1 - 1 / p.toReal) / B) + 1)) := by
  let S : ℝ := (Ω.card : ℝ) ^ (1 - 1 / p.toReal)
  let A : ℝ := 6 * Btilde * S
  have hS_pos : 0 < S :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hHalf.isSymmetricSpectrum.card_pos) _
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hBA : B ≤ A := (le_mul_card_rpow_of_supBoundedGtpClass_subset hHalf hp hB.le hSub).trans
    (by dsimp [A]; linarith [mul_pos hBtilde hS_pos])
  have hne : (supBoundedGtpClass Ω B).Nonempty := ⟨0, zero_mem_supBoundedGtpClass Ω hB.le⟩
  have hrad : ∀ f ∈ supBoundedGtpClass Ω B, ProbabilityTheory.empiricalL2Dist x f 0 ≤ B :=
    fun f hf ↦ empiricalL2Dist_le_of_forall x hB.le fun i ↦ by
      simpa using (mem_supBoundedGtpClass_iff.mp hf).1 (x i)
  let N : ℝ → ℝ := fun β ↦ (A / β) ^ Ω.card
  have hN_anti : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < B → N b ≤ N a := fun a b ha hab _ ↦
    pow_le_pow_left₀ (div_nonneg hA_pos.le (ha.trans_le hab).le)
      (div_le_div_of_nonneg_left hA_pos.le ha hab) _
  have hN_ge : ∀ β ∈ Set.Ioo 0 B, 1 ≤ N β := fun β hβ ↦
    one_le_pow₀ ((one_le_div hβ.1).mpr (hβ.2.le.trans hBA))
  have hN_cov : ∀ β ∈ Set.Ioo 0 B, ((Metric.coveringNumber (Real.toNNReal β)
      (ProbabilityTheory.toEmpiricalL2 x '' supBoundedGtpClass Ω B)).toNat : ℝ) ≤ N β := by
    intro β hβ
    have h1 := coveringNumber_empiricalL2_le_bcf x
      (supBoundedGtpClass_eq_coe_toBoundedContinuousSet hHalf B) (Real.toNNReal β)
    have hnn : Real.toNNReal β / 2 = Real.toNNReal (β / 2) := by
      ext; push_cast
      rw [Real.coe_toNNReal β hβ.1.le, Real.coe_toNNReal (β / 2) (half_pos hβ.1).le]
    have h2 : Metric.coveringNumber (Real.toNNReal β)
          (toBoundedContinuousSet (supBoundedGtpClass Ω B)) ≤
        Metric.coveringNumber (Real.toNNReal (β / 2))
          (toBoundedContinuousSet (lpBoundedGtpClass Ωpos Btilde p)) :=
      hnn ▸ Metric.coveringNumber_subset_le fun _ hg ↦
        mem_toBoundedContinuousSet_iff.mpr (hSub (mem_toBoundedContinuousSet_iff.mp hg))
    obtain ⟨hlt, hlp⟩ := coveringNumber_lpBoundedGtpClass_le hHalf hp hBtilde (half_pos hβ.1)
      (by dsimp [A] at hBA; linarith [hβ.2])
    exact ((Nat.cast_le.mpr (ENat.toNat_le_toNat (h1.trans h2) hlt.ne)).trans hlp).trans_eq
      (by dsimp [N, A]; congr 1; field_simp; ring)
  have hfun_eq : (fun β ↦ √(Real.log (N β))) =
      fun β ↦ √(Ω.card : ℝ) * √(Real.log (A / β)) := by
    ext β; dsimp [N]; rw [Real.log_pow, Real.sqrt_mul (Nat.cast_nonneg _)]
  obtain ⟨hint₀, hval₀⟩ := integral_sqrt_log_div_le hB hBA
  have hdud := empiricalRademacherComplexity_le_dudley_zero hm x hne hB hrad hN_anti hN_ge hN_cov
    (hfun_eq ▸ hint₀.const_mul _)
  rw [hfun_eq, intervalIntegral.integral_const_mul] at hdud
  calc ProbabilityTheory.empiricalRademacherComplexity (supBoundedGtpClass Ω B) x
      ≤ (12 / √(m : ℝ)) * (√(Ω.card : ℝ) * ∫ β in (0 : ℝ)..B, √(Real.log (A / β))) := hdud
    _ ≤ (12 / √(m : ℝ)) * (√(Ω.card : ℝ) * (B * √(Real.log (A / B) + 1))) := by gcongr
    _ = (12 * B / √(m : ℝ)) * √((Ω.card : ℝ) * (Real.log (A / B) + 1)) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring

/-- Empirical Rademacher complexity bound for $\mathcal{F}_\Omega^B \subseteq
\mathcal{H}_\Omega^{\tilde{B}}$ derived via Dudley's entropy integral. -/
theorem empiricalRademacherComplexity_supBoundedGtpClass_le_covering {d m : ℕ}
    (hm : 0 < m) {Ω Ωpos : Finset (Fin d → ℝ)} (hHalf : IsHalfSpectrum Ω Ωpos)
    {B Btilde : ℝ} (hB : 0 < B) (hBtilde : 0 < Btilde)
    (hSub : supBoundedGtpClass Ω B ⊆ l2BoundedGtpClass Ωpos Btilde) (x : Fin m → InputDomain d) :
    ProbabilityTheory.empiricalRademacherComplexity (supBoundedGtpClass Ω B) x ≤
      (12 * B / √(m : ℝ)) *
        √((Ω.card : ℝ) * (Real.log (6 * Btilde * √(Ω.card : ℝ) / B) + 1)) := by
  have h := empiricalRademacherComplexity_supBoundedGtpClass_le_covering_lp hm hHalf
    (p := 2) (by norm_num) hB hBtilde (by simpa using hSub) x
  rwa [ENNReal.toReal_ofNat, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow] at h

private noncomputable def paramGtpEval {d : ℕ} (Ωpos : Finset (Fin d → ℝ))
    (θ : ℝ × (↥Ωpos → ℝ) × (↥Ωpos → ℝ)) (x : InputDomain d) : ℝ :=
  θ.1 / 2 + ∑ ω : ↥Ωpos,
    (θ.2.1 ω * Real.cos (freqDot ω.1 x.1) + θ.2.2 ω * Real.sin (freqDot ω.1 x.1))

private lemma pac_gtp_of_empRad_le {d m : ℕ} (hm : 0 < m)
    {Ω Ωpos : Finset (Fin d → ℝ)} (hHalf : IsHalfSpectrum Ω Ωpos) (B : ℝ)
    {ℓ : ℝ → ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hmeas_ℓ : Measurable (Function.uncurry ℓ))
    (hcont_ℓ : ∀ y : ℝ, Continuous (ℓ y)) (hbdd_ℓ : ∀ y z : ℝ, ℓ y z ∈ Set.Icc 0 c)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] {K : ℝ}
    (hK : ∀ S : Fin m → InputDomain d × ℝ,
      2 * ProbabilityTheory.empiricalRademacherComplexity
        (lossClass ℓ (supBoundedGtpClass Ω B)) S ≤ K) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {S : Fin m → InputDomain d × ℝ | ∀ f ∈ supBoundedGtpClass Ω B,
        generalizationGap P S ℓ f ≤ K + 3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  let Θ := ℝ × (↥Ωpos → ℝ) × (↥Ωpos → ℝ)
  let T : Set Θ := {θ | paramGtpEval Ωpos θ ∈ supBoundedGtpClass Ω B}
  let Φ : Θ → (InputDomain d × ℝ) → ℝ := fun θ z ↦ ℓ z.2 (paramGtpEval Ωpos θ z.1)
  have himg : Φ '' T = lossClass ℓ (supBoundedGtpClass Ω B) := by
    ext g; simp only [Set.mem_image, T, Set.mem_ofPred_eq, mem_lossClass_iff, Φ]
    refine ⟨by rintro ⟨θ, hθ, rfl⟩; exact ⟨paramGtpEval Ωpos θ, hθ, rfl⟩, ?_⟩
    rintro ⟨f, hf, rfl⟩
    obtain ⟨_, a₀, a, b, hfEq⟩ := (mem_supBoundedGtpClass_iff_realGtp hHalf).mp hf
    let θ : Θ := (a₀, (fun ω ↦ a ω.1, fun ω ↦ b ω.1))
    have hθEq : paramGtpEval Ωpos θ = f := funext fun x ↦ by
      rw [hfEq x, realGtp_apply]; dsimp only [paramGtpEval, θ]; rw [← Finset.sum_coe_sort Ωpos]
    exact ⟨θ, hθEq.symm ▸ hf, by rw [hθEq]⟩
  have hsep : ProbabilityTheory.HasCountablePointwiseDense
      (lossClass ℓ (supBoundedGtpClass Ω B)) := by
    rw [← himg]
    refine ProbabilityTheory.hasCountablePointwiseDense_image_of_continuous T Φ fun z ↦ ?_
    refine (hcont_ℓ z.2).comp ((continuous_fst.div_const 2).add ?_)
    have hsum_eq : (fun θ : Θ ↦ ∑ ω : ↥Ωpos,
        (θ.2.1 ω * Real.cos (freqDot ω.1 z.1.1) + θ.2.2 ω * Real.sin (freqDot ω.1 z.1.1))) =
        ∑ ω : ↥Ωpos, fun θ : Θ ↦
          θ.2.1 ω * Real.cos (freqDot ω.1 z.1.1) + θ.2.2 ω * Real.sin (freqDot ω.1 z.1.1) := by
      ext θ; simp
    rw [hsum_eq]
    exact Finset.sum_induction _ Continuous (fun _ _ h₁ h₂ ↦ h₁.add h₂) continuous_zero fun ω _ ↦
      (((continuous_apply ω).comp (continuous_fst.comp continuous_snd)).mul continuous_const).add
        (((continuous_apply ω).comp (continuous_snd.comp continuous_snd)).mul continuous_const)
  have hmeas : ∀ g ∈ lossClass ℓ (supBoundedGtpClass Ω B), Measurable g := by
    intro g hg; obtain ⟨f, hf, rfl⟩ := mem_lossClass_iff.mp hg
    obtain ⟨_, a₀, a, b, hfEq⟩ := (mem_supBoundedGtpClass_iff_realGtp hHalf).mp hf
    have hcoe : (realGtpBoundedContinuous Ωpos a₀ a b : InputDomain d → ℝ) = f :=
      funext fun x ↦ by simp [hfEq x]
    exact hmeas_ℓ.comp (measurable_snd.prodMk
      ((hcoe ▸ (realGtpBoundedContinuous Ωpos a₀ a b).continuous).measurable.comp measurable_fst))
  have hbdd : ∀ g ∈ lossClass ℓ (supBoundedGtpClass Ω B), ∀ z, g z ∈ Set.Icc 0 c := by
    intro g hg z; obtain ⟨f, _, rfl⟩ := mem_lossClass_iff.mp hg; exact hbdd_ℓ z.2 (f z.1)
  have hpac :=
    ProbabilityTheory.measureReal_forall_integral_sub_empiricalExpectation_le_empiricalRademacher_ge
      P hm hsep hmeas hc hbdd hδ₀ hδ₁
  refine hpac.trans (MeasureTheory.measureReal_mono fun S hS f hf ↦ ?_)
  rw [generalizationGap_def, trueRisk_apply, empiricalRisk_def]
  linarith [hS (fun z ↦ ℓ z.2 (f z.1)) (lossFunction_mem_lossClass ℓ hf), hK S]

private lemma lipschitz_nonneg_params {ℓ : ℝ → ℝ → ℝ} {c L : ℝ}
    (hℓ : IsBoundedLipschitzLoss ℓ c L) : 0 ≤ c ∧ 0 ≤ L ∧ ∀ y : ℝ, Continuous (ℓ y) := by
  have hc : 0 ≤ c := (hℓ.nonneg 0 0).trans (hℓ.le_bound 0 0)
  have hL : 0 ≤ L := by
    have h := hℓ.abs_sub_le 0 1 0; have : 0 ≤ |ℓ 0 1 - ℓ 0 0| := abs_nonneg _
    norm_num at h; linarith
  refine ⟨hc, hL, fun y ↦ ?_⟩
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun z₁ z₂ ↦ ?_).continuous
  rw [Real.coe_toNNReal L hL, Real.dist_eq, Real.dist_eq]; exact hℓ.abs_sub_le y z₁ z₂

/-- High-probability covering-number generalization bound for $\mathcal{F}_\Omega^B \subseteq
\mathcal{H}_\Omega^{\tilde{B}, p}$ ($1 \le p \le \infty$) under a $[0, c]$-valued $L$-Lipschitz
loss. -/
theorem covering_generalization_bound_gtp_lp {d m : ℕ} (hm : 0 < m)
    {Ω Ωpos : Finset (Fin d → ℝ)} (hHalf : IsHalfSpectrum Ω Ωpos) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {B Btilde : ℝ} (hB : 0 < B) (hBtilde : 0 < Btilde)
    (hSub : supBoundedGtpClass Ω B ⊆ lpBoundedGtpClass Ωpos Btilde p)
    {ℓ : ℝ → ℝ → ℝ} {c L : ℝ} (hℓ : IsBoundedLipschitzLoss ℓ c L)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {S : Fin m → InputDomain d × ℝ | ∀ f ∈ supBoundedGtpClass Ω B,
        generalizationGap P S ℓ f ≤
          (24 * L * B / √(m : ℝ)) *
            √((Ω.card : ℝ) *
              (Real.log (6 * Btilde * (Ω.card : ℝ) ^ (1 - 1 / p.toReal) / B) + 1)) +
          3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  obtain ⟨hc, hL, hcont⟩ := lipschitz_nonneg_params hℓ
  refine pac_gtp_of_empRad_le hm hHalf B hc hℓ.measurable hcont
    (fun y z ↦ ⟨hℓ.nonneg y z, hℓ.le_bound y z⟩) hδ₀ hδ₁ P fun S ↦ ?_
  have htal : ProbabilityTheory.empiricalRademacherComplexity
      (lossClass ℓ (supBoundedGtpClass Ω B)) S ≤
      L * ProbabilityTheory.empiricalRademacherComplexity
        (supBoundedGtpClass Ω B) (sampleInputs S) := by
    rw [lossClass_def, sampleInputs_def]
    exact ProbabilityTheory.empiricalRademacherComplexity_lossComp_le S
      ⟨B, fun h hh i ↦ (mem_supBoundedGtpClass_iff.mp hh).1 (S i).1⟩ hL ℓ hℓ.abs_sub_le
  have hcov := empiricalRademacherComplexity_supBoundedGtpClass_le_covering_lp hm hHalf hp
    hB hBtilde hSub (sampleInputs S)
  exact (mul_le_mul_of_nonneg_left (htal.trans (mul_le_mul_of_nonneg_left hcov hL))
    zero_le_two).trans_eq (by ring)

/-- High-probability generalization bound via covering numbers for $\mathcal{F}_\Omega^B \subseteq
\mathcal{H}_\Omega^{\tilde{B}}$ ($B > 0$, $\tilde{B} > 0$) under a $[0, c]$-valued $L$-Lipschitz
loss. -/
theorem covering_generalization_bound_gtp {d m : ℕ} (hm : 0 < m)
    {Ω Ωpos : Finset (Fin d → ℝ)} (hHalf : IsHalfSpectrum Ω Ωpos)
    {B Btilde : ℝ} (hB : 0 < B) (hBtilde : 0 < Btilde)
    (hSub : supBoundedGtpClass Ω B ⊆ l2BoundedGtpClass Ωpos Btilde)
    {ℓ : ℝ → ℝ → ℝ} {c L : ℝ} (hℓ : IsBoundedLipschitzLoss ℓ c L)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {S : Fin m → InputDomain d × ℝ | ∀ f ∈ supBoundedGtpClass Ω B,
        generalizationGap P S ℓ f ≤
          (24 * L * B / √(m : ℝ)) *
            √((Ω.card : ℝ) * (Real.log (6 * Btilde * √(Ω.card : ℝ) / B) + 1)) +
          3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  have h := covering_generalization_bound_gtp_lp hm hHalf (p := 2) (by norm_num) hB hBtilde
    (by simpa using hSub) hℓ hδ₀ hδ₁ P
  rwa [ENNReal.toReal_ofNat, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow] at h

/-- Log-expanded high-probability covering-number generalization bound for $B \ge 1$ separating
$\log(6 \tilde{B})$ and $\frac{1}{2}\log |\Omega|$. -/
theorem covering_generalization_bound_gtp_of_one_le {d m : ℕ} (hm : 0 < m)
    {Ω Ωpos : Finset (Fin d → ℝ)} (hHalf : IsHalfSpectrum Ω Ωpos)
    {B Btilde : ℝ} (hB : 1 ≤ B) (hBtilde : 0 < Btilde)
    (hSub : supBoundedGtpClass Ω B ⊆ l2BoundedGtpClass Ωpos Btilde)
    {ℓ : ℝ → ℝ → ℝ} {c L : ℝ} (hℓ : IsBoundedLipschitzLoss ℓ c L)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {S : Fin m → InputDomain d × ℝ | ∀ f ∈ supBoundedGtpClass Ω B,
        generalizationGap P S ℓ f ≤
          (24 * L * B / √(m : ℝ)) *
            √((Ω.card : ℝ) *
              (Real.log (6 * Btilde) + (1 / 2) * Real.log (Ω.card : ℝ) + 1)) +
          3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  obtain ⟨_, hL, _⟩ := lipschitz_nonneg_params hℓ
  have hB_pos : 0 < B := zero_lt_one.trans_le hB
  have hcard_pos : 0 < (Ω.card : ℝ) := Nat.cast_pos.mpr hHalf.isSymmetricSpectrum.card_pos
  have hlog_le : Real.log (6 * Btilde * √(Ω.card : ℝ) / B) ≤
      Real.log (6 * Btilde) + (1 / 2) * Real.log (Ω.card : ℝ) :=
    (Real.log_le_log (by positivity) (div_le_self (by positivity) hB)).trans_eq <| by
      rw [Real.log_mul (by positivity) (by positivity), Real.sqrt_eq_rpow, Real.log_rpow hcard_pos]
  refine (covering_generalization_bound_gtp hm hHalf hB_pos hBtilde hSub hℓ hδ₀ hδ₁ P).trans
    (MeasureTheory.measureReal_mono fun S hS f hf ↦ (hS f hf).trans ?_)
  gcongr

/-- Sample-complexity bound via covering numbers: any sample size $m \ge 1$ above the explicit
quadratic threshold guarantees $R(f) - \hat{R}_S(f) \le \varepsilon$ uniformly over
$\mathcal{F}_\Omega^B$ with probability at least $1 - \delta$. -/
theorem covering_sample_complexity_gtp {d m : ℕ} (hm_pos : 0 < m)
    {Ω Ωpos : Finset (Fin d → ℝ)} (hHalf : IsHalfSpectrum Ω Ωpos)
    {B Btilde : ℝ} (hB : 0 < B) (hBtilde : 0 < Btilde)
    (hSub : supBoundedGtpClass Ω B ⊆ l2BoundedGtpClass Ωpos Btilde)
    {ℓ : ℝ → ℝ → ℝ} {c L : ℝ} (hℓ : IsBoundedLipschitzLoss ℓ c L)
    {ε δ : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hm : (1152 * B ^ 2 * L ^ 2 * (Ω.card : ℝ) *
        (Real.log (6 * Btilde * √(Ω.card : ℝ) / B) + 1) +
        9 * c ^ 2 * Real.log (2 / δ)) / ε ^ 2 ≤ (m : ℝ))
    (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {S : Fin m → InputDomain d × ℝ | ∀ f ∈ supBoundedGtpClass Ω B,
        generalizationGap P S ℓ f ≤ ε} := by
  obtain ⟨hc, hL, _⟩ := lipschitz_nonneg_params hℓ
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hsqrt_pos : 0 < √(Ω.card : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr hHalf.isSymmetricSpectrum.card_pos)
  have hBS := le_mul_sqrt_card_of_supBoundedGtpClass_subset hHalf hB.le hSub
  have h6 : 1 ≤ 6 * Btilde * √(Ω.card : ℝ) / B :=
    (one_le_div hB).mpr (hBS.trans (by nlinarith))
  have hlog_B_nn : 0 ≤ Real.log (6 * Btilde * √(Ω.card : ℝ) / B) + 1 :=
    by linarith [Real.log_nonneg h6]
  have hlog_δ_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ₀).mpr (by linarith))
  let A₁ : ℝ := 24 * L * B * √((Ω.card : ℝ) * (Real.log (6 * Btilde * √(Ω.card : ℝ) / B) + 1))
  let A₂ : ℝ := 3 * c * √(Real.log (2 / δ) / 2)
  have hA₁_nn : 0 ≤ A₁ := by dsimp [A₁]; positivity
  have hA₂_nn : 0 ≤ A₂ := by dsimp [A₂]; positivity
  have hA₁_sq : A₁ ^ 2 = (24 * L * B) ^ 2 *
      ((Ω.card : ℝ) * (Real.log (6 * Btilde * √(Ω.card : ℝ) / B) + 1)) := by
    dsimp [A₁]; rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hlog_B_nn)]
  have hA₂_sq : A₂ ^ 2 = (3 * c) ^ 2 * (Real.log (2 / δ) / 2) := by
    dsimp [A₂]; rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_δ_nn zero_le_two)]
  have h2A : 2 * A₁ ^ 2 + 2 * A₂ ^ 2 =
      1152 * B ^ 2 * L ^ 2 * (Ω.card : ℝ) * (Real.log (6 * Btilde * √(Ω.card : ℝ) / B) + 1) +
        9 * c ^ 2 * Real.log (2 / δ) := by
    rw [hA₁_sq, hA₂_sq]; ring
  have hle_m : (A₁ + A₂) ^ 2 ≤ (√(m : ℝ) * ε) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hm_real.le]
    exact (by nlinarith [sq_nonneg (A₁ - A₂)] : (A₁ + A₂) ^ 2 ≤ 2 * A₁ ^ 2 + 2 * A₂ ^ 2).trans
      (h2A ▸ (div_le_iff₀ (sq_pos_of_pos hε)).mp hm)
  have hsum_le : A₁ + A₂ ≤ √(m : ℝ) * ε :=
    (Real.sqrt_sq (add_nonneg hA₁_nn hA₂_nn)).symm.trans_le
      ((Real.sqrt_le_sqrt hle_m).trans_eq (Real.sqrt_sq (by positivity)))
  have hrhs_eq : (24 * L * B / √(m : ℝ)) *
        √((Ω.card : ℝ) * (Real.log (6 * Btilde * √(Ω.card : ℝ) / B) + 1)) +
      3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ))) = (A₁ + A₂) / √(m : ℝ) := by
    dsimp [A₁, A₂]
    rw [show Real.log (2 / δ) / (2 * (m : ℝ)) = (Real.log (2 / δ) / 2) / (m : ℝ) by ring,
      Real.sqrt_div (div_nonneg hlog_δ_nn zero_le_two)]; ring
  have hbound_le : (A₁ + A₂) / √(m : ℝ) ≤ ε :=
    (div_le_iff₀ (Real.sqrt_pos.mpr hm_real)).mpr (by linarith)
  refine (covering_generalization_bound_gtp hm_pos hHalf hB hBtilde hSub hℓ hδ₀ hδ₁ P).trans
    (MeasureTheory.measureReal_mono fun S hS f hf ↦ (hS f hf).trans (hrhs_eq.trans_le hbound_le))

/-- Log-expanded sample-complexity bound via covering numbers when $B \ge 1$. -/
theorem covering_sample_complexity_gtp_of_one_le {d m : ℕ} (hm_pos : 0 < m)
    {Ω Ωpos : Finset (Fin d → ℝ)} (hHalf : IsHalfSpectrum Ω Ωpos)
    {B Btilde : ℝ} (hB : 1 ≤ B) (hBtilde : 0 < Btilde)
    (hSub : supBoundedGtpClass Ω B ⊆ l2BoundedGtpClass Ωpos Btilde)
    {ℓ : ℝ → ℝ → ℝ} {c L : ℝ} (hℓ : IsBoundedLipschitzLoss ℓ c L)
    {ε δ : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hm : (1152 * B ^ 2 * L ^ 2 * (Ω.card : ℝ) *
        (Real.log (6 * Btilde) + (1 / 2) * Real.log (Ω.card : ℝ) + 1) +
        9 * c ^ 2 * Real.log (2 / δ)) / ε ^ 2 ≤ (m : ℝ))
    (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {S : Fin m → InputDomain d × ℝ | ∀ f ∈ supBoundedGtpClass Ω B,
        generalizationGap P S ℓ f ≤ ε} := by
  have hB_pos : 0 < B := zero_lt_one.trans_le hB
  have hcard_pos : 0 < (Ω.card : ℝ) := Nat.cast_pos.mpr hHalf.isSymmetricSpectrum.card_pos
  have hlog_le : Real.log (6 * Btilde * √(Ω.card : ℝ) / B) ≤
      Real.log (6 * Btilde) + (1 / 2) * Real.log (Ω.card : ℝ) :=
    (Real.log_le_log (by positivity) (div_le_self (by positivity) hB)).trans_eq <| by
      rw [Real.log_mul (by positivity) (by positivity), Real.sqrt_eq_rpow, Real.log_rpow hcard_pos]
  refine covering_sample_complexity_gtp hm_pos hHalf hB_pos hBtilde hSub hℓ hε hδ₀ hδ₁ ?_ P
  refine (div_le_div_of_nonneg_right ?_ (sq_nonneg ε)).trans hm; gcongr

/-! ### 4. $\ell^p$-Norm Metric Entropy, Hölder-Continuous Losses, and Non-Vacuity Witness -/

/-- Base-$2$ metric entropy bound for the $\ell^p$-bounded GTP class
$\mathcal{H}_\Omega^{\tilde{B}, p}$ ($1 \le p \le \infty$) at all scales
$0 < \varepsilon \le 3 \tilde{B} |\Omega|^{1 - 1 / p}$. -/
theorem metricEntropy_lpBoundedGtpClass_le {d : ℕ} {Ω Ωpos : Finset (Fin d → ℝ)}
    (hHalf : IsHalfSpectrum Ω Ωpos) {p : ℝ≥0∞} (hp : 1 ≤ p) {Btilde : ℝ} (hBtilde : 0 < Btilde)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 3 * Btilde * (Ω.card : ℝ) ^ (1 - 1 / p.toReal)) :
    metricEntropy (Real.toNNReal ε)
        (toBoundedContinuousSet (lpBoundedGtpClass Ωpos Btilde p)) ≤
      (Ω.card : ℝ) * (Real.logb 2 (3 * Btilde) + (1 - 1 / p.toReal) * Real.logb 2 (Ω.card : ℝ) +
        Real.logb 2 (1 / ε)) := by
  have hcard_pos : 0 < (Ω.card : ℝ) := Nat.cast_pos.mpr hHalf.isSymmetricSpectrum.card_pos
  have hS_pos : 0 < (Ω.card : ℝ) ^ (1 - 1 / p.toReal) := Real.rpow_pos_of_pos hcard_pos _
  have hpow_ge : 1 ≤ (3 * Btilde * (Ω.card : ℝ) ^ (1 - 1 / p.toReal) / ε) ^ Ω.card :=
    one_le_pow₀ ((one_le_div hε_pos).mpr hε_le)
  refine (metricEntropy_le_logb_of_le hpow_ge
    (coveringNumber_lpBoundedGtpClass_le hHalf hp hBtilde hε_pos hε_le).2).trans_eq ?_
  rw [Real.logb_pow, show 3 * Btilde * (Ω.card : ℝ) ^ (1 - 1 / p.toReal) / ε =
      (3 * Btilde) * (Ω.card : ℝ) ^ (1 - 1 / p.toReal) * (1 / ε) by ring,
    Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos hcard_pos]

/-- Empirical $2\alpha$-Hölder semi-distance
$\bigl(\frac{1}{m} \sum_{i=1}^m |f_1(x_i) - f_2(x_i)|^{2\alpha}\bigr)^{1/2}$ on unlabeled sample
inputs $x = (x_1, \dots, x_m)$. -/
noncomputable def empiricalHolderSemiDist {𝒳 : Type*} {m : ℕ} (x : Fin m → 𝒳) (α : ℝ)
    (f₁ f₂ : 𝒳 → ℝ) : ℝ :=
  √((m : ℝ)⁻¹ * ∑ i : Fin m, |f₁ (x i) - f₂ (x i)| ^ (2 * α))
/-- Unapplied definitional expansion of `empiricalHolderSemiDist`. -/
theorem empiricalHolderSemiDist_def {𝒳 : Type*} {m : ℕ} (x : Fin m → 𝒳) (α : ℝ) :
    empiricalHolderSemiDist x α =
      fun f₁ f₂ ↦ √((m : ℝ)⁻¹ * ∑ i : Fin m, |f₁ (x i) - f₂ (x i)| ^ (2 * α)) := by rfl
/-- Evaluation of `empiricalHolderSemiDist`. -/
@[simp] theorem empiricalHolderSemiDist_apply {𝒳 : Type*} {m : ℕ} (x : Fin m → 𝒳) (α : ℝ)
    (f₁ f₂ : 𝒳 → ℝ) :
    empiricalHolderSemiDist x α f₁ f₂ =
      √((m : ℝ)⁻¹ * ∑ i : Fin m, |f₁ (x i) - f₂ (x i)| ^ (2 * α)) := by rfl

/-- Empirical-$L^2$ distance between loss-composed hypotheses bounded by $A$ times
`empiricalHolderSemiDist` under an $\alpha$-Hölder loss. -/
theorem empiricalL2Dist_loss_le_holder {𝒳 : Type*} {m : ℕ} (S : Fin m → 𝒳 × ℝ)
    {ℓ : ℝ → ℝ → ℝ} {c A α : ℝ} (hℓ : IsBoundedHolderLoss ℓ c A α) (f₁ f₂ : 𝒳 → ℝ) :
    ProbabilityTheory.empiricalL2Dist S
        (fun z ↦ ℓ z.2 (f₁ z.1)) (fun z ↦ ℓ z.2 (f₂ z.1)) ≤
      A * empiricalHolderSemiDist (sampleInputs S) α f₁ f₂ := by
  have hA : 0 ≤ A := by
    have h := hℓ.abs_sub_le 0 1 0; have : 0 ≤ |ℓ 0 1 - ℓ 0 0| := abs_nonneg _
    rw [sub_zero, abs_one, Real.one_rpow, mul_one] at h; linarith
  rw [ProbabilityTheory.empiricalL2Dist_def, ProbabilityTheory.empiricalExpectation_def,
    Fintype.card_fin, empiricalHolderSemiDist_apply, ← Real.sqrt_sq hA,
    ← Real.sqrt_mul (sq_nonneg A)]
  refine Real.sqrt_le_sqrt ?_; rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg m : (0 : ℝ) ≤ m))
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi := hℓ.abs_sub_le (S i).2 (f₁ (S i).1) (f₂ (S i).1)
  calc (ℓ (S i).2 (f₁ (S i).1) - ℓ (S i).2 (f₂ (S i).1)) ^ 2
      ≤ (A * |f₁ (S i).1 - f₂ (S i).1| ^ α) ^ 2 :=
        (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hi 2)
    _ = A ^ 2 * |f₁ (sampleInputs S i) - f₂ (sampleInputs S i)| ^ (2 * α) := by
        rw [mul_pow, ← Real.rpow_natCast (|f₁ (S i).1 - f₂ (S i).1| ^ α) 2,
          ← Real.rpow_mul (abs_nonneg _)]; simp [mul_comm]

/-- Uniform-norm comparison `empiricalHolderSemiDist x α g₁ g₂ ≤ ‖g₁ - g₂‖ ^ α` for bounded
continuous functions when $\alpha \ge 0$. -/
theorem empiricalHolderSemiDist_le_norm_rpow {d m : ℕ} (x : Fin m → InputDomain d)
    {α : ℝ} (hα : 0 ≤ α) (g₁ g₂ : InputDomain d →ᵇ ℝ) :
    empiricalHolderSemiDist x α g₁ g₂ ≤ ‖g₁ - g₂‖ ^ α := by
  rw [empiricalHolderSemiDist_apply]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Real.rpow_nonneg (norm_nonneg _)]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine Real.sqrt_le_iff.mpr ⟨Real.rpow_nonneg (norm_nonneg _) _, ?_⟩
  rw [← Real.rpow_natCast (‖g₁ - g₂‖ ^ α) 2, ← Real.rpow_mul (norm_nonneg _),
    show α * (2 : ℕ) = 2 * α by push_cast; ring]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg _)
    (by simpa [Real.norm_eq_abs] using
      BoundedContinuousFunction.norm_coe_le_norm (g₁ - g₂) (x i)) (by positivity))
    (inv_nonneg.mpr hm_pos.le)).trans_eq (by simp [hm_pos.ne'])

/-- Empirical-$L^2$ covering number of `lossClass ℓ (supBoundedGtpClass Ω B)` at scale $\beta$
bounded by the supremum-norm covering number of `supBoundedGtpClass Ω B` at scale
$(\beta / A)^{1 / \alpha}$. -/
theorem coveringNumber_lossClass_supBoundedGtpClass_le_holder {d m : ℕ}
    {Ω Ωpos : Finset (Fin d → ℝ)} (hHalf : IsHalfSpectrum Ω Ωpos) (B : ℝ)
    (S : Fin m → InputDomain d × ℝ) {ℓ : ℝ → ℝ → ℝ} {c A α : ℝ} (hA : 0 < A) (hα : 0 < α)
    (hℓ : IsBoundedHolderLoss ℓ c A α) {β : ℝ} (hβ : 0 ≤ β) :
    Metric.coveringNumber (Real.toNNReal β)
        (ProbabilityTheory.toEmpiricalL2 S '' lossClass ℓ (supBoundedGtpClass Ω B)) ≤
      Metric.coveringNumber (Real.toNNReal ((β / A) ^ (1 / α)))
        (toBoundedContinuousSet (supBoundedGtpClass Ω B)) := by
  let Φ : (InputDomain d →ᵇ ℝ) → ProbabilityTheory.EmpiricalL2 S :=
    fun g ↦ ProbabilityTheory.toEmpiricalL2 S (fun z ↦ ℓ z.2 (g z.1))
  have himg : Φ '' toBoundedContinuousSet (supBoundedGtpClass Ω B) =
      ProbabilityTheory.toEmpiricalL2 S '' lossClass ℓ (supBoundedGtpClass Ω B) := by
    rw [lossClass_def]
    conv_rhs => rw [← supBoundedGtpClass_eq_coe_toBoundedContinuousSet hHalf B]
    rw [Set.image_image, Set.image_image]
  rw [← himg]
  refine coveringNumber_image_le_of_dist fun g₁ _ g₂ _ hdist ↦ ?_
  rw [Real.coe_toNNReal β hβ, ProbabilityTheory.dist_toEmpiricalL2]
  rw [Real.coe_toNNReal _ (Real.rpow_nonneg (div_nonneg hβ hA.le) _), dist_eq_norm] at hdist
  calc ProbabilityTheory.empiricalL2Dist S
          (fun z ↦ ℓ z.2 (g₁ z.1)) (fun z ↦ ℓ z.2 (g₂ z.1))
      ≤ A * empiricalHolderSemiDist (sampleInputs S) α g₁ g₂ :=
        empiricalL2Dist_loss_le_holder S hℓ g₁ g₂
    _ ≤ A * (((β / A) ^ (1 / α)) ^ α) := mul_le_mul_of_nonneg_left
        ((empiricalHolderSemiDist_le_norm_rpow (sampleInputs S) hα.le g₁ g₂).trans
          (Real.rpow_le_rpow (norm_nonneg _) hdist hα.le)) hA.le
    _ = β := by
        rw [← Real.rpow_mul (div_nonneg hβ hA.le), one_div_mul_cancel hα.ne', Real.rpow_one,
          mul_div_cancel₀ β hA.ne']

private lemma empRad_lossClass_holder_of_radius {d m : ℕ} (hm : 0 < m)
    {Ω Ωpos : Finset (Fin d → ℝ)} (hHalf : IsHalfSpectrum Ω Ωpos)
    {B Btilde : ℝ} (hB : 0 < B) (hBtilde : 0 < Btilde)
    (hSub : supBoundedGtpClass Ω B ⊆ l2BoundedGtpClass Ωpos Btilde)
    {ℓ : ℝ → ℝ → ℝ} {c A α : ℝ} (hA : 0 < A) (hα₀ : 0 < α)
    (hℓ : IsBoundedHolderLoss ℓ c A α) (S : Fin m → InputDomain d × ℝ)
    {γ₀ : ℝ} (hγ₀_pos : 0 < γ₀) (hγ₀_le : γ₀ ≤ A * B ^ α)
    (hrad_sh : ∀ f ∈ supBoundedGtpClass Ω B,
      ProbabilityTheory.empiricalL2Dist S (fun z ↦ ℓ z.2 (f z.1) - ℓ z.2 0) 0 ≤ γ₀) :
    ProbabilityTheory.empiricalRademacherComplexity
        (lossClass ℓ (supBoundedGtpClass Ω B)) S ≤
      (12 * γ₀ / √(m : ℝ)) *
        √(((Ω.card : ℝ) / α) *
          (Real.log (A * (6 * Btilde * √(Ω.card : ℝ)) ^ α / γ₀) + 1)) := by
  let g₀ : InputDomain d × ℝ → ℝ := fun z ↦ -ℓ z.2 0
  let 𝒢 := lossClass ℓ (supBoundedGtpClass Ω B)
  let 𝒢' := (· + g₀) '' 𝒢
  have h𝒢_bdd : ∃ C, ∀ g ∈ 𝒢, ∀ i : Fin m, |g (S i)| ≤ C :=
    ⟨c, fun g hg i ↦ by
      obtain ⟨f, _, rfl⟩ := mem_lossClass_iff.mp hg; dsimp only
      exact abs_le.mpr ⟨by linarith [hℓ.nonneg (S i).2 (f (S i).1), hℓ.nonneg 0 0, hℓ.le_bound 0 0],
        hℓ.le_bound (S i).2 (f (S i).1)⟩⟩
  rw [← ProbabilityTheory.empiricalRademacherComplexity_translate h𝒢_bdd g₀]
  have hne' : 𝒢'.Nonempty :=
    Set.Nonempty.image _ ⟨_, lossFunction_mem_lossClass ℓ (zero_mem_supBoundedGtpClass Ω hB.le)⟩
  have hrad' : ∀ h ∈ 𝒢', ProbabilityTheory.empiricalL2Dist S h 0 ≤ γ₀ := by
    rintro _ ⟨g, hg, rfl⟩; obtain ⟨f, hf, rfl⟩ := mem_lossClass_iff.mp hg
    have hEq : (fun z ↦ ℓ z.2 (f z.1)) + g₀ = fun z ↦ ℓ z.2 (f z.1) - ℓ z.2 0 := by
      ext z; simp [g₀, sub_eq_add_neg]
    dsimp only; rw [hEq]; exact hrad_sh f hf
  let u₀ := ProbabilityTheory.toEmpiricalL2 S g₀
  have hiso : Isometry (fun u : ProbabilityTheory.EmpiricalL2 S ↦ u + u₀) :=
    Isometry.of_dist_eq fun u v ↦ by
      obtain ⟨f₁, rfl⟩ := (ProbabilityTheory.toEmpiricalL2 S).surjective u
      obtain ⟨f₂, rfl⟩ := (ProbabilityTheory.toEmpiricalL2 S).surjective v
      rw [← ProbabilityTheory.toEmpiricalL2_add, ← ProbabilityTheory.toEmpiricalL2_add,
        ProbabilityTheory.dist_toEmpiricalL2, ProbabilityTheory.dist_toEmpiricalL2,
        ProbabilityTheory.empiricalL2Dist_translate]
  have hcov_eq : ∀ r : ℝ≥0, Metric.coveringNumber r (ProbabilityTheory.toEmpiricalL2 S '' 𝒢') =
      Metric.coveringNumber r (ProbabilityTheory.toEmpiricalL2 S '' 𝒢) := fun r ↦ by
    have himg : ProbabilityTheory.toEmpiricalL2 S '' 𝒢' =
        (fun u ↦ u + u₀) '' (ProbabilityTheory.toEmpiricalL2 S '' 𝒢) := by
      ext v; simp only [𝒢', Set.mem_image, u₀]
      exact ⟨by rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩; exact ⟨_, ⟨g, hg, rfl⟩,
          (ProbabilityTheory.toEmpiricalL2_add S g g₀).symm⟩,
        by rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩; exact ⟨_, ⟨g, hg, rfl⟩,
          ProbabilityTheory.toEmpiricalL2_add S g g₀⟩⟩
    rw [himg]; exact hiso.coveringNumber_image' (add_left_injective u₀).injOn
  let M : ℝ := 6 * Btilde * √(Ω.card : ℝ)
  let Γ : ℝ := A * M ^ α
  have hcard_pos : 0 < (Ω.card : ℝ) := Nat.cast_pos.mpr hHalf.isSymmetricSpectrum.card_pos
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hMα_pos : 0 < M ^ α := Real.rpow_pos_of_pos hM_pos α
  have hΓ_pos : 0 < Γ := mul_pos hA hMα_pos
  have hBM : B ≤ M := (le_mul_sqrt_card_of_supBoundedGtpClass_subset hHalf hB.le hSub).trans
    (by dsimp [M]; linarith [mul_pos hBtilde (Real.sqrt_pos.mpr hcard_pos)])
  have hγΓ : γ₀ ≤ Γ := hγ₀_le.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hB.le hBM hα₀.le) hA.le)
  let N : ℝ → ℝ := fun β ↦ (Γ / β) ^ ((Ω.card : ℝ) / α)
  have hdiv_nn : 0 ≤ (Ω.card : ℝ) / α := div_nonneg (Nat.cast_nonneg _) hα₀.le
  have h1α_nn : 0 ≤ 1 / α := one_div_nonneg.mpr hα₀.le
  have hN_anti : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < γ₀ → N b ≤ N a := fun a b ha hab _ ↦
    Real.rpow_le_rpow (div_nonneg hΓ_pos.le (ha.trans_le hab).le)
      (div_le_div_of_nonneg_left hΓ_pos.le ha hab) hdiv_nn
  have hN_ge : ∀ β ∈ Set.Ioo 0 γ₀, 1 ≤ N β := fun β hβ ↦
    Real.one_le_rpow ((one_le_div hβ.1).mpr (hβ.2.le.trans hγΓ)) hdiv_nn
  have hN_cov : ∀ β ∈ Set.Ioo 0 γ₀, ((Metric.coveringNumber (Real.toNNReal β)
      (ProbabilityTheory.toEmpiricalL2 S '' 𝒢')).toNat : ℝ) ≤ N β := by
    intro β hβ; rw [hcov_eq]
    have hrad_pos : 0 < (β / A) ^ (1 / α) := Real.rpow_pos_of_pos (div_pos hβ.1 hA) _
    have hrad_le : (β / A) ^ (1 / α) ≤ M := by
      have hβA : β / A ≤ M ^ α := (div_le_iff₀ hA).mpr (by dsimp [Γ] at hγΓ; linarith [hβ.2])
      exact (Real.rpow_le_rpow (div_nonneg hβ.1.le hA.le) hβA h1α_nn).trans_eq
        (by rw [← Real.rpow_mul hM_pos.le, mul_one_div_cancel hα₀.ne', Real.rpow_one])
    have h1 := coveringNumber_lossClass_supBoundedGtpClass_le_holder hHalf B S hA hα₀ hℓ hβ.1.le
    obtain ⟨hlt, h2⟩ := coveringNumber_supBoundedGtpClass_le hHalf hBtilde hSub hrad_pos hrad_le
    refine ((Nat.cast_le.mpr (ENat.toNat_le_toNat h1 hlt.ne)).trans h2).trans_eq ?_
    dsimp [N, Γ]
    have hbase : M / (β / A) ^ (1 / α) = (A * M ^ α / β) ^ (1 / α) := by
      rw [Real.div_rpow hΓ_pos.le hβ.1.le, Real.mul_rpow hA.le hMα_pos.le,
        ← Real.rpow_mul hM_pos.le, mul_one_div_cancel hα₀.ne', Real.rpow_one,
        Real.div_rpow hβ.1.le hA.le, div_div_eq_mul_div, mul_comm M]
    rw [hbase, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hΓ_pos.le hβ.1.le),
      one_div_mul_eq_div]
  have hfun_on : ∀ β ∈ Set.Ioc 0 γ₀,
      √(Real.log (N β)) = √((Ω.card : ℝ) / α) * √(Real.log (Γ / β)) := fun β hβ ↦ by
    dsimp [N]; rw [Real.log_rpow (div_pos hΓ_pos hβ.1), Real.sqrt_mul hdiv_nn]
  obtain ⟨hint₀, hval₀⟩ := integral_sqrt_log_div_le hγ₀_pos hγΓ
  have hint : IntervalIntegrable (fun β ↦ √(Real.log (N β))) volume 0 γ₀ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hγ₀_pos.le]
    exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le hγ₀_pos.le).mp
      (hint₀.const_mul _)).congr_fun (fun β hβ ↦ (hfun_on β hβ).symm) measurableSet_Ioc)
  have hdud := empiricalRademacherComplexity_le_dudley_zero hm S hne' hγ₀_pos hrad'
    hN_anti hN_ge hN_cov hint
  have hint_eq : (∫ β in (0 : ℝ)..γ₀, √(Real.log (N β))) =
      √((Ω.card : ℝ) / α) * ∫ β in (0 : ℝ)..γ₀, √(Real.log (Γ / β)) := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hγ₀_pos.le,
      intervalIntegral.integral_of_le hγ₀_pos.le]
    exact setIntegral_congr_fun measurableSet_Ioc hfun_on
  rw [hint_eq] at hdud
  calc ProbabilityTheory.empiricalRademacherComplexity 𝒢' S
      ≤ (12 / √(m : ℝ)) * (√((Ω.card : ℝ) / α) * ∫ β in (0 : ℝ)..γ₀, √(Real.log (Γ / β))) := hdud
    _ ≤ (12 / √(m : ℝ)) * (√((Ω.card : ℝ) / α) * (γ₀ * √(Real.log (Γ / γ₀) + 1))) := by gcongr
    _ = (12 * γ₀ / √(m : ℝ)) * √(((Ω.card : ℝ) / α) * (Real.log (Γ / γ₀) + 1)) := by
        rw [Real.sqrt_mul hdiv_nn]; ring

/-- Empirical Rademacher complexity bound for `lossClass ℓ (supBoundedGtpClass Ω B)` under an
$\alpha$-Hölder loss ($\alpha > 0$, constant $A > 0$) with scale $\gamma_0 = A B^\alpha$. -/
theorem empiricalRademacherComplexity_lossClass_holder_le {d m : ℕ} (hm : 0 < m)
    {Ω Ωpos : Finset (Fin d → ℝ)} (hHalf : IsHalfSpectrum Ω Ωpos)
    {B Btilde : ℝ} (hB : 0 < B) (hBtilde : 0 < Btilde)
    (hSub : supBoundedGtpClass Ω B ⊆ l2BoundedGtpClass Ωpos Btilde)
    {ℓ : ℝ → ℝ → ℝ} {c A α : ℝ} (hA : 0 < A) (hα₀ : 0 < α)
    (hℓ : IsBoundedHolderLoss ℓ c A α) (S : Fin m → InputDomain d × ℝ) :
    ProbabilityTheory.empiricalRademacherComplexity
        (lossClass ℓ (supBoundedGtpClass Ω B)) S ≤
      (12 * A * B ^ α / √(m : ℝ)) *
        √((Ω.card : ℝ) * (Real.log (6 * Btilde * √(Ω.card : ℝ) / B) + 1 / α)) := by
  have hBα_pos : 0 < B ^ α := Real.rpow_pos_of_pos hB α
  have hrad_sh : ∀ f ∈ supBoundedGtpClass Ω B,
      ProbabilityTheory.empiricalL2Dist S (fun z ↦ ℓ z.2 (f z.1) - ℓ z.2 0) 0 ≤ A * B ^ α :=
    fun f hf ↦ empiricalL2Dist_le_of_forall S (mul_nonneg hA.le hBα_pos.le) fun i ↦ by
      rw [Pi.zero_apply, sub_zero]
      exact (hℓ.abs_sub_le _ _ _).trans <| mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _)
          (by simpa only [sub_zero] using (mem_supBoundedGtpClass_iff.mp hf).1 (S i).1) hα₀.le)
        hA.le
  refine (empRad_lossClass_holder_of_radius hm hHalf hB hBtilde hSub hA hα₀ hℓ S
    (mul_pos hA hBα_pos) le_rfl hrad_sh).trans_eq ?_
  have hcard_pos : 0 < (Ω.card : ℝ) := Nat.cast_pos.mpr hHalf.isSymmetricSpectrum.card_pos
  have hratio : A * (6 * Btilde * √(Ω.card : ℝ)) ^ α / (A * B ^ α) =
      (6 * Btilde * √(Ω.card : ℝ) / B) ^ α := by
    rw [mul_div_mul_left _ _ hA.ne', ← Real.div_rpow (by positivity) hB.le]
  rw [hratio, Real.log_rpow (by positivity),
    show 12 * (A * B ^ α) / √(m : ℝ) = 12 * A * B ^ α / √(m : ℝ) by ring]
  congr 1; congr 1; have : α ≠ 0 := hα₀.ne'; field_simp

/-- Truncated-scale empirical Rademacher complexity bound for `lossClass ℓ (supBoundedGtpClass Ω B)`
at $\tilde{\gamma}_0 = \min(c, A B^\alpha)$ ($c > 0$), exhibiting the $\sqrt{\log(A) / \alpha}$
scaling when $c < A B^\alpha$. -/
theorem empiricalRademacherComplexity_lossClass_holder_le_min {d m : ℕ} (hm : 0 < m)
    {Ω Ωpos : Finset (Fin d → ℝ)} (hHalf : IsHalfSpectrum Ω Ωpos)
    {B Btilde : ℝ} (hB : 0 < B) (hBtilde : 0 < Btilde)
    (hSub : supBoundedGtpClass Ω B ⊆ l2BoundedGtpClass Ωpos Btilde)
    {ℓ : ℝ → ℝ → ℝ} {c A α : ℝ} (hc : 0 < c) (hA : 0 < A) (hα₀ : 0 < α)
    (hℓ : IsBoundedHolderLoss ℓ c A α) (S : Fin m → InputDomain d × ℝ) :
    ProbabilityTheory.empiricalRademacherComplexity
        (lossClass ℓ (supBoundedGtpClass Ω B)) S ≤
      (12 * min c (A * B ^ α) / √(m : ℝ)) *
        √(((Ω.card : ℝ) / α) *
          (Real.log (A * (6 * Btilde * √(Ω.card : ℝ)) ^ α / min c (A * B ^ α)) + 1)) := by
  have hγ₀_pos : 0 < min c (A * B ^ α) := lt_min hc (mul_pos hA (Real.rpow_pos_of_pos hB α))
  refine empRad_lossClass_holder_of_radius hm hHalf hB hBtilde hSub hA hα₀ hℓ S
    hγ₀_pos (min_le_right _ _) fun f hf ↦ empiricalL2Dist_le_of_forall S hγ₀_pos.le fun i ↦ ?_
  rw [Pi.zero_apply, sub_zero]
  refine le_min
    (abs_le.mpr ⟨by linarith [hℓ.nonneg (S i).2 (f (S i).1), hℓ.le_bound (S i).2 0],
      by linarith [hℓ.le_bound (S i).2 (f (S i).1), hℓ.nonneg (S i).2 0]⟩) ?_
  exact (hℓ.abs_sub_le _ _ _).trans <| mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _)
      (by simpa only [sub_zero] using (mem_supBoundedGtpClass_iff.mp hf).1 (S i).1) hα₀.le) hA.le

/-- High-probability generalization bound for $\mathcal{F}_\Omega^B \subseteq
\mathcal{H}_\Omega^{\tilde{B}}$ under a $[0, c]$-valued $\alpha$-Hölder continuous loss
($\alpha > 0$, constant $A > 0$). -/
theorem holder_covering_generalization_bound_gtp {d m : ℕ} (hm : 0 < m)
    {Ω Ωpos : Finset (Fin d → ℝ)} (hHalf : IsHalfSpectrum Ω Ωpos)
    {B Btilde : ℝ} (hB : 0 < B) (hBtilde : 0 < Btilde)
    (hSub : supBoundedGtpClass Ω B ⊆ l2BoundedGtpClass Ωpos Btilde)
    {ℓ : ℝ → ℝ → ℝ} {c A α : ℝ} (hA : 0 < A) (hα₀ : 0 < α)
    (hℓ : IsBoundedHolderLoss ℓ c A α) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {S : Fin m → InputDomain d × ℝ | ∀ f ∈ supBoundedGtpClass Ω B,
        generalizationGap P S ℓ f ≤
          (24 * A * B ^ α / √(m : ℝ)) *
            √((Ω.card : ℝ) * (Real.log (6 * Btilde * √(Ω.card : ℝ) / B) + 1 / α)) +
          3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  have hc : 0 ≤ c := (hℓ.nonneg 0 0).trans (hℓ.le_bound 0 0)
  have hcont : ∀ y : ℝ, Continuous (ℓ y) := fun y ↦ by
    rw [continuous_iff_continuousAt]; intro z₀; rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨(ε / A) ^ (1 / α), Real.rpow_pos_of_pos (div_pos hε hA) _, fun z hz ↦ ?_⟩
    rw [Real.dist_eq] at hz ⊢
    calc |ℓ y z - ℓ y z₀| ≤ A * |z - z₀| ^ α := hℓ.abs_sub_le y z z₀
      _ < A * (((ε / A) ^ (1 / α)) ^ α) :=
          mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (abs_nonneg _) hz hα₀) hA
      _ = ε := by
          rw [← Real.rpow_mul (div_nonneg hε.le hA.le), one_div_mul_cancel hα₀.ne',
            Real.rpow_one, mul_div_cancel₀ ε hA.ne']
  refine pac_gtp_of_empRad_le hm hHalf B hc hℓ.measurable hcont
    (fun y z ↦ ⟨hℓ.nonneg y z, hℓ.le_bound y z⟩) hδ₀ hδ₁ P fun S ↦ ?_
  exact (mul_le_mul_of_nonneg_left
    (empiricalRademacherComplexity_lossClass_holder_le hm hHalf hB hBtilde hSub hA hα₀ hℓ S)
    zero_le_two).trans_eq (by ring)

/-- Non-vacuity witness on $d = 1$ with three-element spectrum $\Omega = \{-1, 0, 1\}$ and
half-spectrum $\Omega_+ = \{1\}$: every $f \in \mathcal{F}_\Omega^B$ ($B \ge 0$) belongs to
$\mathcal{H}_\Omega^{3 B}$, jointly instantiating all hypotheses of the covering-number and
generalization theorems. -/
theorem supBoundedGtpClass_unitFreq_subset_l2 {B : ℝ} (hB : 0 ≤ B) :
    let ω₁ : Fin 1 → ℝ := fun _ ↦ 1
    let Ω : Finset (Fin 1 → ℝ) := {-ω₁, 0, ω₁}
    let Ωpos : Finset (Fin 1 → ℝ) := {ω₁}
    IsHalfSpectrum Ω Ωpos ∧ Ω.card = 3 ∧
      supBoundedGtpClass Ω B ⊆ l2BoundedGtpClass Ωpos (3 * B) := by
  intro ω₁ Ω Ωpos
  have h10 : ω₁ ≠ 0 := fun h ↦ by simpa [ω₁] using congrFun h 0
  have h1neg : ω₁ ≠ -ω₁ := fun h ↦ by have := congrFun h 0; dsimp [ω₁] at this; linarith
  have hHalf : IsHalfSpectrum Ω Ωpos := by
    rw [isHalfSpectrum_iff]
    refine ⟨by simp [Ω], by simp [Ωpos, h10.symm], ?_, ?_, ?_⟩
    · intro ω hω; simp only [Ωpos, Finset.mem_singleton] at hω; simp [Ω, hω]
    · intro ω hω; simp only [Ωpos, Finset.mem_singleton] at hω; subst hω; simp [Ωpos, h1neg.symm]
    · intro ω hne; simp only [Ω, Ωpos, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl)
                exacts [Or.inr (neg_neg ω₁), False.elim (hne rfl), Or.inl rfl],
        by rintro (rfl | hneg); exacts [Or.inr (Or.inr rfl), Or.inl (neg_eq_iff_eq_neg.mp hneg)]⟩
  refine ⟨hHalf, by rw [hHalf.card_eq]; simp [Ωpos], fun f hf ↦ ?_⟩
  obtain ⟨hbdd, a₀, a, b, hfEq⟩ := (mem_supBoundedGtpClass_iff_realGtp hHalf).mp hf
  have hpt0 : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ inputCube 1 := zero_mem_inputCube 1
  have hpt_pi2 : (fun _ : Fin 1 ↦ Real.pi / 2) ∈ inputCube 1 :=
    mem_inputCube_iff.mpr fun _ ↦ ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hpt_pi : (fun _ : Fin 1 ↦ Real.pi) ∈ inputCube 1 :=
    mem_inputCube_iff.mpr fun _ ↦ ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hpt_3pi2 : (fun _ : Fin 1 ↦ 3 * Real.pi / 2) ∈ inputCube 1 :=
    mem_inputCube_iff.mpr fun _ ↦ ⟨by positivity, by linarith [Real.pi_pos]⟩
  have heval : ∀ (t : ℝ) (ht : (fun _ : Fin 1 ↦ t) ∈ inputCube 1),
      f ⟨fun _ ↦ t, ht⟩ = a₀ / 2 + (a ω₁ * Real.cos t + b ω₁ * Real.sin t) := fun t ht ↦ by
    rw [hfEq ⟨fun _ ↦ t, ht⟩, realGtp_apply]; simp [Ωpos, freqDot_def, ω₁]
  have h_at0 := hbdd ⟨_, hpt0⟩
  rw [heval 0 hpt0] at h_at0
  simp only [Real.cos_zero, mul_one, Real.sin_zero, mul_zero, add_zero] at h_at0
  have h_atpi := hbdd ⟨_, hpt_pi⟩
  rw [heval Real.pi hpt_pi] at h_atpi
  simp only [Real.cos_pi, mul_neg, mul_one, Real.sin_pi, mul_zero, add_zero] at h_atpi
  have h_atpi2 := hbdd ⟨_, hpt_pi2⟩
  rw [heval (Real.pi / 2) hpt_pi2] at h_atpi2
  simp only [Real.cos_pi_div_two, mul_zero, zero_add, Real.sin_pi_div_two, mul_one] at h_atpi2
  have h3pi2_cos : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.cos_add_pi_div_two]; simp
  have h3pi2_sin : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.sin_add_pi_div_two]; simp
  have h_at3pi2 := hbdd ⟨_, hpt_3pi2⟩
  rw [heval (3 * Real.pi / 2) hpt_3pi2, h3pi2_cos, h3pi2_sin] at h_at3pi2
  simp only [mul_zero, zero_add, mul_neg, mul_one] at h_at3pi2
  have ha0 : |a₀| ≤ 2 * B := abs_le.mpr
    ⟨by linarith [(abs_le.mp h_at0).1, (abs_le.mp h_atpi).1],
     by linarith [(abs_le.mp h_at0).2, (abs_le.mp h_atpi).2]⟩
  have ha1 : |a ω₁| ≤ B := abs_le.mpr
    ⟨by linarith [(abs_le.mp h_at0).1, (abs_le.mp h_atpi).2],
     by linarith [(abs_le.mp h_at0).2, (abs_le.mp h_atpi).1]⟩
  have hb1 : |b ω₁| ≤ B := abs_le.mpr
    ⟨by linarith [(abs_le.mp h_atpi2).1, (abs_le.mp h_at3pi2).2],
     by linarith [(abs_le.mp h_atpi2).2, (abs_le.mp h_at3pi2).1]⟩
  rw [l2BoundedGtpClass_def]
  refine ⟨a₀, a, b, ?_, hfEq⟩
  rw [gtpCoeffL2Norm_apply]; simp only [Ωpos, Finset.sum_singleton]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hsq0 : a₀ ^ 2 ≤ (2 * B) ^ 2 :=
    (sq_abs a₀).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) ha0 2)
  have hsqa : a ω₁ ^ 2 ≤ B ^ 2 := (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) ha1 2)
  have hsqb : b ω₁ ^ 2 ≤ B ^ 2 := (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hb1 2)
  nlinarith

end Papers.arxiv_2106_03880
