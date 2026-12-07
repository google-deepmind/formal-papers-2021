module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ali Hamza, Hatem Zaag, "The Blow-Up
   Rate for a Non-Scaling Invariant Semilinear Heat Equation", arXiv:2102.00768v2,
   https://arxiv.org/abs/2102.00768, DOI: https://doi.org/10.1007/s00205-022-01760-w. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Sobolev.SpaceTimeInterp
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2102_00768.SimilarityPDE

import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding

/-!
# Smooth Radial Cutoff, Sobolev Ball Embeddings, Gaussian Covering, and Cazenave–Lions Bridge

Establishes the spatial analytical estimates in similarity variables for the non-scaling-invariant
semilinear heat equation from Hamza–Zaag (`arXiv:2102.00768v2`):

- Smooth radial cutoff `radialCutoff` supported inside the open ball of radius $2R$ with uniform
  global bounds on its value, gradient, and Laplacian;
- Compactly supported Sobolev inequalities on $B_{2R}$ in all dimensions $N \ge 1$ and the
  localized Gagliardo–Nirenberg interpolation inequality with sublinear gradient exponent
  $\beta \in (0, 1)$;
- Subcritical Sobolev embedding $H^1(B_R) \hookrightarrow L^r(B_R)$ for all $N \ge 0$ and
  $r \in [2, 2^*(N))$;
- Discrete $\mathbb{Z}^N$ unit-cube Gaussian covering bound transferring translation-uniform local
  $L^r(B_{R_{\mathrm{cov}}})$ control to global $\rho$-weighted $L^r_\rho(\mathbb{R}^N)$ control;
- Bochner-integral Cazenave–Lions space–time interpolation on Euclidean balls for similarity
  solutions $w_{x_0, T}$.

## Main declarations

- **Smooth radial cutoff**: `radialCutoff`, `radialCutoff_def`, `contDiff_radialCutoff`,
  `radialCutoff_nonneg`, `radialCutoff_le_one`, `radialCutoff_eq_one_of_mem_ball`,
  `radialCutoff_eq_zero_of_notMem_ball`, `exists_radialCutoff_deriv_bounds`.
- **Compactly supported Sobolev and cutoff Gagliardo–Nirenberg interpolation**:
  `exists_compactSupport_sobolev_ball`, `exists_cutoff_gagliardoNirenberg_interp`.
- **Ball Sobolev embedding, Gaussian cube covering, and Cazenave–Lions similarity bridge**:
  `exists_ball_h1_sobolev_le`, `exists_gaussianWeight_integral_le_of_uniform_ball_bound`,
  `exists_similarity_cazenaveLions_ball`.

## Source correspondence

Formalizes the cutoff and Sobolev/interpolation infrastructure of Section 2 (`\label{polybound}`,
`\eqref{16dec5bis}`, `\eqref{equ:psiy}`, `\eqref{equ:tmp2key11}`, `\label{lem24}`,
`\eqref{s390f}`–`\eqref{00s39}`) and Section 3.1 (`\label{lemmain}`,
`\eqref{claim0010}`–`\eqref{claim0010bis1}`) in `main.tex`
(`arXiv:2102.00768v2`).

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric Module Set TauCeti Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2102_00768

/-! ### Part 1: Smooth radial cutoff -/

/-- Smooth radial cutoff function taking values in $[0, 1]$, equal to $1$ on the open ball of
radius $R$ and vanishing outside the open ball of radius $2R$. -/
def radialCutoff {N : ℕ} (R : ℝ) (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.smoothTransition (2 - ‖y‖ ^ 2 / R ^ 2)

/-- Definitional unfolding of `radialCutoff`. -/
theorem radialCutoff_def {N : ℕ} (R : ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    radialCutoff R y = Real.smoothTransition (2 - ‖y‖ ^ 2 / R ^ 2) := by rfl

/-- Smoothness ($C^\infty$) of `radialCutoff R` on $\mathbb{R}^N$ for $R > 0$. -/
theorem contDiff_radialCutoff {N : ℕ} {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ ∞ (radialCutoff (N := N) R) := by
  rw [funext (radialCutoff_def R)]
  exact (Real.smoothTransition.contDiff (n := ⊤)).comp
    (contDiff_const.sub ((contDiff_norm_sq ℝ).div contDiff_const fun _ ↦ (sq_pos_of_pos hR).ne'))

/-- Nonnegativity $0 \le \psi_R(y)$ of `radialCutoff`. -/
theorem radialCutoff_nonneg {N : ℕ} (R : ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    0 ≤ radialCutoff R y :=
  Real.smoothTransition.nonneg _

/-- Upper bound $\psi_R(y) \le 1$ of `radialCutoff`. -/
theorem radialCutoff_le_one {N : ℕ} (R : ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    radialCutoff R y ≤ 1 :=
  Real.smoothTransition.le_one _

/-- `radialCutoff R` equals $1$ on `Metric.ball 0 R`. -/
theorem radialCutoff_eq_one_of_mem_ball {N : ℕ} {R : ℝ} {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ Metric.ball 0 R) : radialCutoff R y = 1 := by
  rw [mem_ball_zero_iff] at hy
  have hR : 0 < R := (norm_nonneg y).trans_lt hy
  have hdiv : ‖y‖ ^ 2 / R ^ 2 < 1 :=
    (div_lt_one (sq_pos_of_pos hR)).mpr (pow_lt_pow_left₀ hy (norm_nonneg y) two_ne_zero)
  exact Real.smoothTransition.one_of_one_le (by linarith)

private lemma radialCutoff_eq_zero_of_three_halves_le {N : ℕ} {R : ℝ} (hR : 0 < R)
    {y : EuclideanSpace ℝ (Fin N)} (hy : 3 / 2 * R ≤ ‖y‖) : radialCutoff R y = 0 := by
  have hsq : (3 / 2 * R) ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (by positivity) hy 2
  have hdiv : 2 ≤ ‖y‖ ^ 2 / R ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hR)]; nlinarith [sq_pos_of_pos hR]
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma radialCutoff_eventuallyEq_zero_of_notMem_ball {N : ℕ} {R : ℝ} (hR : 0 < R)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∉ Metric.ball 0 (2 * R)) :
    radialCutoff R =ᶠ[𝓝 y] 0 := by
  rw [mem_ball_zero_iff, not_lt] at hy
  have hmem : y ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (3 / 2 * R))ᶜ := by
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]; linarith
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hmem] with z hz
  rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
  exact radialCutoff_eq_zero_of_three_halves_le hR hz.le

/-- `radialCutoff R` vanishes outside `Metric.ball 0 (2 * R)` when $R > 0$. -/
theorem radialCutoff_eq_zero_of_notMem_ball {N : ℕ} {R : ℝ} (hR : 0 < R)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∉ Metric.ball 0 (2 * R)) :
    radialCutoff R y = 0 :=
  (radialCutoff_eventuallyEq_zero_of_notMem_ball hR hy).eq_of_nhds

private lemma gradient_radialCutoff_eq_zero_of_notMem_ball {N : ℕ} {R : ℝ} (hR : 0 < R)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∉ Metric.ball 0 (2 * R)) :
    ∇ (radialCutoff R) y = 0 := by
  have hfd : fderiv ℝ (radialCutoff R) y = 0 :=
    ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq
      (radialCutoff_eventuallyEq_zero_of_notMem_ball hR hy)).fderiv
  change (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm (fderiv ℝ (radialCutoff R) y) = 0
  rw [hfd, map_zero]

private lemma laplacian_radialCutoff_eq_zero_of_notMem_ball {N : ℕ} {R : ℝ} (hR : 0 < R)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∉ Metric.ball 0 (2 * R)) :
    Δ (radialCutoff R) y = 0 := by
  have hev := radialCutoff_eventuallyEq_zero_of_notMem_ball hR hy
  have hev_fd : fderiv ℝ (radialCutoff R) =ᶠ[𝓝 y] 0 := by
    filter_upwards [hev.eventually_nhds] with z hz
    exact ((hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hz).fderiv
  have hfd2 : fderiv ℝ (fderiv ℝ (radialCutoff R)) y = 0 :=
    ((hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) y).congr_of_eventuallyEq
      hev_fd).fderiv
  rw [TauCeti.laplacian_eq_traceL, hfd2, map_zero]

/-- Uniform global bounds on the value, gradient, and Laplacian of `radialCutoff R` for $R > 0$. -/
theorem exists_radialCutoff_deriv_bounds {N : ℕ} {R : ℝ} (hR : 0 < R) :
    ∃ M > 0, ∀ y : EuclideanSpace ℝ (Fin N),
      |radialCutoff R y| ≤ M ∧ ‖∇ (radialCutoff R) y‖ ≤ M ∧ |Δ (radialCutoff R) y| ≤ M := by
  have hψ3 : ContDiff ℝ 3 (radialCutoff (N := N) R) := (contDiff_radialCutoff hR).of_le (by simp)
  have hc_val : Continuous (fun y : EuclideanSpace ℝ (Fin N) ↦ |radialCutoff R y|) :=
    continuous_abs.comp hψ3.continuous
  have hc_grad : Continuous (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖∇ (radialCutoff R) y‖) :=
    continuous_norm.comp ((toDual ℝ _).symm.continuous.comp
      ((hψ3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).continuous_fderiv one_ne_zero))
  have hc_lap : Continuous (fun y : EuclideanSpace ℝ (Fin N) ↦ |Δ (radialCutoff R) y|) :=
    continuous_abs.comp (hψ3.laplacian (m := 1) (by norm_num)).continuous
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦
    max |radialCutoff R y| (max ‖∇ (radialCutoff R) y‖ |Δ (radialCutoff R) y|)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N))
    (2 * R)).exists_bound_of_continuousOn (hc_val.max (hc_grad.max hc_lap)).continuousOn
  let M : ℝ := max 1 M₀
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left 1 M₀)
  refine ⟨M, hM_pos, fun y ↦ ?_⟩
  by_cases hy : y ∈ Metric.closedBall 0 (2 * R)
  · have hb : g y ≤ M := (le_abs_self (g y)).trans
      ((Real.norm_eq_abs (g y) ▸ hM₀ y hy).trans (le_max_right 1 M₀))
    exact ⟨(le_max_left _ _).trans hb,
      ((le_max_left _ _).trans (le_max_right _ _)).trans hb,
      ((le_max_right _ _).trans (le_max_right _ _)).trans hb⟩
  · have hy_ball : y ∉ Metric.ball 0 (2 * R) := fun h ↦ hy (Metric.ball_subset_closedBall h)
    rw [radialCutoff_eq_zero_of_notMem_ball hR hy_ball,
      gradient_radialCutoff_eq_zero_of_notMem_ball hR hy_ball,
      laplacian_radialCutoff_eq_zero_of_notMem_ball hR hy_ball, abs_zero, norm_zero]
    exact ⟨hM_pos.le, hM_pos.le, hM_pos.le⟩

/-! ### Part 2: Compactly supported Sobolev and cutoff Gagliardo–Nirenberg interpolation -/

private lemma norm_gradient_eq_norm_fderiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (u : E → ℝ) (y : E) :
    ‖∇ u y‖ = ‖fderiv ℝ u y‖ :=
  (toDual ℝ E).symm.norm_map (fderiv ℝ u y)

private lemma toReal_eLpNorm_eq_integral_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {r : ℝ} (hr : 0 < r) (hf : MemLp f (ENNReal.ofReal r) μ) :
    (eLpNorm f (ENNReal.ofReal r) μ).toReal = (∫ x, |f x| ^ r ∂μ) ^ (1 / r) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr.le, one_div]
  have hnn : 0 ≤ (∫ x, ‖f x‖ ^ r ∂μ) ^ r⁻¹ :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) r) _
  rw [ENNReal.toReal_ofReal hnn]
  simp_rw [Real.norm_eq_abs]

private lemma toReal_eLpNorm_two_eq_sqrt_integral_norm_sq {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, one_div]
  have hnn : 0 ≤ (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (2 : ℝ)⁻¹ :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) 2) _
  rw [ENNReal.toReal_ofReal hnn]
  simp_rw [Real.rpow_two]

private lemma hasCompactSupport_of_zero_outside_ball {N : ℕ} {E : Type*} [Zero E] (R : ℝ)
    {f : EuclideanSpace ℝ (Fin N) → E} (hf : ∀ y, y ∉ Metric.ball 0 (2 * R) → f y = 0) :
    HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R)) fun y hy ↦ by
    by_contra hnot; exact hy (hf y fun hb ↦ hnot (Metric.ball_subset_closedBall hb))

private lemma fderiv_eq_zero_outside_closedBall {N : ℕ} {R : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hsupp : ∀ y, y ∉ Metric.ball 0 (2 * R) → u y = 0)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∉ Metric.closedBall 0 (2 * R)) :
    fderiv ℝ u y = 0 := by
  have hev : u =ᶠ[𝓝 y] 0 := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
    exact hsupp z fun hb ↦ hz (Metric.ball_subset_closedBall hb)
  exact ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq hev).fderiv

private lemma integrable_norm_gradient_sq_of_zero_outside_ball {N : ℕ} {R : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ 1 u)
    (hsupp : ∀ y, y ∉ Metric.ball 0 (2 * R) → u y = 0) :
    Integrable (fun y ↦ ‖∇ u y‖ ^ 2) volume := by
  have hc : Continuous (fun y ↦ ‖∇ u y‖ ^ 2) :=
    (continuous_norm.comp ((toDual ℝ _).symm.continuous.comp
      (hu.continuous_fderiv one_ne_zero))).pow 2
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R)) fun y hy ↦ ?_)
  by_contra hnot
  have h0 : ∇ u y = 0 := by
    change (toDual ℝ _).symm (fderiv ℝ u y) = 0
    rw [fderiv_eq_zero_outside_closedBall hsupp hnot, map_zero]
  exact hy (by simp [h0])

private def euclideanFinOneEquiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun s := WithLp.toLp 2 fun _ ↦ s
  invFun y := y.ofLp 0
  left_inv _ := rfl
  right_inv y := by ext i; fin_cases i; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' s := by
    change ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ s)‖ = ‖s‖
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

private lemma compactSupport_sobolev_ball_dim_one {R r : ℝ} (hR : 0 < R) (hr2 : 2 ≤ r) :
    ∃ C > 0, ∀ u : EuclideanSpace ℝ (Fin 1) → ℝ, ContDiff ℝ 1 u →
      (∀ y, y ∉ Metric.ball 0 (2 * R) → u y = 0) →
      (∫ y, |u y| ^ r) ^ (1 / r) ≤ C * Real.sqrt (∫ y, ‖∇ u y‖ ^ 2) := by
  have hr_pos : 0 < r := by linarith
  let L := euclideanFinOneEquiv
  let B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 (2 * R)
  let K : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (2 * R)
  have hvol_lt : volume B < (⊤ : ℝ≥0∞) := measure_ball_lt_top
  have hvolK_lt : volume K < (⊤ : ℝ≥0∞) := (isCompact_closedBall 0 (2 * R)).measure_lt_top
  let V : ℝ := volume.real B
  let VK : ℝ := volume.real K
  let C : ℝ := (V + 1) ^ (1 / r) * Real.sqrt VK + R / R
  have hRR : 0 < R / R := div_pos hR hR
  refine ⟨C, by positivity, fun u hu hsupp ↦ ?_⟩
  let g : ℝ → ℝ := u ∘ L
  have hg_cd : ContDiff ℝ 1 g := hu.comp L.contDiff
  have hg_zero : g (-2 * R) = 0 := by
    refine hsupp (L (-2 * R)) ?_
    rw [mem_ball_zero_iff, L.norm_map, Real.norm_eq_abs,
      show |-2 * R| = 2 * R by rw [show (-2 : ℝ) * R = -(2 * R) by ring, abs_neg,
        abs_of_pos (by positivity)]]
    exact lt_irrefl _
  have hgu_cont : Continuous (fun y ↦ ‖∇ u y‖) :=
    continuous_norm.comp ((toDual ℝ _).symm.continuous.comp (hu.continuous_fderiv one_ne_zero))
  have hgrad_int : Integrable (fun y ↦ ‖∇ u y‖ ^ 2) volume :=
    integrable_norm_gradient_sq_of_zero_outside_ball hu hsupp
  have hK_cs : ∫ y in K, ‖∇ u y‖ ≤ Real.sqrt VK * Real.sqrt (∫ y, ‖∇ u y‖ ^ 2) := by
    let wt : EuclideanSpace ℝ (Fin 1) → ℝ := K.indicator fun _ ↦ 1
    have hwt_nn : ∀ y, 0 ≤ wt y := fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
    have hwt_int : Integrable wt volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const hvolK_lt.ne)
    have hfg : Integrable (fun y ↦ |1 * ‖∇ u y‖| * wt y) volume := by
      have heq : (fun y ↦ |1 * ‖∇ u y‖| * wt y) = K.indicator fun y ↦ ‖∇ u y‖ := by
        ext y; dsimp only [wt]; by_cases hy : y ∈ K <;> simp [hy]
      rw [heq]
      exact (integrable_indicator_iff measurableSet_closedBall).mpr
        (hgu_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 (2 * R)))
    have hf2 : Integrable (fun y ↦ (1 : ℝ) ^ 2 * wt y) volume := by simpa using hwt_int
    have hg2 : Integrable (fun y ↦ ‖∇ u y‖ ^ 2 * wt y) volume := by
      have heq : (fun y ↦ ‖∇ u y‖ ^ 2 * wt y) = K.indicator fun y ↦ ‖∇ u y‖ ^ 2 := by
        ext y; dsimp only [wt]; by_cases hy : y ∈ K <;> simp [hy]
      rw [heq]
      exact (integrable_indicator_iff measurableSet_closedBall).mpr hgrad_int.integrableOn
    have hcs := integral_abs_mul_le_sqrt_mul_sqrt hwt_nn hfg hf2 hg2
    have hlhs : ∫ y, |1 * ‖∇ u y‖| * wt y = ∫ y in K, ‖∇ u y‖ := by
      have hind : (fun y ↦ |1 * ‖∇ u y‖| * wt y) = K.indicator (fun y ↦ ‖∇ u y‖) := by
        ext y; dsimp only [wt]; by_cases hy : y ∈ K <;> simp [hy]
      rw [hind, integral_indicator measurableSet_closedBall]
    have hrhs1 : ∫ y, (1 : ℝ) ^ 2 * wt y = VK := by
      dsimp only [wt, VK]
      simp only [one_pow, one_mul]
      rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one]
    have hrhs2 : ∫ y, ‖∇ u y‖ ^ 2 * wt y ≤ ∫ y, ‖∇ u y‖ ^ 2 := by
      refine integral_mono hg2 hgrad_int fun y ↦ ?_
      dsimp only [wt]; by_cases hy : y ∈ K <;> simp [hy]
    rw [hlhs, hrhs1] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrhs2) (Real.sqrt_nonneg _))
  let M_grad : ℝ := Real.sqrt VK * Real.sqrt (∫ y, ‖∇ u y‖ ^ 2)
  have hpre_K : (L : ℝ → EuclideanSpace ℝ (Fin 1)) ⁻¹' K = Icc (-2 * R) (2 * R) := by
    ext s
    simp only [K, mem_preimage, mem_closedBall_zero_iff, L.norm_map, Real.norm_eq_abs, mem_Icc]
    exact ⟨fun hs ↦ ⟨by linarith [(abs_le.mp hs).1], (abs_le.mp hs).2⟩,
      fun hs ↦ abs_le.mpr ⟨by linarith [hs.1], hs.2⟩⟩
  have h1d_eq_K : ∫ s in Icc (-2 * R) (2 * R), ‖∇ u (L s)‖ = ∫ y in K, ‖∇ u y‖ := by
    rw [← hpre_K]
    exact L.measurePreserving.setIntegral_preimage_emb
      L.toHomeomorph.measurableEmbedding (fun y ↦ ‖∇ u y‖) K
  have hpt_bd : ∀ y ∈ B, |u y| ≤ M_grad := fun y hy ↦ by
    set t : ℝ := L.symm y
    have hy_norm : ‖y‖ < 2 * R := mem_ball_zero_iff.mp hy
    have ht_lt : |t| < 2 * R := by
      have hn : ‖L.symm y‖ < 2 * R := by rwa [L.symm.norm_map]
      rwa [Real.norm_eq_abs] at hn
    have ht_lo : -2 * R ≤ t := by linarith [(abs_lt.mp ht_lt).1]
    have ht_hi : t ≤ 2 * R := (abs_lt.mp ht_lt).2.le
    have huy : u y = g t := by simp [g, t]
    have hftc : g t - g (-2 * R) = ∫ s in (-2 * R)..t, deriv g s :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ (hg_cd.differentiable one_ne_zero s).hasDerivAt)
        ((hg_cd.continuous_deriv le_rfl).intervalIntegrable _ _)).symm
    rw [hg_zero, sub_zero] at hftc
    have hder_le : ∀ s : ℝ, |deriv g s| ≤ ‖∇ u (L s)‖ := fun s ↦ by
      have hd : HasDerivAt g (fderiv ℝ u (L s) (L 1)) s :=
        ((hu.differentiable one_ne_zero (L s)).hasFDerivAt).comp_hasDerivAt s
          (by simpa using L.toContinuousLinearMap.hasDerivAt (x := s))
      rw [hd.deriv, ← inner_gradient_left]
      exact (abs_real_inner_le_norm _ _).trans (by rw [L.norm_map, norm_one, mul_one])
    have hint_abs : IntegrableOn (fun s ↦ ‖∇ u (L s)‖) (Icc (-2 * R) (2 * R)) volume :=
      (hgu_cont.comp L.continuous).continuousOn.integrableOn_Icc
    have hsub_I : Ioc (-2 * R) t ⊆ Icc (-2 * R) (2 * R) :=
      fun s hs ↦ ⟨hs.1.le, hs.2.trans ht_hi⟩
    have h1 : |u y| ≤ ∫ s in Icc (-2 * R) (2 * R), ‖∇ u (L s)‖ := by
      rw [huy, hftc, intervalIntegral.integral_of_le ht_lo]
      calc |∫ s in Ioc (-2 * R) t, deriv g s|
          ≤ ∫ s in Ioc (-2 * R) t, |deriv g s| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (f := deriv g)
                (μ := volume.restrict (Ioc (-2 * R) t))
        _ ≤ ∫ s in Ioc (-2 * R) t, ‖∇ u (L s)‖ :=
            setIntegral_mono_on (((hg_cd.continuous_deriv
              le_rfl).abs.continuousOn.integrableOn_compact isCompact_Icc).mono_set hsub_I)
              (hint_abs.mono_set hsub_I) measurableSet_Ioc fun s _ ↦ hder_le s
        _ ≤ ∫ s in Icc (-2 * R) (2 * R), ‖∇ u (L s)‖ :=
            setIntegral_mono_set hint_abs (ae_of_all _ fun _ ↦ norm_nonneg _)
              (Eventually.of_forall hsub_I)
    exact h1.trans (h1d_eq_K ▸ hK_cs)
  have hu_int : Integrable (fun y ↦ |u y| ^ r) volume :=
    ((continuous_abs.comp hu.continuous).rpow_const fun _ ↦
      Or.inr hr_pos.le).integrable_of_hasCompactSupport
      (hasCompactSupport_of_zero_outside_ball R fun y hy ↦ by
        simp only [Function.comp_apply, hsupp y hy, abs_zero, Real.zero_rpow hr_pos.ne'])
  have hsupp_int : ∫ y, |u y| ^ r = ∫ y in B, |u y| ^ r :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      rw [hsupp y hy, abs_zero, Real.zero_rpow hr_pos.ne']).symm
  have hB_le : ∫ y in B, |u y| ^ r ≤ V * M_grad ^ r := by
    calc ∫ y in B, |u y| ^ r
        ≤ ∫ _ in B, M_grad ^ r :=
          setIntegral_mono_on hu_int.integrableOn (integrableOn_const hvol_lt.ne)
            measurableSet_ball fun y hy ↦
              Real.rpow_le_rpow (abs_nonneg _) (hpt_bd y hy) hr_pos.le
      _ = V * M_grad ^ r := by simp [V, smul_eq_mul]
  have hM_nn : 0 ≤ M_grad := by positivity
  have hV_nn : 0 ≤ V := measureReal_nonneg
  calc (∫ y, |u y| ^ r) ^ (1 / r)
      = (∫ y in B, |u y| ^ r) ^ (1 / r) := by rw [hsupp_int]
    _ ≤ (V * M_grad ^ r) ^ (1 / r) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r)
          hB_le (by positivity)
    _ = V ^ (1 / r) * M_grad := by
        rw [Real.mul_rpow hV_nn (Real.rpow_nonneg hM_nn r),
          ← Real.rpow_mul hM_nn, mul_one_div_cancel hr_pos.ne', Real.rpow_one]
    _ ≤ C * Real.sqrt (∫ y, ‖∇ u y‖ ^ 2) := by
        have hV1 : V ^ (1 / r) ≤ (V + 1) ^ (1 / r) :=
          Real.rpow_le_rpow hV_nn (by linarith) (by positivity)
        dsimp only [C, M_grad]
        nlinarith [Real.sqrt_nonneg (∫ y, ‖∇ u y‖ ^ 2), Real.sqrt_nonneg VK]

/-- Compactly supported Sobolev inequality on `Metric.ball 0 (2 * R)` for $N \ge 1$, $R > 0$,
and $2 \le r$ (with $r \le 2N / (N - 2)$ when $N \ge 3$). -/
theorem exists_compactSupport_sobolev_ball {N : ℕ} (hN : 1 ≤ N) {R r : ℝ} (hR : 0 < R)
    (hr2 : 2 ≤ r) (hrN : 3 ≤ N → r ≤ 2 * (N : ℝ) / ((N : ℝ) - 2)) :
    ∃ C > 0, ∀ u : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 u →
      (∀ y, y ∉ Metric.ball 0 (2 * R) → u y = 0) →
      (∫ y, |u y| ^ r) ^ (1 / r) ≤ C * Real.sqrt (∫ y, ‖∇ u y‖ ^ 2) := by
  have hr_pos : 0 < r := by linarith
  rcases (by omega : N = 1 ∨ N = 2 ∨ 3 ≤ N) with rfl | hN2 | hN3
  · exact compactSupport_sobolev_ball_dim_one hR hr2
  · subst hN2
    let p_nn : ℝ≥0 := ⟨2 * r / (r + 2), by positivity⟩
    let q_nn : ℝ≥0 := ⟨r, hr_pos.le⟩
    let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 (2 * R)
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 (2 * R)
    have hp1 : 1 ≤ p_nn := by
      rw [← NNReal.coe_le_coe]
      change (1 : ℝ) ≤ 2 * r / (r + 2)
      rw [le_div_iff₀ (by linarith)]; linarith
    have hp2_real : (p_nn : ℝ) < 2 := by
      change 2 * r / (r + 2) < (2 : ℝ)
      rw [div_lt_iff₀ (by linarith)]; linarith
    have hp2 : (p_nn : ℝ) < (finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) := by
      rw [finrank_euclideanSpace_fin]; exact_mod_cast hp2_real
    have hpq : (p_nn : ℝ)⁻¹ - (finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)⁻¹ ≤ (q_nn : ℝ)⁻¹ := by
      rw [finrank_euclideanSpace_fin]
      change (2 * r / (r + 2))⁻¹ - (2 : ℝ)⁻¹ ≤ r⁻¹
      have hne : (2 * r : ℝ) ≠ 0 := by positivity
      field_simp [hne, hr_pos.ne']; linarith
    let C₁ : ℝ≥0 := eLpNormLESNormFDerivOfLeConst ℝ volume B p_nn q_nn
    let C₂ : ℝ := (volume.real K) ^ (1 / (p_nn : ℝ) - 1 / 2)
    have hvolK : volume K < (⊤ : ℝ≥0∞) := (isCompact_closedBall 0 (2 * R)).measure_lt_top
    let C : ℝ := (C₁ : ℝ) * C₂ + 1
    have hC₂_nn : 0 ≤ C₂ := Real.rpow_nonneg measureReal_nonneg _
    refine ⟨C, by positivity, fun u hu hsupp ↦ ?_⟩
    have husupp : Function.support u ⊆ B := fun y hy ↦ by
      by_contra hnot; exact hy (hsupp y hnot)
    have hfd_supp : Function.support (fderiv ℝ u) ⊆ K := fun y hy ↦ by
      by_contra hnot; exact hy (fderiv_eq_zero_outside_closedBall hsupp hnot)
    have hsob := eLpNorm_le_eLpNorm_fderiv_of_le (μ := volume) hu husupp hp1 hp2 hpq
      Metric.isBounded_ball
    have hfd_meas : AEStronglyMeasurable (fderiv ℝ u) (volume.restrict K) :=
      (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable
    have hp_le_two : (p_nn : ℝ≥0∞) ≤ 2 := by exact_mod_cast hp2_real.le
    have hcmp : eLpNorm (fderiv ℝ u) p_nn volume ≤
        eLpNorm (fderiv ℝ u) 2 volume * ENNReal.ofReal C₂ := by
      calc eLpNorm (fderiv ℝ u) p_nn volume
          = eLpNorm (fderiv ℝ u) p_nn (volume.restrict K) :=
            (eLpNorm_restrict_eq_of_support_subset
              (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable hfd_supp).symm
        _ ≤ eLpNorm (fderiv ℝ u) 2 (volume.restrict K) *
              (volume.restrict K Set.univ) ^ (1 / (p_nn : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
            eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp_le_two hfd_meas
        _ = eLpNorm (fderiv ℝ u) 2 volume * ENNReal.ofReal C₂ := by
            rw [eLpNorm_restrict_eq_of_support_subset
              (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable hfd_supp,
              Measure.restrict_apply MeasurableSet.univ, univ_inter,
              ENNReal.coe_toReal, ENNReal.toReal_ofNat]
            congr 1
            have hexp_nn : 0 ≤ 1 / (p_nn : ℝ) - 1 / 2 := by
              have hp_pos : 0 < (p_nn : ℝ) := lt_of_lt_of_le one_pos (by exact_mod_cast hp1)
              exact sub_nonneg.mpr (one_div_le_one_div_of_le hp_pos hp2_real.le)
            dsimp only [C₂]
            conv_lhs => rw [← ENNReal.ofReal_toReal hvolK.ne]
            rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hexp_nn]
            rfl
    have hu_mem : MemLp u (ENNReal.ofReal r) volume :=
      hu.continuous.memLp_of_hasCompactSupport (hasCompactSupport_of_zero_outside_ball R hsupp)
    have hfd_mem : MemLp (fderiv ℝ u) 2 volume :=
      (hu.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R)) hfd_supp)
    have hq_eq : (q_nn : ℝ≥0∞) = ENNReal.ofReal r := (ENNReal.ofReal_eq_coe_nnreal hr_pos.le).symm
    have hcomb : eLpNorm u (ENNReal.ofReal r) volume ≤
        ENNReal.ofReal ((C₁ : ℝ) * C₂) * eLpNorm (fderiv ℝ u) 2 volume := by
      rw [← hq_eq]
      calc eLpNorm u q_nn volume
          ≤ C₁ * eLpNorm (fderiv ℝ u) p_nn volume := hsob
        _ ≤ C₁ * (eLpNorm (fderiv ℝ u) 2 volume * ENNReal.ofReal C₂) := by gcongr
        _ = ENNReal.ofReal ((C₁ : ℝ) * C₂) * eLpNorm (fderiv ℝ u) 2 volume := by
            rw [ENNReal.ofReal_mul C₁.coe_nonneg, ENNReal.ofReal_coe_nnreal]; ring
    have htoReal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfd_mem.eLpNorm_ne_top) hcomb
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg C₁.coe_nonneg hC₂_nn),
      toReal_eLpNorm_eq_integral_rpow hr_pos hu_mem,
      toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hfd_mem] at htoReal
    simp_rw [← norm_gradient_eq_norm_fderiv] at htoReal
    exact htoReal.trans (by dsimp only [C]; nlinarith [Real.sqrt_nonneg (∫ x, ‖∇ u x‖ ^ 2)])
  · let q_nn : ℝ≥0 := ⟨r, hr_pos.le⟩
    let B : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 (2 * R)
    have hp1 : (1 : ℝ≥0) ≤ 2 := by norm_num
    have hp2 : ((2 : ℝ≥0) : ℝ) < (finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) := by
      rw [finrank_euclideanSpace_fin]; exact_mod_cast hN3
    have hpq : ((2 : ℝ≥0) : ℝ)⁻¹ - (finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ)⁻¹ ≤
        (q_nn : ℝ)⁻¹ := by
      rw [finrank_euclideanSpace_fin]
      change (2 : ℝ)⁻¹ - (N : ℝ)⁻¹ ≤ r⁻¹
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have hNm : (0 : ℝ) < (N : ℝ) - 2 := by
        have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
        linarith
      have hinv : (2 * (N : ℝ) / ((N : ℝ) - 2))⁻¹ ≤ r⁻¹ := inv_anti₀ hr_pos (hrN hN3)
      have heq : (2 : ℝ)⁻¹ - (N : ℝ)⁻¹ = (2 * (N : ℝ) / ((N : ℝ) - 2))⁻¹ := by
        field_simp [hN_pos.ne', hNm.ne']
      exact heq.trans_le hinv
    let C₁ : ℝ≥0 := eLpNormLESNormFDerivOfLeConst ℝ volume B 2 q_nn
    let C : ℝ := (C₁ : ℝ) + R / R
    refine ⟨C, by positivity, fun u hu hsupp ↦ ?_⟩
    have husupp : Function.support u ⊆ B := fun y hy ↦ by
      by_contra hnot; exact hy (hsupp y hnot)
    have hfd_supp : Function.support (fderiv ℝ u) ⊆ Metric.closedBall 0 (2 * R) := fun y hy ↦ by
      by_contra hnot; exact hy (fderiv_eq_zero_outside_closedBall hsupp hnot)
    have hsob := eLpNorm_le_eLpNorm_fderiv_of_le (μ := volume) hu husupp hp1 hp2 hpq
      Metric.isBounded_ball
    have hu_mem : MemLp u (ENNReal.ofReal r) volume :=
      hu.continuous.memLp_of_hasCompactSupport (hasCompactSupport_of_zero_outside_ball R hsupp)
    have hfd_mem : MemLp (fderiv ℝ u) 2 volume :=
      (hu.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R)) hfd_supp)
    have hq_eq : (q_nn : ℝ≥0∞) = ENNReal.ofReal r := (ENNReal.ofReal_eq_coe_nnreal hr_pos.le).symm
    rw [hq_eq, show ((2 : ℝ≥0) : ℝ≥0∞) = 2 from rfl] at hsob
    have htoReal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hfd_mem.eLpNorm_ne_top) hsob
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal,
      toReal_eLpNorm_eq_integral_rpow hr_pos hu_mem,
      toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hfd_mem] at htoReal
    simp_rw [← norm_gradient_eq_norm_fderiv] at htoReal
    exact htoReal.trans (by
      have hRR : 0 < R / R := div_pos hR hR
      dsimp only [C]; nlinarith [Real.sqrt_nonneg (∫ x, ‖∇ u x‖ ^ 2)])

private lemma rpow_add_le_add_rpow {a b β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hβ0 : 0 < β) (hβ1 : β < 1) : (a + b) ^ β ≤ a ^ β + b ^ β := by
  have hab : 0 ≤ a + b := add_nonneg ha hb
  rcases hab.eq_or_lt with h0 | hpos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, Real.zero_rpow hβ0.ne']
  · have hpart : ∀ {x : ℝ}, 0 ≤ x → x ≤ a + b → x / (a + b) ≤ (x / (a + b)) ^ β := by
      intro x hx hle
      rcases hx.eq_or_lt with rfl | hx_pos
      · simp [Real.zero_rpow hβ0.ne']
      · calc x / (a + b) = (x / (a + b)) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (x / (a + b)) ^ β := Real.rpow_le_rpow_of_exponent_ge
              (div_pos hx_pos hpos) ((div_le_one hpos).mpr hle) hβ1.le
    have h1 : 1 ≤ (a ^ β + b ^ β) / (a + b) ^ β := by
      calc (1 : ℝ) = a / (a + b) + b / (a + b) := by field_simp [hpos.ne']
        _ ≤ (a / (a + b)) ^ β + (b / (a + b)) ^ β :=
            add_le_add (hpart ha (le_add_of_nonneg_right hb))
              (hpart hb (le_add_of_nonneg_left ha))
        _ = (a ^ β + b ^ β) / (a + b) ^ β := by
            rw [Real.div_rpow ha hpos.le, Real.div_rpow hb hpos.le, add_div]
    rwa [one_le_div (Real.rpow_pos_of_pos hpos β)] at h1

private lemma integral_norm_gradient_radialCutoff_mul_sq_le {N : ℕ} {R M_ψ : ℝ} (hR : 0 < R)
    (hψ_bds : ∀ y : EuclideanSpace ℝ (Fin N), ‖∇ (radialCutoff R) y‖ ≤ M_ψ)
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw : ContDiff ℝ 1 w) :
    ∫ y, ‖∇ (fun z ↦ radialCutoff R z * w z) y‖ ^ 2 ≤
      max 2 (2 * M_ψ ^ 2) *
        ((∫ y, (radialCutoff R y) ^ 2 * ‖∇ w y‖ ^ 2) +
          ∫ y in Metric.ball 0 (2 * R), (w y) ^ 2) := by
  let ψ := radialCutoff (N := N) R
  let u : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ ψ z * w z
  let B : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 (2 * R)
  have hψ_cd : ContDiff ℝ 1 ψ := (contDiff_radialCutoff hR).of_le (by simp)
  have hu_cd : ContDiff ℝ 1 u := hψ_cd.mul hw
  have hu_supp : ∀ y, y ∉ B → u y = 0 := fun y hy ↦ by
    simp [u, ψ, radialCutoff_eq_zero_of_notMem_ball hR hy]
  have hgrad_u_pt : ∀ y, ‖∇ u y‖ ^ 2 ≤
      2 * ((ψ y) ^ 2 * ‖∇ w y‖ ^ 2) + 2 * M_ψ ^ 2 * B.indicator (fun z ↦ (w z) ^ 2) y := by
    intro y
    have hdu : HasFDerivAt u (ψ y • fderiv ℝ w y + w y • fderiv ℝ ψ y) y := by
      have h1 := (hψ_cd.differentiable one_ne_zero y).hasFDerivAt
      have h2 := (hw.differentiable one_ne_zero y).hasFDerivAt
      refine (h1.mul h2).congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul]
    have hgu : ∇ u y = ψ y • ∇ w y + w y • ∇ ψ y := by
      change (toDual ℝ _).symm (fderiv ℝ u y) = _
      rw [hdu.fderiv, map_add, map_smul, map_smul]; rfl
    have htri : ‖∇ u y‖ ≤ |ψ y| * ‖∇ w y‖ + |w y| * ‖∇ ψ y‖ := by
      rw [hgu]
      exact (norm_add_le _ _).trans_eq (by simp [norm_smul, Real.norm_eq_abs])
    have hsq2 : (|ψ y| * ‖∇ w y‖ + |w y| * ‖∇ ψ y‖) ^ 2 ≤
        2 * ((ψ y) ^ 2 * ‖∇ w y‖ ^ 2) + 2 * (‖∇ ψ y‖ ^ 2 * (w y) ^ 2) := by
      have hdiff : 0 ≤ (|ψ y| * ‖∇ w y‖ - |w y| * ‖∇ ψ y‖) ^ 2 := sq_nonneg _
      have habs1 : |ψ y| ^ 2 = (ψ y) ^ 2 := sq_abs _
      have habs2 : |w y| ^ 2 = (w y) ^ 2 := sq_abs _
      nlinarith
    have hsq1 : ‖∇ u y‖ ^ 2 ≤ (|ψ y| * ‖∇ w y‖ + |w y| * ‖∇ ψ y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    refine (hsq1.trans hsq2).trans (add_le_add_right ?_ _)
    by_cases hyB : y ∈ B
    · rw [Set.indicator_of_mem hyB]
      have hM2 : ‖∇ ψ y‖ ^ 2 ≤ M_ψ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hψ_bds y) 2
      nlinarith [sq_nonneg (w y)]
    · rw [Set.indicator_of_notMem hyB, gradient_radialCutoff_eq_zero_of_notMem_ball hR hyB]
      simp
  have hint_gu : Integrable (fun y ↦ ‖∇ u y‖ ^ 2) volume :=
    integrable_norm_gradient_sq_of_zero_outside_ball hu_cd hu_supp
  have hint_gw : Integrable (fun y ↦ (ψ y) ^ 2 * ‖∇ w y‖ ^ 2) volume := by
    have hc : Continuous (fun y ↦ (ψ y) ^ 2 * ‖∇ w y‖ ^ 2) :=
      (hψ_cd.continuous.pow 2).mul
        ((continuous_norm.comp ((toDual ℝ _).symm.continuous.comp
          (hw.continuous_fderiv one_ne_zero))).pow 2)
    exact hc.integrable_of_hasCompactSupport
      (hasCompactSupport_of_zero_outside_ball R fun y hy ↦ by
        simp [ψ, radialCutoff_eq_zero_of_notMem_ball hR hy])
  have hint_w2 : IntegrableOn (fun y ↦ (w y) ^ 2) B volume :=
    (hw.continuous.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (2 * R)) |>.mono_set Metric.ball_subset_closedBall
  have hint_ind : Integrable (B.indicator fun y ↦ (w y) ^ 2) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr hint_w2
  have hmono : ∫ y, ‖∇ u y‖ ^ 2 ≤
      ∫ y, (2 * ((ψ y) ^ 2 * ‖∇ w y‖ ^ 2) + 2 * M_ψ ^ 2 * B.indicator (fun z ↦ (w z) ^ 2) y) :=
    integral_mono hint_gu ((hint_gw.const_mul 2).add (hint_ind.const_mul (2 * M_ψ ^ 2)))
      hgrad_u_pt
  rw [integral_add (hint_gw.const_mul 2) (hint_ind.const_mul (2 * M_ψ ^ 2)),
    integral_const_mul, integral_const_mul, integral_indicator measurableSet_ball] at hmono
  set I₁ : ℝ := ∫ y, (ψ y) ^ 2 * ‖∇ w y‖ ^ 2
  set I₂ : ℝ := ∫ y in B, (w y) ^ 2
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ by positivity
  have hI₂_nn : 0 ≤ I₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hK1 : 2 * I₁ ≤ max 2 (2 * M_ψ ^ 2) * I₁ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hI₁_nn
  have hK2 : 2 * M_ψ ^ 2 * I₂ ≤ max 2 (2 * M_ψ ^ 2) * I₂ :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hI₂_nn
  linarith

/-- Localized Gagliardo–Nirenberg interpolation inequality with radial cutoff: for $N \ge 1$ and
Sobolev-subcritical $p$, there exists $\varepsilon_3 \in (0, (p - 1)/2]$ such that for every
$\varepsilon \in (0, \varepsilon_3]$ and $R > 0$, there exist $\beta, \eta \in (0, 1)$ and $C > 0$
bounding $\int \psi_R^2 |w|^{p + 1 + \varepsilon}$ in terms of
$(\int_{B_{2R}} |w|^{p + 1 - \varepsilon})^\eta$ and
$(\int \psi_R^2 \|\nabla w\|^2)^\beta + (\int_{B_{2R}} w^2)^\beta$. -/
theorem exists_cutoff_gagliardoNirenberg_interp {N : ℕ} (hN : 1 ≤ N) {p : ℝ}
    (hp : IsSubcritical N p) :
    ∃ ε₃ ∈ Ioc (0 : ℝ) ((p - 1) / 2), ∀ {ε : ℝ}, ε ∈ Ioc 0 ε₃ → ∀ {R : ℝ}, 0 < R →
      ∃ β ∈ Ioo (0 : ℝ) 1, ∃ η ∈ Ioo (0 : ℝ) 1, ∃ C > 0,
        ∀ w : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 w →
          ∫ y, (radialCutoff R y) ^ 2 * |w y| ^ (p + 1 + ε) ≤
            C * (∫ y in Metric.ball 0 (2 * R), |w y| ^ (p + 1 - ε)) ^ η *
              ((∫ y, (radialCutoff R y) ^ 2 * ‖∇ w y‖ ^ 2) ^ β +
                (∫ y in Metric.ball 0 (2 * R), (w y) ^ 2) ^ β) := by
  have hp_sub := hp
  rw [isSubcritical_iff] at hp_sub
  have hp1 : 1 < p := hp_sub.1
  have hbelow := hp.isBelowSobolevConj_add_one
  rw [isBelowSobolevConj_iff] at hbelow
  let r : ℝ := if 3 ≤ N then 2 * (N : ℝ) / ((N : ℝ) - 2) else p + 2
  have hr_gt : p + 1 < r := by
    dsimp only [r]; split_ifs with h3
    · exact hbelow.2 h3
    · linarith
  have hr2 : 2 ≤ r := by linarith [hbelow.1]
  have hr_pos : 0 < r := by linarith
  have hrN : 3 ≤ N → r ≤ 2 * (N : ℝ) / ((N : ℝ) - 2) := fun h3 ↦ by simp [r, h3]
  let D : ℝ := r - (p + 1)
  have hD : 0 < D := sub_pos.mpr hr_gt
  let ε₃ : ℝ := min ((p - 1) / 2) (D / (2 * r))
  refine ⟨ε₃, ⟨lt_min (by linarith) (by positivity), min_le_left _ _⟩, fun {ε} hε {R} hR ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_p : ε ≤ (p - 1) / 2 := hε.2.trans (min_le_left _ _)
  have h2r_ε : ε * (2 * r) ≤ D :=
    (le_div_iff₀ (by positivity : 0 < 2 * r)).mp (hε.2.trans (min_le_right _ _))
  have hε_lt_D : ε < D := by nlinarith
  have hD_add_pos : 0 < D + ε := by linarith
  let β : ℝ := r * ε / (D + ε)
  let η : ℝ := (D - ε) / (D + ε)
  have hβ_pos : 0 < β := div_pos (mul_pos hr_pos hε_pos) hD_add_pos
  have hβ_lt : β < 1 := (div_lt_one hD_add_pos).mpr (by nlinarith)
  have hη_pos : 0 < η := div_pos (sub_pos.mpr hε_lt_D) hD_add_pos
  have hη_lt : η < 1 := (div_lt_one hD_add_pos).mpr (by linarith)
  have h1_sub_η : 1 - η = 2 * ε / (D + ε) := by dsimp only [η]; field_simp [hD_add_pos.ne']; ring
  have hr_one_sub_η : r * (1 - η) = 2 * β := by rw [h1_sub_η]; dsimp only [β]; ring
  obtain ⟨M_ψ, _, hψ_bds⟩ := exists_radialCutoff_deriv_bounds (N := N) hR
  obtain ⟨C_sob, hC_sob_pos, hsob⟩ := exists_compactSupport_sobolev_ball hN hR hr2 hrN
  let K : ℝ := max 2 (2 * M_ψ ^ 2)
  have hK_pos : 0 < K := lt_of_lt_of_le two_pos (le_max_left _ _)
  let C : ℝ := C_sob ^ (2 * β) * K ^ β
  refine ⟨β, ⟨hβ_pos, hβ_lt⟩, η, ⟨hη_pos, hη_lt⟩, C, by positivity, fun w hw ↦ ?_⟩
  let ψ := radialCutoff (N := N) R
  let u : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ψ y * w y
  let B : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 (2 * R)
  have hψ_cd : ContDiff ℝ 1 ψ := (contDiff_radialCutoff hR).of_le (by simp)
  have hu_cd : ContDiff ℝ 1 u := hψ_cd.mul hw
  have hu_supp : ∀ y, y ∉ B → u y = 0 := fun y hy ↦ by
    simp [u, ψ, radialCutoff_eq_zero_of_notMem_ball hR hy]
  have hp_minus : 0 < p + 1 - ε := by linarith
  have hp_plus : 0 < p + 1 + ε := by linarith
  have hexp_w : (p + 1 - ε) * η + r * (1 - η) = p + 1 + ε := by
    rw [h1_sub_η]; dsimp only [η, D]; field_simp [hD_add_pos.ne']; ring
  have hpt_interp : ∀ y, (ψ y) ^ 2 * |w y| ^ (p + 1 + ε) ≤
      (|w y| ^ (p + 1 - ε)) ^ η * (|u y| ^ r) ^ (1 - η) := fun y ↦ by
    rcases (radialCutoff_nonneg R y).eq_or_lt with hψ_z | hψ_pos
    · rw [show ψ y = 0 from hψ_z.symm, zero_pow two_ne_zero, zero_mul]
      exact mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (abs_nonneg _) _) _)
        (Real.rpow_nonneg (Real.rpow_nonneg (abs_nonneg _) _) _)
    · rcases eq_or_lt_of_le (abs_nonneg (w y)) with hw_z | hw_pos
      · rw [← hw_z, Real.zero_rpow hp_plus.ne', mul_zero]
        exact mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg le_rfl _) _)
          (Real.rpow_nonneg (Real.rpow_nonneg (abs_nonneg _) _) _)
      · have hψ_pow : (ψ y) ^ 2 ≤ (ψ y) ^ (r * (1 - η)) := by
          rw [← Real.rpow_two]
          exact Real.rpow_le_rpow_of_exponent_ge hψ_pos (radialCutoff_le_one R y)
            (by linarith [hr_one_sub_η, hβ_lt])
        have hw_pow : |w y| ^ (p + 1 + ε) =
            (|w y| ^ (p + 1 - ε)) ^ η * (|w y| ^ r) ^ (1 - η) := by
          rw [← Real.rpow_mul hw_pos.le, ← Real.rpow_mul hw_pos.le, ← Real.rpow_add hw_pos,
            hexp_w]
        have hu_pow : (ψ y) ^ (r * (1 - η)) * (|w y| ^ r) ^ (1 - η) = (|u y| ^ r) ^ (1 - η) := by
          dsimp only [u, ψ]
          rw [abs_mul, abs_of_pos hψ_pos, Real.mul_rpow hψ_pos.le hw_pos.le,
            Real.mul_rpow (Real.rpow_nonneg hψ_pos.le r) (Real.rpow_nonneg hw_pos.le r),
            ← Real.rpow_mul hψ_pos.le]
        calc (ψ y) ^ 2 * |w y| ^ (p + 1 + ε)
            ≤ (ψ y) ^ (r * (1 - η)) * ((|w y| ^ (p + 1 - ε)) ^ η * (|w y| ^ r) ^ (1 - η)) := by
              rw [hw_pow]; gcongr
          _ = (|w y| ^ (p + 1 - ε)) ^ η * ((ψ y) ^ (r * (1 - η)) * (|w y| ^ r) ^ (1 - η)) := by
              ring
          _ = (|w y| ^ (p + 1 - ε)) ^ η * (|u y| ^ r) ^ (1 - η) := by rw [hu_pow]
  let μB := volume.restrict B
  have : IsFiniteMeasure μB := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact measure_ball_lt_top⟩
  have h1_η_pos : 0 < 1 - η := sub_pos.mpr hη_lt
  have hpq_H : (1 / η).HolderConjugate (1 / (1 - η)) :=
    { inv_add_inv_eq_inv := by simp
      left_pos := by positivity
      right_pos := by positivity }
  let F : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (|w y| ^ (p + 1 - ε)) ^ η
  let G : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (|u y| ^ r) ^ (1 - η)
  have hF_cont : Continuous F :=
    ((continuous_abs.comp hw.continuous).rpow_const fun _ ↦ Or.inr hp_minus.le).rpow_const
      fun _ ↦ Or.inr hη_pos.le
  have hG_cont : Continuous G :=
    ((continuous_abs.comp hu_cd.continuous).rpow_const fun _ ↦ Or.inr hr_pos.le).rpow_const
      fun _ ↦ Or.inr h1_η_pos.le
  have hF_mem : MemLp F (ENNReal.ofReal (1 / η)) μB :=
    hF_cont.continuousOn.memLp_restrict_of_subset_isCompact (isCompact_closedBall 0 (2 * R))
      measurableSet_ball Metric.ball_subset_closedBall _
  have hG_mem : MemLp G (ENNReal.ofReal (1 / (1 - η))) μB :=
    hG_cont.continuousOn.memLp_restrict_of_subset_isCompact (isCompact_closedBall 0 (2 * R))
      measurableSet_ball Metric.ball_subset_closedBall _
  have hlhs_int : Integrable (fun y ↦ (ψ y) ^ 2 * |w y| ^ (p + 1 + ε)) volume :=
    ((hψ_cd.continuous.pow 2).mul
      ((continuous_abs.comp hw.continuous).rpow_const fun _ ↦
        Or.inr hp_plus.le)).integrable_of_hasCompactSupport
      (hasCompactSupport_of_zero_outside_ball R fun y hy ↦ by
        simp [ψ, radialCutoff_eq_zero_of_notMem_ball hR hy])
  have hlhs_eq : ∫ y, (ψ y) ^ 2 * |w y| ^ (p + 1 + ε) =
      ∫ y in B, (ψ y) ^ 2 * |w y| ^ (p + 1 + ε) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      simp [ψ, radialCutoff_eq_zero_of_notMem_ball hR hy]).symm
  have hFG_int : IntegrableOn (fun y ↦ F y * G y) B volume :=
    (hF_cont.mul hG_cont).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (2 * R)) |>.mono_set Metric.ball_subset_closedBall
  have hholder : ∫ y, (ψ y) ^ 2 * |w y| ^ (p + 1 + ε) ≤
      (∫ y in B, |w y| ^ (p + 1 - ε)) ^ η * (∫ y, |u y| ^ r) ^ (1 - η) := by
    rw [hlhs_eq]
    calc ∫ y in B, (ψ y) ^ 2 * |w y| ^ (p + 1 + ε)
        ≤ ∫ y in B, F y * G y :=
          setIntegral_mono_on hlhs_int.integrableOn hFG_int measurableSet_ball fun y _ ↦
            hpt_interp y
      _ ≤ (∫ y, F y ^ (1 / η) ∂μB) ^ (1 / (1 / η)) *
            (∫ y, G y ^ (1 / (1 - η)) ∂μB) ^ (1 / (1 / (1 - η))) :=
          integral_mul_le_Lp_mul_Lq_of_nonneg hpq_H
            (ae_of_all _ fun y ↦ by dsimp only [F]; positivity)
            (ae_of_all _ fun y ↦ by dsimp only [G]; positivity) hF_mem hG_mem
      _ = (∫ y in B, |w y| ^ (p + 1 - ε)) ^ η * (∫ y, |u y| ^ r) ^ (1 - η) := by
          rw [one_div_one_div, one_div_one_div]
          congr 2
          · refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
            dsimp only [F]
            rw [← Real.rpow_mul (Real.rpow_nonneg (abs_nonneg _) _),
              mul_one_div_cancel hη_pos.ne', Real.rpow_one]
          · have hu_B : ∫ y in B, |u y| ^ r = ∫ y, |u y| ^ r :=
              setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
                rw [hu_supp y hy, abs_zero, Real.zero_rpow hr_pos.ne']
            rw [← hu_B]
            refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
            dsimp only [G]
            rw [← Real.rpow_mul (Real.rpow_nonneg (abs_nonneg _) _),
              mul_one_div_cancel h1_η_pos.ne', Real.rpow_one]
  have hu_r_int_nn : 0 ≤ ∫ y, |u y| ^ r :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r
  have hgrad_u_nn : 0 ≤ ∫ y, ‖∇ u y‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hsob_u : (∫ y, |u y| ^ r) ^ (1 - η) ≤ C_sob ^ (2 * β) * (∫ y, ‖∇ u y‖ ^ 2) ^ β := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hu_r_int_nn _)
      (hsob u hu_cd hu_supp) (by positivity : 0 ≤ 2 * β)
    rw [← Real.rpow_mul hu_r_int_nn, show 1 / r * (2 * β) = 1 - η by
      rw [← hr_one_sub_η]; field_simp [hr_pos.ne'],
      Real.mul_rpow hC_sob_pos.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hgrad_u_nn, show (1 / 2 : ℝ) * (2 * β) = β by ring] at hpow
    exact hpow
  set I₁ : ℝ := ∫ y, (ψ y) ^ 2 * ‖∇ w y‖ ^ 2
  set I₂ : ℝ := ∫ y in B, (w y) ^ 2
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ by positivity
  have hI₂_nn : 0 ≤ I₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hgrad_int_le : ∫ y, ‖∇ u y‖ ^ 2 ≤ K * (I₁ + I₂) :=
    integral_norm_gradient_radialCutoff_mul_sq_le hR (fun y ↦ (hψ_bds y).2.1) hw
  have hgrad_beta : (∫ y, ‖∇ u y‖ ^ 2) ^ β ≤ K ^ β * (I₁ ^ β + I₂ ^ β) :=
    calc (∫ y, ‖∇ u y‖ ^ 2) ^ β
        ≤ (K * (I₁ + I₂)) ^ β := Real.rpow_le_rpow hgrad_u_nn hgrad_int_le hβ_pos.le
      _ = K ^ β * (I₁ + I₂) ^ β := Real.mul_rpow hK_pos.le (add_nonneg hI₁_nn hI₂_nn)
      _ ≤ K ^ β * (I₁ ^ β + I₂ ^ β) :=
          mul_le_mul_of_nonneg_left (rpow_add_le_add_rpow hI₁_nn hI₂_nn hβ_pos hβ_lt)
            (Real.rpow_nonneg hK_pos.le β)
  set J : ℝ := (∫ y in B, |w y| ^ (p + 1 - ε)) ^ η
  have hJ_nn : 0 ≤ J :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  calc ∫ y, (ψ y) ^ 2 * |w y| ^ (p + 1 + ε)
      ≤ J * (∫ y, |u y| ^ r) ^ (1 - η) := hholder
    _ ≤ J * (C_sob ^ (2 * β) * (∫ y, ‖∇ u y‖ ^ 2) ^ β) :=
        mul_le_mul_of_nonneg_left hsob_u hJ_nn
    _ ≤ J * (C_sob ^ (2 * β) * (K ^ β * (I₁ ^ β + I₂ ^ β))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hgrad_beta (Real.rpow_nonneg hC_sob_pos.le _)) hJ_nn
    _ = C * J * (I₁ ^ β + I₂ ^ β) := by dsimp only [C]; ring

/-! ### Part 3: Euclidean ball Sobolev embedding -/

/-- Subcritical Sobolev embedding $H^1(B_R) \hookrightarrow L^r(B_R)$ on Euclidean balls in all
dimensions $N \ge 0$ for $R > 0$ and $r$ satisfying `IsBelowSobolevConj N r`. -/
theorem exists_ball_h1_sobolev_le {N : ℕ} {R r : ℝ} (hR : 0 < R)
    (hr : IsBelowSobolevConj N r) :
    ∃ C > 0, ∀ w : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 w →
      (∫ y in Metric.ball 0 R, |w y| ^ r) ^ (1 / r) ≤
        C * Real.sqrt (∫ y in Metric.ball 0 R, (‖∇ w y‖ ^ 2 + (w y) ^ 2)) := by
  rw [isBelowSobolevConj_iff] at hr
  have hr_pos : 0 < r := by linarith [hr.1]
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · let B0 : Set (EuclideanSpace ℝ (Fin 0)) := Metric.ball 0 R
    have hB0_pos : 0 < volume.real B0 :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hR).ne' measure_ball_lt_top.ne
    let V : ℝ := volume.real B0
    let C : ℝ := V ^ (1 / r) / Real.sqrt V
    have hsqrt_pos : 0 < Real.sqrt V := Real.sqrt_pos.mpr hB0_pos
    refine ⟨C, by positivity, fun w _ ↦ ?_⟩
    have hw_eq : ∀ y : EuclideanSpace ℝ (Fin 0), w y = w 0 :=
      fun y ↦ congrArg w (Subsingleton.elim y 0)
    have hgw_eq : ∀ y : EuclideanSpace ℝ (Fin 0), ‖∇ w y‖ = 0 :=
      fun y ↦ by rw [Subsingleton.elim (∇ w y) 0, norm_zero]
    have hint1 : ∫ y in B0, |w y| ^ r = V * |w 0| ^ r := by
      simp_rw [hw_eq]; rw [setIntegral_const, smul_eq_mul]
    have hint2 : ∫ y in B0, (‖∇ w y‖ ^ 2 + (w y) ^ 2) = V * (w 0) ^ 2 := by
      simp_rw [hgw_eq, hw_eq, zero_pow two_ne_zero, zero_add]
      rw [setIntegral_const, smul_eq_mul]
    rw [hint1, hint2, Real.mul_rpow hB0_pos.le (Real.rpow_nonneg (abs_nonneg _) r),
      ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hr_pos.ne', Real.rpow_one,
      Real.sqrt_mul hB0_pos.le, Real.sqrt_sq_eq_abs]
    dsimp only [C, V]
    exact le_of_eq (by field_simp [hsqrt_pos.ne'])
  · let E' := EuclideanSpace ℝ (Fin (N - 1))
    let X := WithLp 2 (ℝ × E')
    let e : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] X := TauCeti.PDE.euclideanSplitEquiv hN_pos
    have hfin : finrank ℝ X = N := by
      rw [← e.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
    let Ω : TopologicalSpace.Opens X := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    have hLip : (Ω : Set X).IsLipschitzDomainWith 1 :=
      TauCeti.isLipschitzDomainWith_ball 0 hR one_pos
    have hBd : Bornology.IsBounded (Ω : Set X) := Metric.isBounded_ball
    have hgap_real : (2 : ℝ)⁻¹ < r⁻¹ + (N : ℝ)⁻¹ := by
      have hr_inv : 0 < r⁻¹ := inv_pos.mpr hr_pos
      rcases (by omega : N = 1 ∨ N = 2 ∨ 3 ≤ N) with h1 | h2 | h3
      · subst h1; norm_num; linarith
      · subst h2; norm_num; exact hr_pos
      · have hN_cast : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
        have hNm : (0 : ℝ) < (N : ℝ) - 2 := by
          have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h3
          linarith
        have hinv : (2 * (N : ℝ) / ((N : ℝ) - 2))⁻¹ < r⁻¹ :=
          (inv_lt_inv₀ (by positivity) hr_pos).mpr (hr.2 h3)
        have hid : (2 : ℝ)⁻¹ = (2 * (N : ℝ) / ((N : ℝ) - 2))⁻¹ + (N : ℝ)⁻¹ := by
          field_simp [hN_cast.ne', hNm.ne']; ring
        linarith
    have hps : (2 : ℝ≥0∞)⁻¹ < (ENNReal.ofReal r)⁻¹ + (finrank ℝ X : ℝ≥0∞)⁻¹ := by
      rw [hfin]
      have hN_cast : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have h2_eq : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2 : ℝ)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      have hr_eq : (ENNReal.ofReal r)⁻¹ = ENNReal.ofReal r⁻¹ :=
        (ENNReal.ofReal_inv_of_pos hr_pos).symm
      have hN_eq : (N : ℝ≥0∞)⁻¹ = ENNReal.ofReal (N : ℝ)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos hN_cast, ENNReal.ofReal_natCast]
      rw [h2_eq, hr_eq, hN_eq, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hgap_real
    obtain ⟨C₀, hC₀⟩ :=
      TauCeti.W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomainWith
        (p := 2) (s := ENNReal.ofReal r) ENNReal.ofReal_ne_top hps hLip hBd
    let C : ℝ := (C₀ : ℝ) + 1
    refine ⟨C, by positivity, fun w hw ↦ ?_⟩
    let v : X → ℝ := w ∘ e.symm
    have hv : ContDiff ℝ 1 v := hw.comp e.symm.contDiff
    obtain ⟨U, hval, hgrad⟩ :=
      TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
        (mu := volume) (Omega := Ω) (p := 2) isOpen_univ hv.contDiffOn
        (isCompact_closedBall (0 : X) R) Metric.ball_subset_closedBall (subset_univ _)
    have he_ball : e.symm ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R =
        Metric.ball (0 : X) R := by ext z; simp
    have hnorm_gv : ∀ z : X, ‖∇ v z‖ = ‖∇ w (e.symm z)‖ := fun z ↦ by
      rw [norm_gradient_eq_norm_fderiv, norm_gradient_eq_norm_fderiv]
      have hfd : fderiv ℝ v z =
          (fderiv ℝ w (e.symm z)).comp e.symm.toContinuousLinearMap :=
        ((hw.differentiable one_ne_zero (e.symm z)).hasFDerivAt.comp z
          e.symm.toContinuousLinearMap.hasFDerivAt).fderiv
      rw [hfd]
      refine le_antisymm
        (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ by
          simpa [e.symm.norm_map] using (fderiv ℝ w (e.symm z)).le_opNorm (e.symm u))
        (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
          simpa [e.norm_map] using
            ((fderiv ℝ w (e.symm z)).comp e.symm.toContinuousLinearMap).le_opNorm (e y))
    have hv_mem : MemLp v (ENNReal.ofReal r) (volume.restrict (Ω : Set X)) :=
      hv.continuous.continuousOn.memLp_restrict_of_subset_isCompact
        (isCompact_closedBall (0 : X) R) measurableSet_ball Metric.ball_subset_closedBall _
    have hlhs_eq : (eLpNorm (TauCeti.W1p.value U) (ENNReal.ofReal r)
        (volume.restrict (Ω : Set X))).toReal =
        (∫ y in Metric.ball 0 R, |w y| ^ r) ^ (1 / r) := by
      rw [eLpNorm_congr_ae hval, toReal_eLpNorm_eq_integral_rpow hr_pos hv_mem]
      congr 1
      change ∫ z in Metric.ball (0 : X) R, |w (e.symm z)| ^ r = _
      rw [← he_ball]
      exact e.symm.measurePreserving.setIntegral_preimage_emb
        e.symm.toHomeomorph.measurableEmbedding (fun y ↦ |w y| ^ r) _
    have hint_gw2 : IntegrableOn (fun y ↦ ‖∇ w y‖ ^ 2) (Metric.ball 0 R) volume :=
      ((continuous_norm.comp ((toDual ℝ _).symm.continuous.comp
        (hw.continuous_fderiv one_ne_zero))).pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R) |>.mono_set Metric.ball_subset_closedBall
    have hint_w2 : IntegrableOn (fun y ↦ (w y) ^ 2) (Metric.ball 0 R) volume :=
      (hw.continuous.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R) |>.mono_set Metric.ball_subset_closedBall
    have hnormU : ‖U‖ =
        Real.sqrt (∫ y in Metric.ball 0 R, (‖∇ w y‖ ^ 2 + (w y) ^ 2)) := by
      have hsq := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq U
      rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq U,
        ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq U] at hsq
      have hv2_eq : ∫ z in (Ω : Set X), (TauCeti.W1p.value U z) ^ 2 =
          ∫ y in Metric.ball 0 R, (w y) ^ 2 := by
        calc ∫ z in (Ω : Set X), (TauCeti.W1p.value U z) ^ 2
            = ∫ z in (Ω : Set X), (v z) ^ 2 :=
              integral_congr_ae (hval.mono fun z hz ↦ by dsimp only; rw [hz])
          _ = ∫ z in e.symm ⁻¹' Metric.ball 0 R, (w (e.symm z)) ^ 2 := by
              rw [show (Ω : Set X) = Metric.ball 0 R from rfl, ← he_ball]; rfl
          _ = ∫ y in Metric.ball 0 R, (w y) ^ 2 :=
              e.symm.measurePreserving.setIntegral_preimage_emb
                e.symm.toHomeomorph.measurableEmbedding (fun y ↦ (w y) ^ 2) _
      have hg2_eq : ∫ z in (Ω : Set X), ‖TauCeti.W1p.gradient U z‖ ^ 2 =
          ∫ y in Metric.ball 0 R, ‖∇ w y‖ ^ 2 := by
        calc ∫ z in (Ω : Set X), ‖TauCeti.W1p.gradient U z‖ ^ 2
            = ∫ z in (Ω : Set X), ‖∇ v z‖ ^ 2 :=
              integral_congr_ae (hgrad.mono fun z hz ↦ by dsimp only; rw [hz])
          _ = ∫ z in e.symm ⁻¹' Metric.ball 0 R, ‖∇ w (e.symm z)‖ ^ 2 := by
              rw [show (Ω : Set X) = Metric.ball 0 R from rfl]
              calc ∫ z in Metric.ball (0 : X) R, ‖∇ v z‖ ^ 2
                  = ∫ z in Metric.ball (0 : X) R, ‖∇ w (e.symm z)‖ ^ 2 :=
                    setIntegral_congr_fun measurableSet_ball fun z _ ↦ by rw [hnorm_gv z]
                _ = ∫ z in e.symm ⁻¹' Metric.ball 0 R, ‖∇ w (e.symm z)‖ ^ 2 := by rw [← he_ball]
          _ = ∫ y in Metric.ball 0 R, ‖∇ w y‖ ^ 2 :=
              e.symm.measurePreserving.setIntegral_preimage_emb
                e.symm.toHomeomorph.measurableEmbedding (fun y ↦ ‖∇ w y‖ ^ 2) _
      rw [hv2_eq, hg2_eq, add_comm, ← integral_add hint_gw2 hint_w2] at hsq
      rw [← Real.sqrt_sq (norm_nonneg U), hsq]
    have htoReal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top) (hC₀ U)
    rw [hlhs_eq, ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm, hnormU] at htoReal
    exact htoReal.trans (by
      dsimp only [C]
      nlinarith [Real.sqrt_nonneg (∫ y in Metric.ball 0 R, (‖∇ w y‖ ^ 2 + (w y) ^ 2))])

/-! ### Part 4: Discrete $\mathbb{Z}^N$ Gaussian-cube covering -/

private def latticeVec {N : ℕ} (k : Fin N → ℤ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦ (k i : ℝ)

private def unitCube {N : ℕ} (k : Fin N → ℤ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {y | ∀ i : Fin N, (k i : ℝ) - 1 / 2 ≤ y.ofLp i ∧ y.ofLp i < (k i : ℝ) + 1 / 2}

private lemma measurableSet_unitCube {N : ℕ} (k : Fin N → ℤ) :
    MeasurableSet (unitCube k) := by
  have h_eq : unitCube k = ⋂ i : Fin N,
      ({y : EuclideanSpace ℝ (Fin N) | (k i : ℝ) - 1 / 2 ≤ y.ofLp i} ∩
        {y : EuclideanSpace ℝ (Fin N) | y.ofLp i < (k i : ℝ) + 1 / 2}) := by
    ext y; simp [unitCube, forall_and]
  rw [h_eq]
  refine MeasurableSet.iInter fun i ↦ ?_
  have hc : Continuous (fun y : EuclideanSpace ℝ (Fin N) ↦ y.ofLp i) :=
    (EuclideanSpace.proj i).continuous
  exact (isClosed_le continuous_const hc).measurableSet.inter
    (isOpen_lt hc continuous_const).measurableSet

private lemma pairwise_disjoint_unitCube (N : ℕ) :
    Pairwise (Function.onFun Disjoint (unitCube (N := N))) := by
  intro k₁ k₂ hne
  change Disjoint (unitCube k₁) (unitCube k₂)
  rw [Set.disjoint_left]
  intro y hy1 hy2
  apply hne; ext i
  have hlt1 : (k₁ i : ℝ) < (k₂ i : ℝ) + 1 := by linarith [(hy1 i).1, (hy2 i).2]
  have hlt2 : (k₂ i : ℝ) < (k₁ i : ℝ) + 1 := by linarith [(hy2 i).1, (hy1 i).2]
  have hz1 : k₁ i < k₂ i + 1 := by exact_mod_cast hlt1
  have hz2 : k₂ i < k₁ i + 1 := by exact_mod_cast hlt2
  omega

private lemma iUnion_unitCube_eq_univ (N : ℕ) :
    (⋃ k : Fin N → ℤ, unitCube k) = Set.univ := by
  ext y
  simp only [mem_iUnion, mem_univ, iff_true]
  refine ⟨fun i ↦ ⌊y.ofLp i + 1 / 2⌋, fun i ↦
    ⟨by linarith [Int.floor_le (y.ofLp i + 1 / 2)],
      by linarith [Int.lt_floor_add_one (y.ofLp i + 1 / 2)]⟩⟩

private lemma integrable_exp_neg_div_eight_cov {N : ℕ} :
    Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ Real.exp (-‖y‖ ^ 2 / 8)) := by
  refine (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin N)) (b := (1 / 8 : ℂ)) (by norm_num) 0 0).norm.congr
    (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hcoe : -(1 / 8 : ℂ) * (‖y‖ : ℂ) ^ 2 + 0 * (⟪(0 : EuclideanSpace ℝ (Fin N)), y⟫ : ℂ) =
      ((-‖y‖ ^ 2 / 8 : ℝ) : ℂ) := by push_cast; ring
  rw [Complex.norm_exp, hcoe, Complex.ofReal_re]

/-- Discrete $\mathbb{Z}^N$ Gaussian-cube covering bound: for every $N \ge 0$ and $r \ge 1$, with
$R_{\mathrm{cov}} = \sqrt{N}/2 + 1$, there exists $C_{\mathrm{cov}} > 0$ depending only on $N$ such
that any continuous $g : \mathbb{R}^N \to \mathbb{R}$ with translation-uniform $L^r$ integral bound
$M \ge 0$ on balls of radius $R_{\mathrm{cov}}$ is $\rho$-integrable in $L^r$ with
$\int |g|^r \rho \le C_{\mathrm{cov}} M$. -/
theorem exists_gaussianWeight_integral_le_of_uniform_ball_bound {N : ℕ} {r : ℝ}
    (hr : 1 ≤ r) :
    let R_cov : ℝ := Real.sqrt (N : ℝ) / 2 + 1
    ∃ C_cov > 0, ∀ (g : EuclideanSpace ℝ (Fin N) → ℝ), Continuous g →
      ∀ {M : ℝ}, 0 ≤ M →
        (∀ z : EuclideanSpace ℝ (Fin N),
          ∫ y in Metric.ball 0 R_cov, |g (y + z)| ^ r ≤ M) →
        Integrable (fun y ↦ |g y| ^ r * gaussianWeight y) ∧
          ∫ y, |g y| ^ r * gaussianWeight y ≤ C_cov * M := by
  intro R_cov
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hsub_ball : ∀ k : Fin N → ℤ,
      unitCube k ⊆ Metric.ball (latticeVec k) R_cov := fun k y hy ↦ by
    rw [mem_ball, dist_eq_norm]
    have hsq : ‖y - latticeVec k‖ ^ 2 ≤ (Real.sqrt (N : ℝ) / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, div_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      calc ∑ i : Fin N, ‖(y - latticeVec k).ofLp i‖ ^ 2
          ≤ ∑ _i : Fin N, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              change |y.ofLp i - (k i : ℝ)| ^ 2 ≤ 1 / 4
              have habs : |y.ofLp i - (k i : ℝ)| ≤ 1 / 2 :=
                abs_le.mpr ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩
              exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by norm_num)
        _ = (N : ℝ) / 2 ^ 2 := by simp; ring
    have hle : ‖y - latticeVec k‖ ≤ Real.sqrt (N : ℝ) / 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    dsimp only [R_cov]; linarith
  have hball_sub_Q0 : Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2) ⊆ unitCube 0 := by
    intro y hy i
    rw [mem_ball_zero_iff] at hy
    have hcoord_sq : |y.ofLp i| ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa only [Real.norm_eq_abs] using
        Finset.single_le_sum (f := fun j : Fin N ↦ ‖y.ofLp j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hlt : |y.ofLp i| < 1 / 2 :=
      ((Real.sqrt_sq (abs_nonneg _) ▸ Real.sqrt_sq (norm_nonneg y) ▸
        Real.sqrt_le_sqrt hcoord_sq) : |y.ofLp i| ≤ ‖y‖).trans_lt hy
    change ((0 : Fin N → ℤ) i : ℝ) - 1 / 2 ≤ y.ofLp i ∧
      y.ofLp i < ((0 : Fin N → ℤ) i : ℝ) + 1 / 2
    simp only [Pi.zero_apply, Int.cast_zero, zero_sub, zero_add]
    exact ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2⟩
  have hvol_Q0_pos : 0 < volume (unitCube (0 : Fin N → ℤ)) :=
    (Metric.measure_ball_pos volume 0 (by norm_num : (0 : ℝ) < 1 / 2)).trans_le
      (measure_mono hball_sub_Q0)
  have hvol_Q0_lt : volume (unitCube (0 : Fin N → ℤ)) < (⊤ : ℝ≥0∞) :=
    (measure_mono (hsub_ball 0)).trans_lt measure_ball_lt_top
  let V₀ : ℝ := volume.real (unitCube (0 : Fin N → ℤ))
  have hV₀_pos : 0 < V₀ := ENNReal.toReal_pos hvol_Q0_pos.ne' hvol_Q0_lt.ne
  have hvol_Qk : ∀ k : Fin N → ℤ, volume.real (unitCube k) = V₀ := fun k ↦ by
    have hpre : (fun u : EuclideanSpace ℝ (Fin N) ↦ u + latticeVec k) ⁻¹' unitCube k =
        unitCube 0 := by
      ext u
      simp only [mem_preimage, unitCube, Set.mem_ofPred_eq, Pi.zero_apply, Int.cast_zero,
        zero_sub, zero_add]
      refine forall_congr' fun i ↦ ?_
      change (k i : ℝ) - 1 / 2 ≤ u.ofLp i + (k i : ℝ) ∧
        u.ofLp i + (k i : ℝ) < (k i : ℝ) + 1 / 2 ↔ _
      constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
    simp only [V₀, Measure.real_def, ← hpre, measure_preimage_add_right]
  let G : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ Real.exp (-‖y‖ ^ 2 / 8)
  have hG_int : Integrable G volume := integrable_exp_neg_div_eight_cov
  let I_G : ℝ := ∫ y, G y
  have hI_G_nn : 0 ≤ I_G := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  let C_cov : ℝ := Real.exp ((N : ℝ) / 4) / V₀ * I_G + 1
  refine ⟨C_cov, by positivity, fun g hg {M} hM hM_ball ↦ ?_⟩
  have hρ_Qk : ∀ (k : Fin N → ℤ), ∀ y ∈ unitCube k,
      gaussianWeight y ≤ Real.exp ((N : ℝ) / 4) / V₀ * ∫ y' in unitCube k, G y' := by
    intro k y hy
    have hpt : ∀ y' ∈ unitCube k, gaussianWeight y ≤ Real.exp ((N : ℝ) / 4) * G y' := by
      intro y' hy'
      have hdiff_sq : ‖y' - y‖ ^ 2 ≤ (N : ℝ) := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin N, ‖(y' - y).ofLp i‖ ^ 2
            ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
                change |y'.ofLp i - y.ofLp i| ^ 2 ≤ 1
                have habs : |y'.ofLp i - y.ofLp i| ≤ 1 :=
                  abs_le.mpr ⟨by linarith [(hy i).2, (hy' i).1], by linarith [(hy' i).2, (hy i).1]⟩
                exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (one_pow 2)
          _ = (N : ℝ) := by simp
      have htri : ‖y'‖ ≤ ‖y‖ + ‖y' - y‖ := by
        simpa [add_sub_cancel] using norm_add_le y (y' - y)
      have hsq2 : ‖y'‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * ‖y' - y‖ ^ 2 := by
        have h1 : ‖y'‖ ^ 2 ≤ (‖y‖ + ‖y' - y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have h2 : 0 ≤ (‖y‖ - ‖y' - y‖) ^ 2 := sq_nonneg _
        nlinarith
      rw [gaussianWeight_def]; dsimp only [G]; rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hvol_lt_k : volume (unitCube k) < (⊤ : ℝ≥0∞) :=
      (measure_mono (hsub_ball k)).trans_lt measure_ball_lt_top
    have hint_le : ∫ _y' in unitCube k, gaussianWeight y ≤
        ∫ y' in unitCube k, Real.exp ((N : ℝ) / 4) * G y' :=
      setIntegral_mono_on (integrableOn_const hvol_lt_k.ne)
        ((hG_int.const_mul _).integrableOn) (measurableSet_unitCube k) hpt
    rw [setIntegral_const, smul_eq_mul, hvol_Qk k, integral_const_mul] at hint_le
    rw [div_mul_eq_mul_div, le_div_iff₀ hV₀_pos, mul_comm]
    exact hint_le
  let F : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ |g y| ^ r * gaussianWeight y
  have hgr_cont : Continuous (fun y ↦ |g y| ^ r) :=
    (continuous_abs.comp hg).rpow_const fun _ ↦ Or.inr hr_pos.le
  have hF_cont : Continuous F := hgr_cont.mul contDiff_gaussianWeight.continuous
  let α : ℝ := M * (Real.exp ((N : ℝ) / 4) / V₀)
  have hα_nn : 0 ≤ α := by dsimp only [α]; positivity
  have hcell_le : ∀ k : Fin N → ℤ,
      ∫⁻ y in unitCube k, ENNReal.ofReal (F y) ≤
        ENNReal.ofReal α * ∫⁻ y' in unitCube k, ENNReal.ofReal (G y') := fun k ↦ by
    let c_k : ℝ := Real.exp ((N : ℝ) / 4) / V₀ * ∫ y' in unitCube k, G y'
    have hc_k_nn : 0 ≤ c_k :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    have hball_int : IntegrableOn (fun y ↦ |g y| ^ r) (Metric.ball (latticeVec k) R_cov) volume :=
      hgr_cont.continuousOn.integrableOn_compact
        (isCompact_closedBall (latticeVec k) R_cov) |>.mono_set Metric.ball_subset_closedBall
    have hshift_ball : ∫ y in Metric.ball (latticeVec k) R_cov, |g y| ^ r ≤ M := by
      let tr := MeasurableEquiv.addRight (latticeVec k)
      have hpre : (fun x : EuclideanSpace ℝ (Fin N) ↦ x + latticeVec k) ⁻¹'
          Metric.ball (latticeVec k) R_cov = Metric.ball 0 R_cov := by
        ext u; simp [mem_ball, dist_eq_norm]
      have heq := (measurePreserving_add_right volume (latticeVec k)).setIntegral_preimage_emb
        tr.measurableEmbedding (fun y ↦ |g y| ^ r) (Metric.ball (latticeVec k) R_cov)
      change ∫ x in (fun x ↦ x + latticeVec k) ⁻¹' Metric.ball (latticeVec k) R_cov,
        |g (x + latticeVec k)| ^ r = _ at heq
      rw [hpre] at heq
      exact heq ▸ hM_ball (latticeVec k)
    calc ∫⁻ y in unitCube k, ENNReal.ofReal (F y)
        ≤ ∫⁻ y in unitCube k, ENNReal.ofReal c_k * ENNReal.ofReal (|g y| ^ r) :=
          setLIntegral_mono' (measurableSet_unitCube k) fun y hy ↦ by
            rw [← ENNReal.ofReal_mul hc_k_nn]
            refine ENNReal.ofReal_le_ofReal ?_
            dsimp only [F]; rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (hρ_Qk k y hy) (Real.rpow_nonneg (abs_nonneg _) r)
      _ = ENNReal.ofReal c_k * ∫⁻ y in unitCube k, ENNReal.ofReal (|g y| ^ r) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal c_k *
            ∫⁻ y in Metric.ball (latticeVec k) R_cov, ENNReal.ofReal (|g y| ^ r) := by
          gcongr; exact hsub_ball k
      _ = ENNReal.ofReal c_k *
            ENNReal.ofReal (∫ y in Metric.ball (latticeVec k) R_cov, |g y| ^ r) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hball_int
            (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r)]
      _ ≤ ENNReal.ofReal c_k * ENNReal.ofReal M := by gcongr
      _ = ENNReal.ofReal α * ∫⁻ y' in unitCube k, ENNReal.ofReal (G y') := by
          rw [← ofReal_integral_eq_lintegral_ofReal hG_int.integrableOn
            (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
            ← ENNReal.ofReal_mul hc_k_nn, ← ENNReal.ofReal_mul hα_nn]
          dsimp only [c_k, α]; congr 1; ring
  have htotal_le : ∫⁻ y, ENNReal.ofReal (F y) ≤ ENNReal.ofReal (C_cov * M) := by
    have hunion := iUnion_unitCube_eq_univ N
    calc ∫⁻ y, ENNReal.ofReal (F y)
        = ∫⁻ y in ⋃ k : Fin N → ℤ, unitCube k, ENNReal.ofReal (F y) := by
          rw [hunion, Measure.restrict_univ]
      _ = ∑' k : Fin N → ℤ, ∫⁻ y in unitCube k, ENNReal.ofReal (F y) :=
          lintegral_iUnion measurableSet_unitCube (pairwise_disjoint_unitCube N) _
      _ ≤ ∑' k : Fin N → ℤ, ENNReal.ofReal α * ∫⁻ y' in unitCube k, ENNReal.ofReal (G y') :=
          tsum_le_tsum hcell_le
      _ = ENNReal.ofReal α * ∑' k : Fin N → ℤ, ∫⁻ y' in unitCube k, ENNReal.ofReal (G y') :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal α * ∫⁻ y', ENNReal.ofReal (G y') := by
          rw [← lintegral_iUnion measurableSet_unitCube (pairwise_disjoint_unitCube N),
            hunion, Measure.restrict_univ]
      _ = ENNReal.ofReal (α * I_G) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hG_int
            (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), ← ENNReal.ofReal_mul hα_nn]
      _ ≤ ENNReal.ofReal (C_cov * M) := by
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [α, C_cov]; nlinarith
  have hF_nn : ∀ y, 0 ≤ F y := fun y ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) r) (gaussianWeight_pos y).le
  have hF_int : Integrable F volume :=
    (lintegral_ofReal_ne_top_iff_integrable hF_cont.aestronglyMeasurable
      (ae_of_all _ hF_nn)).mp (htotal_le.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hF_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hF_int (ae_of_all _ hF_nn)] at htotal_le
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htotal_le

/-! ### Part 5: Bochner Cazenave–Lions similarity bridge on balls -/

/-- Bochner-integral Cazenave–Lions space–time interpolation on Euclidean balls for similarity
solutions $w_{x_0, T}$: for $N \ge 0$, $p > 1$, $a \in \mathbb{R}$, $R > 0$, $q \ge 2$,
$\beta > 2$, and $2 \le \mathrm{lam} < \beta - (\beta - 2)/(q + 1)$, there exists $C > 0$
independent of $(T, u, x_0, s_0, t)$ bounding $\|w(t)\|_{L^{\mathrm{lam}}(B_R)}$ across
$t \in [s_0, s_0 + 1]$ in terms of $\|w\|_{L^{\beta q}([s_0, s_0 + 1]; L^\beta(B_R))}$ and
$\|\partial_s w\|_{L^2([s_0, s_0 + 1]; L^2(B_R))}$. -/
theorem exists_similarity_cazenaveLions_ball {N : ℕ} {p : ℝ} (hp : 1 < p) (a : ℝ)
    {R q β lam : ℝ} (hR : 0 < R) (hq : 2 ≤ q) (hβ : 2 < β) (hlam2 : 2 ≤ lam)
    (hlam : lam < β - (β - 2) / (q + 1)) :
    ∃ C > 0, ∀ {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
      IsSemilinearHeatBlowUpSol N p a T u →
      ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s₀ : ℝ},
        0 < s₀ → -Real.log T < s₀ →
        ∀ {t : ℝ}, t ∈ Icc s₀ (s₀ + 1) →
          let w := similarityTransform p a T x₀ u
          (∫ y in Metric.ball 0 R, |w t y| ^ lam) ^ (1 / lam) ≤
            C * ((∫ τ in Icc s₀ (s₀ + 1),
                  (∫ y in Metric.ball 0 R, |w τ y| ^ β) ^ q) ^ (1 / (β * q)) +
                (∫ τ in Icc s₀ (s₀ + 1),
                  ∫ y in Metric.ball 0 R, (deriv (fun r ↦ w r y) τ) ^ 2) ^ (1 / 2 : ℝ)) := by
  have hα : 1 < β * q := by nlinarith
  have hβ1 : 1 < β := by linarith
  have hβ_pos : 0 < β := by linarith
  have hlam_pos : 0 < lam := by linarith
  have hcl_exp : MeasureTheory.cazenaveLionsExponent (β * q) β 2 2 =
      β - (β - 2) / (q + 1) := by
    rw [mul_comm β q]
    exact MeasureTheory.cazenaveLionsExponent_of_gamma_two_delta_two (by linarith) hβ_pos.ne'
  have hlam_lt : lam < MeasureTheory.cazenaveLionsExponent (β * q) β 2 2 := hcl_exp ▸ hlam
  obtain ⟨C, hC_pos, hCL⟩ := MeasureTheory.exists_cazenaveLions_bound_ball N R
    hα hβ1 one_lt_two one_lt_two hβ.le hlam_pos hlam_lt
  refine ⟨C, hC_pos, fun {T u} hu x₀ {s₀} hs₀ hsT {t} ht ↦ ?_⟩
  intro w
  let dw : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun τ y ↦ deriv (fun r ↦ w r y) τ
  let B_R : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 R
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin N))).restrict B_R
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact measure_ball_lt_top⟩
  let J : Set ℝ := Icc s₀ (s₀ + 1)
  have : IsFiniteMeasure (volume.restrict J) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  obtain ⟨B, hB_pos, hB_all⟩ := exists_subslab_bounds_similarityTransform hp hu
    hs₀ hsT (by linarith : s₀ ≤ s₀ + 1)
  obtain ⟨hbd, hcw, _, _, hcdw⟩ := hB_all x₀
  have hprod_eq : (volume.restrict J).prod μ = volume.restrict (J ×ˢ B_R) :=
    Measure.prod_restrict J B_R
  have hJB_meas : MeasurableSet (J ×ˢ B_R) := measurableSet_Icc.prod measurableSet_ball
  have hw_meas : AEStronglyMeasurable (Function.uncurry w) ((volume.restrict J).prod μ) := by
    rw [hprod_eq]
    exact (hcw.mono (prod_mono_right (subset_univ B_R))).aestronglyMeasurable hJB_meas
  have hdw_meas : AEStronglyMeasurable (Function.uncurry dw) ((volume.restrict J).prod μ) := by
    rw [hprod_eq]
    exact (hcdw.mono (prod_mono_right (subset_univ B_R))).aestronglyMeasurable hJB_meas
  have hw_t_meas : ∀ τ ∈ J, AEStronglyMeasurable (w τ) μ := fun τ hτ ↦
    (contDiff_three_similarityTransform hp x₀ hu
      (hsT.trans_le hτ.1)).continuous.aestronglyMeasurable
  have hftc := MeasureTheory.ftc_of_hasDerivAt_continuousOn (μ := μ) (t₀ := s₀) (v := w) (dv := dw)
    (ae_of_all _ fun y τ hτ ↦ (hasDerivAt_similarityTransform hp x₀ hu
      (hs₀.trans_le hτ.1) (hsT.trans_le hτ.1) y).differentiableAt.hasDerivAt)
    (ae_of_all _ fun y ↦ hcdw.comp (continuous_id.prodMk continuous_const).continuousOn
      fun τ hτ ↦ ⟨hτ, mem_univ y⟩)
  have hw_mem_all : ∀ τ ∈ J, MemLp (w τ) (ENNReal.ofReal β) μ := fun τ hτ ↦
    MemLp.of_bound (hw_t_meas τ hτ) B (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs]; exact (hbd τ hτ y).1)
  have hdw_bd_pos : 0 < B * (1 + R) := mul_pos hB_pos (by linarith)
  have hdw_mem_all : ∀ τ ∈ J, MemLp (dw τ) (ENNReal.ofReal 2) μ := fun τ hτ ↦ by
    have hc : Continuous (dw τ) :=
      (contDiff_one_deriv_similarityTransform hp x₀ hu
        (hs₀.trans_le hτ.1) (hsT.trans_le hτ.1)).continuous
    refine MemLp.of_bound hc.aestronglyMeasurable (B * (1 + R)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [mem_ball_zero_iff] at hy; rw [Real.norm_eq_abs]
    exact ((hbd τ hτ y).2.2.2.2.2.1).trans (mul_le_mul_of_nonneg_left (by linarith) hB_pos.le)
  have hw_norm_eq : ∀ τ ∈ J,
      (eLpNorm (w τ) (ENNReal.ofReal β) μ).toReal ^ (β * q) =
        (∫ y in B_R, |w τ y| ^ β) ^ q := fun τ hτ ↦ by
    rw [toReal_eLpNorm_eq_integral_rpow hβ_pos (hw_mem_all τ hτ),
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) β),
      show 1 / β * (β * q) = q by field_simp [hβ_pos.ne']]
  have hdw_norm_eq : ∀ τ ∈ J,
      (eLpNorm (dw τ) (ENNReal.ofReal 2) μ).toReal ^ (2 : ℝ) =
        ∫ y in B_R, (dw τ y) ^ 2 := fun τ hτ ↦ by
    have hmem2 : MemLp (dw τ) 2 μ := by simpa [ENNReal.ofReal_ofNat] using hdw_mem_all τ hτ
    rw [ENNReal.ofReal_ofNat, toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hmem2,
      Real.rpow_two, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, sq_abs]
  have hw_int : IntegrableOn
      (fun τ ↦ (eLpNorm (w τ) (ENNReal.ofReal β) μ).toReal ^ (β * q)) J volume := by
    have hmeas_base : AEStronglyMeasurable (fun τ ↦ ∫ y in B_R, |w τ y| ^ β)
        (volume.restrict J) :=
      ((continuous_abs.rpow_const fun _ ↦ Or.inr hβ_pos.le).comp_aestronglyMeasurable
        hw_meas).integral_prod_right'
    have hmeas_slice : AEStronglyMeasurable (fun τ ↦ (∫ y in B_R, |w τ y| ^ β) ^ q)
        (volume.restrict J) :=
      ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ q)).comp_aestronglyMeasurable
        hmeas_base).congr (ae_of_all _ fun τ ↦ by
          dsimp only
          rw [abs_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) β)])
    have hint_rhs : Integrable (fun τ ↦ (∫ y in B_R, |w τ y| ^ β) ^ q) (volume.restrict J) := by
      refine Integrable.of_bound hmeas_slice ((volume.real B_R * B ^ β) ^ q) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      have hnn : 0 ≤ ∫ y in B_R, |w τ y| ^ β :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) β
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnn q)]
      refine Real.rpow_le_rpow hnn ?_ (by linarith)
      have hint_wβ : Integrable (fun y ↦ |w τ y| ^ β) μ :=
        ((hw_mem_all τ hτ).integrable_norm_rpow
          (ENNReal.ofReal_pos.mpr hβ_pos).ne' ENNReal.ofReal_ne_top).congr
          (ae_of_all _ fun y ↦ by simp [ENNReal.toReal_ofReal hβ_pos.le])
      calc ∫ y in B_R, |w τ y| ^ β
          ≤ ∫ _ in B_R, B ^ β :=
            setIntegral_mono_on hint_wβ (integrableOn_const measure_ball_lt_top.ne)
              measurableSet_ball fun y _ ↦ Real.rpow_le_rpow (abs_nonneg _) (hbd τ hτ y).1 hβ_pos.le
        _ = volume.real B_R * B ^ β := by simp [smul_eq_mul]
    exact hint_rhs.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ using (hw_norm_eq τ hτ).symm)
  have hdw_int : IntegrableOn
      (fun τ ↦ (eLpNorm (dw τ) (ENNReal.ofReal 2) μ).toReal ^ (2 : ℝ)) J volume := by
    have hmeas_slice : AEStronglyMeasurable (fun τ ↦ ∫ y in B_R, (dw τ y) ^ 2)
        (volume.restrict J) :=
      (((continuous_pow 2).comp_aestronglyMeasurable hdw_meas).integral_prod_right')
    have hint_rhs : Integrable (fun τ ↦ ∫ y in B_R, (dw τ y) ^ 2) (volume.restrict J) := by
      refine Integrable.of_bound hmeas_slice (volume.real B_R * (B * (1 + R)) ^ 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      have hnn : 0 ≤ ∫ y in B_R, (dw τ y) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hmem2 : MemLp (dw τ) 2 μ := by simpa [ENNReal.ofReal_ofNat] using hdw_mem_all τ hτ
      have hint_sq : Integrable (fun y ↦ (dw τ y) ^ 2) μ := by
        simpa [Real.norm_eq_abs, sq_abs] using (memLp_two_iff_integrable_sq_norm
          hmem2.aestronglyMeasurable).mp hmem2
      calc ∫ y in B_R, (dw τ y) ^ 2
          ≤ ∫ _ in B_R, (B * (1 + R)) ^ 2 :=
            setIntegral_mono_on hint_sq (integrableOn_const measure_ball_lt_top.ne)
              measurableSet_ball fun y hy ↦ by
                rw [mem_ball_zero_iff] at hy
                have h1 : |dw τ y| ≤ B * (1 + R) :=
                  ((hbd τ hτ y).2.2.2.2.2.1).trans
                    (mul_le_mul_of_nonneg_left (by linarith) hB_pos.le)
                exact (sq_abs (dw τ y)) ▸ pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = volume.real B_R * (B * (1 + R)) ^ 2 := by simp [smul_eq_mul]
    exact hint_rhs.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ using (hdw_norm_eq τ hτ).symm)
  obtain ⟨hmem_lam, hle⟩ := hCL s₀ w dw hw_meas hdw_meas hw_t_meas hftc
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ using hw_mem_all τ hτ)
    hw_int
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ using hdw_mem_all τ hτ)
    hdw_int t ht
  rw [toReal_eLpNorm_eq_integral_rpow hlam_pos hmem_lam,
    setIntegral_congr_fun measurableSet_Icc hw_norm_eq,
    setIntegral_congr_fun measurableSet_Icc hdw_norm_eq] at hle
  exact hle

end Papers.arxiv_2102_00768

end
