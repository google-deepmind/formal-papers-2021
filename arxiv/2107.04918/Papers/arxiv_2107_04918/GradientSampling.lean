module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James V. Burke, Qiuying Lin, "Convergence
   of the Gradient Sampling Algorithm on Directionally Lipschitz Functions", arXiv:2107.04918,
   https://arxiv.org/abs/2107.04918. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2107_04918.SubdifferentialApprox

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The Gradient Sampling Algorithm and Convergence Analysis

Formalizes Section 3 (`\mathcal{H}`, the GS Algorithm, Remark 1, `eq:rho`–`eq:V`,
Lemma `lem:loc uniformity`, Lemma `lem:stepsize`, Theorem `thm:convergence`, Corollary
`cor:convergence1`, and Corollary `cor:convergence2`, lines 1269–1780) of Burke and Lin
(`arXiv:2107.04918`):

1. **Standing regularity hypothesis (`\mathcal{H}`)**: `SatisfiesHypothesisH f D`, requiring `f`
   to be continuous on `H` and `C¹` on an open full-measure subset `D ⊆ H`.
2. **Sampled gradient sets (`eq:rho`, `\mathcal{D}_\epsilon^m`, `V_\epsilon`)**: `rhoEps`,
   `sampleDomain`, and `approxDescentSet`.
3. **Gradient Sampling Algorithm & canonical product probability space**: `GSParams`, `GSRun`,
   `IsValidGSRun`, `unitBallUniformMeasure`, `stepSampleMeasure`, and `gsProductMeasure` on
   `ℕ → (Fin m → Metric.closedBall (0 : H) 1)`, together with Remark 1 (`exists_armijo_step`).
4. **Local uniformity and stepsize lower bound (`lem:loc uniformity`, `lem:stepsize`)**:
   `exists_local_uniform_sample_open` and `exists_stepsize_lower_bound` (for `ε ∈ (0, η]`).
5. **Almost-sure convergence (`thm:convergence`, `cor:convergence1`, `cor:convergence2`)**:
   `gs_convergence_deterministic`, `gs_convergence_ae`, `gs_convergence_pos_tol_ae`, and
   `gs_convergence_fixed_radius_ae`, including exclusion of outcome `(c)` when `f` is locally
   Lipschitz.
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2107_04918

/-! ### Standing Regularity Hypothesis (`\mathcal{H}`) and Sampled Gradient Sets -/

section HypothesisAndSampleSets

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Standing hypothesis `\mathcal{H}` of Burke and Lin (Section 3): `f : H → ℝ` is continuous on
`H` and continuously differentiable on an open full-measure subset `D ⊆ H`. -/
structure SatisfiesHypothesisH [MeasureSpace H] (f : H → ℝ) (D : Set H) : Prop where
  continuous_f : Continuous f
  isOpen_D : IsOpen D
  contDiffOn_D : ContDiffOn ℝ 1 f D
  ae_mem_D : volume Dᶜ = 0

lemma SatisfiesHypothesisH.differentiableAt [MeasureSpace H] {f : H → ℝ} {D : Set H}
    (hH : SatisfiesHypothesisH f D) {y : H} (hy : y ∈ D) :
    DifferentiableAt ℝ f y :=
  (hH.contDiffOn_D.differentiableOn one_ne_zero).differentiableAt (hH.isOpen_D.mem_nhds hy)

lemma SatisfiesHypothesisH.continuousOn_gradient [MeasureSpace H] [CompleteSpace H]
    {f : H → ℝ} {D : Set H} (hH : SatisfiesHypothesisH f D) :
    ContinuousOn (gradient f) D := by
  have hfderiv : ContinuousOn (fderiv ℝ f) D :=
    hH.contDiffOn_D.continuousOn_fderiv_of_isOpen hH.isOpen_D le_rfl
  exact (InnerProductSpace.toDual ℝ H).symm.continuous.comp_continuousOn hfderiv

/-- Burke–Lin Equation `(14)`: `ρ_ε(x) := dist(0 | G_ε(x))`. -/
@[expose]
noncomputable def rhoEps [CompleteSpace H] (f : H → ℝ) (D : Set H) (ε : ℝ) (x : H) : ℝ :=
  Metric.infDist 0 (gradHull f D ε x)

lemma rhoEps_def [CompleteSpace H] (f : H → ℝ) (D : Set H) (ε : ℝ) (x : H) :
    rhoEps f D ε x = Metric.infDist 0 (gradHull f D ε x) := rfl

/-- Product sampling domain
`\mathcal{D}_\epsilon^m(x) := \prod_{i=1}^m ((x + \epsilon \mathbb{B}) \cap \mathcal{D})`. -/
@[expose]
def sampleDomain (D : Set H) (m : ℕ) (ε : ℝ) (x : H) : Set (Fin m → H) :=
  Set.pi univ (fun _ : Fin m ↦ Metric.closedBall x ε ∩ D)

/-- Approximate descent sample set
`V_\epsilon(\bar{x}, x, \delta)`: tuples `(y^1, ..., y^m) ∈ \mathcal{D}_\epsilon^m(x)` with
`dist(0 | conv{∇f(y^i)}_{i=1}^m) ≤ ρ_ε(x̄) + δ`. -/
@[expose]
noncomputable def approxDescentSet [CompleteSpace H] (f : H → ℝ) (D : Set H) (m : ℕ) (ε δ : ℝ)
    (xbar x : H) : Set (Fin m → H) :=
  {y ∈ sampleDomain D m ε x |
    Metric.infDist 0 (convexHull ℝ (range (fun i ↦ gradient f (y i)))) ≤
      rhoEps f D ε xbar + δ}

end HypothesisAndSampleSets

/-! ### The Gradient Sampling Algorithm and Canonical Product Probability Space -/

section AlgorithmAndProbability

/-- Parameter bundle for the Gradient Sampling (GS) Algorithm (Section 3, Initialization). -/
structure GSParams (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] where
  /-- Target sampling-radius stopping tolerance `ε_opt ≥ 0`. -/
  epsOpt : ℝ
  /-- Target stationarity stopping tolerance `ν_opt ≥ 0`. -/
  nuOpt : ℝ
  /-- Initial sampling radius `ε_0 > 0`. -/
  eps0 : ℝ
  /-- Initial stationarity tolerance `ν_0 ≥ 0`. -/
  nu0 : ℝ
  /-- Sample size `m ≥ dim(H) + 1` per iteration. -/
  m : ℕ
  /-- Armijo sufficient-decrease parameter `β ∈ (0, 1)`. -/
  beta : ℝ
  /-- Armijo backtracking contraction factor `γ ∈ (0, 1)`. -/
  gamma : ℝ
  /-- Sampling-radius reduction factor `θ_ε ∈ (0, 1]`. -/
  thetaEps : ℝ
  /-- Stationarity-tolerance reduction factor `θ_ν ∈ [0, 1]`. -/
  thetaNu : ℝ
  hm : Module.finrank ℝ H + 1 ≤ m
  hepsOpt : 0 ≤ epsOpt
  hnuOpt : 0 ≤ nuOpt
  heps0 : epsOpt ≤ eps0
  heps0_pos : 0 < eps0
  hnu0 : nuOpt ≤ nu0
  hbeta : beta ∈ Ioo (0 : ℝ) 1
  hgamma : gamma ∈ Ioo (0 : ℝ) 1
  hthetaEps : thetaEps ∈ Ioc (0 : ℝ) 1
  hthetaNu : thetaNu ∈ Icc (0 : ℝ) 1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Normalized Lebesgue uniform probability measure on the closed unit ball
`Metric.closedBall (0 : H) 1`. -/
@[expose]
noncomputable def unitBallUniformMeasure [MeasureSpace H] :
    Measure (Metric.closedBall (0 : H) 1) :=
  (volume (Metric.closedBall (0 : H) 1))⁻¹ • (volume.comap Subtype.val)

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
lemma unitBallUniformMeasure_def [MeasureSpace H] :
    (unitBallUniformMeasure (H := H) : Measure (Metric.closedBall (0 : H) 1)) =
      (volume (Metric.closedBall (0 : H) 1))⁻¹ • (volume.comap Subtype.val) := rfl

instance instIsProbabilityMeasureUnitBallUniform [MeasureSpace H] [BorelSpace H]
    [(volume : Measure H).IsAddHaarMeasure] :
    IsProbabilityMeasure (unitBallUniformMeasure (H := H)) where
  measure_univ := by
    simp only [unitBallUniformMeasure, smul_apply, smul_eq_mul]
    have hemb : MeasurableEmbedding (Subtype.val : Metric.closedBall (0 : H) 1 → H) :=
      MeasurableEmbedding.subtype_coe measurableSet_closedBall
    rw [hemb.comap_apply, image_univ, Subtype.range_coe]
    have hpos : volume (Metric.closedBall (0 : H) 1) ≠ 0 :=
      (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne'
    have htop : volume (Metric.closedBall (0 : H) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
    exact ENNReal.inv_mul_cancel hpos htop

/-- Single-iteration independent uniform product probability measure on
`Fin m → Metric.closedBall (0 : H) 1`. -/
@[expose]
noncomputable def stepSampleMeasure [MeasureSpace H] (m : ℕ) :
    Measure (Fin m → Metric.closedBall (0 : H) 1) :=
  Measure.pi (fun _ : Fin m ↦ unitBallUniformMeasure)

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
lemma stepSampleMeasure_def [MeasureSpace H] (m : ℕ) :
    (stepSampleMeasure (H := H) m : Measure (Fin m → Metric.closedBall (0 : H) 1)) =
      Measure.pi (fun _ : Fin m ↦ unitBallUniformMeasure) := rfl

instance instIsProbabilityMeasureStepSample [MeasureSpace H] [BorelSpace H]
    [(volume : Measure H).IsAddHaarMeasure] (m : ℕ) :
    IsProbabilityMeasure (stepSampleMeasure (H := H) m) := by
  dsimp [stepSampleMeasure]; infer_instance

/-- Canonical infinite product probability measure `ℙ` on the sequence space of unit-ball sample
directions `ℕ → (Fin m → Metric.closedBall (0 : H) 1)`. -/
@[expose]
noncomputable def gsProductMeasure [MeasureSpace H] (m : ℕ) :
    Measure (ℕ → (Fin m → Metric.closedBall (0 : H) 1)) :=
  Measure.infinitePi (fun _ : ℕ ↦ stepSampleMeasure m)

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
lemma gsProductMeasure_def [MeasureSpace H] (m : ℕ) :
    (gsProductMeasure (H := H) m : Measure (ℕ → (Fin m → Metric.closedBall (0 : H) 1))) =
      Measure.infinitePi (fun _ : ℕ ↦ stepSampleMeasure m) := rfl

instance instIsProbabilityMeasureGSProduct [MeasureSpace H] [BorelSpace H]
    [(volume : Measure H).IsAddHaarMeasure] (m : ℕ) :
    IsProbabilityMeasure (gsProductMeasure (H := H) m) := by
  dsimp [gsProductMeasure]; infer_instance

/-- **Remark 1** (Section 3, `main.tex` line 1366): when `f : H → ℝ` is differentiable at `x` with
`gradient f x ≠ 0`, `g : H` satisfies `⟪g, gradient f x⟫_ℝ > 0` and `‖g‖ ^ 2 ≤ ⟪gradient f x, g⟫_ℝ`
(as holds for the minimum-norm element `g^k` of a convex hull containing `gradient f x^k`),
`d := -‖g‖⁻¹ • g`, and `β, γ ∈ (0, 1)`, the Armijo backtracking condition
`f (x + γ^j • d) < f x - β * γ^j * ‖g‖` holds for all sufficiently large `j : ℕ`. -/
theorem exists_armijo_step {f : H → ℝ} {x g : H} {β γ : ℝ}
    (hf : DifferentiableAt ℝ f x)
    (hg_proj : ‖g‖ ^ 2 ≤ ⟪gradient f x, g⟫_ℝ) (hg_ne : g ≠ 0)
    (hβ : β ∈ Ioo (0 : ℝ) 1) (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    ∃ j : ℕ, f (x + (γ ^ j) • (-‖g‖⁻¹ • g)) < f x - β * (γ ^ j) * ‖g‖ := by
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.2 hg_ne
  let d : H := -‖g‖⁻¹ • g
  have hinner_d : ⟪gradient f x, d⟫_ℝ ≤ -‖g‖ := by
    dsimp [d]
    rw [neg_smul, inner_neg_right, real_inner_smul_right, neg_le_neg_iff]
    rw [← div_eq_inv_mul, le_div_iff₀' hg_pos]
    calc ‖g‖ * ‖g‖ = ‖g‖ ^ 2 := (sq ‖g‖).symm
      _ ≤ ⟪gradient f x, g⟫_ℝ := hg_proj
  have hstrict : ⟪gradient f x, d⟫_ℝ < -β * ‖g‖ := by nlinarith [hβ.2]
  have hgrad := hf.hasGradientAt.hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hgrad
  let η : ℝ := (-β * ‖g‖ - ⟪gradient f x, d⟫_ℝ) / 2
  have hη_pos : 0 < η := by positivity
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.1 (hgrad hη_pos)
  have ht_lim : Tendsto (fun j : ℕ ↦ γ ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2
  have hev : ∀ᶠ j in atTop, γ ^ j < r := ht_lim.eventually (Iio_mem_nhds hr_pos)
  obtain ⟨j, hj_lt⟩ := hev.exists
  have htj_pos : 0 < γ ^ j := pow_pos hγ.1 j
  have hd_norm : ‖d‖ = 1 := by
    dsimp [d]; rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.2 hg_pos.le),
      inv_mul_cancel₀ hg_pos.ne']
  have hmem_r : x + (γ ^ j) • d ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg htj_pos.le, hd_norm, mul_one]
    exact hj_lt
  have h1 : ‖f (x + (γ ^ j) • d) - f x -
      (InnerProductSpace.toDual ℝ H (gradient f x)) ((x + (γ ^ j) • d) - x)‖ ≤
      η * ‖(x + (γ ^ j) • d) - x‖ := hr_ball hmem_r
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htj_pos.le, hd_norm, mul_one,
    InnerProductSpace.toDual_apply_apply, real_inner_smul_right] at h1
  have h2 := le_abs_self (f (x + (γ ^ j) • d) - f x - (γ ^ j) * ⟪gradient f x, d⟫_ℝ)
  refine ⟨j, ?_⟩
  dsimp [η] at h1
  nlinarith

/-- A state sequence generated by the Gradient Sampling (GS) Algorithm (lines 1306–1360) for
objective `f`, differentiability set `D`, and parameters `P`. `active k` indicates that the
algorithm has not terminated strictly before iteration `k`. -/
structure GSRun (f : H → ℝ) (D : Set H) (P : GSParams H) where
  /-- Sequence of iterates `x^k`. -/
  x : ℕ → H
  /-- Sequence of sampled `m`-tuples `(x^{k,1}, ..., x^{k,m})`. -/
  sample : ℕ → Fin P.m → H
  /-- Minimum-norm subgradient approximations `g^k`. -/
  g : ℕ → H
  /-- Sampling radii `ε_k`. -/
  eps : ℕ → ℝ
  /-- Stationarity tolerances `ν_k`. -/
  nu : ℕ → ℝ
  /-- Armijo stepsizes `t_k` (`0` on null steps). -/
  t : ℕ → ℝ
  /-- Set of iteration indices `k` before which the algorithm has not terminated. -/
  active : Set ℕ
  hx0 : x 0 ∈ D
  heps0 : eps 0 = P.eps0
  hnu0 : nu 0 = P.nu0
  hactive0 : 0 ∈ active
  hsample_ball : ∀ k i, k ∈ active → sample k i ∈ Metric.closedBall (x k) (eps k)
  hg_def : ∀ k, k ∈ active →
    g k = projConvex (convexHull ℝ (insert (gradient f (x k))
      (range (fun i ↦ gradient f (sample k i))))) 0
  hactive_succ : ∀ k, k + 1 ∈ active ↔
    k ∈ active ∧ (∀ i, sample k i ∈ D) ∧
    ¬ (gradient f (x k) = 0 ∨ (‖g k‖ ≤ P.nuOpt ∧ eps k ≤ P.epsOpt))
  hstep_null : ∀ k, k + 1 ∈ active → ‖g k‖ ≤ nu k →
    nu (k + 1) = P.thetaNu * nu k ∧ eps (k + 1) = P.thetaEps * eps k ∧
    t k = 0 ∧ x (k + 1) = x k
  hstep_armijo : ∀ k, k + 1 ∈ active → nu k < ‖g k‖ →
    nu (k + 1) = nu k ∧ eps (k + 1) = eps k ∧
    (∃ j : ℕ, t k = P.gamma ^ j ∧
      f (x k + t k • (-‖g k‖⁻¹ • g k)) < f (x k) - P.beta * t k * ‖g k‖ ∧
      ∀ j' < j, f (x k) - P.beta * (P.gamma ^ j') * ‖g k‖ ≤
        f (x k + (P.gamma ^ j') • (-‖g k‖⁻¹ • g k))) ∧
    x (k + 1) ∈ D ∧
    (x k + t k • (-‖g k‖⁻¹ • g k) ∈ D → x (k + 1) = x k + t k • (-‖g k‖⁻¹ • g k)) ∧
    f (x (k + 1)) < f (x k) - P.beta * t k * ‖g k‖ ∧
    ‖(x k + t k • (-‖g k‖⁻¹ • g k)) - x (k + 1)‖ ≤ min (t k) (eps k)

/-- A `GSRun` is *driven by* `ω : ℕ → (Fin P.m → Metric.closedBall (0 : H) 1)` if at every
active iteration `k`, the sampled points are `x^k + ε_k • ω(k, i)`. -/
@[expose]
def GSRun.DrivenBy {f : H → ℝ} {D : Set H} {P : GSParams H} (R : GSRun f D P)
    (ω : ℕ → (Fin P.m → Metric.closedBall (0 : H) 1)) : Prop :=
  ∀ k i, k ∈ R.active → R.sample k i = R.x k + R.eps k • (ω k i).1

lemma GSRun.eps_pos {f : H → ℝ} {D : Set H} {P : GSParams H} (R : GSRun f D P) :
    ∀ k, k ∈ R.active → 0 < R.eps k := by
  intro k
  induction k with
  | zero =>
    intro _; rw [R.heps0]; exact P.heps0_pos
  | succ k ih =>
    intro hact
    have hact_k : k ∈ R.active := (R.hactive_succ k).1 hact |>.1
    have heps_k := ih hact_k
    by_cases hle : ‖R.g k‖ ≤ R.nu k
    · rw [(R.hstep_null k hact hle).2.1]
      exact mul_pos P.hthetaEps.1 heps_k
    · push Not at hle
      rw [(R.hstep_armijo k hact hle).2.1]
      exact heps_k

lemma GSRun.eps_le_eps0 {f : H → ℝ} {D : Set H} {P : GSParams H} (R : GSRun f D P) :
    ∀ k, k ∈ R.active → R.eps k ≤ P.eps0 := by
  intro k
  induction k with
  | zero => intro _; rw [R.heps0]
  | succ k ih =>
    intro hact
    have hact_k : k ∈ R.active := (R.hactive_succ k).1 hact |>.1
    have heps_k := ih hact_k
    by_cases hle : ‖R.g k‖ ≤ R.nu k
    · rw [(R.hstep_null k hact hle).2.1]
      calc P.thetaEps * R.eps k ≤ 1 * P.eps0 :=
            mul_le_mul P.hthetaEps.2 heps_k (R.eps_pos k hact_k).le zero_le_one
        _ = P.eps0 := one_mul _
    · push Not at hle
      rw [(R.hstep_armijo k hact hle).2.1]
      exact heps_k

lemma GSRun.nu_nonneg {f : H → ℝ} {D : Set H} {P : GSParams H} (R : GSRun f D P) :
    ∀ k, k ∈ R.active → 0 ≤ R.nu k := by
  intro k
  induction k with
  | zero => intro _; rw [R.hnu0]; linarith [P.hnuOpt, P.hnu0]
  | succ k ih =>
    intro hact
    have hact_k : k ∈ R.active := (R.hactive_succ k).1 hact |>.1
    have hnu_k := ih hact_k
    by_cases hle : ‖R.g k‖ ≤ R.nu k
    · rw [(R.hstep_null k hact hle).1]
      exact mul_nonneg P.hthetaNu.1 hnu_k
    · push Not at hle
      rw [(R.hstep_armijo k hact hle).1]
      exact hnu_k

lemma GSRun.nu_antitone {f : H → ℝ} {D : Set H} {P : GSParams H} (R : GSRun f D P) :
    ∀ k, k + 1 ∈ R.active → R.nu (k + 1) ≤ R.nu k := by
  intro k hact
  have hact_k : k ∈ R.active := (R.hactive_succ k).1 hact |>.1
  by_cases hle : ‖R.g k‖ ≤ R.nu k
  · rw [(R.hstep_null k hact hle).1]
    exact mul_le_of_le_one_left (R.nu_nonneg k hact_k) P.hthetaNu.2
  · push Not at hle
    rw [(R.hstep_armijo k hact hle).1]

lemma GSRun.eps_antitone {f : H → ℝ} {D : Set H} {P : GSParams H} (R : GSRun f D P) :
    ∀ k, k + 1 ∈ R.active → R.eps (k + 1) ≤ R.eps k := by
  intro k hact
  have hact_k : k ∈ R.active := (R.hactive_succ k).1 hact |>.1
  by_cases hle : ‖R.g k‖ ≤ R.nu k
  · rw [(R.hstep_null k hact hle).2.1]
    exact mul_le_of_le_one_left (R.eps_pos k hact_k).le P.hthetaEps.2
  · push Not at hle
    rw [(R.hstep_armijo k hact hle).2.1]

lemma GSRun.x_mem_D {f : H → ℝ} {D : Set H} {P : GSParams H} (R : GSRun f D P) :
    ∀ k, k ∈ R.active → R.x k ∈ D := by
  intro k
  induction k with
  | zero => intro _; exact R.hx0
  | succ k ih =>
    intro hact
    have hact_k : k ∈ R.active := (R.hactive_succ k).1 hact |>.1
    by_cases hle : ‖R.g k‖ ≤ R.nu k
    · rw [(R.hstep_null k hact hle).2.2.2]; exact ih hact_k
    · push Not at hle
      exact (R.hstep_armijo k hact hle).2.2.2.1

lemma GSRun.descent_and_step_bound {f : H → ℝ} {D : Set H} {P : GSParams H}
    (R : GSRun f D P) (k : ℕ) (hact : k + 1 ∈ R.active) :
    f (R.x (k + 1)) ≤ f (R.x k) - P.beta * R.t k * ‖R.g k‖ ∧
    ‖R.x (k + 1) - R.x k‖ ≤ 2 * R.t k ∧ 0 ≤ R.t k := by
  by_cases hle : ‖R.g k‖ ≤ R.nu k
  · obtain ⟨_, _, ht0, hx_eq⟩ := R.hstep_null k hact hle
    rw [ht0, hx_eq]
    simp
  · push Not at hle
    obtain ⟨_, _, ⟨j, htj, _, _⟩, _, _, hdec, hstep⟩ := R.hstep_armijo k hact hle
    have htj_nn : 0 ≤ R.t k := by rw [htj]; exact pow_nonneg P.hgamma.1.le j
    have hg_ne : R.g k ≠ 0 := by
      intro hg0
      have hact_k : k ∈ R.active := (R.hactive_succ k).1 hact |>.1
      have hnn := R.nu_nonneg k hact_k
      rw [hg0, norm_zero] at hle
      linarith
    have hg_pos : 0 < ‖R.g k‖ := norm_pos_iff.2 hg_ne
    let d : H := -‖R.g k‖⁻¹ • R.g k
    have hd_norm : ‖d‖ = 1 := by
      dsimp [d]; rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.2 hg_pos.le),
        inv_mul_cancel₀ hg_pos.ne']
    have hnorm_le : ‖R.x (k + 1) - R.x k‖ ≤ 2 * R.t k := by
      have hdecomp : R.x (k + 1) - R.x k =
          (R.x (k + 1) - (R.x k + R.t k • d)) + ((R.x k + R.t k • d) - R.x k) := by abel
      have htri : ‖R.x (k + 1) - R.x k‖ ≤
          ‖R.x (k + 1) - (R.x k + R.t k • d)‖ + ‖(R.x k + R.t k • d) - R.x k‖ := by
        rw [hdecomp]; exact norm_add_le _ _
      have h1 : ‖R.x (k + 1) - (R.x k + R.t k • d)‖ ≤ min (R.t k) (R.eps k) := by
        rw [norm_sub_rev]; exact hstep
      have h2 : ‖(R.x k + R.t k • d) - R.x k‖ = R.t k := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htj_nn, hd_norm, mul_one]
      have h3 : min (R.t k) (R.eps k) ≤ R.t k := min_le_left _ _
      linarith
    exact ⟨hdec.le, hnorm_le, htj_nn⟩

end AlgorithmAndProbability

/-! ### Local Uniformity (`lem:loc uniformity`) and Stepsize Lower Bound (`lem:stepsize`) -/

section LocalUniformityAndStepsize

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Lemma `lem:loc uniformity`** ([BurkLewiOver05, Lemma 3.2(i)], [Kiwi07, Lemma 3.2(i)]):
given `ε > 0`, `x̄ : H`, `δ > 0`, and `m ≥ dim(H) + 1`, there exist `τ > 0` and a nonempty open
set `Vbar ⊆ (Fin m → H)` such that `Vbar ⊆ V_ε(x̄, x, δ)` for all `x ∈ B_τ(x̄)` and every
`y ∈ Vbar` has coordinates in `B_ε(x̄) ∩ D`. -/
theorem exists_local_uniform_sample_open [MeasureSpace H]
    [(volume : Measure H).IsAddHaarMeasure]
    {f : H → ℝ} {D : Set H} (hH : SatisfiesHypothesisH f D)
    {m : ℕ} (hm : Module.finrank ℝ H + 1 ≤ m)
    {ε : ℝ} (hε : 0 < ε) (xbar : H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ τ > 0, ∃ Vbar : Set (Fin m → H),
      IsOpen Vbar ∧ Vbar.Nonempty ∧
      (∀ y ∈ Vbar, ∀ i, y i ∈ Metric.ball xbar ε ∩ D) ∧
      ∀ x ∈ Metric.ball xbar τ, Vbar ⊆ approxDescentSet f D m ε δ xbar x := by
  let d := Module.finrank ℝ H
  have hnonempty_ballD : (Metric.ball xbar ε ∩ D).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hsub : Metric.ball xbar ε ⊆ Dᶜ := fun z hz hzD ↦ by
      have : z ∈ (∅ : Set H) := hemp ▸ ⟨hz, hzD⟩
      exact this
    exact (Metric.measure_ball_pos volume xbar hε).ne' (measure_mono_null hsub hH.ae_mem_D)
  have hnonempty_G : (gradHull f D ε xbar).Nonempty := by
    obtain ⟨z₀, hz₀_ball, hz₀_D⟩ := hnonempty_ballD
    exact ⟨gradient f z₀, gradient_mem_gradHull f D hz₀_ball hz₀_D⟩
  have hinf_lt : Metric.infDist 0 (gradHull f D ε xbar) < rhoEps f D ε xbar + δ / 2 := by
    unfold rhoEps; linarith
  obtain ⟨g₀, hg₀_mem, hg₀_dist⟩ :=
    (Metric.infDist_lt_iff hnonempty_G).1 hinf_lt
  rw [dist_zero_left] at hg₀_dist
  obtain ⟨g₁, hg₁_conv, hg₁_dist⟩ := Metric.mem_closure_iff.1 hg₀_mem (δ / 4) (by positivity)
  rw [dist_eq_norm, norm_sub_rev] at hg₁_dist
  obtain ⟨w, u, hw_nn, hw_sum, hu_img, hcomb⟩ := exists_caratheodory_combo hg₁_conv
  choose z hz_mem hu_eq using hu_img
  have hsum_z : ∑ j : Fin (d + 1), w j • gradient f (z j) = g₁ := by
    simpa [hu_eq] using hcomb
  have hz_norm_lt : ‖∑ j : Fin (d + 1), w j • gradient f (z j)‖ <
      rhoEps f D ε xbar + 3 * δ / 4 := by
    rw [hsum_z]
    calc ‖g₁‖ ≤ ‖g₁ - g₀‖ + ‖g₀‖ := by simpa using norm_add_le (g₁ - g₀) g₀
      _ < δ / 4 + (rhoEps f D ε xbar + δ / 2) := add_lt_add hg₁_dist hg₀_dist
      _ = rhoEps f D ε xbar + 3 * δ / 4 := by ring
  let emb : Fin (d + 1) ↪ Fin m := Fin.castLEEmb hm
  let y₀ : Fin m → H := fun i ↦ if h : i.1 < d + 1 then z ⟨i.1, h⟩ else z 0
  let w' : Fin m → ℝ := fun i ↦ if h : i.1 < d + 1 then w ⟨i.1, h⟩ else 0
  have hw'_nn (i : Fin m) : 0 ≤ w' i := by
    dsimp [w']; split_ifs with h
    · exact hw_nn _
    · exact le_rfl
  have hw'_sum : ∑ i : Fin m, w' i = 1 := by
    rw [← hw_sum]
    refine (Fintype.sum_of_injective emb emb.injective w w' (fun i hi ↦ ?_) (fun j ↦ ?_)).symm
    · dsimp [w']
      exact dite_eq_right fun hlt ↦ False.elim (hi ⟨⟨i.1, hlt⟩, Fin.ext rfl⟩)
    · simp [w', emb, Nat.le_of_lt_succ j.2]
  have hsum_y₀ : ∑ i : Fin m, w' i • gradient f (y₀ i) =
      ∑ j : Fin (d + 1), w j • gradient f (z j) := by
    refine (Fintype.sum_of_injective emb emb.injective
      (fun j ↦ w j • gradient f (z j)) (fun i ↦ w' i • gradient f (y₀ i))
      (fun i hi ↦ ?_) (fun j ↦ ?_)).symm
    · dsimp [w']
      rw [dite_eq_right fun hlt ↦ False.elim (hi ⟨⟨i.1, hlt⟩, Fin.ext rfl⟩), zero_smul]
    · simp [w', y₀, emb, Nat.le_of_lt_succ j.2]
  have hy₀_mem (i : Fin m) : y₀ i ∈ Metric.ball xbar ε ∩ D := by
    dsimp [y₀]; split_ifs with h
    · exact hz_mem _
    · exact hz_mem 0
  have hcont_grad := hH.continuousOn_gradient
  have hex_r : ∀ i : Fin m, ∃ r > 0,
      Metric.ball (y₀ i) r ⊆ D ∧
      ∀ u ∈ Metric.ball (y₀ i) r, ‖gradient f u - gradient f (y₀ i)‖ < δ / 4 := by
    intro i
    have hi_D : y₀ i ∈ D := (hy₀_mem i).2
    obtain ⟨r₁, hr₁, hr₁_D⟩ := Metric.isOpen_iff.1 hH.isOpen_D (y₀ i) hi_D
    have hci : ContinuousAt (gradient f) (y₀ i) :=
      hcont_grad.continuousAt (hH.isOpen_D.mem_nhds hi_D)
    obtain ⟨r₂, hr₂, hr₂_grad⟩ := Metric.mem_nhds_iff.1
      (hci.eventually (Metric.ball_mem_nhds (gradient f (y₀ i)) (by positivity : 0 < δ / 4)))
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_, ?_⟩
    · exact (Metric.ball_subset_ball (min_le_left _ _)).trans hr₁_D
    · intro u hu
      have h1 : dist (gradient f u) (gradient f (y₀ i)) < δ / 4 :=
        hr₂_grad (Metric.ball_subset_ball (min_le_right _ _) hu)
      rwa [dist_eq_norm] at h1
  choose r hr_pos hr_D hr_grad using hex_r
  let margin (i : Fin m) : ℝ := ε - ‖y₀ i - xbar‖
  have hmargin_pos (i : Fin m) : 0 < margin i := by
    have hb := Metric.mem_ball.1 (hy₀_mem i).1
    rw [dist_eq_norm] at hb
    dsimp [margin]; linarith
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le (Nat.succ_pos _) hm
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  let r₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ min (r i) (margin i / 2))
  have hr₀_pos : 0 < r₀ := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact lt_min (hr_pos i) (half_pos (hmargin_pos i))
  let τ : ℝ := r₀
  let Vbar : Set (Fin m → H) := Set.pi univ (fun i : Fin m ↦ Metric.ball (y₀ i) r₀)
  have hy_xbar : ∀ y ∈ Vbar, ∀ i, y i ∈ Metric.ball xbar ε ∩ D := by
    intro y hy i
    have hyi_ball : y i ∈ Metric.ball (y₀ i) r₀ := hy i (mem_univ i)
    have hr₀_le_ri : r₀ ≤ r i :=
      (Finset.inf'_le (f := fun j ↦ min (r j) (margin j / 2)) (Finset.mem_univ i)).trans
        (min_le_left _ _)
    have hr₀_le_mi : r₀ ≤ margin i / 2 :=
      (Finset.inf'_le (f := fun j ↦ min (r j) (margin j / 2)) (Finset.mem_univ i)).trans
        (min_le_right _ _)
    have hyi_D : y i ∈ D := hr_D i (Metric.ball_subset_ball hr₀_le_ri hyi_ball)
    have hyi_dist : ‖y i - y₀ i‖ < r₀ := by
      rw [Metric.mem_ball, dist_eq_norm] at hyi_ball; exact hyi_ball
    have hmi := hmargin_pos i
    have hyi_xbar : ‖y i - xbar‖ < ε := by
      calc ‖y i - xbar‖ ≤ ‖y i - y₀ i‖ + ‖y₀ i - xbar‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (y i - y₀ i) (y₀ i - xbar)
        _ < r₀ + ‖y₀ i - xbar‖ := by linarith
        _ ≤ margin i / 2 + ‖y₀ i - xbar‖ := by linarith
        _ < margin i + ‖y₀ i - xbar‖ := by linarith
        _ = ε := by dsimp [margin]; ring
    exact ⟨Metric.mem_ball.2 (by rwa [dist_eq_norm]), hyi_D⟩
  refine ⟨τ, hr₀_pos, Vbar, isOpen_pi_iff.2 fun y hy ↦ ⟨Finset.univ, fun i ↦ Metric.ball (y₀ i) r₀,
      fun i _ ↦ ⟨Metric.isOpen_ball, hy i (mem_univ i)⟩, fun z hz i _ ↦ hz i (Finset.mem_univ i)⟩,
    ⟨y₀, fun i _ ↦ Metric.mem_ball_self hr₀_pos⟩, hy_xbar, fun x hx y hy ↦ ?_⟩
  have hx_dist : ‖x - xbar‖ < r₀ := by
    have hb := Metric.mem_ball.1 hx
    rwa [dist_eq_norm] at hb
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · have hyi_ball : y i ∈ Metric.ball (y₀ i) r₀ := hy i (mem_univ i)
    have hr₀_le_mi : r₀ ≤ margin i / 2 :=
      (Finset.inf'_le (f := fun j ↦ min (r j) (margin j / 2)) (Finset.mem_univ i)).trans
        (min_le_right _ _)
    have hyi_dist : ‖y i - y₀ i‖ < r₀ := by
      rw [Metric.mem_ball, dist_eq_norm] at hyi_ball; exact hyi_ball
    have hyi_x : ‖y i - x‖ ≤ ε := by
      calc ‖y i - x‖ ≤ ‖y i - y₀ i‖ + (‖y₀ i - xbar‖ + ‖xbar - x‖) := by
            calc ‖y i - x‖ ≤ ‖y i - y₀ i‖ + ‖y₀ i - x‖ := by
                  simpa [sub_add_sub_cancel] using norm_add_le (y i - y₀ i) (y₀ i - x)
              _ ≤ ‖y i - y₀ i‖ + (‖y₀ i - xbar‖ + ‖xbar - x‖) := by
                  gcongr; simpa [sub_add_sub_cancel] using norm_add_le (y₀ i - xbar) (xbar - x)
        _ ≤ r₀ + (‖y₀ i - xbar‖ + r₀) := by
              rw [norm_sub_rev xbar x]; linarith
        _ ≤ margin i / 2 + (‖y₀ i - xbar‖ + margin i / 2) := by linarith
        _ = ε := by dsimp [margin]; ring
    exact ⟨Metric.mem_closedBall.2 (by rwa [dist_eq_norm]), (hy_xbar y hy i).2⟩
  · let g_y : H := ∑ i : Fin m, w' i • gradient f (y i)
    have hgy_mem : g_y ∈ convexHull ℝ (range (fun i ↦ gradient f (y i))) := by
      rw [mem_convexHull_iff_exists_fintype]
      exact ⟨Fin m, inferInstance, w', fun i ↦ gradient f (y i), hw'_nn, hw'_sum,
        fun i ↦ mem_range_self i, rfl⟩
    have hdiff_norm : ‖g_y - ∑ i : Fin m, w' i • gradient f (y₀ i)‖ ≤ δ / 4 := by
      have heq : g_y - ∑ i : Fin m, w' i • gradient f (y₀ i) =
          ∑ i : Fin m, w' i • (gradient f (y i) - gradient f (y₀ i)) := by
        dsimp [g_y]; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_sub]
      rw [heq]
      calc ‖∑ i : Fin m, w' i • (gradient f (y i) - gradient f (y₀ i))‖
            ≤ ∑ i : Fin m, ‖w' i • (gradient f (y i) - gradient f (y₀ i))‖ :=
              norm_sum_le _ _
        _ = ∑ i : Fin m, w' i * ‖gradient f (y i) - gradient f (y₀ i)‖ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [norm_smul, Real.norm_of_nonneg (hw'_nn i)]
        _ ≤ ∑ i : Fin m, w' i * (δ / 4) := by
              refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw'_nn i)
              have hr₀_le_ri : r₀ ≤ r i :=
                (Finset.inf'_le (f := fun j ↦ min (r j) (margin j / 2))
                  (Finset.mem_univ i)).trans (min_le_left _ _)
              exact (hr_grad i _ (Metric.ball_subset_ball hr₀_le_ri (hy i (mem_univ i)))).le
        _ = δ / 4 := by rw [← Finset.sum_mul, hw'_sum, one_mul]
    have hgy_norm : ‖g_y‖ ≤ rhoEps f D ε xbar + δ := by
      have hdecomp : g_y =
          (g_y - ∑ i : Fin m, w' i • gradient f (y₀ i)) +
          ∑ i : Fin m, w' i • gradient f (y₀ i) := by abel
      have htri : ‖g_y‖ ≤ ‖g_y - ∑ i : Fin m, w' i • gradient f (y₀ i)‖ +
          ‖∑ i : Fin m, w' i • gradient f (y₀ i)‖ := by
        conv_lhs => rw [hdecomp]
        exact norm_add_le _ _
      rw [hsum_y₀] at htri hdiff_norm
      linarith
    have h1 := Metric.infDist_le_dist_of_mem (x := (0 : H)) hgy_mem
    rw [dist_zero_left] at h1
    exact h1.trans hgy_norm

lemma exists_gradHull_delta_of_radius [MeasureSpace H] [BorelSpace H]
    [(volume : Measure H).IsAddHaarMeasure]
    {f : H → ℝ} {D : Set H} {xbar : H}
    (hH : SatisfiesHypothesisH f D)
    (hf_ac : IsACOnSegmentsOn f univ)
    (hzero_not : (0 : H) ∉ VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar)
    (hne : (VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar).Nonempty)
    (hint :
      -projConvex (VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar) 0 ∈
        interior (polarSet (innerErealClarkeHorizonSubdiff (fun z ↦ (f z : EReal)) xbar)))
    {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) :
    ∃ η > 0, ∀ ε ∈ Ioc 0 η, ∃ δ > 0, (0 : H) ∉ gradHull f D ε xbar ∧
      ∀ u ∈ gradHull f D ε xbar, ∀ v ∈ gradHull f D ε xbar,
        ‖u‖ ≤ rhoEps f D ε xbar + δ →
        β * ‖u‖ ^ 2 < ⟪v, u⟫_ℝ ∧
        ∀ w ∈ horizonCone (gradHull f D ε xbar), w ≠ 0 → 0 < ⟪w, u⟫_ℝ := by
  let F : H → EReal := fun z ↦ (f z : EReal)
  have hF_lsc : VariationalAnalysis.IsLocallyLowerSemicontinuousAt F xbar :=
    isLocallyLowerSemicontinuousAt_coe_of_continuousOn isOpen_univ (mem_univ xbar)
      hH.continuous_f.continuousOn
  have hclarke_cl := VariationalAnalysis.isClosed_innerErealClarkeSubdiff F xbar
  have hclarke_cv := VariationalAnalysis.convex_innerErealClarkeSubdiff F xbar
  have hclarke_hzn_eq := horizonCone_innerErealClarkeSubdiff_eq hne
  have hclarke_hzn_cone : IsCone (innerErealClarkeHorizonSubdiff F xbar) := by
    change IsCone (innerErealClarkeHorizonSubdiff (fun z ↦ (f z : EReal)) xbar)
    rw [← hclarke_hzn_eq]; exact isCone_horizonCone_of_nonempty hne
  have hclarke_hzn_pt : IsPointedCone (innerErealClarkeHorizonSubdiff F xbar) := by
    change IsPointedCone (innerErealClarkeHorizonSubdiff (fun z ↦ (f z : EReal)) xbar)
    rw [← hclarke_hzn_eq]
    exact (isPointedCone_iff_nonempty_interior_polarSet
      (isClosed_horizonCone _) (convex_horizonCone hclarke_cv)
      (isCone_horizonCone_of_nonempty hne)).2 ⟨_, hclarke_hzn_eq ▸ hint⟩
  have hpt : IsPointedCone (VariationalAnalysis.innerHorizonSubdiff F xbar) :=
    ⟨isCone_innerHorizonSubdiff_of_lsc hF_lsc, fun k x hk hx ↦ hclarke_hzn_pt.2 k x hk fun i ↦
      innerHorizonSubdiff_subset_innerErealClarkeHorizonSubdiff hF_lsc (hx i)⟩
  have hD_full : volume (univ \ D) = 0 := by
    simpa [Set.compl_eq_univ_sdiff] using hH.ae_mem_D
  obtain ⟨_, ⟨δ₁, hδ₁, hG_pt⟩, _⟩ := exists_local_isPointedCone
    isOpen_univ (mem_univ xbar) hH.continuous_f.continuousOn
    hD_full (fun y hy ↦ hH.differentiableAt hy) hpt
  obtain ⟨_, _, η₀, hη₀, hzero_not_η₀, _⟩ := exists_gradHull_inner_gt_mul_norm_sq
    isOpen_univ (mem_univ xbar) hH.continuous_f.continuousOn hf_ac
    hD_full (fun y hy ↦ hH.differentiableAt hy)
    hzero_not hne hint hβ
  have happrox_eq := innerErealClarkeSubdiff_eq_iInter_gradHull
    isOpen_univ (mem_univ xbar) hH.continuous_f.continuousOn hf_ac
    hD_full (fun y hy ↦ hH.differentiableAt hy) hpt
  have hex_η : ∃ η ∈ Ioc 0 (min δ₁ η₀), ∀ ε ∈ Ioc 0 η,
      -projConvex (gradHull f D ε xbar) 0 ∈
        interior (polarSet (horizonCone (gradHull f D ε xbar))) := by
    by_contra hnot; push Not at hnot
    choose ε hε_mem hε_not using fun k : ℕ ↦
      hnot (min δ₁ η₀ / ((k : ℝ) + 1))
        ⟨div_pos (lt_min hδ₁ hη₀) (by positivity),
          div_le_self (lt_min hδ₁ hη₀).le (by linarith)⟩
    have hε_lim : Tendsto ε atTop (𝓝 0) :=
      squeeze_zero (g := fun k : ℕ ↦ min δ₁ η₀ / ((k : ℝ) + 1))
        (fun k ↦ (hε_mem k).1.le) (fun k ↦ (hε_mem k).2)
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    let pseq : ℕ → H := fun k ↦ projConvex (gradHull f D (ε k) xbar) 0
    have hclarke_sub (k : ℕ) :
        VariationalAnalysis.innerErealClarkeSubdiff F xbar ⊆ gradHull f D (ε k) xbar := by
      rw [happrox_eq]; exact iInter₂_subset (ε k) (hε_mem k).1
    have hpseq_bdd : Bornology.IsBounded (range pseq) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨Metric.infDist 0 (VariationalAnalysis.innerErealClarkeSubdiff F xbar), ?_⟩
      rintro _ ⟨k, rfl⟩
      have hne_G : (gradHull f D (ε k) xbar).Nonempty := hne.mono (hclarke_sub k)
      have hnorm_p : ‖pseq k‖ = Metric.infDist 0 (gradHull f D (ε k) xbar) := by
        simpa [pseq, dist_zero_left] using
          dist_projConvex_eq_infDist (isClosed_gradHull f D (ε k) xbar)
            (convex_gradHull f D (ε k) xbar) hne_G 0
      rw [hnorm_p]
      exact Metric.infDist_le_infDist_of_subset (hclarke_sub k) hne
    obtain ⟨pbar, _, φ, hφ, hp_lim⟩ :=
      (hpseq_bdd.isCompact_closure.tendsto_subseq fun k ↦ subset_closure (mem_range_self k))
    have hpbar_mem : pbar ∈ VariationalAnalysis.innerErealClarkeSubdiff F xbar :=
      tendsto_mem_innerErealClarkeSubdiff_of_gradHull isOpen_univ (mem_univ xbar)
        hH.continuous_f.continuousOn (fun y hy ↦ hH.differentiableAt hy) hpt
        tendsto_const_nhds (hε_lim.comp (StrictMono.tendsto_atTop hφ))
        (fun m ↦ projConvex_mem (isClosed_gradHull f D (ε (φ m)) xbar)
          (convex_gradHull f D (ε (φ m)) xbar) (hne.mono (hclarke_sub (φ m))) 0) hp_lim
    have hpbar_norm :
        ‖pbar‖ ≤ Metric.infDist 0 (VariationalAnalysis.innerErealClarkeSubdiff F xbar) :=
      le_of_tendsto' ((continuous_norm.tendsto pbar).comp hp_lim) fun m ↦ by
        dsimp
        have hne_G := hne.mono (hclarke_sub (φ m))
        have h1 : ‖pseq (φ m)‖ = Metric.infDist 0 (gradHull f D (ε (φ m)) xbar) := by
          simpa [pseq, dist_zero_left] using
            dist_projConvex_eq_infDist (isClosed_gradHull f D (ε (φ m)) xbar)
              (convex_gradHull f D (ε (φ m)) xbar) hne_G 0
        rw [h1]
        exact Metric.infDist_le_infDist_of_subset (hclarke_sub (φ m)) hne
    have hpbar_eq : pbar = projConvex (VariationalAnalysis.innerErealClarkeSubdiff F xbar) 0 :=
      eq_projConvex_of_norm_le_infDist hclarke_cl hclarke_cv hpbar_mem
        (by simpa [dist_zero_left] using hpbar_norm)
    obtain ⟨c₁, hc₁, hc₁_bound⟩ :=
      (mem_interior_polarSet_iff_exists_pos hclarke_hzn_cone).1 (hpbar_eq ▸ hint)
    have hex_w : ∀ m : ℕ, ∃ w ∈ horizonCone (gradHull f D (ε (φ m)) xbar),
        -(c₁ / 2) * ‖w‖ < ⟪-pseq (φ m), w⟫_ℝ := by
      intro m
      by_contra hall; push Not at hall
      have hcone_m := isCone_horizonCone_of_nonempty (hne.mono (hclarke_sub (φ m)))
      exact hε_not (φ m)
        ((mem_interior_polarSet_iff_exists_pos hcone_m).2 ⟨c₁ / 2, half_pos hc₁, hall⟩)
    choose w hw_hzn hw_gt using hex_w
    have hw_ne (m : ℕ) : w m ≠ 0 := by
      intro hw0
      have h0 := hw_gt m
      rw [hw0, norm_zero, inner_zero_right] at h0
      linarith
    let u : ℕ → H := fun m ↦ ‖w m‖⁻¹ • w m
    have hu_sph (m : ℕ) : u m ∈ Metric.sphere (0 : H) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hw_ne m))]
    have hu_gt (m : ℕ) : -(c₁ / 2) < ⟪-pseq (φ m), u m⟫_ℝ := by
      have hpos : 0 < ‖w m‖ := norm_pos_iff.2 (hw_ne m)
      have h1 : ‖w m‖ * -(c₁ / 2) < ‖w m‖ * ⟪-pseq (φ m), u m⟫_ℝ := by
        calc ‖w m‖ * -(c₁ / 2) = -(c₁ / 2) * ‖w m‖ := by ring
          _ < ⟪-pseq (φ m), w m⟫_ℝ := hw_gt m
          _ = ‖w m‖ * ⟪-pseq (φ m), u m⟫_ℝ := by
                dsimp [u]
                rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      exact lt_of_mul_lt_mul_left h1 hpos.le
    obtain ⟨ubar, hubar_sph, ψ, hψ, hu_lim⟩ := (isCompact_sphere (0 : H) 1).tendsto_subseq hu_sph
    have hubar_hzn : ubar ∈ innerErealClarkeHorizonSubdiff F xbar :=
      tendsto_mem_innerErealClarkeHorizonSubdiff_of_horizonCone_gradHull
        isOpen_univ (mem_univ xbar) hH.continuous_f.continuousOn
        (fun y hy ↦ hH.differentiableAt hy) hpt tendsto_const_nhds
        (hε_lim.comp ((StrictMono.tendsto_atTop hφ).comp (StrictMono.tendsto_atTop hψ)))
        (fun r ↦ (isCone_horizonCone_of_nonempty (hne.mono (hclarke_sub (φ (ψ r))))).2 _
          (hw_hzn (ψ r)) _ (inv_nonneg.2 (norm_nonneg _)))
        hu_lim
    have hubar_norm : ‖ubar‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hubar_sph
    have hcontra_lim : Tendsto (fun r ↦ ⟪-pseq (φ (ψ r)), u (ψ r)⟫_ℝ)
        atTop (𝓝 ⟪-pbar, ubar⟫_ℝ) :=
      (hp_lim.comp (StrictMono.tendsto_atTop hψ)).neg.inner hu_lim
    have hlim_ge : -(c₁ / 2) ≤ ⟪-pbar, ubar⟫_ℝ :=
      ge_of_tendsto' hcontra_lim fun r ↦ (hu_gt (ψ r)).le
    have hlim_le : ⟪-pbar, ubar⟫_ℝ ≤ -c₁ := by
      simpa [hubar_norm] using hc₁_bound ubar hubar_hzn
    linarith
  obtain ⟨η, hη_mem, hη_int⟩ := hex_η
  refine ⟨η, hη_mem.1, fun ε hε ↦ ?_⟩
  have hε_le_η₀ : ε ≤ η₀ := hε.2.trans (hη_mem.2.trans (min_le_right _ _))
  have hε_le_δ₁ : ε ≤ δ₁ := hε.2.trans (hη_mem.2.trans (min_le_left _ _))
  have hzero_not_ε : (0 : H) ∉ gradHull f D ε xbar := fun h ↦
    hzero_not_η₀ (gradHull_mono_radius f D xbar hε_le_η₀ h)
  have hcl := isClosed_gradHull f D ε xbar
  have hcv := convex_gradHull f D ε xbar
  have hne_ε : (gradHull f D ε xbar).Nonempty := by
    rw [happrox_eq] at hne
    obtain ⟨v₀, hv₀⟩ := hne
    exact ⟨v₀, iInter₂_subset ε hε.1 hv₀⟩
  obtain ⟨δ₀, hδ₀, hbd⟩ := inner_gt_mul_norm_sq_of_neg_proj_mem_interior_polar
    hne_ε hcl hcv (hG_pt ε ⟨hε.1, hε_le_δ₁⟩) hzero_not_ε
    (projConvex_mem hcl hcv hne_ε 0)
    (fun y hy ↦ by simpa using inner_sub_projConvex_le_zero hcl hcv hne_ε 0 hy)
    (hη_int ε hε) hβ.1 hβ.2
  obtain ⟨c₂, hc₂, hc₂_bound⟩ :=
    (mem_interior_polarSet_iff_exists_pos (isCone_horizonCone_of_nonempty hne_ε)).1 (hη_int ε hε)
  let p := projConvex (gradHull f D ε xbar) 0
  have hp_norm : ‖p‖ = rhoEps f D ε xbar := by
    simpa [p, rhoEps, dist_zero_left] using dist_projConvex_eq_infDist hcl hcv hne_ε 0
  let δ : ℝ := min δ₀ (min 1 ((c₂ / 2) ^ 2 / (2 * ‖p‖ + 1)))
  have hδ : 0 < δ := lt_min hδ₀ (lt_min zero_lt_one (by positivity))
  refine ⟨δ, hδ, hzero_not_ε, fun u hu v hv hu_bd ↦ ?_⟩
  have hu_bd₀ : ‖u‖ ≤ Metric.infDist 0 (gradHull f D ε xbar) + δ₀ := by
    have h1 : δ ≤ δ₀ := min_le_left _ _
    change ‖u‖ ≤ Metric.infDist 0 (gradHull f D ε xbar) + δ at hu_bd
    linarith
  refine ⟨hbd u hu v hv hu_bd₀, fun w hw hw_ne ↦ ?_⟩
  have hproj_var : ‖p‖ ^ 2 ≤ ⟪u, p⟫_ℝ := by
    have h1 := inner_sub_projConvex_le_zero hcl hcv hne_ε (0 : H) hu
    simp only [zero_sub] at h1
    rw [inner_neg_left, neg_nonpos, inner_sub_right, real_inner_comm u p,
      real_inner_self_eq_norm_sq, sub_nonneg] at h1
    exact h1
  have hdiff_sq : ‖u - p‖ ^ 2 ≤ (c₂ / 2) ^ 2 := by
    have hδ_le : δ ≤ (c₂ / 2) ^ 2 / (2 * ‖p‖ + 1) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hu_le : ‖u‖ ≤ ‖p‖ + δ := by linarith
    have hsq1 : ‖u - p‖ ^ 2 ≤ ‖u‖ ^ 2 - ‖p‖ ^ 2 := by
      rw [norm_sub_sq_real]; nlinarith
    have hsq2 : ‖u‖ ^ 2 - ‖p‖ ^ 2 ≤ δ * (2 * ‖p‖ + δ) := by
      nlinarith [norm_nonneg u, norm_nonneg p]
    have hsq3 : δ * (2 * ‖p‖ + δ) ≤ ((c₂ / 2) ^ 2 / (2 * ‖p‖ + 1)) * (2 * ‖p‖ + 1) := by
      nlinarith [norm_nonneg p, sq_nonneg (c₂ / 2)]
    have hcancel2 : ((c₂ / 2) ^ 2 / (2 * ‖p‖ + 1)) * (2 * ‖p‖ + 1) = (c₂ / 2) ^ 2 :=
      div_mul_cancel₀ _ (by positivity)
    linarith
  have hdiff_le : ‖u - p‖ ≤ c₂ / 2 := by
    nlinarith [norm_nonneg (u - p), hc₂]
  have hcs : ⟪w, u - p⟫_ℝ ≥ -(c₂ / 2) * ‖w‖ := by
    have h1 : |⟪w, u - p⟫_ℝ| ≤ ‖w‖ * ‖u - p‖ := abs_real_inner_le_norm w (u - p)
    have h2 : ‖w‖ * ‖u - p‖ ≤ ‖w‖ * (c₂ / 2) :=
      mul_le_mul_of_nonneg_left hdiff_le (norm_nonneg w)
    have h3 := (abs_le.1 (h1.trans h2)).1
    linarith
  have hp_w : c₂ * ‖w‖ ≤ ⟪w, p⟫_ℝ := by
    have h1 := hc₂_bound w hw
    rw [inner_neg_left, real_inner_comm] at h1
    linarith
  have hsplit : ⟪w, u⟫_ℝ = ⟪w, p⟫_ℝ + ⟪w, u - p⟫_ℝ := by
    have heq : u = p + (u - p) := by abel
    conv_lhs => rw [heq, inner_add_right]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
  nlinarith

/-- **Lemma `lem:stepsize`** (Stepsize Bound, lines 1448–1511): given `f : H → ℝ` satisfying
`\mathcal{H}` and absolutely continuous on line segments, `β, γ ∈ (0, 1)`, `m ≥ dim(H) + 1`,
and `x̄ : H` satisfying the three regularity conditions `∂_C f(x̄) ≠ ∅`, `0 ∉ ∂_C f(x̄)`, and
`-proj_{∂_C f(x̄)}(0) ∈ int((∂_C^∞ f(x̄))^*)`, there exists `η > 0` such that for every
`ε ∈ (0, η]` there exist `δ > 0`, `τ ∈ (0, ε / 3)`, and a nonempty open set
`Vbar ⊆ (Fin m → H)` with `Vbar ⊆ V_ε(x̄, x, δ)` for all `x ∈ B_τ(x̄)` such that for every
`x ∈ B_τ(x̄)` and `y ∈ Vbar`, letting `g := proj_{conv{∇f(y^i)}}(0)` and `d := -‖g‖⁻¹ • g`,
there exists `j : ℕ` with `min 1 (γ * ε / 3) ≤ γ ^ j` and
`f (x + (γ ^ j) • d) < f x - β * (γ ^ j) * ‖g‖`. -/
theorem exists_stepsize_lower_bound [MeasureSpace H] [BorelSpace H]
    [(volume : Measure H).IsAddHaarMeasure]
    {f : H → ℝ} {D : Set H} (hH : SatisfiesHypothesisH f D)
    (hf_ac : IsACOnSegmentsOn f univ)
    {m : ℕ} (hm : Module.finrank ℝ H + 1 ≤ m)
    {β γ : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    {xbar : H}
    (hzero_not : (0 : H) ∉ VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar)
    (hne : (VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar).Nonempty)
    (hint :
      -projConvex (VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar) 0 ∈
        interior (polarSet (innerErealClarkeHorizonSubdiff (fun z ↦ (f z : EReal)) xbar))) :
    ∃ η > 0, ∀ ε ∈ Ioc 0 η, ∃ δ > 0, ∃ τ ∈ Ioo 0 (ε / 3), ∃ Vbar : Set (Fin m → H),
      IsOpen Vbar ∧ Vbar.Nonempty ∧
      (∀ x ∈ Metric.ball xbar τ, Vbar ⊆ approxDescentSet f D m ε δ xbar x) ∧
      ∀ x ∈ Metric.ball xbar τ, ∀ y ∈ Vbar,
        ∃ j : ℕ, min 1 (γ * ε / 3) ≤ γ ^ j ∧
          f (x + (γ ^ j) • (-‖projConvex (convexHull ℝ (range (fun i ↦ gradient f (y i)))) 0‖⁻¹ •
            projConvex (convexHull ℝ (range (fun i ↦ gradient f (y i)))) 0)) <
            f x - β * (γ ^ j) *
              ‖projConvex (convexHull ℝ (range (fun i ↦ gradient f (y i)))) 0‖ := by
  obtain ⟨η, hη, hη_prop⟩ := exists_gradHull_delta_of_radius hH hf_ac hzero_not hne hint hβ
  refine ⟨η, hη, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hzero_not_ε, hbd⟩ := hη_prop ε hε
  obtain ⟨τ₀, hτ₀, Vbar, hV_open, hV_ne, hy_xbarD, hV_sub⟩ :=
    exists_local_uniform_sample_open hH hm hε.1 xbar hδ
  let τ : ℝ := min (τ₀ / 2) (ε / 6)
  have hτ_mem : τ ∈ Ioo 0 (ε / 3) :=
    ⟨lt_min (half_pos hτ₀) (by linarith [hε.1]),
      (min_le_right _ _).trans_lt (by linarith [hε.1])⟩
  refine ⟨δ, hδ, τ, hτ_mem, Vbar, hV_open, hV_ne,
    fun x hx ↦
      hV_sub x (Metric.ball_subset_ball ((min_le_left _ _).trans (half_le_self hτ₀.le)) hx),
    fun x hx y hy ↦ ?_⟩
  let Ghat : Set H := convexHull ℝ (range (fun i ↦ gradient f (y i)))
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le (Nat.succ_pos _) hm
  have hGhat_ne : Ghat.Nonempty := ⟨gradient f (y (⟨0, hm_pos⟩ : Fin m)),
    subset_convexHull ℝ _ (mem_range_self (⟨0, hm_pos⟩ : Fin m))⟩
  have hGhat_cl : IsClosed Ghat :=
    ((Set.finite_range (fun i : Fin m ↦ gradient f (y i))).isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hGhat_cv : Convex ℝ Ghat := convex_convexHull _ _
  have hGhat_sub : Ghat ⊆ gradHull f D ε xbar :=
    convexHull_min (by
      rintro _ ⟨i, rfl⟩
      exact gradient_mem_gradHull f D (hy_xbarD y hy i).1 (hy_xbarD y hy i).2)
      (convex_gradHull f D ε xbar)
  let g : H := projConvex Ghat 0
  have hg_mem_Ghat : g ∈ Ghat := projConvex_mem hGhat_cl hGhat_cv hGhat_ne 0
  have hg_mem : g ∈ gradHull f D ε xbar := hGhat_sub hg_mem_Ghat
  have hg_ne : g ≠ 0 := fun h0 ↦ hzero_not_ε (h0 ▸ hg_mem)
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.2 hg_ne
  have hg_bd : ‖g‖ ≤ rhoEps f D ε xbar + δ := by
    have h1 : ‖g‖ = Metric.infDist 0 Ghat := by
      simpa [g, dist_zero_left] using dist_projConvex_eq_infDist hGhat_cl hGhat_cv hGhat_ne 0
    rw [h1]
    exact
      (hV_sub x (Metric.ball_subset_ball ((min_le_left _ _).trans (half_le_self hτ₀.le)) hx) hy).2
  let d : H := -‖g‖⁻¹ • g
  have hd_norm : ‖d‖ = 1 := by
    dsimp [d]; rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.2 hg_pos.le),
      inv_mul_cancel₀ hg_pos.ne']
  by_contra hnot; push Not at hnot
  let PArmijo (j : ℕ) : Prop := f (x + (γ ^ j) • d) < f x - β * (γ ^ j) * ‖g‖
  have hex_s : ∃ s > 0, s < ε / 3 ∧ f x - β * s * ‖g‖ ≤ f (x + s • d) := by
    classical
    by_cases hex_arm : ∃ j : ℕ, PArmijo j
    · let jmin := Nat.find hex_arm
      have hjmin_arm : PArmijo jmin := Nat.find_spec hex_arm
      have hjmin_lt : γ ^ jmin < min 1 (γ * ε / 3) := by
        by_contra hge; push Not at hge
        exact not_lt_of_ge (hnot jmin hge) hjmin_arm
      have hjmin_ne0 : jmin ≠ 0 := by
        intro hj0
        have h1 : γ ^ 0 < 1 := by
          have := hjmin_lt.trans_le (min_le_left _ _)
          rwa [hj0] at this
        simp at h1
      have hjmin_pos : 0 < jmin := Nat.pos_of_ne_zero hjmin_ne0
      have hprev_not : ¬ PArmijo (jmin - 1) :=
        Nat.find_min hex_arm (Nat.sub_lt hjmin_pos zero_lt_one)
      let s : ℝ := γ ^ (jmin - 1)
      have hs_pos : 0 < s := pow_pos hγ.1 _
      have hs_eq : γ * s = γ ^ jmin := by
        dsimp [s]
        conv_rhs => rw [← Nat.sub_add_cancel hjmin_pos, pow_succ']
      have hs_lt : s < ε / 3 := by
        have h1 : γ * s < γ * (ε / 3) := by
          calc γ * s = γ ^ jmin := hs_eq
            _ < min 1 (γ * ε / 3) := hjmin_lt
            _ ≤ γ * ε / 3 := min_le_right _ _
            _ = γ * (ε / 3) := by ring
        exact lt_of_mul_lt_mul_left h1 hγ.1.le
      exact ⟨s, hs_pos, hs_lt, not_lt.1 hprev_not⟩
    · push Not at hex_arm
      have ht_lim : Tendsto (fun j : ℕ ↦ γ ^ j) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2
      obtain ⟨j, hj_lt⟩ :=
        (ht_lim.eventually (Iio_mem_nhds (by linarith [hε.1] : 0 < ε / 3))).exists
      exact ⟨γ ^ j, pow_pos hγ.1 j, hj_lt, not_lt.1 (hex_arm j)⟩
  obtain ⟨s, hs_pos, hs_lt, hs_ge⟩ := hex_s
  let y' : H := x + s • d
  have hxy' : x ≠ y' := by
    intro heq
    have h0 : s • d = 0 := by
      have : y' - x = 0 := by rw [← heq, sub_self]
      simpa [y'] using this
    rw [smul_eq_zero] at h0
    rcases h0 with hs0 | hd0
    · linarith
    · rw [hd0, norm_zero] at hd_norm; norm_num at hd_norm
  let F : H → EReal := fun z ↦ (f z : EReal)
  have hF_lsc : LowerSemicontinuous F :=
    continuous_coe_real_ereal.comp_lowerSemicontinuous
      hH.continuous_f.lowerSemicontinuous EReal.coe_strictMono.monotone
  have hex_amvt : ∀ k : ℕ, ∃ (xtilde vtilde : H),
      vtilde ∈ VariationalAnalysis.innerFrechetSubdiff F xtilde ∧
      ‖xtilde - xbar‖ < ε ∧
      ⟪vtilde, g⟫_ℝ < β * ‖g‖ ^ 2 + (1 / ((k : ℝ) + 1)) * (‖g‖ / s) := by
    intro k
    let r : ℝ := -β * s * ‖g‖ - 1 / ((k : ℝ) + 1)
    have hr : (((F x).toReal + r : ℝ) : EReal) < F y' := by
      dsimp [F]
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
      dsimp [r]
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    obtain ⟨θ, hθ_ico, h_eps⟩ :=
      exists_approximate_mean_value hF_lsc (fun z ↦ EReal.coe_ne_bot (f z)) hxy'
        (EReal.coe_ne_top (f x)) hr
    obtain ⟨xtilde, vtilde, hv_sub, hx_near, _, _, hr_lt, _⟩ :=
      h_eps (by linarith [hε.1] : 0 < ε / 6)
    refine ⟨xtilde, vtilde, hv_sub, ?_, ?_⟩
    · let xhat : H := (1 - θ) • x + θ • y'
      have hxhat_x : ‖xhat - x‖ ≤ s := by
        have heq : xhat - x = (θ * s) • d := by
          dsimp [xhat, y']; module
        rw [heq, norm_smul, Real.norm_of_nonneg (mul_nonneg hθ_ico.1 hs_pos.le), hd_norm, mul_one]
        nlinarith [hθ_ico.2]
      have hx_xbar : ‖x - xbar‖ < ε / 6 := by
        have hb := Metric.mem_ball.1 hx
        rw [dist_eq_norm] at hb
        exact hb.trans_le (min_le_right _ _)
      have hdecomp : xtilde - xbar = (xtilde - xhat) + ((xhat - x) + (x - xbar)) := by abel
      have htri : ‖xtilde - xbar‖ ≤ ‖xtilde - xhat‖ + (‖xhat - x‖ + ‖x - xbar‖) := by
        conv_lhs => rw [hdecomp]
        exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      linarith
    · have hy'_sub : y' - x = -(s * ‖g‖⁻¹) • g := by
        dsimp [y', d]; module
      rw [hy'_sub, real_inner_smul_right] at hr_lt
      dsimp [r] at hr_lt
      have hsc_pos : 0 < s * ‖g‖⁻¹ := mul_pos hs_pos (inv_pos.2 hg_pos)
      have h1 : (s * ‖g‖⁻¹) * ⟪vtilde, g⟫_ℝ <
          (s * ‖g‖⁻¹) * (β * ‖g‖ ^ 2 + (1 / ((k : ℝ) + 1)) * (‖g‖ / s)) := by
        have hcancel : (s * ‖g‖⁻¹) * (β * ‖g‖ ^ 2 + (1 / ((k : ℝ) + 1)) * (‖g‖ / s)) =
            β * s * ‖g‖ + 1 / ((k : ℝ) + 1) := by
          have hg2 : ‖g‖ ^ 2 = ‖g‖ * ‖g‖ := sq ‖g‖
          rw [hg2]
          field_simp [hg_pos.ne', hs_pos.ne']
        linarith
      exact lt_of_mul_lt_mul_left h1 hsc_pos.le
  choose xtilde vtilde hv_sub hxtilde_ball hv_inner using hex_amvt
  have hD_ball_full : volume (Metric.ball xbar ε \ D) = 0 :=
    measure_mono_null (Set.sdiff_subset_sdiff_left (subset_univ _))
      (by simpa [Set.compl_eq_univ_sdiff] using hH.ae_mem_D)
  have hv_mem (k : ℕ) : vtilde k ∈ gradHull f D ε xbar := by
    have hk_ball := hxtilde_ball k
    have hrk_pos : 0 < ε - ‖xtilde k - xbar‖ := sub_pos.2 hk_ball
    have hb_sub : Metric.ball (xtilde k) (ε - ‖xtilde k - xbar‖) ⊆ Metric.ball xbar ε := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      calc ‖z - xbar‖ ≤ ‖z - xtilde k‖ + ‖xtilde k - xbar‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (z - xtilde k) (xtilde k - xbar)
        _ < (ε - ‖xtilde k - xbar‖) + ‖xtilde k - xbar‖ := add_lt_add_left hz _
        _ = ε := sub_add_cancel _ _
    exact gradHull_subset_of_ball_subset f D hb_sub
      (innerFrechetSubdiff_subset_gradHull hrk_pos
        (hH.continuous_f.continuousOn.mono hb_sub)
        (fun _ _ hseg ↦ hf_ac (hseg.trans (subset_univ _)))
        (measure_mono_null (Set.sdiff_subset_sdiff_left hb_sub) hD_ball_full)
        (fun y hy ↦ hH.differentiableAt hy) (hv_sub k))
  by_cases hv_bdd : Bornology.IsBounded (range vtilde)
  · obtain ⟨vbar, _, φ, hφ, hv_lim⟩ :=
      (hv_bdd.isCompact_closure.tendsto_subseq fun k ↦ subset_closure (mem_range_self k))
    have hvbar_mem : vbar ∈ gradHull f D ε xbar :=
      (isClosed_gradHull f D ε xbar).mem_of_tendsto hv_lim
        (Eventually.of_forall fun m ↦ hv_mem (φ m))
    have hlim_le : ⟪vbar, g⟫_ℝ ≤ β * ‖g‖ ^ 2 := by
      have h1 : Tendsto (fun m ↦ ⟪vtilde (φ m), g⟫_ℝ) atTop (𝓝 ⟪vbar, g⟫_ℝ) :=
        hv_lim.inner tendsto_const_nhds
      have h2 : Tendsto (fun m ↦ β * ‖g‖ ^ 2 + (1 / (((φ m : ℕ) : ℝ) + 1)) * (‖g‖ / s))
          atTop (𝓝 (β * ‖g‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add
          (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (StrictMono.tendsto_atTop hφ)).mul tendsto_const_nhds)
      exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun m ↦ (hv_inner (φ m)).le)
    have hgt := (hbd g hg_mem vbar hvbar_mem hg_bd).1
    linarith
  · obtain ⟨φ, hφ, hnorm_pos, hnorm_top⟩ := exists_unbounded_subseq vtilde hv_bdd
    let wseq : ℕ → H := fun m ↦ ‖vtilde (φ m)‖⁻¹ • vtilde (φ m)
    have hw_sph (m : ℕ) : wseq m ∈ Metric.sphere (0 : H) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (hnorm_pos m).le), inv_mul_cancel₀ (hnorm_pos m).ne']
    obtain ⟨wbar, hwbar_sph, ψ, hψ, hw_lim⟩ := (isCompact_sphere (0 : H) 1).tendsto_subseq hw_sph
    have hwbar_ne : wbar ≠ 0 := by
      intro h0
      rw [h0, Metric.mem_sphere, dist_self] at hwbar_sph
      norm_num at hwbar_sph
    have hwbar_hzn : wbar ∈ horizonCone (gradHull f D ε xbar) := by
      rw [mem_horizonCone_iff_exists_seq]
      refine ⟨fun r ↦ vtilde (φ (ψ r)), fun r ↦ ‖vtilde (φ (ψ r))‖⁻¹,
        fun r ↦ hv_mem (φ (ψ r)), fun r ↦ inv_pos.2 (hnorm_pos (ψ r)),
        tendsto_inv_atTop_zero.comp (hnorm_top.comp (StrictMono.tendsto_atTop hψ)), hw_lim⟩
    have hlim_nonpos : ⟪wbar, g⟫_ℝ ≤ 0 := by
      have h1 : Tendsto (fun r ↦ ⟪wseq (ψ r), g⟫_ℝ) atTop (𝓝 ⟪wbar, g⟫_ℝ) :=
        hw_lim.inner tendsto_const_nhds
      have hinv_lim : Tendsto (fun r ↦ ‖vtilde (φ (ψ r))‖⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (hnorm_top.comp (StrictMono.tendsto_atTop hψ))
      have h2 : Tendsto
          (fun r ↦ ‖vtilde (φ (ψ r))‖⁻¹ *
            (β * ‖g‖ ^ 2 + (1 / (((φ (ψ r) : ℕ) : ℝ) + 1)) * (‖g‖ / s)))
          atTop (𝓝 0) := by
        have hrhs_lim : Tendsto
            (fun r ↦ β * ‖g‖ ^ 2 + (1 / (((φ (ψ r) : ℕ) : ℝ) + 1)) * (‖g‖ / s))
            atTop (𝓝 (β * ‖g‖ ^ 2)) := by
          have hsub_top : Tendsto (fun r ↦ φ (ψ r)) atTop atTop :=
            (StrictMono.tendsto_atTop hφ).comp (StrictMono.tendsto_atTop hψ)
          simpa using tendsto_const_nhds.add
            (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hsub_top).mul
              tendsto_const_nhds)
        simpa using hinv_lim.mul hrhs_lim
      refine le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun r ↦ ?_)
      dsimp [wseq]
      rw [real_inner_smul_left]
      exact mul_le_mul_of_nonneg_left (hv_inner (φ (ψ r))).le (inv_nonneg.2 (hnorm_pos (ψ r)).le)
    have hpos := (hbd g hg_mem g hg_mem hg_bd).2 wbar hwbar_hzn hwbar_ne
    linarith

end LocalUniformityAndStepsize

end Papers.arxiv_2107_04918
