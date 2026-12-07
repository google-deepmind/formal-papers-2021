module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai, Xibi Chen,
   Changhao Liu, Fan Yang, Robert Schober, H. Vincent Poor, "Active RIS vs. Passive RIS: Which
   Will Prevail in 6G?", arXiv:2103.15154 (v8), https://arxiv.org/abs/2103.15154, DOI:
   https://doi.org/10.1109/TCOMM.2022.3231893. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Topology.Order.MonotoneConvergence
public import Papers.arxiv_2103_15154.JointBeamforming
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Algorithm 1 Convergence Analysis (Eq. (33))

Formalizes the Section VI-A convergence proof for Algorithm 1:
1. uniform SINR (`userSINR_le_of_isFeasible`), sum-rate (`sumRate_le_sumRateUpperBound`), and
   fractional-programming (`fpSumRate_le_upperBound_of_isFeasible`) upper bounds under constraints
   `C₁` and `C₂`;
2. iterated Algorithm 1 trajectory `Alg1Trajectory` preserving feasibility and `0 ≤ ρ_t`, the
   four-step monotonic ascent chain, convergence via `tendsto_atTop_ciSup`, and a non-degenerate
   `M = N = K = 2` witness (`exists_alg1Trajectory_witness`).

## Main declarations

* `userSINR_le_of_isFeasible`, `sumRateUpperBound`, `sumRate_le_sumRateUpperBound`,
  `fpSumRate_le_upperBound_of_isFeasible`
* `Alg1Trajectory`, `Alg1Trajectory.obj`, `Alg1Trajectory.rho_nonneg`,
  `Alg1Trajectory.feasible`, `Alg1Trajectory.step_chain`, `Alg1Trajectory.monotone`,
  `Alg1Trajectory.obj_le_upperBound`, `Alg1Trajectory.bddAbove`, `Alg1Trajectory.tendsto_ciSup`,
  `exists_alg1Trajectory_witness`, `exists_alg1Trajectory_convergent_not_localOpt`

## Source correspondence

Corresponds to `ActiveRIS-double.tex` (`arXiv:2103.15154v8`):
* Section VI-A: Algorithm 1 ascent chain Eq. (33) and uniform upper bound
  from `(C_1)` and `(C_2)`.

## Formalization Notes

* **Section VI-A (Algorithm 1 local-optimality claim)**: monotonic ascent and uniform upper
  boundedness imply objective-value convergence (`Alg1Trajectory.tendsto_ciSup`) but do not
  imply convergence to a local optimum of `(P_o)` (`exists_alg1Trajectory_convergent_not_localOpt`
  gives a concrete `M = N = K = 2` convergent trajectory with `0 < λ₁`, `0 < μ`, strictly
  positive-definite KKT matrices, and `0 ≤ fpXi` whose limit is not a local maximizer of
  `sumRate` over diagonal feasible pairs `{ (Ψ, w) | IsFeasible sys Ψ w ∧ Ψ.IsDiag }`).
-/

public section

noncomputable section

open Filter
open scoped Topology ComplexOrder Matrix

namespace Papers.arxiv_2103_15154

private lemma norm_star_dotProduct_sq_le_vecNormSq {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ vecNormSq u * vecNormSq v := by
  have h1 : ‖star u ⬝ᵥ v‖ ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Pi.star_apply, norm_mul, norm_star]
  have h2 : (∑ i, ‖u i‖ * ‖v i‖) ^ 2 ≤ (∑ i, ‖u i‖ ^ 2) * ∑ i, ‖v i‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖u i‖) (fun i ↦ ‖v i‖)
  have h1sq : ‖star u ⬝ᵥ v‖ ^ 2 ≤ (∑ i, ‖u i‖ * ‖v i‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (star u ⬝ᵥ v)]) h1
  simpa only [vecNormSq_apply] using h1sq.trans h2

private lemma complex_norm_add_sq_le (a b : ℂ) :
    ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have hsq : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (a + b)]) htri
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- Under constraints `C₁` (`bsPower ≤ P_BS^max`) and `C₂` (`risPower ≤ P_A^max`), each user's
SINR `γ_k` is uniformly bounded above in terms of channel norms, power budgets, and `σ^2`. -/
theorem userSINR_le_of_isFeasible (sys : ActiveRISSystem)
    {Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ} {w : Fin sys.K → Fin sys.M → ℂ}
    (hfeas : IsFeasible sys Ψ w) (k : Fin sys.K) :
    userSINR sys Ψ w k ≤
      2 * (vecNormSq (sys.h k) * sys.pBsMax + vecNormSq (sys.f k) * sys.pAMax) / sys.σsq := by
  rcases (isFeasible_iff sys Ψ w).mp hfeas with ⟨hbs, hris⟩
  have hwk : vecNormSq (w k) ≤ sys.pBsMax := by
    have hle : vecNormSq (w k) ≤ bsPower sys w := by
      rw [bsPower_apply]
      exact Finset.single_le_sum (f := fun j ↦ vecNormSq (w j))
        (fun j _ ↦ vecNormSq_nonneg _) (Finset.mem_univ k)
    exact hle.trans hbs
  have hpsik : vecNormSq (Ψ *ᵥ (sys.G *ᵥ w k)) ≤ sys.pAMax := by
    have hsum : vecNormSq (Ψ *ᵥ (sys.G *ᵥ w k)) ≤ ∑ j, vecNormSq (Ψ *ᵥ (sys.G *ᵥ w j)) :=
      Finset.single_le_sum (f := fun j ↦ vecNormSq (Ψ *ᵥ (sys.G *ᵥ w j)))
        (fun j _ ↦ vecNormSq_nonneg _) (Finset.mem_univ k)
    have hadd : ∑ j, vecNormSq (Ψ *ᵥ (sys.G *ᵥ w j)) ≤ risPower sys Ψ w := by
      rw [risPower_apply]
      linarith [mul_nonneg (frobNormSq_nonneg Ψ) sys.hσvsq.le]
    exact (hsum.trans hadd).trans hris
  have hnum1 : ‖star (sys.h k) ⬝ᵥ w k‖ ^ 2 ≤ vecNormSq (sys.h k) * sys.pBsMax :=
    (norm_star_dotProduct_sq_le_vecNormSq (sys.h k) (w k)).trans
      (mul_le_mul_of_nonneg_left hwk (vecNormSq_nonneg _))
  have hnum2 : ‖star (sys.f k) ⬝ᵥ (Ψ *ᵥ (sys.G *ᵥ w k))‖ ^ 2 ≤
      vecNormSq (sys.f k) * sys.pAMax :=
    (norm_star_dotProduct_sq_le_vecNormSq (sys.f k) (Ψ *ᵥ (sys.G *ᵥ w k))).trans
      (mul_le_mul_of_nonneg_left hpsik (vecNormSq_nonneg _))
  have hnum : ‖star (equivChannel sys Ψ k) ⬝ᵥ w k‖ ^ 2 ≤
      2 * (vecNormSq (sys.h k) * sys.pBsMax + vecNormSq (sys.f k) * sys.pAMax) := by
    rw [star_equivChannel_dotProduct]
    exact (complex_norm_add_sq_le _ _).trans (by linarith)
  have hden : sys.σsq ≤ userInterferencePlusNoise sys Ψ w k := by
    rw [userInterferencePlusNoise_apply]
    have h1 : 0 ≤ ∑ j ∈ Finset.univ.erase k, ‖star (equivChannel sys Ψ k) ⬝ᵥ w j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ vecNormSq (Ψᴴ *ᵥ sys.f k) * sys.σvsq :=
      mul_nonneg (vecNormSq_nonneg _) sys.hσvsq.le
    linarith
  rw [userSINR_apply]
  have hnum_nn :
      0 ≤ 2 * (vecNormSq (sys.h k) * sys.pBsMax + vecNormSq (sys.f k) * sys.pAMax) := by
    have := sys.hP_bs.le
    have := sys.hP_a.le
    have := vecNormSq_nonneg (sys.h k)
    have := vecNormSq_nonneg (sys.f k)
    positivity
  exact div_le_div₀ hnum_nn hnum sys.hσsq hden

/-- Uniform sum-rate upper bound implied by power constraints `C₁` and `C₂`. -/
def sumRateUpperBound (sys : ActiveRISSystem) : ℝ :=
  ∑ k : Fin sys.K,
    Real.logb 2
      (1 + 2 * (vecNormSq (sys.h k) * sys.pBsMax + vecNormSq (sys.f k) * sys.pAMax) / sys.σsq)

lemma sumRateUpperBound_def (sys : ActiveRISSystem) :
    sumRateUpperBound sys =
      ∑ k : Fin sys.K,
        Real.logb 2 (1 + 2 * (vecNormSq (sys.h k) * sys.pBsMax +
          vecNormSq (sys.f k) * sys.pAMax) / sys.σsq) := by rfl

@[simp] lemma sumRateUpperBound_apply (sys : ActiveRISSystem) :
    sumRateUpperBound sys =
      ∑ k : Fin sys.K,
        Real.logb 2 (1 + 2 * (vecNormSq (sys.h k) * sys.pBsMax +
          vecNormSq (sys.f k) * sys.pAMax) / sys.σsq) := by rfl

/-- Uniform upper bound `sumRate sys Ψ w ≤ sumRateUpperBound sys` over all feasible `(Ψ, w)`. -/
theorem sumRate_le_sumRateUpperBound (sys : ActiveRISSystem)
    {Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ} {w : Fin sys.K → Fin sys.M → ℂ}
    (hfeas : IsFeasible sys Ψ w) :
    sumRate sys Ψ w ≤ sumRateUpperBound sys := by
  rw [sumRate_apply, sumRateUpperBound_apply]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Real.logb, Real.logb]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
  refine Real.log_le_log (by linarith [userSINR_nonneg sys Ψ w k]) ?_
  linarith [userSINR_le_of_isFeasible sys hfeas k]

/-- Uniform upper bound `fpSumRate sys Ψ w rho varpi ≤ ln(2) * sumRateUpperBound sys` for all
feasible `(Ψ, w)`, `∀ k, -1 < rho k`, and `varpi`. -/
theorem fpSumRate_le_upperBound_of_isFeasible (sys : ActiveRISSystem)
    {Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ} {w : Fin sys.K → Fin sys.M → ℂ}
    (hfeas : IsFeasible sys Ψ w) {rho : Fin sys.K → ℝ} (hρ : ∀ k, -1 < rho k)
    (varpi : Fin sys.K → ℂ) :
    fpSumRate sys Ψ w rho varpi ≤ Real.log 2 * sumRateUpperBound sys := by
  have h1 := fpSumRate_le_log_two_mul_sumRate sys Ψ w hρ varpi
  have h2 := mul_le_mul_of_nonneg_left (sumRate_le_sumRateUpperBound sys hfeas)
    (Real.log_pos one_lt_two).le
  exact h1.trans h2

/-- Trajectory generated by Algorithm 1: starting from a feasible
pair `(ψ₀, w₀)` and `ρ₀ ≥ 0`, each cycle sequentially updates `ρ`, `ϖ`, `w` (KKT optimal for
`(P_2)`), and `ψ` (KKT optimal for `(P_3)`). -/
structure Alg1Trajectory (sys : ActiveRISSystem) where
  /-- Active RIS precoding vector iterate `ψ^t` (so `Ψ^t = diag((ψ^t)^H)`). -/
  psi : ℕ → Fin sys.N → ℂ
  /-- Base-station beamforming vector iterate `w^t`. -/
  w : ℕ → Fin sys.K → Fin sys.M → ℂ
  /-- Lagrangian dual auxiliary variable iterate `ρ^t`. -/
  rho : ℕ → Fin sys.K → ℝ
  /-- Quadratic transform auxiliary variable iterate `ϖ^t`. -/
  varpi : ℕ → Fin sys.K → ℂ
  /-- Lagrange multiplier sequence `λ₁^t ≥ 0` for constraint `C₁` in `(P_2)`. -/
  lam1 : ℕ → ℝ
  /-- Lagrange multiplier sequence `λ₂^t ≥ 0` for constraint `C₂` in `(P_2)`. -/
  lam2 : ℕ → ℝ
  /-- Lagrange multiplier sequence `μ^t ≥ 0` for constraint `C₂` in `(P_3)`. -/
  mu : ℕ → ℝ
  /-- Initial dual variable nonnegativity `0 ≤ ρ^0_k`. -/
  hρ0 : ∀ k, 0 ≤ rho 0 k
  /-- Initial power feasibility `(Ψ^0, w^0)`. -/
  hfeas0 : IsFeasible sys (Matrix.diagonal (star (psi 0))) (w 0)
  /-- Step 1 update `ρ^{t+1}` via `rhoUpdateSharp`. -/
  hrho_step : ∀ t, rho (t + 1) = rhoUpdateSharp sys (Matrix.diagonal (star (psi t))) (w t) (varpi t)
  /-- Step 2 update `ϖ^{t+1}` via `varpiUpdate`. -/
  hvarpi_step : ∀ t,
    varpi (t + 1) = varpiUpdate sys (Matrix.diagonal (star (psi t))) (w t) (rho (t + 1))
  /-- Nonnegativity of multiplier `λ₁^t`. -/
  hlam1_nonneg : ∀ t, 0 ≤ lam1 t
  /-- Nonnegativity of multiplier `λ₂^t`. -/
  hlam2_nonneg : ∀ t, 0 ≤ lam2 t
  /-- Nonnegativity of multiplier `μ^t`. -/
  hmu_nonneg : ∀ t, 0 ≤ mu t
  /-- Feasibility of intermediate iterate `(Ψ^t, w^{t+1})` after solving `(P_2)`. -/
  hfeas_mid : ∀ t, IsFeasible sys (Matrix.diagonal (star (psi t))) (w (t + 1))
  /-- KKT stationarity for `(P_2)` at `w^{t+1}`. -/
  hstat_w : ∀ t,
    p2SystemMatrix sys (Matrix.diagonal (star (psi t))) (varpi (t + 1)) (lam1 t) (lam2 t) *ᵥ
        stackVec (w (t + 1)) =
      p2VecB sys (Matrix.diagonal (star (psi t))) (rho (t + 1)) (varpi (t + 1))
  /-- Complementary slackness of `C₁` at `w^{t+1}`. -/
  hcs_w₁ : ∀ t, lam1 t * (bsPower sys (w (t + 1)) - sys.pBsMax) = 0
  /-- Complementary slackness of `C₂` at `w^{t+1}` for fixed `Ψ^t`. -/
  hcs_w₂ : ∀ t, lam2 t * (risPower sys (Matrix.diagonal (star (psi t))) (w (t + 1)) -
    sys.pAMax) = 0
  /-- Active RIS power feasibility `C₂` of `ψ^{t+1}` after solving `(P_3)`. -/
  hfeas_next : ∀ t, risPower sys (Matrix.diagonal (star (psi (t + 1)))) (w (t + 1)) ≤ sys.pAMax
  /-- KKT stationarity for `(P_3)` at `ψ^{t+1}`. -/
  hstat_psi : ∀ t,
    p3SystemMatrix sys (w (t + 1)) (varpi (t + 1)) (mu t) *ᵥ psi (t + 1) =
      p3VecUpsilon sys (w (t + 1)) (rho (t + 1)) (varpi (t + 1))
  /-- Complementary slackness of `C₂` at `ψ^{t+1}`. -/
  hcs_psi : ∀ t,
    mu t * (risPower sys (Matrix.diagonal (star (psi (t + 1)))) (w (t + 1)) - sys.pAMax) = 0

/-- Objective value `R'_sum(w^t, Ψ^t, ρ^t, ϖ^t)` along an Algorithm 1 trajectory. -/
def Alg1Trajectory.obj {sys : ActiveRISSystem} (traj : Alg1Trajectory sys) (t : ℕ) : ℝ :=
  fpSumRate sys (Matrix.diagonal (star (traj.psi t))) (traj.w t) (traj.rho t) (traj.varpi t)

lemma Alg1Trajectory.obj_def {sys : ActiveRISSystem} (traj : Alg1Trajectory sys) :
    traj.obj = fun t ↦
      fpSumRate sys (Matrix.diagonal (star (traj.psi t))) (traj.w t)
        (traj.rho t) (traj.varpi t) := by rfl

@[simp] lemma Alg1Trajectory.obj_apply {sys : ActiveRISSystem} (traj : Alg1Trajectory sys)
    (t : ℕ) :
    traj.obj t =
      fpSumRate sys (Matrix.diagonal (star (traj.psi t))) (traj.w t)
        (traj.rho t) (traj.varpi t) := by rfl

/-- Nonnegativity `0 ≤ ρ^t_k` holds for every iteration `t` along `Alg1Trajectory`. -/
theorem Alg1Trajectory.rho_nonneg {sys : ActiveRISSystem} (traj : Alg1Trajectory sys)
    (t : ℕ) (k : Fin sys.K) : 0 ≤ traj.rho t k := by
  cases t with
  | zero => exact traj.hρ0 k
  | succ t =>
    rw [traj.hrho_step t]
    exact rhoUpdateSharp_nonneg sys (Matrix.diagonal (star (traj.psi t))) (traj.w t)
      (traj.varpi t) k

/-- Joint power feasibility `C₁` and `C₂` holds at every iteration `t` along `Alg1Trajectory`. -/
theorem Alg1Trajectory.feasible {sys : ActiveRISSystem} (traj : Alg1Trajectory sys) (t : ℕ) :
    IsFeasible sys (Matrix.diagonal (star (traj.psi t))) (traj.w t) := by
  cases t with
  | zero => exact traj.hfeas0
  | succ t =>
    exact (isFeasible_iff sys (Matrix.diagonal (star (traj.psi (t + 1)))) (traj.w (t + 1))).mpr
      ⟨(isFeasible_iff sys (Matrix.diagonal (star (traj.psi t))) (traj.w (t + 1)) |>.mp
        (traj.hfeas_mid t)).1, traj.hfeas_next t⟩

/-- Four-step monotonic ascent chain `(d) ≤ (c) ≤ (b) ≤ (a)` at iteration `t`. -/
theorem Alg1Trajectory.step_chain {sys : ActiveRISSystem} (traj : Alg1Trajectory sys) (t : ℕ) :
    let Ψ_t := Matrix.diagonal (star (traj.psi t))
    let Ψ_next := Matrix.diagonal (star (traj.psi (t + 1)))
    fpSumRate sys Ψ_t (traj.w t) (traj.rho t) (traj.varpi t) ≤
        fpSumRate sys Ψ_t (traj.w t) (traj.rho (t + 1)) (traj.varpi t) ∧
      fpSumRate sys Ψ_t (traj.w t) (traj.rho (t + 1)) (traj.varpi t) ≤
        fpSumRate sys Ψ_t (traj.w t) (traj.rho (t + 1)) (traj.varpi (t + 1)) ∧
      fpSumRate sys Ψ_t (traj.w t) (traj.rho (t + 1)) (traj.varpi (t + 1)) ≤
        fpSumRate sys Ψ_t (traj.w (t + 1)) (traj.rho (t + 1)) (traj.varpi (t + 1)) ∧
      fpSumRate sys Ψ_t (traj.w (t + 1)) (traj.rho (t + 1)) (traj.varpi (t + 1)) ≤
        fpSumRate sys Ψ_next (traj.w (t + 1)) (traj.rho (t + 1)) (traj.varpi (t + 1)) := by
  have hcyc := algorithm1_cycle_monotone sys (traj.rho_nonneg t) (traj.feasible t)
    (traj.hfeas_mid t) (traj.hfeas_next t) (traj.hlam1_nonneg t) (traj.hlam2_nonneg t)
    (traj.hmu_nonneg t) (by rw [← traj.hrho_step t, ← traj.hvarpi_step t]; exact traj.hstat_w t)
    (traj.hcs_w₁ t) (traj.hcs_w₂ t)
    (by rw [← traj.hrho_step t, ← traj.hvarpi_step t]; exact traj.hstat_psi t) (traj.hcs_psi t)
  dsimp only at hcyc ⊢
  rw [← traj.hrho_step t] at hcyc
  rw [← traj.hvarpi_step t] at hcyc
  exact hcyc.2

/-- Monotonicity of `t ↦ R'_sum(w^t, Ψ^t, ρ^t, ϖ^t)` along `Alg1Trajectory`. -/
theorem Alg1Trajectory.monotone {sys : ActiveRISSystem} (traj : Alg1Trajectory sys) :
    Monotone traj.obj := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rcases traj.step_chain t with ⟨h1, h2, h3, h4⟩
  rw [traj.obj_apply, traj.obj_apply]
  exact h1.trans (h2.trans (h3.trans h4))

/-- Uniform upper bound on every iterate of `Alg1Trajectory` from `C₁` and `C₂`. -/
theorem Alg1Trajectory.obj_le_upperBound {sys : ActiveRISSystem} (traj : Alg1Trajectory sys)
    (t : ℕ) : traj.obj t ≤ Real.log 2 * sumRateUpperBound sys := by
  rw [traj.obj_apply]
  exact fpSumRate_le_upperBound_of_isFeasible sys (traj.feasible t)
    (fun k ↦ by linarith [traj.rho_nonneg t k]) (traj.varpi t)

/-- Range boundedness of `traj.obj`. -/
theorem Alg1Trajectory.bddAbove {sys : ActiveRISSystem} (traj : Alg1Trajectory sys) :
    BddAbove (Set.range traj.obj) :=
  ⟨Real.log 2 * sumRateUpperBound sys, by
    rintro _ ⟨t, rfl⟩
    exact traj.obj_le_upperBound t⟩

/-- **Algorithm 1 convergence**: the monotonically non-decreasing and uniformly
upper-bounded objective sequence `traj.obj` converges to `⨆ t, traj.obj t`, bounded above by
`ln(2) * sumRateUpperBound sys`. -/
theorem Alg1Trajectory.tendsto_ciSup {sys : ActiveRISSystem} (traj : Alg1Trajectory sys) :
    Tendsto traj.obj atTop (𝓝 (⨆ t, traj.obj t)) ∧
      ⨆ t, traj.obj t ≤ Real.log 2 * sumRateUpperBound sys :=
  ⟨tendsto_atTop_ciSup traj.monotone traj.bddAbove,
    ciSup_le fun t ↦ traj.obj_le_upperBound t⟩

/-- Non-vacuity witness for `Alg1Trajectory` on a strictly non-degenerate `ActiveRISSystem`
(`M = N = K = 2`, `G = I_2`, `h = (1/2) I_2`, `f = I_2`, `0 < λ₁`, `0 < μ`, `sumRate = 4`,
`0 < obj 0`). -/
theorem exists_alg1Trajectory_witness :
    ∃ (sys : ActiveRISSystem) (traj : Alg1Trajectory sys),
      sys.M = 2 ∧ sys.N = 2 ∧ sys.K = 2 ∧
      (∀ t, 0 < traj.lam1 t) ∧ (∀ t, 0 < traj.mu t) ∧
      0 < sumRate sys (Matrix.diagonal (star (traj.psi 0))) (traj.w 0) ∧
      0 < traj.obj 0 := by
  let sys : ActiveRISSystem :=
    { M := 2, N := 2, K := 2, G := 1,
      h := fun k m ↦ if k = m then 1 / 2 else 0,
      f := fun k m ↦ if k = m then 1 else 0,
      σsq := 1 / 2, σvsq := 1 / 4, pBsMax := 2, pAMax := 5 / 2,
      hσsq := by norm_num, hσvsq := by norm_num, hP_bs := by norm_num, hP_a := by norm_num }
  let psi₀ : Fin sys.N → ℂ := fun _ ↦ 1
  let w₀ : Fin sys.K → Fin sys.M → ℂ := fun k m ↦ if k = m then 1 else 0
  let rho₀ : Fin sys.K → ℝ := fun _ ↦ 3
  let varpi₀ : Fin sys.K → ℂ := fun _ ↦ 1
  have hΨ : Matrix.diagonal (star psi₀) = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [psi₀]
  have hbs : bsPower sys w₀ = 2 := by
    simp [sys, w₀, bsPower_apply, vecNormSq_apply, Fin.sum_univ_two]; norm_num
  have hris : risPower sys (Matrix.diagonal (star psi₀)) w₀ = 5 / 2 := by
    rw [hΨ]
    simp [sys, w₀, risPower_apply, frobNormSq_apply, vecNormSq_apply, Fin.sum_univ_two]; norm_num
  have hfeas : IsFeasible sys (Matrix.diagonal (star psi₀)) w₀ := by
    rw [isFeasible_iff, hbs, hris]; norm_num [sys]
  have hxi (k : Fin sys.K) : fpXi sys (Matrix.diagonal (star psi₀)) w₀ varpi₀ k = 3 / 2 := by
    rw [hΨ]
    fin_cases k <;> simp [sys, w₀, varpi₀, fpXi_apply, equivChannel_apply, dotProduct] <;> norm_num
  have hrho : rhoUpdateSharp sys (Matrix.diagonal (star psi₀)) w₀ varpi₀ = rho₀ := by
    funext k
    rw [rhoUpdateSharp_apply, hxi k, Optimization.lagrangianDualRhoOpt_of_nonneg (by norm_num)]
    have hsq : Real.sqrt ((3 / 2 : ℝ) ^ 2 + 4) = 5 / 2 := by
      rw [show (3 / 2 : ℝ) ^ 2 + 4 = (5 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]; norm_num [rho₀]
  have h4 : Real.sqrt (1 + (3 : ℝ)) = 2 := by
    rw [show (1 + (3 : ℝ)) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hconj2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
  have hnorm32 : ‖(2⁻¹ + 1 : ℂ)‖ = 3 / 2 := by
    rw [show (2⁻¹ + 1 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
  have hnorm32c : (↑‖(2⁻¹ + 1 : ℂ)‖ : ℂ) = 3 / 2 := by rw [hnorm32]; push_cast; rfl
  have hvarpi : varpiUpdate sys (Matrix.diagonal (star psi₀)) w₀ rho₀ = varpi₀ := by
    funext k; rw [hΨ]
    fin_cases k <;>
      simp [sys, w₀, rho₀, varpi₀, varpiUpdate_apply, equivChannel_apply, dotProduct,
        vecNormSq_apply, Fin.sum_univ_two, h4, hconj2, hnorm32c] <;> norm_num
  have hstat_w :
      p2SystemMatrix sys (Matrix.diagonal (star psi₀)) varpi₀ (3 / 4) 0 *ᵥ stackVec w₀ =
        p2VecB sys (Matrix.diagonal (star psi₀)) rho₀ varpi₀ := by
    rw [hΨ]; ext ⟨k, m⟩
    fin_cases k <;> fin_cases m <;>
      simp [sys, w₀, rho₀, varpi₀, p2SystemMatrix_apply, p2MatA_apply, p2VecB_apply,
        Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.vecMulVec_apply, equivChannel_apply, stackVec_apply, h4, map_ofNat] <;> norm_num
  have hstat_psi :
      p3SystemMatrix sys w₀ varpi₀ (1 / 5) *ᵥ psi₀ = p3VecUpsilon sys w₀ rho₀ varpi₀ := by
    ext i
    fin_cases i <;>
      simp [sys, psi₀, w₀, rho₀, varpi₀, p3SystemMatrix_apply, p3MatOmega_apply, p3MatPi_apply,
        p3VecUpsilon_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.vecMulVec_apply,
        Fin.sum_univ_two, h4] <;> norm_num
  let traj : Alg1Trajectory sys :=
    { psi := fun _ ↦ psi₀, w := fun _ ↦ w₀, rho := fun _ ↦ rho₀, varpi := fun _ ↦ varpi₀,
      lam1 := fun _ ↦ 3 / 4, lam2 := fun _ ↦ 0, mu := fun _ ↦ 1 / 5,
      hρ0 := fun _ ↦ by norm_num [rho₀], hfeas0 := hfeas,
      hrho_step := fun _ ↦ hrho.symm, hvarpi_step := fun _ ↦ hvarpi.symm,
      hlam1_nonneg := fun _ ↦ by norm_num, hlam2_nonneg := fun _ ↦ le_rfl,
      hmu_nonneg := fun _ ↦ by norm_num, hfeas_mid := fun _ ↦ hfeas,
      hstat_w := fun _ ↦ hstat_w, hcs_w₁ := fun _ ↦ by rw [hbs]; norm_num [sys],
      hcs_w₂ := fun _ ↦ zero_mul _, hfeas_next := fun _ ↦ by rw [hris],
      hstat_psi := fun _ ↦ hstat_psi, hcs_psi := fun _ ↦ by rw [hris]; norm_num [sys] }
  have hsinr (k : Fin sys.K) :
      userSINR sys (Matrix.diagonal (star (traj.psi 0))) (traj.w 0) k = 3 := by
    change userSINR sys (Matrix.diagonal (star psi₀)) w₀ k = 3
    have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
    rw [hΨ]
    fin_cases k
    · simp [sys, w₀, userSINR_apply, equivChannel_apply, userInterferencePlusNoise_apply,
        dotProduct, vecNormSq_apply, Fin.sum_univ_two, he0, hconj2, hnorm32]; norm_num
    · simp [sys, w₀, userSINR_apply, equivChannel_apply, userInterferencePlusNoise_apply,
        dotProduct, vecNormSq_apply, Fin.sum_univ_two, he1, hconj2, hnorm32]; norm_num
  have hrate : sumRate sys (Matrix.diagonal (star (traj.psi 0))) (traj.w 0) = 4 := by
    rw [sumRate_apply, Fin.sum_univ_two, hsinr 0, hsinr 1,
      show (1 + (3 : ℝ)) = (2 : ℝ) ^ 2 by norm_num, Real.logb, Real.log_pow]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    field_simp; norm_num
  have hobj : traj.obj 0 = Real.log 2 * 4 := by
    rw [traj.obj_apply]
    change fpSumRate sys (Matrix.diagonal (star psi₀)) w₀ rho₀ varpi₀ = Real.log 2 * 4
    rw [(fpSumRate_eq_log_two_mul_sumRate_iff sys (Matrix.diagonal (star psi₀)) w₀
        (fun k ↦ by norm_num [rho₀]) varpi₀).mpr fun k ↦ ⟨by
          change rho₀ k = userSINR sys (Matrix.diagonal (star (traj.psi 0))) (traj.w 0) k
          rw [hsinr k], by rw [← hvarpi, varpiUpdate_apply]⟩, hrate]
  exact ⟨sys, traj, rfl, rfl, rfl, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    by rw [hrate]; norm_num, by rw [hobj]; exact mul_pos (Real.log_pos one_lt_two) (by norm_num)⟩

/-- **Counterexample to local optimality in Algorithm 1 (Section VI-A)**:
there exists a non-degenerate `M = N = K = 2` active RIS system and a valid `Alg1Trajectory`
with strictly positive Lagrange multipliers (`0 < λ₁`, `0 < μ`), strictly positive-definite
`(P_2)` and `(P_3)` KKT matrices, `0 ≤ fpXi` at every step (so Eq. (14) requires no clamping),
and convergent iterates (`Ψ^t = Ψ₀`, `w^t = w₀`), whose limit `(Ψ₀, w₀)` is **not** a local
maximizer of `sumRate` on `{ (Ψ, w) | IsFeasible sys Ψ w ∧ Ψ.IsDiag }`: every neighborhood of
`(Ψ₀, w₀)` contains a diagonal feasible `(Ψ', w')` with strictly larger `sumRate`. -/
theorem exists_alg1Trajectory_convergent_not_localOpt :
    ∃ (sys : ActiveRISSystem) (traj : Alg1Trajectory sys)
      (ΨStar : Matrix (Fin sys.N) (Fin sys.N) ℂ) (wStar : Fin sys.K → Fin sys.M → ℂ),
      sys.M = 2 ∧ sys.N = 2 ∧ sys.K = 2 ∧
      (∀ t, 0 < traj.lam1 t) ∧ (∀ t, 0 < traj.mu t) ∧
      (∀ t, (p2SystemMatrix sys (Matrix.diagonal (star (traj.psi t))) (traj.varpi (t + 1))
        (traj.lam1 t) (traj.lam2 t)).PosDef) ∧
      (∀ t, (p3SystemMatrix sys (traj.w (t + 1)) (traj.varpi (t + 1)) (traj.mu t)).PosDef) ∧
      (∀ t k, 0 ≤ fpXi sys (Matrix.diagonal (star (traj.psi t))) (traj.w t) (traj.varpi t) k) ∧
      Tendsto (fun t ↦ Matrix.diagonal (star (traj.psi t))) atTop (𝓝 ΨStar) ∧
      Tendsto traj.w atTop (𝓝 wStar) ∧
      IsFeasible sys ΨStar wStar ∧ ΨStar.IsDiag ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ (Ψ' : Matrix (Fin sys.N) (Fin sys.N) ℂ) (w' : Fin sys.K → Fin sys.M → ℂ),
          IsFeasible sys Ψ' w' ∧ Ψ'.IsDiag ∧
          (∀ i j, ‖Ψ' i j - ΨStar i j‖ < ε) ∧
          (∀ k m, ‖w' k m - wStar k m‖ < ε) ∧
          sumRate sys ΨStar wStar < sumRate sys Ψ' w' := by
  let sys : ActiveRISSystem :=
    { M := 2, N := 2, K := 2, G := 1,
      h := fun k m ↦ if k = 0 ∧ m = 0 then 1 / 2 else if k = 1 ∧ m = 1 then 4 else 0,
      f := fun k m ↦ if k = m then 1 else 0,
      σsq := 1 / 2, σvsq := 1 / 4, pBsMax := 1, pAMax := 5 / 4,
      hσsq := by norm_num, hσvsq := by norm_num, hP_bs := by norm_num, hP_a := by norm_num }
  let psi₀ : Fin sys.N → ℂ := fun i ↦ if i = 0 then 1 else 0
  let w₀ : Fin sys.K → Fin sys.M → ℂ := fun k m ↦ if k = 0 ∧ m = 0 then 1 else 0
  let rho₀ : Fin sys.K → ℝ := fun k ↦ if k = 0 then 3 else 0
  let varpi₀ : Fin sys.K → ℂ := fun k ↦ if k = 0 then 1 else 0
  let Ψ₀ : Matrix (Fin sys.N) (Fin sys.N) ℂ := Matrix.diagonal (star psi₀)
  have hΨ : Ψ₀ = Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ψ₀, psi₀]
  have hbs : bsPower sys w₀ = 1 := by
    simp [sys, w₀, bsPower_apply, vecNormSq_apply, Fin.sum_univ_two]
  have hris : risPower sys Ψ₀ w₀ = 5 / 4 := by
    rw [hΨ]
    simp [sys, w₀, risPower_apply, frobNormSq_apply, vecNormSq_apply, Fin.sum_univ_two,
      Matrix.mulVec_diagonal]
    norm_num
  have hfeas : IsFeasible sys Ψ₀ w₀ := by
    rw [isFeasible_iff, hbs, hris]; norm_num [sys]
  have hxi (k : Fin sys.K) : fpXi sys Ψ₀ w₀ varpi₀ k = if k = 0 then 3 / 2 else 0 := by
    rw [hΨ]
    fin_cases k <;>
      simp [sys, w₀, varpi₀, fpXi_apply, equivChannel_apply, dotProduct, Matrix.mulVec_diagonal]
    norm_num
  have hrho : rhoUpdateSharp sys Ψ₀ w₀ varpi₀ = rho₀ := by
    funext k
    rw [rhoUpdateSharp_apply, hxi k]
    fin_cases k
    · change Optimization.lagrangianDualRhoOpt (3 / 2) = 3
      rw [Optimization.lagrangianDualRhoOpt_of_nonneg (by norm_num)]
      have hsq : Real.sqrt ((3 / 2 : ℝ) ^ 2 + 4) = 5 / 2 := by
        rw [show (3 / 2 : ℝ) ^ 2 + 4 = (5 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq]; norm_num
    · change Optimization.lagrangianDualRhoOpt 0 = 0
      rw [Optimization.lagrangianDualRhoOpt_of_nonneg le_rfl]
      norm_num
  have h4 : Real.sqrt (1 + (3 : ℝ)) = 2 := by
    rw [show (1 + (3 : ℝ)) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hconj2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
  have hvarpi : varpiUpdate sys Ψ₀ w₀ rho₀ = varpi₀ := by
    funext k; rw [hΨ]
    fin_cases k <;>
      simp [sys, w₀, rho₀, varpi₀, varpiUpdate_apply, equivChannel_apply, dotProduct,
        vecNormSq_apply, Fin.sum_univ_two, Matrix.mulVec_diagonal, h4, hconj2]
    norm_num
  have hstat_w :
      p2SystemMatrix sys Ψ₀ varpi₀ (3 / 4) 0 *ᵥ stackVec w₀ = p2VecB sys Ψ₀ rho₀ varpi₀ := by
    rw [hΨ]; ext ⟨k, m⟩
    fin_cases k <;> fin_cases m <;>
      simp [sys, w₀, rho₀, varpi₀, p2SystemMatrix_apply, p2MatA_apply, p2VecB_apply,
        Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.vecMulVec_apply, equivChannel_apply, stackVec_apply, h4, map_ofNat]
    norm_num
  have hstat_psi :
      p3SystemMatrix sys w₀ varpi₀ (1 / 5) *ᵥ psi₀ = p3VecUpsilon sys w₀ rho₀ varpi₀ := by
    ext i
    fin_cases i <;>
      simp [sys, psi₀, w₀, rho₀, varpi₀, p3SystemMatrix_apply, p3MatOmega_apply, p3MatPi_apply,
        p3VecUpsilon_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.vecMulVec_apply,
        Fin.sum_univ_two, h4]
    norm_num
  let traj : Alg1Trajectory sys :=
    { psi := fun _ ↦ psi₀, w := fun _ ↦ w₀, rho := fun _ ↦ rho₀, varpi := fun _ ↦ varpi₀,
      lam1 := fun _ ↦ 3 / 4, lam2 := fun _ ↦ 0, mu := fun _ ↦ 1 / 5,
      hρ0 := fun k ↦ by fin_cases k <;> norm_num [rho₀],
      hfeas0 := hfeas,
      hrho_step := fun _ ↦ hrho.symm, hvarpi_step := fun _ ↦ hvarpi.symm,
      hlam1_nonneg := fun _ ↦ by norm_num, hlam2_nonneg := fun _ ↦ le_rfl,
      hmu_nonneg := fun _ ↦ by norm_num, hfeas_mid := fun _ ↦ hfeas,
      hstat_w := fun _ ↦ hstat_w, hcs_w₁ := fun _ ↦ by rw [hbs]; norm_num [sys],
      hcs_w₂ := fun _ ↦ zero_mul _, hfeas_next := fun _ ↦ by rw [hris],
      hstat_psi := fun _ ↦ hstat_psi, hcs_psi := fun _ ↦ by rw [hris]; norm_num [sys] }
  have hp2_pd : ∀ t, (p2SystemMatrix sys (Matrix.diagonal (star (traj.psi t)))
      (traj.varpi (t + 1)) (traj.lam1 t) (traj.lam2 t)).PosDef := fun t ↦
    p2SystemMatrix_posDef sys _ _ (by norm_num [traj]) le_rfl
  have hp3_pd : ∀ t, (p3SystemMatrix sys (traj.w (t + 1)) (traj.varpi (t + 1))
      (traj.mu t)).PosDef := fun t ↦
    p3SystemMatrix_posDef sys _ _ (by norm_num [traj])
  have hnorm32 : ‖(2⁻¹ + 1 : ℂ)‖ = 3 / 2 := by
    rw [show (2⁻¹ + 1 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
  have hsinr0_0 : userSINR sys Ψ₀ w₀ 0 = 3 := by
    have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [hΨ]
    simp [sys, w₀, userSINR_apply, equivChannel_apply, userInterferencePlusNoise_apply,
      dotProduct, vecNormSq_apply, Fin.sum_univ_two, Matrix.mulVec_diagonal, he0, hconj2,
      hnorm32]
    norm_num
  have hsinr0_1 : userSINR sys Ψ₀ w₀ 1 = 0 := by
    simp [sys, w₀, userSINR_apply, dotProduct, Fin.sum_univ_two]
  have hrate0 : sumRate sys Ψ₀ w₀ = Real.logb 2 4 := by
    rw [sumRate_apply, Fin.sum_univ_two, hsinr0_0, hsinr0_1]
    norm_num [Real.logb_one]
  have hxi_nn : ∀ t k,
      0 ≤ fpXi sys (Matrix.diagonal (star (traj.psi t))) (traj.w t) (traj.varpi t) k := by
    intro _ k
    change 0 ≤ fpXi sys Ψ₀ w₀ varpi₀ k
    rw [hxi k]
    split_ifs <;> norm_num
  have hΨ_diag : Ψ₀.IsDiag := by
    rw [hΨ]
    exact Matrix.isDiag_diagonal _
  refine ⟨sys, traj, Ψ₀, w₀, rfl, rfl, rfl, fun _ ↦ by norm_num [traj],
    fun _ ↦ by norm_num [traj], hp2_pd, hp3_pd, hxi_nn, tendsto_const_nhds, tendsto_const_nhds,
    hfeas, hΨ_diag, ?_⟩
  intro ε hε
  let δ : ℝ := min (1 / 2) ((ε / 2) ^ 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (sq_pos_of_pos (half_pos hε))
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_sq : δ ≤ (ε / 2) ^ 2 := min_le_right _ _
  have hδ_lt_ε : δ < ε := by
    by_cases hε2 : ε ≤ 2
    · exact hδ_le_sq.trans_lt (by nlinarith)
    · exact hδ_le_half.trans_lt (by linarith)
  let w' : Fin sys.K → Fin sys.M → ℂ := fun k m ↦
    if k = 0 ∧ m = 0 then (Real.sqrt (1 - δ) : ℂ)
    else if k = 1 ∧ m = 1 then (Real.sqrt δ : ℂ) else 0
  have h1mδ : 0 ≤ 1 - δ := by linarith
  have hfeas' : IsFeasible sys Ψ₀ w' := by
    rw [isFeasible_iff]
    have hbs' : bsPower sys w' = 1 := by
      simp [sys, w', bsPower_apply, vecNormSq_apply, Fin.sum_univ_two,
        Real.sq_sqrt h1mδ, Real.sq_sqrt hδ_pos.le]
    have hris' : risPower sys Ψ₀ w' = 5 / 4 - δ := by
      have h1 : Real.sqrt (1 - δ) ^ 2 = 1 - δ := Real.sq_sqrt h1mδ
      have hris_eq : risPower sys Ψ₀ w' = (1 - δ) + 4⁻¹ := by
        rw [hΨ]
        simp [sys, w', risPower_apply, frobNormSq_apply, vecNormSq_apply, Fin.sum_univ_two,
          Matrix.mulVec_diagonal, h1]
      rw [hris_eq]; ring
    rw [hbs', hris']
    exact ⟨le_rfl, by norm_num [sys]; linarith⟩
  have hw_close : ∀ k m, ‖w' k m - w₀ k m‖ < ε := by
    intro k m
    fin_cases k <;> fin_cases m
    · change ‖(Real.sqrt (1 - δ) : ℂ) - 1‖ < ε
      have hsq_le_one : Real.sqrt (1 - δ) ≤ 1 :=
        Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩
      have hsq_ge : 1 - δ ≤ Real.sqrt (1 - δ) :=
        Real.le_sqrt_of_sq_le (by nlinarith)
      rw [show (Real.sqrt (1 - δ) : ℂ) - 1 = ((Real.sqrt (1 - δ) - 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonpos (by linarith), neg_sub]
      linarith
    · simpa [w', w₀] using hε
    · simpa [w', w₀] using hε
    · change ‖(Real.sqrt δ : ℂ) - 0‖ < ε
      rw [sub_zero, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact (Real.sqrt_le_sqrt hδ_le_sq).trans_lt (by
        rw [Real.sqrt_sq (half_pos hε).le]; linarith)
  have hsinr'_0 : userSINR sys Ψ₀ w' 0 = 3 * (1 - δ) := by
    have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    have h1 : |Real.sqrt (1 - δ)| = Real.sqrt (1 - δ) := abs_of_nonneg (Real.sqrt_nonneg _)
    have h2 : (3 / 2 * Real.sqrt (1 - δ)) ^ 2 = 9 / 4 * (1 - δ) := by
      rw [mul_pow, Real.sq_sqrt h1mδ]; ring
    have hsinr_eq : userSINR sys Ψ₀ w' 0 = 9 / 4 * (1 - δ) / (4⁻¹ + 2⁻¹) := by
      rw [hΨ]
      simp [sys, w', userSINR_apply, equivChannel_apply, userInterferencePlusNoise_apply,
        dotProduct, vecNormSq_apply, Fin.sum_univ_two, Matrix.mulVec_diagonal, he0, hconj2,
        hnorm32, h1, h2]
    rw [hsinr_eq]; ring
  have hsinr'_1 : userSINR sys Ψ₀ w' 1 = 32 * δ := by
    have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
    have h1 : |Real.sqrt δ| = Real.sqrt δ := abs_of_nonneg (Real.sqrt_nonneg _)
    have h2 : (4 * Real.sqrt δ) ^ 2 = 16 * δ := by
      rw [mul_pow, Real.sq_sqrt hδ_pos.le]; ring
    have hsinr_eq : userSINR sys Ψ₀ w' 1 = 16 * δ / 2⁻¹ := by
      rw [hΨ]
      simp [sys, w', userSINR_apply, equivChannel_apply, userInterferencePlusNoise_apply,
        dotProduct, vecNormSq_apply, Fin.sum_univ_two, Matrix.mulVec_diagonal, he1, h1, h2]
    rw [hsinr_eq]; ring
  have hrate' : sumRate sys Ψ₀ w' = Real.logb 2 ((1 + 3 * (1 - δ)) * (1 + 32 * δ)) := by
    rw [sumRate_apply, Fin.sum_univ_two, hsinr'_0, hsinr'_1, Real.logb, Real.logb, ← add_div,
      ← Real.log_mul (by linarith) (by linarith), ← Real.logb]
  have hprod_gt : (4 : ℝ) < (1 + 3 * (1 - δ)) * (1 + 32 * δ) := by nlinarith
  have hrate_lt : sumRate sys Ψ₀ w₀ < sumRate sys Ψ₀ w' := by
    rw [hrate0, hrate', Real.logb, Real.logb]
    exact div_lt_div_of_pos_right (Real.log_lt_log (by norm_num) hprod_gt)
      (Real.log_pos one_lt_two)
  exact ⟨Ψ₀, w', hfeas', hΨ_diag, fun i j ↦ by simpa using hε, hw_close, hrate_lt⟩

end Papers.arxiv_2103_15154
