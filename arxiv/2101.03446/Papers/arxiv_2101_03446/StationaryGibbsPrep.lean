module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Foster, Terry Lyons, Harald
   Oberhauser, "The shifted ODE method for underdamped Langevin MCMC", arXiv:2101.03446 (v2),
   https://arxiv.org/abs/2101.03446. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03446.GaussianSmoothingBounds
public import Papers.arxiv_2101_03446.ULDProcess
public import
  PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.KolmogorovClassical
public import
  PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.KolmogorovExpectation

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Block Diffusion Setup, Slice Integrability, and Fubini Decompositions for Gibbs IBP

Prepares the Kolmogorov generator identification and coordinate-slice Fubini decompositions used
to prove stationary Gibbs invariance of the underdamped Langevin diffusion:
* `uldDiffMat`, `uldSqrtMat`, `canonBotBM`: degenerate block diffusion matrix and canonical
  velocity Brownian motion on `Euc (d + d)`.
* `euc2SumEquiv_uldFlow_eq_pathwiseFlow`, `uldDrift_contDiff_and_d2_bound`: embedding into
  `ProbabilityTheory.pathwiseFlow` and global `C^2` drift derivative bounds.
* `exists_bounds_of_contDiff_hasCompactSupport_euc`, `integrable_poly_mul_exp_neg_uldHamiltonian`,
  `integrable_1d_slice_x`, `integrable_1d_slice_v`: slice and polynomial-Gibbs integrability.
* `decomp_euc2_slice_x`, `decomp_euc2_slice_v`: coordinate-line Fubini decompositions on `Euc2 d`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff InnerProductSpace MatrixOrder ENNReal NNReal Real Topology

namespace Papers.arxiv_2101_03446

section BlockDiffusion

/-- Degenerate diffusion covariance matrix `diag(0, γ u I_d)` on `Euc (d + d)`. -/
noncomputable def uldDiffMat (d : ℕ) (γ u : ℝ) :
    Matrix (Fin (d + d)) (Fin (d + d)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℝ) 0 0
      ((γ * u) • (1 : Matrix (Fin d) (Fin d) ℝ)))

lemma uldDiffMat_def (d : ℕ) (γ u : ℝ) :
    uldDiffMat d γ u =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℝ) 0 0
          ((γ * u) • (1 : Matrix (Fin d) (Fin d) ℝ))) := rfl

/-- Dispersion square-root matrix `diag(0, σ I_d)` on `Euc (d + d)` (`σ = √(2 γ u)`). -/
noncomputable def uldSqrtMat (d : ℕ) (γ u : ℝ) :
    Matrix (Fin (d + d)) (Fin (d + d)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℝ) 0 0
      (sigmaVal γ u • (1 : Matrix (Fin d) (Fin d) ℝ)))

lemma uldSqrtMat_def (d : ℕ) (γ u : ℝ) :
    uldSqrtMat d γ u =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℝ) 0 0
          (sigmaVal γ u • (1 : Matrix (Fin d) (Fin d) ℝ))) := rfl

lemma posSemidef_fromBlocks_zero_diag {d : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℝ) 0 0
        (c • (1 : Matrix (Fin d) (Fin d) ℝ)))).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext k l
    obtain ⟨sk, rfl⟩ := finSumFinEquiv.surjective k
    obtain ⟨sl, rfl⟩ := finSumFinEquiv.surjective l
    simp only [Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, star_trivial]
    cases sk <;> cases sl <;> simp [Matrix.one_apply, eq_comm]
  · simp only [star_trivial]
    have hmul :
        Matrix.mulVec
          (Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℝ) 0 0
              (c • (1 : Matrix (Fin d) (Fin d) ℝ)))) x =
          fun k ↦ match finSumFinEquiv.symm k with
            | Sum.inl _ => 0
            | Sum.inr i => c * x (finSumFinEquiv (Sum.inr i)) := by
      ext k
      obtain ⟨sk, rfl⟩ := finSumFinEquiv.surjective k
      rw [Matrix.mulVec, dotProduct, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      cases sk with
      | inl i =>
          simp only [Equiv.symm_apply_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
            zero_mul, Finset.sum_const_zero, add_zero]
      | inr i =>
          simp only [Equiv.symm_apply_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
            zero_mul, Finset.sum_const_zero, zero_add,
            Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_zero, mul_one, ite_mul]
          simp
    rw [hmul, dotProduct, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply, mul_zero, Finset.sum_const_zero, zero_add]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    calc 0 ≤ c * (x (finSumFinEquiv (Sum.inr i))) ^ 2 := mul_nonneg hc (sq_nonneg _)
      _ = x (finSumFinEquiv (Sum.inr i)) * (c * x (finSumFinEquiv (Sum.inr i))) := by ring

lemma diffSqrt_uldDiffMat {d : ℕ} {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) :
    diffSqrt (uldDiffMat d γ u) = uldSqrtMat d γ u := by
  rw [diffSqrt_def]
  refine CFC.sqrt_unique (a := (2 : ℝ) • uldDiffMat d γ u) (b := uldSqrtMat d γ u) ?_ ?_
  · have hre : uldSqrtMat d γ u * uldSqrtMat d γ u =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          ((Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℝ) 0 0
              (sigmaVal γ u • (1 : Matrix (Fin d) (Fin d) ℝ))) *
            (Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℝ) 0 0
              (sigmaVal γ u • (1 : Matrix (Fin d) (Fin d) ℝ)))) := by
      simp [uldSqrtMat]
    rw [hre, Matrix.fromBlocks_multiply]
    have hmul : (sigmaVal γ u • (1 : Matrix (Fin d) (Fin d) ℝ)) *
          (sigmaVal γ u • (1 : Matrix (Fin d) (Fin d) ℝ)) =
        (2 : ℝ) • ((γ * u) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, smul_smul, sigmaVal_def,
        Real.mul_self_sqrt (by positivity)]
      congr 1; ring
    simp only [mul_zero, zero_mul, add_zero, hmul]
    ext k l
    obtain ⟨sk, rfl⟩ := finSumFinEquiv.surjective k
    obtain ⟨sl, rfl⟩ := finSumFinEquiv.surjective l
    simp only [uldDiffMat, Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, smul_eq_mul, zero_add]
    cases sk <;> cases sl <;> simp
  · exact (posSemidef_fromBlocks_zero_diag (d := d) (sigmaVal_nonneg γ u)).nonneg

lemma toEuclideanLin_uldSqrtMat_eq (d : ℕ) (γ u : ℝ) (w : Euc (d + d)) :
    Matrix.toEuclideanLin (uldSqrtMat d γ u) w =
      euc2SumEquiv d
        (vec2 0
          (sigmaVal γ u • WithLp.toLp 2 (fun i : Fin d ↦ w (finSumFinEquiv (Sum.inr i))))) := by
  ext k
  obtain ⟨sk, rfl⟩ := finSumFinEquiv.surjective k
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, euc2SumEquiv_apply,
    PiLp.toLp_apply, Matrix.mulVec, dotProduct]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  cases sk with
  | inl i =>
      simp only [uldSqrtMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, Sum.elim_inl, vec2_zero, PiLp.zero_apply]
  | inr i =>
      simp only [uldSqrtMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, zero_add, Matrix.smul_apply, smul_eq_mul, Sum.elim_inr, vec2_one,
        PiLp.smul_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Standard `d`-dimensional Brownian motion extracted from the bottom `d` coordinates of the
canonical `(d + d)`-dimensional Brownian space. -/
noncomputable def canonBotBM (d : ℕ) (s : ℝ) (a : canonicalBrownianSpace (d + d)) :
    Euc d :=
  WithLp.toLp 2 (fun i : Fin d ↦ canonicalBrownianProcess (d + d) s a (finSumFinEquiv (Sum.inr i)))

lemma isStandardBrownianVec_canonBotBM (d : ℕ) :
    IsStandardBrownianVec (canonBotBM d) (canonicalBrownianMeasure (d + d)) := by
  have hW := isStandardBrownianVec_canonical (d + d)
  let e : Fin d → Fin (d + d) := fun i ↦ finSumFinEquiv (Sum.inr i)
  have he_inj : Function.Injective e := fun i j h ↦ Sum.inr.inj (finSumFinEquiv.injective h)
  refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun t ↦ ?_, fun i ↦ ?_, ?_⟩
  · ext i; exact congrArg (fun v : Euc (d + d) ↦ v (e i)) (hW.init_zero a)
  · refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    exact (PiLp.continuous_apply 2 (fun _ : Fin (d + d) ↦ ℝ) (e i)).comp (hW.continuous_path a)
  · refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ ?_)
    exact (PiLp.continuous_apply 2 (fun _ : Fin (d + d) ↦ ℝ) (e i)).measurable.comp
      (hW.measurable_eval t)
  · exact hW.coord_preBrownian (e i)
  · exact hW.coord_indep.precomp he_inj

lemma euc2SumEquiv_uldFlow_eq_pathwiseFlow {d : ℕ} {m M : ℝ} {g : Euc d → ℝ}
    (hg : HasC1ULDBounds m M g) {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u)
    (w : ℝ → Euc (d + d)) (hw : Continuous w) (z : Euc2 d) {s : ℝ} (hs : 0 ≤ s) :
    let E := euc2SumEquiv d
    let φ₁ : Euc (d + d) → Euc (d + d) := fun y ↦ E (uldDrift γ u g (E.symm y))
    let wBot : ℝ → Euc d :=
      fun r ↦ WithLp.toLp 2 (fun i : Fin d ↦ w r (finSumFinEquiv (Sum.inr i)))
    E (uldFlow γ u g wBot z s) =
      pathwiseFlow φ₁
        (fun r ↦ Matrix.toEuclideanLin (diffSqrt (uldDiffMat d γ u)) (w r)) (E z) s := by
  intro E φ₁ wBot
  have hwBot : Continuous wBot :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
      (continuous_pi fun i ↦ (PiLp.continuous_apply 2 _ _).comp hw)
  have hL : LipschitzWith ⟨1 + |γ| + |u| * M, by have := hg.hM; positivity⟩ φ₁ := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hE1 : φ₁ y₁ - φ₁ y₂ = E (uldDrift γ u g (E.symm y₁) - uldDrift γ u g (E.symm y₂)) :=
      (map_sub _ _ _).symm
    rw [hE1, E.norm_map]
    have hld := (lipschitzWith_uldDrift hg γ u).dist_le_mul (E.symm y₁) (E.symm y₂)
    simpa only [dist_eq_norm, ← map_sub, E.symm.norm_map] using hld
  have hBw : Continuous fun r ↦ Matrix.toEuclideanLin (diffSqrt (uldDiffMat d γ u)) (w r) :=
    (Matrix.toEuclideanLin (diffSqrt (uldDiffMat d γ u))).continuous_of_finiteDimensional.comp hw
  have hdiff_eq : ∀ r : ℝ, Matrix.toEuclideanLin (diffSqrt (uldDiffMat d γ u)) (w r) =
      E (uldNoisePath γ u wBot r) := fun r ↦ by
    rw [diffSqrt_uldDiffMat hγ hu, toEuclideanLin_uldSqrtMat_eq]; rfl
  have hleft_cont : Continuous fun r ↦ E (uldFlow γ u g wBot z r) :=
    E.continuous.comp (continuous_uldFlow hg γ u hwBot z)
  have hsol : SolvesAdditiveIntegralEqOn s φ₁
      (fun r ↦ Matrix.toEuclideanLin (diffSqrt (uldDiffMat d γ u)) (w r)) (E z)
      (fun r ↦ E (uldFlow γ u g wBot z r)) := by
    rw [solvesAdditiveIntegralEqOn_iff]
    refine ⟨hleft_cont.continuousOn, fun r _ ↦ ?_⟩
    rw [uldFlow_def, pathwiseFlow_eq_integral (lipschitzWith_uldDrift hg γ u)
      (continuous_uldNoisePath γ u hwBot) z r]
    have hdrift_cont : Continuous fun τ ↦
        uldDrift γ u g (pathwiseFlow (uldDrift γ u g) (uldNoisePath γ u wBot) z τ) :=
      (lipschitzWith_uldDrift hg γ u).continuous.comp
        (continuous_pathwiseFlow _ (continuous_uldNoisePath γ u hwBot) z)
    have hcomp_int :
        E (∫ s in 0..r, uldDrift γ u g
            (pathwiseFlow (uldDrift γ u g) (uldNoisePath γ u wBot) z s)) =
          ∫ s in 0..r, φ₁ (E (uldFlow γ u g wBot z s)) := by
      have hcomm := E.toContinuousLinearEquiv.toContinuousLinearMap.intervalIntegral_comp_comm
        (hdrift_cont.intervalIntegrable (μ := volume) 0 r)
      simpa only [LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
        φ₁, uldFlow_def, LinearIsometryEquiv.symm_apply_apply] using hcomm.symm
    rw [map_add, map_add, hcomp_int, hdiff_eq r, hdiff_eq 0, map_sub]
  exact eqOn_pathwiseFlow_of_solvesAdditiveIntegralEqOn hL hBw hsol ⟨hs, le_rfl⟩

lemma uldDrift_contDiff_and_d2_bound {d : ℕ} {m M L₂ : ℝ} {g : Euc d → ℝ}
    (hg : HasC1ULDBounds m M g) (hg3 : ContDiff ℝ 3 g) (hL₂ : 0 ≤ L₂)
    (hd2 : ∀ x : Euc d, ‖iteratedFDeriv ℝ 2 (gradient g) x‖ ≤ L₂) (γ u : ℝ) :
    let E := euc2SumEquiv d
    let φ₁ : Euc (d + d) → Euc (d + d) := fun y ↦ E (uldDrift γ u g (E.symm y))
    ContDiff ℝ 2 φ₁ ∧ ∀ y : Euc (d + d), ‖iteratedFDeriv ℝ 2 φ₁ y‖ ≤ |u| * L₂ := by
  intro E φ₁
  let p0 : Euc (d + d) →L[ℝ] Euc d :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ Euc d) 0).comp
      E.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let p1 : Euc (d + d) →L[ℝ] Euc d :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ Euc d) 1).comp
      E.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let inj0 : Euc d →L[ℝ] Euc (d + d) :=
    E.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ({ toFun := fun v ↦ vec2 v 0
         map_add' := fun a b ↦ by apply vec2_ext <;> simp
         map_smul' := fun c a ↦ by apply vec2_ext <;> simp
         cont := continuous_vec2.comp (continuous_id.prodMk continuous_const) } :
        Euc d →L[ℝ] Euc2 d)
  let inj1 : Euc d →L[ℝ] Euc (d + d) :=
    E.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ({ toFun := fun v ↦ vec2 0 v
         map_add' := fun a b ↦ by apply vec2_ext <;> simp
         map_smul' := fun c a ↦ by apply vec2_ext <;> simp
         cont := continuous_vec2.comp (continuous_const.prodMk continuous_id) } :
        Euc d →L[ℝ] Euc2 d)
  let Llin : Euc (d + d) →L[ℝ] Euc (d + d) := inj0.comp p1 - (γ • inj1).comp p1
  let Lnl : Euc d →L[ℝ] Euc (d + d) := (-u) • inj1
  have hdecomp : φ₁ = fun y ↦ Llin y + Lnl (gradient g (p0 y)) := by
    funext y
    simp only [φ₁, Llin, Lnl, p0, p1, inj0, inj1, sub_apply, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearEquiv.coe_coe, PiLp.proj_apply, uldDrift_def]
    change E (vec2 ((E.symm y) 1) (-γ • (E.symm y) 1 - u • gradient g ((E.symm y) 0))) =
      E (vec2 ((E.symm y) 1) 0) - γ • E (vec2 0 ((E.symm y) 1)) +
        (-u) • E (vec2 0 (gradient g ((E.symm y) 0)))
    rw [← map_smul, ← map_smul, ← map_sub, ← map_add]
    congr 1
    apply vec2_ext <;> simp [sub_eq_add_neg]
  have hgrad_c2 : ContDiff ℝ 2 (gradient g) := by
    have hfd : fderiv ℝ g =
        fun x ↦ (innerSL ℝ : Euc d →L[ℝ] (Euc d →L[ℝ] ℝ)) (gradient g x) :=
      funext fun x ↦ (hg.hasFDerivAt_gradient x).fderiv
    have hfd_c2 : ContDiff ℝ 2 (fderiv ℝ g) := (contDiff_succ_iff_fderiv (n := 2)).mp hg3 |>.2.2
    have heq : gradient g =
        fun x ↦ (InnerProductSpace.toDual ℝ (Euc d)).symm (fderiv ℝ g x) := by
      funext x
      rw [hfd]
      exact ((InnerProductSpace.toDual ℝ (Euc d)).symm_apply_apply (gradient g x)).symm
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (Euc d)).symm.contDiff.comp hfd_c2
  have hnl_c2 : ContDiff ℝ 2 (fun y ↦ Lnl (gradient g (p0 y))) :=
    Lnl.contDiff.comp (hgrad_c2.comp p0.contDiff)
  have hlin_c2 : ContDiff ℝ 2 (fun y ↦ Llin y) := Llin.contDiff
  refine ⟨?_, fun y ↦ ?_⟩
  · rw [hdecomp]; exact hlin_c2.add hnl_c2
  · have hadd : iteratedFDeriv ℝ 2 φ₁ y =
        iteratedFDeriv ℝ 2 (fun z ↦ Llin z) y +
          iteratedFDeriv ℝ 2 (fun z ↦ Lnl (gradient g (p0 z))) y := by
      rw [hdecomp]
      exact iteratedFDeriv_add_apply hlin_c2.contDiffAt hnl_c2.contDiffAt
    rw [hadd, Llin.iteratedFDeriv_add_two 0 y, zero_add]
    have hc1 : iteratedFDeriv ℝ 2 (Lnl ∘ (gradient g ∘ p0)) y =
        Lnl.compContinuousMultilinearMap (iteratedFDeriv ℝ 2 (gradient g ∘ p0) y) :=
      Lnl.iteratedFDeriv_comp_left (hgrad_c2.comp p0.contDiff).contDiffAt (by norm_num)
    have hc2 : iteratedFDeriv ℝ 2 (gradient g ∘ p0) y =
        (iteratedFDeriv ℝ 2 (gradient g) (p0 y)).compContinuousLinearMap (fun _ ↦ p0) :=
      p0.iteratedFDeriv_comp_right hgrad_c2 y (by norm_num)
    change ‖iteratedFDeriv ℝ 2 (Lnl ∘ (gradient g ∘ p0)) y‖ ≤ |u| * L₂
    rw [hc1, hc2]
    have hp0_norm : ‖p0‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
      simp only [p0, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
        ContinuousLinearEquiv.coe_coe, one_mul]
      exact (norm_fst_le_vec2 (E.symm z)).trans_eq (E.symm.norm_map z)
    have hinj1_norm : ‖inj1‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      simp only [inj1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearEquiv.coe_coe, one_mul]
      change ‖E (vec2 0 v)‖ ≤ ‖v‖
      rw [E.norm_map, norm_vec2_eq, norm_zero, sq, zero_mul, zero_add, Real.sqrt_sq (norm_nonneg v)]
    have hLnl_norm : ‖Lnl‖ ≤ |u| := by
      calc ‖Lnl‖ = |-u| * ‖inj1‖ := norm_smul (-u) inj1
        _ = |u| * ‖inj1‖ := by rw [abs_neg]
        _ ≤ |u| * 1 := mul_le_mul_of_nonneg_left hinj1_norm (abs_nonneg u)
        _ = |u| := mul_one _
    have h1 := Lnl.norm_compContinuousMultilinearMap_le
      ((iteratedFDeriv ℝ 2 (gradient g) (p0 y)).compContinuousLinearMap fun _ ↦ p0)
    have h2 : ‖(iteratedFDeriv ℝ 2 (gradient g) (p0 y)).compContinuousLinearMap fun _ ↦ p0‖ ≤
        ‖iteratedFDeriv ℝ 2 (gradient g) (p0 y)‖ * ‖p0‖ ^ 2 := by
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
      simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, Fin.prod_univ_two]
      calc ‖iteratedFDeriv ℝ 2 (gradient g) (p0 y) fun i ↦ p0 (m i)‖
          ≤ ‖iteratedFDeriv ℝ 2 (gradient g) (p0 y)‖ * ∏ i : Fin 2, ‖p0 (m i)‖ :=
            (iteratedFDeriv ℝ 2 (gradient g) (p0 y)).le_opNorm _
        _ = ‖iteratedFDeriv ℝ 2 (gradient g) (p0 y)‖ * (‖p0 (m 0)‖ * ‖p0 (m 1)‖) := by
            rw [Fin.prod_univ_two]
        _ ≤ ‖iteratedFDeriv ℝ 2 (gradient g) (p0 y)‖ * ((‖p0‖ * ‖m 0‖) * (‖p0‖ * ‖m 1‖)) := by
            gcongr <;> exact p0.le_opNorm _
        _ = ‖iteratedFDeriv ℝ 2 (gradient g) (p0 y)‖ * ‖p0‖ ^ 2 * (‖m 0‖ * ‖m 1‖) := by ring
    have h3 : ‖iteratedFDeriv ℝ 2 (gradient g) (p0 y)‖ * ‖p0‖ ^ 2 ≤ L₂ * 1 ^ 2 :=
      mul_le_mul (hd2 (p0 y)) (pow_le_pow_left₀ (norm_nonneg _) hp0_norm 2) (sq_nonneg _) hL₂
    calc ‖Lnl.compContinuousMultilinearMap
            ((iteratedFDeriv ℝ 2 (gradient g) (p0 y)).compContinuousLinearMap fun _ ↦ p0)‖
        ≤ ‖Lnl‖ * ‖(iteratedFDeriv ℝ 2 (gradient g) (p0 y)).compContinuousLinearMap
            fun _ ↦ p0‖ := h1
      _ ≤ |u| * (L₂ * 1 ^ 2) :=
          mul_le_mul hLnl_norm (h2.trans h3) (norm_nonneg _) (abs_nonneg u)
      _ = |u| * L₂ := by ring

end BlockDiffusion

section IntegrabilityAndSlicing

lemma exists_bounds_of_contDiff_hasCompactSupport_euc {d : ℕ}
    {φ₀ : Euc (d + d) → ℝ} (hφ₀_c : ContDiff ℝ (⊤ : ℕ∞) φ₀) (hφ₀_cpt : HasCompactSupport φ₀) :
    ∃ M₀ M₁ M₂ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ y, |φ₀ y| ≤ M₀) ∧ (∀ y, ‖fderiv ℝ φ₀ y‖ ≤ M₁) ∧
      (∀ y, ‖iteratedFDeriv ℝ 2 φ₀ y‖ ≤ M₂) := by
  have hg2 : ContDiff ℝ 2 φ₀ := hφ₀_c.of_le (by simp)
  have hg1 : ContDiff ℝ 1 φ₀ := hg2.of_le one_le_two
  obtain ⟨M₀, hM₀⟩ := hφ₀_cpt.exists_bound_of_continuous hg1.continuous
  obtain ⟨M₁, hM₁⟩ :=
    (hφ₀_cpt.fderiv ℝ).exists_bound_of_continuous (hg1.continuous_fderiv one_ne_zero)
  obtain ⟨M₂, hM₂⟩ := (hφ₀_cpt.iteratedFDeriv 2).exists_bound_of_continuous
    hg2.continuous_iteratedFDeriv'
  refine ⟨max M₀ 0, max M₁ 0, max M₂ 0, le_max_right _ _, le_max_right _ _, le_max_right _ _,
    fun y ↦ (Real.norm_eq_abs (φ₀ y) ▸ hM₀ y).trans (le_max_left _ _),
    fun y ↦ (hM₁ y).trans (le_max_left _ _), fun y ↦ (hM₂ y).trans (le_max_left _ _)⟩

lemma integrable_poly_mul_exp_neg_uldHamiltonian {d : ℕ} {m M u : ℝ} {g : Euc d → ℝ}
    (hu : 0 < u) (hg : HasC1ULDBounds m M g) (k : ℕ) :
    Integrable (fun z : Euc2 d ↦ (1 + ‖z‖ ^ k) * Real.exp (-uldHamiltonian u g z)) volume := by
  have h0 : Integrable (fun z : Euc2 d ↦ Real.exp (-uldHamiltonian u g z)) volume := by
    simpa using integrable_rpow_norm_mul_exp_neg_uldHamiltonian (d := d) hu hg le_rfl
  have hk : Integrable (fun z : Euc2 d ↦ ‖z‖ ^ k * Real.exp (-uldHamiltonian u g z)) volume := by
    simpa [Real.rpow_natCast] using
      integrable_rpow_norm_mul_exp_neg_uldHamiltonian (d := d) hu hg (Nat.cast_nonneg k)
  refine (h0.add hk).congr (.of_forall fun z ↦ ?_)
  simp only [Pi.add_apply]; ring

lemma integrable_abs_pow_real_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Integrable (fun r : ℝ ↦ |r| ^ k * Real.exp (-c * r ^ 2)) volume := by
  have he := integrable_rpow_norm_mul_exp_neg_sq (d := 1) hc (Nat.cast_nonneg k)
  let e1 : ℝ ≃ᵐ Euc 1 :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  have hmp1 : MeasurePreserving e1 volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm.trans (PiLp.volume_preserving_toLp (Fin 1))
  have hcomp := (hmp1.integrable_comp_emb e1.measurableEmbedding).mpr he
  refine hcomp.congr (.of_forall fun r ↦ ?_)
  dsimp only [Function.comp_def]
  have hnorm : ‖e1 r‖ = |r| := by
    have hsq : ‖e1 r‖ ^ 2 = r ^ 2 := by
      simpa [e1] using PiLp.norm_sq_eq_of_L2 (fun _ : Fin 1 ↦ ℝ) (e1 r)
    exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg r)).mp (by simpa [sq_abs] using hsq)
  rw [hnorm, sq_abs, Real.rpow_natCast]

lemma integrable_1d_slice_x {d : ℕ} {m M : ℝ} {g : Euc d → ℝ}
    (hg : HasC1ULDBounds m M g) {y₀ e : Euc d} (he : ‖e‖ = 1) (horth : ⟪y₀, e⟫_ℝ = 0)
    (k : ℕ) :
    Integrable (fun r : ℝ ↦ (1 + |r|) ^ k * Real.exp (-g (y₀ + r • e))) volume := by
  let C₀ := g 0 - ‖gradient g 0‖ ^ 2 / m
  have hm4 : 0 < m / 4 := by linarith [hg.hm]
  have hcont : Continuous (fun r : ℝ ↦ (1 + |r|) ^ k * Real.exp (-g (y₀ + r • e))) :=
    ((continuous_const.add continuous_abs).pow k).mul
      (Real.continuous_exp.comp
        ((hg.contDiff.continuous.comp
          (continuous_const.add (continuous_id.smul continuous_const))).neg))
  have hdom : Integrable (fun r : ℝ ↦
      Real.exp (-((m / 4) * ‖y₀‖ ^ 2 + C₀)) *
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (|r| ^ j * Real.exp (-(m / 4) * r ^ 2)))
      volume :=
    (integrable_finsetSum _ fun j _ ↦
      (integrable_abs_pow_real_mul_exp_neg_sq hm4 j).const_mul _).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun r ↦ ?_)
  have hpow : (1 + |r|) ^ k = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * |r| ^ j := by
    rw [add_comm 1 |r|, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ by simp [one_pow, mul_comm]
  have hnorm : ‖y₀ + r • e‖ ^ 2 = ‖y₀‖ ^ 2 + r ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, horth, mul_zero, mul_zero, add_zero,
      norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  have hlow := hg.quad_lower_bound (y₀ + r • e)
  rw [hnorm] at hlow
  have hexp : Real.exp (-g (y₀ + r • e)) ≤
      Real.exp (-((m / 4) * ‖y₀‖ ^ 2 + C₀)) * Real.exp (-(m / 4) * r ^ 2) := by
    calc Real.exp (-g (y₀ + r • e))
        ≤ Real.exp (-((m / 4) * ‖y₀‖ ^ 2 + C₀ + (m / 4) * r ^ 2)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-((m / 4) * ‖y₀‖ ^ 2 + C₀)) * Real.exp (-(m / 4) * r ^ 2) := by
          rw [neg_add, Real.exp_add, neg_mul]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (by positivity) _)
    (Real.exp_pos _).le)]
  calc (1 + |r|) ^ k * Real.exp (-g (y₀ + r • e))
      ≤ (1 + |r|) ^ k * (Real.exp (-((m / 4) * ‖y₀‖ ^ 2 + C₀)) * Real.exp (-(m / 4) * r ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp (pow_nonneg (by positivity) _)
    _ = Real.exp (-((m / 4) * ‖y₀‖ ^ 2 + C₀)) *
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * (|r| ^ j * Real.exp (-(m / 4) * r ^ 2)) := by
        rw [hpow, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring

lemma integrable_1d_slice_v {d : ℕ} {u : ℝ} (hu : 0 < u) {y₀ e : Euc d} (he : ‖e‖ = 1)
    (horth : ⟪y₀, e⟫_ℝ = 0) (k : ℕ) :
    Integrable (fun r : ℝ ↦ (1 + |r|) ^ k * Real.exp (-((2 * u)⁻¹ * ‖y₀ + r • e‖ ^ 2)))
      volume := by
  have hu2 : 0 < (2 * u)⁻¹ := inv_pos.mpr (mul_pos two_pos hu)
  have hcont : Continuous
      (fun r : ℝ ↦ (1 + |r|) ^ k * Real.exp (-((2 * u)⁻¹ * ‖y₀ + r • e‖ ^ 2))) :=
    ((continuous_const.add continuous_abs).pow k).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul
          ((continuous_const.add (continuous_id.smul continuous_const)).norm.pow 2)).neg))
  have hdom : Integrable (fun r : ℝ ↦
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (|r| ^ j * Real.exp (-(2 * u)⁻¹ * r ^ 2)))
      volume :=
    integrable_finsetSum _ fun j _ ↦ (integrable_abs_pow_real_mul_exp_neg_sq hu2 j).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun r ↦ ?_)
  have hpow : (1 + |r|) ^ k = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * |r| ^ j := by
    rw [add_comm 1 |r|, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ by simp [one_pow, mul_comm]
  have hnorm : ‖y₀ + r • e‖ ^ 2 = ‖y₀‖ ^ 2 + r ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, horth, mul_zero, mul_zero, add_zero,
      norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  have hsq_ge : r ^ 2 ≤ ‖y₀ + r • e‖ ^ 2 := by rw [hnorm]; exact le_add_of_nonneg_left (sq_nonneg _)
  have hexp : Real.exp (-((2 * u)⁻¹ * ‖y₀ + r • e‖ ^ 2)) ≤ Real.exp (-(2 * u)⁻¹ * r ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith [hu2]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (by positivity) _)
    (Real.exp_pos _).le)]
  calc (1 + |r|) ^ k * Real.exp (-((2 * u)⁻¹ * ‖y₀ + r • e‖ ^ 2))
      ≤ (1 + |r|) ^ k * Real.exp (-(2 * u)⁻¹ * r ^ 2) :=
        mul_le_mul_of_nonneg_left hexp (pow_nonneg (by positivity) _)
    _ = ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * (|r| ^ j * Real.exp (-(2 * u)⁻¹ * r ^ 2)) := by
        rw [hpow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring

lemma integrable_euc2_poly_exp {d : ℕ} {m M u : ℝ} {g : Euc d → ℝ}
    (hu : 0 < u) (hg : HasC1ULDBounds m M g) {F : Euc2 d → ℝ} {B : ℝ} (_hB : 0 ≤ B)
    (hFc : Continuous F) (hFbd : ∀ z : Euc2 d, |F z| ≤ B * (1 + ‖z‖ ^ 2)) :
    Integrable (fun z : Euc2 d ↦ F z * Real.exp (-uldHamiltonian u g z)) volume := by
  have hg_cont : Continuous g := hg.contDiff.continuous
  have hH_cont : Continuous (uldHamiltonian u g) := by
    rw [show uldHamiltonian u g = fun z ↦ g (z 0) + (2 * u)⁻¹ * ‖z 1‖ ^ 2 from
      funext (uldHamiltonian_def u g)]
    exact (hg.contDiff.continuous.comp (PiLp.continuous_apply 2 _ 0)).add
      (continuous_const.mul ((PiLp.continuous_apply 2 _ 1).norm.pow 2))
  refine ((integrable_poly_mul_exp_neg_uldHamiltonian hu hg 2).const_mul B).mono'
    (hFc.mul (Real.continuous_exp.comp hH_cont.neg)).aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |F z| * Real.exp (-uldHamiltonian u g z)
      ≤ (B * (1 + ‖z‖ ^ 2)) * Real.exp (-uldHamiltonian u g z) :=
        mul_le_mul_of_nonneg_right (hFbd z) (Real.exp_pos _).le
    _ = B * ((1 + ‖z‖ ^ 2) * Real.exp (-uldHamiltonian u g z)) := by ring

lemma integrable_euc_x_poly {d : ℕ} {m M : ℝ} {g : Euc d → ℝ} (hg : HasC1ULDBounds m M g)
    {F : Euc d → ℝ} {B : ℝ} (_hB : 0 ≤ B) (hFc : Continuous F)
    (hFbd : ∀ x, |F x| ≤ B * (1 + ‖x‖ ^ 2)) :
    Integrable (fun x : Euc d ↦ F x * Real.exp (-g x)) volume := by
  let C₀ := g 0 - ‖gradient g 0‖ ^ 2 / m
  have hm4 : 0 < m / 4 := by linarith [hg.hm]
  have h0 : Integrable (fun x : Euc d ↦ Real.exp (-(m / 4) * ‖x‖ ^ 2)) volume := by
    simpa using integrable_rpow_norm_mul_exp_neg_sq (d := d) hm4 le_rfl
  have h2 : Integrable (fun x : Euc d ↦ ‖x‖ ^ 2 * Real.exp (-(m / 4) * ‖x‖ ^ 2)) volume := by
    simpa [Real.rpow_natCast] using
      integrable_rpow_norm_mul_exp_neg_sq (d := d) hm4 (by norm_num : (0 : ℝ) ≤ 2)
  have hdom : Integrable (fun x : Euc d ↦
      (B * Real.exp (-C₀)) * ((1 + ‖x‖ ^ 2) * Real.exp (-(m / 4) * ‖x‖ ^ 2))) volume :=
    ((h0.add h2).congr (.of_forall fun x ↦ by simp only [Pi.add_apply]; ring)).const_mul _
  refine hdom.mono'
    (hFc.mul (Real.continuous_exp.comp hg.contDiff.continuous.neg)).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  have hexp : Real.exp (-g x) ≤ Real.exp (-C₀) * Real.exp (-(m / 4) * ‖x‖ ^ 2) := by
    calc Real.exp (-g x) ≤ Real.exp (-((m / 4) * ‖x‖ ^ 2 + C₀)) :=
          Real.exp_le_exp.mpr (by linarith [hg.quad_lower_bound x])
      _ = Real.exp (-C₀) * Real.exp (-(m / 4) * ‖x‖ ^ 2) := by
          rw [neg_add, Real.exp_add, neg_mul, mul_comm]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |F x| * Real.exp (-g x)
      ≤ (B * (1 + ‖x‖ ^ 2)) * (Real.exp (-C₀) * Real.exp (-(m / 4) * ‖x‖ ^ 2)) :=
        mul_le_mul (hFbd x) hexp (Real.exp_pos _).le (by positivity)
    _ = (B * Real.exp (-C₀)) * ((1 + ‖x‖ ^ 2) * Real.exp (-(m / 4) * ‖x‖ ^ 2)) := by ring

lemma integrable_euc_v_poly {d : ℕ} {u : ℝ} (hu : 0 < u) {F : Euc d → ℝ} {B : ℝ}
    (_hB : 0 ≤ B) (hFc : Continuous F) (hFbd : ∀ v, |F v| ≤ B * (1 + ‖v‖ ^ 2)) :
    Integrable (fun v : Euc d ↦ F v * Real.exp (-((2 * u)⁻¹ * ‖v‖ ^ 2))) volume := by
  have hu2 : 0 < (2 * u)⁻¹ := inv_pos.mpr (mul_pos two_pos hu)
  have h0 : Integrable (fun v : Euc d ↦ Real.exp (-(2 * u)⁻¹ * ‖v‖ ^ 2)) volume := by
    simpa [neg_mul] using integrable_rpow_norm_mul_exp_neg_sq (d := d) hu2 le_rfl
  have h2 : Integrable (fun v : Euc d ↦ ‖v‖ ^ 2 * Real.exp (-(2 * u)⁻¹ * ‖v‖ ^ 2)) volume := by
    simpa [Real.rpow_natCast, neg_mul] using
      integrable_rpow_norm_mul_exp_neg_sq (d := d) hu2 (by norm_num : (0 : ℝ) ≤ 2)
  have hdom : Integrable (fun v : Euc d ↦
      B * ((1 + ‖v‖ ^ 2) * Real.exp (-(2 * u)⁻¹ * ‖v‖ ^ 2))) volume :=
    ((h0.add h2).congr (.of_forall fun v ↦ by simp only [Pi.add_apply]; ring)).const_mul _
  refine hdom.mono' (hFc.mul (Real.continuous_exp.comp
    (continuous_const.mul (continuous_norm.pow 2)).neg)).aestronglyMeasurable
    (.of_forall fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |F v| * Real.exp (-((2 * u)⁻¹ * ‖v‖ ^ 2))
      ≤ (B * (1 + ‖v‖ ^ 2)) * Real.exp (-((2 * u)⁻¹ * ‖v‖ ^ 2)) :=
        mul_le_mul_of_nonneg_right (hFbd v) (Real.exp_pos _).le
    _ = B * ((1 + ‖v‖ ^ 2) * Real.exp (-(2 * u)⁻¹ * ‖v‖ ^ 2)) := by
        rw [neg_mul]; ring

lemma slice_eq_insertNth_add {n : ℕ} (k : Fin (n + 1)) (r : ℝ) (y₀ : Fin n → ℝ) :
    ((MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) k)).symm (r, y₀) =
      WithLp.toLp 2 (k.insertNth 0 y₀) + r • EuclideanSpace.single k 1 := by
  ext j
  simp only [MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
    MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp,
    MeasurableEquiv.piFinSuccAbove_symm_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.single]
  rw [PiLp.toLp_apply, Fin.insertNthEquiv_apply]
  by_cases hj : j = k
  · subst hj; simp
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [Fin.succAbove_ne]

lemma decomp_euc2_slice_x {n : ℕ} {m M u : ℝ} {g : Euc (n + 1) → ℝ}
    (hu : 0 < u) (hg : HasC1ULDBounds m M g) {F : Euc2 (n + 1) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hFc : Continuous F) (hFbd : ∀ z : Euc2 (n + 1), |F z| ≤ B * (1 + ‖z‖ ^ 2))
    (i : Fin (n + 1)) :
    ∫ z : Euc2 (n + 1), F z * Real.exp (-uldHamiltonian u g z) =
      ∫ v : Euc (n + 1), ∫ x₀ : Fin n → ℝ, ∫ r : ℝ,
        F (vec2 (WithLp.toLp 2 (i.insertNth 0 x₀) + r • EuclideanSpace.single i 1) v) *
          Real.exp (-uldHamiltonian u g
            (vec2 (WithLp.toLp 2 (i.insertNth 0 x₀) + r • EuclideanSpace.single i 1) v)) := by
  have hmp_sum := volume_preserving_euc2MeasEquiv (n + 1)
  let Ψ : Euc (n + 1) ≃ᵐ ℝ × (Fin n → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i)
  have hΨ_mp : MeasurePreserving Ψ volume volume :=
    (PiLp.volume_preserving_ofLp (Fin (n + 1))).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i)
  have hint_z := integrable_euc2_poly_exp hu hg hB hFc hFbd
  have hint_p : Integrable (fun p : Euc (n + 1) × Euc (n + 1) ↦
      F (vec2 p.1 p.2) * Real.exp (-uldHamiltonian u g (vec2 p.1 p.2)))
      (volume.prod volume) :=
    (hmp_sum.symm.integrable_comp_emb (euc2MeasEquiv (n + 1)).symm.measurableEmbedding).mpr hint_z
  rw [← hmp_sum.symm.integral_comp']
  change ∫ p : Euc (n + 1) × Euc (n + 1),
      F (vec2 p.1 p.2) * Real.exp (-uldHamiltonian u g (vec2 p.1 p.2))
        ∂(volume.prod volume) = _
  rw [integral_prod_symm _ hint_p]
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  dsimp only
  have hint_x : Integrable (fun x : Euc (n + 1) ↦
      F (vec2 x v) * Real.exp (-uldHamiltonian u g (vec2 x v))) volume := by
    have hfx_cont : Continuous fun x ↦ F (vec2 x v) * Real.exp (-((2 * u)⁻¹ * ‖v‖ ^ 2)) :=
      (hFc.comp (continuous_vec2.comp (continuous_id.prodMk continuous_const))).mul continuous_const
    have heq : (fun x : Euc (n + 1) ↦ F (vec2 x v) * Real.exp (-uldHamiltonian u g (vec2 x v))) =
        fun x ↦ (F (vec2 x v) * Real.exp (-((2 * u)⁻¹ * ‖v‖ ^ 2))) * Real.exp (-g x) := by
      ext x; rw [uldHamiltonian_def, vec2_zero, vec2_one, neg_add, Real.exp_add]; ring
    rw [heq]
    refine integrable_euc_x_poly hg (B := B * (1 + ‖v‖ ^ 2) * Real.exp (-((2 * u)⁻¹ * ‖v‖ ^ 2)))
      (by positivity) hfx_cont fun x ↦ ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |F (vec2 x v)| ≤ B * (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) := by
      have := hFbd (vec2 x v); rwa [norm_vec2_eq, Real.sq_sqrt (by positivity)] at this
    have h2 : 1 + (‖x‖ ^ 2 + ‖v‖ ^ 2) ≤ (1 + ‖v‖ ^ 2) * (1 + ‖x‖ ^ 2) := by
      nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖v‖]
    have h3 := mul_le_mul_of_nonneg_left h2 hB
    nlinarith [Real.exp_pos (-((2 * u)⁻¹ * ‖v‖ ^ 2))]
  have hint_Ψ : Integrable (fun q : ℝ × (Fin n → ℝ) ↦
      F (vec2 (Ψ.symm q) v) * Real.exp (-uldHamiltonian u g (vec2 (Ψ.symm q) v)))
      (volume.prod volume) :=
    (hΨ_mp.symm.integrable_comp_emb Ψ.symm.measurableEmbedding).mpr hint_x
  rw [← hΨ_mp.symm.integral_comp']
  change ∫ q : ℝ × (Fin n → ℝ),
      F (vec2 (Ψ.symm q) v) * Real.exp (-uldHamiltonian u g (vec2 (Ψ.symm q) v))
        ∂(volume.prod volume) = _
  rw [integral_prod_symm _ hint_Ψ]
  refine integral_congr_ae (.of_forall fun x₀ ↦ integral_congr_ae (.of_forall fun r ↦ ?_))
  dsimp only [Function.comp_def, Ψ]
  rw [slice_eq_insertNth_add i r x₀]

lemma decomp_euc2_slice_v {n : ℕ} {m M u : ℝ} {g : Euc (n + 1) → ℝ}
    (hu : 0 < u) (hg : HasC1ULDBounds m M g) {F : Euc2 (n + 1) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hFc : Continuous F) (hFbd : ∀ z : Euc2 (n + 1), |F z| ≤ B * (1 + ‖z‖ ^ 2))
    (j : Fin (n + 1)) :
    ∫ z : Euc2 (n + 1), F z * Real.exp (-uldHamiltonian u g z) =
      ∫ x : Euc (n + 1), ∫ v₀ : Fin n → ℝ, ∫ r : ℝ,
        F (vec2 x (WithLp.toLp 2 (j.insertNth 0 v₀) + r • EuclideanSpace.single j 1)) *
          Real.exp (-uldHamiltonian u g
            (vec2 x (WithLp.toLp 2 (j.insertNth 0 v₀) + r • EuclideanSpace.single j 1))) := by
  have hmp_sum := volume_preserving_euc2MeasEquiv (n + 1)
  let Ψ : Euc (n + 1) ≃ᵐ ℝ × (Fin n → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) j)
  have hΨ_mp : MeasurePreserving Ψ volume volume :=
    (PiLp.volume_preserving_ofLp (Fin (n + 1))).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j)
  have hint_z := integrable_euc2_poly_exp hu hg hB hFc hFbd
  have hint_p : Integrable (fun p : Euc (n + 1) × Euc (n + 1) ↦
      F (vec2 p.1 p.2) * Real.exp (-uldHamiltonian u g (vec2 p.1 p.2)))
      (volume.prod volume) :=
    (hmp_sum.symm.integrable_comp_emb (euc2MeasEquiv (n + 1)).symm.measurableEmbedding).mpr hint_z
  rw [← hmp_sum.symm.integral_comp']
  change ∫ p : Euc (n + 1) × Euc (n + 1),
      F (vec2 p.1 p.2) * Real.exp (-uldHamiltonian u g (vec2 p.1 p.2))
        ∂(volume.prod volume) = _
  rw [integral_prod _ hint_p]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  have hint_v : Integrable (fun v : Euc (n + 1) ↦
      F (vec2 x v) * Real.exp (-uldHamiltonian u g (vec2 x v))) volume := by
    have hfv_cont : Continuous fun v ↦ F (vec2 x v) * Real.exp (-g x) :=
      (hFc.comp (continuous_vec2.comp (continuous_const.prodMk continuous_id))).mul continuous_const
    have heq : (fun v : Euc (n + 1) ↦ F (vec2 x v) * Real.exp (-uldHamiltonian u g (vec2 x v))) =
        fun v ↦ (F (vec2 x v) * Real.exp (-g x)) * Real.exp (-((2 * u)⁻¹ * ‖v‖ ^ 2)) := by
      ext v; rw [uldHamiltonian_def, vec2_zero, vec2_one, neg_add, Real.exp_add]; ring
    rw [heq]
    refine integrable_euc_v_poly hu (B := B * (1 + ‖x‖ ^ 2) * Real.exp (-g x))
      (by positivity) hfv_cont fun v ↦ ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |F (vec2 x v)| ≤ B * (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) := by
      have := hFbd (vec2 x v); rwa [norm_vec2_eq, Real.sq_sqrt (by positivity)] at this
    have h2 : 1 + (‖x‖ ^ 2 + ‖v‖ ^ 2) ≤ (1 + ‖x‖ ^ 2) * (1 + ‖v‖ ^ 2) := by
      nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖v‖]
    have h3 := mul_le_mul_of_nonneg_left h2 hB
    nlinarith [Real.exp_pos (-g x)]
  have hint_Ψ : Integrable (fun q : ℝ × (Fin n → ℝ) ↦
      F (vec2 x (Ψ.symm q)) * Real.exp (-uldHamiltonian u g (vec2 x (Ψ.symm q))))
      (volume.prod volume) :=
    (hΨ_mp.symm.integrable_comp_emb Ψ.symm.measurableEmbedding).mpr hint_v
  rw [← hΨ_mp.symm.integral_comp']
  change ∫ q : ℝ × (Fin n → ℝ),
      F (vec2 x (Ψ.symm q)) * Real.exp (-uldHamiltonian u g (vec2 x (Ψ.symm q)))
        ∂(volume.prod volume) = _
  rw [integral_prod_symm _ hint_Ψ]
  refine integral_congr_ae (.of_forall fun v₀ ↦ integral_congr_ae (.of_forall fun r ↦ ?_))
  dsimp only [Function.comp_def, Ψ]
  rw [slice_eq_insertNth_add j r v₀]

end IntegrabilityAndSlicing

end Papers.arxiv_2101_03446
