module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Sembach, Jan Pablo Burgard, Volker H.
   Schulz, "A Riemannian Newton Trust-Region Method for Fitting Gaussian Mixture Models",
   arXiv:2104.14957 (v2), https://arxiv.org/abs/2104.14957, DOI:
   https://doi.org/10.1007/s11222-021-10071-1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14957.RTRCompactness
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Smoothness, Local Lipschitz Bounds, and Continuity on Iterate Regions

Establishes $C^3$ smoothness of matrix inversion, $\hat{\mathcal{L}}_{\mathrm{pen}}$, the
exponential retraction $R_\theta$, and the Riemannian Hessian on
$(\mathbb{P}^{d+1})^K \times \mathbb{R}^{K-1}$, local Lipschitz continuity of Fréchet
derivatives of $C^2$ maps, $\mathbb{R}$-homogeneity of the Riemannian Hessian, and continuity
of the Riemannian gradient and Hessian on compact iterate regions (`Chapters/RNTR.tex`,
Section 3.1).
-/

@[expose] public section

namespace Papers.arxiv_2104_14957

open Filter Topology
open scoped Matrix Matrix.Norms.Operator

/-! ### Finite-Sum Continuity and Coordinate Smoothness Helpers -/

section SmoothnessAndContinuity

private lemma contDiff_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {k : WithTop ℕ∞}
    (hf : ∀ i ∈ s, ContDiff ℝ k (f i)) :
    ContDiff ℝ k (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    have heq : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiffAt_pi_apply {ι : Type*} [Fintype ι] {α E : Type*}
    [NormedAddCommGroup α] [NormedSpace ℝ α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞} {f : E → ι → α} {x₀ : E} (hf : ContDiffAt ℝ k f x₀) (i : ι) :
    ContDiffAt ℝ k (fun x ↦ f x i) x₀ := by
  have h : ContDiff ℝ k (fun g : ι → α ↦ g i) := by
    simpa only [Function.comp_def] using contDiff_apply ℝ (fun _ : ι ↦ α) i
  exact h.contDiffAt.comp x₀ hf

private noncomputable def matrixEntryCLM (n : ℕ) (a b : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) b).comp
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin n → ℝ) a)).toContinuousLinearMap

private lemma contDiffAt_matrix_entry {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞} {f : E → Matrix (Fin n) (Fin n) ℝ} {x₀ : E} (hf : ContDiffAt ℝ k f x₀)
    (a b : Fin n) : ContDiffAt ℝ k (fun x ↦ f x a b) x₀ :=
  (matrixEntryCLM n a b).contDiff.contDiffAt.comp x₀ hf

/-! ### $C^3$ Regularity of Matrix Inversion, $\hat{\mathcal{L}}_{\mathrm{pen}}$, and Retraction -/

/-- Matrix inversion is $C^3$ (hence $C^2$) at every positive-definite real matrix. -/
theorem contDiffAt_matrix_inv_of_posDef {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    ContDiffAt ℝ 3 (Inv.inv : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) A := by
  obtain ⟨u, hu⟩ := hA.isUnit
  have hinv : ContDiffAt ℝ 3 Ring.inverse (u : Matrix (Fin n) (Fin n) ℝ) :=
    contDiffAt_ringInverse ℝ u
  have heq : (Inv.inv : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) = Ring.inverse := by
    ext M : 1
    by_cases hM : IsUnit M
    · obtain ⟨w, rfl⟩ := hM
      rw [Matrix.inv_eq_right_inv (Units.mul_inv w), Ring.inverse_unit w]
    · have hM_det : M.det = 0 := by
        by_contra hd; exact hM ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hd))
      simp [Matrix.inv_def, hM_det, Ring.inverse_non_unit _ hM]
  rw [heq, ← hu]
  exact hinv

/-- The penalized reformulated log-likelihood $\hat{\mathcal{L}}_{\mathrm{pen}}$ is $C^3$ at every
point $(S, \eta) \in (\mathbb{P}^{d+1})^K \times \mathbb{R}^{K-1}$. -/
theorem contDiffAt_penalizedLogLik {d K m : ℕ} (hK : 1 ≤ K)
    (ρ β ζ : ℝ) (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {θ : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)}
    (hθ : IsReformulatedParam θ.1) :
    ContDiffAt ℝ 3
      (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        penalizedLogLik ρ β ζ Ψ x p.1 p.2) θ := by
  have : NeZero K := ⟨by omega⟩
  have hS_coord : ∀ j : Fin K,
      ContDiffAt ℝ 3
        (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦ p.1 j) θ :=
    fun j ↦ contDiffAt_pi_apply contDiffAt_fst j
  have hη_coord : ∀ r : Fin (K - 1),
      ContDiffAt ℝ 3
        (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦ p.2 r) θ :=
    fun r ↦ contDiffAt_pi_apply contDiffAt_snd r
  have hinv_j : ∀ j : Fin K,
      ContDiffAt ℝ 3
        (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          (p.1 j)⁻¹) θ :=
    fun j ↦ (contDiffAt_matrix_inv_of_posDef (hθ j)).comp θ (hS_coord j)
  have hdet_j : ∀ j : Fin K,
      ContDiffAt ℝ 3
        (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          (p.1 j).det) θ := by
    intro j
    have hdet_eq : (Matrix.det : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ → ℝ) =
        fun M ↦ ∑ σ : Equiv.Perm (Fin (d + 1)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ a, M (σ a) a :=
      funext Matrix.det_apply'
    have hdet_poly : ContDiff ℝ 3 (Matrix.det : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ → ℝ) := by
      rw [hdet_eq]
      refine ContDiff.sum fun σ _ ↦ contDiff_const.mul ?_
      refine contDiff_finset_prod Finset.univ fun a _ ↦ ?_
      exact (matrixEntryCLM (d + 1) (σ a) a).contDiff
    exact hdet_poly.contDiffAt.comp θ (hS_coord j)
  have hfullEta : ∀ j : Fin K,
      ContDiffAt ℝ 3
        (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          fullEta p.2 j) θ := by
    intro j
    simp only [fullEta_def]
    split_ifs with h
    · exact hη_coord ⟨j.1, h⟩
    · exact contDiffAt_const
  have hsoft : ∀ j : Fin K,
      ContDiffAt ℝ 3
        (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          softmaxWeight p.2 j) θ := by
    intro j
    simp only [softmaxWeight_def]
    exact (hfullEta j).exp.div (ContDiffAt.sum fun i _ ↦ (hfullEta i).exp)
      (sum_exp_fullEta_pos θ.2).ne'
  have hqGauss : ∀ (y : Fin (d + 1) → ℝ) (j : Fin K),
      ContDiffAt ℝ 3
        (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          qGaussian y (p.1 j)) θ := by
    intro y j
    have hev :
        (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          qGaussian y (p.1 j)) =ᶠ[𝓝 θ]
        fun p ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) *
          (Real.exp (-(1 / 2 : ℝ) * Real.log (p.1 j).det) *
            Real.exp ((1 / 2 : ℝ) * (1 - y ⬝ᵥ ((p.1 j)⁻¹ *ᵥ y)))) := by
      have hopen : IsOpen
          {p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) |
            0 < (p.1 j).det} :=
        isOpen_lt continuous_const
          (continuous_id.matrix_det.comp ((continuous_apply j).comp continuous_fst))
      filter_upwards [hopen.mem_nhds (hθ j).det_pos] with p hp
      simp only [qGaussian_def, Real.rpow_def_of_pos hp]
      ring_nf
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have hquad : ContDiffAt ℝ 3
        (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          y ⬝ᵥ ((p.1 j)⁻¹ *ᵥ y)) θ := by
      simp only [dotProduct, Matrix.mulVec]
      refine ContDiffAt.sum fun a _ ↦ contDiffAt_const.mul (ContDiffAt.sum fun b _ ↦ ?_)
      exact (contDiffAt_matrix_entry (hinv_j j) a b).mul contDiffAt_const
    exact contDiffAt_const.mul
      (((contDiffAt_const.mul ((hdet_j j).log (hθ j).det_pos.ne')).exp).mul
        ((contDiffAt_const.mul (contDiffAt_const.sub hquad)).exp))
  have href : ContDiffAt ℝ 3
      (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        reformulatedLogLik x p.1 p.2) θ := by
    simp only [reformulatedLogLik_def, compDensity_def]
    refine ContDiffAt.sum fun i _ ↦ ?_
    refine (ContDiffAt.sum fun j _ ↦ (hsoft j).mul (hqGauss (augObs (x i)) j)).log ?_
    exact (Finset.sum_pos (fun j _ ↦ compDensity_pos x hθ θ.2 i j) Finset.univ_nonempty).ne'
  have hmatPen : ContDiffAt ℝ 3
      (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        ∑ j, matrixPenalty ρ β Ψ (p.1 j)) θ := by
    refine ContDiffAt.sum fun j _ ↦ ?_
    simp only [matrixPenalty_def]
    have htr : ContDiff ℝ 3 (Matrix.trace : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ → ℝ) :=
      (Matrix.traceLinearMap (Fin (d + 1)) ℝ ℝ).toContinuousLinearMap.contDiff
    exact (contDiffAt_const.mul ((hdet_j j).log (hθ j).det_pos.ne')).sub
      (contDiffAt_const.mul (htr.contDiffAt.comp θ (contDiffAt_const.mul (hinv_j j))))
  have hwPen : ContDiffAt ℝ 3
      (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        weightPenalty ζ p.2) θ := by
    simp only [weightPenalty_def]
    refine contDiffAt_const.mul ((ContDiffAt.sum fun j _ ↦ hfullEta j).sub
      (contDiffAt_const.mul ((ContDiffAt.sum fun k _ ↦ (hfullEta k).exp).log
        (sum_exp_fullEta_pos θ.2).ne')))
  simp only [penalizedLogLik_def, totalPenalty_def]
  exact href.add (hmatPen.add hwPen)

/-- The exponential retraction $R_\theta(\xi)$ is $C^3$ at every $(\theta, \xi)$ with
$\theta.1 \in (\mathbb{P}^{d+1})^K$. -/
theorem contDiffAt_expRetraction {d K : ℕ}
    {q : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
         ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ))}
    (hq : IsReformulatedParam q.1.1) :
    ContDiffAt ℝ 3
      (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
               ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
        expRetraction w.1.1 w.1.2 w.2.1 w.2.2) q := by
  have hS : ∀ j : Fin K,
      ContDiffAt ℝ 3
        (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
                 ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
          w.1.1 j) q :=
    fun j ↦ contDiffAt_pi_apply (contDiffAt_fst.comp q contDiffAt_fst) j
  have hη : ∀ r : Fin (K - 1),
      ContDiffAt ℝ 3
        (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
                 ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
          w.1.2 r) q :=
    fun r ↦ contDiffAt_pi_apply (contDiffAt_snd.comp q contDiffAt_fst) r
  have hξS : ∀ j : Fin K,
      ContDiffAt ℝ 3
        (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
                 ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
          w.2.1 j) q :=
    fun j ↦ contDiffAt_pi_apply (contDiffAt_fst.comp q contDiffAt_snd) j
  have hξη : ∀ r : Fin (K - 1),
      ContDiffAt ℝ 3
        (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
                 ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
          w.2.2 r) q :=
    fun r ↦ contDiffAt_pi_apply (contDiffAt_snd.comp q contDiffAt_snd) r
  refine ContDiffAt.prodMk ?_ ?_
  · rw [contDiffAt_pi]; intro j
    have hinv_j : ContDiffAt ℝ 3
        (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
                 ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
          (w.1.1 j)⁻¹) q :=
      (contDiffAt_matrix_inv_of_posDef (hq j)).comp q (hS j)
    have hexp : ContDiff ℝ 3 (NormedSpace.exp :
        Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :=
      AnalyticOnNhd.contDiff fun x _ ↦ NormedSpace.exp_analytic x
    exact (hS j).mul (hexp.contDiffAt.comp q (hinv_j.mul (hξS j)))
  · rw [contDiffAt_pi]; intro r
    exact (hη r).add (hξη r)

/-- Any $C^2$ map between normed spaces (with proper domain) has locally Lipschitz Fréchet
derivative on a ball. -/
theorem local_c2_lipschitz {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x₀ : E} (hf : ContDiffAt ℝ 2 f x₀) :
    ∃ (r M : ℝ), 0 < r ∧ 0 ≤ M ∧
      ∀ u ∈ Metric.ball x₀ r, ∀ w ∈ Metric.ball x₀ r,
        ‖fderiv ℝ f w - fderiv ℝ f u‖ ≤ M * ‖w - u‖ := by
  obtain ⟨U, hU_nhds, hU_cd⟩ := hf.contDiffOn (m := 2) (by decide) (by decide)
  have hV_open : IsOpen (interior U) := isOpen_interior
  have hV_nhds : interior U ∈ 𝓝 x₀ := interior_mem_nhds.mpr hU_nhds
  have hV_cd : ContDiffOn ℝ 2 f (interior U) := hU_cd.mono interior_subset
  rw [Metric.nhds_basis_ball.mem_iff] at hV_nhds
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := hV_nhds
  have hball_sub : Metric.closedBall x₀ (r₀ / 2) ⊆ interior U :=
    Set.Subset.trans (Metric.closedBall_subset_ball (by linarith)) hr₀_sub
  set g := fderivWithin ℝ f (interior U)
  have hcd1 : ContDiffOn ℝ 1 g (interior U) :=
    hV_cd.fderivWithin hV_open.uniqueDiffOn (by decide)
  have hcd0 : ContDiffOn ℝ 0 (fderivWithin ℝ g (interior U)) (interior U) :=
    hcd1.fderivWithin hV_open.uniqueDiffOn (by decide)
  have hcont_f2 : ContinuousOn (fun z ↦ ‖fderivWithin ℝ g (interior U) z‖)
      (Metric.closedBall x₀ (r₀ / 2)) :=
    (hcd0.continuousOn.mono hball_sub).norm
  have hcb_compact : IsCompact (Metric.closedBall x₀ (r₀ / 2)) :=
    isCompact_closedBall x₀ (r₀ / 2)
  have hbdd : BddAbove ((fun z ↦ ‖fderivWithin ℝ g (interior U) z‖) ''
      Metric.closedBall x₀ (r₀ / 2)) :=
    (hcb_compact.image_of_continuousOn hcont_f2).bddAbove
  set M := max (sSup ((fun z ↦ ‖fderivWithin ℝ g (interior U) z‖) ''
    Metric.closedBall x₀ (r₀ / 2))) 0
  refine ⟨r₀ / 2, M, by linarith, le_max_right _ _, fun u hu w hw ↦ ?_⟩
  have hu_cb : u ∈ Metric.closedBall x₀ (r₀ / 2) := Metric.ball_subset_closedBall hu
  have hw_cb : w ∈ Metric.closedBall x₀ (r₀ / 2) := Metric.ball_subset_closedBall hw
  have hconv : Convex ℝ (Metric.closedBall x₀ (r₀ / 2)) := convex_closedBall x₀ (r₀ / 2)
  have hdiff : ∀ z ∈ Metric.closedBall x₀ (r₀ / 2),
      HasFDerivWithinAt g (fderivWithin ℝ g (interior U) z)
        (Metric.closedBall x₀ (r₀ / 2)) z := by
    intro z hz
    have hz_in : z ∈ interior U := hball_sub hz
    have hz_open : interior U ∈ 𝓝 z := hV_open.mem_nhds hz_in
    have hdiff_at : DifferentiableAt ℝ g z :=
      ((hcd1.differentiableOn (by decide)).differentiableAt hz_open)
    rw [fderivWithin_of_isOpen hV_open hz_in]
    exact hdiff_at.hasFDerivAt.hasFDerivWithinAt
  have hbound : ∀ z ∈ Metric.closedBall x₀ (r₀ / 2),
      ‖fderivWithin ℝ g (interior U) z‖ ≤ M :=
    fun z hz ↦ le_trans (le_csSup hbdd (Set.mem_image_of_mem _ hz)) (le_max_left _ _)
  have hlip := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff hbound hu_cb hw_cb
  have hu_eq : g u = fderiv ℝ f u := fderivWithin_of_isOpen hV_open (hball_sub hu_cb)
  have hw_eq : g w = fderiv ℝ f w := fderivWithin_of_isOpen hV_open (hball_sub hw_cb)
  rwa [hu_eq, hw_eq] at hlip

/-! ### $\mathbb{R}$-Homogeneity and Continuity of Riemannian Gradient and Hessian -/

/-- Real scalar homogeneity of the penalized Riemannian Hessian `riemHessPenalized`. -/
theorem riemHessPenalized_smul {d K m : ℕ} (β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (η : Fin (K - 1) → ℝ)
    (c : ℝ) (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ξη : Fin (K - 1) → ℝ) :
    riemHessPenalized β ζ Ψ x S η (c • ξS) (c • ξη) =
      (fun l ↦ c • (riemHessPenalized β ζ Ψ x S η ξS ξη).1 l,
       fun r ↦ c * (riemHessPenalized β ζ Ψ x S η ξS ξη).2 r) := by
  have hcoeffA_smul : ∀ (y : Fin (d + 1) → ℝ) (j : Fin K),
      hessCoeffA y S (c • ξS) (c • ξη) j = c * hessCoeffA y S ξS ξη j := by
    intro y j
    simp only [hessCoeffA_def, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, fullEta_def]
    split_ifs
    · ring
    · simp; ring
  have htermC_smul : ∀ (y : Fin (d + 1) → ℝ) (j : Fin K),
      hessTermC y (S j) (c • ξS j) = c • hessTermC y (S j) (ξS j) := by
    intro y j
    simp only [hessTermC_def, Matrix.mul_smul, Matrix.smul_mul, smul_add]
  ext l a b
  · simp only [riemHessPenalized_def, riemHessReformulated_def, riemHessPen_def, Pi.smul_apply,
      hcoeffA_smul]
    simp only [htermC_smul, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hsum_i : (∑ i : Fin m, responsibility x S η i l •
        (c • hessTermC (augObs (x i)) (S l) (ξS l) -
          (c * hessCoeffA (augObs (x i)) S ξS ξη l -
            ∑ j : Fin K, responsibility x S η i j *
              (c * hessCoeffA (augObs (x i)) S ξS ξη j)) •
            (Matrix.vecMulVec (augObs (x i)) (augObs (x i)) - S l))) a b =
        c * (∑ i : Fin m, responsibility x S η i l •
          (hessTermC (augObs (x i)) (S l) (ξS l) -
            (hessCoeffA (augObs (x i)) S ξS ξη l -
              ∑ j : Fin K, responsibility x S η i j *
                hessCoeffA (augObs (x i)) S ξS ξη j) •
              (Matrix.vecMulVec (augObs (x i)) (augObs (x i)) - S l))) a b := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsum_j : (∑ j : Fin K, responsibility x S η i j *
          (c * hessCoeffA (augObs (x i)) S ξS ξη j)) =
          c * ∑ j : Fin K, responsibility x S η i j *
            hessCoeffA (augObs (x i)) S ξS ξη j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum_j]; ring
    rw [hsum_i]; ring
  · simp only [riemHessPenalized_def, riemHessReformulated_def, riemHessPen_def, Pi.smul_apply,
      hcoeffA_smul, smul_eq_mul]
    have hsum_i : (∑ i : Fin m, (responsibility x S η i ⟨l.1, Nat.lt_of_lt_pred l.2⟩ *
        (c * hessCoeffA (augObs (x i)) S ξS ξη ⟨l.1, Nat.lt_of_lt_pred l.2⟩ -
          ∑ j : Fin K, responsibility x S η i j *
            (c * hessCoeffA (augObs (x i)) S ξS ξη j)) -
        2 * softmaxWeight η ⟨l.1, Nat.lt_of_lt_pred l.2⟩ *
          (c * ξη l - ∑ j : Fin (K - 1),
            softmaxWeight η ⟨j.1, Nat.lt_of_lt_pred j.2⟩ * (c * ξη j)))) =
        c * (∑ i : Fin m, (responsibility x S η i ⟨l.1, Nat.lt_of_lt_pred l.2⟩ *
          (hessCoeffA (augObs (x i)) S ξS ξη ⟨l.1, Nat.lt_of_lt_pred l.2⟩ -
            ∑ j : Fin K, responsibility x S η i j *
              hessCoeffA (augObs (x i)) S ξS ξη j) -
          2 * softmaxWeight η ⟨l.1, Nat.lt_of_lt_pred l.2⟩ *
            (ξη l - ∑ j : Fin (K - 1),
              softmaxWeight η ⟨j.1, Nat.lt_of_lt_pred j.2⟩ * ξη j))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsum_j : (∑ j : Fin K, responsibility x S η i j *
          (c * hessCoeffA (augObs (x i)) S ξS ξη j)) =
          c * ∑ j : Fin K, responsibility x S η i j *
            hessCoeffA (augObs (x i)) S ξS ξη j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hsum_r : (∑ j : Fin (K - 1),
          softmaxWeight η ⟨j.1, Nat.lt_of_lt_pred j.2⟩ * (c * ξη j)) =
          c * ∑ j : Fin (K - 1),
            softmaxWeight η ⟨j.1, Nat.lt_of_lt_pred j.2⟩ * ξη j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum_j, hsum_r]; ring
    have hsum_r : (∑ j : Fin (K - 1),
        softmaxWeight η ⟨j.1, Nat.lt_of_lt_pred j.2⟩ * (c * ξη j)) =
        c * ∑ j : Fin (K - 1),
          softmaxWeight η ⟨j.1, Nat.lt_of_lt_pred j.2⟩ * ξη j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_i, hsum_r]; ring

/-- The Riemannian Hessian `riemHessPenalized` is $C^2$ at every `(θ, ξ)` with
`IsReformulatedParam θ.1`. -/
theorem contDiffAt_riemHessPenalized {d K m : ℕ} (hK : 1 ≤ K)
    (β ζ : ℝ) (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {q : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
         ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ))}
    (hq : IsReformulatedParam q.1.1) :
    ContDiffAt ℝ 2
      (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
               ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
        riemHessPenalized β ζ Ψ x w.1.1 w.1.2 w.2.1 w.2.2) q := by
  have : NeZero K := ⟨by omega⟩
  have hS : ∀ j : Fin K,
      ContDiffAt ℝ 2
        (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
                 ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
          w.1.1 j) q :=
    fun j ↦ contDiffAt_pi_apply (contDiffAt_fst.comp q contDiffAt_fst) j
  have hη : ∀ r : Fin (K - 1),
      ContDiffAt ℝ 2
        (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
                 ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
          w.1.2 r) q :=
    fun r ↦ contDiffAt_pi_apply (contDiffAt_snd.comp q contDiffAt_fst) r
  have hξS : ∀ j : Fin K,
      ContDiffAt ℝ 2
        (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
                 ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
          w.2.1 j) q :=
    fun j ↦ contDiffAt_pi_apply (contDiffAt_fst.comp q contDiffAt_snd) j
  have hξη : ∀ r : Fin (K - 1),
      ContDiffAt ℝ 2
        (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
                 ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
          w.2.2 r) q :=
    fun r ↦ contDiffAt_pi_apply (contDiffAt_snd.comp q contDiffAt_snd) r
  have hinv : ∀ j : Fin K,
      ContDiffAt ℝ 2
        (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
                 ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
          (w.1.1 j)⁻¹) q :=
    fun j ↦ ((contDiffAt_matrix_inv_of_posDef (hq j)).of_le (by decide)).comp q (hS j)
  have hdet_j : ∀ j : Fin K,
      ContDiffAt ℝ 2
        (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
                 ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
          (w.1.1 j).det) q := by
    intro j
    have hdet_eq : (Matrix.det : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ → ℝ) =
        fun M ↦ ∑ σ : Equiv.Perm (Fin (d + 1)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ a, M (σ a) a :=
      funext Matrix.det_apply'
    have hdet_poly : ContDiff ℝ 2 (Matrix.det : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ → ℝ) := by
      rw [hdet_eq]
      refine ContDiff.sum fun σ _ ↦ contDiff_const.mul ?_
      refine contDiff_finset_prod Finset.univ fun a _ ↦ ?_
      exact (matrixEntryCLM (d + 1) (σ a) a).contDiff
    exact hdet_poly.contDiffAt.comp q (hS j)
  have hfull_η1 : ∀ j : Fin K,
      ContDiffAt ℝ 2
        (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
                 ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
          fullEta w.1.2 j) q := by
    intro j; simp only [fullEta_def]; split_ifs with h
    · exact hη ⟨j.1, h⟩
    · exact contDiffAt_const
  have hfull_η2 : ∀ j : Fin K,
      ContDiffAt ℝ 2
        (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
                 ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
          fullEta w.2.2 j) q := by
    intro j; simp only [fullEta_def]; split_ifs with h
    · exact hξη ⟨j.1, h⟩
    · exact contDiffAt_const
  have hsoft : ∀ j : Fin K,
      ContDiffAt ℝ 2
        (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
                 ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
          softmaxWeight w.1.2 j) q := by
    intro j; simp only [softmaxWeight_def]
    exact (hfull_η1 j).exp.div (ContDiffAt.sum fun i _ ↦ (hfull_η1 i).exp)
      (sum_exp_fullEta_pos q.1.2).ne'
  have hqGauss : ∀ (y : Fin (d + 1) → ℝ) (j : Fin K),
      ContDiffAt ℝ 2
        (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
                 ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
          qGaussian y (w.1.1 j)) q := by
    intro y j
    have hev :
        (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
                 ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
          qGaussian y (w.1.1 j)) =ᶠ[𝓝 q]
        fun w ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) *
          (Real.exp (-(1 / 2 : ℝ) * Real.log (w.1.1 j).det) *
            Real.exp ((1 / 2 : ℝ) * (1 - y ⬝ᵥ ((w.1.1 j)⁻¹ *ᵥ y)))) := by
      have hopen : IsOpen
          {w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
               ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) |
            0 < (w.1.1 j).det} :=
        isOpen_lt continuous_const
          (continuous_id.matrix_det.comp ((continuous_apply j).comp
            (continuous_fst.comp continuous_fst)))
      filter_upwards [hopen.mem_nhds (hq j).det_pos] with w hw
      simp only [qGaussian_def, Real.rpow_def_of_pos hw]; ring_nf
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have hquad : ContDiffAt ℝ 2
        (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
                 ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
          y ⬝ᵥ ((w.1.1 j)⁻¹ *ᵥ y)) q := by
      simp only [dotProduct, Matrix.mulVec]
      refine ContDiffAt.sum fun a _ ↦ contDiffAt_const.mul (ContDiffAt.sum fun b _ ↦ ?_)
      exact (contDiffAt_matrix_entry (hinv j) a b).mul contDiffAt_const
    exact contDiffAt_const.mul
      (((contDiffAt_const.mul ((hdet_j j).log (hq j).det_pos.ne')).exp).mul
        ((contDiffAt_const.mul (contDiffAt_const.sub hquad)).exp))
  have hresp : ∀ (i : Fin m) (l : Fin K),
      ContDiffAt ℝ 2
        (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
                 ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
          responsibility x w.1.1 w.1.2 i l) q := by
    intro i l; simp only [responsibility_def, compDensity_def]
    refine ((hsoft l).mul (hqGauss (augObs (x i)) l)).div
      (ContDiffAt.sum fun j _ ↦ (hsoft j).mul (hqGauss (augObs (x i)) j)) ?_
    exact (Finset.sum_pos (fun j _ ↦ compDensity_pos x hq q.1.2 i j) Finset.univ_nonempty).ne'
  let htr_clm := (Matrix.traceLinearMap (Fin (d + 1)) ℝ ℝ).toContinuousLinearMap
  have htr_eq : (Matrix.trace : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ → ℝ) = htr_clm := rfl
  have hcoeffA : ∀ (y : Fin (d + 1) → ℝ) (l : Fin K),
      ContDiffAt ℝ 2
        (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
                 ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
          hessCoeffA y w.1.1 w.2.1 w.2.2 l) q := by
    intro y l; simp only [hessCoeffA_def]
    refine (ContDiffAt.sub ?_ ?_).add (contDiffAt_const.mul (hfull_η2 l))
    · simp only [dotProduct, Matrix.mulVec]
      refine ContDiffAt.sum fun a _ ↦ contDiffAt_const.mul (ContDiffAt.sum fun b _ ↦ ?_)
      exact (contDiffAt_matrix_entry (((hinv l).mul (hξS l)).mul (hinv l)) a b).mul
        contDiffAt_const
    · rw [htr_eq]; exact htr_clm.contDiff.contDiffAt.comp q ((hinv l).mul (hξS l))
  have htermC : ∀ (y : Fin (d + 1) → ℝ) (l : Fin K),
      ContDiffAt ℝ 2
        (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
                 ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
          hessTermC y (w.1.1 l) (w.2.1 l)) q := by
    intro y l; simp only [hessTermC_def]
    exact ((contDiffAt_const.mul (hinv l)).mul (hξS l)).add
      (((hξS l).mul (hinv l)).mul contDiffAt_const)
  refine ContDiffAt.prodMk ?_ ?_
  · rw [contDiffAt_pi]; intro l
    simp only [riemHessReformulated_def, riemHessPen_def]
    refine (ContDiffAt.const_smul (-(1 / 4 : ℝ)) (ContDiffAt.sum fun i _ ↦ ?_)).add
      (ContDiffAt.const_smul (-(β / 4 : ℝ))
        (((contDiffAt_const.mul (hinv l)).mul (hξS l)).add
          (((hξS l).mul (hinv l)).mul contDiffAt_const)))
    exact (hresp i l).smul ((htermC (augObs (x i)) l).sub
      (((hcoeffA (augObs (x i)) l).sub
        (ContDiffAt.sum fun j _ ↦ (hresp i j).mul (hcoeffA (augObs (x i)) j))).smul
        (contDiffAt_const.sub (hS l))))
  · rw [contDiffAt_pi]; intro r
    simp only [riemHessReformulated_def, riemHessPen_def]
    let rIdx : Fin K := ⟨r.1, Nat.lt_of_lt_pred r.2⟩
    refine (contDiffAt_const.mul (ContDiffAt.sum fun i _ ↦ ?_)).add
      (((contDiffAt_const.mul contDiffAt_const).mul (hsoft rIdx)).mul ((hξη r).sub
        (ContDiffAt.sum fun j _ ↦ (hsoft ⟨j.1, Nat.lt_of_lt_pred j.2⟩).mul (hξη j))))
    exact ((hresp i rIdx).mul ((hcoeffA (augObs (x i)) rIdx).sub
      (ContDiffAt.sum fun j _ ↦ (hresp i j).mul (hcoeffA (augObs (x i)) j)))).sub
      ((contDiffAt_const.mul (hsoft rIdx)).mul ((hξη r).sub
        (ContDiffAt.sum fun j _ ↦ (hsoft ⟨j.1, Nat.lt_of_lt_pred j.2⟩).mul (hξη j))))

/-- Continuity of the Riemannian Hessian quadratic form `(θ, ξ) ↦ |⟨-Hess L̂_pen(θ)[ξ], ξ⟩_θ|`
on `S × closedBall 0 1` whenever every `θ ∈ S` has positive-definite blocks. -/
theorem continuousOn_riemHessPenalized {d K m : ℕ} (hK : 1 ≤ K)
    (β ζ : ℝ) (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    (S : Set ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)))
    (hS : ∀ θ ∈ S, IsReformulatedParam θ.1) :
    ContinuousOn
      (fun q : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
               ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
        let h := riemHessPenalized β ζ Ψ x q.1.1 q.1.2 q.2.1 q.2.2
        |riemInner q.1.1 (fun l ↦ -h.1 l) q.2.1 (fun r ↦ -h.2 r) q.2.2|)
      (S ×ˢ Metric.closedBall 0 1) := by
  intro q hq
  have hpd := hS q.1 hq.1
  have hhess_cd : ContDiffAt ℝ 1
      (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
               ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
        riemHessPenalized β ζ Ψ x w.1.1 w.1.2 w.2.1 w.2.2) q :=
    (contDiffAt_riemHessPenalized hK β ζ Ψ x hpd).of_le (by decide)
  let htr_clm := (Matrix.traceLinearMap (Fin (d + 1)) ℝ ℝ).toContinuousLinearMap
  have htr_eq : (Matrix.trace : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ → ℝ) = htr_clm := rfl
  have hquad_cd : ContDiffAt ℝ 1
      (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
               ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
        let h := riemHessPenalized β ζ Ψ x w.1.1 w.1.2 w.2.1 w.2.2
        riemInner w.1.1 (fun l ↦ -h.1 l) w.2.1 (fun r ↦ -h.2 r) w.2.2) q := by
    simp only [riemInner_def, spdInner_def]
    refine (ContDiffAt.sum fun l _ ↦ ?_).add (ContDiffAt.sum fun r _ ↦ ?_)
    · have hS_l : ContDiffAt ℝ 1
          (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
                   ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
            w.1.1 l) q :=
        contDiffAt_pi_apply (contDiffAt_fst.comp q contDiffAt_fst) l
      have hinv_l := ((contDiffAt_matrix_inv_of_posDef (hpd l)).of_le (by decide)).comp q hS_l
      have hh1_l : ContDiffAt ℝ 1
          (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
                   ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
            -(riemHessPenalized β ζ Ψ x w.1.1 w.1.2 w.2.1 w.2.2).1 l) q :=
        (contDiffAt_pi_apply (contDiffAt_fst.comp q hhess_cd) l).neg
      have hξ_l : ContDiffAt ℝ 1
          (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
                   ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
            w.2.1 l) q :=
        contDiffAt_pi_apply (contDiffAt_fst.comp q contDiffAt_snd) l
      rw [htr_eq]
      exact htr_clm.contDiff.contDiffAt.comp q (((hinv_l.mul hh1_l).mul hinv_l).mul hξ_l)
    · have hh2_r : ContDiffAt ℝ 1
          (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
                   ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
            -(riemHessPenalized β ζ Ψ x w.1.1 w.1.2 w.2.1 w.2.2).2 r) q :=
        (contDiffAt_pi_apply (contDiffAt_snd.comp q hhess_cd) r).neg
      have hξ_r : ContDiffAt ℝ 1
          (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
                   ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
            w.2.2 r) q :=
        contDiffAt_pi_apply (contDiffAt_snd.comp q contDiffAt_snd) r
      exact hh2_r.mul hξ_r
  exact hquad_cd.continuousAt.abs.continuousWithinAt

/-- Continuity of the Riemannian Hessian norm `(θ, ξ) ↦ riemNorm θ.1 (Hess(θ)[ξ]).1 (Hess(θ)[ξ]).2`
on `S × closedBall 0 1` whenever every `θ ∈ S` has positive-definite blocks. -/
theorem continuousOn_riemHessPenalized_norm {d K m : ℕ} (hK : 1 ≤ K)
    (β ζ : ℝ) (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    (S : Set ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)))
    (hS : ∀ θ ∈ S, IsReformulatedParam θ.1) :
    ContinuousOn
      (fun q : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
               ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
        let h := riemHessPenalized β ζ Ψ x q.1.1 q.1.2 q.2.1 q.2.2
        riemNorm q.1.1 h.1 h.2)
      (S ×ˢ Metric.closedBall 0 1) := by
  intro q hq
  have hpd := hS q.1 hq.1
  have hhess_cd : ContDiffAt ℝ 1
      (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
               ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
        riemHessPenalized β ζ Ψ x w.1.1 w.1.2 w.2.1 w.2.2) q :=
    (contDiffAt_riemHessPenalized hK β ζ Ψ x hpd).of_le (by decide)
  let htr_clm := (Matrix.traceLinearMap (Fin (d + 1)) ℝ ℝ).toContinuousLinearMap
  have htr_eq : (Matrix.trace : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ → ℝ) = htr_clm := rfl
  have hsq_cd : ContDiffAt ℝ 1
      (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
               ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
        let h := riemHessPenalized β ζ Ψ x w.1.1 w.1.2 w.2.1 w.2.2
        riemInner w.1.1 h.1 h.1 h.2 h.2) q := by
    simp only [riemInner_def, spdInner_def]
    refine (ContDiffAt.sum fun l _ ↦ ?_).add (ContDiffAt.sum fun r _ ↦ ?_)
    · have hS_l : ContDiffAt ℝ 1
          (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
                   ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
            w.1.1 l) q :=
        contDiffAt_pi_apply (contDiffAt_fst.comp q contDiffAt_fst) l
      have hinv_l := ((contDiffAt_matrix_inv_of_posDef (hpd l)).of_le (by decide)).comp q hS_l
      have hh1_l : ContDiffAt ℝ 1
          (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
                   ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
            (riemHessPenalized β ζ Ψ x w.1.1 w.1.2 w.2.1 w.2.2).1 l) q :=
        contDiffAt_pi_apply (contDiffAt_fst.comp q hhess_cd) l
      rw [htr_eq]
      exact htr_clm.contDiff.contDiffAt.comp q (((hinv_l.mul hh1_l).mul hinv_l).mul hh1_l)
    · have hh2_r : ContDiffAt ℝ 1
          (fun w : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
                   ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
            (riemHessPenalized β ζ Ψ x w.1.1 w.1.2 w.2.1 w.2.2).2 r) q :=
        contDiffAt_pi_apply (contDiffAt_snd.comp q hhess_cd) r
      exact hh2_r.mul hh2_r
  simp only [riemNorm_def]
  exact hsq_cd.continuousAt.sqrt.continuousWithinAt

/-- Continuity of the Riemannian gradient norm `θ ↦ riemNorm θ.1 (g θ).1 (g θ).2` on any
set `S` whose elements have positive-definite blocks. -/
theorem continuousOn_riemGradPenalized_norm {d K m : ℕ} (hK : 1 ≤ K)
    (ρ β ζ : ℝ) (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    (S : Set ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)))
    (hS : ∀ θ ∈ S, IsReformulatedParam θ.1) :
    ContinuousOn
      (fun θ : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        let g := riemGradPenalized ρ β ζ Ψ x θ.1 θ.2
        riemNorm θ.1 g.1 g.2) S := by
  have : NeZero K := ⟨by omega⟩
  intro θ hθ
  have hpd := hS θ hθ
  have hS_coord : ∀ j : Fin K,
      ContDiffAt ℝ 1
        (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦ p.1 j) θ :=
    fun j ↦ contDiffAt_pi_apply contDiffAt_fst j
  have hη_coord : ∀ r : Fin (K - 1),
      ContDiffAt ℝ 1
        (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦ p.2 r) θ :=
    fun r ↦ contDiffAt_pi_apply contDiffAt_snd r
  have hinv_j : ∀ j : Fin K,
      ContDiffAt ℝ 1
        (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          (p.1 j)⁻¹) θ :=
    fun j ↦ ((contDiffAt_matrix_inv_of_posDef (hpd j)).of_le (by decide)).comp θ (hS_coord j)
  have hdet_j : ∀ j : Fin K,
      ContDiffAt ℝ 1
        (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          (p.1 j).det) θ := by
    intro j
    have hdet_eq : (Matrix.det : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ → ℝ) =
        fun M ↦ ∑ σ : Equiv.Perm (Fin (d + 1)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ a, M (σ a) a :=
      funext Matrix.det_apply'
    have hdet_poly : ContDiff ℝ 1 (Matrix.det : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ → ℝ) := by
      rw [hdet_eq]
      refine ContDiff.sum fun σ _ ↦ contDiff_const.mul ?_
      refine contDiff_finset_prod Finset.univ fun a _ ↦ ?_
      exact (matrixEntryCLM (d + 1) (σ a) a).contDiff
    exact hdet_poly.contDiffAt.comp θ (hS_coord j)
  have hfullEta : ∀ j : Fin K,
      ContDiffAt ℝ 1
        (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          fullEta p.2 j) θ := by
    intro j; simp only [fullEta_def]; split_ifs with h
    · exact hη_coord ⟨j.1, h⟩
    · exact contDiffAt_const
  have hsoft : ∀ j : Fin K,
      ContDiffAt ℝ 1
        (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          softmaxWeight p.2 j) θ := by
    intro j; simp only [softmaxWeight_def]
    exact (hfullEta j).exp.div (ContDiffAt.sum fun i _ ↦ (hfullEta i).exp)
      (sum_exp_fullEta_pos θ.2).ne'
  have hqGauss : ∀ (y : Fin (d + 1) → ℝ) (j : Fin K),
      ContDiffAt ℝ 1
        (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          qGaussian y (p.1 j)) θ := by
    intro y j
    have hev :
        (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          qGaussian y (p.1 j)) =ᶠ[𝓝 θ]
        fun p ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) *
          (Real.exp (-(1 / 2 : ℝ) * Real.log (p.1 j).det) *
            Real.exp ((1 / 2 : ℝ) * (1 - y ⬝ᵥ ((p.1 j)⁻¹ *ᵥ y)))) := by
      have hopen : IsOpen
          {p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) |
            0 < (p.1 j).det} :=
        isOpen_lt continuous_const
          (continuous_id.matrix_det.comp ((continuous_apply j).comp continuous_fst))
      filter_upwards [hopen.mem_nhds (hpd j).det_pos] with p hp
      simp only [qGaussian_def, Real.rpow_def_of_pos hp]; ring_nf
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have hquad : ContDiffAt ℝ 1
        (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          y ⬝ᵥ ((p.1 j)⁻¹ *ᵥ y)) θ := by
      simp only [dotProduct, Matrix.mulVec]
      refine ContDiffAt.sum fun a _ ↦ contDiffAt_const.mul (ContDiffAt.sum fun b _ ↦ ?_)
      exact (contDiffAt_matrix_entry (hinv_j j) a b).mul contDiffAt_const
    exact contDiffAt_const.mul
      (((contDiffAt_const.mul ((hdet_j j).log (hpd j).det_pos.ne')).exp).mul
        ((contDiffAt_const.mul (contDiffAt_const.sub hquad)).exp))
  have hresp : ∀ (i : Fin m) (l : Fin K),
      ContDiffAt ℝ 1
        (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          responsibility x p.1 p.2 i l) θ := by
    intro i l; simp only [responsibility_def, compDensity_def]
    refine ((hsoft l).mul (hqGauss (augObs (x i)) l)).div
      (ContDiffAt.sum fun j _ ↦ (hsoft j).mul (hqGauss (augObs (x i)) j)) ?_
    exact (Finset.sum_pos (fun j _ ↦ compDensity_pos x hpd θ.2 i j) Finset.univ_nonempty).ne'
  let htr_clm := (Matrix.traceLinearMap (Fin (d + 1)) ℝ ℝ).toContinuousLinearMap
  have htr_eq : (Matrix.trace : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ → ℝ) = htr_clm := rfl
  have hgrad_cd : ContDiffAt ℝ 1
      (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        riemGradPenalized ρ β ζ Ψ x p.1 p.2) θ := by
    simp only [riemGradPenalized_def]
    refine ContDiffAt.prodMk ?_ ?_
    · rw [contDiffAt_pi]; intro l
      simp only [riemGradReformulated_def, riemGradPen_def]
      refine (ContDiffAt.const_smul (1 / 2 : ℝ) (ContDiffAt.sum fun i _ ↦ ?_)).add
        (ContDiffAt.const_smul (-(1 / 2 : ℝ))
          ((ContDiffAt.const_smul ρ (hS_coord l)).sub contDiffAt_const))
      exact (hresp i l).smul (contDiffAt_const.sub (hS_coord l))
    · rw [contDiffAt_pi]; intro r
      simp only [riemGradReformulated_def, riemGradPen_def]
      let rIdx : Fin K := ⟨r.1, Nat.lt_of_lt_pred r.2⟩
      refine (ContDiffAt.sum fun i _ ↦ ?_).add
        (contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_const.mul (hsoft rIdx))))
      exact (hresp i rIdx).sub ((hsoft rIdx).mul (ContDiffAt.sum fun j _ ↦ hresp i j))
  have hnorm_sq_cd : ContDiffAt ℝ 1
      (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        let g := riemGradPenalized ρ β ζ Ψ x p.1 p.2
        riemInner p.1 g.1 g.1 g.2 g.2) θ := by
    simp only [riemInner_def, spdInner_def]
    refine (ContDiffAt.sum fun l _ ↦ ?_).add (ContDiffAt.sum fun r _ ↦ ?_)
    · have hg1_l : ContDiffAt ℝ 1
          (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
            (riemGradPenalized ρ β ζ Ψ x p.1 p.2).1 l) θ :=
        contDiffAt_pi_apply (contDiffAt_fst.comp θ hgrad_cd) l
      rw [htr_eq]
      exact htr_clm.contDiff.contDiffAt.comp θ
        ((((hinv_j l).mul hg1_l).mul (hinv_j l)).mul hg1_l)
    · have hg2_r : ContDiffAt ℝ 1
          (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
            (riemGradPenalized ρ β ζ Ψ x p.1 p.2).2 r) θ :=
        contDiffAt_pi_apply (contDiffAt_snd.comp θ hgrad_cd) r
      exact hg2_r.mul hg2_r
  simp only [riemNorm_def]
  exact hnorm_sq_cd.continuousAt.sqrt.continuousWithinAt

end SmoothnessAndContinuity

end Papers.arxiv_2104_14957
