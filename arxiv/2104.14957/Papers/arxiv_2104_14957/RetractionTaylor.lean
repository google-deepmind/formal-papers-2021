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

public import Papers.arxiv_2104_14957.LocalStrongConvexity
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Exponential Retraction Derivatives and Cubic Taylor Bounds

Provides the Riemannian triangle inequality (`riemNorm_add_le`), $C^2$ regularity of
`riemGradPenalized`, exact first and second derivatives along exponential retraction rays, and the
uniform third-order Taylor remainder and quadratic gradient-remainder bounds on compact iterate
regions (`local_c3_retraction_taylor`, `local_grad_expRetraction_quad_bound`).
-/

public section

namespace Papers.arxiv_2104_14957

open Filter Topology
open scoped Matrix Matrix.Norms.Operator

/-! ### Riemannian Triangle Inequality and Gradient Smoothness -/

section RetractionTaylorHelpers

/-- Triangle inequality for the product Riemannian norm `riemNorm` on symmetric tangent pairs. -/
theorem riemNorm_add_le {d K : ℕ}
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    {uS vS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (huS : IsTangentVec uS) (hvS : IsTangentVec vS)
    (uη vη : Fin (K - 1) → ℝ) :
    riemNorm S (uS + vS) (uη + vη) ≤ riemNorm S uS uη + riemNorm S vS vη := by
  have hlin : ∀ t : ℝ,
      riemInner S (t • uS + vS) (t • uS + vS) (t • uη + vη) (t • uη + vη) =
        t ^ 2 * riemNorm S uS uη ^ 2 + 2 * t * riemInner S uS vS uη vη +
          riemNorm S vS vη ^ 2 := by
    intro t
    have hnu : riemInner S uS uS uη uη = riemNorm S uS uη ^ 2 :=
      (Real.sq_sqrt (riemInner_nonneg hS huS uη)).symm
    have hnv : riemInner S vS vS vη vη = riemNorm S vS vη ^ 2 :=
      (Real.sq_sqrt (riemInner_nonneg hS hvS vη)).symm
    have hS_sym : ∑ j : Fin K, ((S j)⁻¹ * vS j * (S j)⁻¹ * uS j).trace =
        ∑ j : Fin K, ((S j)⁻¹ * uS j * (S j)⁻¹ * vS j).trace :=
      Finset.sum_congr rfl fun j _ ↦ spdInner_symm (hS j) (hvS j) (huS j)
    have hS_id : ∑ j : Fin K, ((S j)⁻¹ * (t • uS j + vS j) * (S j)⁻¹ * (t • uS j + vS j)).trace =
        t ^ 2 * (∑ j : Fin K, ((S j)⁻¹ * uS j * (S j)⁻¹ * uS j).trace) +
          t * (∑ j : Fin K, ((S j)⁻¹ * uS j * (S j)⁻¹ * vS j).trace) +
          t * (∑ j : Fin K, ((S j)⁻¹ * vS j * (S j)⁻¹ * uS j).trace) +
          ∑ j : Fin K, ((S j)⁻¹ * vS j * (S j)⁻¹ * vS j).trace := by
      have hterm : ∀ j : Fin K,
          ((S j)⁻¹ * (t • uS j + vS j) * (S j)⁻¹ * (t • uS j + vS j)).trace =
          t ^ 2 * ((S j)⁻¹ * uS j * (S j)⁻¹ * uS j).trace +
            t * ((S j)⁻¹ * uS j * (S j)⁻¹ * vS j).trace +
            t * ((S j)⁻¹ * vS j * (S j)⁻¹ * uS j).trace +
            ((S j)⁻¹ * vS j * (S j)⁻¹ * vS j).trace := by
        intro j
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hS_sym] at hS_id
    have hη_id : ∑ r : Fin (K - 1), (t * uη r + vη r) * (t * uη r + vη r) =
        t ^ 2 * (∑ r : Fin (K - 1), uη r * uη r) +
          2 * t * (∑ r : Fin (K - 1), uη r * vη r) +
          ∑ r : Fin (K - 1), vη r * vη r := by
      have hterm : ∀ r : Fin (K - 1), (t * uη r + vη r) * (t * uη r + vη r) =
          t ^ 2 * (uη r * uη r) + 2 * t * (uη r * vη r) + vη r * vη r := fun r ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [riemInner_def, spdInner_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      at hnu hnv ⊢
    rw [hS_id, hη_id, ← hnu, ← hnv]
    ring
  have hcs : riemInner S uS vS uη vη ≤ riemNorm S uS uη * riemNorm S vS vη := by
    set a := riemNorm S uS uη
    set b := riemInner S uS vS uη vη
    set c := riemNorm S vS vη
    have ha_nn : 0 ≤ a := by dsimp only [a]; rw [riemNorm_def]; exact Real.sqrt_nonneg _
    have hc_nn : 0 ≤ c := by dsimp only [c]; rw [riemNorm_def]; exact Real.sqrt_nonneg _
    by_cases ha0 : a = 0
    · by_cases hb_pos : 0 < b
      · exfalso
        have htan_c : IsTangentVec ((-((c ^ 2 + 1) / (2 * b))) • uS + vS) := by
          intro j; simp only [Pi.add_apply, Pi.smul_apply]; exact ((huS j).smul _).add (hvS j)
        have hlarge := riemInner_nonneg hS htan_c
          ((-((c ^ 2 + 1) / (2 * b))) • uη + vη)
        rw [hlin (-((c ^ 2 + 1) / (2 * b))), ha0] at hlarge
        have hmul_b : ((c ^ 2 + 1) / (2 * b)) * b = (c ^ 2 + 1) / 2 := by
          field_simp [hb_pos.ne']
        nlinarith [sq_nonneg c]
      · rw [ha0, zero_mul]; exact not_lt.mp hb_pos
    · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
      have htan_0 : IsTangentVec ((-b / a ^ 2) • uS + vS) := by
        intro j; simp only [Pi.add_apply, Pi.smul_apply]; exact ((huS j).smul _).add (hvS j)
      have h0 := riemInner_nonneg hS htan_0 ((-b / a ^ 2) • uη + vη)
      rw [hlin (-b / a ^ 2)] at h0
      have ha2_ne : a ^ 2 ≠ 0 := (sq_pos_of_pos ha_pos).ne'
      have ht1 : (-b / a ^ 2) ^ 2 * a ^ 2 = b ^ 2 / a ^ 2 := by field_simp [ha2_ne]
      have ht2 : 2 * (-b / a ^ 2) * b = -2 * b ^ 2 / a ^ 2 := by field_simp [ha2_ne]
      rw [ht1, ht2] at h0
      have hmul_a2 : (b ^ 2 / a ^ 2 + -2 * b ^ 2 / a ^ 2 + c ^ 2) * a ^ 2 =
          a ^ 2 * c ^ 2 - b ^ 2 := by field_simp [ha2_ne]; ring
      have hb2_le : b ^ 2 ≤ (a * c) ^ 2 := by
        have hprod := mul_nonneg h0 (sq_nonneg a)
        nlinarith [hmul_a2]
      exact le_of_sq_le_sq hb2_le (mul_nonneg ha_nn hc_nn)
  have hsq : riemNorm S (uS + vS) (uη + vη) ^ 2 ≤
      (riemNorm S uS uη + riemNorm S vS vη) ^ 2 := by
    have htan_uv : IsTangentVec (uS + vS) := fun j ↦ (huS j).add (hvS j)
    have h1 : riemNorm S (uS + vS) (uη + vη) ^ 2 =
        riemInner S ((1 : ℝ) • uS + vS) ((1 : ℝ) • uS + vS)
          ((1 : ℝ) • uη + vη) ((1 : ℝ) • uη + vη) := by
      rw [riemNorm_def, Real.sq_sqrt (riemInner_nonneg hS htan_uv (uη + vη))]
      simp only [one_smul]
    rw [h1, hlin 1]
    have hnn_u : 0 ≤ riemNorm S uS uη := by rw [riemNorm_def]; exact Real.sqrt_nonneg _
    have hnn_v : 0 ≤ riemNorm S vS vη := by rw [riemNorm_def]; exact Real.sqrt_nonneg _
    nlinarith [hnn_u, hnn_v]
  have hnn_sum : 0 ≤ riemNorm S uS uη + riemNorm S vS vη := by
    rw [riemNorm_def, riemNorm_def]; exact add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact le_of_sq_le_sq hsq hnn_sum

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

/-- The penalized Riemannian gradient `riemGradPenalized` is $C^2$ at every point
`θ` with positive-definite blocks `θ.1`. -/
theorem contDiffAt_riemGradPenalized {d K m : ℕ} (hK : 1 ≤ K)
    (ρ β ζ : ℝ) (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {θ : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)}
    (hθ : IsReformulatedParam θ.1) :
    ContDiffAt ℝ 2
      (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        riemGradPenalized ρ β ζ Ψ x p.1 p.2) θ := by
  have : NeZero K := ⟨by omega⟩
  let Ω := (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)
  have hS_coord : ∀ j : Fin K, ContDiffAt ℝ 2 (fun p : Ω ↦ p.1 j) θ := fun j ↦
    (contDiff_apply ℝ (fun _ : Fin K ↦ Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) j).contDiffAt.comp
      θ contDiffAt_fst
  have hη_coord : ∀ r : Fin (K - 1), ContDiffAt ℝ 2 (fun p : Ω ↦ p.2 r) θ := fun r ↦
    (contDiff_apply ℝ (fun _ : Fin (K - 1) ↦ ℝ) r).contDiffAt.comp θ contDiffAt_snd
  have hinv_j : ∀ j : Fin K, ContDiffAt ℝ 2 (fun p : Ω ↦ (p.1 j)⁻¹) θ := fun j ↦
    ((contDiffAt_matrix_inv_of_posDef (hθ j)).of_le (by decide)).comp θ (hS_coord j)
  have hdet_j : ∀ j : Fin K, ContDiffAt ℝ 2 (fun p : Ω ↦ (p.1 j).det) θ := by
    intro j
    have hdet_eq : (Matrix.det : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ → ℝ) =
        fun M ↦ ∑ σ : Equiv.Perm (Fin (d + 1)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ a, M (σ a) a :=
      funext Matrix.det_apply'
    have hdet_poly : ContDiff ℝ 2 (Matrix.det : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ → ℝ) := by
      rw [hdet_eq]
      refine ContDiff.sum fun σ _ ↦ contDiff_const.mul ?_
      refine contDiff_finset_prod Finset.univ fun a _ ↦ ?_
      let ent : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ →L[ℝ] ℝ :=
        ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) a).comp
          (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ Fin (d + 1) → ℝ) (σ a))
        ).toContinuousLinearMap
      exact ent.contDiff
    exact hdet_poly.contDiffAt.comp θ (hS_coord j)
  have hfullEta : ∀ j : Fin K, ContDiffAt ℝ 2 (fun p : Ω ↦ fullEta p.2 j) θ := by
    intro j; simp only [fullEta_def]; split_ifs with h
    · exact hη_coord ⟨j.1, h⟩
    · exact contDiffAt_const
  have hsoft : ∀ j : Fin K, ContDiffAt ℝ 2 (fun p : Ω ↦ softmaxWeight p.2 j) θ := by
    intro j; simp only [softmaxWeight_def]
    exact (hfullEta j).exp.div (ContDiffAt.sum fun i _ ↦ (hfullEta i).exp)
      (sum_exp_fullEta_pos θ.2).ne'
  have hqGauss : ∀ (y : Fin (d + 1) → ℝ) (j : Fin K),
      ContDiffAt ℝ 2 (fun p : Ω ↦ qGaussian y (p.1 j)) θ := by
    intro y j
    have hev : (fun p : Ω ↦ qGaussian y (p.1 j)) =ᶠ[𝓝 θ]
        fun p ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) *
          (Real.exp (-(1 / 2 : ℝ) * Real.log (p.1 j).det) *
            Real.exp ((1 / 2 : ℝ) * (1 - y ⬝ᵥ ((p.1 j)⁻¹ *ᵥ y)))) := by
      have hopen : IsOpen {p : Ω | 0 < (p.1 j).det} :=
        isOpen_lt continuous_const
          (continuous_id.matrix_det.comp ((continuous_apply j).comp continuous_fst))
      filter_upwards [hopen.mem_nhds (hθ j).det_pos] with p hp
      simp only [qGaussian_def, Real.rpow_def_of_pos hp]; ring_nf
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have hquad : ContDiffAt ℝ 2 (fun p : Ω ↦ y ⬝ᵥ ((p.1 j)⁻¹ *ᵥ y)) θ := by
      simp only [dotProduct, Matrix.mulVec]
      refine ContDiffAt.sum fun a _ ↦ contDiffAt_const.mul (ContDiffAt.sum fun b _ ↦ ?_)
      let ent : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ →L[ℝ] ℝ :=
        ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) b).comp
          (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ Fin (d + 1) → ℝ) a)
        ).toContinuousLinearMap
      exact (ent.contDiff.contDiffAt.comp θ (hinv_j j)).mul contDiffAt_const
    exact contDiffAt_const.mul
      (((contDiffAt_const.mul ((hdet_j j).log (hθ j).det_pos.ne')).exp).mul
        ((contDiffAt_const.mul (contDiffAt_const.sub hquad)).exp))
  have hresp : ∀ (i : Fin m) (l : Fin K),
      ContDiffAt ℝ 2 (fun p : Ω ↦ responsibility x p.1 p.2 i l) θ := by
    intro i l; simp only [responsibility_def, compDensity_def]
    refine ((hsoft l).mul (hqGauss (augObs (x i)) l)).div
      (ContDiffAt.sum fun j _ ↦ (hsoft j).mul (hqGauss (augObs (x i)) j)) ?_
    exact (Finset.sum_pos (fun j _ ↦ compDensity_pos x hθ θ.2 i j) Finset.univ_nonempty).ne'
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

/-- Derivative of the matrix exponential ray `s ↦ NormedSpace.exp (s • A)`. -/
theorem hasDerivAt_exp_smul_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    @HasDerivAt ℝ _ (Matrix (Fin n) (Fin n) ℝ)
      Matrix.linftyOpNormedAddCommGroup.toAddCommGroup
      Matrix.linftyOpNormedSpace.toModule
      Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace
      _ (fun s : ℝ ↦ NormedSpace.exp (s • A)) (NormedSpace.exp (t • A) * A) t := by
  have h1 : @HasDerivAt ℝ _ (Matrix (Fin n) (Fin n) ℝ)
      Matrix.linftyOpNormedAddCommGroup.toAddCommGroup
      Matrix.linftyOpNormedSpace.toModule
      Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace
      _ (fun s : ℝ ↦ (s - t) • A) A t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).sub_const t).smul_const A
  have h2 : @HasDerivAt ℝ _ (Matrix (Fin n) (Fin n) ℝ)
      Matrix.linftyOpNormedAddCommGroup.toAddCommGroup
      Matrix.linftyOpNormedSpace.toModule
      Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace
      _ (fun s : ℝ ↦ NormedSpace.exp ((s - t) • A))
      ((1 : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ) A) t := by
    refine HasFDerivAt.comp_hasDerivAt t ?_ h1
    rw [sub_self, zero_smul]
    convert hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix (Fin n) (Fin n) ℝ)
    exact Iff.rfl
  have h3 : @HasDerivAt ℝ _ (Matrix (Fin n) (Fin n) ℝ)
      Matrix.linftyOpNormedAddCommGroup.toAddCommGroup
      Matrix.linftyOpNormedSpace.toModule
      Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace
      _ (fun s : ℝ ↦ NormedSpace.exp (t • A) * NormedSpace.exp ((s - t) • A))
      (NormedSpace.exp (t • A) * A) t := by
    simpa only [one_apply_eq_self] using h2.const_mul (NormedSpace.exp (t • A))
  have heq : (fun s : ℝ ↦ NormedSpace.exp (s • A)) =
      fun s : ℝ ↦ NormedSpace.exp (t • A) * NormedSpace.exp ((s - t) • A) := by
    funext s
    have hst : s • A = t • A + (s - t) • A := by rw [← add_smul, add_sub_cancel]
    rw [hst]
    exact NormedSpace.exp_add_of_commute
      (Commute.smul_right (Commute.smul_left (Commute.refl A) t) (s - t))
  rw [heq]
  exact h3

/-- Derivative and tangent invariance along the exponential retraction ray
`s ↦ expRetraction S η (s • ξS) (s • ξη)`. -/
theorem hasDerivAt_expRetraction_ray {d K : ℕ}
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ)
    {ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hξS : IsTangentVec ξS)
    (ξη : Fin (K - 1) → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ expRetraction S η (s • ξS) (s • ξη))
      (fun j ↦ (expRetraction S η (t • ξS) (t • ξη)).1 j * ((S j)⁻¹ * ξS j), ξη) t ∧
    IsTangentVec (fun j ↦ (expRetraction S η (t • ξS) (t • ξη)).1 j * ((S j)⁻¹ * ξS j)) := by
  refine ⟨?_, fun j ↦ ?_⟩
  · have hfst : HasDerivAt (fun s : ℝ ↦ (expRetraction S η (s • ξS) (s • ξη)).1)
        (fun j ↦ (expRetraction S η (t • ξS) (t • ξη)).1 j * ((S j)⁻¹ * ξS j)) t := by
      refine hasDerivAt_pi.mpr fun j ↦ ?_
      have hA := hasDerivAt_exp_smul_matrix ((S j)⁻¹ * ξS j) t
      have heq : (fun s : ℝ ↦ (expRetraction S η (s • ξS) (s • ξη)).1 j) =
          fun s : ℝ ↦ S j * NormedSpace.exp (s • ((S j)⁻¹ * ξS j)) := by
        funext s; simp [expRetraction_def]
      rw [heq]
      have hmul := hA.const_mul (S j)
      simpa only [expRetraction_def, Pi.smul_apply, Matrix.mul_smul, Matrix.mul_assoc] using hmul
    have hsnd : HasDerivAt (fun s : ℝ ↦ (expRetraction S η (s • ξS) (s • ξη)).2) ξη t := by
      refine hasDerivAt_pi.mpr fun r ↦ ?_
      simpa only [expRetraction_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul] using
        ((hasDerivAt_id' t).mul_const (ξη r)).const_add (η r)
    exact hfst.prodMk hsnd
  · set A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := (S j)⁻¹ * ξS j
    set B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := ξS j * (S j)⁻¹
    have hSj_unit := (Matrix.isUnit_iff_isUnit_det (S j)).mp (hS j).isUnit
    have hSj_symm : (S j)ᵀ = S j := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using (hS j).1
    have hSinv_symm : ((S j)⁻¹)ᵀ = (S j)⁻¹ := (hS j).isHermitian.inv.eq
    have hAT : Aᵀ = B := by simp only [A, B, Matrix.transpose_mul, hSinv_symm, (hξS j).eq]
    have hBA : B * S j = S j * A := by
      calc B * S j = ξS j * ((S j)⁻¹ * S j) := by simp only [B, Matrix.mul_assoc]
        _ = ξS j := by rw [Matrix.nonsing_inv_mul (S j) hSj_unit, Matrix.mul_one]
        _ = (S j * (S j)⁻¹) * ξS j := by rw [Matrix.mul_nonsing_inv (S j) hSj_unit, Matrix.one_mul]
        _ = S j * A := by simp only [A, Matrix.mul_assoc]
    have hpow : ∀ n : ℕ, B ^ n * S j = S j * A ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        calc B ^ (n + 1) * S j = B ^ n * (B * S j) := by rw [pow_succ, Matrix.mul_assoc]
          _ = B ^ n * (S j * A) := by rw [hBA]
          _ = (B ^ n * S j) * A := by rw [Matrix.mul_assoc]
          _ = (S j * A ^ n) * A := by rw [ih]
          _ = S j * (A ^ n * A) := by rw [Matrix.mul_assoc]
          _ = S j * A ^ (n + 1) := by rw [← pow_succ]
    have hsB := NormedSpace.expSeries_summable (𝕂 := ℝ) (t • B)
    simp only [NormedSpace.expSeries_apply_eq] at hsB
    have hsA := NormedSpace.expSeries_summable (𝕂 := ℝ) (t • A)
    simp only [NormedSpace.expSeries_apply_eq] at hsA
    have hexp_symm_aux : B * (NormedSpace.exp (t • B) * S j) =
        S j * NormedSpace.exp (t • A) * A := by
      rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
      have hR := (hsB.hasSum.mul_right (S j)).mul_left B
      have hL := (hsA.hasSum.mul_left (S j)).mul_right A
      have hterm2 : ∀ n : ℕ, B * (((n.factorial : ℝ)⁻¹ • (t • B) ^ n) * S j) =
          S j * ((n.factorial : ℝ)⁻¹ • (t • A) ^ n) * A := by
        intro n
        have h1 : B * (B ^ n * S j) = S j * A ^ n * A := by
          calc B * (B ^ n * S j) = B ^ (n + 1) * S j := by rw [← Matrix.mul_assoc, ← pow_succ']
            _ = S j * A ^ (n + 1) := hpow (n + 1)
            _ = S j * A ^ n * A := by rw [pow_succ, Matrix.mul_assoc]
        simp only [smul_pow, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, h1]
      simp_rw [hterm2] at hR
      exact hR.unique hL
    have hexp_eval : (expRetraction S η (t • ξS) (t • ξη)).1 j * ((S j)⁻¹ * ξS j) =
        S j * NormedSpace.exp (t • A) * A := by
      simp only [expRetraction_def, Pi.smul_apply, Matrix.mul_smul, A]
    dsimp only
    rw [hexp_eval]
    change (S j * NormedSpace.exp (t • A) * A)ᵀ = S j * NormedSpace.exp (t • A) * A
    have htr_lhs : (S j * NormedSpace.exp (t • A) * A)ᵀ =
        Aᵀ * ((NormedSpace.exp (t • A))ᵀ * (S j)ᵀ) := by
      rw [Matrix.transpose_mul (S j * NormedSpace.exp (t • A)) A,
        Matrix.transpose_mul (S j) (NormedSpace.exp (t • A))]
    rw [htr_lhs, ← Matrix.exp_transpose, Matrix.transpose_smul, hAT, hSj_symm, hexp_symm_aux]

/-- Derivative at `t = 0` of the exponential retraction ray
`s ↦ expRetraction S η (s • ξS) (s • ξη)` equals `(ξS, ξη)`. -/
theorem hasDerivAt_expRetraction_ray_zero {d K : ℕ}
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ)
    {ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hξS : IsTangentVec ξS)
    (ξη : Fin (K - 1) → ℝ) :
    HasDerivAt (fun s : ℝ ↦ expRetraction S η (s • ξS) (s • ξη)) (ξS, ξη) 0 := by
  have h := (hasDerivAt_expRetraction_ray hS η hξS ξη 0).1
  have hderiv_eq : (fun j : Fin K ↦
      (expRetraction S η ((0 : ℝ) • ξS) ((0 : ℝ) • ξη)).1 j * ((S j)⁻¹ * ξS j)) = ξS := by
    funext j
    have hSj_unit := (Matrix.isUnit_iff_isUnit_det (S j)).mp (hS j).isUnit
    simp only [expRetraction_def, zero_smul, Pi.zero_apply, Matrix.mul_zero,
      NormedSpace.exp_zero, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv (S j) hSj_unit, Matrix.one_mul]
  rwa [hderiv_eq] at h

/-- First and second derivatives at `0` of
$s \mapsto -\hat{\mathcal{L}}_{\mathrm{pen}}(R_\theta(s \xi))$. -/
theorem exists_ray_deriv_and_second_deriv_at_zero {d K m : ℕ} (hK : 1 ≤ K)
    (ρ β ζ : ℝ) (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ)
    {ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hξS : IsTangentVec ξS)
    (ξη : Fin (K - 1) → ℝ) :
    ∃ φ' : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt
        (fun s : ℝ ↦ -penalizedLogLik ρ β ζ Ψ x
          (expRetraction S η (s • ξS) (s • ξη)).1
          (expRetraction S η (s • ξS) (s • ξη)).2) (φ' t) t) ∧
      (let g := riemGradPenalized ρ β ζ Ψ x S η
       φ' 0 = riemInner S (fun l ↦ -g.1 l) ξS (fun r ↦ -g.2 r) ξη) ∧
      (let h := riemHessPenalized β ζ Ψ x S η ξS ξη
       HasDerivAt φ' (riemInner S (fun l ↦ -h.1 l) ξS (fun r ↦ -h.2 r) ξη) 0) := by
  let G : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) →
      (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) :=
    fun p ↦ -riemGradPenalized ρ β ζ Ψ x p.1 p.2
  let φ' : ℝ → ℝ := fun t ↦
    (∑ j : Fin K,
      (NormedSpace.exp (-t • ((S j)⁻¹ * ξS j)) * (S j)⁻¹ *
        (G (expRetraction S η (t • ξS) (t • ξη))).1 j * (S j)⁻¹ * ξS j).trace) +
    ∑ r : Fin (K - 1), (G (expRetraction S η (t • ξS) (t • ξη))).2 r * ξη r
  refine ⟨φ', fun t ↦ ?_, ?_, ?_⟩
  · obtain ⟨hray_deriv, _⟩ := hasDerivAt_expRetraction_ray hS η hξS ξη t
    set γ := expRetraction S η (t • ξS) (t • ξη)
    have hγ_pd : IsReformulatedParam γ.1 :=
      posDef_expRetraction hS η (fun j ↦ (hξS j).smul t) (t • ξη)
    have hL_diff : DifferentiableAt ℝ
        (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          penalizedLogLik ρ β ζ Ψ x p.1 p.2) γ :=
      (contDiffAt_penalizedLogLik hK ρ β ζ Ψ x hγ_pd).differentiableAt (by decide)
    have hcomp := (hL_diff.hasFDerivAt.comp_hasDerivAt t hray_deriv).neg
    have hgrad := riemInner_riemGradPenalized_eq_fderiv hK ρ β ζ Ψ x hγ_pd γ.2
      (fun j ↦ γ.1 j * ((S j)⁻¹ * ξS j)) ξη
    have hval :
        -(fderiv ℝ (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
            penalizedLogLik ρ β ζ Ψ x p.1 p.2) γ
            (fun j ↦ γ.1 j * ((S j)⁻¹ * ξS j), ξη)) = φ' t := by
      change -(fderiv ℝ (fun p ↦ penalizedLogLik ρ β ζ Ψ x p.1 p.2) (γ.1, γ.2)
          (fun j ↦ γ.1 j * ((S j)⁻¹ * ξS j), ξη)) = φ' t
      rw [← hgrad]
      simp only [riemInner_def, spdInner_def, φ']
      rw [neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        set A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := (S j)⁻¹ * ξS j
        have hγj_unit := (Matrix.isUnit_iff_isUnit_det (γ.1 j)).mp (hγ_pd j).isUnit
        have hE_inv : (NormedSpace.exp (t • A))⁻¹ = NormedSpace.exp (-t • A) := by
          rw [← Matrix.exp_neg, neg_smul]
        have hγj_eq : γ.1 j = S j * NormedSpace.exp (t • A) := by
          simp [γ, expRetraction_def, A]
        have hγj_inv : (γ.1 j)⁻¹ = NormedSpace.exp (-t • A) * (S j)⁻¹ := by
          rw [hγj_eq, Matrix.mul_inv_rev, hE_inv]
        have hcancel : (γ.1 j)⁻¹ * ((γ.1 j) * A) = A := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul (γ.1 j) hγj_unit, Matrix.one_mul]
        have hG1 : (G γ).1 j = -(riemGradPenalized ρ β ζ Ψ x γ.1 γ.2).1 j := rfl
        rw [hG1]
        have hprod_eq : (γ.1 j)⁻¹ * (-(riemGradPenalized ρ β ζ Ψ x γ.1 γ.2).1 j) * (γ.1 j)⁻¹ *
            (γ.1 j * A) =
            NormedSpace.exp (-t • A) * (S j)⁻¹ *
              (-(riemGradPenalized ρ β ζ Ψ x γ.1 γ.2).1 j) * (S j)⁻¹ * ξS j := by
          calc (γ.1 j)⁻¹ * (-(riemGradPenalized ρ β ζ Ψ x γ.1 γ.2).1 j) * (γ.1 j)⁻¹ *
                (γ.1 j * A)
              = (γ.1 j)⁻¹ * (-(riemGradPenalized ρ β ζ Ψ x γ.1 γ.2).1 j) *
                  ((γ.1 j)⁻¹ * (γ.1 j * A)) := by simp only [Matrix.mul_assoc]
            _ = (γ.1 j)⁻¹ * (-(riemGradPenalized ρ β ζ Ψ x γ.1 γ.2).1 j) * A := by rw [hcancel]
            _ = NormedSpace.exp (-t • A) * (S j)⁻¹ *
                  (-(riemGradPenalized ρ β ζ Ψ x γ.1 γ.2).1 j) * A := by
                  rw [hγj_inv]
            _ = NormedSpace.exp (-t • A) * (S j)⁻¹ *
                  (-(riemGradPenalized ρ β ζ Ψ x γ.1 γ.2).1 j) * (S j)⁻¹ * ξS j := by
                  dsimp only [A]; simp only [Matrix.mul_assoc]
        have htr : -((γ.1 j)⁻¹ * (riemGradPenalized ρ β ζ Ψ x γ.1 γ.2).1 j * (γ.1 j)⁻¹ *
            (γ.1 j * A)).trace =
            ((γ.1 j)⁻¹ * (-(riemGradPenalized ρ β ζ Ψ x γ.1 γ.2).1 j) * (γ.1 j)⁻¹ *
              (γ.1 j * A)).trace := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg]
        rw [htr, hprod_eq]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hG2 : (G γ).2 r = -(riemGradPenalized ρ β ζ Ψ x γ.1 γ.2).2 r := rfl
        rw [hG2]; ring
    have hcomp' : HasDerivAt
        (fun s : ℝ ↦ -penalizedLogLik ρ β ζ Ψ x
          (expRetraction S η (s • ξS) (s • ξη)).1
          (expRetraction S η (s • ξS) (s • ξη)).2)
        (-(fderiv ℝ (fun p ↦ penalizedLogLik ρ β ζ Ψ x p.1 p.2) γ)
          (fun j ↦ γ.1 j * ((S j)⁻¹ * ξS j), ξη)) t := hcomp
    exact hcomp'.congr_deriv hval
  · have h0 : expRetraction S η ((0 : ℝ) • ξS) ((0 : ℝ) • ξη) = (S, η) := by
      simp [expRetraction_def]
    dsimp only [φ', G]
    rw [h0]
    simp only [neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul,
      riemInner_def, spdInner_def]
    rfl
  · have hgrad_diff : DifferentiableAt ℝ
        (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          riemGradPenalized ρ β ζ Ψ x p.1 p.2) (S, η) :=
      (contDiffAt_riemGradPenalized hK ρ β ζ Ψ x (θ := (S, η)) hS).differentiableAt (by decide)
    have hG_diff : DifferentiableAt ℝ G (S, η) := hgrad_diff.neg
    have hray0 := hasDerivAt_expRetraction_ray_zero hS η hξS ξη
    have h0 : expRetraction S η ((0 : ℝ) • ξS) ((0 : ℝ) • ξη) = (S, η) := by
      simp [expRetraction_def]
    have h0_zero : expRetraction S η 0 0 = (S, η) := by
      simp [expRetraction_def]
    have hG_ray : HasDerivAt
        (fun s : ℝ ↦ G (expRetraction S η (s • ξS) (s • ξη))) (fderiv ℝ G (S, η) (ξS, ξη)) 0 := by
      have hG0 : HasFDerivAt G (fderiv ℝ G (S, η))
          ((fun s : ℝ ↦ expRetraction S η (s • ξS) (s • ξη)) 0) := by
        change HasFDerivAt G (fderiv ℝ G (S, η)) (expRetraction S η ((0 : ℝ) • ξS) ((0 : ℝ) • ξη))
        rw [h0]; exact hG_diff.hasFDerivAt
      have hG_comp : HasDerivAt
          (G ∘ fun s : ℝ ↦ expRetraction S η (s • ξS) (s • ξη))
          (fderiv ℝ G (S, η) (ξS, ξη)) 0 :=
        hG0.comp_hasDerivAt 0 hray0
      exact hG_comp
    let π₁ := ContinuousLinearMap.fst ℝ
      (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (Fin (K - 1) → ℝ)
    let π₂ := ContinuousLinearMap.snd ℝ
      (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (Fin (K - 1) → ℝ)
    have hG_ray1 : HasDerivAt
        (fun s : ℝ ↦ (G (expRetraction S η (s • ξS) (s • ξη))).1)
        ((fderiv ℝ G (S, η) (ξS, ξη)).1) 0 :=
      π₁.hasFDerivAt.comp_hasDerivAt 0 hG_ray
    have hG_ray2 : HasDerivAt
        (fun s : ℝ ↦ (G (expRetraction S η (s • ξS) (s • ξη))).2)
        ((fderiv ℝ G (S, η) (ξS, ξη)).2) 0 :=
      π₂.hasFDerivAt.comp_hasDerivAt 0 hG_ray
    let htr_clm := (Matrix.traceLinearMap (Fin (d + 1)) ℝ ℝ).toContinuousLinearMap
    have htr_eq : (Matrix.trace : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ → ℝ) = htr_clm := rfl
    have hpsi_deriv : HasDerivAt φ'
        ((∑ j : Fin K,
            ((-((S j)⁻¹ * ξS j)) * (S j)⁻¹ * (G (S, η)).1 j * (S j)⁻¹ * ξS j +
              (S j)⁻¹ * (fderiv ℝ G (S, η) (ξS, ξη)).1 j * (S j)⁻¹ * ξS j).trace) +
          ∑ r : Fin (K - 1), (fderiv ℝ G (S, η) (ξS, ξη)).2 r * ξη r) 0 := by
      refine HasDerivAt.add ?_ ?_
      · refine HasDerivAt.fun_sum fun j _ ↦ ?_
        set A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := (S j)⁻¹ * ξS j
        have hE_neg : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (-t • A)) (-A) 0 := by
          have h := hasDerivAt_exp_smul_matrix (-A) 0
          have heq : (fun t : ℝ ↦ NormedSpace.exp (-t • A)) =
              fun t : ℝ ↦ NormedSpace.exp (t • (-A)) := by
            funext t; simp only [neg_smul, smul_neg]
          rw [heq]
          simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] at h
          exact h
        have hGj : HasDerivAt
            (fun t : ℝ ↦ (G (expRetraction S η (t • ξS) (t • ξη))).1 j)
            ((fderiv ℝ G (S, η) (ξS, ξη)).1 j) 0 :=
          (hasDerivAt_pi.mp hG_ray1) j
        have hprod0 : HasDerivAt
            (fun t : ℝ ↦ (NormedSpace.exp (-t • A) * (S j)⁻¹) *
              (G (expRetraction S η (t • ξS) (t • ξη))).1 j)
            ((-A) * (S j)⁻¹ * (G (S, η)).1 j +
              (S j)⁻¹ * (fderiv ℝ G (S, η) (ξS, ξη)).1 j) 0 := by
          exact ((hE_neg.mul_const (S j)⁻¹).mul hGj).congr_deriv (by
            simp only [neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul,
              h0_zero])
        have hprod1 : HasDerivAt
            (fun t : ℝ ↦ NormedSpace.exp (-t • A) * (S j)⁻¹ *
              (G (expRetraction S η (t • ξS) (t • ξη))).1 j * (S j)⁻¹ * ξS j)
            ((-A) * (S j)⁻¹ * (G (S, η)).1 j * (S j)⁻¹ * ξS j +
              (S j)⁻¹ * (fderiv ℝ G (S, η) (ξS, ξη)).1 j * (S j)⁻¹ * ξS j) 0 := by
          exact ((hprod0.mul_const (S j)⁻¹).mul_const (ξS j)).congr_deriv (by
            simp only [Matrix.add_mul])
        rw [htr_eq]
        exact htr_clm.hasFDerivAt.comp_hasDerivAt 0 hprod1
      · refine HasDerivAt.fun_sum fun r _ ↦ ?_
        have hGr : HasDerivAt
            (fun t : ℝ ↦ (G (expRetraction S η (t • ξS) (t • ξη))).2 r)
            ((fderiv ℝ G (S, η) (ξS, ξη)).2 r) 0 :=
          (hasDerivAt_pi.mp hG_ray2) r
        exact hGr.mul_const (ξη r)
    have hlc := riemHessPenalized_eq_leviCivita hK ρ β ζ Ψ x hS η ξS ξη
    have hneg_deriv : HasFDerivAt G
        (-fderiv ℝ (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          riemGradPenalized ρ β ζ Ψ x p.1 p.2) (S, η)) (S, η) :=
      hgrad_diff.hasFDerivAt.neg
    have hG_fderiv_eq := hneg_deriv.fderiv
    have hDG_apply : fderiv ℝ G (S, η) (ξS, ξη) =
        -(fderiv ℝ (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          riemGradPenalized ρ β ζ Ψ x p.1 p.2) (S, η) (ξS, ξη)) := by
      rw [hG_fderiv_eq]; exact neg_apply _ _
    have hproj1 : ∀ l : Fin K,
        fderiv ℝ (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          (riemGradPenalized ρ β ζ Ψ x p.1 p.2).1 l) (S, η) (ξS, ξη) =
        (fderiv ℝ (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          riemGradPenalized ρ β ζ Ψ x p.1 p.2) (S, η) (ξS, ξη)).1 l := by
      intro l
      let πl := ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin K ↦ Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) l
      have hc := (πl.comp π₁).hasFDerivAt.comp (S, η) hgrad_diff.hasFDerivAt
      exact DFunLike.congr_fun hc.fderiv (ξS, ξη)
    have hproj2 : ∀ r : Fin (K - 1),
        fderiv ℝ (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          (riemGradPenalized ρ β ζ Ψ x p.1 p.2).2 r) (S, η) (ξS, ξη) =
        (fderiv ℝ (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          riemGradPenalized ρ β ζ Ψ x p.1 p.2) (S, η) (ξS, ξη)).2 r := by
      intro r
      let πr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (K - 1) ↦ ℝ) r
      have hc := (πr.comp π₂).hasFDerivAt.comp (S, η) hgrad_diff.hasFDerivAt
      exact DFunLike.congr_fun hc.fderiv (ξS, ξη)
    have hid_eq :
        ((∑ j : Fin K,
            ((-((S j)⁻¹ * ξS j)) * (S j)⁻¹ * (G (S, η)).1 j * (S j)⁻¹ * ξS j +
              (S j)⁻¹ * (fderiv ℝ G (S, η) (ξS, ξη)).1 j * (S j)⁻¹ * ξS j).trace) +
          ∑ r : Fin (K - 1), (fderiv ℝ G (S, η) (ξS, ξη)).2 r * ξη r) =
        riemInner S (fun l ↦ -(riemHessPenalized β ζ Ψ x S η ξS ξη).1 l) ξS
          (fun r ↦ -(riemHessPenalized β ζ Ψ x S η ξS ξη).2 r) ξη := by
      simp only [riemInner_def, spdInner_def]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := hlc.1 j
        have hG_orig : (G (S, η)).1 j = -(riemGradPenalized ρ β ζ Ψ x S η).1 j := rfl
        have hDG_orig : (fderiv ℝ G (S, η) (ξS, ξη)).1 j =
            -(fderiv ℝ (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
              riemGradPenalized ρ β ζ Ψ x p.1 p.2) (S, η) (ξS, ξη)).1 j := by
          rw [hDG_apply]; rfl
        have htr_cyc :
            ((-((S j)⁻¹ * ξS j)) * (S j)⁻¹ * (G (S, η)).1 j * (S j)⁻¹ * ξS j).trace =
            ((S j)⁻¹ * (ξS j * (S j)⁻¹ * (riemGradPenalized ρ β ζ Ψ x S η).1 j) *
              (S j)⁻¹ * ξS j).trace := by
          rw [hG_orig]
          simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
        have htr_comm :
            ((S j)⁻¹ * ((riemGradPenalized ρ β ζ Ψ x S η).1 j * (S j)⁻¹ * ξS j) *
              (S j)⁻¹ * ξS j).trace =
            ((S j)⁻¹ * (ξS j * (S j)⁻¹ * (riemGradPenalized ρ β ζ Ψ x S η).1 j) *
              (S j)⁻¹ * ξS j).trace := by
          calc ((S j)⁻¹ * ((riemGradPenalized ρ β ζ Ψ x S η).1 j * (S j)⁻¹ * ξS j) *
                (S j)⁻¹ * ξS j).trace
              = (((S j)⁻¹ * (riemGradPenalized ρ β ζ Ψ x S η).1 j * (S j)⁻¹ * ξS j) *
                  ((S j)⁻¹ * ξS j)).trace := by simp only [Matrix.mul_assoc]
            _ = (((S j)⁻¹ * ξS j) *
                  ((S j)⁻¹ * (riemGradPenalized ρ β ζ Ψ x S η).1 j * (S j)⁻¹ * ξS j)).trace :=
                  Matrix.trace_mul_comm _ _
            _ = ((S j)⁻¹ * (ξS j * (S j)⁻¹ * (riemGradPenalized ρ β ζ Ψ x S η).1 j) *
                  (S j)⁻¹ * ξS j).trace := by simp only [Matrix.mul_assoc]
        rw [Matrix.trace_add, htr_cyc, hj, hDG_orig, ← hproj1 j]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
          Matrix.trace_neg, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
          smul_eq_mul, htr_comm]
        ring
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hr := hlc.2 r
        have hDG_orig : (fderiv ℝ G (S, η) (ξS, ξη)).2 r =
            -(fderiv ℝ (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
              riemGradPenalized ρ β ζ Ψ x p.1 p.2) (S, η) (ξS, ξη)).2 r := by
          rw [hDG_apply]; rfl
        rw [hr, hDG_orig, ← hproj2 r]
    rwa [hid_eq] at hpsi_deriv

end RetractionTaylorHelpers

/-! ### Finite-Dimensional Symmetric Tangent Bundle Model and Taylor Bounds -/

section RetractionTaylorBounds

private structure TangentPt (d K : ℕ) where
  val : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)
  htan : IsTangentVec val.1

@[ext]
private lemma TangentPt.ext {d K : ℕ} {u v : TangentPt d K} (h : u.val = v.val) : u = v := by
  cases u; cases v; cases h; rfl

@[instance_reducible]
private def instAddCommGroupTangentPt (d K : ℕ) : AddCommGroup (TangentPt d K) where
  add u v := ⟨u.val + v.val, fun j ↦ (u.htan j).add (v.htan j)⟩
  zero := ⟨0, fun _ ↦ Matrix.isSymm_zero⟩
  neg u := ⟨-u.val, fun j ↦ (u.htan j).neg⟩
  sub u v := ⟨u.val - v.val, fun j ↦ (u.htan j).sub (v.htan j)⟩
  nsmul n u := ⟨n • u.val, fun j ↦ by
    ext a b
    simp only [Matrix.transpose_apply, Prod.smul_fst, Pi.smul_apply, Matrix.smul_apply]
    exact congrArg (n • ·) (congrFun (congrFun (u.htan j).eq b) a).symm⟩
  zsmul z u := ⟨z • u.val, fun j ↦ by
    ext a b
    simp only [Matrix.transpose_apply, Prod.smul_fst, Pi.smul_apply, Matrix.smul_apply]
    exact congrArg (z • ·) (congrFun (congrFun (u.htan j).eq b) a).symm⟩
  add_assoc _ _ _ := TangentPt.ext (add_assoc _ _ _)
  zero_add _ := TangentPt.ext (zero_add _)
  add_zero _ := TangentPt.ext (add_zero _)
  neg_add_cancel _ := TangentPt.ext (neg_add_cancel _)
  add_comm _ _ := TangentPt.ext (add_comm _ _)
  sub_eq_add_neg _ _ := TangentPt.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := TangentPt.ext (zero_nsmul _)
  nsmul_succ _ _ := TangentPt.ext (succ_nsmul _ _)
  zsmul_zero' _ := TangentPt.ext (zero_zsmul _)
  zsmul_succ' _ _ := TangentPt.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := TangentPt.ext (SubNegMonoid.zsmul_neg' _ _)

attribute [local instance] instAddCommGroupTangentPt

private def tangentPtToAmbHom (d K : ℕ) :
    TangentPt d K →+ ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) where
  toFun := TangentPt.val
  map_zero' := rfl
  map_add' _ _ := rfl

@[instance_reducible]
private noncomputable def instNormedAddCommGroupTangentPt (d K : ℕ) :
    NormedAddCommGroup (TangentPt d K) :=
  NormedAddCommGroup.induced (TangentPt d K)
    ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ))
    (tangentPtToAmbHom d K) (fun _ _ h ↦ TangentPt.ext h)

attribute [local instance] instNormedAddCommGroupTangentPt

@[instance_reducible]
private noncomputable def instNormedSpaceTangentPt (d K : ℕ) :
    NormedSpace ℝ (TangentPt d K) where
  smul c u := ⟨c • u.val, fun j ↦ (u.htan j).smul c⟩
  one_smul _ := TangentPt.ext (one_smul _ _)
  mul_smul _ _ _ := TangentPt.ext (mul_smul _ _ _)
  smul_zero _ := TangentPt.ext (smul_zero _)
  smul_add _ _ _ := TangentPt.ext (smul_add _ _ _)
  add_smul _ _ _ := TangentPt.ext (add_smul _ _ _)
  zero_smul _ := TangentPt.ext (zero_smul _ _)
  norm_smul_le c u := norm_smul_le c u.val

attribute [local instance] instNormedSpaceTangentPt

@[local instance]
private lemma instFiniteDimensionalTangentPt (d K : ℕ) :
    FiniteDimensional ℝ (TangentPt d K) := by
  let f : TangentPt d K →ₗ[ℝ]
      ((Fin K → Fin (d + 1) → Fin (d + 1) → ℝ) × (Fin (K - 1) → ℝ)) :=
    { toFun := fun u ↦ (fun j a b ↦ u.val.1 j a b, u.val.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine Module.Finite.of_injective f fun u v h ↦ ?_
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  ext j a b
  · exact congrFun (congrFun (congrFun h1 j) a) b
  · exact congrFun h2 j

private lemma tangentPt_zero_val (d K : ℕ) : (0 : TangentPt d K).val = 0 := rfl

private lemma tangentPt_sub_val {d K : ℕ} (u v : TangentPt d K) :
    (u - v).val = u.val - v.val := rfl

private noncomputable def tangentPtEmb (d K : ℕ) :
    TangentPt d K →L[ℝ]
      ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) :=
  ({ toFun := TangentPt.val
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } :
    TangentPt d K →ₗ[ℝ]
      ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ))).mkContinuous 1
    (fun u ↦ by rw [one_mul]; rfl)

private lemma tangentPt_ball_pd {d K : ℕ} {C_l B_S B_η : ℝ} (hCl_pos : 0 < C_l)
    (θ₀ : rtrIterateRegion d K C_l B_S B_η)
    {q : TangentPt d K × TangentPt d K}
    (hq : q ∈ Metric.ball (⟨θ₀.1, θ₀.2.1⟩, (0 : TangentPt d K)) (C_l / (2 * ((d + 1 : ℕ) : ℝ)))) :
    IsReformulatedParam q.1.val.1 := by
  intro j
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨q.1.htan j, fun v hv ↦ ?_⟩
  simp only [star_trivial]
  rw [Metric.mem_ball, dist_eq_norm] at hq
  set r_open : ℝ := C_l / (2 * ((d + 1 : ℕ) : ℝ))
  have hdiff_le : ‖q.1.val.1 j - θ₀.1.1 j‖ ≤ r_open := by
    have h1 : ‖q.1.val.1 j - θ₀.1.1 j‖ ≤
        ‖q.1 - (⟨θ₀.1, θ₀.2.1⟩ : TangentPt d K)‖ :=
      le_trans (norm_le_pi_norm (q.1.val.1 - θ₀.1.1) j) (le_max_left _ _)
    exact le_trans h1 (le_trans (le_max_left _ _) hq.le)
  have hquad0 : C_l * (v ⬝ᵥ v) ≤ v ⬝ᵥ (θ₀.1.1 j *ᵥ v) := θ₀.2.2.1 j v
  have hquad_diff : |v ⬝ᵥ ((q.1.val.1 j - θ₀.1.1 j) *ᵥ v)| ≤
      ((d + 1 : ℕ) : ℝ) * ‖q.1.val.1 j - θ₀.1.1 j‖ * (v ⬝ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec]
    calc |∑ a : Fin (d + 1), v a * ∑ b : Fin (d + 1), (q.1.val.1 j - θ₀.1.1 j) a b * v b|
        ≤ ∑ a : Fin (d + 1), |v a * ∑ b : Fin (d + 1), (q.1.val.1 j - θ₀.1.1 j) a b * v b| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
            ‖q.1.val.1 j - θ₀.1.1 j‖ * ((1 / 2 : ℝ) * (v a ^ 2 + v b ^ 2)) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [abs_mul]
          refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (abs_nonneg _)) ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun b _ ↦ ?_
          have hent : |(q.1.val.1 j - θ₀.1.1 j) a b| ≤ ‖q.1.val.1 j - θ₀.1.1 j‖ := by
            have hrow : ((q.1.val.1 j - θ₀.1.1 j) *ᵥ Pi.single b (1 : ℝ)) a =
                (q.1.val.1 j - θ₀.1.1 j) a b := by simp [Matrix.mulVec]
            rw [← hrow]
            have h1 : |((q.1.val.1 j - θ₀.1.1 j) *ᵥ Pi.single b (1 : ℝ)) a| ≤
                ‖(q.1.val.1 j - θ₀.1.1 j) *ᵥ Pi.single b (1 : ℝ)‖ := by
              simpa [Real.norm_eq_abs] using
                norm_le_pi_norm ((q.1.val.1 j - θ₀.1.1 j) *ᵥ Pi.single b (1 : ℝ)) a
            have h2 := Matrix.linfty_opNorm_mulVec (q.1.val.1 j - θ₀.1.1 j) (Pi.single b (1 : ℝ))
            rw [Pi.norm_single, norm_one, mul_one] at h2
            linarith
          have hvab : |v a| * |v b| ≤ (1 / 2 : ℝ) * (v a ^ 2 + v b ^ 2) := by
            nlinarith [sq_nonneg (|v a| - |v b|), sq_abs (v a), sq_abs (v b)]
          rw [abs_mul]
          calc |v a| * (|(q.1.val.1 j - θ₀.1.1 j) a b| * |v b|)
              = |(q.1.val.1 j - θ₀.1.1 j) a b| * (|v a| * |v b|) := by ring
            _ ≤ ‖q.1.val.1 j - θ₀.1.1 j‖ * ((1 / 2 : ℝ) * (v a ^ 2 + v b ^ 2)) :=
                mul_le_mul hent hvab (by positivity) (norm_nonneg _)
      _ = ((d + 1 : ℕ) : ℝ) * ‖q.1.val.1 j - θ₀.1.1 j‖ * ∑ a : Fin (d + 1), v a * v a := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← sq]
          ring
  have hvv_pos : 0 < v ⬝ᵥ v := by
    simp only [dotProduct]
    refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _) ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  have hd1 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hmul_le : ((d + 1 : ℕ) : ℝ) * ‖q.1.val.1 j - θ₀.1.1 j‖ ≤ C_l / 2 := by
    calc ((d + 1 : ℕ) : ℝ) * ‖q.1.val.1 j - θ₀.1.1 j‖
        ≤ ((d + 1 : ℕ) : ℝ) * r_open := mul_le_mul_of_nonneg_left hdiff_le hd1.le
      _ = C_l / 2 := by dsimp only [r_open]; field_simp [hd1.ne']
  have hdiff_v : v ⬝ᵥ (q.1.val.1 j *ᵥ v) - v ⬝ᵥ (θ₀.1.1 j *ᵥ v) =
      v ⬝ᵥ ((q.1.val.1 j - θ₀.1.1 j) *ᵥ v) := by
    simp only [Matrix.sub_mulVec, dotProduct_sub]
  have habs_v1 := (abs_le.mp hquad_diff).1
  nlinarith [mul_pos (half_pos hCl_pos) hvv_pos]

/-- Uniform third-order Taylor remainder bound for $f \circ R_\theta$ on a compact iterate region
`rtrIterateRegion d K C_l B_S B_η`. -/
theorem local_c3_retraction_taylor {d K m : ℕ} (hK : 1 ≤ K)
    (ρ β ζ : ℝ) (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {C_l B_S B_η : ℝ} (hCl_pos : 0 < C_l) :
    ∃ (r_loc L₃ : ℝ), 0 < r_loc ∧ 0 < L₃ ∧
      ∀ θ ∈ rtrIterateRegion d K C_l B_S B_η,
        ∀ (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ξη : Fin (K - 1) → ℝ),
          IsTangentVec ξS → riemNorm θ.1 ξS ξη < r_loc →
          let g := riemGradPenalized ρ β ζ Ψ x θ.1 θ.2
          let h := riemHessPenalized β ζ Ψ x θ.1 θ.2 ξS ξη
          let fCur := -penalizedLogLik ρ β ζ Ψ x θ.1 θ.2
          let ms := rtrQuadModel fCur θ.1 (fun l ↦ -g.1 l) (fun l ↦ -h.1 l) ξS
            (fun r ↦ -g.2 r) (fun r ↦ -h.2 r) ξη
          let nextCand := expRetraction θ.1 θ.2 ξS ξη
          let fNext := -penalizedLogLik ρ β ζ Ψ x nextCand.1 nextCand.2
          |fNext - ms| ≤ L₃ * riemNorm θ.1 ξS ξη ^ 3 := by
  have : NeZero K := ⟨by omega⟩
  let Ω := (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)
  let K₀ := rtrIterateRegion d K C_l B_S B_η
  rcases K₀.eq_empty_or_nonempty with hK₀_empty | hK₀_ne
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun θ hθ ↦ ?_⟩
    change θ ∈ K₀ at hθ; rw [hK₀_empty] at hθ; cases hθ
  have hK₀_compact : IsCompact K₀ := isCompact_rtrIterateRegion d K C_l B_S B_η
  obtain ⟨c_n, _C_n, hcn_pos, _hCn_pos, hnorm_equiv⟩ :=
    norm_equiv_on_rtrIterateRegion (d := d) (K := K) (B_S := B_S) (B_η := B_η) hK hCl_pos
  let Φ_T : TangentPt d K × TangentPt d K → ℝ :=
    fun q ↦ -penalizedLogLik ρ β ζ Ψ x
      (expRetraction q.1.val.1 q.1.val.2 q.2.val.1 q.2.val.2).1
      (expRetraction q.1.val.1 q.1.val.2 q.2.val.1 q.2.val.2).2
  let emb : TangentPt d K × TangentPt d K →L[ℝ] Ω × Ω :=
    (tangentPtEmb d K).prodMap (tangentPtEmb d K)
  have hΦT_cd : ∀ q : TangentPt d K × TangentPt d K,
      IsReformulatedParam q.1.val.1 → ContDiffAt ℝ 3 Φ_T q := by
    intro q hq
    have hpd_ret := posDef_expRetraction hq q.1.val.2 q.2.htan q.2.val.2
    have hL_cd : ContDiffAt ℝ 3
        (fun p : Ω ↦ penalizedLogLik ρ β ζ Ψ x p.1 p.2)
        (expRetraction q.1.val.1 q.1.val.2 q.2.val.1 q.2.val.2) :=
      contDiffAt_penalizedLogLik hK ρ β ζ Ψ x hpd_ret
    have hret_cd : ContDiffAt ℝ 3
        (fun w : TangentPt d K × TangentPt d K ↦
          expRetraction w.1.val.1 w.1.val.2 w.2.val.1 w.2.val.2) q :=
      (contDiffAt_expRetraction (q := emb q) hq).comp q emb.contDiff.contDiffAt
    exact (hL_cd.comp q hret_cd).neg
  set r_open : ℝ := C_l / (2 * ((d + 1 : ℕ) : ℝ))
  have hropen_pos : 0 < r_open := div_pos hCl_pos (by positivity)
  have hDΦT_cd : ∀ θ₀ : K₀,
      ContDiffAt ℝ 2 (fderiv ℝ Φ_T) (⟨θ₀.1, θ₀.2.1⟩, (0 : TangentPt d K)) := by
    intro θ₀
    have hcd_on : ContDiffOn ℝ 3 Φ_T
        (Metric.ball (⟨θ₀.1, θ₀.2.1⟩, (0 : TangentPt d K)) r_open) :=
      fun q hq ↦ (hΦT_cd q (tangentPt_ball_pd hCl_pos θ₀ hq)).contDiffWithinAt
    have hfderiv_on : ContDiffOn ℝ 2 (fderiv ℝ Φ_T)
        (Metric.ball (⟨θ₀.1, θ₀.2.1⟩, (0 : TangentPt d K)) r_open) := by
      refine (hcd_on.fderivWithin Metric.isOpen_ball.uniqueDiffOn
        (by decide : (2 : WithTop ℕ∞) + 1 ≤ 3)).congr ?_
      intro q hq; exact (fderivWithin_of_isOpen Metric.isOpen_ball hq).symm
    exact hfderiv_on.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hropen_pos))
  choose r3Fn M3Fn hr3Pos hM3Nonneg hLip3 using fun θ₀ : K₀ ↦ local_c2_lipschitz (hDΦT_cd θ₀)
  let rBall : K₀ → ℝ := fun θ₀ ↦ min (r3Fn θ₀ / 2) (r_open / 2)
  have hrBall_pos : ∀ θ₀ : K₀, 0 < rBall θ₀ :=
    fun θ₀ ↦ lt_min (half_pos (hr3Pos θ₀)) (half_pos hropen_pos)
  obtain ⟨sFin, hsFin⟩ := hK₀_compact.elim_finite_subcover
    (fun θ₀ : K₀ ↦ Metric.ball θ₀.1 (rBall θ₀)) (fun _ ↦ Metric.isOpen_ball)
    (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hrBall_pos ⟨z, hz⟩)⟩)
  have hsFin_ne : sFin.Nonempty := by
    obtain ⟨θ₀, hθ₀⟩ := hK₀_ne
    have hmem := hsFin hθ₀
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨θi, hθi, _⟩ := hmem
    exact ⟨θi, hθi⟩
  let r_min : ℝ := min (sFin.inf' hsFin_ne rBall) 1
  have hr_min_pos : 0 < r_min :=
    lt_min ((Finset.lt_inf'_iff _).mpr fun θ₀ _ ↦ hrBall_pos θ₀) zero_lt_one
  let M3_max : ℝ := sFin.sup' hsFin_ne M3Fn
  have hM3_nonneg : 0 ≤ M3_max := le_trans (hM3Nonneg hsFin_ne.choose)
    (Finset.le_sup' M3Fn hsFin_ne.choose_spec)
  set L₃ : ℝ := M3_max / c_n ^ 3 + 1
  have hL₃_pos : 0 < L₃ := by positivity
  set r_loc : ℝ := c_n * r_min
  have hrloc_pos : 0 < r_loc := mul_pos hcn_pos hr_min_pos
  refine ⟨r_loc, L₃, hrloc_pos, hL₃_pos, fun θ hθ ξS ξη hξS hnorm_lt ↦ ?_⟩
  have hθ_pd : IsReformulatedParam θ.1 := isReformulatedParam_of_mem_rtrIterateRegion hCl_pos hθ
  have hξ_norm_lt : ‖(ξS, ξη)‖ < r_min := by
    have h1 := (hnorm_equiv θ hθ ξS ξη hξS).1
    have h2 : c_n * ‖(ξS, ξη)‖ < c_n * r_min := lt_of_le_of_lt h1 hnorm_lt
    exact (mul_lt_mul_iff_of_pos_left hcn_pos).mp h2
  have hcov_θ := hsFin hθ
  rw [Set.mem_iUnion₂] at hcov_θ
  obtain ⟨θi, hθi_mem, hθ_in_ball⟩ := hcov_θ
  have hr_le : r_min ≤ rBall θi := le_trans (min_le_left _ _) (Finset.inf'_le _ hθi_mem)
  have hM3_le : M3Fn θi ≤ M3_max := Finset.le_sup' M3Fn hθi_mem
  have hθ_dist : ‖θ - θi.1‖ < rBall θi := by
    rw [← dist_eq_norm]; exact Metric.mem_ball.mp hθ_in_ball
  let θ_T : TangentPt d K := ⟨θ, hθ.1⟩
  let θi_T : TangentPt d K := ⟨θi.1, θi.2.1⟩
  let ξ_T : TangentPt d K := ⟨(ξS, ξη), hξS⟩
  have ht_ball3 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (θ_T, t • ξ_T) ∈ Metric.ball (θi_T, (0 : TangentPt d K)) (r3Fn θi) := by
    intro t ht
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : (θ_T, t • ξ_T) - (θi_T, (0 : TangentPt d K)) = (θ_T - θi_T, t • ξ_T) := by
      ext <;> simp
    rw [hsub, Prod.norm_def, max_lt_iff]
    refine ⟨lt_of_lt_of_le hθ_dist (le_trans (min_le_left _ _) (half_le_self (hr3Pos θi).le)), ?_⟩
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    change t * ‖(ξS, ξη)‖ < r3Fn θi
    have h1 : t * ‖(ξS, ξη)‖ ≤ 1 * ‖(ξS, ξη)‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
    have hr3 := hr3Pos θi
    have hr_le3 : r_min ≤ r3Fn θi / 2 := le_trans hr_le (min_le_left _ _)
    linarith only [h1, hξ_norm_lt, hr_le3, hr3]
  have ht_ball_open : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (θ_T, t • ξ_T) ∈ Metric.ball (θi_T, (0 : TangentPt d K)) r_open := by
    intro t ht
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : (θ_T, t • ξ_T) - (θi_T, (0 : TangentPt d K)) = (θ_T - θi_T, t • ξ_T) := by
      ext <;> simp
    rw [hsub, Prod.norm_def, max_lt_iff]
    refine ⟨lt_of_lt_of_le hθ_dist (le_trans (min_le_right _ _) (half_le_self hropen_pos.le)), ?_⟩
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    change t * ‖(ξS, ξη)‖ < r_open
    have h1 : t * ‖(ξS, ξη)‖ ≤ 1 * ‖(ξS, ξη)‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
    have hr_leo : r_min ≤ r_open / 2 := le_trans hr_le (min_le_right _ _)
    linarith only [h1, hξ_norm_lt, hr_leo, hropen_pos]
  have h0_ball3 := ht_ball3 0 (Set.left_mem_Icc.mpr zero_le_one)
  simp only [zero_smul] at h0_ball3
  let φ : ℝ → ℝ := fun t ↦ Φ_T (θ_T, t • ξ_T)
  let φ₁ : ℝ → ℝ := fun t ↦ fderiv ℝ Φ_T (θ_T, t • ξ_T) ((0 : TangentPt d K), ξ_T)
  let φ₂ : ℝ → ℝ := fun t ↦
    fderiv ℝ (fderiv ℝ Φ_T) (θ_T, t • ξ_T) ((0 : TangentPt d K), ξ_T) ((0 : TangentPt d K), ξ_T)
  have hline_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ (θ_T, s • ξ_T)) ((0 : TangentPt d K), ξ_T) t := by
    intro t
    have h2 : HasDerivAt (fun s : ℝ ↦ s • ξ_T) ξ_T t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const ξ_T
    exact (hasDerivAt_const t θ_T).prodMk h2
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ₁ t) t := by
    intro t
    have hcd := hΦT_cd (θ_T, t • ξ_T) hθ_pd
    have hcomp : HasDerivAt (Φ_T ∘ fun s : ℝ ↦ (θ_T, s • ξ_T)) (φ₁ t) t :=
      (hcd.differentiableAt (by decide : (3 : WithTop ℕ∞) ≠ 0)).hasFDerivAt.comp_hasDerivAt
        t (hline_deriv t)
    exact hcomp
  have hφ₁_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ₁ (φ₂ t) t := by
    intro t ht
    have hcd_on : ContDiffOn ℝ 3 Φ_T (Metric.ball (θi_T, (0 : TangentPt d K)) r_open) :=
      fun q hq ↦ (hΦT_cd q (tangentPt_ball_pd hCl_pos θi hq)).contDiffWithinAt
    have hfderiv_on : ContDiffOn ℝ 2 (fderiv ℝ Φ_T)
        (Metric.ball (θi_T, (0 : TangentPt d K)) r_open) := by
      refine (hcd_on.fderivWithin Metric.isOpen_ball.uniqueDiffOn (by decide)).congr ?_
      intro q hq; exact (fderivWithin_of_isOpen Metric.isOpen_ball hq).symm
    have hdiff_at : DifferentiableAt ℝ (fderiv ℝ Φ_T) (θ_T, t • ξ_T) :=
      (hfderiv_on.differentiableOn (by decide)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (ht_ball_open t ht))
    have hcomp : HasDerivAt ((fderiv ℝ Φ_T) ∘ fun s : ℝ ↦ (θ_T, s • ξ_T))
        (fderiv ℝ (fderiv ℝ Φ_T) (θ_T, t • ξ_T) ((0 : TangentPt d K), ξ_T)) t :=
      hdiff_at.hasFDerivAt.comp_hasDerivAt t (hline_deriv t)
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : TangentPt d K), ξ_T)).hasFDerivAt.comp_hasDerivAt
      t hcomp
  have hφ₂_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ₂ t - φ₂ 0| ≤ M3_max * ‖(ξS, ξη)‖ ^ 3 := by
    intro t ht
    have hlip := hLip3 θi (θ_T, (0 : TangentPt d K)) h0_ball3 (θ_T, t • ξ_T) (ht_ball3 t ht)
    have hsub : (θ_T, t • ξ_T) - (θ_T, (0 : TangentPt d K)) = ((0 : TangentPt d K), t • ξ_T) := by
      ext <;> simp
    have hnorm_sub : ‖(θ_T, t • ξ_T) - (θ_T, (0 : TangentPt d K))‖ ≤ ‖(ξS, ξη)‖ := by
      rw [hsub, Prod.norm_def]
      dsimp only
      rw [norm_zero, max_eq_right (norm_nonneg _), norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg (ξS, ξη)) ht.2
    have hnorm_0ξ : ‖((0 : TangentPt d K), ξ_T)‖ = ‖(ξS, ξη)‖ := by
      rw [Prod.norm_def]
      dsimp only
      rw [norm_zero, max_eq_right (norm_nonneg ξ_T)]; rfl
    have hop1 := ContinuousLinearMap.le_opNorm
      ((fderiv ℝ (fderiv ℝ Φ_T) (θ_T, t • ξ_T) -
        fderiv ℝ (fderiv ℝ Φ_T) (θ_T, (0 : TangentPt d K))) ((0 : TangentPt d K), ξ_T))
      ((0 : TangentPt d K), ξ_T)
    have hop2 := ContinuousLinearMap.le_opNorm
      (fderiv ℝ (fderiv ℝ Φ_T) (θ_T, t • ξ_T) -
        fderiv ℝ (fderiv ℝ Φ_T) (θ_T, (0 : TangentPt d K))) ((0 : TangentPt d K), ξ_T)
    rw [hnorm_0ξ] at hop1 hop2
    have hM_mul : M3Fn θi * ‖(θ_T, t • ξ_T) - (θ_T, (0 : TangentPt d K))‖ ≤
        M3_max * ‖(ξS, ξη)‖ :=
      mul_le_mul hM3_le hnorm_sub (norm_nonneg _) hM3_nonneg
    dsimp only [φ₂]
    simp only [zero_smul]
    rw [← Real.norm_eq_abs, ← sub_apply, ← sub_apply]
    calc ‖(fderiv ℝ (fderiv ℝ Φ_T) (θ_T, t • ξ_T) -
            fderiv ℝ (fderiv ℝ Φ_T) (θ_T, (0 : TangentPt d K)))
          ((0 : TangentPt d K), ξ_T) ((0 : TangentPt d K), ξ_T)‖
        ≤ ‖(fderiv ℝ (fderiv ℝ Φ_T) (θ_T, t • ξ_T) -
              fderiv ℝ (fderiv ℝ Φ_T) (θ_T, (0 : TangentPt d K)))
            ((0 : TangentPt d K), ξ_T)‖ * ‖(ξS, ξη)‖ := hop1
      _ ≤ (‖fderiv ℝ (fderiv ℝ Φ_T) (θ_T, t • ξ_T) -
              fderiv ℝ (fderiv ℝ Φ_T) (θ_T, (0 : TangentPt d K))‖ *
            ‖(ξS, ξη)‖) * ‖(ξS, ξη)‖ :=
          mul_le_mul_of_nonneg_right hop2 (norm_nonneg _)
      _ ≤ (M3_max * ‖(ξS, ξη)‖ * ‖(ξS, ξη)‖) * ‖(ξS, ξη)‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_trans hlip hM_mul) (norm_nonneg _)) (norm_nonneg _)
      _ = M3_max * ‖(ξS, ξη)‖ ^ 3 := by ring
  obtain ⟨φ', hφ'_all, hφ'_0, hφ''_0⟩ :=
    exists_ray_deriv_and_second_deriv_at_zero hK ρ β ζ Ψ x hθ_pd θ.2 hξS ξη
  have hφ1_eq : φ₁ = φ' := funext fun t ↦ (hφ_deriv t).unique (hφ'_all t)
  have hφ0 : φ 0 = -penalizedLogLik ρ β ζ Ψ x θ.1 θ.2 := by
    simp [φ, Φ_T, θ_T, expRetraction_def, tangentPt_zero_val]
  have hφ₁_0 : φ₁ 0 =
      riemInner θ.1 (fun l ↦ -(riemGradPenalized ρ β ζ Ψ x θ.1 θ.2).1 l) ξS
        (fun r ↦ -(riemGradPenalized ρ β ζ Ψ x θ.1 θ.2).2 r) ξη := by
    rw [hφ1_eq]; exact hφ'_0
  have hφ₂_0 : φ₂ 0 =
      riemInner θ.1 (fun l ↦ -(riemHessPenalized β ζ Ψ x θ.1 θ.2 ξS ξη).1 l) ξS
        (fun r ↦ -(riemHessPenalized β ζ Ψ x θ.1 θ.2 ξS ξη).2 r) ξη := by
    have h1 := hφ₁_deriv 0 (Set.left_mem_Icc.mpr zero_le_one)
    rw [hφ1_eq] at h1
    exact h1.unique hφ''_0
  let h₂ : ℝ → ℝ := fun t ↦ φ₁ t - φ₁ 0 - t * φ₂ 0
  have hh₂_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |h₂ t| ≤ M3_max * ‖(ξS, ξη)‖ ^ 3 := by
    intro t ht
    have hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h₂ (φ₂ s - φ₂ 0) s := by
      intro s hs
      convert ((hφ₁_deriv s hs).sub (hasDerivAt_const s (φ₁ 0))).sub
        (by simpa only [one_mul] using (hasDerivAt_id' s).mul_const (φ₂ 0)) using 1
      ring
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hd s hs).hasDerivWithinAt) hφ₂_bound (Set.left_mem_Icc.mpr zero_le_one) ht
    simp only [h₂, zero_mul, sub_self, sub_zero, Real.norm_eq_abs] at hmvt
    calc |φ₁ t - φ₁ 0 - t * φ₂ 0|
        ≤ M3_max * ‖(ξS, ξη)‖ ^ 3 * |t| := hmvt
      _ ≤ M3_max * ‖(ξS, ξη)‖ ^ 3 * 1 :=
          mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg ht.1]; exact ht.2) (by positivity)
      _ = M3_max * ‖(ξS, ξη)‖ ^ 3 := mul_one _
  let h₁ : ℝ → ℝ := fun t ↦ φ t - φ 0 - t * φ₁ 0 - (1 / 2 : ℝ) * t ^ 2 * φ₂ 0
  have hh₁_bound : |h₁ 1| ≤ M3_max * ‖(ξS, ξη)‖ ^ 3 := by
    have hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h₁ (h₂ s) s := by
      intro s _
      have hsq : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2 * φ₂ 0) (s * φ₂ 0) s := by
        have h2 := ((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).mul_const (φ₂ 0)
        convert h2 using 1; ring
      have htot := (((hφ_deriv s).sub (hasDerivAt_const s (φ 0))).sub
        (by simpa only [one_mul] using (hasDerivAt_id' s).mul_const (φ₁ 0))).sub hsq
      convert htot using 1; dsimp only [h₂]; ring
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hd s hs).hasDerivWithinAt) hh₂_bound
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    simpa only [h₁, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_self, sub_zero, Real.norm_eq_abs, abs_one, mul_one] using hmvt
  have h1_eq : h₁ 1 =
      -penalizedLogLik ρ β ζ Ψ x (expRetraction θ.1 θ.2 ξS ξη).1
        (expRetraction θ.1 θ.2 ξS ξη).2 -
      rtrQuadModel (-penalizedLogLik ρ β ζ Ψ x θ.1 θ.2) θ.1
        (fun l ↦ -(riemGradPenalized ρ β ζ Ψ x θ.1 θ.2).1 l)
        (fun l ↦ -(riemHessPenalized β ζ Ψ x θ.1 θ.2 ξS ξη).1 l) ξS
        (fun r ↦ -(riemGradPenalized ρ β ζ Ψ x θ.1 θ.2).2 r)
        (fun r ↦ -(riemHessPenalized β ζ Ψ x θ.1 θ.2 ξS ξη).2 r) ξη := by
    simp only [rtrQuadModel_def]
    dsimp only [h₁]
    have hφ1 : φ 1 = -penalizedLogLik ρ β ζ Ψ x (expRetraction θ.1 θ.2 ξS ξη).1
        (expRetraction θ.1 θ.2 ξS ξη).2 := by simp [φ, Φ_T, θ_T, ξ_T]
    rw [hφ1, hφ0, hφ₁_0, hφ₂_0]
    ring
  dsimp only
  rw [← h1_eq]
  have hcn_cube : c_n ^ 3 * ‖(ξS, ξη)‖ ^ 3 ≤ riemNorm θ.1 ξS ξη ^ 3 := by
    have h1 := (hnorm_equiv θ hθ ξS ξη hξS).1
    calc c_n ^ 3 * ‖(ξS, ξη)‖ ^ 3 = (c_n * ‖(ξS, ξη)‖) ^ 3 := by ring
      _ ≤ riemNorm θ.1 ξS ξη ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
  have hcn_ne : c_n ^ 3 ≠ 0 := (pow_pos hcn_pos 3).ne'
  have hnorm_cube_nn : 0 ≤ riemNorm θ.1 ξS ξη ^ 3 :=
    pow_nonneg (by rw [riemNorm_def]; exact Real.sqrt_nonneg _) 3
  dsimp only [L₃]
  calc |h₁ 1| ≤ M3_max * ‖(ξS, ξη)‖ ^ 3 := hh₁_bound
    _ = (M3_max / c_n ^ 3) * (c_n ^ 3 * ‖(ξS, ξη)‖ ^ 3) := by field_simp [hcn_ne]
    _ ≤ (M3_max / c_n ^ 3) * riemNorm θ.1 ξS ξη ^ 3 :=
        mul_le_mul_of_nonneg_left hcn_cube (div_nonneg hM3_nonneg (pow_nonneg hcn_pos.le 3))
    _ ≤ (M3_max / c_n ^ 3 + 1) * riemNorm θ.1 ξS ξη ^ 3 := by linarith only [hnorm_cube_nn]

/-- Uniform second-order ambient Taylor bound for `G ∘ expRetraction` on a compact iterate region
`rtrIterateRegion d K C_l B_S B_η`, where `G θ = -riemGradPenalized ρ β ζ Ψ x θ.1 θ.2`. -/
theorem local_grad_expRetraction_quad_bound {d K m : ℕ} (hK : 1 ≤ K)
    (ρ β ζ : ℝ) (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {C_l B_S B_η : ℝ} (hCl_pos : 0 < C_l) :
    ∃ (r_loc M_G : ℝ), 0 < r_loc ∧ 0 ≤ M_G ∧
      ∀ θ ∈ rtrIterateRegion d K C_l B_S B_η,
        ∀ (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ξη : Fin (K - 1) → ℝ),
          IsTangentVec ξS → riemNorm θ.1 ξS ξη < r_loc →
          let G := fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
            -riemGradPenalized ρ β ζ Ψ x p.1 p.2
          let γ := expRetraction θ.1 θ.2 ξS ξη
          ‖G γ - (G θ + fderiv ℝ G θ (ξS, ξη))‖ ≤ M_G * ‖(ξS, ξη)‖ ^ 2 := by
  have : NeZero K := ⟨by omega⟩
  let Ω := (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)
  let K₀ := rtrIterateRegion d K C_l B_S B_η
  rcases K₀.eq_empty_or_nonempty with hK₀_empty | hK₀_ne
  · refine ⟨1, 0, zero_lt_one, le_rfl, fun θ hθ ↦ ?_⟩
    change θ ∈ K₀ at hθ; rw [hK₀_empty] at hθ; cases hθ
  have hK₀_compact : IsCompact K₀ := isCompact_rtrIterateRegion d K C_l B_S B_η
  obtain ⟨c_n, _C_n, hcn_pos, _hCn_pos, hnorm_equiv⟩ :=
    norm_equiv_on_rtrIterateRegion (d := d) (K := K) (B_S := B_S) (B_η := B_η) hK hCl_pos
  let G : Ω → Ω := fun p ↦ -riemGradPenalized ρ β ζ Ψ x p.1 p.2
  let G_T : TangentPt d K × TangentPt d K → Ω :=
    fun q ↦ -riemGradPenalized ρ β ζ Ψ x
      (expRetraction q.1.val.1 q.1.val.2 q.2.val.1 q.2.val.2).1
      (expRetraction q.1.val.1 q.1.val.2 q.2.val.1 q.2.val.2).2
  let emb : TangentPt d K × TangentPt d K →L[ℝ] Ω × Ω :=
    (tangentPtEmb d K).prodMap (tangentPtEmb d K)
  have hGT_cd : ∀ q : TangentPt d K × TangentPt d K,
      IsReformulatedParam q.1.val.1 → ContDiffAt ℝ 2 G_T q := by
    intro q hq
    have hpd_ret := posDef_expRetraction hq q.1.val.2 q.2.htan q.2.val.2
    have hg_cd : ContDiffAt ℝ 2
        (fun p : Ω ↦ riemGradPenalized ρ β ζ Ψ x p.1 p.2)
        (expRetraction q.1.val.1 q.1.val.2 q.2.val.1 q.2.val.2) :=
      contDiffAt_riemGradPenalized hK ρ β ζ Ψ x hpd_ret
    have hret_cd : ContDiffAt ℝ 2
        (fun w : TangentPt d K × TangentPt d K ↦
          expRetraction w.1.val.1 w.1.val.2 w.2.val.1 w.2.val.2) q :=
      ((contDiffAt_expRetraction (q := emb q) hq).comp q emb.contDiff.contDiffAt).of_le
        (by decide : (2 : WithTop ℕ∞) ≤ 3)
    exact (hg_cd.comp q hret_cd).neg
  choose rGFn MGFn hrGPos hMGNonneg hLipG using fun θ₀ : K₀ ↦
    local_c2_lipschitz (hGT_cd (⟨θ₀.1, θ₀.2.1⟩, (0 : TangentPt d K))
      (isReformulatedParam_of_mem_rtrIterateRegion hCl_pos θ₀.2))
  let rBall : K₀ → ℝ := fun θ₀ ↦ rGFn θ₀ / 2
  have hrBall_pos : ∀ θ₀ : K₀, 0 < rBall θ₀ := fun θ₀ ↦ half_pos (hrGPos θ₀)
  obtain ⟨sFin, hsFin⟩ := hK₀_compact.elim_finite_subcover
    (fun θ₀ : K₀ ↦ Metric.ball θ₀.1 (rBall θ₀)) (fun _ ↦ Metric.isOpen_ball)
    (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hrBall_pos ⟨z, hz⟩)⟩)
  have hsFin_ne : sFin.Nonempty := by
    obtain ⟨θ₀, hθ₀⟩ := hK₀_ne
    have hmem := hsFin hθ₀
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨θi, hθi, _⟩ := hmem
    exact ⟨θi, hθi⟩
  let r_min : ℝ := min (sFin.inf' hsFin_ne rBall) 1
  have hr_min_pos : 0 < r_min :=
    lt_min ((Finset.lt_inf'_iff _).mpr fun θ₀ _ ↦ hrBall_pos θ₀) zero_lt_one
  let MG_max : ℝ := sFin.sup' hsFin_ne MGFn
  have hMG_nonneg : 0 ≤ MG_max := le_trans (hMGNonneg hsFin_ne.choose)
    (Finset.le_sup' MGFn hsFin_ne.choose_spec)
  refine ⟨c_n * r_min, MG_max, mul_pos hcn_pos hr_min_pos, hMG_nonneg, ?_⟩
  intro θ hθ ξS ξη hξS hnorm_lt
  have hθ_pd : IsReformulatedParam θ.1 := isReformulatedParam_of_mem_rtrIterateRegion hCl_pos hθ
  have hξ_norm_lt : ‖(ξS, ξη)‖ < r_min := by
    have h1 := (hnorm_equiv θ hθ ξS ξη hξS).1
    exact (mul_lt_mul_iff_of_pos_left hcn_pos).mp (lt_of_le_of_lt h1 hnorm_lt)
  have hcov_θ := hsFin hθ
  rw [Set.mem_iUnion₂] at hcov_θ
  obtain ⟨θi, hθi_mem, hθ_in_ball⟩ := hcov_θ
  have hr_le : r_min ≤ rGFn θi / 2 := le_trans (min_le_left _ _) (Finset.inf'_le _ hθi_mem)
  have hMG_le : MGFn θi ≤ MG_max := Finset.le_sup' MGFn hθi_mem
  have hθ_dist : ‖θ - θi.1‖ < rBall θi := by
    rw [← dist_eq_norm]; exact Metric.mem_ball.mp hθ_in_ball
  let θ_T : TangentPt d K := ⟨θ, hθ.1⟩
  let θi_T : TangentPt d K := ⟨θi.1, θi.2.1⟩
  let ξ_T : TangentPt d K := ⟨(ξS, ξη), hξS⟩
  have ht_ballG : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (θ_T, t • ξ_T) ∈ Metric.ball (θi_T, (0 : TangentPt d K)) (rGFn θi) := by
    intro t ht
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : (θ_T, t • ξ_T) - (θi_T, (0 : TangentPt d K)) = (θ_T - θi_T, t • ξ_T) := by
      ext <;> simp
    rw [hsub, Prod.norm_def, max_lt_iff]
    refine ⟨lt_of_lt_of_le hθ_dist (half_le_self (hrGPos θi).le), ?_⟩
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    change t * ‖(ξS, ξη)‖ < rGFn θi
    have h1 : t * ‖(ξS, ξη)‖ ≤ 1 * ‖(ξS, ξη)‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
    have hrG := hrGPos θi
    linarith only [h1, hξ_norm_lt, hr_le, hrG]
  have h0_ballG := ht_ballG 0 (Set.left_mem_Icc.mpr zero_le_one)
  simp only [zero_smul] at h0_ballG
  have hline_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ (θ_T, s • ξ_T)) ((0 : TangentPt d K), ξ_T) t := by
    intro t
    have h2 : HasDerivAt (fun s : ℝ ↦ s • ξ_T) ξ_T t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const ξ_T
    exact (hasDerivAt_const t θ_T).prodMk h2
  have hG0_deriv : fderiv ℝ G_T (θ_T, (0 : TangentPt d K)) ((0 : TangentPt d K), ξ_T) =
      fderiv ℝ G θ (ξS, ξη) := by
    have hG_fderiv : HasFDerivAt G (fderiv ℝ G θ) θ :=
      ((contDiffAt_riemGradPenalized hK ρ β ζ Ψ x hθ_pd).neg.differentiableAt
        (by decide)).hasFDerivAt
    have hray0 := hasDerivAt_expRetraction_ray_zero hθ_pd θ.2 hξS ξη
    have h0 : expRetraction θ.1 θ.2 ((0 : ℝ) • ξS) ((0 : ℝ) • ξη) = θ := by
      simp [expRetraction_def]
    have h1 : HasDerivAt (fun s : ℝ ↦ G_T (θ_T, s • ξ_T)) (fderiv ℝ G θ (ξS, ξη)) 0 := by
      have hG0 : HasFDerivAt G (fderiv ℝ G θ)
          ((fun s : ℝ ↦ expRetraction θ.1 θ.2 (s • ξS) (s • ξη)) 0) := by
        change HasFDerivAt G (fderiv ℝ G θ) (expRetraction θ.1 θ.2 ((0 : ℝ) • ξS) ((0 : ℝ) • ξη))
        rw [h0]; exact hG_fderiv
      have hG_comp : HasDerivAt
          (G ∘ fun s : ℝ ↦ expRetraction θ.1 θ.2 (s • ξS) (s • ξη))
          (fderiv ℝ G θ (ξS, ξη)) 0 :=
        hG0.comp_hasDerivAt 0 hray0
      exact hG_comp
    have h2 : HasDerivAt (fun s : ℝ ↦ G_T (θ_T, s • ξ_T))
        (fderiv ℝ G_T (θ_T, (0 : TangentPt d K)) ((0 : TangentPt d K), ξ_T)) 0 := by
      have hcd := hGT_cd (θ_T, (0 : TangentPt d K)) hθ_pd
      have h0' : (θ_T, (0 : ℝ) • ξ_T) = (θ_T, (0 : TangentPt d K)) := by simp
      have hd := (hcd.differentiableAt (by decide)).hasFDerivAt
      nth_rw 2 [← h0'] at hd
      exact hd.comp_hasDerivAt 0 (hline_deriv 0)
    exact h2.unique h1
  let ψG : ℝ → Ω := fun t ↦ G_T (θ_T, t • ξ_T) - t • fderiv ℝ G θ (ξS, ξη)
  have hψG_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt ψG
        (fderiv ℝ G_T (θ_T, t • ξ_T) ((0 : TangentPt d K), ξ_T) -
          fderiv ℝ G θ (ξS, ξη)) t := by
    intro t _
    have hcd := hGT_cd (θ_T, t • ξ_T) hθ_pd
    have hcomp : HasDerivAt
        (G_T ∘ fun s : ℝ ↦ (θ_T, s • ξ_T))
        (fderiv ℝ G_T (θ_T, t • ξ_T) ((0 : TangentPt d K), ξ_T)) t :=
      (hcd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (hline_deriv t)
    exact hcomp.sub
      (by simpa only [one_smul] using (hasDerivAt_id' t).smul_const (fderiv ℝ G θ (ξS, ξη)))
  have hψG_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ G_T (θ_T, t • ξ_T) ((0 : TangentPt d K), ξ_T) - fderiv ℝ G θ (ξS, ξη)‖ ≤
        MG_max * ‖(ξS, ξη)‖ ^ 2 := by
    intro t ht
    rw [← hG0_deriv, ← sub_apply]
    have hop := ContinuousLinearMap.le_opNorm
      (fderiv ℝ G_T (θ_T, t • ξ_T) - fderiv ℝ G_T (θ_T, (0 : TangentPt d K)))
      ((0 : TangentPt d K), ξ_T)
    have hlip := hLipG θi (θ_T, (0 : TangentPt d K)) h0_ballG (θ_T, t • ξ_T) (ht_ballG t ht)
    have hsub : (θ_T, t • ξ_T) - (θ_T, (0 : TangentPt d K)) = ((0 : TangentPt d K), t • ξ_T) := by
      ext <;> simp
    have hnorm_sub : ‖(θ_T, t • ξ_T) - (θ_T, (0 : TangentPt d K))‖ ≤ ‖(ξS, ξη)‖ := by
      rw [hsub, Prod.norm_def]
      dsimp only
      rw [norm_zero, max_eq_right (norm_nonneg _), norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg (ξS, ξη)) ht.2
    have hnorm_0ξ : ‖((0 : TangentPt d K), ξ_T)‖ = ‖(ξS, ξη)‖ := by
      rw [Prod.norm_def]
      dsimp only
      rw [norm_zero, max_eq_right (norm_nonneg ξ_T)]; rfl
    rw [hnorm_0ξ] at hop
    have hM_mul : MGFn θi * ‖(θ_T, t • ξ_T) - (θ_T, (0 : TangentPt d K))‖ ≤
        MG_max * ‖(ξS, ξη)‖ :=
      mul_le_mul hMG_le hnorm_sub (norm_nonneg _) hMG_nonneg
    exact le_trans hop
      (le_trans (mul_le_mul_of_nonneg_right (le_trans hlip hM_mul) (norm_nonneg _))
        (by ring_nf; exact le_rfl))
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hψG_deriv t ht).hasDerivWithinAt) hψG_bound
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simp only [ψG, one_smul, zero_smul, sub_zero, Real.norm_eq_abs, abs_one, mul_one] at hmvt
  have hGT1 : G_T (θ_T, ξ_T) = G (expRetraction θ.1 θ.2 ξS ξη) := rfl
  have hGT0 : G_T (θ_T, (0 : TangentPt d K)) = G θ := by
    simp [G_T, G, θ_T, expRetraction_def, tangentPt_zero_val]
  rw [hGT1, hGT0] at hmvt
  change ‖G (expRetraction θ.1 θ.2 ξS ξη) - (G θ + fderiv ℝ G θ (ξS, ξη))‖ ≤
    MG_max * ‖(ξS, ξη)‖ ^ 2
  have heq : G (expRetraction θ.1 θ.2 ξS ξη) - (G θ + fderiv ℝ G θ (ξS, ξη)) =
      G (expRetraction θ.1 θ.2 ξS ξη) - fderiv ℝ G θ (ξS, ξη) - G θ := by abel
  rw [heq]
  exact hmvt

end RetractionTaylorBounds

end Papers.arxiv_2104_14957
