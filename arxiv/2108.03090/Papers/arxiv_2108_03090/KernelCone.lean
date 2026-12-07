module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wiebke Bartolomaeus, Youness Boutaib,
   Sandra Nestler, Holger Rauhut, "Path classification by stochastic linear recurrent neural
   networks", arXiv:2108.03090 (v2), https://arxiv.org/abs/2108.03090, DOI:
   https://doi.org/10.1186/s13662-022-03686-9. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_03090.Signature
public import Papers.arxiv_2108_03090.MarginBounds
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Signature Kernel Hilbert Space, Cone Reformulation, Loss Gradients, and Boundary Analysis

Formalization of the signature kernel Hilbert space `ℍ`, cone ERM equivalence
(`Theorem 4.2`, Section 4.3), per-sample loss gradients (`Section 5`), verified
boundary counterexamples, and an intended-domain 2D stochastic RNN witness for Bartolomaeus,
Boutaib, Nestler, and Rauhut, *Path classification by stochastic linear recurrent neural networks*
(`arXiv:2108.03090v2`).

## Main declarations

* `Papers.arxiv_2108_03090.SignatureKernelFiber`, `SignatureKernelHilbert`,
  `signatureFeatureMap`, `paramFeatureMap`, `inner_paramFeatureMap_signatureFeatureMap`,
  `inner_signatureFeatureMap` (signature Hilbert space `ℍ` and feature maps).
* `Papers.arxiv_2108_03090.SignatureKernelCone`, `SignatureKernelExactCone`,
  `empiricalRisk_kernelCone_le_paramSet`, `empiricalRisk_exactKernelCone_eq_paramSet`,
  `empiricalRisk_kernelCone_eq_paramSet_of_scalar` (`Theorem 4.2`).
* `Papers.arxiv_2108_03090.singleLoss`, `hasDerivAt_singleLoss_b`,
  `hasFDerivAt_singleLoss_omega`, `hasDerivAt_singleLoss_omega_entry`,
  `rnnMeanCLM`, `hasFDerivAt_singleLoss_u`, `hasDerivAt_singleLoss_u_entry` (Section 5 gradients).
* `Papers.arxiv_2108_03090.counterexample_scale_u_b_boundary`,
  `counterexample_kernel_cone_unnormalized`,
  `counterexample_kernel_cone_normalized_strict` (verified boundary counterexamples).
* `Papers.arxiv_2108_03090.exists_nondegenerate_rnn_learning_witness` (intended-domain
  non-vacuity witness on `piGluedWienerProcess (Fin 2)` and `piGluedWienerMeasure (Fin 2)`).

## Source correspondence

* `arXiv:2108.03090`
  `Path-classification-by-stochastic-linear-recurrent-neural-networks.tex`
  (`arXiv:2108.03090v2`), Sections 4.2, 4.3 (`Theorem 4.2`), and 5.

## Formalization notes

* Section 4.2 (asymptotic scaling limit as `α → +∞`): if any sample point has zero signed
  margin `v_i (⟨ν_{x_i, u}, ω⟩ + b) = 0`, its expected loss stays `Φ(0) = 1/2` for all `α > 0`,
  so even when `min_i v_i (⟨ν_{x_i, u}, ω⟩ + b) ≥ 0` and `max_i v_i (⟨ν_{x_i, u}, ω⟩ + b) > 0`,
  the empirical risk converges to `k / (2m)` where `k` is the count of zero-margin sample
  points (`counterexample_scale_u_b_boundary` on `Fin 2` with limit `1/4 ≠ 0`).
* Section 4.3 (`Theorem 4.2`): in the unnormalized ERM formulation (`ω ≠ 0`, `|b| ≤ Θ`
  without `‖ω‖₂ = 1`), sending `ω → 0` makes `|β| = |b| / √(ωᵀ A ω)` unbounded, so the infimum
  over `(u, ω, b)` with `ω ≠ 0` and `|b| ≤ Θ` is `0`, strictly below the positive minimum over
  `C_{A, Λ, Θ}` (`counterexample_kernel_cone_unnormalized`). Under normalization `‖ω‖₂ = 1` as
  in `rnnParamSet n r Θ Λ`, `‖α‖₂ ≤ 1 / √(λ_min(A))` holds so `inf_{C_{A, Λ, Θ}} ≤ inf_{P_{Θ, Λ}}`
  (`empiricalRisk_kernelCone_le_paramSet`), and strict inequality `<` can occur for non-scalar `A`
  (`counterexample_kernel_cone_normalized_strict`), while exact equality holds when replacing
  `|β| ≤ Θ / √(λ_min(A))` by `|β| ≤ Θ ‖α‖₂` (`empiricalRisk_exactKernelCone_eq_paramSet`) or
  when `A` is scalar (`empiricalRisk_kernelCone_eq_paramSet_of_scalar`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix RealInnerProductSpace BigOperators

namespace Papers.arxiv_2108_03090

/-! ### 1. Signature Kernel Hilbert Space `ℍ` & Cone Reformulation (`Theorem 4.2`) -/

section KernelCone

/-- Coordinate fiber of the signature Hilbert space `ℍ = ℝ ⊕ ℓ²(ℕ; ℝ^r)` (`Section 4.3`). -/
@[reducible]
def SignatureKernelFiber (r : ℕ) : ℕ → Type
  | 0 => ℝ
  | _ + 1 => EuclideanSpace ℝ (Fin r)

/-- Normed additive commutative group instance on each coordinate fiber of
`SignatureKernelFiber r`. -/
@[reducible]
instance instNormedAddCommGroupSignatureKernelFiber (r : ℕ) :
    ∀ k : ℕ, NormedAddCommGroup (SignatureKernelFiber r k)
  | 0 => inferInstance
  | _ + 1 => inferInstance

/-- Inner-product space instance on each coordinate fiber of `SignatureKernelFiber r`. -/
@[reducible]
instance instInnerProductSpaceSignatureKernelFiber (r : ℕ) :
    ∀ k : ℕ, InnerProductSpace ℝ (SignatureKernelFiber r k)
  | 0 => inferInstance
  | _ + 1 => inferInstance

/-- Signature kernel Hilbert space `ℍ = ℝ ⊕ ℓ²(ℕ; ℝ^r)` (`lp (SignatureKernelFiber r) 2`),
isometrically identified with `{(a, (b_k)_{k ≥ 0}) : ∑ k! ‖b_k‖₂² < ∞}` via `b_k ↦ √(k!) b_k`. -/
abbrev SignatureKernelHilbert (r : ℕ) := lp (SignatureKernelFiber r) 2

/-- Path feature map `Φ(x) = (1, (√(k!) Ŝ(x)_k)_{k ≥ 0}) ∈ ℍ` for `x : C([0, T], ℝ^r)`. -/
def signatureFeatureMap {r : ℕ} (T : ℝ)
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) : SignatureKernelHilbert r :=
  ⟨fun k : ℕ ↦ match k with
    | 0 => (1 : ℝ)
    | m + 1 => Real.sqrt (m.factorial : ℝ) • partialSignature T x m,
    by
      refine (memℓp_gen_iff (by norm_num)).mpr ?_
      have hsumm : Summable (fun m : ℕ ↦
          ‖Real.sqrt (m.factorial : ℝ) • partialSignature T x m‖ ^ (2 : ℝ)) := by
        by_cases hT : 0 ≤ T
        · let I_x : ℝ := ∫ s in (0 : ℝ)..T, ‖pathExtend x s‖
          have hmaj : Summable (fun m : ℕ ↦
              I_x ^ 2 * ((T ^ 2) ^ m / (m.factorial : ℝ))) :=
            (Real.summable_pow_div_factorial (T ^ 2)).mul_left (I_x ^ 2)
          refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hmaj
          have hm := norm_partialSignature_le hT x m
          have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
          rw [Real.rpow_two, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
            Real.sq_sqrt hfac_pos.le]
          calc (m.factorial : ℝ) * ‖partialSignature T x m‖ ^ 2
              ≤ (m.factorial : ℝ) * ((T ^ m / (m.factorial : ℝ)) * I_x) ^ 2 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hm 2) hfac_pos.le
            _ = I_x ^ 2 * ((T ^ 2) ^ m / (m.factorial : ℝ)) := by
                have hfac_ne : (m.factorial : ℝ) ≠ 0 := hfac_pos.ne'
                rw [mul_pow, div_pow, ← pow_mul, mul_comm m 2, pow_mul]
                field_simp
        · have hzero : ∀ m : ℕ,
              ‖Real.sqrt (m.factorial : ℝ) • partialSignature T x m‖ ^ (2 : ℝ) = 0 := fun m ↦ by
            have hp0 : partialSignature T x m = 0 := by
              ext j
              simp only [partialSignature_apply, PiLp.zero_apply]
              have hz : (fun s ↦ ((T - s) ^ m / (m.factorial : ℝ)) *
                  (pathExtend x s).ofLp j) = fun _ ↦ (0 : ℝ) := by
                ext s
                have hs : s ∉ Set.Icc (0 : ℝ) T := fun h ↦ hT (h.1.trans h.2)
                simp [pathExtend_of_notMem x hs]
              rw [hz, intervalIntegral.integral_zero]
            simp [hp0]
          simp [hzero, summable_zero]
      exact (summable_nat_add_iff 1).mp hsumm⟩

private lemma spectralNorm_pow_le_kc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Matrix.spectralNorm (A ^ k) ≤ Matrix.spectralNorm A ^ k := by
  by_cases hk : k = 0
  · subst hk; rw [pow_zero, pow_zero, Matrix.spectralNorm_eq_l2OpNorm]
    open scoped Matrix.Norms.L2Operator in
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v := by
      ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin]
    change ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v‖ ≤ 1 * ‖v‖
    rw [h1, one_mul]
  · open scoped Matrix.Norms.L2Operator in
    rw [Matrix.spectralNorm_eq_l2OpNorm, Matrix.spectralNorm_eq_l2OpNorm]
    exact norm_pow_le' A (Nat.pos_of_ne_zero hk)

/-- Parameter feature map `Ψ(u, α, β) = (β, (uᵀ ((W - I)ᵀ)^k α / √(k!))_{k ≥ 0}) ∈ ℍ`
(`Theorem 4.2`). -/
def paramFeatureMap {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (u : Matrix (Fin n) (Fin r) ℝ) (α : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    SignatureKernelHilbert r :=
  ⟨fun k : ℕ ↦ match k with
    | 0 => β
    | m + 1 => (Real.sqrt (m.factorial : ℝ))⁻¹ •
        WithLp.toLp 2 (uᵀ *ᵥ (((W - 1)ᵀ) ^ m *ᵥ α.ofLp)),
    by
      refine (memℓp_gen_iff (by norm_num)).mpr ?_
      have hsumm : Summable (fun m : ℕ ↦
          ‖(Real.sqrt (m.factorial : ℝ))⁻¹ •
            WithLp.toLp 2 (uᵀ *ᵥ (((W - 1)ᵀ) ^ m *ᵥ α.ofLp))‖ ^ (2 : ℝ)) := by
        let M_w : ℝ := Matrix.spectralNorm ((W - 1)ᵀ)
        let M_u : ℝ := Matrix.spectralNorm (uᵀ)
        have hmaj : Summable (fun m : ℕ ↦
            (M_u * ‖α‖) ^ 2 * ((M_w ^ 2) ^ m / (m.factorial : ℝ))) :=
          (Real.summable_pow_div_factorial (M_w ^ 2)).mul_left _
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hmaj
        have h1 : ‖WithLp.toLp 2 (uᵀ *ᵥ (((W - 1)ᵀ) ^ m *ᵥ α.ofLp))‖ ≤
            M_u * (M_w ^ m * ‖α‖) :=
          (Matrix.norm_toEuclideanLin_le_spectralNorm (uᵀ)
            (WithLp.toLp 2 (((W - 1)ᵀ) ^ m *ᵥ α.ofLp))).trans
            (mul_le_mul_of_nonneg_left ((Matrix.norm_toEuclideanLin_le_spectralNorm
              ((W - 1)ᵀ ^ m) α).trans
              (mul_le_mul_of_nonneg_right (spectralNorm_pow_le_kc ((W - 1)ᵀ) m)
                (norm_nonneg α))) (Matrix.spectralNorm_nonneg _))
        have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
        rw [Real.rpow_two, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
          mul_pow, inv_pow, Real.sq_sqrt hfac_pos.le]
        calc (m.factorial : ℝ)⁻¹ * ‖WithLp.toLp 2 (uᵀ *ᵥ (((W - 1)ᵀ) ^ m *ᵥ α.ofLp))‖ ^ 2
            ≤ (m.factorial : ℝ)⁻¹ * (M_u * (M_w ^ m * ‖α‖)) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2)
                (inv_nonneg.mpr hfac_pos.le)
          _ = (M_u * ‖α‖) ^ 2 * ((M_w ^ 2) ^ m / (m.factorial : ℝ)) := by
              rw [mul_pow, mul_pow, ← pow_mul, mul_comm m 2, pow_mul, div_eq_mul_inv]; ring
      exact (summable_nat_add_iff 1).mp hsumm⟩

/-- Exact inner-product decoupling identity in `ℍ` (`Theorem 4.2`):
`⟨Ψ(W, u, α, β), Φ(T, x)⟩_ℍ = ⟨α, ν_{x, u}⟩_{ℝ^n} + β`. -/
theorem inner_paramFeatureMap_signatureFeatureMap {n r : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (u : Matrix (Fin n) (Fin r) ℝ)
    {T : ℝ} (hT : 0 ≤ T) (α : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) :
    ⟪paramFeatureMap W u α β, signatureFeatureMap T x⟫ = ⟪α, rnnMean W u T x⟫ + β := by
  rw [lp.inner_eq_tsum]
  have hsumm_inner := lp.summable_inner (𝕜 := ℝ)
    (paramFeatureMap W u α β) (signatureFeatureMap T x)
  rw [hsumm_inner.tsum_eq_zero_add]
  have h0 : ⟪paramFeatureMap W u α β 0, signatureFeatureMap T x 0⟫ = β := by
    change inner ℝ β (1 : ℝ) = β
    simp
  have hterm (m : ℕ) :
      ⟪paramFeatureMap W u α β (m + 1), signatureFeatureMap T x (m + 1)⟫ =
        ⟪α, rnnMeanSeriesTerm W u T x m⟫ := by
    change inner ℝ ((Real.sqrt (m.factorial : ℝ))⁻¹ •
        WithLp.toLp 2 (uᵀ *ᵥ (((W - 1)ᵀ) ^ m *ᵥ α.ofLp)))
      (Real.sqrt (m.factorial : ℝ) • partialSignature T x m) =
      ⟪α, rnnMeanSeriesTerm W u T x m⟫
    rw [real_inner_smul_left, real_inner_smul_right]
    have hsqrt_ne : Real.sqrt (m.factorial : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos m))).ne'
    rw [← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul, rnnMeanSeriesTerm_def]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      Matrix.dotProduct_mulVec, ← Matrix.transpose_pow, Matrix.vecMul_transpose,
      dotProduct_comm]
  rw [h0]
  simp_rw [hterm]
  have hmap : ∑' m : ℕ, ⟪α, rnnMeanSeriesTerm W u T x m⟫ =
      ⟪α, ∑' m : ℕ, rnnMeanSeriesTerm W u T x m⟫ := by
    simpa only [innerSL_apply_apply] using
      ((innerSL ℝ α).map_tsum (summable_rnnMeanSeriesTerm W u hT x)).symm
  rw [hmap, ← rnnMean_eq_tsum_partialSignature W u hT x, add_comm]

/-- Reproducing kernel formula in `ℍ` (`Theorem 4.2` / `Remark 4.3`):
`⟨Φ(T, x₁), Φ(T, x₂)⟩_ℍ = 1 + ∑_{k=0}^∞ k! ⟨Ŝ(x₁)_k, Ŝ(x₂)_k⟩_{ℝ^r}`. -/
theorem inner_signatureFeatureMap {r : ℕ} (T : ℝ)
    (x₁ x₂ : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) :
    ⟪signatureFeatureMap T x₁, signatureFeatureMap T x₂⟫ =
      1 + ∑' m : ℕ, (m.factorial : ℝ) * ⟪partialSignature T x₁ m, partialSignature T x₂ m⟫ := by
  rw [lp.inner_eq_tsum]
  have hsumm_inner := lp.summable_inner (𝕜 := ℝ)
    (signatureFeatureMap T x₁) (signatureFeatureMap T x₂)
  rw [hsumm_inner.tsum_eq_zero_add]
  congr 1
  · change inner ℝ (1 : ℝ) (1 : ℝ) = 1; simp
  · refine tsum_congr fun m ↦ ?_
    change inner ℝ (Real.sqrt (m.factorial : ℝ) • partialSignature T x₁ m)
      (Real.sqrt (m.factorial : ℝ) • partialSignature T x₂ m) = _
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      Real.mul_self_sqrt (Nat.cast_nonneg m.factorial)]

/-- Parameter cone `C_{A, Λ, Θ} ⊆ ℍ` from `Theorem 4.2`. -/
def SignatureKernelCone {n r : ℕ} [NeZero n] (W : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (Λ Θ : ℝ) :
    Set (SignatureKernelHilbert r) :=
  {h : SignatureKernelHilbert r | ∃ (u : Matrix (Fin n) (Fin r) ℝ)
    (α : EuclideanSpace ℝ (Fin n)) (β : ℝ),
    Matrix.spectralNorm u ≤ Λ ∧ |β| ≤ Θ / Real.sqrt hA.isHermitian.minEigenvalue ∧
      α.ofLp ⬝ᵥ A *ᵥ α.ofLp = 1 ∧ h = paramFeatureMap W u α β}

/-- Exact normalized cone `C^{exact}_{A, Λ, Θ} ⊆ ℍ` matching `|b| ≤ Θ ‖ω‖₂` under `‖ω‖₂ = 1`. -/
def SignatureKernelExactCone {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Λ Θ : ℝ) :
    Set (SignatureKernelHilbert r) :=
  {h : SignatureKernelHilbert r | ∃ (u : Matrix (Fin n) (Fin r) ℝ)
    (α : EuclideanSpace ℝ (Fin n)) (β : ℝ),
    Matrix.spectralNorm u ≤ Λ ∧ |β| ≤ Θ * ‖α‖ ∧
      α.ofLp ⬝ᵥ A *ᵥ α.ofLp = 1 ∧ h = paramFeatureMap W u α β}

private lemma mem_signatureKernelExactCone_iff_mem_paramSet {n r : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    {Λ Θ : ℝ} (h : SignatureKernelHilbert r) :
    h ∈ SignatureKernelExactCone W A Λ Θ ↔
      ∃ (u : Matrix (Fin n) (Fin r) ℝ) (ω : EuclideanSpace ℝ (Fin n)) (b : ℝ),
        ⟨u, ω, b⟩ ∈ rnnParamSet n r Θ Λ ∧
        h = paramFeatureMap W u ((Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp))⁻¹ • ω)
          (b / Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp)) := by
  constructor
  · rintro ⟨u, α, β, huΛ, hβΘ, hαA, rfl⟩
    have hα_nz : α ≠ 0 := fun h0 ↦ by simp [h0] at hαA
    have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα_nz
    let ω : EuclideanSpace ℝ (Fin n) := (‖α‖)⁻¹ • α
    let b : ℝ := β / ‖α‖
    have hω1 : ‖ω‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le), inv_mul_cancel₀ hα_pos.ne']
    have hbΘ : |b| ≤ Θ := by
      rw [abs_div, abs_of_pos hα_pos, div_le_iff₀ hα_pos]
      exact hβΘ
    have hquad_ω : ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp = (‖α‖ ^ 2)⁻¹ := by
      simp only [ω, WithLp.ofLp_smul, smul_eq_mul, Matrix.mulVec_smul, dotProduct_smul,
        smul_dotProduct, hαA, mul_one, ← mul_inv]
      ring
    have hsqrt_ω : Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp) = (‖α‖)⁻¹ := by
      rw [hquad_ω, Real.sqrt_inv, Real.sqrt_sq hα_pos.le]
    refine ⟨u, ω, b, ⟨hω1, hbΘ, huΛ⟩, ?_⟩
    congr 1
    · rw [hsqrt_ω, inv_inv]
      simp [ω, smul_smul, hα_pos.ne']
    · rw [hsqrt_ω, div_inv_eq_mul, div_mul_cancel₀ _ hα_pos.ne']
  · rintro ⟨u, ω, b, ⟨hω1, hbΘ, huΛ⟩, rfl⟩
    have hω_nz : ω ≠ 0 := fun h0 ↦ by simp [h0] at hω1
    have hω_lp : ω.ofLp ≠ 0 := fun h0 ↦ hω_nz (WithLp.ofLp_injective 2 h0)
    have hquad_pos : 0 < ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp := hA.dotProduct_mulVec_pos hω_lp
    have hs_pos : 0 < Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp) := Real.sqrt_pos.mpr hquad_pos
    let α : EuclideanSpace ℝ (Fin n) := (Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp))⁻¹ • ω
    let β : ℝ := b / Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp)
    have hα_norm : ‖α‖ = (Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp))⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), hω1, mul_one]
    have hβΘ : |β| ≤ Θ * ‖α‖ := by
      rw [hα_norm, abs_div, abs_of_pos hs_pos, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right hbΘ hs_pos.le
    have hαA : α.ofLp ⬝ᵥ A *ᵥ α.ofLp = 1 := by
      simp only [α, WithLp.ofLp_smul, smul_eq_mul, Matrix.mulVec_smul, dotProduct_smul,
        smul_dotProduct]
      calc (Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp))⁻¹ *
            ((Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp))⁻¹ * (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp))
          = (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp) / (Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp)) ^ 2 := by ring
        _ = (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp) / (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp) := by
            rw [Real.sq_sqrt hquad_pos.le]
        _ = 1 := div_self hquad_pos.ne'
    exact ⟨u, α, β, huΛ, hβΘ, hαA, rfl⟩

/-- Hilbert-space cone lower bound (`Theorem 4.2`,
direction `inf_{C_A} ≤ inf_{P_{Θ, Λ}}`):
the infimum of the kernel empirical risk over `SignatureKernelCone W A hA Λ Θ` is at most the
infimum of the stochastic RNN empirical risk over `rnnParamSet n r Θ Λ`. -/
theorem empiricalRisk_kernelCone_le_paramSet {n r d m : ℕ} [NeZero n]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (Sigma : Matrix (Fin n) (Fin d) ℝ)
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω_p ∂P, Continuous (fun t ↦ B k t ω_p))
    {T : ℝ} (hT : 0 ≤ T) (hA : (rnnCov W Sigma T).PosDef)
    {Θ Λ : ℝ} (hΘ : 0 ≤ Θ) (hΛ : 0 ≤ Λ)
    (x : Fin m → C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (v : Fin m → BinaryLabel) :
    let A := rnnCov W Sigma T
    sInf ((fun h : SignatureKernelHilbert r ↦
        (m : ℝ)⁻¹ * ∑ i : Fin m, standardGaussianCDF
          (-(v i).1 * ⟪h, signatureFeatureMap T (x i)⟫)) ''
        SignatureKernelCone W A hA Λ Θ) ≤
      sInf ((fun p : Matrix (Fin n) (Fin r) ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
        empiricalRisk P x v (globalClassifier W p.1 Sigma hB T hT p.2.1 p.2.2)) ''
        rnnParamSet n r Θ Λ) := by
  intro A
  have := hB.isProbabilityMeasure
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1
  have hne_p : (rnnParamSet n r Θ Λ).Nonempty :=
    ⟨⟨0, e0, 0⟩, ⟨by simp [e0], by simpa using hΘ, by simp [Matrix.spectralNorm_zero, hΛ]⟩⟩
  refine le_csInf (hne_p.image _) ?_
  rintro _ ⟨⟨u, ω, b⟩, hp, rfl⟩
  have hω1 : ‖ω‖ = 1 := hp.1
  have hω_nz : ω ≠ 0 := fun h0 ↦ by simp [h0] at hω1
  have hω_lp : ω.ofLp ≠ 0 := fun h0 ↦ hω_nz (WithLp.ofLp_injective 2 h0)
  have hquad_ge : hA.isHermitian.minEigenvalue ≤ ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp := by
    have h1 : ω.ofLp ⬝ᵥ ω.ofLp = 1 := by
      have hsq : ‖ω‖ ^ 2 = 1 := by rw [hω1, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [dotProduct, Real.norm_eq_abs, sq] using hsq
    simpa [h1] using hA.isHermitian.minEigenvalue_mul_dotProduct_le ω.ofLp
  have hlam_pos : 0 < hA.isHermitian.minEigenvalue := hA.minEigenvalue_pos
  have hs_ge : Real.sqrt hA.isHermitian.minEigenvalue ≤ Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp) :=
    Real.sqrt_le_sqrt hquad_ge
  have hs_pos : 0 < Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp) :=
    (Real.sqrt_pos.mpr hlam_pos).trans_le hs_ge
  let α : EuclideanSpace ℝ (Fin n) := (Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp))⁻¹ • ω
  let β : ℝ := b / Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp)
  have hβ_cone : |β| ≤ Θ / Real.sqrt hA.isHermitian.minEigenvalue := by
    rw [abs_div, abs_of_pos hs_pos]
    exact div_le_div₀ hΘ hp.2.1 (Real.sqrt_pos.mpr hlam_pos) hs_ge
  have hαA : α.ofLp ⬝ᵥ A *ᵥ α.ofLp = 1 := by
    simp only [α, WithLp.ofLp_smul, smul_eq_mul, Matrix.mulVec_smul, dotProduct_smul,
      smul_dotProduct]
    have hq_pos : 0 < ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp := hlam_pos.trans_le hquad_ge
    calc (Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp))⁻¹ *
          ((Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp))⁻¹ * (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp))
        = (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp) / (Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp)) ^ 2 := by ring
      _ = (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp) / (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp) := by
          rw [Real.sq_sqrt hq_pos.le]
      _ = 1 := div_self hq_pos.ne'
  have hmem_cone : paramFeatureMap W u α β ∈ SignatureKernelCone W A hA Λ Θ :=
    ⟨u, α, β, hp.2.2, hβ_cone, hαA, rfl⟩
  have hker : A *ᵥ ω.ofLp ≠ 0 :=
    mt (ker_rnnCov_iff_quad_eq_zero W Sigma hT ω).mp (hlam_pos.trans_le hquad_ge).ne'
  have heq :
      (m : ℝ)⁻¹ * ∑ i : Fin m, standardGaussianCDF
        (-(v i).1 * ⟪paramFeatureMap W u α β, signatureFeatureMap T (x i)⟫) =
      empiricalRisk P x v (globalClassifier W u Sigma hB T hT ω b) := by
    rw [empiricalRisk_eq_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_paramFeatureMap_signatureFeatureMap W u hT α β (x i),
      stochasticLoss_globalClassifier_eq W u Sigma hB hB_cont hT ω b (x i) (v i) hker]
    congr 2
    simp only [α, β, real_inner_smul_left]
    rw [real_inner_comm ω (rnnMean W u T (x i))]
    ring
  have hbdd : BddBelow ((fun h : SignatureKernelHilbert r ↦
      (m : ℝ)⁻¹ * ∑ i : Fin m, standardGaussianCDF
        (-(v i).1 * ⟪h, signatureFeatureMap T (x i)⟫)) ''
      SignatureKernelCone W A hA Λ Θ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨h, _, rfl⟩
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
      (Finset.sum_nonneg fun i _ ↦ standardGaussianCDF_nonneg _)
  dsimp only
  rw [← heq]
  exact csInf_le hbdd ⟨paramFeatureMap W u α β, hmem_cone, rfl⟩

/-- Exact Hilbert-space cone equivalence (`Theorem 4.2` with exact constraint
`|β| ≤ Θ ‖α‖₂`): for any positive-definite `A = rnnCov W Sigma T`, the infimum over
`SignatureKernelExactCone W A Λ Θ` equals the infimum over `rnnParamSet n r Θ Λ`. -/
theorem empiricalRisk_exactKernelCone_eq_paramSet {n r d m : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (Sigma : Matrix (Fin n) (Fin d) ℝ)
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω_p ∂P, Continuous (fun t ↦ B k t ω_p))
    {T : ℝ} (hT : 0 ≤ T) (hA : (rnnCov W Sigma T).PosDef)
    (Θ Λ : ℝ)
    (x : Fin m → C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (v : Fin m → BinaryLabel) :
    let A := rnnCov W Sigma T
    sInf ((fun h : SignatureKernelHilbert r ↦
        (m : ℝ)⁻¹ * ∑ i : Fin m, standardGaussianCDF
          (-(v i).1 * ⟪h, signatureFeatureMap T (x i)⟫)) ''
        SignatureKernelExactCone W A Λ Θ) =
      sInf ((fun p : Matrix (Fin n) (Fin r) ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
        empiricalRisk P x v (globalClassifier W p.1 Sigma hB T hT p.2.1 p.2.2)) ''
        rnnParamSet n r Θ Λ) := by
  intro A
  have := hB.isProbabilityMeasure
  congr 1
  ext val
  simp only [Set.mem_image]
  constructor
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨u, ω, b, hp, rfl⟩ := (mem_signatureKernelExactCone_iff_mem_paramSet W A hA h).mp hh
    have hω1 : ‖ω‖ = 1 := hp.1
    have hω_nz : ω ≠ 0 := fun h0 ↦ by simp [h0] at hω1
    have hω_lp : ω.ofLp ≠ 0 := fun h0 ↦ hω_nz (WithLp.ofLp_injective 2 h0)
    have hker : A *ᵥ ω.ofLp ≠ 0 :=
      mt (ker_rnnCov_iff_quad_eq_zero W Sigma hT ω).mp (hA.dotProduct_mulVec_pos hω_lp).ne'
    refine ⟨⟨u, ω, b⟩, hp, ?_⟩
    rw [empiricalRisk_eq_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_paramFeatureMap_signatureFeatureMap W u hT
        ((Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp))⁻¹ • ω)
        (b / Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp)) (x i),
      stochasticLoss_globalClassifier_eq W u Sigma hB hB_cont hT ω b (x i) (v i) hker]
    congr 2
    rw [real_inner_smul_left, real_inner_comm ω (rnnMean W u T (x i))]
    ring
  · rintro ⟨⟨u, ω, b⟩, hp, rfl⟩
    have hω1 : ‖ω‖ = 1 := hp.1
    have hω_nz : ω ≠ 0 := fun h0 ↦ by simp [h0] at hω1
    have hω_lp : ω.ofLp ≠ 0 := fun h0 ↦ hω_nz (WithLp.ofLp_injective 2 h0)
    have hker : A *ᵥ ω.ofLp ≠ 0 :=
      mt (ker_rnnCov_iff_quad_eq_zero W Sigma hT ω).mp (hA.dotProduct_mulVec_pos hω_lp).ne'
    let h := paramFeatureMap W u ((Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp))⁻¹ • ω)
      (b / Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp))
    refine ⟨h, (mem_signatureKernelExactCone_iff_mem_paramSet W A hA h).mpr
      ⟨u, ω, b, hp, rfl⟩, ?_⟩
    rw [empiricalRisk_eq_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_paramFeatureMap_signatureFeatureMap W u hT
        ((Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp))⁻¹ • ω)
        (b / Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp)) (x i),
      stochasticLoss_globalClassifier_eq W u Sigma hB hB_cont hT ω b (x i) (v i) hker]
    congr 2
    rw [real_inner_smul_left, real_inner_comm ω (rnnMean W u T (x i))]
    ring

/-- Exact cone equivalence for `SignatureKernelCone` when `rnnCov W Sigma T = c • 1` (`c > 0`,
`0 < n`): in the isotropic noise case, `λ_min(A) = c` and `αᵀ A α = 1 ↔ ‖α‖₂ = 1 / √c`, so
`SignatureKernelCone` equals `SignatureKernelExactCone` and attains the exact ERM minimum. -/
theorem empiricalRisk_kernelCone_eq_paramSet_of_scalar {n r d m : ℕ} [NeZero n]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (Sigma : Matrix (Fin n) (Fin d) ℝ)
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω_p ∂P, Continuous (fun t ↦ B k t ω_p))
    {T : ℝ} (hT : 0 ≤ T) {c : ℝ} (hc : 0 < c)
    (hscalar : rnnCov W Sigma T = c • (1 : Matrix (Fin n) (Fin n) ℝ))
    (Θ Λ : ℝ)
    (x : Fin m → C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (v : Fin m → BinaryLabel) :
    have hA : (rnnCov W Sigma T).PosDef := by
      rw [hscalar]; exact Matrix.PosDef.one.smul hc
    sInf ((fun h : SignatureKernelHilbert r ↦
        (m : ℝ)⁻¹ * ∑ i : Fin m, standardGaussianCDF
          (-(v i).1 * ⟪h, signatureFeatureMap T (x i)⟫)) ''
        SignatureKernelCone W (rnnCov W Sigma T) hA Λ Θ) =
      sInf ((fun p : Matrix (Fin n) (Fin r) ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
        empiricalRisk P x v (globalClassifier W p.1 Sigma hB T hT p.2.1 p.2.2)) ''
        rnnParamSet n r Θ Λ) := by
  intro hA
  have hmin_eq : hA.isHermitian.minEigenvalue = c := by
    have hle : hA.isHermitian.minEigenvalue ≤ c := by
      let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1
      have hquad := hA.isHermitian.minEigenvalue_mul_dotProduct_le e0.ofLp
      have hdot : e0.ofLp ⬝ᵥ e0.ofLp = 1 := by simp [e0]
      have hquad_rhs : e0.ofLp ⬝ᵥ rnnCov W Sigma T *ᵥ e0.ofLp = c := by
        rw [congrArg (· *ᵥ e0.ofLp) hscalar, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_smul, smul_eq_mul, hdot, mul_one]
      rw [hdot, mul_one, hquad_rhs] at hquad
      exact hquad
    have hge : c ≤ hA.isHermitian.minEigenvalue := by
      obtain ⟨i, hi⟩ := hA.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
      have heig := hA.isHermitian.eigenvalues_eq i
      have hdot : (hA.isHermitian.eigenvectorBasis i).ofLp ⬝ᵥ
          (hA.isHermitian.eigenvectorBasis i).ofLp = 1 := by
        have hsq : ‖hA.isHermitian.eigenvectorBasis i‖ ^ 2 = 1 := by
          rw [hA.isHermitian.eigenvectorBasis.orthonormal.1 i, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at hsq
        simpa [dotProduct, Real.norm_eq_abs, sq] using hsq
      have hmul_vec : rnnCov W Sigma T *ᵥ (hA.isHermitian.eigenvectorBasis i).ofLp =
          c • (hA.isHermitian.eigenvectorBasis i).ofLp := by
        rw [congrArg (· *ᵥ (hA.isHermitian.eigenvectorBasis i).ofLp) hscalar,
          Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [← hi, heig, hmul_vec, dotProduct_smul, smul_eq_mul, star_trivial, hdot, mul_one]
      simp
    exact le_antisymm hle hge
  have hnorm_of_quad : ∀ {α : EuclideanSpace ℝ (Fin n)},
      α.ofLp ⬝ᵥ rnnCov W Sigma T *ᵥ α.ofLp = 1 → ‖α‖ = (Real.sqrt c)⁻¹ := by
    intro α hαA
    have hq : c * ‖α‖ ^ 2 = 1 := by
      have hsq : ‖α‖ ^ 2 = α.ofLp ⬝ᵥ α.ofLp := by
        rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
      rw [hsq]
      simpa [hscalar, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] using hαA
    have hsq : ‖α‖ ^ 2 = (Real.sqrt c)⁻¹ ^ 2 := by
      calc ‖α‖ ^ 2 = (c * ‖α‖ ^ 2) / c := by field_simp
        _ = 1 / c := by rw [hq]
        _ = (Real.sqrt c)⁻¹ ^ 2 := by rw [inv_pow, Real.sq_sqrt hc.le, one_div]
    exact (sq_eq_sq₀ (norm_nonneg α) (inv_nonneg.mpr (Real.sqrt_nonneg c))).mp hsq
  have hcone_eq : SignatureKernelCone (r := r) W (rnnCov W Sigma T) hA Λ Θ =
      SignatureKernelExactCone (r := r) W (rnnCov W Sigma T) Λ Θ := by
    ext h
    simp only [SignatureKernelCone, SignatureKernelExactCone, Set.mem_ofPred_eq, hmin_eq]
    refine exists₃_congr fun u α β ↦ and_congr_right fun _ ↦ ?_
    refine ⟨fun ⟨hβ, hαA, hh⟩ ↦ ⟨?_, hαA, hh⟩, fun ⟨hβ, hαA, hh⟩ ↦ ⟨?_, hαA, hh⟩⟩
    · rw [hnorm_of_quad hαA, ← div_eq_mul_inv]; exact hβ
    · rw [div_eq_mul_inv, ← hnorm_of_quad hαA]; exact hβ
  rw [hcone_eq]
  exact empiricalRisk_exactKernelCone_eq_paramSet W Sigma hB hB_cont hT hA Θ Λ x v

end KernelCone

/-! ### 2. Loss Gradients (Section 5) and Verified Boundary Counterexamples -/

section GradientsAndCounterexamples

/-- Per-sample closed-form expected 0-1 loss
`L(u, ω, b; x, v) = Φ(-v (⟨ν_{x, u}, ω⟩ + b) / √(ωᵀ A ω))` from Section 5. -/
def singleLoss {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (T : ℝ) (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (v : BinaryLabel)
    (u : Matrix (Fin n) (Fin r) ℝ) (ω : EuclideanSpace ℝ (Fin n)) (b : ℝ) : ℝ :=
  standardGaussianCDF (-v.1 * ((⟪rnnMean W u T x, ω⟫ + b) /
    Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp)))

/-- Partial derivative of `singleLoss` with respect to bias `b` (Section 5):
`∂L / ∂b = - (v / √(ωᵀ A ω)) ϕ(-v (⟨ν_{x, u}, ω⟩ + b) / √(ωᵀ A ω))`. -/
theorem hasDerivAt_singleLoss_b {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (T : ℝ)
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (v : BinaryLabel)
    (u : Matrix (Fin n) (Fin r) ℝ) (ω : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    let s : ℝ := Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp)
    HasDerivAt (fun b' : ℝ ↦ singleLoss W A T x v u ω b')
      (gaussianPDFReal 0 1 (-v.1 * ((⟪rnnMean W u T x, ω⟫ + b) / s)) * (-v.1 / s)) b := by
  intro s
  have hL : HasDerivAt (fun b' : ℝ ↦ -v.1 * ((⟪rnnMean W u T x, ω⟫ + b') / s))
      (-v.1 / s) b := by
    have h1 : HasDerivAt (fun b' : ℝ ↦ ⟪rnnMean W u T x, ω⟫ + b') 1 b :=
      (hasDerivAt_id b).const_add _
    exact ((h1.div_const s).const_mul (-v.1)).congr_deriv (by ring)
  exact (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp b hL

/-- Fréchet derivative of `singleLoss` with respect to readout direction `ω` (Section 5) when
`A` is symmetric and `0 < ωᵀ A ω`:
`D_ω L(h) = -v ϕ(⋯) (⟨ν_{x, u}, h⟩ / √(ωᵀ A ω) - (⟨ν_{x, u}, ω⟩ + b) ⟨A ω, h⟩ / (ωᵀ A ω)^{3/2})`. -/
theorem hasFDerivAt_singleLoss_omega {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA_symm : A.IsSymm) (T : ℝ)
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (v : BinaryLabel)
    (u : Matrix (Fin n) (Fin r) ℝ) {ω : EuclideanSpace ℝ (Fin n)}
    (hquad : 0 < ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp) (b : ℝ) :
    let q : ℝ := ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp
    let s : ℝ := Real.sqrt q
    let z : ℝ := -v.1 * ((⟪rnnMean W u T x, ω⟫ + b) / s)
    let Aω : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (A *ᵥ ω.ofLp)
    let Dω : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      (-v.1 * gaussianPDFReal 0 1 z) •
        (s⁻¹ • innerSL ℝ (rnnMean W u T x) -
          ((⟪rnnMean W u T x, ω⟫ + b) / (q * s)) • innerSL ℝ Aω)
    HasFDerivAt (fun ω' : EuclideanSpace ℝ (Fin n) ↦ singleLoss W A T x v u ω' b) Dω ω := by
  intro q s z Aω Dω
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hquad
  let A_op : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    A.toEuclideanLin.toContinuousLinearMap
  let B_bil : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    ContinuousLinearMap.bilinearComp (innerSL ℝ)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) A_op
  have hB_eq : ∀ x' y' : EuclideanSpace ℝ (Fin n), B_bil x' y' = x'.ofLp ⬝ᵥ A *ᵥ y'.ofLp := by
    intro x' y'
    change ⟪x', A.toEuclideanLin y'⟫ = _
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin]
    exact dotProduct_comm _ _
  have hq_fderiv :
      HasFDerivAt (fun ω' : EuclideanSpace ℝ (Fin n) ↦ ω'.ofLp ⬝ᵥ A *ᵥ ω'.ofLp)
        (2 • innerSL ℝ Aω) ω := by
    have hraw := B_bil.isBoundedBilinearMap.hasFDerivAt (ω, ω)
    have hdiag_fderiv :
        HasFDerivAt (fun ω' : EuclideanSpace ℝ (Fin n) ↦ (ω', ω'))
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) ω :=
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))).hasFDerivAt
    have hcomp := hraw.comp (f := fun ω' : EuclideanSpace ℝ (Fin n) ↦ (ω', ω')) ω hdiag_fderiv
    have hfun : (fun ω' : EuclideanSpace ℝ (Fin n) ↦ ω'.ofLp ⬝ᵥ A *ᵥ ω'.ofLp) =
        fun ω' ↦ B_bil (ω', ω').1 (ω', ω').2 := funext fun ω' ↦ (hB_eq ω' ω').symm
    rw [hfun]
    refine hcomp.congr_fderiv ?_
    ext h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, IsBoundedBilinearMap.deriv_apply,
      two_smul, add_apply, innerSL_apply_apply]
    rw [hB_eq ω h, hB_eq h ω]
    have hsymm_dot : ω.ofLp ⬝ᵥ A *ᵥ h.ofLp = (A *ᵥ ω.ofLp) ⬝ᵥ h.ofLp := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA_symm.eq, dotProduct_comm]
    have hself_dot : h.ofLp ⬝ᵥ A *ᵥ ω.ofLp = (A *ᵥ ω.ofLp) ⬝ᵥ h.ofLp := dotProduct_comm _ _
    simp only [Aω, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    linarith
  have hs_fderiv :
      HasFDerivAt (fun ω' : EuclideanSpace ℝ (Fin n) ↦ Real.sqrt (ω'.ofLp ⬝ᵥ A *ᵥ ω'.ofLp))
        (s⁻¹ • innerSL ℝ Aω) ω := by
    refine (hq_fderiv.sqrt hquad.ne').congr_fderiv ?_
    ext h
    simp only [smul_apply, smul_eq_mul, two_smul, add_apply]
    have hs_ne : s ≠ 0 := hs_pos.ne'
    dsimp only [s, q]
    field_simp
    ring
  have hnum_fderiv :
      HasFDerivAt (fun ω' : EuclideanSpace ℝ (Fin n) ↦ ⟪rnnMean W u T x, ω'⟫ + b)
        (innerSL ℝ (rnnMean W u T x)) ω :=
    (innerSL ℝ (rnnMean W u T x)).hasFDerivAt.add_const b
  have hdiv_fderiv :
      HasFDerivAt (fun ω' : EuclideanSpace ℝ (Fin n) ↦
          (⟪rnnMean W u T x, ω'⟫ + b) / Real.sqrt (ω'.ofLp ⬝ᵥ A *ᵥ ω'.ofLp))
        (s⁻¹ • innerSL ℝ (rnnMean W u T x) -
          ((⟪rnnMean W u T x, ω⟫ + b) / (q * s)) • innerSL ℝ Aω) ω := by
    have hinv_fderiv :
        HasFDerivAt (fun ω' : EuclideanSpace ℝ (Fin n) ↦
            (Real.sqrt (ω'.ofLp ⬝ᵥ A *ᵥ ω'.ofLp))⁻¹)
          (-(s ^ 2)⁻¹ • (s⁻¹ • innerSL ℝ Aω)) ω :=
      (hasDerivAt_inv hs_pos.ne').comp_hasFDerivAt ω hs_fderiv
    have hfun_div :
        (fun ω' : EuclideanSpace ℝ (Fin n) ↦
          (⟪rnnMean W u T x, ω'⟫ + b) / Real.sqrt (ω'.ofLp ⬝ᵥ A *ᵥ ω'.ofLp)) =
        fun ω' ↦ (⟪rnnMean W u T x, ω'⟫ + b) *
          (Real.sqrt (ω'.ofLp ⬝ᵥ A *ᵥ ω'.ofLp))⁻¹ :=
      funext fun _ ↦ div_eq_mul_inv _ _
    rw [hfun_div]
    refine (hnum_fderiv.mul hinv_fderiv).congr_fderiv ?_
    ext h
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
    have hsq : s ^ 2 = q := Real.sq_sqrt hquad.le
    have hq_ne : q ≠ 0 := hquad.ne'
    have hs_ne : s ≠ 0 := hs_pos.ne'
    rw [hsq]
    field_simp
    ring
  have harg_fderiv := hdiv_fderiv.const_mul (-v.1)
  have hcdf := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z).comp_hasFDerivAt
    ω harg_fderiv
  refine hcdf.congr_fderiv ?_
  ext h
  simp only [Dω, smul_apply, sub_apply, smul_eq_mul, innerSL_apply_apply]
  ring

/-- Coordinate partial derivative `∂L / ∂ω_i` along canonical basis vector
`EuclideanSpace.single i 1` when `A` is symmetric and `0 < ωᵀ A ω` (Section 5). -/
theorem hasDerivAt_singleLoss_omega_entry {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA_symm : A.IsSymm) (T : ℝ)
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (v : BinaryLabel)
    (u : Matrix (Fin n) (Fin r) ℝ) {ω : EuclideanSpace ℝ (Fin n)}
    (hquad : 0 < ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp) (b : ℝ) (i : Fin n) :
    let q : ℝ := ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp
    let s : ℝ := Real.sqrt q
    let z : ℝ := -v.1 * ((⟪rnnMean W u T x, ω⟫ + b) / s)
    HasDerivAt (fun t : ℝ ↦ singleLoss W A T x v u (ω + t • EuclideanSpace.single i 1) b)
      ((-v.1 * gaussianPDFReal 0 1 z) *
        (s⁻¹ * (rnnMean W u T x).ofLp i -
          ((⟪rnnMean W u T x, ω⟫ + b) / (q * s)) * (A *ᵥ ω.ofLp) i)) 0 := by
  intro q s z
  let e_i : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
  let g : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ ω + t • e_i
  have hg0 : g 0 = ω := by simp [g]
  have hline : HasDerivAt g e_i 0 := by
    simpa only [g, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const e_i).const_add ω
  have hfd := hg0 ▸ hasFDerivAt_singleLoss_omega W hA_symm T x v u hquad b
  have hcomp := hfd.comp_hasDerivAt 0 hline
  have h1 : ⟪rnnMean W u T x, e_i⟫ = (rnnMean W u T x).ofLp i := by
    simp [e_i, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have h2 : ⟪WithLp.toLp 2 (A *ᵥ ω.ofLp), e_i⟫ = (A *ᵥ ω.ofLp) i := by
    simp [e_i, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  dsimp only [e_i, q, s, z]
  simpa only [g, Function.comp_def, zero_smul, add_zero, smul_apply, sub_apply, smul_eq_mul,
    innerSL_apply_apply, h1, h2] using hcomp

section MatrixUDeriv

open scoped Matrix.Norms.Elementwise

/-- Continuous linear map `u ↦ rnnMean W u T x` on `Matrix (Fin n) (Fin r) ℝ`. -/
def rnnMeanCLM {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (T : ℝ)
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) :
    Matrix (Fin n) (Fin r) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ rnnMean W u T x
      map_add' := fun u₁ u₂ ↦ by
        ext i
        simp only [rnnMean_apply, WithLp.ofLp_add, Pi.add_apply, Matrix.add_mulVec]
        rw [← intervalIntegral.integral_add (integrable_exp_mul_pathExtend W u₁ x i)
          (integrable_exp_mul_pathExtend W u₂ x i)]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [Matrix.mulVec_add, Pi.add_apply]
      map_smul' := fun c u ↦ rnnMean_smul W c u T x }

/-- Fréchet derivative of `singleLoss` with respect to input matrix `u` (Section 5):
`D_u L(H) = - (v / √(ωᵀ A ω)) ϕ(-v (⟨ν_{x, u}, ω⟩ + b) / √(ωᵀ A ω)) ⟨ν_{x, H}, ω⟩`. -/
theorem hasFDerivAt_singleLoss_u {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (T : ℝ)
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (v : BinaryLabel)
    (u : Matrix (Fin n) (Fin r) ℝ) (ω : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    let s : ℝ := Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp)
    let z : ℝ := -v.1 * ((⟪rnnMean W u T x, ω⟫ + b) / s)
    let Du : Matrix (Fin n) (Fin r) ℝ →L[ℝ] ℝ :=
      (-v.1 * gaussianPDFReal 0 1 z / s) •
        ((innerSL ℝ ω).comp (rnnMeanCLM W T x))
    HasFDerivAt (fun u' : Matrix (Fin n) (Fin r) ℝ ↦ singleLoss W A T x v u' ω b) Du u := by
  intro s z Du
  have hlin : HasFDerivAt (fun u' : Matrix (Fin n) (Fin r) ℝ ↦ ⟪rnnMean W u' T x, ω⟫)
      ((innerSL ℝ ω).comp (rnnMeanCLM W T x)) u := by
    have hrew : (fun u' : Matrix (Fin n) (Fin r) ℝ ↦ ⟪rnnMean W u' T x, ω⟫) =
        fun u' ↦ (innerSL ℝ ω) (rnnMeanCLM W T x u') :=
      funext fun u' ↦ real_inner_comm _ _
    rw [hrew]
    exact ((innerSL ℝ ω).comp (rnnMeanCLM W T x)).hasFDerivAt
  have harg := (hlin.add_const b).const_mul (-v.1 * s⁻¹)
  have hfun : (fun u' : Matrix (Fin n) (Fin r) ℝ ↦ singleLoss W A T x v u' ω b) =
      fun u' ↦ standardGaussianCDF ((-v.1 * s⁻¹) * (⟪rnnMean W u' T x, ω⟫ + b)) := by
    ext u'
    rw [singleLoss, div_eq_mul_inv]
    congr 1
    dsimp only [s]
    ring
  rw [hfun]
  have hz_eq : (-v.1 * s⁻¹) * (⟪rnnMean W u T x, ω⟫ + b) = z := by
    dsimp only [z, div_eq_mul_inv]
    ring
  have hcdf := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
    ((-v.1 * s⁻¹) * (⟪rnnMean W u T x, ω⟫ + b))).comp_hasFDerivAt u harg
  rw [hz_eq] at hcdf
  refine hcdf.congr_fderiv ?_
  have hsmul :
      gaussianPDFReal 0 1 z • ((-v.1 * s⁻¹) • ((innerSL ℝ ω).comp (rnnMeanCLM W T x))) = Du := by
    ext H
    change gaussianPDFReal 0 1 z * ((-v.1 * s⁻¹) * ⟪ω, rnnMeanCLM W T x H⟫) =
      (-v.1 * gaussianPDFReal 0 1 z / s) * ⟪ω, rnnMeanCLM W T x H⟫
    rw [div_eq_mul_inv]
    simp only [mul_assoc, mul_left_comm]
  exact hsmul

end MatrixUDeriv

/-- Coordinate partial derivative `∂L / ∂u_{i, j}` along canonical matrix unit
`E_{i, j} = Matrix.single i j 1` (Section 5). -/
theorem hasDerivAt_singleLoss_u_entry {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (T : ℝ)
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (v : BinaryLabel)
    (u : Matrix (Fin n) (Fin r) ℝ) (ω : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (i : Fin n) (j : Fin r) :
    let s : ℝ := Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp)
    let z : ℝ := -v.1 * ((⟪rnnMean W u T x, ω⟫ + b) / s)
    HasDerivAt (fun t : ℝ ↦ singleLoss W A T x v (u + t • Matrix.single i j 1) ω b)
      ((-v.1 * gaussianPDFReal 0 1 z / s) *
        ⟪rnnMean W (Matrix.single i j 1) T x, ω⟫) 0 := by
  intro s z
  have hmean_lin : ∀ t : ℝ,
      ⟪rnnMean W (u + t • Matrix.single i j (1 : ℝ)) T x, ω⟫ =
        ⟪rnnMean W u T x, ω⟫ + t * ⟪rnnMean W (Matrix.single i j (1 : ℝ)) T x, ω⟫ := by
    intro t
    have hadd : rnnMean W (u + t • Matrix.single i j (1 : ℝ)) T x =
        rnnMean W u T x + t • rnnMean W (Matrix.single i j (1 : ℝ)) T x := by
      rw [← rnnMean_smul W t (Matrix.single i j (1 : ℝ)) T x]
      ext k
      simp only [rnnMean_apply, WithLp.ofLp_add, Pi.add_apply, Matrix.add_mulVec]
      rw [← intervalIntegral.integral_add (integrable_exp_mul_pathExtend W u x k)
        (integrable_exp_mul_pathExtend W (t • Matrix.single i j (1 : ℝ)) x k)]
      refine intervalIntegral.integral_congr fun s' _ ↦ ?_
      rw [Matrix.mulVec_add, Pi.add_apply]
    rw [hadd, inner_add_left, real_inner_smul_left]
  have hfun :
      (fun t : ℝ ↦ singleLoss W A T x v (u + t • Matrix.single i j (1 : ℝ)) ω b) =
      fun t : ℝ ↦ standardGaussianCDF
        (z + t * ((-v.1 / s) * ⟪rnnMean W (Matrix.single i j (1 : ℝ)) T x, ω⟫)) := by
    ext t
    simp only [singleLoss]
    rw [hmean_lin t]
    congr 1
    dsimp only [s, z]
    ring
  rw [hfun]
  have harg :
      HasDerivAt (fun t : ℝ ↦
          z + t * ((-v.1 / s) * ⟪rnnMean W (Matrix.single i j (1 : ℝ)) T x, ω⟫))
        ((-v.1 / s) * ⟪rnnMean W (Matrix.single i j (1 : ℝ)) T x, ω⟫) (0 : ℝ) := by
    simpa only [id_eq, one_mul] using
      ((hasDerivAt_id (0 : ℝ)).mul_const
        ((-v.1 / s) * ⟪rnnMean W (Matrix.single i j (1 : ℝ)) T x, ω⟫)).const_add z
  have hcomp := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
    (z + (0 : ℝ) * ((-v.1 / s) * ⟪rnnMean W (Matrix.single i j (1 : ℝ)) T x, ω⟫))).comp
    (0 : ℝ) harg
  rw [zero_mul, add_zero] at hcomp
  refine hcomp.congr_deriv ?_
  ring

private lemma exp_diag_1_2 (t : ℝ) :
    NormedSpace.exp (t • (Matrix.diagonal (![1, 2] : Fin 2 → ℝ) - 1)) =
      Matrix.diagonal ![1, Real.exp t] := by
  have hW1 : t • (Matrix.diagonal (![1, 2] : Fin 2 → ℝ) - 1) =
      Matrix.diagonal ![0, t] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp; ring
  rw [hW1, Matrix.exp_diagonal]
  congr 1; ext i; fin_cases i <;> simp [Real.exp_eq_exp_ℝ]

/-- Verified boundary counterexample for Section 4.2: even when all training means have
nonnegative signed margin (`∀ i, 0 ≤ v_i (⟨ν_{x_i, u}, ω⟩ + b)`) and at least one has strictly
positive signed margin (`∃ i, 0 < v_i (⟨ν_{x_i, u}, ω⟩ + b)`), if another sample point lies on
the decision boundary `⟨ν_{x_1, u}, ω⟩ + b = 0` (here `m = 2`, `x 0 ≡ 1`, `x 1 ≡ 0`, `v = 1`,
`W = 0`, `u = 1`, `Sigma = 1`, `T = 1`, `ω = 1`, `b = 0`), then
`lim_{α → +∞} R̂(H_{α u, ω, α b}) = 1 / 4 ≠ 0`
(`tendsto_empiricalRisk_scale_u_b_eq` with `k = 1`, `m = 2`). -/
theorem counterexample_scale_u_b_boundary
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 1 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω_p ∂P, Continuous (fun t ↦ B k t ω_p)) :
    let W : Matrix (Fin 1) (Fin 1) ℝ := 0
    let u : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Sigma : Matrix (Fin 1) (Fin 1) ℝ := 1
    let T : ℝ := 1
    let hT : 0 ≤ T := zero_le_one
    let ω : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    let b : ℝ := 0
    let x : Fin 2 → C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin 1)) :=
      ![ContinuousMap.const _ (WithLp.toLp 2 (fun _ ↦ 1)), 0]
    let v : Fin 2 → BinaryLabel := fun _ ↦ ⟨1, Or.inl rfl⟩
    (∀ i : Fin 2, 0 ≤ (v i).1 * (⟪rnnMean W u T (x i), ω⟫ + b)) ∧
    (∃ i : Fin 2, 0 < (v i).1 * (⟪rnnMean W u T (x i), ω⟫ + b)) ∧
    Tendsto (fun α : ℝ ↦
        empiricalRisk P x v (globalClassifier W (α • u) Sigma hB T hT ω (α * b)))
      atTop (𝓝 (1 / 4 : ℝ)) ∧
    ((1 / 4 : ℝ) ≠ 0) := by
  intro W u Sigma T hT ω b x v
  have hexp1 : ∀ t : ℝ, NormedSpace.exp (t • (-1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 =
      Real.exp (-t) := fun t ↦ by
    have hsmul : t • (-1 : Matrix (Fin 1) (Fin 1) ℝ) =
        Matrix.diagonal (fun _ : Fin 1 ↦ -t) := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [hsmul, Matrix.exp_diagonal]; simp [Real.exp_eq_exp_ℝ]
  have hmean0_pos : 0 < (rnnMean W u T (x 0)).ofLp 0 := by
    rw [rnnMean_apply]
    have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        (NormedSpace.exp ((1 - s) • (W - 1)) *ᵥ (u *ᵥ (pathExtend (x 0) s).ofLp)) 0 =
          Real.exp (-(1 - s)) := fun s hs ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hx0 : pathExtend (x 0) s = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by
        rw [pathExtend_of_mem _ hs]; rfl
      simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Fin.isValue, Finset.sum_singleton, W, u, zero_sub, hx0, WithLp.ofLp_toLp,
        Matrix.one_apply_eq, mul_one]
      exact hexp1 (1 - s)
    rw [intervalIntegral.integral_congr hcongr]
    exact intervalIntegral.integral_pos zero_lt_one
      (Real.continuous_exp.comp (by continuity)).continuousOn
      (fun s _ ↦ (Real.exp_pos _).le) ⟨0, left_mem_Icc.mpr zero_le_one, Real.exp_pos _⟩
  have hmean1_zero : rnnMean W u T (x 1) = 0 := by
    ext k
    have hx1 : ∀ s : ℝ, pathExtend (x 1) s = 0 := fun s ↦ by
      by_cases hs : s ∈ Set.Icc (0 : ℝ) T
      · rw [pathExtend_of_mem _ hs]; rfl
      · exact pathExtend_of_notMem _ hs
    simp [rnnMean_apply, hx1]
  have hinner0 : 0 < ⟪rnnMean W u T (x 0), ω⟫ + b := by
    have hdot : ⟪rnnMean W u T (x 0), ω⟫ = (rnnMean W u T (x 0)).ofLp 0 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ω]
    rw [hdot]; dsimp only [b]; linarith
  have hinner1 : ⟪rnnMean W u T (x 1), ω⟫ + b = 0 := by simp [hmean1_zero, b]
  have hsep : ∀ i : Fin 2, 0 ≤ (v i).1 * (⟪rnnMean W u T (x i), ω⟫ + b) := by
    rw [Fin.forall_fin_two]
    exact ⟨by change 0 ≤ (1 : ℝ) * (⟪rnnMean W u T (x 0), ω⟫ + b); linarith, by simp [hinner1]⟩
  have hstrict0 : ∃ i : Fin 2, 0 < (v i).1 * (⟪rnnMean W u T (x i), ω⟫ + b) :=
    ⟨0, by change 0 < (1 : ℝ) * (⟪rnnMean W u T (x 0), ω⟫ + b); linarith⟩
  have hcov_pos : 0 < ω.ofLp ⬝ᵥ rnnCov W Sigma T *ᵥ ω.ofLp := by
    have hdiag : (rnnCov W Sigma T) 0 0 = ∫ s in (0 : ℝ)..1, Real.exp (2 * (s - 1)) := by
      simp only [rnnCov_apply, Matrix.mul_apply, Matrix.transpose_apply, W, Sigma, T, zero_sub]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        Matrix.one_apply_eq, mul_one]
      rw [hexp1 (1 - s), ← Real.exp_add]; ring_nf
    have hdot : ω.ofLp ⬝ᵥ rnnCov W Sigma T *ᵥ ω.ofLp = (rnnCov W Sigma T) 0 0 := by
      simp [ω, dotProduct, Matrix.mulVec]
    rw [hdot, hdiag]
    exact intervalIntegral.integral_pos zero_lt_one
      (Real.continuous_exp.comp (by continuity)).continuousOn
      (fun s _ ↦ (Real.exp_pos _).le) ⟨0, left_mem_Icc.mpr zero_le_one, Real.exp_pos _⟩
  have hker : rnnCov W Sigma T *ᵥ ω.ofLp ≠ 0 :=
    mt (ker_rnnCov_iff_quad_eq_zero W Sigma hT ω).mp hcov_pos.ne'
  have hlim := tendsto_empiricalRisk_scale_u_b_eq W u Sigma hB hB_cont hT ω b hker x v hsep
  have hcard : (Finset.univ.filter fun i : Fin 2 ↦
      ⟪rnnMean W u T (x i), ω⟫ + b = 0).card = 1 := by
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦
        ⟪rnnMean W u T (x i), ω⟫ + b = 0) = {1} := by
      ext i; fin_cases i
      · simp [hinner0.ne']
      · simp [hinner1]
    rw [hfilt, Finset.card_singleton]
  dsimp only at hlim; rw [hcard] at hlim; norm_num at hlim
  exact ⟨hsep, hstrict0, by simpa [W, u, Sigma, b] using hlim, by norm_num⟩

/-- Verified boundary counterexample for Section 4.3 (`Theorem 4.2`): without the
normalization `‖ω‖₂ = 1` (allowing arbitrary `ω ≠ 0` with `|b| ≤ Θ`), sending `ω → 0` drives the
unnormalized stochastic loss to `0` (`inf_{ω ≠ 0} R̂ = 0`), strictly below the positive infimum
`Φ(-1) > 0` attained over `SignatureKernelCone` (`‖α‖_A = 1`). -/
theorem counterexample_kernel_cone_unnormalized :
    let W : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let hA : A.PosDef := Matrix.PosDef.one
    let T : ℝ := 1
    let Λ : ℝ := 1
    let Θ : ℝ := 1
    let x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin 1)) := 0
    let v : BinaryLabel := ⟨1, Or.inl rfl⟩
    (0 < standardGaussianCDF (-1)) ∧
    (∀ h ∈ SignatureKernelCone (r := 1) W A hA Λ Θ,
      standardGaussianCDF (-1) ≤ standardGaussianCDF (-v.1 * ⟪h, signatureFeatureMap T x⟫)) ∧
    (∀ k : ℕ,
      let ω_k : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ ((k + 1 : ℕ) : ℝ)⁻¹)
      ω_k ≠ 0 ∧ |(1 : ℝ)| ≤ Θ ∧ Matrix.spectralNorm (0 : Matrix (Fin 1) (Fin 1) ℝ) ≤ Λ ∧
      singleLoss W A T x v 0 ω_k 1 = standardGaussianCDF (-((k + 1 : ℕ) : ℝ))) ∧
    Tendsto (fun k : ℕ ↦
      singleLoss W A T x v 0 (WithLp.toLp 2 (fun _ ↦ ((k + 1 : ℕ) : ℝ)⁻¹)) 1)
      atTop (𝓝 0) := by
  intro W A hA T Λ Θ x v
  have hcdf_pos : 0 < standardGaussianCDF (-1) := by
    rw [standardGaussianCDF_def, TauCeti.Probability.cdf_gaussianReal_zero_one]
    have herf_lt : Real.erf (1 / √2) < 1 := Real.erf_lt_one _
    have herf_neg : Real.erf (-1 / √2) = -Real.erf (1 / √2) := by
      rw [show (-1 : ℝ) / √2 = -(1 / √2) by ring, Real.erf_neg]
    linarith
  have hmin_cone : hA.isHermitian.minEigenvalue = 1 := by
    have hle : hA.isHermitian.minEigenvalue ≤ 1 := by
      let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
      have hquad := hA.isHermitian.minEigenvalue_mul_dotProduct_le e0.ofLp
      have hdot : e0.ofLp ⬝ᵥ e0.ofLp = 1 := by simp [e0]
      have hdotA : e0.ofLp ⬝ᵥ A *ᵥ e0.ofLp = 1 := by simp [e0, A]
      rw [hdot, mul_one, hdotA] at hquad; exact hquad
    have hge : 1 ≤ hA.isHermitian.minEigenvalue := by
      obtain ⟨i, hi⟩ := hA.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
      have heig := hA.isHermitian.eigenvalues_eq i
      have hdot : (hA.isHermitian.eigenvectorBasis i).ofLp ⬝ᵥ
          A *ᵥ (hA.isHermitian.eigenvectorBasis i).ofLp = 1 := by
        have hsq : ‖hA.isHermitian.eigenvectorBasis i‖ ^ 2 = 1 := by
          rw [hA.isHermitian.eigenvectorBasis.orthonormal.1 i, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at hsq
        simpa [A, dotProduct, Real.norm_eq_abs, sq] using hsq
      rw [← hi, heig, star_trivial, hdot]; simp
    exact le_antisymm hle hge
  have hcone_lb : ∀ h ∈ SignatureKernelCone (r := 1) W A hA Λ Θ,
      standardGaussianCDF (-1) ≤ standardGaussianCDF (-v.1 * ⟪h, signatureFeatureMap T x⟫) := by
    rintro h ⟨u, α, β, _, hβΘ, _, rfl⟩
    have hmean0 : rnnMean W u T x = 0 := by
      ext i
      have hx0 : ∀ s : ℝ, pathExtend x s = 0 := fun s ↦ by
        by_cases hs : s ∈ Set.Icc (0 : ℝ) T
        · rw [pathExtend_of_mem _ hs]; rfl
        · exact pathExtend_of_notMem _ hs
      simp [rnnMean_apply, hx0]
    rw [inner_paramFeatureMap_signatureFeatureMap W u zero_le_one α β x, hmean0, inner_zero_right,
      zero_add]
    rw [hmin_cone, Real.sqrt_one, div_one] at hβΘ
    have harg_ge : (-1 : ℝ) ≤ -v.1 * β := by
      change (-1 : ℝ) ≤ -(1 : ℝ) * β; linarith [(le_abs_self β).trans hβΘ]
    exact strictMono_standardGaussianCDF.monotone harg_ge
  have hseq : ∀ k : ℕ,
      let ω_k : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ ((k + 1 : ℕ) : ℝ)⁻¹)
      ω_k ≠ 0 ∧ |(1 : ℝ)| ≤ Θ ∧ Matrix.spectralNorm (0 : Matrix (Fin 1) (Fin 1) ℝ) ≤ Λ ∧
      singleLoss W A T x v 0 ω_k 1 = standardGaussianCDF (-((k + 1 : ℕ) : ℝ)) := by
    intro k ω_k
    have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hω_nz : ω_k ≠ 0 := fun h0 ↦ by
      have h00 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) h0
      simp only [ω_k, PiLp.zero_apply] at h00
      exact (inv_ne_zero hk_pos.ne') h00
    have hsqrt : Real.sqrt (ω_k.ofLp ⬝ᵥ A *ᵥ ω_k.ofLp) = ((k + 1 : ℕ) : ℝ)⁻¹ := by
      have hquad : ω_k.ofLp ⬝ᵥ A *ᵥ ω_k.ofLp = (((k + 1 : ℕ) : ℝ)⁻¹) ^ 2 := by
        simp [ω_k, A, dotProduct, Matrix.mulVec, sq]
      rw [hquad, Real.sqrt_sq (inv_nonneg.mpr hk_pos.le)]
    have hloss : singleLoss W A T x v 0 ω_k 1 = standardGaussianCDF (-((k + 1 : ℕ) : ℝ)) := by
      have hmean0 : rnnMean W (0 : Matrix (Fin 1) (Fin 1) ℝ) T x = 0 := by
        ext i; simp [rnnMean_apply]
      rw [singleLoss, hmean0, inner_zero_left, zero_add, hsqrt]
      congr 1; change -(1 : ℝ) * (1 / ((k + 1 : ℕ) : ℝ)⁻¹) = -((k + 1 : ℕ) : ℝ)
      rw [div_inv_eq_mul]; ring
    exact ⟨hω_nz, by norm_num [Θ], by simp [Matrix.spectralNorm_zero, Λ], hloss⟩
  have htend : Tendsto (fun k : ℕ ↦
      singleLoss W A T x v 0 (WithLp.toLp 2 (fun _ ↦ ((k + 1 : ℕ) : ℝ)⁻¹)) 1)
      atTop (𝓝 0) := by
    have hrew : (fun k : ℕ ↦
        singleLoss W A T x v 0 (WithLp.toLp 2 (fun _ ↦ ((k + 1 : ℕ) : ℝ)⁻¹)) 1) =
        fun k : ℕ ↦ standardGaussianCDF (-((k + 1 : ℕ) : ℝ)) :=
      funext fun k ↦ (hseq k).2.2.2
    rw [hrew]
    exact tendsto_standardGaussianCDF_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  exact ⟨hcdf_pos, hcone_lb, hseq, htend⟩

/-- Positive definiteness of the 2D diagonal covariance matrix `rnnCov diag(1, 2) Sigma 1`. -/
theorem posDef_rnnCov_diag_1_2 :
    (rnnCov (Matrix.diagonal (![1, 2] : Fin 2 → ℝ))
      (Matrix.diagonal ![1, Real.sqrt (8 / (Real.exp 2 - 1))]) 1).PosDef := by
  have hexp2 : 1 < Real.exp 2 := by
    rw [← Real.exp_zero]; exact Real.exp_strictMono (by norm_num)
  have hlam : ∀ i : Fin 2,
      0 < (![1, Real.sqrt (8 / (Real.exp 2 - 1))] : Fin 2 → ℝ) i := by
    intro i; fin_cases i
    · norm_num
    · exact Real.sqrt_pos.mpr (div_pos (by norm_num) (sub_pos.mpr hexp2))
  have hdiag : (Matrix.diagonal ![1, Real.sqrt (8 / (Real.exp 2 - 1))]) =
      noiseMatrixOfOrthogonal 1 ![1, Real.sqrt (8 / (Real.exp 2 - 1))] 1 := by
    rw [noiseMatrixOfOrthogonal_def]; simp
  rw [hdiag]
  exact posDef_rnnCov_of_noiseMatrixOfOrthogonal (Matrix.diagonal ![1, 2]) 1
    ![1, Real.sqrt (8 / (Real.exp 2 - 1))] 1 zero_lt_one one_ne_zero hlam

/-- Verified strict-inequality counterexample for Section 4.3 (`Theorem 4.2`) under
normalized parameters `‖ω‖₂ = 1` (`rnnParamSet 2 1 1 1`): for `n = 2`, `r = 1`, `T = Θ = Λ = 1`,
non-scalar `W = diag(1, 2)` and `Sigma = diag(1, √(8 / (e² - 1)))` giving non-scalar covariance
`A = rnnCov W Sigma 1 = diag(1, 4)` (`λ_min(A) = 1`), and path
`x₀(s) = (3 - e)⁻¹ (1 - 2s)` (`v₀ = 1`), the cone infimum over `SignatureKernelCone` is strictly
smaller than the ERM infimum over `rnnParamSet 2 1 1 1`:
`inf_{C_{A, Λ, Θ}} ≤ Φ(-3/2) < Φ(-2/√3) ≤ inf_{P_{Θ, Λ}}`. -/
theorem counterexample_kernel_cone_normalized_strict
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω_p ∂P, Continuous (fun t ↦ B k t ω_p)) :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let Sigma : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.diagonal ![1, Real.sqrt (8 / (Real.exp 2 - 1))]
    let T : ℝ := 1
    let hT : 0 ≤ T := zero_le_one
    let hA : (rnnCov W Sigma T).PosDef := posDef_rnnCov_diag_1_2
    let x₀ : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin 1)) :=
      ⟨fun s ↦ (((3 - Real.exp 1)⁻¹ * (1 - 2 * s.1)) : ℝ) • EuclideanSpace.single 0 1,
        (continuous_const.mul (continuous_const.sub (continuous_const.mul
          continuous_subtype_val))).smul continuous_const⟩
    let x : Fin 1 → C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin 1)) := fun _ ↦ x₀
    let v : Fin 1 → BinaryLabel := fun _ ↦ ⟨1, Or.inl rfl⟩
    (∀ c : ℝ, rnnCov W Sigma T ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    sInf ((fun h : SignatureKernelHilbert 1 ↦
        (1 : ℝ)⁻¹ * ∑ i : Fin 1, standardGaussianCDF
          (-(v i).1 * ⟪h, signatureFeatureMap T (x i)⟫)) ''
        SignatureKernelCone W (rnnCov W Sigma T) hA 1 1) ≤
      standardGaussianCDF (-3 / 2) ∧
    standardGaussianCDF (-3 / 2) < standardGaussianCDF (-2 / Real.sqrt 3) ∧
    standardGaussianCDF (-2 / Real.sqrt 3) ≤
      sInf ((fun p : Matrix (Fin 2) (Fin 1) ℝ × EuclideanSpace ℝ (Fin 2) × ℝ ↦
        empiricalRisk P x v (globalClassifier W p.1 Sigma hB T hT p.2.1 p.2.2)) ''
        rnnParamSet 2 1 1 1) := by
  intro W Sigma T hT hA x₀ x v
  have hexp1_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hexp2_gt1 : 1 < Real.exp 2 := by
    rw [← Real.exp_zero]; exact Real.exp_strictMono (by norm_num)
  have hcov_diag : rnnCov W Sigma T = Matrix.diagonal ![1, 4] := by
    have hint_exp2 : ∫ s in (0 : ℝ)..1, Real.exp (2 * (1 - s)) = (Real.exp 2 - 1) / 2 := by
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ -(Real.exp (2 * (1 - t)) / 2))
            (Real.exp (2 * (1 - s))) s := fun s _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ 2 * (1 - t)) (-2) s := by
          simpa using ((hasDerivAt_id s).const_sub 1 |>.const_mul (2 : ℝ)).congr_deriv (by ring)
        exact ((h1.exp.div_const 2).neg).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_exp.comp (by continuity)).continuousOn.intervalIntegrable)]
      norm_num; ring
    have hmat (s : ℝ) :
        (NormedSpace.exp ((1 - s) • (W - 1)) : Matrix (Fin 2) (Fin 2) ℝ) *
          Sigma * Sigmaᵀ * (NormedSpace.exp ((1 - s) • (W - 1)) :
            Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
          Matrix.diagonal ![1, (8 / (Real.exp 2 - 1)) * Real.exp (2 * (1 - s))] := by
      have hexp_s : NormedSpace.exp ((1 - s) • (W - 1)) =
          Matrix.diagonal ![1, Real.exp (1 - s)] := exp_diag_1_2 (1 - s)
      rw [hexp_s]
      simp only [Sigma, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      congr 1; ext k; fin_cases k
      · simp
      · have hsq : Real.sqrt (8 / (Real.exp 2 - 1)) * Real.sqrt (8 / (Real.exp 2 - 1)) =
            8 / (Real.exp 2 - 1) := Real.mul_self_sqrt (by positivity)
        have hexp_sq : Real.exp (1 - s) * Real.exp (1 - s) = Real.exp (2 * (1 - s)) := by
          rw [← Real.exp_add]; ring_nf
        calc Real.exp (1 - s) * Real.sqrt (8 / (Real.exp 2 - 1)) *
              Real.sqrt (8 / (Real.exp 2 - 1)) * Real.exp (1 - s)
            = (Real.sqrt (8 / (Real.exp 2 - 1)) * Real.sqrt (8 / (Real.exp 2 - 1))) *
                (Real.exp (1 - s) * Real.exp (1 - s)) := by ring
          _ = 8 / (Real.exp 2 - 1) * Real.exp (2 * (1 - s)) := by rw [hsq, hexp_sq]
    ext i j
    simp only [rnnCov_apply, T, hmat]
    fin_cases i <;> fin_cases j <;> simp only [Matrix.diagonal_apply]
    · simp [intervalIntegral.integral_const]
    · simp
    · simp
    · simp only [↓reduceIte]; change ∫ s in (0 : ℝ)..1,
        (8 / (Real.exp 2 - 1)) * Real.exp (2 * (1 - s)) = 4
      rw [intervalIntegral.integral_const_mul, hint_exp2]
      have hne : Real.exp 2 - 1 ≠ 0 := (sub_pos.mpr hexp2_gt1).ne'
      field_simp; norm_num
  have hA_nscalar : ∀ c : ℝ, rnnCov W Sigma T ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro c hc
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hc
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hc
    rw [hcov_diag] at h00 h11; simp at h00 h11; linarith
  have hmin_eq : hA.isHermitian.minEigenvalue = 1 := by
    have hle : hA.isHermitian.minEigenvalue ≤ 1 := by
      let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      have hquad := hA.isHermitian.minEigenvalue_mul_dotProduct_le e0.ofLp
      have hdot : e0.ofLp ⬝ᵥ e0.ofLp = 1 := by simp [e0]
      have hquad_rhs : e0.ofLp ⬝ᵥ rnnCov W Sigma T *ᵥ e0.ofLp = 1 := by
        rw [hcov_diag]; simp [e0, dotProduct, Matrix.mulVec]
      rw [hdot, mul_one, hquad_rhs] at hquad; exact hquad
    have hge : 1 ≤ hA.isHermitian.minEigenvalue := by
      obtain ⟨i, hi⟩ := hA.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
      have heig := hA.isHermitian.eigenvalues_eq i
      let vi := hA.isHermitian.eigenvectorBasis i
      have hdot : vi.ofLp ⬝ᵥ vi.ofLp = 1 := by
        have hsq : ‖vi‖ ^ 2 = 1 := by rw [hA.isHermitian.eigenvectorBasis.orthonormal.1 i, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at hsq
        simpa [dotProduct, Real.norm_eq_abs, sq] using hsq
      have hquad : vi.ofLp ⬝ᵥ rnnCov W Sigma T *ᵥ vi.ofLp =
          vi.ofLp 0 ^ 2 + 4 * vi.ofLp 1 ^ 2 := by
        rw [hcov_diag]; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      have hdot2 : vi.ofLp 0 ^ 2 + vi.ofLp 1 ^ 2 = 1 := by
        simpa [dotProduct, Fin.sum_univ_two, sq] using hdot
      rw [← hi, heig, star_trivial]
      change 1 ≤ RCLike.re (vi.ofLp ⬝ᵥ rnnCov W Sigma T *ᵥ vi.ofLp)
      simp only [RCLike.re_to_real]
      linarith [sq_nonneg (vi.ofLp 1)]
    exact le_antisymm hle hge
  have hmean_eq (u : Matrix (Fin 2) (Fin 1) ℝ) :
      rnnMean W u T x₀ = WithLp.toLp 2 ![0, u 1 0] := by
    have hint0 : ∫ s in (0 : ℝ)..1, (1 - 2 * s) = 0 := by
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t - t ^ 2) (1 - 2 * s) s :=
        fun s _ ↦ ((hasDerivAt_id s).sub ((hasDerivAt_id s).pow 2)).congr_deriv (by
          dsimp; ring)
      have hint : IntervalIntegrable (fun s : ℝ ↦ 1 - 2 * s) volume 0 1 :=
        (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; norm_num
    have hint1 : ∫ s in (0 : ℝ)..1, Real.exp (1 - s) * (1 - 2 * s) = 3 - Real.exp 1 := by
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ (2 * t + 1) * Real.exp (1 - t))
            (Real.exp (1 - s) * (1 - 2 * s)) s := fun s _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t + 1) 2 s := by
          simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).add_const 1
        have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (1 - t)) (-Real.exp (1 - s)) s :=
          ((hasDerivAt_id s).const_sub (1 : ℝ)).exp.congr_deriv (by simp)
        exact (h1.mul h2).congr_deriv (by ring)
      have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (1 - s) * (1 - 2 * s)) volume 0 1 :=
        ((Real.continuous_exp.comp (by continuity)).mul
          (continuous_const.sub (continuous_const.mul
            continuous_id))).continuousOn.intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; norm_num
    have hx_c (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
        (pathExtend x₀ s).ofLp 0 = (3 - Real.exp 1)⁻¹ * (1 - 2 * s) := by
      rw [pathExtend_of_mem _ hs]; simp [x₀, EuclideanSpace.single]
    ext i
    fin_cases i
    · have hm0 : (rnnMean W u T x₀).ofLp 0 = 0 := by
        rw [rnnMean_apply]
        have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
            (NormedSpace.exp ((1 - s) • (W - 1)) *ᵥ (u *ᵥ (pathExtend x₀ s).ofLp)) 0 =
              (u 0 0 * (3 - Real.exp 1)⁻¹) * (1 - 2 * s) := fun s hs ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hs
          simp [W, exp_diag_1_2 (1 - s), Matrix.mulVec, dotProduct, Fin.sum_univ_two, hx_c s hs]
          ring
        change ∫ s in (0 : ℝ)..1,
            (NormedSpace.exp ((1 - s) • (W - 1)) *ᵥ (u *ᵥ (pathExtend x₀ s).ofLp)) 0 = 0
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, hint0,
          mul_zero]
      exact hm0
    · have hm1 : (rnnMean W u T x₀).ofLp 1 = u 1 0 := by
        rw [rnnMean_apply]
        have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
            (NormedSpace.exp ((1 - s) • (W - 1)) *ᵥ (u *ᵥ (pathExtend x₀ s).ofLp)) 1 =
              (u 1 0 * (3 - Real.exp 1)⁻¹) * (Real.exp (1 - s) * (1 - 2 * s)) := fun s hs ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hs
          simp [W, exp_diag_1_2 (1 - s), Matrix.mulVec, dotProduct, Fin.sum_univ_two, hx_c s hs]
          ring
        change ∫ s in (0 : ℝ)..1,
            (NormedSpace.exp ((1 - s) • (W - 1)) *ᵥ (u *ᵥ (pathExtend x₀ s).ofLp)) 1 = u 1 0
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, hint1]
        have hne : 3 - Real.exp 1 ≠ 0 := (sub_pos.mpr hexp1_lt3).ne'
        field_simp
      exact hm1
  have hcone_ub :
      sInf ((fun h : SignatureKernelHilbert 1 ↦
        (1 : ℝ)⁻¹ * ∑ i : Fin 1, standardGaussianCDF
          (-(v i).1 * ⟪h, signatureFeatureMap T (x i)⟫)) ''
        SignatureKernelCone W (rnnCov W Sigma T) hA 1 1) ≤
      standardGaussianCDF (-3 / 2) := by
    let u_c : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let α_c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 2]
    have hu_norm : Matrix.spectralNorm u_c ≤ 1 := by
      rw [Matrix.spectralNorm_eq_l2OpNorm]
      open scoped Matrix.Norms.L2Operator in
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
      change ‖WithLp.toLp 2 (u_c *ᵥ y.ofLp)‖ ≤ 1 * ‖y‖
      rw [one_mul, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg y)]
      refine Real.sqrt_le_sqrt ?_
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, dotProduct, u_c]
    have hαA : α_c.ofLp ⬝ᵥ rnnCov W Sigma T *ᵥ α_c.ofLp = 1 := by
      rw [hcov_diag]; simp [α_c, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num
    have hmem : paramFeatureMap W u_c α_c 1 ∈
        SignatureKernelCone (r := 1) W (rnnCov W Sigma T) hA 1 1 :=
      ⟨u_c, α_c, 1, hu_norm, by simp [hmin_eq], hαA, rfl⟩
    have hval :
        (1 : ℝ)⁻¹ * ∑ i : Fin 1, standardGaussianCDF
          (-(v i).1 * ⟪paramFeatureMap W u_c α_c 1, signatureFeatureMap T (x i)⟫) =
        standardGaussianCDF (-3 / 2) := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        inv_one, one_mul, x, v]
      rw [inner_paramFeatureMap_signatureFeatureMap W u_c hT α_c 1 x₀, hmean_eq u_c]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, α_c, u_c]
      ring_nf
    have hbdd : BddBelow ((fun h : SignatureKernelHilbert 1 ↦
        (1 : ℝ)⁻¹ * ∑ i : Fin 1, standardGaussianCDF
          (-(v i).1 * ⟪h, signatureFeatureMap T (x i)⟫)) ''
        SignatureKernelCone W (rnnCov W Sigma T) hA 1 1) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨_, _, rfl⟩
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ standardGaussianCDF_nonneg _)
    rw [← hval]
    exact csInf_le hbdd ⟨_, hmem, rfl⟩
  have hstrict_cdf : standardGaussianCDF (-3 / 2) < standardGaussianCDF (-2 / Real.sqrt 3) := by
    refine strictMono_standardGaussianCDF ?_
    have hlt : 2 / Real.sqrt 3 < 3 / 2 := by
      rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
      have hs : 4 < 3 * Real.sqrt 3 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
      linarith
    linarith [neg_lt_neg hlt, show (-3 : ℝ) / 2 = -(3 / 2) by ring,
      show (-2 : ℝ) / Real.sqrt 3 = -(2 / Real.sqrt 3) by ring]
  have hparam_lb :
      standardGaussianCDF (-2 / Real.sqrt 3) ≤
      sInf ((fun p : Matrix (Fin 2) (Fin 1) ℝ × EuclideanSpace ℝ (Fin 2) × ℝ ↦
        empiricalRisk P x v (globalClassifier W p.1 Sigma hB T hT p.2.1 p.2.2)) ''
        rnnParamSet 2 1 1 1) := by
    have := hB.isProbabilityMeasure
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hne : (rnnParamSet 2 1 1 1).Nonempty :=
      ⟨⟨0, e0, 0⟩, ⟨by simp [e0], by norm_num, by simp [Matrix.spectralNorm_zero]⟩⟩
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨⟨u, ω, b⟩, ⟨hω1, hb1, hu1⟩, rfl⟩
    dsimp only
    have hω_nz : ω ≠ 0 := fun h0 ↦ by simp [h0] at hω1
    have hω_lp : ω.ofLp ≠ 0 := fun h0 ↦ hω_nz (WithLp.ofLp_injective 2 h0)
    have hker : rnnCov W Sigma T *ᵥ ω.ofLp ≠ 0 :=
      mt (ker_rnnCov_iff_quad_eq_zero W Sigma hT ω).mp (hA.dotProduct_mulVec_pos hω_lp).ne'
    have hu10 : |u 1 0| ≤ 1 := by
      let y1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
      have hy1 : ‖y1‖ = 1 := by simp [y1]
      have hnorm := Matrix.norm_toEuclideanLin_le_spectralNorm u y1
      have hpi := (PiLp.norm_apply_le (WithLp.toLp 2 (u *ᵥ y1.ofLp)) 1).trans hnorm
      have hcol : (u *ᵥ y1.ofLp) 1 = u 1 0 := by simp [y1, Matrix.mulVec, dotProduct]
      rw [PiLp.toLp_apply, hcol, Real.norm_eq_abs, hy1, mul_one] at hpi
      exact hpi.trans hu1
    have hω_sq : ω.ofLp 0 ^ 2 + ω.ofLp 1 ^ 2 = 1 := by
      have hsq : ‖ω‖ ^ 2 = 1 := by rw [hω1, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hsq
    have hquad_eq : ω.ofLp ⬝ᵥ rnnCov W Sigma T *ᵥ ω.ofLp = 1 + 3 * ω.ofLp 1 ^ 2 := by
      rw [hcov_diag]; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; linarith
    have hs_pos : 0 < Real.sqrt (1 + 3 * ω.ofLp 1 ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hnum_le : u 1 0 * ω.ofLp 1 + b ≤ |ω.ofLp 1| + 1 := by
      have h1 : u 1 0 * ω.ofLp 1 ≤ |ω.ofLp 1| :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hu10)
      linarith [(le_abs_self b).trans hb1]
    have hcs : (|ω.ofLp 1| + 1) / Real.sqrt (1 + 3 * ω.ofLp 1 ^ 2) ≤ 2 / Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ |ω.ofLp 1| + 1),
        ← Real.sqrt_div (sq_nonneg _), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.sqrt_div (by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_abs (ω.ofLp 1), sq_nonneg (3 * |ω.ofLp 1| - 1)]
    rw [empiricalRisk_eq_sum]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, x, v]
    rw [stochasticLoss_globalClassifier_eq W u Sigma hB hB_cont hT ω b x₀ _ hker, hmean_eq u]
    have h1_mul : ∀ y : ℝ, ((1 : ℕ) : ℝ)⁻¹ * y = y := fun y ↦ by norm_num
    rw [h1_mul]
    refine strictMono_standardGaussianCDF.monotone ?_
    have hinn : ⟪WithLp.toLp 2 ![0, u 1 0], ω⟫ = u 1 0 * ω.ofLp 1 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]
    rw [hinn, hquad_eq]
    have hdiv_le : (u 1 0 * ω.ofLp 1 + b) / Real.sqrt (1 + 3 * ω.ofLp 1 ^ 2) ≤
        (|ω.ofLp 1| + 1) / Real.sqrt (1 + 3 * ω.ofLp 1 ^ 2) :=
      div_le_div_of_nonneg_right hnum_le hs_pos.le
    have hneg_le : -(2 / Real.sqrt 3) ≤
        -((u 1 0 * ω.ofLp 1 + b) / Real.sqrt (1 + 3 * ω.ofLp 1 ^ 2)) :=
      neg_le_neg (hdiv_le.trans hcs)
    simpa [neg_div] using hneg_le
  exact ⟨hA_nscalar, hcone_ub, hstrict_cdf, hparam_lb⟩

/-- Intended-domain joint non-vacuity witness on `n = 2, r = 2, d = 2, T = 1` using the canonical
2D glued Wiener process `piGluedWienerProcess (Fin 2)` on `piGluedWienerMeasure (Fin 2)`, non-scalar
dynamics `W = diag(1, 2)`, anisotropic noise `Sigma = noiseMatrixOfOrthogonal (1/2) ![1, 2] 1`,
and two nonzero continuous paths with `+1` and `-1` labels. -/
theorem exists_nondegenerate_rnn_learning_witness :
    let Ω := Fin 2 → ℕ → C(unitInterval, ℝ)
    let P : Measure Ω := piGluedWienerMeasure (Fin 2)
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let Sigma : Matrix (Fin 2) (Fin 2) ℝ := noiseMatrixOfOrthogonal (1 / 2) ![1, 2] 1
    let T : ℝ := 1
    let x : Fin 2 → C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin 2)) :=
      ![ContinuousMap.const _ (WithLp.toLp 2 ![1, 0]),
        ContinuousMap.const _ (WithLp.toLp 2 ![-1, 0])]
    let v : Fin 2 → BinaryLabel := ![⟨1, Or.inl rfl⟩, ⟨-1, Or.inr rfl⟩]
    let u : Matrix (Fin 2) (Fin 2) ℝ := 1
    let ω : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let b : ℝ := 0
    (∀ c : ℝ, W ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    (∀ c : ℝ, Sigma ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    (rnnCov W Sigma T).PosDef ∧
    (x 0 ≠ 0 ∧ x 1 ≠ 0) ∧
    (∀ i : Fin 2, x i ∈ pathL2Ball 2 T 1 ∧ x i ∈ pathL1Ball 2 T 1) ∧
    (partialSignature T (x 0) ≠ partialSignature T (x 1)) ∧
    ((u, ω, b) ∈ rnnParamSet 2 2 1 1) ∧
    (∀ i : Fin 2, 0 < (v i).1 * (⟪rnnMean W u T (x i), ω⟫ + b)) ∧
    (0 < empiricalRisk P x v
        (globalClassifier W u Sigma (isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2))
          T zero_le_one ω b) ∧
      empiricalRisk P x v
        (globalClassifier W u Sigma (isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2))
          T zero_le_one ω b) < 1 / 2) := by
  intro Ω P W Sigma T x v u ω b
  have hB := isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2)
  have hB_cont := (isIndepBrownian_piGluedWienerProcess (Fin 2)).ae_continuous
  have hW_nscalar : ∀ c : ℝ, W ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro c hc
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hc
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hc
    simp [W] at h00 h11; linarith
  have hSigma_nscalar : ∀ c : ℝ, Sigma ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro c hc
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hc
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hc
    dsimp only [Sigma] at h00 h11; rw [noiseMatrixOfOrthogonal_def] at h00 h11
    simp at h00 h11; linarith
  have hA : (rnnCov W Sigma T).PosDef :=
    posDef_rnnCov_of_noiseMatrixOfOrthogonal W (1 / 2) ![1, 2] 1 zero_lt_one (by norm_num)
      fun i ↦ by fin_cases i <;> norm_num
  have hx_ne : x 0 ≠ 0 ∧ x 1 ≠ 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      · have h0 := congrArg (fun f : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin 2)) ↦
          (f ⟨0, left_mem_Icc.mpr zero_le_one⟩).ofLp 0) h
        simp [x] at h0
  have hx_balls : ∀ i : Fin 2, x i ∈ pathL2Ball 2 T 1 ∧ x i ∈ pathL1Ball 2 T 1 := by
    intro i
    have hnorm_on : ∀ s ∈ Set.uIcc (0 : ℝ) T, ‖pathExtend (x i) s‖ = 1 := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      rw [pathExtend_of_mem _ hs, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      fin_cases i
      · have hx0 : (x 0 ⟨s, hs⟩).ofLp 0 = 1 := rfl
        have hx1 : (x 0 ⟨s, hs⟩).ofLp 1 = 0 := rfl
        simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        erw [hx0, hx1]; norm_num
      · have hx0 : (x 1 ⟨s, hs⟩).ofLp 0 = -1 := rfl
        have hx1 : (x 1 ⟨s, hs⟩).ofLp 1 = 0 := rfl
        simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        erw [hx0, hx1]; norm_num
    rw [mem_pathL2Ball, mem_pathL1Ball]
    have hint1 : ∫ s in (0 : ℝ)..T, ‖pathExtend (x i) s‖ = 1 := by
      rw [intervalIntegral.integral_congr hnorm_on]; simp [T]
    have hint2 : ∫ s in (0 : ℝ)..T, ‖pathExtend (x i) s‖ ^ 2 = 1 := by
      rw [intervalIntegral.integral_congr fun s hs ↦ by rw [hnorm_on s hs, one_pow]]; simp [T]
    rw [hint1, hint2, Real.sqrt_one]; exact ⟨le_rfl, le_rfl⟩
  have hsig_ne : partialSignature T (x 0) ≠ partialSignature T (x 1) := by
    intro h
    have heq := injective_partialSignature (r := 2) zero_lt_one h
    have h0 := congrArg (fun f : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin 2)) ↦
      (f ⟨0, left_mem_Icc.mpr zero_le_one⟩).ofLp 0) heq
    simp [x] at h0; norm_num at h0
  have hp_mem : (u, ω, b) ∈ rnnParamSet 2 2 1 1 := by
    rw [mem_rnnParamSet]
    have hω_norm : ‖ω‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      simp [ω, Fin.sum_univ_two]
    exact ⟨hω_norm, by simp [b],
      (spectralNorm_pow_le_kc (1 : Matrix (Fin 2) (Fin 2) ℝ) 0).trans_eq (by simp)⟩
  have hmean0 : ⟪rnnMean W u T (x 0), ω⟫ + b = 1 := by
    have hm0 : (rnnMean W u T (x 0)).ofLp 0 = 1 := by
      rw [rnnMean_apply]
      have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) T,
          (NormedSpace.exp ((T - s) • (W - 1)) *ᵥ (u *ᵥ (pathExtend (x 0) s).ofLp)) 0 = 1 := by
        intro s hs; rw [Set.uIcc_of_le zero_le_one] at hs
        have hT1 : T = 1 := rfl
        have hexp_s :
            NormedSpace.exp ((T - s) • (W - 1)) = Matrix.diagonal ![1, Real.exp (1 - s)] := by
          simpa [W, hT1] using exp_diag_1_2 (1 - s)
        rw [hexp_s, pathExtend_of_mem _ hs]
        have hx0s : (x 0 ⟨s, hs⟩).ofLp 0 = 1 := rfl
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, u, hx0s]
      rw [intervalIntegral.integral_congr hcongr]; simp [T]
    have hdot : ⟪rnnMean W u T (x 0), ω⟫ = (rnnMean W u T (x 0)).ofLp 0 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, ω]
    rw [hdot, hm0]; simp [b]
  have hmean1 : ⟪rnnMean W u T (x 1), ω⟫ + b = -1 := by
    have hm1 : (rnnMean W u T (x 1)).ofLp 0 = -1 := by
      rw [rnnMean_apply]
      have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) T,
          (NormedSpace.exp ((T - s) • (W - 1)) *ᵥ (u *ᵥ (pathExtend (x 1) s).ofLp)) 0 = -1 := by
        intro s hs; rw [Set.uIcc_of_le zero_le_one] at hs
        have hT1 : T = 1 := rfl
        have hexp_s :
            NormedSpace.exp ((T - s) • (W - 1)) = Matrix.diagonal ![1, Real.exp (1 - s)] := by
          simpa [W, hT1] using exp_diag_1_2 (1 - s)
        rw [hexp_s, pathExtend_of_mem _ hs]
        have hx1s : (x 1 ⟨s, hs⟩).ofLp 0 = -1 := rfl
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, u, hx1s]
      rw [intervalIntegral.integral_congr hcongr]; simp [T]
    have hdot : ⟪rnnMean W u T (x 1), ω⟫ = (rnnMean W u T (x 1)).ofLp 0 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, ω]
    rw [hdot, hm1]; simp [b]
  have hsep : ∀ i : Fin 2, 0 < (v i).1 * (⟪rnnMean W u T (x i), ω⟫ + b) := by
    intro i; fin_cases i
    · change 0 < (1 : ℝ) * (⟪rnnMean W u T (x 0), ω⟫ + b); rw [hmean0]; norm_num
    · change 0 < (-1 : ℝ) * (⟪rnnMean W u T (x 1), ω⟫ + b); rw [hmean1]; norm_num
  have hω_ne : ω ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h0
    simp [ω] at h00
  have hrisk_pos :
      0 < empiricalRisk P x v (globalClassifier W u Sigma hB T zero_le_one ω b) :=
    empiricalRisk_globalClassifier_pos_of_posDef W u Sigma hB hB_cont zero_le_one ω b x v
      hA hω_ne (by decide)
  have hω_lp : ω.ofLp ≠ 0 := fun h ↦ hω_ne (WithLp.ofLp_injective 2 h)
  have hquad_pos : 0 < ω.ofLp ⬝ᵥ rnnCov W Sigma T *ᵥ ω.ofLp := hA.dotProduct_mulVec_pos hω_lp
  have hker : rnnCov W Sigma T *ᵥ ω.ofLp ≠ 0 :=
    mt (ker_rnnCov_iff_quad_eq_zero W Sigma zero_le_one ω).mp hquad_pos.ne'
  have hs_pos : 0 < Real.sqrt (ω.ofLp ⬝ᵥ rnnCov W Sigma T *ᵥ ω.ofLp) :=
    Real.sqrt_pos.mpr hquad_pos
  have hloss_lt : ∀ i : Fin 2,
      stochasticLoss P (globalClassifier W u Sigma hB T zero_le_one ω b (x i)) (v i) < 1 / 2 := by
    intro i; dsimp only [T]
    rw [stochasticLoss_globalClassifier_eq W u Sigma hB hB_cont zero_le_one ω b (x i) (v i) hker,
      ← standardGaussianCDF_zero]
    have hneg : -((v i).1 * ((⟪rnnMean W u 1 (x i), ω⟫ + b) /
        Real.sqrt (ω.ofLp ⬝ᵥ rnnCov W Sigma 1 *ᵥ ω.ofLp))) < 0 := by
      rw [neg_lt_zero, ← mul_div_assoc]
      exact div_pos (by simpa only [T] using hsep i) (by simpa only [T] using hs_pos)
    simpa [neg_div, mul_div_assoc] using strictMono_standardGaussianCDF hneg
  have hrisk_lt :
      empiricalRisk P x v (globalClassifier W u Sigma hB T zero_le_one ω b) < 1 / 2 := by
    have hsum_lt :
        (∑ i : Fin 2,
          stochasticLoss P (globalClassifier W u Sigma hB T zero_le_one ω b (x i)) (v i)) < 1 := by
      rw [Fin.sum_univ_two]; linarith [hloss_lt 0, hloss_lt 1]
    calc empiricalRisk P x v (globalClassifier W u Sigma hB T zero_le_one ω b)
        = (2 : ℝ)⁻¹ * ∑ i : Fin 2,
            stochasticLoss P (globalClassifier W u Sigma hB T zero_le_one ω b (x i)) (v i) := by
          rw [empiricalRisk_eq_sum]; norm_num
      _ < (2 : ℝ)⁻¹ * 1 := mul_lt_mul_of_pos_left hsum_lt (by norm_num)
      _ = 1 / 2 := by norm_num
  exact ⟨hW_nscalar, hSigma_nscalar, hA, hx_ne, hx_balls, hsig_ne, hp_mem, hsep,
    ⟨hrisk_pos, hrisk_lt⟩⟩

end GradientsAndCounterexamples

end Papers.arxiv_2108_03090

end
