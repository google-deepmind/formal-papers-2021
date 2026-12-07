module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hüseyin Talha Şenyaşa and Gökhan Torun, "Golden states in resource theory of superposition",
arXiv:2111.05690 (v2), https://arxiv.org/abs/2111.05690, Phys. Rev. A 105, 042410 (2022),
DOI: 10.1103/PhysRevA.105.042410. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2111_05690.NecessaryCondition
public import TauCeti.Analysis.Matrix.Entropy

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Resource Monotones and Constant-Trace Condition in Superposition

Formalizes the $l_1$-norm of superposition (`l1Superposition`), the Umegaki relative entropy of
superposition (`relativeEntropyOfSuperposition`), their universal upper bounds `(d - 1) / λ_min(G)`
and `ln (d / λ_min(G))`, their attainment by states satisfying Proposition 1, their orthonormal
limits `d - 1` and `ln d`, and the constant-trace condition `Tr(|ψ⟩⟨ψ| σ) = λ_min(G) / d` on all
superposition-free states `σ ∈ F`.

## Main declarations

- $l_1$-norm of superposition: `l1Superposition`, `l1Superposition_rankOne`,
  `l1Superposition_rankOne_eq_sq_sub`, `l1Superposition_rankOne_le`,
  `l1Superposition_rankOne_eq_of_prop1`, `l1Superposition_orthonormal_eq`.
- Constant-trace condition: `constant_trace_rankOne_of_prop1`, `constant_trace_free_of_prop1`.
- Relative entropy of superposition: `relativeEntropyOfSuperposition`,
  `relativeEntropyOfSuperposition_def`, `relativeEntropyOfSuperposition_le_of_isFree`,
  `relativeEntropyOfSuperposition_le`, `relativeEntropyOfSuperposition_rankOne_eq_of_prop1`,
  `relativeEntropyOfSuperposition_orthonormal_eq`.

## Source correspondence

Formalizes the $l_1$-norm and relative-entropy bounds and attainment (Section III, line 393) and
the constant-trace condition (Section IV.A, lines 441–445; Section IV.C, lines 668–672) of
`arXiv:2111.05690v2`.

## Formalization Notes

None.
-/

@[expose] public section

open Module
open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2111_05690

private lemma star_mul_self_eq_ofReal_norm_sq (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have h : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.conj_mul, ← RCLike.ofReal_pow]
    rfl
  exact h

section MonotonesAndConstantTrace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
variable {d : ℕ}

/-- The $l_1$-norm of superposition `∑ i ≠ j, ‖⟪c_i^⊥, ρ (c_j^⊥)⟫_ℂ‖` of `ρ` with respect to `c`.
-/
noncomputable def l1Superposition (c : Fin d → H) (hc_li : LinearIndependent ℂ c)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤) (ρ : H →ₗ[ℂ] H) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d,
    if i ≠ j then ‖⟪dualBasis c hc_li hc_span i, ρ (dualBasis c hc_li hc_span j)⟫_ℂ‖ else 0

/-- Evaluation of `l1Superposition` on a pure-state rank-one operator `|ketVec c φ⟩⟨ketVec c φ|`. -/
theorem l1Superposition_rankOne (c : Fin d → H) (hc_li : LinearIndependent ℂ c)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤) (φ : Fin d → ℂ) :
    l1Superposition c hc_li hc_span
        (InnerProductSpace.rankOne ℂ (ketVec c φ) (ketVec c φ) : H →ₗ[ℂ] H) =
      ∑ i : Fin d, ∑ j : Fin d, if i ≠ j then ‖φ i‖ * ‖φ j‖ else 0 := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp [inner_smul_right, norm_inner_symm, mul_comm]

/-- Off-diagonal expansion of `l1Superposition` on `|ketVec c φ⟩⟨ketVec c φ|`. -/
theorem l1Superposition_rankOne_eq_sq_sub (c : Fin d → H) (hc_li : LinearIndependent ℂ c)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤) (φ : Fin d → ℂ) :
    l1Superposition c hc_li hc_span
        (InnerProductSpace.rankOne ℂ (ketVec c φ) (ketVec c φ) : H →ₗ[ℂ] H) =
      (∑ i : Fin d, ‖φ i‖) ^ 2 - ∑ i : Fin d, ‖φ i‖ ^ 2 := by
  rw [l1Superposition_rankOne, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  refine eq_sub_of_add_eq (by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have herase := Finset.add_sum_erase Finset.univ (fun j ↦ ‖φ i‖ * ‖φ j‖) (Finset.mem_univ i)
    rw [← sq, show (∑ j ∈ Finset.univ.erase i, ‖φ i‖ * ‖φ j‖) =
        ∑ j : Fin d, if i ≠ j then ‖φ i‖ * ‖φ j‖ else 0 from by
      rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext j; simp [ne_comm]) fun _ _ ↦ rfl]
      at herase
    linarith)

/-- Upper bound `l1Superposition(|ketVec c φ⟩⟨ketVec c φ|) ≤ (d - 1) / λ_min(G)` for unit states. -/
theorem l1Superposition_rankOne_le [NeZero d] (c : Fin d → H) (hc_li : LinearIndependent ℂ c)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤) {φ : Fin d → ℂ} (hφ : ‖ketVec c φ‖ = 1) :
    l1Superposition c hc_li hc_span
        (InnerProductSpace.rankOne ℂ (ketVec c φ) (ketVec c φ) : H →ₗ[ℂ] H) ≤
      (d - 1 : ℝ) / (isHermitian_superpositionGramMatrix c).minEigenvalue := by
  rw [l1Superposition_rankOne_eq_sq_sub, div_eq_mul_inv]
  have hcs : (∑ i : Fin d, ‖φ i‖) ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, ‖φ i‖ ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin d ↦ ‖φ i‖)
  have hnorm_le := (posDef_superpositionGramMatrix c hc_li).sum_norm_sq_le_inv_minEigenvalue
    ((norm_ketVec_eq_one_iff c φ).mp hφ)
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 :=
    sub_nonneg.mpr (by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d))
  have hmul := mul_le_mul_of_nonneg_left hnorm_le hd1
  linarith

/-- Attainment of the $l_1$-norm of superposition upper bound `(d - 1) / λ_min(G)` by any state
satisfying the necessary eigenvector and uniform majorization conditions. -/
theorem l1Superposition_rankOne_eq_of_prop1 [NeZero d] (c : Fin d → H)
    (hc_li : LinearIndependent ℂ c) (hc_span : Submodule.span ℂ (Set.range c) = ⊤)
    {ψ : Fin d → ℂ}
    (heig : superpositionGramMatrix c *ᵥ ψ =
      ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • ψ)
    (hmaj : ∀ i : Fin d, majorizationVec (superpositionGramMatrix c) ψ i = 1 / (d : ℂ)) :
    l1Superposition c hc_li hc_span
        (InnerProductSpace.rankOne ℂ (ketVec c ψ) (ketVec c ψ) : H →ₗ[ℂ] H) =
      (d - 1 : ℝ) / (isHermitian_superpositionGramMatrix c).minEigenvalue := by
  rw [l1Superposition_rankOne_eq_sq_sub]
  set μ : ℝ := (isHermitian_superpositionGramMatrix c).minEigenvalue
  have hμ_pos : 0 < μ := (posDef_superpositionGramMatrix c hc_li).minEigenvalue_pos
  have hnorm_sq : ∀ i : Fin d, ‖ψ i‖ ^ 2 = 1 / ((d : ℝ) * μ) :=
    corollary1_norm_sq_eq hc_li heig hmaj
  have hnorm : ∀ i : Fin d, ‖ψ i‖ = Real.sqrt (1 / ((d : ℝ) * μ)) := fun i ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (ψ i)), hnorm_sq i]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hsum1 : (∑ i : Fin d, ‖ψ i‖) ^ 2 = (d : ℝ) / μ := by
    simp_rw [hnorm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
      Real.sq_sqrt (div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg d) hμ_pos.le))]
    field_simp
  have hsum2 : ∑ i : Fin d, ‖ψ i‖ ^ 2 = 1 / μ := by
    simp_rw [hnorm_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [hsum1, hsum2, sub_div]

/-- Orthonormal limit of the $l_1$-norm of superposition: when `c` is orthonormal, any
minimum-eigenvalue eigenvector with uniform majorization vector `1 / d` attains `d - 1`. -/
theorem l1Superposition_orthonormal_eq [NeZero d] (c : Fin d → H) (hc_ortho : Orthonormal ℂ c)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤) {ψ : Fin d → ℂ}
    (heig : superpositionGramMatrix c *ᵥ ψ =
      ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • ψ)
    (hmaj : ∀ i : Fin d, majorizationVec (superpositionGramMatrix c) ψ i = 1 / (d : ℂ)) :
    l1Superposition c hc_ortho.linearIndependent hc_span
        (InnerProductSpace.rankOne ℂ (ketVec c ψ) (ketVec c ψ) : H →ₗ[ℂ] H) =
      (d - 1 : ℝ) := by
  rw [l1Superposition_rankOne_eq_of_prop1 c hc_ortho.linearIndependent hc_span heig hmaj,
    (corollary1_orthonormal_limit hc_ortho heig hmaj).1, div_one]

/-- Constant-trace overlap with pure basis states: for any `ψ` satisfying the necessary eigenvector
and uniform majorization conditions, `Tr(|ketVec c ψ⟩⟨ketVec c ψ| |c_i⟩⟨c_i|) = λ_min(G) / d`. -/
theorem constant_trace_rankOne_of_prop1 [NeZero d] {c : Fin d → H}
    (hc_li : LinearIndependent ℂ c) {ψ : Fin d → ℂ}
    (heig : superpositionGramMatrix c *ᵥ ψ =
      ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • ψ)
    (hmaj : ∀ i : Fin d, majorizationVec (superpositionGramMatrix c) ψ i = 1 / (d : ℂ))
    (i : Fin d) :
    LinearMap.trace ℂ H
        ((InnerProductSpace.rankOne ℂ (ketVec c ψ) (ketVec c ψ) : H →ₗ[ℂ] H) *
          (InnerProductSpace.rankOne ℂ (c i) (c i) : H →ₗ[ℂ] H)) =
      (((isHermitian_superpositionGramMatrix c).minEigenvalue / (d : ℝ) : ℝ) : ℂ) := by
  rw [QuantumInformation.trace_mul_rankOne_self]
  simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_smul_right]
  have hinner : ⟪c i, ketVec c ψ⟫_ℂ =
      ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) * ψ i := by
    rw [ketVec_def, inner_sum]
    have hmul : (∑ j : Fin d, ⟪c i, ψ j • c j⟫_ℂ) = (superpositionGramMatrix c *ᵥ ψ) i := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [inner_smul_right, superpositionGramMatrix_apply, mul_comm]
    rw [hmul, heig, Pi.smul_apply, smul_eq_mul]
  have hinner_conj : ⟪ketVec c ψ, c i⟫_ℂ =
      ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) * star (ψ i) := by
    rw [← inner_conj_symm, hinner, map_mul, Complex.conj_ofReal]; rfl
  rw [hinner, hinner_conj]
  set μ : ℝ := (isHermitian_superpositionGramMatrix c).minEigenvalue
  have hμ_pos : 0 < μ := (posDef_superpositionGramMatrix c hc_li).minEigenvalue_pos
  have hnorm_sq : ‖ψ i‖ ^ 2 = 1 / ((d : ℝ) * μ) := corollary1_norm_sq_eq hc_li heig hmaj i
  have hcalc : (μ : ℂ) * star (ψ i) * ((μ : ℂ) * ψ i) = ((μ ^ 2 * ‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← star_mul_self_eq_ofReal_norm_sq]; ring
  rw [hcalc, hnorm_sq]
  congr 1
  have hμ_ne : μ ≠ 0 := hμ_pos.ne'
  field_simp

/-- Constant-trace overlap with arbitrary superposition-free states: for any `ψ` satisfying the
necessary eigenvector and uniform majorization conditions and any `σ` with
`IsFreeSuperpositionState c σ`, `Tr(|ketVec c ψ⟩⟨ketVec c ψ| σ) = λ_min(G) / d`. -/
theorem constant_trace_free_of_prop1 [NeZero d] {c : Fin d → H}
    (hc_li : LinearIndependent ℂ c) {ψ : Fin d → ℂ}
    (heig : superpositionGramMatrix c *ᵥ ψ =
      ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • ψ)
    (hmaj : ∀ i : Fin d, majorizationVec (superpositionGramMatrix c) ψ i = 1 / (d : ℂ))
    {σ : H →ₗ[ℂ] H} (hσ : IsFreeSuperpositionState c σ) :
    LinearMap.trace ℂ H
        ((InnerProductSpace.rankOne ℂ (ketVec c ψ) (ketVec c ψ) : H →ₗ[ℂ] H) * σ) =
      (((isHermitian_superpositionGramMatrix c).minEigenvalue / (d : ℝ) : ℝ) : ℂ) := by
  obtain ⟨p, _, hp_sum, rfl⟩ := (isFreeSuperpositionState_iff c σ).mp hσ
  rw [Finset.mul_sum, map_sum]
  simp_rw [mul_smul_comm, map_smul, smul_eq_mul,
    constant_trace_rankOne_of_prop1 hc_li heig hmaj, ← Finset.sum_mul, ← Complex.ofReal_sum,
    hp_sum, Complex.ofReal_one, one_mul]

/-- Umegaki relative entropy of superposition `S_rel(ρ) = inf_{σ ∈ F} D(ρ ‖ σ)`. -/
noncomputable def relativeEntropyOfSuperposition (c : Fin d → H) (ρ : H →ₗ[ℂ] H) : EReal :=
  let b := stdOrthonormalBasis ℂ H
  sInf { Matrix.relativeEntropy (LinearMap.toMatrix b.toBasis b.toBasis ρ)
    (LinearMap.toMatrix b.toBasis b.toBasis σ) | σ ∈ {σ | IsFreeSuperpositionState c σ} }

theorem relativeEntropyOfSuperposition_def (c : Fin d → H) (ρ : H →ₗ[ℂ] H) :
    relativeEntropyOfSuperposition c ρ = let b := stdOrthonormalBasis ℂ H
      sInf { Matrix.relativeEntropy (LinearMap.toMatrix b.toBasis b.toBasis ρ)
        (LinearMap.toMatrix b.toBasis b.toBasis σ) | σ ∈ {σ | IsFreeSuperpositionState c σ} } := rfl

/-- Upper bound `relativeEntropyOfSuperposition c ρ ≤ D(ρ ‖ σ)` for any free state `σ`. -/
theorem relativeEntropyOfSuperposition_le_of_isFree (c : Fin d → H) (ρ : H →ₗ[ℂ] H)
    {σ : H →ₗ[ℂ] H} (hσ : IsFreeSuperpositionState c σ) :
    relativeEntropyOfSuperposition c ρ ≤ let b := stdOrthonormalBasis ℂ H
      Matrix.relativeEntropy (LinearMap.toMatrix b.toBasis b.toBasis ρ)
        (LinearMap.toMatrix b.toBasis b.toBasis σ) := by
  rw [relativeEntropyOfSuperposition_def]; exact sInf_le ⟨σ, hσ, rfl⟩

private lemma toMatrix_stdOrthonormalBasis_apply (T : H →ₗ[ℂ] H)
    (i j : Fin (Module.finrank ℂ H)) :
    LinearMap.toMatrix (stdOrthonormalBasis ℂ H).toBasis
        (stdOrthonormalBasis ℂ H).toBasis T i j =
      ⟪stdOrthonormalBasis ℂ H i, T (stdOrthonormalBasis ℂ H j)⟫_ℂ := by
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
  exact (stdOrthonormalBasis ℂ H).repr_apply_apply _ _

private lemma dotProduct_mulVec_toMatrix_stdOrthonormalBasis (T : H →ₗ[ℂ] H)
    (v : Fin (Module.finrank ℂ H) → ℂ) :
    star v ⬝ᵥ (LinearMap.toMatrix (stdOrthonormalBasis ℂ H).toBasis
        (stdOrthonormalBasis ℂ H).toBasis T *ᵥ v) =
      ⟪∑ i, v i • stdOrthonormalBasis ℂ H i, T (∑ j, v j • stdOrthonormalBasis ℂ H j)⟫_ℂ := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Finset.mul_sum,
    toMatrix_stdOrthonormalBasis_apply]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, inner_smul_left, inner_smul_right]
  ring

private lemma posSemidef_toMatrix_of_isPositive {T : H →ₗ[ℂ] H} (hT : T.IsPositive) :
    (LinearMap.toMatrix (stdOrthonormalBasis ℂ H).toBasis
      (stdOrthonormalBasis ℂ H).toBasis T).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.IsHermitian]
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.conjTranspose_apply, toMatrix_stdOrthonormalBasis_apply,
      toMatrix_stdOrthonormalBasis_apply, ← inner_conj_symm]
    change star (star ⟪T (stdOrthonormalBasis ℂ H i), stdOrthonormalBasis ℂ H j⟫_ℂ) = _
    rw [star_star]
    exact hT.isSymmetric (stdOrthonormalBasis ℂ H i) (stdOrthonormalBasis ℂ H j)
  · rw [dotProduct_mulVec_toMatrix_stdOrthonormalBasis]
    exact hT.inner_nonneg_right _

private lemma re_star_dotProduct_mulVec_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) (v : n → ℂ) :
    RCLike.re (star v ⬝ᵥ (B *ᵥ v)) =
      ∑ j, hB.eigenvalues j * ‖⟪hB.eigenvectorBasis j, WithLp.toLp 2 v⟫_ℂ‖ ^ 2 := by
  let w : EuclideanSpace ℂ n := WithLp.toLp 2 v
  let α : n → ℂ := fun j ↦ ⟪hB.eigenvectorBasis j, w⟫_ℂ
  have hw_repr : w = ∑ j, α j • hB.eigenvectorBasis j := (hB.eigenvectorBasis.sum_repr' w).symm
  have h1 : ⟪w, B.toEuclideanLin w⟫_ℂ = star v ⬝ᵥ (B *ᵥ v) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  rw [← h1]
  conv_lhs => rw [hw_repr]
  rw [hB.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
  simp only [α, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, ← RCLike.ofReal_sum, RCLike.ofReal_re]
  rfl

private lemma re_star_dotProduct_cfc_mulVec_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) (f : ℝ → ℝ) (v : n → ℂ) :
    RCLike.re (star v ⬝ᵥ (cfc f B *ᵥ v)) =
      ∑ j, f (hB.eigenvalues j) * ‖⟪hB.eigenvectorBasis j, WithLp.toLp 2 v⟫_ℂ‖ ^ 2 := by
  let w : EuclideanSpace ℂ n := WithLp.toLp 2 v
  let α : n → ℂ := fun j ↦ ⟪hB.eigenvectorBasis j, w⟫_ℂ
  have hw_repr : w = ∑ j, α j • hB.eigenvectorBasis j := (hB.eigenvectorBasis.sum_repr' w).symm
  have h1 : ⟪w, (cfc f B).toEuclideanLin w⟫_ℂ = star v ⬝ᵥ (cfc f B *ᵥ v) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  rw [← h1]
  conv_lhs => rw [hw_repr]
  rw [map_sum, sum_inner]
  have hterm : ∀ i, ⟪α i • hB.eigenvectorBasis i,
      ∑ j, (cfc f B).toEuclideanLin (α j • hB.eigenvectorBasis j)⟫_ℂ =
      algebraMap ℝ ℂ (f (hB.eigenvalues i) * ‖α i‖ ^ 2) := fun i ↦ by
    rw [inner_sum]
    have hsub : ∀ j, ⟪α i • hB.eigenvectorBasis i,
        (cfc f B).toEuclideanLin (α j • hB.eigenvectorBasis j)⟫_ℂ =
        if i = j then algebraMap ℝ ℂ (f (hB.eigenvalues i) * ‖α i‖ ^ 2) else 0 := fun j ↦ by
      rw [map_smul, hB.toEuclideanLin_cfc_apply_of_apply_eq_smul f
        (hB.toEuclideanLin_eigenvectorBasis j), smul_smul, inner_smul_left, inner_smul_right,
        orthonormal_iff_ite.mp hB.eigenvectorBasis.orthonormal i j]
      split_ifs with hij
      · subst hij
        rw [mul_one]
        have hmul : starRingEnd ℂ (α i) * (α i * algebraMap ℝ ℂ (f (hB.eigenvalues i))) =
            algebraMap ℝ ℂ (f (hB.eigenvalues i)) * (starRingEnd ℂ (α i) * α i) := by ring
        rw [hmul, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul]
      · rw [mul_zero, mul_zero]
    simp_rw [hsub]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [hterm]
  rw [← RCLike.ofReal_sum, RCLike.ofReal_re]

private lemma posSemidef_one_sub_of_posSemidef_trace_one
    {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.PosSemidef) (hAtr : A.trace = 1) : (1 - A).PosSemidef := by
  have hAH : A.IsHermitian := hA.isHermitian
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_one.sub hAH) fun v ↦ ?_
  let w : EuclideanSpace ℂ n := WithLp.toLp 2 v
  let α : n → ℂ := fun j ↦ ⟪hAH.eigenvectorBasis j, w⟫_ℂ
  have hnorm_v : RCLike.re (star v ⬝ᵥ v) = ∑ j, ‖α j‖ ^ 2 := by
    have h1 : ⟪w, w⟫_ℂ = star v ⬝ᵥ v := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    have h2 : ‖w‖ ^ 2 = ∑ j, ‖α j‖ ^ 2 := (hAH.eigenvectorBasis.sum_sq_norm_inner_right w).symm
    rw [← h1, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re, h2]
  have hquad_A : RCLike.re (star v ⬝ᵥ (A *ᵥ v)) = ∑ j, hAH.eigenvalues j * ‖α j‖ ^ 2 :=
    re_star_dotProduct_mulVec_eq_sum hAH v
  have hsum_eig : ∑ j, hAH.eigenvalues j = 1 := by
    have h1 := hAH.trace_eq_sum_eigenvalues (𝕜 := ℂ)
    rw [hAtr] at h1
    have h2 : ((1 : ℝ) : ℂ) = ((∑ j, hAH.eigenvalues j : ℝ) : ℂ) := by simpa using h1
    exact RCLike.ofReal_injective h2.symm
  have heig_le : ∀ j, hAH.eigenvalues j ≤ 1 := fun j ↦
    (Finset.single_le_sum (fun k _ ↦ hA.eigenvalues_nonneg k) (Finset.mem_univ j)).trans
      hsum_eig.le
  have hre : (star v ⬝ᵥ ((1 - A) *ᵥ v)).re =
      ∑ j, (1 - hAH.eigenvalues j) * ‖α j‖ ^ 2 := by
    have h1 : RCLike.re (star v ⬝ᵥ ((1 - A) *ᵥ v)) =
        RCLike.re (star v ⬝ᵥ v) - RCLike.re (star v ⬝ᵥ (A *ᵥ v)) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, map_sub]
    change RCLike.re (star v ⬝ᵥ ((1 - A) *ᵥ v)) = _
    rw [h1, hnorm_v, hquad_A, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have him : (star v ⬝ᵥ ((1 - A) *ᵥ v)).im = 0 :=
    (Matrix.isHermitian_one.sub hAH).im_star_dotProduct_mulVec_self v
  rw [Complex.nonneg_iff]
  refine ⟨?_, him.symm⟩
  rw [hre]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (sub_nonneg.mpr (heig_le j)) (sq_nonneg _)

private lemma vecMulVec_unit_vonNeumannEntropy_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {w : n → ℂ} (hw : ∑ i, ‖w i‖ ^ 2 = 1) (hA : (Matrix.vecMulVec w (star w)).PosSemidef) :
    (Matrix.vecMulVec w (star w)).vonNeumannEntropy = 0 := by
  set A := Matrix.vecMulVec w (star w)
  have hA_idem : A * A = A := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [A, Matrix.vecMulVec_apply, Pi.star_apply]
    have h1 : (∑ k, w i * star (w k) * (w k * star (w j))) =
        w i * (∑ k, star (w k) * w k) * star (w j) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 : (∑ k, star (w k) * w k) = 1 := by
      simp only [star_mul_self_eq_ofReal_norm_sq, ← Complex.ofReal_sum, hw, Complex.ofReal_one]
    rw [h1, h2, mul_one]
  rw [hA.1.vonNeumannEntropy_eq_sum_negMulLog]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  let v := hA.1.eigenvectorBasis i
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have h1 := hA.1.eigenvectorBasis.norm_eq_one i
    change ‖v‖ = 1 at h1; rw [h0, norm_zero] at h1; exact zero_ne_one h1
  have hv1 : A.toEuclideanLin v = (hA.1.eigenvalues i : ℂ) • v :=
    hA.1.toEuclideanLin_eigenvectorBasis i
  have hv2 : A.toEuclideanLin (A.toEuclideanLin v) = A.toEuclideanLin v := by
    apply WithLp.ofLp_injective 2
    change A *ᵥ (A *ᵥ v.ofLp) = A *ᵥ v.ofLp
    rw [Matrix.mulVec_mulVec, hA_idem]
  rw [hv1, map_smul, hv1, smul_smul, ← Complex.ofReal_mul] at hv2
  have heig_sq : hA.1.eigenvalues i * hA.1.eigenvalues i = hA.1.eigenvalues i :=
    Complex.ofReal_injective (smul_left_injective ℂ hv_ne hv2)
  by_cases h0 : hA.1.eigenvalues i = 0
  · simp [h0]
  · have h1 : hA.1.eigenvalues i = 1 := mul_left_cancel₀ h0 (by simpa using heig_sq)
    simp [h1]

private lemma trace_vecMulVec_mul {n : Type*} [Fintype n] (w : n → ℂ) (M : Matrix n n ℂ) :
    (Matrix.vecMulVec w (star w) * M).trace = star w ⬝ᵥ (M *ᵥ w) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma uniformFreeState_lower_bound [NeZero d] (c : Fin d → H)
    (hc_li : LinearIndependent ℂ c) (hc_span : Submodule.span ℂ (Set.range c) = ⊤)
    (v : Fin (Module.finrank ℂ H) → ℂ) :
    RCLike.re (star v ⬝ᵥ v) ≤
      ((d : ℝ) / (isHermitian_superpositionGramMatrix c).minEigenvalue) *
        RCLike.re (star v ⬝ᵥ (LinearMap.toMatrix (stdOrthonormalBasis ℂ H).toBasis
          (stdOrthonormalBasis ℂ H).toBasis (∑ k : Fin d, ((1 / (d : ℝ) : ℝ) : ℂ) •
            (InnerProductSpace.rankOne ℂ (c k) (c k) : H →ₗ[ℂ] H)) *ᵥ v)) := by
  let b := stdOrthonormalBasis ℂ H
  let σ : H →ₗ[ℂ] H := ∑ k : Fin d, ((1 / (d : ℝ) : ℝ) : ℂ) •
    (InnerProductSpace.rankOne ℂ (c k) (c k) : H →ₗ[ℂ] H)
  set G := superpositionGramMatrix c
  set hG := isHermitian_superpositionGramMatrix c
  set μ : ℝ := hG.minEigenvalue
  have hμ_pos : 0 < μ := (posDef_superpositionGramMatrix c hc_li).minEigenvalue_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  set t : ℝ := (d : ℝ) / μ
  have ht_pos : 0 < t := div_pos hd_pos hμ_pos
  have hBx_raw : star v ⬝ᵥ (LinearMap.toMatrix b.toBasis b.toBasis σ *ᵥ v) =
      ((1 / (d : ℝ) * ∑ k : Fin d, ‖⟪c k, ∑ i, v i • b i⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [dotProduct_mulVec_toMatrix_stdOrthonormalBasis σ v]
    simp only [σ, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      InnerProductSpace.rankOne_apply]
    rw [inner_sum]
    have hterm : ∀ k : Fin d, ⟪∑ i, v i • b i, ((1 / (d : ℝ) : ℝ) : ℂ) •
        (⟪c k, ∑ j, v j • b j⟫_ℂ • c k)⟫_ℂ =
        ((1 / (d : ℝ) : ℝ) : ℂ) * ((‖⟪c k, ∑ i, v i • b i⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := fun k ↦ by
      rw [inner_smul_right, inner_smul_right, ← inner_conj_symm (∑ i, v i • b i) (c k),
        mul_comm ⟪c k, ∑ j, v j • b j⟫_ℂ, RCLike.conj_mul, ← RCLike.ofReal_pow]; rfl
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.mul_sum, ← Complex.ofReal_sum,
      ← Complex.ofReal_mul]
  set x : H := ∑ i, v i • b i
  have hv_norm : RCLike.re (star v ⬝ᵥ v) = ‖x‖ ^ 2 := by
    have h1 : ⟪x, x⟫_ℂ = star v ⬝ᵥ v := by
      rw [b.orthonormal.inner_sum]
      simp only [dotProduct, Pi.star_apply, RCLike.star_def]
    rw [← h1, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hBx : RCLike.re (star v ⬝ᵥ (LinearMap.toMatrix b.toBasis b.toBasis σ *ᵥ v)) =
      (1 / (d : ℝ)) * ∑ k : Fin d, ‖⟪c k, x⟫_ℂ‖ ^ 2 := by rw [hBx_raw]; rfl
  let y : Fin d → ℂ := fun j ↦ ⟪dualBasis c hc_li hc_span j, x⟫_ℂ
  have hx_ket : x = ketVec c y := ketVec_def c y ▸ dualBasis_repr c hc_li hc_span x
  have hx_norm : ‖x‖ ^ 2 = RCLike.re (star y ⬝ᵥ (G *ᵥ y)) := by
    have h1 := norm_ketVec_sq_eq_dotProduct c y
    rw [← hx_ket] at h1
    have h2 : ((‖x‖ : ℂ) ^ 2) = algebraMap ℝ ℂ (‖x‖ ^ 2) := by push_cast; rfl
    rw [← h1, h2, RCLike.ofReal_re]
  have hck_x : ∀ k : Fin d, ⟪c k, x⟫_ℂ = (G *ᵥ y) k := fun k ↦ by
    rw [hx_ket, ketVec_def, inner_sum, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right, mul_comm]
    have hGkj : G k j = ⟪c k, c j⟫_ℂ := superpositionGramMatrix_apply c k j
    rw [hGkj]
  let wy : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 y
  let α : Fin d → ℂ := fun j ↦ ⟪hG.eigenvectorBasis j, wy⟫_ℂ
  have hyGy : RCLike.re (star y ⬝ᵥ (G *ᵥ y)) = ∑ j, hG.eigenvalues j * ‖α j‖ ^ 2 :=
    re_star_dotProduct_mulVec_eq_sum hG y
  have hGy_norm : ∑ k : Fin d, ‖⟪c k, x⟫_ℂ‖ ^ 2 = ∑ j, (hG.eigenvalues j) ^ 2 * ‖α j‖ ^ 2 := by
    have h1 : (∑ k : Fin d, ‖⟪c k, x⟫_ℂ‖ ^ 2) = ‖G.toEuclideanLin wy‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hwy : (G.toEuclideanLin wy).ofLp = G *ᵥ y := rfl
      simp_rw [hck_x, hwy]
    have hGwy : G.toEuclideanLin wy =
        ∑ j, (α j * (hG.eigenvalues j : ℂ)) • hG.eigenvectorBasis j := by
      conv_lhs => rw [(hG.eigenvectorBasis.sum_repr' wy).symm]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, hG.toEuclideanLin_eigenvectorBasis, smul_smul]
      congr 1
    rw [h1, hGwy, ← inner_self_eq_norm_sq (𝕜 := ℂ), hG.eigenvectorBasis.orthonormal.inner_sum]
    have hsum_c : (∑ j : Fin d, starRingEnd ℂ (α j * (hG.eigenvalues j : ℂ)) *
        (α j * (hG.eigenvalues j : ℂ))) =
        algebraMap ℝ ℂ (∑ j : Fin d, (hG.eigenvalues j) ^ 2 * ‖α j‖ ^ 2) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, Complex.conj_ofReal]
      have hmul : starRingEnd ℂ (α j) * (hG.eigenvalues j : ℂ) * (α j * (hG.eigenvalues j : ℂ)) =
          (hG.eigenvalues j : ℂ) ^ 2 * (starRingEnd ℂ (α j) * α j) := by ring
      have hcast : (hG.eigenvalues j : ℂ) ^ 2 * ((‖α j‖ : ℂ) ^ 2) =
          algebraMap ℝ ℂ (hG.eigenvalues j ^ 2 * ‖α j‖ ^ 2) := by push_cast; rfl
      rw [hmul, RCLike.conj_mul]
      exact hcast
    rw [hsum_c, RCLike.ofReal_re]
  have hspec_ineq : μ * ‖x‖ ^ 2 ≤ ∑ k : Fin d, ‖⟪c k, x⟫_ℂ‖ ^ 2 := by
    rw [hx_norm, hyGy, hGy_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr (hG.minEigenvalue_le_eigenvalues j))
      ((posSemidef_superpositionGramMatrix c).eigenvalues_nonneg j)) (sq_nonneg ‖α j‖)]
  rw [hv_norm, hBx]
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hμ_ne : μ ≠ 0 := hμ_pos.ne'
  have h1 : ‖x‖ ^ 2 ≤ (t * (1 / (d : ℝ))) * ∑ k : Fin d, ‖⟪c k, x⟫_ℂ‖ ^ 2 := by
    calc
      ‖x‖ ^ 2 = (t * (1 / (d : ℝ))) * (μ * ‖x‖ ^ 2) := by dsimp [t]; field_simp
      _ ≤ (t * (1 / (d : ℝ))) * ∑ k : Fin d, ‖⟪c k, x⟫_ℂ‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hspec_ineq (mul_nonneg ht_pos.le (one_div_nonneg.mpr hd_pos.le))
  linarith

/-- Universal upper bound on the Umegaki relative entropy of superposition: for any density
operator `ρ` on `H`, `relativeEntropyOfSuperposition c ρ ≤ Real.log (d / λ_min(G))`. -/
theorem relativeEntropyOfSuperposition_le [NeZero d] (c : Fin d → H)
    (hc : ∀ i, ‖c i‖ = 1) (hc_li : LinearIndependent ℂ c)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤)
    {ρ : H →ₗ[ℂ] H} (hρ : QuantumInformation.IsDensityOperator ρ) :
    relativeEntropyOfSuperposition c ρ ≤
      (Real.log ((d : ℝ) / (isHermitian_superpositionGramMatrix c).minEigenvalue) : EReal) := by
  let b := stdOrthonormalBasis ℂ H
  let σ : H →ₗ[ℂ] H := ∑ k : Fin d, ((1 / (d : ℝ) : ℝ) : ℂ) •
    (InnerProductSpace.rankOne ℂ (c k) (c k) : H →ₗ[ℂ] H)
  have hσ_free : IsFreeSuperpositionState c σ := by
    rw [isFreeSuperpositionState_iff]
    refine ⟨fun _ ↦ 1 / (d : ℝ), fun _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg d), ?_, rfl⟩
    simp [Nat.cast_ne_zero.mpr (NeZero.ne d)]
  have hle_free := relativeEntropyOfSuperposition_le_of_isFree c ρ hσ_free
  set A := LinearMap.toMatrix b.toBasis b.toBasis ρ
  set B := LinearMap.toMatrix b.toBasis b.toBasis σ
  change relativeEntropyOfSuperposition c ρ ≤ Matrix.relativeEntropy A B at hle_free
  refine hle_free.trans ?_
  have hA : A.PosSemidef := posSemidef_toMatrix_of_isPositive hρ.isPositive
  have hAtr : A.trace = 1 := by
    rw [← LinearMap.trace_eq_matrix_trace ℂ b.toBasis ρ, hρ.trace_eq_one]
  have hB : B.PosSemidef :=
    posSemidef_toMatrix_of_isPositive (hσ_free.isDensityOperator hc).isPositive
  set μ : ℝ := (isHermitian_superpositionGramMatrix c).minEigenvalue
  have hμ_pos : 0 < μ := (posDef_superpositionGramMatrix c hc_li).minEigenvalue_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  set t : ℝ := (d : ℝ) / μ
  have ht_pos : 0 < t := div_pos hd_pos hμ_pos
  have hlow : ∀ v : Fin (Module.finrank ℂ H) → ℂ,
      RCLike.re (star v ⬝ᵥ v) ≤ t * RCLike.re (star v ⬝ᵥ (B *ᵥ v)) :=
    fun v ↦ uniformFreeState_lower_bound c hc_li hc_span v
  have htB_sub_one : (t • B - 1).PosSemidef := by
    have htB_herm : (t • B - 1).IsHermitian :=
      (hB.1.smul (Complex.conj_ofReal t)).sub Matrix.isHermitian_one
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg htB_herm fun v ↦ ?_
    have hv := hlow v
    have hre : (star v ⬝ᵥ ((t • B - 1) *ᵥ v)).re =
        t * RCLike.re (star v ⬝ᵥ (B *ᵥ v)) - RCLike.re (star v ⬝ᵥ v) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        Complex.sub_re, Complex.real_smul, Complex.re_ofReal_mul]
      rfl
    exact Complex.nonneg_iff.mpr ⟨by linarith, (htB_herm.im_star_dotProduct_mulVec_self v).symm⟩
  have htB_sub_A : (t • B - A).PosSemidef := by
    have heq : t • B - A = (t • B - 1) + (1 - A) := by abel
    rw [heq]
    exact htB_sub_one.add (posSemidef_one_sub_of_posSemidef_trace_one hA hAtr)
  have hrel_nonpos : Matrix.relativeEntropy A (t • B) ≤ 0 := hA.relativeEntropy_nonpos htB_sub_A
  have hB_posDef : B.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hB.1, fun v hv ↦ ?_⟩
    have hv_pos : 0 < RCLike.re (star v ⬝ᵥ v) := by
      have hsum : RCLike.re (star v ⬝ᵥ v) = ∑ i, ‖v i‖ ^ 2 := by
        simp only [dotProduct, Pi.star_apply, star_mul_self_eq_ofReal_norm_sq, ← Complex.ofReal_sum]
        rfl
      rw [hsum]
      by_contra hle
      push Not at hle
      exact hv (funext fun i ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp
          (le_antisymm hle (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)) i (Finset.mem_univ i))))
    have hB_pos : 0 < RCLike.re (star v ⬝ᵥ (B *ᵥ v)) := by have h1 := hlow v; nlinarith
    exact Complex.pos_iff.mpr ⟨hB_pos, (hB.1.im_star_dotProduct_mulVec_self v).symm⟩
  have htB_posDef : (t • B).PosDef := hB_posDef.smul ht_pos
  rw [Matrix.relativeEntropy_of_posDef htB_posDef, ← EReal.coe_zero,
    EReal.coe_le_coe_iff] at hrel_nonpos
  rw [Matrix.relativeEntropy_of_posDef hB_posDef, EReal.coe_le_coe_iff]
  have hlog_tB : cfc Real.log (t • B) = (Real.log t : ℂ) • 1 + cfc Real.log B := by
    have hspec_tB : ContinuousOn Real.log ((fun x ↦ t • x) '' spectrum ℝ B) := by
      rintro _ ⟨x, hx, rfl⟩
      rw [hB.1.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
      exact (Real.continuousAt_log
        (mul_pos ht_pos (hB_posDef.eigenvalues_pos i)).ne').continuousWithinAt
    rw [← cfc_comp_smul t Real.log B hspec_tB hB.1.isSelfAdjoint]
    have hcongr : cfc (fun x ↦ Real.log (t • x)) B = cfc (fun x ↦ Real.log t + Real.log x) B :=
      cfc_congr fun x hx ↦ by
        rw [hB.1.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
        rw [smul_eq_mul]; exact Real.log_mul ht_pos.ne' (hB_posDef.eigenvalues_pos i).ne'
    rw [hcongr, cfc_add B _ _ (B.finite_real_spectrum.continuousOn _)
      (B.finite_real_spectrum.continuousOn _), cfc_const (Real.log t) B hB.1.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one]
    rfl
  rw [hlog_tB] at hrel_nonpos
  have htrace_eq :
      RCLike.re (A * (cfc Real.log A - ((Real.log t : ℂ) • 1 + cfc Real.log B))).trace =
        RCLike.re (A * (cfc Real.log A - cfc Real.log B)).trace - Real.log t := by
    have hmat : A * (cfc Real.log A - ((Real.log t : ℂ) • 1 + cfc Real.log B)) =
        A * (cfc Real.log A - cfc Real.log B) - (Real.log t : ℂ) • A := by
      rw [sub_add_eq_sub_sub_swap, mul_sub, mul_smul_comm, mul_one]
    rw [hmat, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hAtr, mul_one, map_sub]; rfl
  linarith

/-- Attainment of the relative entropy of superposition upper bound `Real.log (d / λ_min(G))`
by any state `ψ` satisfying the necessary eigenvector and uniform majorization conditions. -/
theorem relativeEntropyOfSuperposition_rankOne_eq_of_prop1 [NeZero d] (c : Fin d → H)
    (hc : ∀ i, ‖c i‖ = 1) (hc_li : LinearIndependent ℂ c)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤) {ψ : Fin d → ℂ}
    (heig : superpositionGramMatrix c *ᵥ ψ =
      ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • ψ)
    (hmaj : ∀ i : Fin d, majorizationVec (superpositionGramMatrix c) ψ i = 1 / (d : ℂ)) :
    relativeEntropyOfSuperposition c
        (InnerProductSpace.rankOne ℂ (ketVec c ψ) (ketVec c ψ) : H →ₗ[ℂ] H) =
      (Real.log ((d : ℝ) / (isHermitian_superpositionGramMatrix c).minEigenvalue) : EReal) := by
  let u : H := ketVec c ψ
  let ρ : H →ₗ[ℂ] H := (InnerProductSpace.rankOne ℂ u u : H →ₗ[ℂ] H)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_ketVec_eq_one_iff, ← sum_majorizationVec_eq_dotProduct]
    simp_rw [hmaj]
    simp [Nat.cast_ne_zero.mpr (NeZero.ne d)]
  have hρ_dens : QuantumInformation.IsDensityOperator ρ :=
    QuantumInformation.isDensityOperator_rankOne hu_norm
  refine le_antisymm (relativeEntropyOfSuperposition_le c hc hc_li hc_span hρ_dens) ?_
  rw [relativeEntropyOfSuperposition_def]
  refine le_sInf ?_
  rintro _ ⟨σ, hσ, rfl⟩
  let b := stdOrthonormalBasis ℂ H
  set A := LinearMap.toMatrix b.toBasis b.toBasis ρ
  set B := LinearMap.toMatrix b.toBasis b.toBasis σ
  change (Real.log ((d : ℝ) / (isHermitian_superpositionGramMatrix c).minEigenvalue) : EReal) ≤
    Matrix.relativeEntropy A B
  by_cases hker : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin
  swap
  · rw [Matrix.relativeEntropy_of_not_ker_le hker]; exact le_top
  have hA : A.PosSemidef := posSemidef_toMatrix_of_isPositive hρ_dens.isPositive
  have hB : B.PosSemidef := posSemidef_toMatrix_of_isPositive (hσ.isDensityOperator hc).isPositive
  let w : Fin (Module.finrank ℂ H) → ℂ := fun i ↦ ⟪b i, u⟫_ℂ
  have hw_norm : ∑ i, ‖w i‖ ^ 2 = 1 := by
    have h1 := b.sum_sq_norm_inner_right u; rwa [hu_norm, one_pow] at h1
  have hA_eq : A = Matrix.vecMulVec w (star w) := by
    refine Matrix.ext fun i j ↦ ?_
    dsimp [A]
    rw [toMatrix_stdOrthonormalBasis_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    simp only [ρ, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_smul_right]
    dsimp [w]
    rw [← inner_conj_symm u (b j), mul_comm]
  have hS_zero : A.vonNeumannEntropy = 0 := by
    rw [hA_eq]; exact vecMulVec_unit_vonNeumannEntropy_eq_zero hw_norm (hA_eq ▸ hA)
  set μ : ℝ := (isHermitian_superpositionGramMatrix c).minEigenvalue
  have hμ_pos : 0 < μ := (posDef_superpositionGramMatrix c hc_li).minEigenvalue_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hAB_trace : RCLike.re (star w ⬝ᵥ (B *ᵥ w)) = μ / (d : ℝ) := by
    rw [← trace_vecMulVec_mul w B, ← hA_eq, ← LinearMap.toMatrix_comp, ← Module.End.mul_eq_comp,
      ← LinearMap.trace_eq_matrix_trace ℂ b.toBasis (ρ * σ),
      constant_trace_free_of_prop1 hc_li heig hmaj hσ]
    rfl
  let w' : EuclideanSpace ℂ (Fin (Module.finrank ℂ H)) := WithLp.toLp 2 w
  let v := hB.1.eigenvectorBasis
  let p : Fin (Module.finrank ℂ H) → ℝ := fun j ↦ ‖⟪v j, w'⟫_ℂ‖ ^ 2
  have hp_sum : ∑ j, p j = 1 := by
    have h1 := v.sum_sq_norm_inner_right w'
    have h2 : ‖w'‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; exact hw_norm
    rwa [h2] at h1
  have hBw_eig : RCLike.re (star w ⬝ᵥ (B *ᵥ w)) = ∑ j, hB.1.eigenvalues j * p j :=
    re_star_dotProduct_mulVec_eq_sum hB.1 w
  have hlogBw_eig : RCLike.re (star w ⬝ᵥ (cfc Real.log B *ᵥ w)) =
      ∑ j, Real.log (hB.1.eigenvalues j) * p j :=
    re_star_dotProduct_cfc_mulVec_eq_sum hB.1 Real.log w
  have heig_pos_of_p_ne : ∀ j, p j ≠ 0 → 0 < hB.1.eigenvalues j := fun j hpj ↦ by
    refine (hB.eigenvalues_nonneg j).lt_of_ne fun h0 ↦ ?_
    have hBv0 : (v j).ofLp ∈ LinearMap.ker B.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hB.1.mulVec_eigenvectorBasis j, ← h0,
        zero_smul]
    have hAv0 : A *ᵥ (v j).ofLp = 0 := hker hBv0
    have hdot0 : star w ⬝ᵥ (A *ᵥ (v j).ofLp) = 0 := by rw [hAv0, dotProduct_zero]
    have hdot1 : star w ⬝ᵥ (A *ᵥ (v j).ofLp) = ⟪w', v j⟫_ℂ := by
      rw [hA_eq]
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
      have hfac : (∑ i, ∑ k, star (w i) * (w i * star (w k) * (v j).ofLp k)) =
          (∑ i, star (w i) * w i) * (∑ k, star (w k) * (v j).ofLp k) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      have h2 : (∑ i, star (w i) * w i) = 1 := by
        simp only [star_mul_self_eq_ofReal_norm_sq, ← Complex.ofReal_sum, hw_norm,
          Complex.ofReal_one]
      rw [hfac, h2, one_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
    rw [hdot1] at hdot0
    have hinner0 : ⟪v j, w'⟫_ℂ = 0 := by rw [← inner_conj_symm, hdot0, map_zero]
    exact hpj (by dsimp [p]; rw [hinner0, norm_zero]; norm_num)
  have hlog_ineq : ∀ j : Fin (Module.finrank ℂ H),
      p j * Real.log (hB.1.eigenvalues j) - p j * Real.log (μ / (d : ℝ)) ≤
        p j * (hB.1.eigenvalues j / (μ / (d : ℝ)) - 1) := fun j ↦ by
    by_cases hpj : p j = 0
    · simp [hpj]
    · have hbj_pos : 0 < hB.1.eigenvalues j := heig_pos_of_p_ne j hpj
      have hmd_pos : 0 < μ / (d : ℝ) := div_pos hμ_pos hd_pos
      have hkey := Real.log_le_sub_one_of_pos (div_pos hbj_pos hmd_pos)
      rw [Real.log_div hbj_pos.ne' hmd_pos.ne'] at hkey
      nlinarith [mul_le_mul_of_nonneg_left hkey (sq_nonneg ‖⟪v j, w'⟫_ℂ‖)]
  have hsum_ineq := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hlog_ineq j
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul] at hsum_ineq
  have hrhs_eq : (∑ j : Fin (Module.finrank ℂ H),
      p j * (hB.1.eigenvalues j / (μ / (d : ℝ)) - 1)) = 0 := by
    have h1 : (∑ j : Fin (Module.finrank ℂ H), p j * (hB.1.eigenvalues j / (μ / (d : ℝ)) - 1)) =
        (∑ j, hB.1.eigenvalues j * p j) / (μ / (d : ℝ)) - ∑ j, p j := by
      rw [Finset.sum_div]
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, ← hBw_eig, hAB_trace, hp_sum, div_self (div_pos hμ_pos hd_pos).ne', sub_self]
  have hlogBw_le : RCLike.re (star w ⬝ᵥ (cfc Real.log B *ᵥ w)) ≤ Real.log (μ / (d : ℝ)) := by
    rw [hlogBw_eig]
    have hcomm : (∑ j, Real.log (hB.1.eigenvalues j) * p j) =
        ∑ j, p j * Real.log (hB.1.eigenvalues j) := Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    linarith
  rw [hA.1.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker, hS_zero, neg_zero, zero_sub,
    hA_eq, trace_vecMulVec_mul w (cfc Real.log B), EReal.coe_le_coe_iff]
  have hlog_div : Real.log ((d : ℝ) / μ) = -Real.log (μ / (d : ℝ)) := by
    rw [Real.log_div hd_pos.ne' hμ_pos.ne', Real.log_div hμ_pos.ne' hd_pos.ne', neg_sub]
  linarith

/-- Orthonormal limit of the relative entropy of superposition: when `c` is orthonormal, any
minimum-eigenvalue eigenvector with uniform majorization vector `1 / d` attains `Real.log d`. -/
theorem relativeEntropyOfSuperposition_orthonormal_eq [NeZero d] (c : Fin d → H)
    (hc_ortho : Orthonormal ℂ c) (hc_span : Submodule.span ℂ (Set.range c) = ⊤)
    {ψ : Fin d → ℂ}
    (heig : superpositionGramMatrix c *ᵥ ψ =
      ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • ψ)
    (hmaj : ∀ i : Fin d, majorizationVec (superpositionGramMatrix c) ψ i = 1 / (d : ℂ)) :
    relativeEntropyOfSuperposition c
        (InnerProductSpace.rankOne ℂ (ketVec c ψ) (ketVec c ψ) : H →ₗ[ℂ] H) =
      (Real.log (d : ℝ) : EReal) := by
  rw [relativeEntropyOfSuperposition_rankOne_eq_of_prop1 c hc_ortho.norm_eq_one
    hc_ortho.linearIndependent hc_span heig hmaj,
    (corollary1_orthonormal_limit hc_ortho heig hmaj).1, div_one]

end MonotonesAndConstantTrace

end Papers.arxiv_2111_05690
