module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mukund Madhav Mishra and Rachna Aggarwal, "Group of isometries of the Hilbert ball equipped with
the Caratheodory metric", arXiv:2108.05703 (v2), https://arxiv.org/abs/2108.05703. Original paper
copyright (c) 2021 Mukund Madhav Mishra and Rachna Aggarwal, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Papers.arxiv_2108_05703.SpecialSubclasses

/-!
# Spectral Structure of Normal, Self-Adjoint, and Involutory Elements in `G`

This module formalizes Propositions 3.4, 3.7, and 3.8, Theorem 3.6, and the unitary-involutory
remark from Section 3 (lines 208–340) of Mukund Madhav Mishra and Rachna Aggarwal, *"Group of
isometries of Hilbert ball equipped with the Carathéodory metric"*, `arXiv:2108.05703v2`.

## Main declarations

* `not_eigenvector_kreinCanonical_toLp_zero`, `exists_quadratic_roots_kreinCanonical`,
  `spectrum_kreinCanonical_zero_of_apply_eq_smul`, `spectrum_kreinCanonical_of_apply_eq_smul`,
  `eigenvector_and_eigenspace_kreinCanonical_zero`,
  `norm_eq_inv_and_norm_smul_eq_inv_of_quadratic_roots`: eigenvalues, eigenspaces, spectral
  union, and reciprocal modulus identities for `kreinCanonical θ U ξ` when `U ξ = r • ξ` with
  `‖r‖ = 1` (Proposition 3.4).
* `isStarNormal_kreinOp_kreinCanonical_iff`, `kreinOp_kreinCanonical_mem_unitary_iff`,
  `spectrum_kreinOp_of_isStarNormal_kreinCanonical`,
  `exists_kreinCanonical_isStarNormal_spectrum_ne_unshifted`,
  `ballBoundaryFixed_of_isStarNormal_kreinCanonical`: characterization and spectral structure of
  normal and unitary elements of `G` (Theorem 3.6).
* `isSelfAdjoint_kreinOp_iff`, `spectrum_kreinOp_of_isSelfAdjoint`,
  `exists_isSelfAdjoint_kreinOp_spectrum_ne`: characterization and spectrum of self-adjoint
  elements of `G` (Proposition 3.7).
* `isUnitary_and_mul_self_eq_one_iff`, `mul_self_eq_one_kreinIsometryGroup_iff`,
  `spectrum_kreinOp_of_mul_self_eq_one_ne_zero`: characterization and spectrum of unitary
  involutory and general involutory elements of `G` (Section 3 remark and Proposition 3.8).

## Source correspondence

From `main.tex` (`arXiv:2108.05703v2`, Section 3, lines 208–340):
* Proposition 3.4 (lines 208–235): `not_eigenvector_kreinCanonical_toLp_zero`,
  `exists_quadratic_roots_kreinCanonical`, `spectrum_kreinCanonical_zero_of_apply_eq_smul`,
  `spectrum_kreinCanonical_of_apply_eq_smul`, `eigenvector_and_eigenspace_kreinCanonical_zero`,
  `norm_eq_inv_and_norm_smul_eq_inv_of_quadratic_roots`.
* Theorem 3.6 (lines 265–292): `isStarNormal_kreinOp_kreinCanonical_iff`,
  `kreinOp_kreinCanonical_mem_unitary_iff`, `spectrum_kreinOp_of_isStarNormal_kreinCanonical`,
  `exists_kreinCanonical_isStarNormal_spectrum_ne_unshifted`,
  `ballBoundaryFixed_of_isStarNormal_kreinCanonical`.
* Proposition 3.7 (lines 294–314): `isSelfAdjoint_kreinOp_iff`,
  `spectrum_kreinOp_of_isSelfAdjoint`, `exists_isSelfAdjoint_kreinOp_spectrum_ne`.
* Section 3 Remark & Proposition 3.8 (lines 316–340): `isUnitary_and_mul_self_eq_one_iff`,
  `mul_self_eq_one_kreinIsometryGroup_iff`, `spectrum_kreinOp_of_mul_self_eq_one_ne_zero`.

## Formalization Notes

1. In `arXiv:2108.05703v2`, Theorem 3.6(3) (line 280), the spectrum of a normal element
   `S = e^{iθ} [[UA, ξ], [⟨·, ξ⟩, a]]` is written without the phase factor `e^{iθ}` as
   `{a ± ‖ξ‖} ∪ σ(U|_{⟨ξ⟩⊥})`. Multiplying `S` by `e^{iθ}` scales the spectrum by `e^{iθ}`; for
   example, at `θ = π / 2` with `ξ = 0` and `U = I`, `S = iI` is normal with `σ(S) = {i}` rather
   than `{1}`. See `spectrum_kreinOp_of_isStarNormal_kreinCanonical` and
   `exists_kreinCanonical_isStarNormal_spectrum_ne_unshifted`.
2. In `arXiv:2108.05703v2`, Proposition 3.7(2) (line 301), the spectrum of a self-adjoint element
   `T = ±[[UA, ξ], [⟨·, ξ⟩, a]]` is stated as `{a ± ‖ξ‖} ∪ {±1}`. First, when the outer sign is
   `-1`, the eigenvalues are `-(a ± ‖ξ‖)` rather than `a ± ‖ξ‖` (e.g., `T = -I` has
   `σ(-I) = {-1}`). Second, for an involutory unitary `U` on `⟨ξ⟩⊥`, `σ(U|_{⟨ξ⟩⊥})` is a nonempty
   subset of `{1, -1}` that need not equal `{1, -1}` when `⟨ξ⟩⊥` is small (e.g., `T = I` has
   `σ(I) = {1}`). See `spectrum_kreinOp_of_isSelfAdjoint` and
   `exists_isSelfAdjoint_kreinOp_spectrum_ne`.
-/

public section
noncomputable section

open Filter Function Metric Set Submodule Polynomial
open scoped ComplexConjugate ENNReal NNReal Topology lp

namespace Papers.arxiv_2108_05703

open InnerProductSpace ContinuousLinearMap

/-! ### Part 1: Auxiliary spectral and phase lemmas -/

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Spectrum scaling under multiplication by a nonzero complex scalar. -/
theorem spectrum_smul_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℂ) (hc : c ≠ 0) (T : E →L[ℂ] E) :
    spectrum ℂ (c • T) = (c * ·) '' spectrum ℂ T := by
  let u : ℂˣ := Units.mk0 c hc
  ext μ
  constructor
  · intro hμ
    refine ⟨c⁻¹ * μ, ?_, mul_inv_cancel_left₀ hc μ⟩
    have heq : (u : ℂ) * (c⁻¹ * μ) = μ := mul_inv_cancel_left₀ hc μ
    have h1 : u • (c⁻¹ * μ) ∈ spectrum ℂ (u • T) := by
      rw [Units.smul_def, Units.smul_def, smul_eq_mul, heq]
      exact hμ
    exact (spectrum.smul_mem_smul_iff (r := u)).mp h1
  · rintro ⟨ν, hν, rfl⟩
    have h1 := (spectrum.smul_mem_smul_iff (r := u)).mpr hν
    simpa [u, Units.smul_def] using h1

/-- Spectrum of a bounded operator on a finite-dimensional complex normed space equals the set of
its eigenvalues. -/
theorem spectrum_eq_eigenvalues_of_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (T : E →L[ℂ] E) (μ : ℂ) :
    μ ∈ spectrum ℂ T ↔ ∃ v : E, v ≠ 0 ∧ T v = μ • v := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  have hunit : IsUnit (μ • (1 : E →L[ℂ] E) - T) ↔
      LinearMap.ker ((μ • (1 : E →L[ℂ] E) - T : E →L[ℂ] E) : E →ₗ[ℂ] E) = ⊥ := by
    rw [← LinearMap.isUnit_iff_ker_eq_bot]
    constructor
    · rintro ⟨u, hu⟩
      rw [← hu]
      exact ⟨⟨(u : E →L[ℂ] E).toLinearMap, ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E).toLinearMap,
        LinearMap.ext fun x ↦ DFunLike.congr_fun u.val_inv x,
        LinearMap.ext fun x ↦ DFunLike.congr_fun u.inv_val x⟩, rfl⟩
    · intro hker
      obtain ⟨u, hu⟩ := hker
      let R : E →L[ℂ] E := LinearMap.toContinuousLinearMap ((u⁻¹ : (E →ₗ[ℂ] E)ˣ) : E →ₗ[ℂ] E)
      exact ⟨⟨μ • (1 : E →L[ℂ] E) - T, R,
        ContinuousLinearMap.ext fun x ↦ by
          change (μ • (1 : E →L[ℂ] E) - T).toLinearMap (((u⁻¹ : (E →ₗ[ℂ] E)ˣ) : E →ₗ[ℂ] E) x) = x
          rw [← hu]
          exact LinearMap.congr_fun u.val_inv x,
        ContinuousLinearMap.ext fun x ↦ by
          change ((u⁻¹ : (E →ₗ[ℂ] E)ˣ) : E →ₗ[ℂ] E) ((μ • (1 : E →L[ℂ] E) - T).toLinearMap x) = x
          rw [← hu]
          exact LinearMap.congr_fun u.inv_val x⟩, rfl⟩
  rw [hunit, ← ne_eq, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨v, hv_ker, hv_ne⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
      smul_apply, one_apply_eq_self, sub_eq_zero] at hv_ker
    exact ⟨v, hv_ne, hv_ker.symm⟩
  · rintro ⟨v, hv_ne, hv_eig⟩
    refine ⟨v, ?_, hv_ne⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
      smul_apply, one_apply_eq_self, sub_eq_zero]
    exact hv_eig.symm

/-- `Complex.exp (2 * θ * I) = 1` holds if and only if `Complex.exp (θ * I) ∈ {1, -1}`. -/
theorem exp_two_mul_I_eq_one_iff (θ : ℝ) :
    Complex.exp (2 * (θ : ℂ) * Complex.I) = 1 ↔
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ Complex.exp ((θ : ℂ) * Complex.I) = (s : ℂ) := by
  constructor
  · intro h2
    have hsq : Complex.exp ((θ : ℂ) * Complex.I) ^ 2 = 1 := by
      rw [← Complex.exp_nat_mul]
      convert h2 using 2
      push_cast
      ring
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exact ⟨1, Or.inl rfl, by simpa using h1⟩
    · exact ⟨-1, Or.inr rfl, by simpa using hm1⟩
  · rintro ⟨s, hs, hθ⟩
    have h2 : 2 * (θ : ℂ) * Complex.I = (2 : ℕ) * ((θ : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [h2, Complex.exp_nat_mul, hθ]
    rcases hs with rfl | rfl <;> norm_num

/-- If `U : unitary (H →L[ℂ] H)` satisfies `U ξ = r • ξ` with `‖r‖ = 1` and `ξ ≠ 0`, then `U`
maps `(ℂ ∙ ξ)ᗮ` into itself. -/
theorem unitary_mem_orthogonal_singleton
    (U : unitary (H →L[ℂ] H)) {ξ : H} (hξ : ξ ≠ 0) {r : ℂ}
    (hr : ‖r‖ = 1) (hUξ : (U : H →L[ℂ] H) ξ = r • ξ) :
    ∀ y ∈ (Submodule.span ℂ ({ξ} : Set H))ᗮ,
      (U : H →L[ℂ] H) y ∈ (Submodule.span ℂ ({ξ} : Set H))ᗮ := by
  intro y hy
  have hy_span : WithLp.toLp 2 (y, 0) ∈ (kreinSpanSubspace ξ)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [mem_kreinSpanSubspace_iff] at hu
    rw [WithLp.prod_inner_apply, inner_zero_right, add_zero]
    exact (Submodule.mem_orthogonal _ _).mp hy (WithLp.ofLp u).1 hu
  have hmem := ((isReducing_kreinSpanSubspace_kreinCanonical_iff 0 U hξ).mpr ⟨r, hr, hUξ⟩).2
    (WithLp.toLp 2 (y, 0)) hy_span
  rw [kreinOp_kreinCanonical, smul_apply, kreinBlockCLM_apply] at hmem
  simp only [Submodule.mem_orthogonal_singleton_iff_inner_right.mp hy, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, one_smul, zero_smul, add_zero, mul_zero] at hmem
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  have h0 := (Submodule.mem_orthogonal (kreinSpanSubspace ξ) _).mp hmem
    (WithLp.toLp 2 (ξ, 0))
    (by rw [mem_kreinSpanSubspace_iff]; exact Submodule.mem_span_singleton_self ξ)
  simp only [WithLp.prod_inner_apply, inner_zero_right, add_zero] at h0
  change inner ℂ ξ ((U : H →L[ℂ] H) (boostPosOp ξ y)) = 0 at h0
  rw [boostPosOp_apply_of_mem_orthogonal hy] at h0
  exact h0

private lemma spectrum_subset_one_neg_one_of_mul_self_eq_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (hT : T * T = 1) :
    spectrum ℂ T ⊆ {1, -1} := by
  intro μ hμ
  rw [mem_insert_iff, mem_singleton_iff]
  by_contra hnot
  push Not at hnot
  have hμ1 : μ - 1 ≠ 0 := sub_ne_zero.mpr hnot.1
  have hμm1 : μ + 1 ≠ 0 := fun h0 ↦ hnot.2 (eq_neg_of_add_eq_zero_left h0)
  have hden_ne : (μ - 1) * (μ + 1) ≠ 0 := mul_ne_zero hμ1 hμm1
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ
  apply hμ
  have hpoly1 :
      (μ • (1 : E →L[ℂ] E) - T) * (μ • (1 : E →L[ℂ] E) + T) =
        ((μ - 1) * (μ + 1)) • (1 : E →L[ℂ] E) := by
    ext y
    simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      hT, sub_apply, add_apply, smul_apply, one_apply_eq_self]
    module
  have hpoly2 :
      (μ • (1 : E →L[ℂ] E) + T) * (μ • (1 : E →L[ℂ] E) - T) =
        ((μ - 1) * (μ + 1)) • (1 : E →L[ℂ] E) := by
    ext y
    simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      hT, sub_apply, add_apply, smul_apply, one_apply_eq_self]
    module
  refine isUnit_iff_exists.mpr
    ⟨(((μ - 1) * (μ + 1))⁻¹ : ℂ) • (μ • (1 : E →L[ℂ] E) + T), ?_, ?_⟩
  · rw [mul_smul_comm, hpoly1, smul_smul, inv_mul_cancel₀ hden_ne, one_smul]
  · rw [smul_mul_assoc, hpoly2, smul_smul, inv_mul_cancel₀ hden_ne, one_smul]

end Helpers

/-! ### Part 2: Eigenvalues, eigenspaces, and spectrum under `U ξ = r • ξ` (Proposition 3.4) -/

section Proposition3_4

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Proposition 3.4 (`arXiv:2108.05703v2`, remark in proof)**: for `ξ ≠ 0`, `(ξ, 0)` cannot be an
eigenvector of `kreinCanonical θ U ξ`. -/
theorem not_eigenvector_kreinCanonical_toLp_zero
    (θ : ℝ) (U : unitary (H →L[ℂ] H)) {ξ : H} (hξ : ξ ≠ 0) (μ : ℂ) :
    kreinOp (kreinCanonical θ U ξ) (WithLp.toLp 2 (ξ, 0)) ≠
      μ • WithLp.toLp 2 (ξ, 0) := by
  intro heq
  have hsnd := congrArg (fun v : WithLp 2 (H × ℂ) ↦ (WithLp.ofLp v).2) heq
  rw [kreinOp_kreinCanonical, smul_apply, kreinBlockCLM_apply] at hsnd
  simp only [WithLp.ofLp_smul, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] at hsnd
  have hexp_ne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hnorm_zero : ((‖ξ‖ ^ 2 : ℝ) : ℂ) = 0 := (mul_eq_zero.mp hsnd).resolve_left hexp_ne
  exact hξ (norm_eq_zero.mp (sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp hnorm_zero)))

/-- Existence of the two quadratic roots `r₁, r₂ : ℂ` of `r₀^2 - a(r + 1)r₀ + r = 0`. -/
theorem exists_quadratic_roots_kreinCanonical (a r : ℂ) :
    ∃ r₁ r₂ : ℂ, r₁ + r₂ = a * (r + 1) ∧ r₁ * r₂ = r := by
  let p : ℂ[X] := X ^ 2 - C (a * (r + 1)) * X + C r
  have hp_ne : p.degree ≠ 0 := by
    intro hdeg0
    have h01 : p.eval 0 = p.eval 1 := by
      rw [Polynomial.eq_C_of_degree_eq_zero hdeg0, eval_C, eval_C]
    have h0m1 : p.eval 0 = p.eval (-1) := by
      rw [Polynomial.eq_C_of_degree_eq_zero hdeg0, eval_C, eval_C]
    simp only [p, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C] at h01 h0m1
    have h2 : (2 : ℂ) = 0 := by linear_combination -h01 - h0m1
    norm_num at h2
  obtain ⟨r₁, hroot⟩ := IsAlgClosed.exists_root p hp_ne
  dsimp only [p] at hroot
  simp only [IsRoot.def, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C] at hroot
  refine ⟨r₁, a * (r + 1) - r₁, by ring, ?_⟩
  linear_combination -hroot

/-- Action of `kreinCanonical 0 U ξ` on `(k • ξ, 1)` when `U ξ = r • ξ`. -/
theorem kreinOp_kreinCanonical_zero_toLp_smul
    (U : unitary (H →L[ℂ] H)) {ξ : H} {r : ℂ}
    (hUξ : (U : H →L[ℂ] H) ξ = r • ξ) (k : ℂ) :
    kreinOp (kreinCanonical 0 U ξ) (WithLp.toLp 2 (k • ξ, 1)) =
      WithLp.toLp 2
        ((r * ((boostScalar ξ : ℂ) * k + 1)) • ξ,
          k * ((‖ξ‖ ^ 2 : ℝ) : ℂ) + (boostScalar ξ : ℂ)) := by
  rw [kreinOp_kreinCanonical, smul_apply, kreinBlockCLM_apply]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul,
    mul_apply_eq_comp, map_smul, boostPosOp_apply_self, hUξ, smul_smul,
    inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, mul_one]
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp only [← add_smul]
    congr 1
    ring
  · rfl

/-- **Proposition 3.4 (`arXiv:2108.05703v2`, eigenvector & eigenspace)**: for `ξ ≠ 0`,
`U ξ = r • ξ`, and a root `r₀` of `r₀^2 - a(r + 1)r₀ + r = 0`, setting `k₀ = (r₀ - a) / ‖ξ‖^2`,
`(k₀ • ξ, 1)` is a nonzero eigenvector of `kreinCanonical 0 U ξ` with eigenvalue `r₀`, and its span
is the full `r₀`-eigenspace inside `⟨ξ⟩ ⊕ ℂ`. -/
theorem eigenvector_and_eigenspace_kreinCanonical_zero
    (U : unitary (H →L[ℂ] H)) {ξ : H} (hξ : ξ ≠ 0) {r : ℂ}
    (hUξ : (U : H →L[ℂ] H) ξ = r • ξ) {r₀ : ℂ}
    (hquad : r₀ ^ 2 - (boostScalar ξ : ℂ) * (r + 1) * r₀ + r = 0) :
    let k₀ : ℂ := (r₀ - (boostScalar ξ : ℂ)) / ((‖ξ‖ ^ 2 : ℝ) : ℂ)
    let v₀ : WithLp 2 (H × ℂ) := WithLp.toLp 2 (k₀ • ξ, 1)
    v₀ ≠ 0 ∧
      kreinOp (kreinCanonical 0 U ξ) v₀ = r₀ • v₀ ∧
      ∀ v ∈ kreinSpanSubspace ξ,
        kreinOp (kreinCanonical 0 U ξ) v = r₀ • v → v ∈ Submodule.span ℂ {v₀} := by
  intro k₀ v₀
  have hnorm_ne : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
  have ha_sq : ((boostScalar ξ : ℂ)) ^ 2 = 1 + ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast boostScalar_sq ξ
  have hk_mul : k₀ * ((‖ξ‖ ^ 2 : ℝ) : ℂ) = r₀ - (boostScalar ξ : ℂ) :=
    div_mul_cancel₀ _ hnorm_ne
  have hk_eig : r * ((boostScalar ξ : ℂ) * k₀ + 1) = r₀ * k₀ := by
    apply mul_right_cancel₀ hnorm_ne
    calc
      r * ((boostScalar ξ : ℂ) * k₀ + 1) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)
          = r * ((boostScalar ξ : ℂ) * (k₀ * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) + ((‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
            ring
      _ = r * ((boostScalar ξ : ℂ) * (r₀ - (boostScalar ξ : ℂ)) + ((‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
            rw [hk_mul]
      _ = r₀ * (r₀ - (boostScalar ξ : ℂ)) := by
            linear_combination -hquad - r * ha_sq
      _ = r₀ * (k₀ * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
            rw [hk_mul]
      _ = r₀ * k₀ * ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by ring
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have hsnd := congrArg (fun w : WithLp 2 (H × ℂ) ↦ (WithLp.ofLp w).2) h0
    simp [v₀] at hsnd
  have hv₀_eig : kreinOp (kreinCanonical 0 U ξ) v₀ = r₀ • v₀ := by
    dsimp only [v₀]
    rw [kreinOp_kreinCanonical_zero_toLp_smul U hUξ k₀, hk_eig, hk_mul, sub_add_cancel]
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;> simp [smul_smul]
  refine ⟨hv₀_ne, hv₀_eig, fun v hv hveig ↦ ?_⟩
  rw [mem_kreinSpanSubspace_iff, Submodule.mem_span_singleton] at hv
  obtain ⟨c, hc⟩ := hv
  set z : ℂ := (WithLp.ofLp v).2
  have hv_eq : v = WithLp.toLp 2 (c • ξ, z) :=
    WithLp.ofLp_injective 2 <| Prod.ext hc.symm rfl
  have hsnd := congrArg (fun w : WithLp 2 (H × ℂ) ↦ (WithLp.ofLp w).2) hveig
  rw [hv_eq, kreinOp_kreinCanonical, smul_apply, kreinBlockCLM_apply] at hsnd
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul, WithLp.ofLp_toLp,
    WithLp.ofLp_smul, Prod.smul_snd, smul_eq_mul, inner_smul_right, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] at hsnd
  have hc_eq : c = z * k₀ := by
    apply mul_right_cancel₀ hnorm_ne
    calc
      c * ((‖ξ‖ ^ 2 : ℝ) : ℂ) = r₀ * z - (boostScalar ξ : ℂ) * z := by
        linear_combination hsnd
      _ = z * (r₀ - (boostScalar ξ : ℂ)) := by ring
      _ = z * (k₀ * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) := by rw [hk_mul]
      _ = z * k₀ * ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by ring
  rw [Submodule.mem_span_singleton]
  refine ⟨z, ?_⟩
  rw [hv_eq, hc_eq]
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;> simp [v₀, smul_smul]

/-- **Proposition 3.4(1) (`arXiv:2108.05703v2`, `θ = 0` spectrum)**: for `ξ ≠ 0` and `U ξ = r • ξ`
with `‖r‖ = 1`, if `r₁, r₂ : ℂ` satisfy `r₁ + r₂ = a(r + 1)` and `r₁ * r₂ = r`, then
`σ(T) = {r₁, r₂} ∪ σ(U|_{⟨ξ⟩⊥})`. -/
theorem spectrum_kreinCanonical_zero_of_apply_eq_smul
    (U : unitary (H →L[ℂ] H)) {ξ : H} (hξ : ξ ≠ 0) {r : ℂ}
    (hr : ‖r‖ = 1) (hUξ : (U : H →L[ℂ] H) ξ = r • ξ)
    {r₁ r₂ : ℂ}
    (hsum : r₁ + r₂ = (boostScalar ξ : ℂ) * (r + 1))
    (hprod : r₁ * r₂ = r) :
    have : CompleteSpace ((Submodule.span ℂ ({ξ} : Set H))ᗮ) :=
      (Submodule.span ℂ ({ξ} : Set H)).isClosed_orthogonal.completeSpace_coe
    let hUorth : ∀ y ∈ (Submodule.span ℂ ({ξ} : Set H))ᗮ,
        (U : H →L[ℂ] H) y ∈ (Submodule.span ℂ ({ξ} : Set H))ᗮ :=
      unitary_mem_orthogonal_singleton U hξ hr hUξ
    spectrum ℂ (kreinOp (kreinCanonical 0 U ξ)) =
      {r₁, r₂} ∪ spectrum ℂ ((U : H →L[ℂ] H).restrict hUorth) := by
  have : CompleteSpace ((Submodule.span ℂ ({ξ} : Set H))ᗮ) :=
    (Submodule.span ℂ ({ξ} : Set H)).isClosed_orthogonal.completeSpace_coe
  have hspan_eq : kreinSpanSubspace ξ = kreinSubspaceLift (Submodule.span ℂ ({ξ} : Set H)) :=
    Submodule.ext fun u ↦ by rw [mem_kreinSpanSubspace_iff, mem_kreinSubspaceLift_iff]
  have : CompleteSpace (kreinSubspaceLift (Submodule.span ℂ ({ξ} : Set H))) := by
    rw [← hspan_eq]
    exact (isClosed_kreinSpanSubspace ξ).completeSpace_coe
  have : FiniteDimensional ℂ (kreinSubspaceLift (Submodule.span ℂ ({ξ} : Set H))) := by
    rw [← hspan_eq]
    exact finiteDimensional_kreinSpanSubspace ξ
  have hUorth : ∀ y ∈ (Submodule.span ℂ ({ξ} : Set H))ᗮ,
      (U : H →L[ℂ] H) y ∈ (Submodule.span ℂ ({ξ} : Set H))ᗮ :=
    unitary_mem_orthogonal_singleton U hξ hr hUξ
  have hU_span : ∀ x ∈ Submodule.span ℂ ({ξ} : Set H),
      (U : H →L[ℂ] H) x ∈ Submodule.span ℂ ({ξ} : Set H) := by
    intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, hUξ, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨c * r, rfl⟩
  have hUstar_span : ∀ x ∈ Submodule.span ℂ ({ξ} : Set H),
      (star (U : H →L[ℂ] H)) x ∈ Submodule.span ℂ ({ξ} : Set H) := by
    intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hr_ne : r ≠ 0 := norm_ne_zero_iff.mp (by rw [hr]; exact one_ne_zero)
    have hUstar_ξ : (star (U : H →L[ℂ] H)) ξ = r⁻¹ • ξ := by
      have h1 : (star (U : H →L[ℂ] H)) ((U : H →L[ℂ] H) ξ) = ξ := by
        change ((star (U : H →L[ℂ] H) * (U : H →L[ℂ] H)) ξ) = ξ
        rw [Unitary.coe_star_mul_self]; rfl
      rw [hUξ, map_smul] at h1
      exact ((inv_smul_eq_iff₀ hr_ne).mpr h1.symm).symm
    rw [map_smul, hUstar_ξ, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨c * r⁻¹, rfl⟩
  have hue := isUnitarilyEquiv_kreinCanonical_directSum_of_mem_of_reducing
    0 U (Submodule.isClosed_of_finiteDimensional _)
    (Submodule.mem_span_singleton_self ξ) hU_span hUstar_span
  have hT₂_eq :
      ((Complex.exp ((0 : ℝ) * Complex.I) • (U : H →L[ℂ] H)).restrict fun y hy ↦ by
        have hmem := (isReducing_kreinSubspaceLift_of_mem_of_reducing 0 U
          (Submodule.mem_span_singleton_self ξ) hU_span hUstar_span).2.1
          (WithLp.toLp 2 (y, 0)) (mem_orthogonal_kreinSubspaceLift_iff.mpr ⟨hy, rfl⟩)
        rw [(isReducing_kreinSubspaceLift_of_mem_of_reducing 0 U
          (Submodule.mem_span_singleton_self ξ) hU_span hUstar_span).2.2 y hy,
          mem_orthogonal_kreinSubspaceLift_iff] at hmem
        exact hmem.1) = (U : H →L[ℂ] H).restrict hUorth := by
    ext y
    simp
  rw [hue.spectrum_eq, spectrum_directSumCLM, hT₂_eq]
  congr 1
  have hq1 : r₁ ^ 2 - (boostScalar ξ : ℂ) * (r + 1) * r₁ + r = 0 := by
    have h1 : r₁ ^ 2 - (r₁ + r₂) * r₁ + r₁ * r₂ = 0 := by ring
    rwa [hsum, hprod] at h1
  have hq2 : r₂ ^ 2 - (boostScalar ξ : ℂ) * (r + 1) * r₂ + r = 0 := by
    have h2 : r₂ ^ 2 - (r₁ + r₂) * r₂ + r₁ * r₂ = 0 := by ring
    rwa [hsum, hprod] at h2
  ext μ
  rw [spectrum_eq_eigenvalues_of_finiteDimensional, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨v, hv_mem⟩, hv_ne, hv_eig⟩
    have hv_ne' : v ≠ 0 := fun h0 ↦ hv_ne (Subtype.ext h0)
    have hv_eig' : kreinOp (kreinCanonical 0 U ξ) v = μ • v := congrArg Subtype.val hv_eig
    have hv_mem' : (WithLp.ofLp v).1 ∈ Submodule.span ℂ ({ξ} : Set H) :=
      mem_kreinSubspaceLift_iff.mp hv_mem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv_mem'
    set z : ℂ := (WithLp.ofLp v).2
    have hv_eq : v = WithLp.toLp 2 (c • ξ, z) :=
      WithLp.ofLp_injective 2 <| Prod.ext hc.symm rfl
    have hnorm_ne : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
    have hz_ne : z ≠ 0 := by
      intro hz0
      have hsnd := congrArg (fun w : WithLp 2 (H × ℂ) ↦ (WithLp.ofLp w).2) hv_eig'
      rw [hv_eq, hz0, kreinOp_kreinCanonical, smul_apply, kreinBlockCLM_apply] at hsnd
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul, WithLp.ofLp_toLp,
        WithLp.ofLp_smul, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero, inner_smul_right,
        inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] at hsnd
      have hc0 : c = 0 := (mul_eq_zero.mp hsnd).resolve_right hnorm_ne
      apply hv_ne'
      rw [hv_eq, hc0, hz0, zero_smul]
      exact WithLp.ofLp_injective 2 <| Prod.ext rfl rfl
    have hfst := congrArg (fun w : WithLp 2 (H × ℂ) ↦ (WithLp.ofLp w).1) hv_eig'
    have hsnd := congrArg (fun w : WithLp 2 (H × ℂ) ↦ (WithLp.ofLp w).2) hv_eig'
    rw [hv_eq, kreinOp_kreinCanonical, smul_apply, kreinBlockCLM_apply] at hfst hsnd
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul, WithLp.ofLp_toLp,
      WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_apply_eq_comp, map_smul, boostPosOp_apply_self, hUξ, smul_smul,
      inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow] at hfst hsnd
    have hcoeff1 : r * ((boostScalar ξ : ℂ) * c + z) = μ * c := by
      have h1 : (r * ((boostScalar ξ : ℂ) * c + z)) • ξ =
          (c * ((boostScalar ξ : ℂ) * r)) • ξ + (z * r) • ξ := by
        rw [← add_smul]
        congr 1
        ring
      have hsub : (r * ((boostScalar ξ : ℂ) * c + z) - μ * c) • ξ = 0 := by
        rw [sub_smul, h1, hfst, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hξ)
    have ha_sq : ((boostScalar ξ : ℂ)) ^ 2 = 1 + ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast boostScalar_sq ξ
    have hquad_μ : z * (μ ^ 2 - (boostScalar ξ : ℂ) * (r + 1) * μ + r) = 0 := by
      have hc_rel : c * ((‖ξ‖ ^ 2 : ℝ) : ℂ) = μ * z - (boostScalar ξ : ℂ) * z := by
        linear_combination hsnd
      linear_combination -(μ - r * (boostScalar ξ : ℂ)) * hc_rel -
        ((‖ξ‖ ^ 2 : ℝ) : ℂ) * hcoeff1 - z * r * ha_sq
    have hquad_μ0 : μ ^ 2 - (boostScalar ξ : ℂ) * (r + 1) * μ + r = 0 :=
      (mul_eq_zero.mp hquad_μ).resolve_left hz_ne
    have hfac : (μ - r₁) * (μ - r₂) = 0 := by
      linear_combination hquad_μ0 - μ * hsum + hprod
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (sub_eq_zero.mp h2)
  · rintro (hμ | hμ)
    · rw [← hμ] at hq1
      obtain ⟨hv_ne, hv_eig, _⟩ := eigenvector_and_eigenspace_kreinCanonical_zero U hξ hUξ hq1
      have hmem : WithLp.toLp 2
          (((μ - (boostScalar ξ : ℂ)) / ((‖ξ‖ ^ 2 : ℝ) : ℂ)) • ξ, 1) ∈
            kreinSubspaceLift (Submodule.span ℂ ({ξ} : Set H)) := by
        simp [Submodule.mem_span_singleton]
      exact ⟨⟨_, hmem⟩, fun h0 ↦ hv_ne (congrArg Subtype.val h0), Subtype.ext hv_eig⟩
    · rw [← hμ] at hq2
      obtain ⟨hv_ne, hv_eig, _⟩ := eigenvector_and_eigenspace_kreinCanonical_zero U hξ hUξ hq2
      have hmem : WithLp.toLp 2
          (((μ - (boostScalar ξ : ℂ)) / ((‖ξ‖ ^ 2 : ℝ) : ℂ)) • ξ, 1) ∈
            kreinSubspaceLift (Submodule.span ℂ ({ξ} : Set H)) := by
        simp [Submodule.mem_span_singleton]
      exact ⟨⟨_, hmem⟩, fun h0 ↦ hv_ne (congrArg Subtype.val h0), Subtype.ext hv_eig⟩

/-- **Proposition 3.4 (`arXiv:2108.05703v2`, general phase `θ`)**: spectrum of
`kreinCanonical θ U ξ` is the `e^{iθ}`-rescaled image of the `θ = 0` spectrum. -/
theorem spectrum_kreinCanonical_of_apply_eq_smul
    (θ : ℝ) (U : unitary (H →L[ℂ] H)) {ξ : H} (hξ : ξ ≠ 0) {r : ℂ}
    (hr : ‖r‖ = 1) (hUξ : (U : H →L[ℂ] H) ξ = r • ξ)
    {r₁ r₂ : ℂ}
    (hsum : r₁ + r₂ = (boostScalar ξ : ℂ) * (r + 1))
    (hprod : r₁ * r₂ = r) :
    have : CompleteSpace ((Submodule.span ℂ ({ξ} : Set H))ᗮ) :=
      (Submodule.span ℂ ({ξ} : Set H)).isClosed_orthogonal.completeSpace_coe
    let hUorth : ∀ y ∈ (Submodule.span ℂ ({ξ} : Set H))ᗮ,
        (U : H →L[ℂ] H) y ∈ (Submodule.span ℂ ({ξ} : Set H))ᗮ :=
      unitary_mem_orthogonal_singleton U hξ hr hUξ
    spectrum ℂ (kreinOp (kreinCanonical θ U ξ)) =
      (Complex.exp ((θ : ℂ) * Complex.I) * ·) ''
        ({r₁, r₂} ∪ spectrum ℂ ((U : H →L[ℂ] H).restrict hUorth)) := by
  have hop :
      kreinOp (kreinCanonical θ U ξ) =
        Complex.exp ((θ : ℂ) * Complex.I) • kreinOp (kreinCanonical 0 U ξ) := by
    rw [kreinOp_kreinCanonical, kreinOp_kreinCanonical]
    simp
  rw [hop, spectrum_smul_complex _ (Complex.exp_ne_zero _),
    spectrum_kreinCanonical_zero_of_apply_eq_smul U hξ hr hUξ hsum hprod]

omit [CompleteSpace H] in
/-- **Proposition 3.4(2) (`arXiv:2108.05703v2`)**: `‖r₁‖ = ‖r₂‖⁻¹` and `‖k₁ • ξ‖ = ‖k₂ • ξ‖⁻¹`
when `r₁ * r₂ = r`, `r₁ + r₂ = a(r + 1)`, and `‖r‖ = 1`. -/
theorem norm_eq_inv_and_norm_smul_eq_inv_of_quadratic_roots
    {ξ : H} (hξ : ξ ≠ 0) {r r₁ r₂ : ℂ}
    (hr : ‖r‖ = 1)
    (hsum : r₁ + r₂ = (boostScalar ξ : ℂ) * (r + 1))
    (hprod : r₁ * r₂ = r) :
    let k₁ : ℂ := (r₁ - (boostScalar ξ : ℂ)) / ((‖ξ‖ ^ 2 : ℝ) : ℂ)
    let k₂ : ℂ := (r₂ - (boostScalar ξ : ℂ)) / ((‖ξ‖ ^ 2 : ℝ) : ℂ)
    ‖r₁‖ = ‖r₂‖⁻¹ ∧ ‖k₁ • ξ‖ = ‖k₂ • ξ‖⁻¹ := by
  intro k₁ k₂
  have hr_mul : ‖r₁‖ * ‖r₂‖ = 1 := by
    rw [← norm_mul, hprod, hr]
  have hr_eq : ‖r₁‖ = ‖r₂‖⁻¹ := eq_inv_of_mul_eq_one_left hr_mul
  have ha_sq : ((boostScalar ξ : ℂ)) ^ 2 = 1 + ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast boostScalar_sq ξ
  have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hnorm_sq_ne : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 hnorm_pos.ne'
  have hk_prod : k₁ * k₂ = -r / ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [k₁, k₂]
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hnorm_sq_ne hnorm_sq_ne) hnorm_sq_ne]
    calc
      (r₁ - (boostScalar ξ : ℂ)) * (r₂ - (boostScalar ξ : ℂ)) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)
          = (r₁ * r₂ - (boostScalar ξ : ℂ) * (r₁ + r₂) + ((boostScalar ξ : ℂ)) ^ 2) *
              ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by ring
      _ = (r - (boostScalar ξ : ℂ) * ((boostScalar ξ : ℂ) * (r + 1)) +
              (1 + ((‖ξ‖ ^ 2 : ℝ) : ℂ))) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
            rw [hprod, hsum, ha_sq]
      _ = (-r * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
            linear_combination -(r + 1) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) * ha_sq
      _ = -r * (((‖ξ‖ ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) := by ring
  have hk_mul : ‖k₁ • ξ‖ * ‖k₂ • ξ‖ = 1 := by
    rw [norm_smul, norm_smul]
    calc
      ‖k₁‖ * ‖ξ‖ * (‖k₂‖ * ‖ξ‖) = ‖k₁ * k₂‖ * ‖ξ‖ ^ 2 := by
        rw [norm_mul]; ring
      _ = (‖r‖ / ‖ξ‖ ^ 2) * ‖ξ‖ ^ 2 := by
        rw [hk_prod, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      _ = 1 := by
        rw [hr, div_mul_cancel₀ _ (pow_ne_zero 2 hnorm_pos.ne')]
  exact ⟨hr_eq, eq_inv_of_mul_eq_one_left hk_mul⟩

end Proposition3_4

/-! ### Part 3: Normal, self-adjoint, and involutory elements (Theorem 3.6, Props. 3.7–3.8) -/

section Theorem3_6_And_Props3_7_3_8

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Theorem 3.6(1) (`arXiv:2108.05703v2`)**: `S = kreinCanonical θ U ξ` is normal
(`IsStarNormal (kreinOp S)`) if and only if `U ξ = ξ`. -/
theorem isStarNormal_kreinOp_kreinCanonical_iff
    (θ : ℝ) (U : unitary (H →L[ℂ] H)) (ξ : H) :
    IsStarNormal (kreinOp (kreinCanonical θ U ξ)) ↔ (U : H →L[ℂ] H) ξ = ξ := by
  let c : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let M : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ) :=
    kreinBlockCLM ((U : H →L[ℂ] H) * boostPosOp ξ) ((U : H →L[ℂ] H) ξ) ξ (boostScalar ξ)
  have hS : kreinOp (kreinCanonical θ U ξ) = c • M := kreinOp_kreinCanonical θ U ξ
  have hcc : starRingEnd ℂ c * c = 1 := by
    dsimp only [c]
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp [mul_comm]
  have hccc : c * starRingEnd ℂ c = 1 := by rw [mul_comm, hcc]
  have hstar_smul : star (c • M) = starRingEnd ℂ c • star M := by
    rw [star_smul, RCLike.star_def]
  have hU_inner : inner ℂ ((U : H →L[ℂ] H) ξ) ((U : H →L[ℂ] H) ξ) = inner ℂ ξ ξ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    change inner ℂ ξ (((star (U : H →L[ℂ] H) * (U : H →L[ℂ] H)) ξ)) = inner ℂ ξ ξ
    rw [Unitary.coe_star_mul_self]; rfl
  have hMstarM :
      star M * M =
        kreinBlockCLM (boostPosOp ξ * boostPosOp ξ + (innerSL ℂ ξ).smulRight ξ)
          ((2 * (boostScalar ξ : ℂ)) • ξ)
          ((2 * (boostScalar ξ : ℂ)) • ξ)
          (inner ℂ ξ ξ + ((boostScalar ξ : ℂ)) ^ 2) := by
    dsimp only [M]
    rw [star_kreinBlockCLM, kreinBlockCLM_mul, star_mul, star_boostPosOp, Complex.conj_ofReal]
    have hUstarU :
        boostPosOp ξ * star (U : H →L[ℂ] H) * ((U : H →L[ℂ] H) * boostPosOp ξ) =
          boostPosOp ξ * boostPosOp ξ := by
      calc
        boostPosOp ξ * star (U : H →L[ℂ] H) * ((U : H →L[ℂ] H) * boostPosOp ξ)
            = boostPosOp ξ * (star (U : H →L[ℂ] H) * (U : H →L[ℂ] H)) * boostPosOp ξ := by
              simp only [mul_assoc]
        _ = boostPosOp ξ * 1 * boostPosOp ξ := by rw [Unitary.coe_star_mul_self]
        _ = boostPosOp ξ * boostPosOp ξ := by rw [mul_one]
    have h12 :
        (boostPosOp ξ * star (U : H →L[ℂ] H)) ((U : H →L[ℂ] H) ξ) +
          (boostScalar ξ : ℂ) • ξ = (2 * (boostScalar ξ : ℂ)) • ξ := by
      have hUξ : (star (U : H →L[ℂ] H)) ((U : H →L[ℂ] H) ξ) = ξ := by
        change ((star (U : H →L[ℂ] H) * (U : H →L[ℂ] H)) ξ) = ξ
        rw [Unitary.coe_star_mul_self]; rfl
      change boostPosOp ξ ((star (U : H →L[ℂ] H)) ((U : H →L[ℂ] H) ξ)) + _ = _
      rw [hUξ, boostPosOp_apply_self, ← add_smul]
      congr 1
      ring
    rw [hUstarU, h12, Complex.conj_ofReal, h12, hU_inner, sq]
  have hMMstar :
      M * star M =
        kreinBlockCLM
          ((U : H →L[ℂ] H) * boostPosOp ξ * (boostPosOp ξ * star (U : H →L[ℂ] H)) +
            (innerSL ℂ ((U : H →L[ℂ] H) ξ)).smulRight ((U : H →L[ℂ] H) ξ))
          ((2 * (boostScalar ξ : ℂ)) • ((U : H →L[ℂ] H) ξ))
          ((2 * (boostScalar ξ : ℂ)) • ((U : H →L[ℂ] H) ξ))
          (inner ℂ ξ ξ + ((boostScalar ξ : ℂ)) ^ 2) := by
    dsimp only [M]
    rw [star_kreinBlockCLM, kreinBlockCLM_mul, star_mul, star_boostPosOp, Complex.conj_ofReal]
    have h12 :
        ((U : H →L[ℂ] H) * boostPosOp ξ) ξ + (boostScalar ξ : ℂ) • ((U : H →L[ℂ] H) ξ) =
          (2 * (boostScalar ξ : ℂ)) • ((U : H →L[ℂ] H) ξ) := by
      change (U : H →L[ℂ] H) (boostPosOp ξ ξ) + _ = _
      rw [boostPosOp_apply_self, map_smul, ← add_smul]
      congr 1
      ring
    have h21 :
        star (boostPosOp ξ * star (U : H →L[ℂ] H)) ξ +
          (boostScalar ξ : ℂ) • ((U : H →L[ℂ] H) ξ) =
          (2 * (boostScalar ξ : ℂ)) • ((U : H →L[ℂ] H) ξ) := by
      rw [star_mul, star_star, star_boostPosOp]
      exact h12
    rw [h12, h21, sq]
  constructor
  · intro hnorm
    have hcomm : star (kreinOp (kreinCanonical θ U ξ)) * kreinOp (kreinCanonical θ U ξ) =
        kreinOp (kreinCanonical θ U ξ) * star (kreinOp (kreinCanonical θ U ξ)) :=
      hnorm.star_comm_self
    rw [hS, hstar_smul, smul_mul_smul_comm, smul_mul_smul_comm, hcc, hccc, one_smul, one_smul,
      hMstarM, hMMstar, kreinBlockCLM_eq_iff] at hcomm
    have h2a_ne : (2 * (boostScalar ξ : ℂ)) ≠ 0 := by
      refine mul_ne_zero two_ne_zero ?_
      exact_mod_cast boostScalar_ne_zero ξ
    exact ((smul_right_inj h2a_ne).mp hcomm.2.1).symm
  · intro hUξ
    refine ⟨?_⟩
    change star (kreinOp (kreinCanonical θ U ξ)) * kreinOp (kreinCanonical θ U ξ) =
      kreinOp (kreinCanonical θ U ξ) * star (kreinOp (kreinCanonical θ U ξ))
    rw [hS, hstar_smul, smul_mul_smul_comm, smul_mul_smul_comm, hcc, hccc, one_smul, one_smul,
      hMstarM, hMMstar, hUξ, kreinBlockCLM_eq_iff]
    refine ⟨?_, rfl, rfl, rfl⟩
    have hcommU : (U : H →L[ℂ] H) * boostPosOp ξ = boostPosOp ξ * (U : H →L[ℂ] H) :=
      (commute_unitary_boostPosOp (by simpa using hUξ : (U : H →L[ℂ] H) ξ = (1 : ℂ) • ξ)).eq
    calc
      boostPosOp ξ * boostPosOp ξ + (innerSL ℂ ξ).smulRight ξ
          = boostPosOp ξ * boostPosOp ξ * 1 + (innerSL ℂ ξ).smulRight ξ := by rw [mul_one]
      _ = boostPosOp ξ * boostPosOp ξ * ((U : H →L[ℂ] H) * star (U : H →L[ℂ] H)) +
            (innerSL ℂ ξ).smulRight ξ := by
          rw [← Unitary.coe_star, Unitary.coe_mul_star_self]
      _ = (boostPosOp ξ * (boostPosOp ξ * (U : H →L[ℂ] H))) * star (U : H →L[ℂ] H) +
            (innerSL ℂ ξ).smulRight ξ := by simp only [mul_assoc]
      _ = (boostPosOp ξ * ((U : H →L[ℂ] H) * boostPosOp ξ)) * star (U : H →L[ℂ] H) +
            (innerSL ℂ ξ).smulRight ξ := by rw [← hcommU]
      _ = ((boostPosOp ξ * (U : H →L[ℂ] H)) * boostPosOp ξ) * star (U : H →L[ℂ] H) +
            (innerSL ℂ ξ).smulRight ξ := by simp only [mul_assoc]
      _ = (((U : H →L[ℂ] H) * boostPosOp ξ) * boostPosOp ξ) * star (U : H →L[ℂ] H) +
            (innerSL ℂ ξ).smulRight ξ := by rw [← hcommU]
      _ = (U : H →L[ℂ] H) * boostPosOp ξ * (boostPosOp ξ * star (U : H →L[ℂ] H)) +
            (innerSL ℂ ξ).smulRight ξ := by simp only [mul_assoc]

/-- **Theorem 3.6(2) (`arXiv:2108.05703v2`)**: `S = kreinCanonical θ U ξ` is unitary
(`kreinOp S ∈ unitary _`) if and only if `ξ = 0`. -/
theorem kreinOp_kreinCanonical_mem_unitary_iff
    (θ : ℝ) (U : unitary (H →L[ℂ] H)) (ξ : H) :
    kreinOp (kreinCanonical θ U ξ) ∈
      unitary (WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) ↔ ξ = 0 := by
  constructor
  · intro hunit
    have hnorm : IsStarNormal (kreinOp (kreinCanonical θ U ξ)) :=
      ⟨(Unitary.mem_iff.mp hunit).1.trans (Unitary.mem_iff.mp hunit).2.symm⟩
    have hUξ : (U : H →L[ℂ] H) ξ = ξ :=
      (isStarNormal_kreinOp_kreinCanonical_iff θ U ξ).mp hnorm
    have hmul : star (kreinOp (kreinCanonical θ U ξ)) * kreinOp (kreinCanonical θ U ξ) = 1 :=
      (Unitary.mem_iff.mp hunit).1
    have hexp :
        Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      simp
    rw [star_kreinOp_kreinCanonical, kreinOp_kreinCanonical, smul_mul_smul_comm, hexp, one_smul,
      kreinBlockCLM_mul, ← kreinBlockCLM_one, kreinBlockCLM_eq_iff] at hmul
    have h12 := hmul.2.1
    have hUstarξ : (star (U : H →L[ℂ] H)) ((U : H →L[ℂ] H) ξ) = ξ := by
      change ((star (U : H →L[ℂ] H) * (U : H →L[ℂ] H)) ξ) = ξ
      rw [Unitary.coe_star_mul_self]; rfl
    rw [star_mul, star_boostPosOp] at h12
    change boostPosOp ξ ((star (U : H →L[ℂ] H)) ((U : H →L[ℂ] H) ξ)) +
      (boostScalar ξ : ℂ) • ξ = 0 at h12
    rw [hUstarξ, boostPosOp_apply_self, ← add_smul] at h12
    have h2a_ne : (boostScalar ξ : ℂ) + (boostScalar ξ : ℂ) ≠ 0 := by
      rw [← two_mul]
      refine mul_ne_zero two_ne_zero ?_
      exact_mod_cast boostScalar_ne_zero ξ
    exact (smul_eq_zero.mp h12).resolve_left h2a_ne
  · rintro rfl
    have hexp1 :
        Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    have hexp2 :
        Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [Unitary.mem_iff, star_kreinOp_kreinCanonical, kreinOp_kreinCanonical, boostPosOp_zero,
      boostScalar_zero, map_zero, mul_one, Complex.ofReal_one]
    constructor
    · rw [smul_mul_smul_comm, hexp1, one_smul, kreinBlockCLM_mul, ← kreinBlockCLM_one,
        kreinBlockCLM_eq_iff]
      simp
    · rw [smul_mul_smul_comm, hexp2, one_smul, kreinBlockCLM_mul, ← kreinBlockCLM_one,
        kreinBlockCLM_eq_iff]
      simp

/-- **Theorem 3.6(3) (`arXiv:2108.05703v2`, repaired)**: if `S = kreinCanonical θ U ξ` is normal
(`U ξ = ξ`) with `ξ ≠ 0`, then `σ(S) = e^{iθ} ({a + ‖ξ‖, a - ‖ξ‖} ∪ σ(U|_{⟨ξ⟩⊥}))`, where
`a + ‖ξ‖ > 1 > a - ‖ξ‖ > 0` with `(a + ‖ξ‖)(a - ‖ξ‖) = 1`, and the eigenspaces of
`e^{iθ}(a ± ‖ξ‖)` are spanned by `(± ‖ξ‖⁻¹ • ξ, 1)`. -/
theorem spectrum_kreinOp_of_isStarNormal_kreinCanonical
    (θ : ℝ) (U : unitary (H →L[ℂ] H)) {ξ : H} (hξ : ξ ≠ 0)
    (hnorm : IsStarNormal (kreinOp (kreinCanonical θ U ξ))) :
    have : CompleteSpace ((Submodule.span ℂ ({ξ} : Set H))ᗮ) :=
      (Submodule.span ℂ ({ξ} : Set H)).isClosed_orthogonal.completeSpace_coe
    let hUξ : (U : H →L[ℂ] H) ξ = ξ :=
      (isStarNormal_kreinOp_kreinCanonical_iff θ U ξ).mp hnorm
    let hUorth : ∀ y ∈ (Submodule.span ℂ ({ξ} : Set H))ᗮ,
        (U : H →L[ℂ] H) y ∈ (Submodule.span ℂ ({ξ} : Set H))ᗮ :=
      unitary_mem_orthogonal_singleton U hξ norm_one (by simpa using hUξ)
    let r₁ : ℝ := boostScalar ξ + ‖ξ‖
    let r₂ : ℝ := boostScalar ξ - ‖ξ‖
    spectrum ℂ (kreinOp (kreinCanonical θ U ξ)) =
      (Complex.exp ((θ : ℂ) * Complex.I) * ·) ''
        ({(r₁ : ℂ), (r₂ : ℂ)} ∪ spectrum ℂ ((U : H →L[ℂ] H).restrict hUorth)) ∧
      1 < r₁ ∧ 0 < r₂ ∧ r₂ < 1 ∧ r₁ * r₂ = 1 ∧
      kreinOp (kreinCanonical θ U ξ)
          (WithLp.toLp 2 ((((‖ξ‖ : ℝ)⁻¹ : ℝ) : ℂ) • ξ, 1)) =
        (Complex.exp ((θ : ℂ) * Complex.I) * (r₁ : ℂ)) •
          WithLp.toLp 2 ((((‖ξ‖ : ℝ)⁻¹ : ℝ) : ℂ) • ξ, 1) ∧
      kreinOp (kreinCanonical θ U ξ)
          (WithLp.toLp 2 ((-(((‖ξ‖ : ℝ)⁻¹ : ℝ) : ℂ)) • ξ, 1)) =
        (Complex.exp ((θ : ℂ) * Complex.I) * (r₂ : ℂ)) •
          WithLp.toLp 2 ((-(((‖ξ‖ : ℝ)⁻¹ : ℝ) : ℂ)) • ξ, 1) := by
  have : CompleteSpace ((Submodule.span ℂ ({ξ} : Set H))ᗮ) :=
    (Submodule.span ℂ ({ξ} : Set H)).isClosed_orthogonal.completeSpace_coe
  have hUξ : (U : H →L[ℂ] H) ξ = ξ :=
    (isStarNormal_kreinOp_kreinCanonical_iff θ U ξ).mp hnorm
  have hUξ' : (U : H →L[ℂ] H) ξ = (1 : ℂ) • ξ := by simpa using hUξ
  let r₁ : ℝ := boostScalar ξ + ‖ξ‖
  let r₂ : ℝ := boostScalar ξ - ‖ξ‖
  have hsum : ((r₁ : ℂ) + (r₂ : ℂ)) = (boostScalar ξ : ℂ) * ((1 : ℂ) + 1) := by
    dsimp only [r₁, r₂]
    push_cast
    ring
  have hprod_real : r₁ * r₂ = 1 := by
    dsimp only [r₁, r₂]
    nlinarith [boostScalar_sq ξ]
  have hprod : ((r₁ : ℂ) * (r₂ : ℂ)) = 1 := by
    exact_mod_cast hprod_real
  have hspec := spectrum_kreinCanonical_of_apply_eq_smul θ U hξ norm_one hUξ' hsum hprod
  have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have ha_gt_one : 1 < boostScalar ξ := one_lt_boostScalar_iff.mpr hξ
  have hr₁_gt_one : 1 < r₁ := by dsimp only [r₁]; linarith
  have hr₂_pos : 0 < r₂ := by
    have hpos1 : 0 < r₁ := by linarith
    nlinarith [hprod_real]
  have hr₂_lt_one : r₂ < 1 := by
    nlinarith [hprod_real, hr₁_gt_one]
  have hq1 : ((r₁ : ℂ)) ^ 2 - (boostScalar ξ : ℂ) * ((1 : ℂ) + 1) * (r₁ : ℂ) + 1 = 0 := by
    have h1 : ((r₁ : ℂ)) ^ 2 - ((r₁ : ℂ) + (r₂ : ℂ)) * (r₁ : ℂ) + (r₁ : ℂ) * (r₂ : ℂ) = 0 := by
      ring
    rwa [hsum, hprod] at h1
  have hq2 : ((r₂ : ℂ)) ^ 2 - (boostScalar ξ : ℂ) * ((1 : ℂ) + 1) * (r₂ : ℂ) + 1 = 0 := by
    have h2 : ((r₂ : ℂ)) ^ 2 - ((r₁ : ℂ) + (r₂ : ℂ)) * (r₂ : ℂ) + (r₁ : ℂ) * (r₂ : ℂ) = 0 := by
      ring
    rwa [hsum, hprod] at h2
  have hk1_eq :
      ((r₁ : ℂ) - (boostScalar ξ : ℂ)) / ((‖ξ‖ ^ 2 : ℝ) : ℂ) =
        (((‖ξ‖ : ℝ)⁻¹ : ℝ) : ℂ) := by
    dsimp only [r₁]
    have hn : ((‖ξ‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hnorm_pos.ne'
    push_cast
    field_simp [hn]
    ring
  have hk2_eq :
      ((r₂ : ℂ) - (boostScalar ξ : ℂ)) / ((‖ξ‖ ^ 2 : ℝ) : ℂ) =
        -(((‖ξ‖ : ℝ)⁻¹ : ℝ) : ℂ) := by
    dsimp only [r₂]
    have hn : ((‖ξ‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hnorm_pos.ne'
    push_cast
    field_simp [hn]
    ring
  have heig10 := (eigenvector_and_eigenspace_kreinCanonical_zero U hξ hUξ' hq1).2.1
  have heig20 := (eigenvector_and_eigenspace_kreinCanonical_zero U hξ hUξ' hq2).2.1
  rw [hk1_eq] at heig10
  rw [hk2_eq] at heig20
  have hop_smul (w : WithLp 2 (H × ℂ)) :
      kreinOp (kreinCanonical θ U ξ) w =
        Complex.exp ((θ : ℂ) * Complex.I) • kreinOp (kreinCanonical 0 U ξ) w := by
    rw [kreinOp_kreinCanonical, kreinOp_kreinCanonical, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, one_smul, smul_apply]
  refine ⟨hspec, hr₁_gt_one, hr₂_pos, hr₂_lt_one, hprod_real, ?_, ?_⟩
  · rw [hop_smul, heig10, smul_smul]
  · rw [hop_smul, heig20, smul_smul]

/-- **Counterexample to `arXiv:2108.05703v2`, Theorem 3.6(3)**: on `H = ℂ` with `θ = π / 2`,
`U = 1`, and `ξ = 1 ≠ 0`, `S = kreinCanonical (π / 2) 1 1` is normal with `i(√2 + 1) ∈ σ(S)`
(nonzero imaginary part), whereas the unshifted set `{a ± ‖ξ‖} ∪ σ(U|_{⟨ξ⟩⊥}) = {√2 + 1, √2 - 1}`
lies entirely in `ℝ`. -/
theorem exists_kreinCanonical_isStarNormal_spectrum_ne_unshifted :
    let U : unitary (ℂ →L[ℂ] ℂ) := 1
    let ξ : ℂ := 1
    let S : kreinIsometryGroup ℂ := kreinCanonical (Real.pi / 2) U ξ
    have : CompleteSpace ((Submodule.span ℂ ({ξ} : Set ℂ))ᗮ) :=
      (Submodule.span ℂ ({ξ} : Set ℂ)).isClosed_orthogonal.completeSpace_coe
    let hUorth : ∀ y ∈ (Submodule.span ℂ ({ξ} : Set ℂ))ᗮ,
        (U : ℂ →L[ℂ] ℂ) y ∈ (Submodule.span ℂ ({ξ} : Set ℂ))ᗮ :=
      unitary_mem_orthogonal_singleton U one_ne_zero norm_one (by simp [U])
    ξ ≠ 0 ∧ IsStarNormal (kreinOp S) ∧
      spectrum ℂ (kreinOp S) ≠
        ({((boostScalar ξ + ‖ξ‖ : ℝ) : ℂ), ((boostScalar ξ - ‖ξ‖ : ℝ) : ℂ)} ∪
          spectrum ℂ ((U : ℂ →L[ℂ] ℂ).restrict hUorth)) := by
  intro U ξ S _ hUorth
  have hnorm : IsStarNormal (kreinOp S) :=
    (isStarNormal_kreinOp_kreinCanonical_iff (Real.pi / 2) U ξ).mpr (by simp [U])
  have hspec :=
    (spectrum_kreinOp_of_isStarNormal_kreinCanonical (Real.pi / 2) U one_ne_zero hnorm).1
  have hexp : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have hmem :
      Complex.I * ((boostScalar ξ + ‖ξ‖ : ℝ) : ℂ) ∈ spectrum ℂ (kreinOp S) := by
    rw [← hexp, hspec]
    exact ⟨((boostScalar ξ + ‖ξ‖ : ℝ) : ℂ), Or.inl (Or.inl rfl), rfl⟩
  have hsub : Subsingleton ((Submodule.span ℂ ({ξ} : Set ℂ))ᗮ) := by
    refine ⟨fun y z ↦ Subtype.ext ?_⟩
    have hy0 : (y : ℂ) = 0 := by
      simpa [ξ] using Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
    have hz0 : (z : ℂ) = 0 := by
      simpa [ξ] using Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.2
    exact hy0.trans hz0.symm
  have hempty : spectrum ℂ ((U : ℂ →L[ℂ] ℂ).restrict hUorth) = ∅ := by
    ext μ
    simp only [spectrum.mem_iff, mem_empty_iff_false, iff_false, Classical.not_not]
    exact isUnit_iff_exists.mpr
      ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  refine ⟨one_ne_zero, hnorm, ?_⟩
  intro heq
  rw [heq, hempty, union_empty, mem_insert_iff, mem_singleton_iff] at hmem
  have him : (Complex.I * ((boostScalar ξ + ‖ξ‖ : ℝ) : ℂ)).im = 0 := by
    rcases hmem with h1 | h2
    · simpa using congrArg Complex.im h1
    · simpa using congrArg Complex.im h2
  simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
    Complex.ofReal_re, one_mul, zero_add] at him
  linarith [boostScalar_pos ξ, norm_pos_iff.mpr (one_ne_zero : ξ ≠ 0)]

/-- **Theorem 3.6(4) (`arXiv:2108.05703v2`, boundary fixed points)**: for a non-unitary normal
element `S = kreinCanonical θ U ξ` (`U ξ = ξ`, `ξ ≠ 0`), the two unit-sphere points
`± ‖ξ‖⁻¹ • ξ` are fixed by the projective Möbius action `kreinMoebiusMap S`. -/
theorem ballBoundaryFixed_of_isStarNormal_kreinCanonical
    (θ : ℝ) (U : unitary (H →L[ℂ] H)) {ξ : H} (hξ : ξ ≠ 0)
    (hnorm : IsStarNormal (kreinOp (kreinCanonical θ U ξ))) :
    let vPlus : H := (((‖ξ‖ : ℝ)⁻¹ : ℝ) : ℂ) • ξ
    let vMinus : H := (-(((‖ξ‖ : ℝ)⁻¹ : ℝ) : ℂ)) • ξ
    ‖vPlus‖ = 1 ∧ ‖vMinus‖ = 1 ∧
      kreinMoebiusMap (kreinCanonical θ U ξ) vPlus = vPlus ∧
      kreinMoebiusMap (kreinCanonical θ U ξ) vMinus = vMinus := by
  intro vPlus vMinus
  have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hvPlus_norm : ‖vPlus‖ = 1 := by
    dsimp only [vPlus]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hvMinus_norm : ‖vMinus‖ = 1 := by
    dsimp only [vMinus]
    rw [neg_smul, norm_neg]
    exact hvPlus_norm
  have hspec := spectrum_kreinOp_of_isStarNormal_kreinCanonical θ U hξ hnorm
  obtain ⟨_, hr₁_gt, hr₂_pos, _, _, heig1, heig2⟩ := hspec
  let μ₁ : ℂ := Complex.exp ((θ : ℂ) * Complex.I) * ((boostScalar ξ + ‖ξ‖ : ℝ) : ℂ)
  let μ₂ : ℂ := Complex.exp ((θ : ℂ) * Complex.I) * ((boostScalar ξ - ‖ξ‖ : ℝ) : ℂ)
  have hμ₁_ne : μ₁ ≠ 0 := by
    refine mul_ne_zero (Complex.exp_ne_zero _) ?_
    exact_mod_cast (zero_lt_one.trans hr₁_gt).ne'
  have hμ₂_ne : μ₂ ≠ 0 := by
    refine mul_ne_zero (Complex.exp_ne_zero _) ?_
    exact_mod_cast hr₂_pos.ne'
  have hfix1 : kreinMoebiusMap (kreinCanonical θ U ξ) vPlus = vPlus := by
    rw [kreinMoebiusMap_def]
    have hfst := congrArg (fun w : WithLp 2 (H × ℂ) ↦ (WithLp.ofLp w).1) heig1
    have hsnd := congrArg (fun w : WithLp 2 (H × ℂ) ↦ (WithLp.ofLp w).2) heig1
    simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one] at hfst hsnd
    change ((WithLp.ofLp (kreinOp (kreinCanonical θ U ξ) (WithLp.toLp 2 (vPlus, 1)))).2)⁻¹ •
      (WithLp.ofLp (kreinOp (kreinCanonical θ U ξ) (WithLp.toLp 2 (vPlus, 1)))).1 = vPlus
    rw [hfst, hsnd, inv_smul_smul₀ hμ₁_ne]
  have hfix2 : kreinMoebiusMap (kreinCanonical θ U ξ) vMinus = vMinus := by
    rw [kreinMoebiusMap_def]
    have hfst := congrArg (fun w : WithLp 2 (H × ℂ) ↦ (WithLp.ofLp w).1) heig2
    have hsnd := congrArg (fun w : WithLp 2 (H × ℂ) ↦ (WithLp.ofLp w).2) heig2
    simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one] at hfst hsnd
    change ((WithLp.ofLp (kreinOp (kreinCanonical θ U ξ) (WithLp.toLp 2 (vMinus, 1)))).2)⁻¹ •
      (WithLp.ofLp (kreinOp (kreinCanonical θ U ξ) (WithLp.toLp 2 (vMinus, 1)))).1 = vMinus
    rw [hfst, hsnd, inv_smul_smul₀ hμ₂_ne]
  exact ⟨hvPlus_norm, hvMinus_norm, hfix1, hfix2⟩

/-- **Proposition 3.7(1) (`arXiv:2108.05703v2`)**: `T : kreinIsometryGroup H` is self-adjoint
(`IsSelfAdjoint (kreinOp T)`) if and only if
`kreinOp T = ± kreinBlockCLM (U * boostPosOp ξ) ξ ξ (boostScalar ξ)` for a unitary and
involutory operator `U : unitary (H →L[ℂ] H)` (`U ^ 2 = 1`) satisfying `U ξ = ξ`. -/
theorem isSelfAdjoint_kreinOp_iff (T : kreinIsometryGroup H) :
    IsSelfAdjoint (kreinOp T) ↔
      ∃ (s : ℝ) (U : unitary (H →L[ℂ] H)) (ξ : H),
        (s = 1 ∨ s = -1) ∧ U ^ 2 = 1 ∧ (U : H →L[ℂ] H) ξ = ξ ∧
        kreinOp T =
          (s : ℂ) •
            kreinBlockCLM ((U : H →L[ℂ] H) * boostPosOp ξ) ξ ξ (boostScalar ξ) := by
  constructor
  · intro hsa
    obtain ⟨θ, U, ξ, rfl⟩ := exists_kreinCanonical_eq T
    have hnorm : IsStarNormal (kreinOp (kreinCanonical θ U ξ)) := hsa.isStarNormal
    have hUξ : (U : H →L[ℂ] H) ξ = ξ :=
      (isStarNormal_kreinOp_kreinCanonical_iff θ U ξ).mp hnorm
    have hstar_eq : star (kreinOp (kreinCanonical θ U ξ)) = kreinOp (kreinCanonical θ U ξ) :=
      hsa.star_eq
    let c : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    rw [star_kreinOp_kreinCanonical, kreinOp_kreinCanonical, star_mul, star_boostPosOp,
      kreinBlockCLM_smul, kreinBlockCLM_smul, kreinBlockCLM_eq_iff] at hstar_eq
    have ha_ne : ((boostScalar ξ : ℂ)) ≠ 0 := by
      exact_mod_cast boostScalar_ne_zero ξ
    have hc_conj : Complex.exp (-(θ : ℂ) * Complex.I) = c :=
      mul_right_cancel₀ ha_ne hstar_eq.2.2.2
    have h2 : Complex.exp (2 * (θ : ℂ) * Complex.I) = 1 := by
      have hcc : Complex.exp (-(θ : ℂ) * Complex.I) * c = 1 := by
        dsimp only [c]
        rw [← Complex.exp_add]
        simp
      rw [hc_conj] at hcc
      have h2' : 2 * (θ : ℂ) * Complex.I = (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I := by ring
      rw [h2', Complex.exp_add]
      exact hcc
    obtain ⟨s, hs, hc_s⟩ := (exp_two_mul_I_eq_one_iff θ).mp h2
    have hc_ne : c ≠ 0 := Complex.exp_ne_zero _
    have hUA_sa : boostPosOp ξ * star (U : H →L[ℂ] H) = (U : H →L[ℂ] H) * boostPosOp ξ := by
      apply smul_right_injective _ hc_ne
      conv_lhs => rw [← hc_conj]
      exact hstar_eq.1
    have hcommU : (U : H →L[ℂ] H) * boostPosOp ξ = boostPosOp ξ * (U : H →L[ℂ] H) :=
      (commute_unitary_boostPosOp (by simpa using hUξ : (U : H →L[ℂ] H) ξ = (1 : ℂ) • ξ)).eq
    rw [hcommU] at hUA_sa
    have hU_sa : star (U : H →L[ℂ] H) = (U : H →L[ℂ] H) :=
      (isUnit_boostPosOp ξ).mul_right_inj.mp hUA_sa
    have hU_sq : U ^ 2 = 1 := by
      ext1
      calc
        ((U ^ 2 : unitary (H →L[ℂ] H)) : H →L[ℂ] H)
            = (U : H →L[ℂ] H) * (U : H →L[ℂ] H) := by simp [sq]
        _ = star (U : H →L[ℂ] H) * (U : H →L[ℂ] H) := by rw [hU_sa]
        _ = 1 := Unitary.coe_star_mul_self U
    refine ⟨s, U, ξ, hs, hU_sq, hUξ, ?_⟩
    rw [kreinOp_kreinCanonical, hUξ, hc_s]
  · rintro ⟨s, U, ξ, hs, hU_sq, hUξ, hT⟩
    rw [IsSelfAdjoint, hT]
    have hU_sa : star (U : H →L[ℂ] H) = (U : H →L[ℂ] H) := by
      have hmul : (U : H →L[ℂ] H) * (U : H →L[ℂ] H) = 1 := by
        simpa [sq] using congrArg Subtype.val hU_sq
      calc
        star (U : H →L[ℂ] H) = star (U : H →L[ℂ] H) * 1 := by rw [mul_one]
        _ = star (U : H →L[ℂ] H) * ((U : H →L[ℂ] H) * (U : H →L[ℂ] H)) := by rw [hmul]
        _ = (star (U : H →L[ℂ] H) * (U : H →L[ℂ] H)) * (U : H →L[ℂ] H) := by
              simp only [mul_assoc]
        _ = 1 * (U : H →L[ℂ] H) := by rw [Unitary.coe_star_mul_self]
        _ = (U : H →L[ℂ] H) := one_mul _
    have hcommU : (U : H →L[ℂ] H) * boostPosOp ξ = boostPosOp ξ * (U : H →L[ℂ] H) :=
      (commute_unitary_boostPosOp (by simpa using hUξ : (U : H →L[ℂ] H) ξ = (1 : ℂ) • ξ)).eq
    rw [star_smul, star_kreinBlockCLM, star_mul, star_boostPosOp, hU_sa, ← hcommU,
      RCLike.star_def, Complex.conj_ofReal, Complex.conj_ofReal]

/-- **Proposition 3.7(2) (`arXiv:2108.05703v2`, repaired)**: for a self-adjoint element
`kreinOp T = s • kreinBlockCLM (U * boostPosOp ξ) ξ ξ (boostScalar ξ)` with `s ∈ {1, -1}`,
`U ^ 2 = 1`, `U ξ = ξ`, and `ξ ≠ 0`, `σ(T) = s • ({a + ‖ξ‖, a - ‖ξ‖} ∪ σ(U|_{⟨ξ⟩⊥}))` where
`σ(U|_{⟨ξ⟩⊥}) ⊆ {1, -1}`. -/
theorem spectrum_kreinOp_of_isSelfAdjoint
    (T : kreinIsometryGroup H) {s : ℝ} {U : unitary (H →L[ℂ] H)} {ξ : H}
    (hξ : ξ ≠ 0) (hs : s = 1 ∨ s = -1) (hU_sq : U ^ 2 = 1) (hUξ : (U : H →L[ℂ] H) ξ = ξ)
    (hT :
      kreinOp T =
        (s : ℂ) • kreinBlockCLM ((U : H →L[ℂ] H) * boostPosOp ξ) ξ ξ (boostScalar ξ)) :
    have : CompleteSpace ((Submodule.span ℂ ({ξ} : Set H))ᗮ) :=
      (Submodule.span ℂ ({ξ} : Set H)).isClosed_orthogonal.completeSpace_coe
    let hUorth : ∀ y ∈ (Submodule.span ℂ ({ξ} : Set H))ᗮ,
        (U : H →L[ℂ] H) y ∈ (Submodule.span ℂ ({ξ} : Set H))ᗮ :=
      unitary_mem_orthogonal_singleton U hξ norm_one (by simpa using hUξ)
    spectrum ℂ (kreinOp T) =
      ((s : ℂ) * ·) ''
        ({((boostScalar ξ + ‖ξ‖ : ℝ) : ℂ), ((boostScalar ξ - ‖ξ‖ : ℝ) : ℂ)} ∪
          spectrum ℂ ((U : H →L[ℂ] H).restrict hUorth)) ∧
      spectrum ℂ ((U : H →L[ℂ] H).restrict hUorth) ⊆ {1, -1} := by
  have : CompleteSpace ((Submodule.span ℂ ({ξ} : Set H))ᗮ) :=
    (Submodule.span ℂ ({ξ} : Set H)).isClosed_orthogonal.completeSpace_coe
  have hs_ne : (s : ℂ) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hT_eq : kreinOp T = (s : ℂ) • kreinOp (kreinCanonical 0 U ξ) := by
    rw [hT, kreinOp_kreinCanonical, hUξ]
    simp
  have hnorm0 : IsStarNormal (kreinOp (kreinCanonical 0 U ξ)) :=
    (isStarNormal_kreinOp_kreinCanonical_iff 0 U ξ).mpr hUξ
  have hspec0 := (spectrum_kreinOp_of_isStarNormal_kreinCanonical 0 U hξ hnorm0).1
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, image_id'] at hspec0
  refine ⟨?_, ?_⟩
  · rw [hT_eq, spectrum_smul_complex (s : ℂ) hs_ne, hspec0]
  · refine spectrum_subset_one_neg_one_of_mul_self_eq_one _ ?_
    ext y
    have hmul := congrArg Subtype.val hU_sq
    simp only [sq, Submonoid.coe_mul] at hmul
    exact DFunLike.congr_fun hmul (y : H)

/-- **Counterexamples to `arXiv:2108.05703v2`, Proposition 3.7(2)**: on `H = ℂ` with `U = 1`
and `ξ = 1 ≠ 0`, both `Tm = kreinCanonical π 1 1` (outer sign `-1`) and `Tp = kreinCanonical 0 1 1`
(outer sign `+1`) are self-adjoint elements of `kreinIsometryGroup ℂ` with
`σ(Tm) = {-(√2 + 1), -(√2 - 1)}` and `σ(Tp) = {√2 + 1, √2 - 1}`, neither of which equals the
source's `{a + ‖ξ‖, a - ‖ξ‖, 1, -1}`. -/
theorem exists_isSelfAdjoint_kreinOp_spectrum_ne :
    let U : unitary (ℂ →L[ℂ] ℂ) := 1
    let ξ : ℂ := 1
    let Tm : kreinIsometryGroup ℂ := kreinCanonical Real.pi U ξ
    let Tp : kreinIsometryGroup ℂ := kreinCanonical 0 U ξ
    ξ ≠ 0 ∧
      IsSelfAdjoint (kreinOp Tm) ∧
      spectrum ℂ (kreinOp Tm) ≠
        {((boostScalar ξ + ‖ξ‖ : ℝ) : ℂ), ((boostScalar ξ - ‖ξ‖ : ℝ) : ℂ), 1, -1} ∧
      IsSelfAdjoint (kreinOp Tp) ∧
      spectrum ℂ (kreinOp Tp) ≠
        {((boostScalar ξ + ‖ξ‖ : ℝ) : ℂ), ((boostScalar ξ - ‖ξ‖ : ℝ) : ℂ), 1, -1} := by
  intro U ξ Tm Tp
  have hU_sq : U ^ 2 = 1 := one_pow 2
  have hUξ : (U : ℂ →L[ℂ] ℂ) ξ = ξ := by simp [U]
  have hTm_form :
      kreinOp Tm =
        ((-1 : ℝ) : ℂ) •
          kreinBlockCLM ((U : ℂ →L[ℂ] ℂ) * boostPosOp ξ) ξ ξ (boostScalar ξ) := by
    dsimp only [Tm]
    rw [kreinOp_kreinCanonical, Complex.exp_pi_mul_I, hUξ]
    norm_num
  have hTp_form :
      kreinOp Tp =
        ((1 : ℝ) : ℂ) •
          kreinBlockCLM ((U : ℂ →L[ℂ] ℂ) * boostPosOp ξ) ξ ξ (boostScalar ξ) := by
    dsimp only [Tp]
    rw [kreinOp_kreinCanonical, Complex.ofReal_zero, zero_mul, Complex.exp_zero, hUξ,
      Complex.ofReal_one]
  have hsa_m : IsSelfAdjoint (kreinOp Tm) :=
    (isSelfAdjoint_kreinOp_iff Tm).mpr ⟨-1, U, ξ, Or.inr rfl, hU_sq, hUξ, hTm_form⟩
  have hsa_p : IsSelfAdjoint (kreinOp Tp) :=
    (isSelfAdjoint_kreinOp_iff Tp).mpr ⟨1, U, ξ, Or.inl rfl, hU_sq, hUξ, hTp_form⟩
  have hspec_m := (spectrum_kreinOp_of_isSelfAdjoint Tm one_ne_zero (Or.inr rfl) hU_sq hUξ
    hTm_form).1
  have hspec_p := (spectrum_kreinOp_of_isSelfAdjoint Tp one_ne_zero (Or.inl rfl) hU_sq hUξ
    hTp_form).1
  have ha_gt_norm : ‖ξ‖ < boostScalar ξ := norm_lt_boostScalar ξ
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr (one_ne_zero : ξ ≠ 0)
  have ha_sq : (boostScalar ξ) ^ 2 = 1 + ‖ξ‖ ^ 2 := boostScalar_sq ξ
  have hplus_gt_one : 1 < boostScalar ξ + ‖ξ‖ := by
    nlinarith [boostScalar_pos ξ]
  have hminus_lt_one : boostScalar ξ - ‖ξ‖ < 1 := by
    nlinarith [boostScalar_pos ξ]
  have hminus_pos : 0 < boostScalar ξ - ‖ξ‖ := sub_pos.mpr ha_gt_norm
  refine ⟨one_ne_zero, hsa_m, ?_, hsa_p, ?_⟩
  · intro heq
    have hmem :
        ((-1 : ℝ) : ℂ) * ((boostScalar ξ + ‖ξ‖ : ℝ) : ℂ) ∈ spectrum ℂ (kreinOp Tm) := by
      rw [hspec_m]
      exact ⟨((boostScalar ξ + ‖ξ‖ : ℝ) : ℂ), Or.inl (Or.inl rfl), rfl⟩
    rw [heq, mem_insert_iff, mem_insert_iff, mem_insert_iff, mem_singleton_iff] at hmem
    rcases hmem with h1 | h2 | h3 | h4
    · have hre := congrArg Complex.re h1
      simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.neg_re,
        Complex.ofReal_re, neg_mul, one_mul] at hre
      linarith
    · have hre := congrArg Complex.re h2
      simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.neg_re,
        Complex.ofReal_re, neg_mul, one_mul] at hre
      linarith
    · have hre := congrArg Complex.re h3
      simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.neg_re, Complex.one_re,
        Complex.ofReal_re, neg_mul, one_mul] at hre
      linarith
    · have hre := congrArg Complex.re h4
      simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.neg_re, Complex.one_re,
        Complex.ofReal_re, neg_mul, one_mul] at hre
      linarith
  · intro heq
    have h1_mem : (1 : ℂ) ∈ spectrum ℂ (kreinOp Tp) := by
      rw [heq]
      simp
    rw [hspec_p] at h1_mem
    obtain ⟨z, hz, h1z⟩ := h1_mem
    simp only [Complex.ofReal_one, one_mul] at h1z
    subst h1z
    have hsub : Subsingleton ((Submodule.span ℂ ({ξ} : Set ℂ))ᗮ) := by
      refine ⟨fun y z ↦ Subtype.ext ?_⟩
      have hy0 : (y : ℂ) = 0 := by
        simpa [ξ] using Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
      have hz0 : (z : ℂ) = 0 := by
        simpa [ξ] using Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.2
      exact hy0.trans hz0.symm
    have hempty :
        spectrum ℂ ((U : ℂ →L[ℂ] ℂ).restrict
          (unitary_mem_orthogonal_singleton U one_ne_zero norm_one (by simp [U]))) = ∅ := by
      ext μ
      simp only [spectrum.mem_iff, mem_empty_iff_false, iff_false, Classical.not_not]
      exact isUnit_iff_exists.mpr ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    rw [hempty, union_empty, mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with h1 | h2
    · have hre := congrArg Complex.re h1
      simp only [Complex.ofReal_re, Complex.one_re] at hre
      linarith
    · have hre := congrArg Complex.re h2
      simp only [Complex.ofReal_re, Complex.one_re] at hre
      linarith

/-- **Section 3 remark (`arXiv:2108.05703v2`, lines 316–320)**: `T : kreinIsometryGroup H` is
both unitary and involutory (`kreinOp T ∈ unitary _ ∧ T * T = 1`) if and only if
`kreinOp T = kreinBlockCLM (V : H →L[ℂ] H) 0 0 (s : ℂ)` for `s ∈ {1, -1}` and a unitary
involutory operator `V : unitary (H →L[ℂ] H)` (`V ^ 2 = 1`). -/
theorem isUnitary_and_mul_self_eq_one_iff (T : kreinIsometryGroup H) :
    (kreinOp T ∈ unitary (WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) ∧ T * T = 1) ↔
      ∃ (s : ℝ) (V : unitary (H →L[ℂ] H)),
        (s = 1 ∨ s = -1) ∧ V ^ 2 = 1 ∧
        kreinOp T = kreinBlockCLM (V : H →L[ℂ] H) 0 0 (s : ℂ) := by
  constructor
  · rintro ⟨hunit, hinv⟩
    obtain ⟨θ, U, ξ, rfl⟩ := exists_kreinCanonical_eq T
    have hξ0 : ξ = 0 := (kreinOp_kreinCanonical_mem_unitary_iff θ U ξ).mp hunit
    subst hξ0
    have hinv_op : kreinOp (kreinCanonical θ U 0) * kreinOp (kreinCanonical θ U 0) = 1 := by
      rw [← kreinOp_mul, hinv, kreinOp_one]
    rw [kreinOp_kreinCanonical, boostPosOp_zero, boostScalar_zero, map_zero, mul_one,
      Complex.ofReal_one, smul_mul_smul_comm, ← Complex.exp_add, kreinBlockCLM_mul,
      ← kreinBlockCLM_one, kreinBlockCLM_smul, kreinBlockCLM_eq_iff] at hinv_op
    have h2 : Complex.exp (2 * (θ : ℂ) * Complex.I) = 1 := by
      have h2' : 2 * (θ : ℂ) * Complex.I = (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I := by ring
      rw [h2']
      simpa using hinv_op.2.2.2
    obtain ⟨s, hs, hc_s⟩ := (exp_two_mul_I_eq_one_iff θ).mp h2
    have hU_mul : (U : H →L[ℂ] H) * (U : H →L[ℂ] H) = 1 := by
      have h11 := hinv_op.1
      have h2' : (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 2 * (θ : ℂ) * Complex.I := by ring
      rw [h2', h2, one_smul] at h11
      simpa using h11
    have hs_sq : ((s : ℂ)) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    let V : unitary (H →L[ℂ] H) :=
      ⟨(s : ℂ) • (U : H →L[ℂ] H), by
        rw [Unitary.mem_iff, star_smul, RCLike.star_def, Complex.conj_ofReal, smul_mul_smul_comm,
          smul_mul_smul_comm, ← sq, hs_sq, one_smul, Unitary.coe_star_mul_self,
          ← Unitary.coe_star, Unitary.coe_mul_star_self]
        simp⟩
    have hV_sq : V ^ 2 = 1 := by
      ext1
      have h1 : ((V ^ 2 : unitary (H →L[ℂ] H)) : H →L[ℂ] H) =
          (V : H →L[ℂ] H) * (V : H →L[ℂ] H) := by simp [sq]
      rw [h1]
      dsimp only [V]
      rw [smul_mul_smul_comm, ← sq, hs_sq, one_smul, hU_mul]
      rfl
    refine ⟨s, V, hs, hV_sq, ?_⟩
    rw [kreinOp_kreinCanonical, boostPosOp_zero, boostScalar_zero, map_zero, mul_one,
      Complex.ofReal_one, hc_s, kreinBlockCLM_smul]
    simp [V]
  · rintro ⟨s, V, hs, hV_sq, hT⟩
    have hs_sq : ((s : ℂ)) ^ 2 = 1 := by
      rcases hs with rfl | rfl <;> norm_num
    have hV_mul : (V : H →L[ℂ] H) * (V : H →L[ℂ] H) = 1 := by
      simpa [sq] using congrArg Subtype.val hV_sq
    have hT_sq : kreinOp T * kreinOp T = 1 := by
      rw [hT, kreinBlockCLM_mul, ← kreinBlockCLM_one, kreinBlockCLM_eq_iff]
      simp [hV_mul, ← sq, hs_sq]
    have hT_inv : T * T = 1 := kreinOp_injective (by rw [kreinOp_mul, hT_sq, kreinOp_one])
    refine ⟨?_, hT_inv⟩
    have hV_sa : star (V : H →L[ℂ] H) = (V : H →L[ℂ] H) := by
      calc
        star (V : H →L[ℂ] H) = star (V : H →L[ℂ] H) * 1 := by rw [mul_one]
        _ = star (V : H →L[ℂ] H) * ((V : H →L[ℂ] H) * (V : H →L[ℂ] H)) := by rw [hV_mul]
        _ = (star (V : H →L[ℂ] H) * (V : H →L[ℂ] H)) * (V : H →L[ℂ] H) := by
              simp only [mul_assoc]
        _ = 1 * (V : H →L[ℂ] H) := by rw [Unitary.coe_star_mul_self]
        _ = (V : H →L[ℂ] H) := one_mul _
    have hT_sa : star (kreinOp T) = kreinOp T := by
      rw [hT, star_kreinBlockCLM, hV_sa, Complex.conj_ofReal]
    rw [Unitary.mem_iff, hT_sa]
    exact ⟨hT_sq, hT_sq⟩

/-- **Proposition 3.8(1) (`arXiv:2108.05703v2`)**: `T : kreinIsometryGroup H` is involutory
(`T * T = 1`) if and only if
`kreinOp T = ± kreinBlockCLM (U * boostPosOp ξ) (-ξ) ξ (boostScalar ξ)` for a unitary and
involutory operator `U : unitary (H →L[ℂ] H)` (`U ^ 2 = 1`) satisfying `U ξ = -ξ`. -/
theorem mul_self_eq_one_kreinIsometryGroup_iff (T : kreinIsometryGroup H) :
    T * T = 1 ↔
      ∃ (s : ℝ) (U : unitary (H →L[ℂ] H)) (ξ : H),
        (s = 1 ∨ s = -1) ∧ U ^ 2 = 1 ∧ (U : H →L[ℂ] H) ξ = -ξ ∧
        kreinOp T =
          (s : ℂ) •
            kreinBlockCLM ((U : H →L[ℂ] H) * boostPosOp ξ) (-ξ) ξ (boostScalar ξ) := by
  constructor
  · intro hinv
    obtain ⟨θ, U, ξ, rfl⟩ := exists_kreinCanonical_eq T
    have hTeq : kreinOp (kreinCanonical θ U ξ) = kreinOp (kreinCanonical θ U ξ)⁻¹ := by
      congr 2
      exact mul_eq_one_iff_eq_inv.mp hinv
    rw [kreinOp_kreinCanonical, kreinOp_kreinCanonical_inv, star_mul, star_boostPosOp,
      kreinBlockCLM_smul, kreinBlockCLM_smul, kreinBlockCLM_eq_iff] at hTeq
    let c : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have ha_ne : ((boostScalar ξ : ℂ)) ≠ 0 := by
      exact_mod_cast boostScalar_ne_zero ξ
    have hc_conj : Complex.exp (-(θ : ℂ) * Complex.I) = c :=
      (mul_right_cancel₀ ha_ne hTeq.2.2.2).symm
    have h2 : Complex.exp (2 * (θ : ℂ) * Complex.I) = 1 := by
      have hcc : Complex.exp (-(θ : ℂ) * Complex.I) * c = 1 := by
        dsimp only [c]
        rw [← Complex.exp_add]
        simp
      rw [hc_conj] at hcc
      have h2' : 2 * (θ : ℂ) * Complex.I = (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I := by ring
      rw [h2', Complex.exp_add]
      exact hcc
    obtain ⟨s, hs, hc_s⟩ := (exp_two_mul_I_eq_one_iff θ).mp h2
    have hc_ne : c ≠ 0 := Complex.exp_ne_zero _
    have hUξ : (U : H →L[ℂ] H) ξ = -ξ := by
      apply smul_right_injective _ hc_ne
      have h12 : c • (U : H →L[ℂ] H) ξ = c • (-ξ) := by
        simpa [c, ← hc_conj, smul_neg] using hTeq.2.1
      exact h12
    have hUA_sa : boostPosOp ξ * star (U : H →L[ℂ] H) = (U : H →L[ℂ] H) * boostPosOp ξ := by
      apply smul_right_injective _ hc_ne
      have h11 : c • (boostPosOp ξ * star (U : H →L[ℂ] H)) =
          c • ((U : H →L[ℂ] H) * boostPosOp ξ) := by
        simpa [c, ← hc_conj] using hTeq.1.symm
      exact h11
    have hUξ_smul : (U : H →L[ℂ] H) ξ = (-1 : ℂ) • ξ := by simpa using hUξ
    have hcommU : (U : H →L[ℂ] H) * boostPosOp ξ = boostPosOp ξ * (U : H →L[ℂ] H) :=
      (commute_unitary_boostPosOp hUξ_smul).eq
    rw [hcommU] at hUA_sa
    have hU_sa : star (U : H →L[ℂ] H) = (U : H →L[ℂ] H) :=
      (isUnit_boostPosOp ξ).mul_right_inj.mp hUA_sa
    have hU_sq : U ^ 2 = 1 := by
      ext1
      calc
        ((U ^ 2 : unitary (H →L[ℂ] H)) : H →L[ℂ] H)
            = (U : H →L[ℂ] H) * (U : H →L[ℂ] H) := by simp [sq]
        _ = star (U : H →L[ℂ] H) * (U : H →L[ℂ] H) := by rw [hU_sa]
        _ = 1 := Unitary.coe_star_mul_self U
    refine ⟨s, U, ξ, hs, hU_sq, hUξ, ?_⟩
    rw [kreinOp_kreinCanonical, hUξ, hc_s]
  · rintro ⟨s, U, ξ, hs, hU_sq, hUξ, hT⟩
    apply kreinOp_injective
    rw [kreinOp_mul, kreinOp_one, hT]
    have hU_mul : (U : H →L[ℂ] H) * (U : H →L[ℂ] H) = 1 := by
      simpa [sq] using congrArg Subtype.val hU_sq
    have hUξ_smul : (U : H →L[ℂ] H) ξ = (-1 : ℂ) • ξ := by simpa using hUξ
    have hcommU : (U : H →L[ℂ] H) * boostPosOp ξ = boostPosOp ξ * (U : H →L[ℂ] H) :=
      (commute_unitary_boostPosOp hUξ_smul).eq
    have hs_sq : ((s : ℂ)) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have ha_sq : ((boostScalar ξ : ℂ)) ^ 2 = 1 + ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast boostScalar_sq ξ
    rw [smul_mul_smul_comm, ← sq, hs_sq, one_smul, kreinBlockCLM_mul, ← kreinBlockCLM_one,
      kreinBlockCLM_eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc
        (U : H →L[ℂ] H) * boostPosOp ξ * ((U : H →L[ℂ] H) * boostPosOp ξ) +
            (innerSL ℂ ξ).smulRight (-ξ)
            = (U : H →L[ℂ] H) * (boostPosOp ξ * (U : H →L[ℂ] H)) * boostPosOp ξ -
                (innerSL ℂ ξ).smulRight ξ := by
              have hneg : (innerSL ℂ ξ).smulRight (-ξ) = -(innerSL ℂ ξ).smulRight ξ := by
                ext x; simp
              rw [hneg, ← sub_eq_add_neg]
              simp only [mul_assoc]
        _ = ((U : H →L[ℂ] H) * (U : H →L[ℂ] H)) * (boostPosOp ξ * boostPosOp ξ) -
              (innerSL ℂ ξ).smulRight ξ := by
              rw [← hcommU]
              simp only [mul_assoc]
        _ = 1 := by
              rw [hU_mul, one_mul, boostPosOp_mul_self, add_sub_cancel_right]
    · rw [hcommU]
      change boostPosOp ξ ((U : H →L[ℂ] H) (-ξ)) + (boostScalar ξ : ℂ) • -ξ = 0
      rw [map_neg, hUξ, neg_neg, boostPosOp_apply_self, smul_neg, add_neg_cancel]
    · have hU_sa : star (U : H →L[ℂ] H) = (U : H →L[ℂ] H) := by
        calc
          star (U : H →L[ℂ] H) = star (U : H →L[ℂ] H) * 1 := by rw [mul_one]
          _ = star (U : H →L[ℂ] H) * ((U : H →L[ℂ] H) * (U : H →L[ℂ] H)) := by rw [hU_mul]
          _ = (star (U : H →L[ℂ] H) * (U : H →L[ℂ] H)) * (U : H →L[ℂ] H) := by
                simp only [mul_assoc]
          _ = 1 * (U : H →L[ℂ] H) := by rw [Unitary.coe_star_mul_self]
          _ = (U : H →L[ℂ] H) := one_mul _
      rw [star_mul, star_boostPosOp, hU_sa]
      change boostPosOp ξ ((U : H →L[ℂ] H) ξ) + (starRingEnd ℂ (boostScalar ξ : ℂ)) • ξ = 0
      rw [hUξ, map_neg, boostPosOp_apply_self, Complex.conj_ofReal, neg_add_cancel]
    · rw [inner_neg_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, ← sq]
      linear_combination ha_sq

/-- **Proposition 3.8(2)–(3) (`arXiv:2108.05703v2`)**: for a non-unitary involutory element
`T = kreinCanonical 0 U ξ` with `ξ ≠ 0`, `U ^ 2 = 1`, and `U ξ = -ξ`, `σ(T) = {1, -1}` and the
eigenvectors for `±1` inside `⟨ξ⟩ ⊕ ℂ` are `(((-a ± 1) / ‖ξ‖^2) • ξ, 1)`. -/
theorem spectrum_kreinOp_of_mul_self_eq_one_ne_zero
    (U : unitary (H →L[ℂ] H)) {ξ : H} (hξ : ξ ≠ 0)
    (hU_sq : U ^ 2 = 1) (hUξ : (U : H →L[ℂ] H) ξ = -ξ) :
    let T : kreinIsometryGroup H := kreinCanonical 0 U ξ
    let kPlus : ℂ := (-(boostScalar ξ : ℂ) + 1) / ((‖ξ‖ ^ 2 : ℝ) : ℂ)
    let kMinus : ℂ := (-(boostScalar ξ : ℂ) - 1) / ((‖ξ‖ ^ 2 : ℝ) : ℂ)
    spectrum ℂ (kreinOp T) = {1, -1} ∧
      kreinOp T (WithLp.toLp 2 (kPlus • ξ, 1)) = (1 : ℂ) • WithLp.toLp 2 (kPlus • ξ, 1) ∧
      kreinOp T (WithLp.toLp 2 (kMinus • ξ, 1)) = (-1 : ℂ) • WithLp.toLp 2 (kMinus • ξ, 1) := by
  intro T kPlus kMinus
  have hUξ_smul : (U : H →L[ℂ] H) ξ = (-1 : ℂ) • ξ := by simpa using hUξ
  have hsum : (1 : ℂ) + (-1 : ℂ) = (boostScalar ξ : ℂ) * ((-1 : ℂ) + 1) := by ring
  have hprod : (1 : ℂ) * (-1 : ℂ) = (-1 : ℂ) := by ring
  have hspec :=
    spectrum_kreinCanonical_zero_of_apply_eq_smul U hξ (by norm_num) hUξ_smul hsum hprod
  have hq1 : (1 : ℂ) ^ 2 - (boostScalar ξ : ℂ) * ((-1 : ℂ) + 1) * (1 : ℂ) + (-1 : ℂ) = 0 := by ring
  have hq2 : (-1 : ℂ) ^ 2 - (boostScalar ξ : ℂ) * ((-1 : ℂ) + 1) * (-1 : ℂ) + (-1 : ℂ) = 0 := by
    ring
  have heig1 := (eigenvector_and_eigenspace_kreinCanonical_zero U hξ hUξ_smul hq1).2.1
  have heig2 := (eigenvector_and_eigenspace_kreinCanonical_zero U hξ hUξ_smul hq2).2.1
  have hk1 :
      ((1 : ℂ) - (boostScalar ξ : ℂ)) / ((‖ξ‖ ^ 2 : ℝ) : ℂ) = kPlus := by
    dsimp only [kPlus]; ring
  have hk2 :
      ((-1 : ℂ) - (boostScalar ξ : ℂ)) / ((‖ξ‖ ^ 2 : ℝ) : ℂ) = kMinus := by
    dsimp only [kMinus]; ring
  rw [hk1] at heig1
  rw [hk2] at heig2
  have hUorth_sub :
      spectrum ℂ
        ((U : H →L[ℂ] H).restrict
          (unitary_mem_orthogonal_singleton U hξ (by norm_num) hUξ_smul)) ⊆ {1, -1} := by
    refine spectrum_subset_one_neg_one_of_mul_self_eq_one _ ?_
    ext y
    have hmul := congrArg Subtype.val hU_sq
    simp only [sq, Submonoid.coe_mul] at hmul
    exact DFunLike.congr_fun hmul (y : H)
  have hspec_eq : spectrum ℂ (kreinOp T) = {1, -1} := by
    dsimp only [T]
    rw [hspec]
    exact union_eq_left.mpr hUorth_sub
  exact ⟨hspec_eq, heig1, heig2⟩

end Theorem3_6_And_Props3_7_3_8

end Papers.arxiv_2108_05703

end
