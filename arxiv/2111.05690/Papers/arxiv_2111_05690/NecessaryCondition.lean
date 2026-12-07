module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hüseyin Talha Şenyaşa and Gökhan Torun, "Golden states in resource theory of superposition",
arXiv:2111.05690 (v2), https://arxiv.org/abs/2111.05690, Phys. Rev. A 105, 042410 (2022),
DOI: 10.1103/PhysRevA.105.042410. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2111_05690.UniformProtocol

import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Necessary Condition, Candidate Form, and Residual Identities

Formalizes the necessary eigenvalue and uniform majorization condition (`Proposition 1`), the
candidate maximal state form and orthonormal limit (`Corollary 1`), and the general $S_2$
positive-semidefinite factorization and residual matrix formulas.

## Main declarations

- Necessary condition and candidate form: `IsUniformProtocolMaximal.sum_norm_sq_le`,
  `IsUniformProtocolMaximal.mulVec_eq_minEigenvalue_smul`,
  `IsUniformProtocolMaximal.majorizationVec_eq`, `proposition1_necessary_condition`,
  `corollary1_norm_sq_eq`, `corollary1_maximal_state_form`, `corollary1_orthonormal_limit`.
- General $S_2$ PSD factorization and residual formulas:
  `exists_s2_matrices_of_posSemidef_mulVec_zero`, `isUniformProtocolMaximal_of_residual_posSemidef`,
  `residual_diag_eq`, `residual_offDiag_eq`, `residual_mulVec_self_eq_zero`.

## Source correspondence

Formalizes Section III (``, ``, ``) and the
general $S_2$ residual identities (``,
``, ``) of `arXiv:2111.05690v2`.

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

/-! ### Necessary Condition and Candidate Form (`Prop:1` and `Corollary:1`) -/

section Proposition1AndCorollary1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {d : ℕ}

/-- Coordinate Euclidean norm comparison `∑ j, ‖φ j‖ ^ 2 ≤ ∑ i, ‖ψ i‖ ^ 2` for a uniform-protocol
maximal state `ψ` and any unit state `ketVec c φ`. -/
theorem IsUniformProtocolMaximal.sum_norm_sq_le [NeZero d] {c : Fin d → H}
    (hc : ∀ i, ‖c i‖ = 1) {ψ : Fin d → ℂ} (hmax : IsUniformProtocolMaximal c ψ)
    {φ : Fin d → ℂ} (hφ : ‖ketVec c φ‖ = 1) :
    ∑ j : Fin d, ‖φ j‖ ^ 2 ≤ ∑ i : Fin d, ‖ψ i‖ ^ 2 := by
  obtain ⟨_, hψ_ne, hconv⟩ := (isUniformProtocolMaximal_iff c ψ).mp hmax
  obtain ⟨F, hF_supp, _, htp⟩ := (isUniformProtocolConvertible_iff c ψ φ).mp (hconv φ hφ)
  have hdiag : ∀ i : Fin d, (∑ j : Fin d, ‖φ j‖ ^ 2) / (d : ℝ) ≤ ‖ψ i‖ ^ 2 := fun i ↦ by
    have hentry := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M i i) htp
    change uniformS1GramSum c ψ φ i i +
        (∑ m : Fin d, (F m)ᴴ * superpositionGramMatrix c * F m) i i =
      superpositionGramMatrix c i i at hentry
    rw [uniformS1GramSum_diag hc hψ_ne φ i, sum_s2_conjTranspose_mul_gram_mul hc hF_supp i i,
      superpositionGramMatrix_diag_eq_one c hc i] at hentry
    have hs2_eq : (∑ m : Fin d, star (F m m i) * F m m i) =
        ((∑ m : Fin d, ‖F m m i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum, star_mul_self_eq_ofReal_norm_sq]
    rw [hs2_eq, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_div] at hentry
    have hre := congrArg Complex.re hentry
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re] at hre
    have hψi_pos : 0 < ‖ψ i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hψ_ne i))
    have hψi_ne : ‖ψ i‖ ≠ 0 := norm_ne_zero_iff.mpr (hψ_ne i)
    have hs2_nn : 0 ≤ ∑ m : Fin d, ‖F m m i‖ ^ 2 := Finset.sum_nonneg fun m _ ↦ sq_nonneg _
    have hmul := congrArg (· * ‖ψ i‖ ^ 2) hre
    have hdiv : (∑ j : Fin d, ‖φ j‖ ^ 2) / ((d : ℝ) * ‖ψ i‖ ^ 2) * ‖ψ i‖ ^ 2 =
        (∑ j : Fin d, ‖φ j‖ ^ 2) / (d : ℝ) := by field_simp
    rw [add_mul, hdiv, one_mul] at hmul
    nlinarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) ↦ hdiag i
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ hd_ne] at hsum
  exact hsum

/-- A uniform-protocol maximal state `ψ` is an eigenvector of `superpositionGramMatrix c`
corresponding to its minimum eigenvalue. -/
theorem IsUniformProtocolMaximal.mulVec_eq_minEigenvalue_smul [NeZero d] {c : Fin d → H}
    (hc : ∀ i, ‖c i‖ = 1) (hc_li : LinearIndependent ℂ c) {ψ : Fin d → ℂ}
    (hmax : IsUniformProtocolMaximal c ψ) :
    superpositionGramMatrix c *ᵥ ψ =
      ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • ψ := by
  set G := superpositionGramMatrix c
  set hG := isHermitian_superpositionGramMatrix c
  have hGpd : G.PosDef := posDef_superpositionGramMatrix c hc_li
  set μ : ℝ := hG.minEigenvalue
  have hμ_pos : 0 < μ := hGpd.minEigenvalue_pos
  obtain ⟨k, hk⟩ := hG.isLeast_range_eigenvalues_minEigenvalue.1
  let u : Fin d → ℂ := hG.eigenvectorBasis k
  have hu_eig : G *ᵥ u = (μ : ℂ) • u := by
    dsimp [G, u, μ]
    rw [← hk]
    exact hG.mulVec_eigenvectorBasis k
  have hu_norm : ∑ j : Fin d, ‖u j‖ ^ 2 = 1 := by
    have h1 : ‖hG.eigenvectorBasis k‖ ^ 2 = 1 := by
      rw [hG.eigenvectorBasis.orthonormal.norm_eq_one k, one_pow]
    rwa [EuclideanSpace.norm_sq_eq] at h1
  have hu_quad : star u ⬝ᵥ (G *ᵥ u) = (μ : ℂ) := by
    rw [hu_eig, dotProduct_smul, smul_eq_mul]
    have hdot : star u ⬝ᵥ u = 1 := by
      simp only [dotProduct, Pi.star_apply, star_mul_self_eq_ofReal_norm_sq, ← Complex.ofReal_sum,
        hu_norm, Complex.ofReal_one]
    rw [hdot, mul_one]
  let φ : Fin d → ℂ := ((Real.sqrt μ⁻¹ : ℝ) : ℂ) • u
  have hφ_quad : star φ ⬝ᵥ (G *ᵥ φ) = 1 := by
    simp only [φ, star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mulVec_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hu_quad]
    have hsq : ((Real.sqrt μ⁻¹ : ℝ) : ℂ) * ((Real.sqrt μ⁻¹ : ℝ) : ℂ) = (μ⁻¹ : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.mpr hμ_pos.le), Complex.ofReal_inv]
    calc
      ((Real.sqrt μ⁻¹ : ℝ) : ℂ) * (((Real.sqrt μ⁻¹ : ℝ) : ℂ) * (μ : ℂ)) =
          (((Real.sqrt μ⁻¹ : ℝ) : ℂ) * ((Real.sqrt μ⁻¹ : ℝ) : ℂ)) * (μ : ℂ) := by ring
      _ = (μ⁻¹ : ℂ) * (μ : ℂ) := by rw [hsq]
      _ = 1 := inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hμ_pos.ne')
  have hφ_norm : ‖ketVec c φ‖ = 1 := (norm_ketVec_eq_one_iff c φ).mpr hφ_quad
  have hφ_sum : ∑ j : Fin d, ‖φ j‖ ^ 2 = μ⁻¹ := by
    simp only [φ, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (inv_nonneg.mpr hμ_pos.le), ← Finset.mul_sum, hu_norm, mul_one]
  have hψ_quad : star ψ ⬝ᵥ (G *ᵥ ψ) = 1 := (norm_ketVec_eq_one_iff c ψ).mp hmax.1
  have hle : ∑ i : Fin d, ‖ψ i‖ ^ 2 ≤ μ⁻¹ := hGpd.sum_norm_sq_le_inv_minEigenvalue hψ_quad
  have hge : μ⁻¹ ≤ ∑ i : Fin d, ‖ψ i‖ ^ 2 := hφ_sum ▸ hmax.sum_norm_sq_le hc hφ_norm
  exact hGpd.mulVec_eq_minEigenvalue_smul_of_sum_norm_sq_eq hψ_quad (le_antisymm hle hge)

/-- A uniform-protocol maximal state `ψ` has uniform majorization vector
`majorizationVec (superpositionGramMatrix c) ψ i = 1 / d`. -/
theorem IsUniformProtocolMaximal.majorizationVec_eq [NeZero d] {c : Fin d → H}
    (hc : ∀ i, ‖c i‖ = 1) {ψ : Fin d → ℂ} (hmax : IsUniformProtocolMaximal c ψ) (i : Fin d) :
    majorizationVec (superpositionGramMatrix c) ψ i = 1 / (d : ℂ) := by
  by_cases hd1 : d = 1
  · subst hd1
    have hi0 : i = 0 := Fin.eq_zero i
    have hsum := sum_majorizationVec_eq_one (superpositionGramMatrix c)
      ((norm_ketVec_eq_one_iff c ψ).mp hmax.1)
    rw [Fin.sum_univ_one] at hsum
    rw [hi0, hsum]
    norm_num
  · have hd2 : 2 ≤ d := by have hd0 : d ≠ 0 := NeZero.ne d; omega
    obtain ⟨hψ_norm, hψ_ne, hconv⟩ := (isUniformProtocolMaximal_iff c ψ).mp hmax
    obtain ⟨F, hF_supp, hF_zero, htp⟩ :=
      (isUniformProtocolConvertible_iff c ψ ψ).mp (hconv ψ hψ_norm)
    set G := superpositionGramMatrix c
    have hsum_eq : ∑ l : Fin d, star (ψ i) * ψ l *
        (uniformS1GramSum c ψ ψ i l + (∑ m : Fin d, (F m)ᴴ * G * F m) i l) =
        ∑ l : Fin d, star (ψ i) * ψ l * G i l :=
      Finset.sum_congr rfl fun l _ ↦
        congrArg (star (ψ i) * ψ l * ·) (congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M i l) htp)
    have hrhs : (∑ l : Fin d, star (ψ i) * ψ l * G i l) = majorizationVec G ψ i := by
      rw [majorizationVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hs2 : (∑ l : Fin d, star (ψ i) * ψ l * (∑ m : Fin d, (F m)ᴴ * G * F m) i l) = 0 := by
      have hsub : ∀ l : Fin d, star (ψ i) * ψ l * (∑ m : Fin d, (F m)ᴴ * G * F m) i l =
          ∑ m : Fin d, star (ψ i) * ψ l * (star (F m m i) * F m m l) := fun l ↦ by
        rw [sum_s2_conjTranspose_mul_gram_mul hc hF_supp i l, Finset.mul_sum]
      simp_rw [hsub]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hm0 : (F m *ᵥ ψ) m = 0 := congrFun (hF_zero m) m
      rw [Matrix.mulVec, dotProduct] at hm0
      have hfac : (∑ l : Fin d, star (ψ i) * ψ l * (star (F m m i) * F m m l)) =
          (star (ψ i) * star (F m m i)) * ∑ l : Fin d, F m m l * ψ l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hfac, hm0, mul_zero]
    let offSum : ℂ := ∑ j : Fin d, ∑ k : Fin d, if j ≠ k then star (ψ j) * G j k * ψ k else 0
    have hs1 : (∑ l : Fin d, star (ψ i) * ψ l * uniformS1GramSum c ψ ψ i l) = 1 / (d : ℂ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hdiag : star (ψ i) * ψ i * uniformS1GramSum c ψ ψ i i =
          ((∑ j : Fin d, ‖ψ j‖ ^ 2 : ℝ) : ℂ) / (d : ℂ) := by
        rw [uniformS1GramSum_diag hc hψ_ne ψ i, star_mul_self_eq_ofReal_norm_sq]
        have hψi_ne : ((‖ψ i‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr (hψ_ne i))).ne'
        field_simp
      have hoff : (∑ l ∈ Finset.univ.erase i, star (ψ i) * ψ l * uniformS1GramSum c ψ ψ i l) =
          offSum / (d : ℂ) := by
        have hterm : ∀ l ∈ Finset.univ.erase i,
            star (ψ i) * ψ l * uniformS1GramSum c ψ ψ i l =
              offSum / ((d : ℂ) * ((d - 1 : ℕ) : ℂ)) := fun l hl ↦ by
          have hil : i ≠ l := (Finset.mem_erase.mp hl).1.symm
          rw [uniformS1GramSum_offDiag hd2 c hψ_ne ψ hil]
          change star (ψ i) * ψ l * (offSum / ((d : ℂ) * ((d - 1 : ℕ) : ℂ) * star (ψ i) * ψ l)) =
            offSum / ((d : ℂ) * ((d - 1 : ℕ) : ℂ))
          have h1 : star (ψ i) ≠ 0 := star_ne_zero.mpr (hψ_ne i)
          have h2 : ψ l ≠ 0 := hψ_ne l
          field_simp
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, nsmul_eq_mul]
        have hd1_ne : ((d - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
      have hnum : ((∑ j : Fin d, ‖ψ j‖ ^ 2 : ℝ) : ℂ) + offSum = 1 := by
        have hquad : star ψ ⬝ᵥ (G *ᵥ ψ) = 1 := (norm_ketVec_eq_one_iff c ψ).mp hψ_norm
        rw [← hquad]
        exact (star_dotProduct_gram_mulVec_split hc ψ).symm
      rw [hdiag, hoff, ← add_div, hnum]
    simp_rw [mul_add, Finset.sum_add_distrib] at hsum_eq
    rw [hs1, hs2, add_zero, hrhs] at hsum_eq
    exact hsum_eq.symm

/-- Necessary condition for uniform-protocol maximality: `ψ` is an eigenvector of
`superpositionGramMatrix c` with minimum eigenvalue and has uniform majorization vector
`1 / d`. -/
theorem proposition1_necessary_condition [NeZero d] {c : Fin d → H}
    (hc : ∀ i, ‖c i‖ = 1) (hc_li : LinearIndependent ℂ c) {ψ : Fin d → ℂ}
    (hmax : IsUniformProtocolMaximal c ψ) :
    superpositionGramMatrix c *ᵥ ψ =
      ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • ψ ∧
      ∀ i : Fin d, majorizationVec (superpositionGramMatrix c) ψ i = 1 / (d : ℂ) :=
  ⟨hmax.mulVec_eq_minEigenvalue_smul hc hc_li, hmax.majorizationVec_eq hc⟩

/-- Squared-modulus identity `‖ψ i‖ ^ 2 = 1 / (d * λ_min(G))` for any state `ψ` satisfying the
necessary eigenvector and uniform majorization conditions. -/
theorem corollary1_norm_sq_eq [NeZero d] {c : Fin d → H} (hc_li : LinearIndependent ℂ c)
    {ψ : Fin d → ℂ}
    (heig : superpositionGramMatrix c *ᵥ ψ =
      ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • ψ)
    (hmaj : ∀ i : Fin d, majorizationVec (superpositionGramMatrix c) ψ i = 1 / (d : ℂ))
    (i : Fin d) :
    ‖ψ i‖ ^ 2 = 1 / ((d : ℝ) * (isHermitian_superpositionGramMatrix c).minEigenvalue) := by
  have hmin_pos : 0 < (isHermitian_superpositionGramMatrix c).minEigenvalue :=
    (posDef_superpositionGramMatrix c hc_li).minEigenvalue_pos
  have h1 := hmaj i
  rw [majorizationVec_apply, heig, Pi.smul_apply, smul_eq_mul] at h1
  have h2 : star (ψ i) *
      (((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) * ψ i) =
      (((isHermitian_superpositionGramMatrix c).minEigenvalue * ‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← star_mul_self_eq_ofReal_norm_sq]
    ring
  rw [h2, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div] at h1
  have hre : (isHermitian_superpositionGramMatrix c).minEigenvalue * ‖ψ i‖ ^ 2 = 1 / (d : ℝ) :=
    Complex.ofReal_injective h1
  have hmin_ne : (isHermitian_superpositionGramMatrix c).minEigenvalue ≠ 0 := hmin_pos.ne'
  field_simp
  linarith

/-- Explicit phase-amplitude form of any candidate maximal state satisfying the necessary
eigenvector and uniform majorization conditions. -/
theorem corollary1_maximal_state_form [NeZero d] (c : Fin d → H)
    (hc_li : LinearIndependent ℂ c) {ψ : Fin d → ℂ}
    (heig : superpositionGramMatrix c *ᵥ ψ =
      ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • ψ)
    (hmaj : ∀ i : Fin d, majorizationVec (superpositionGramMatrix c) ψ i = 1 / (d : ℂ)) :
    ∃ θ : Fin d → ℝ,
      (∀ j, ψ j =
        ((Real.sqrt (1 / ((d : ℝ) *
          (isHermitian_superpositionGramMatrix c).minEigenvalue)) : ℝ) : ℂ) *
        Complex.exp ((θ j : ℂ) * Complex.I)) ∧
      ketVec c ψ =
        ((Real.sqrt (1 / ((d : ℝ) *
          (isHermitian_superpositionGramMatrix c).minEigenvalue)) : ℝ) : ℂ) •
        ∑ j : Fin d, Complex.exp ((θ j : ℂ) * Complex.I) • c j := by
  have hnorm : ∀ j, ‖ψ j‖ = Real.sqrt (1 / ((d : ℝ) *
      (isHermitian_superpositionGramMatrix c).minEigenvalue)) := fun j ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (ψ j)), corollary1_norm_sq_eq hc_li heig hmaj j]
  refine ⟨fun j ↦ (ψ j).arg, fun j ↦ ?_, ?_⟩
  · rw [← hnorm j]; exact (Complex.norm_mul_exp_arg_mul_I (ψ j)).symm
  · rw [ketVec_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [smul_smul, ← hnorm j, Complex.norm_mul_exp_arg_mul_I]

/-- Orthonormal limit of the candidate maximal state form: when `c` is orthonormal, `λ_min(G) = 1`
and `ketVec c ψ` reduces to the maximally coherent state `(1 / √d) ∑ j, e^{i θ_j} c_j`. -/
theorem corollary1_orthonormal_limit [NeZero d] {c : Fin d → H} (hc_ortho : Orthonormal ℂ c)
    {ψ : Fin d → ℂ}
    (heig : superpositionGramMatrix c *ᵥ ψ =
      ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • ψ)
    (hmaj : ∀ i : Fin d, majorizationVec (superpositionGramMatrix c) ψ i = 1 / (d : ℂ)) :
    (isHermitian_superpositionGramMatrix c).minEigenvalue = 1 ∧
      ∃ θ : Fin d → ℝ,
        (∀ j, ψ j = ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((θ j : ℂ) * Complex.I)) ∧
        ketVec c ψ = ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) •
          ∑ j : Fin d, Complex.exp ((θ j : ℂ) * Complex.I) • c j := by
  have hG1 : superpositionGramMatrix c = 1 :=
    superpositionGramMatrix_def c ▸ Matrix.gram_eq_one_iff_orthonormal.mpr hc_ortho
  have hmin1 : (isHermitian_superpositionGramMatrix c).minEigenvalue = 1 := by
    rw [(isHermitian_superpositionGramMatrix c).minEigenvalue_congr hG1 Matrix.isHermitian_one]
    exact Matrix.IsHermitian.minEigenvalue_one
  obtain ⟨θ, hθ1, hθ2⟩ := corollary1_maximal_state_form c hc_ortho.linearIndependent heig hmaj
  rw [hmin1, mul_one] at hθ1 hθ2
  exact ⟨hmin1, θ, hθ1, hθ2⟩

end Proposition1AndCorollary1

/-! ### General $S_2$ PSD Factorization and Residual Formulas -/

section S2FactorizationAndResiduals

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {d : ℕ}

/-- Any positive-semidefinite matrix `M` annihilating `ψ` admits an explicit $S_2$ row-supported
factorization `∑ m, F_mᴴ G F_m = M` with `F_m *ᵥ ψ = 0` when all basis vectors have unit norm. -/
theorem exists_s2_matrices_of_posSemidef_mulVec_zero {c : Fin d → H} (hc : ∀ m, ‖c m‖ = 1)
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef) {ψ : Fin d → ℂ} (hMψ : M *ᵥ ψ = 0) :
    ∃ F : Fin d → Matrix (Fin d) (Fin d) ℂ,
      (∀ m, IsS2RowSupportedMatrix (F m) m) ∧
      (∀ m, F m *ᵥ ψ = 0) ∧
      ∑ m : Fin d, (F m)ᴴ * superpositionGramMatrix c * F m = M := by
  have hMT : Mᵀ.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
      exact hM.isHermitian.apply j i
    · have hquad : star x ⬝ᵥ (Mᵀ *ᵥ x) = star (star x) ⬝ᵥ (M *ᵥ star x) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, star_star,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hquad]
      exact hM.dotProduct_mulVec_nonneg (star x)
  obtain ⟨w, hw⟩ := hMT.eq_sum_vecMulVec_mul_star
  let F : Fin d → Matrix (Fin d) (Fin d) ℂ := fun m ↦
    Matrix.of fun i l ↦ if i = m then w m l else 0
  have hF_supp : ∀ m, IsS2RowSupportedMatrix (F m) m := by
    intro m
    rw [isS2RowSupportedMatrix_iff]
    intro i l him
    simp [F, him]
  have hF_sum : ∑ m : Fin d, (F m)ᴴ * superpositionGramMatrix c * F m = M := by
    ext i l
    rw [sum_s2_conjTranspose_mul_gram_mul hc hF_supp i l]
    have hMil : M i l = (Mᵀ) l i := rfl
    rw [hMil, hw, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [F, Matrix.vecMulVec_apply, mul_comm]
  have hquad0 : star ψ ⬝ᵥ (M *ᵥ ψ) = 0 := by rw [hMψ, dotProduct_zero]
  have hquad_sum : ((∑ m : Fin d, ‖∑ l : Fin d, w m l * ψ l‖ ^ 2 : ℝ) : ℂ) =
      star ψ ⬝ᵥ (M *ᵥ ψ) := by
    rw [Complex.ofReal_sum]
    simp_rw [← star_mul_self_eq_ofReal_norm_sq, Complex.star_def, map_sum, Finset.sum_mul,
      Finset.mul_sum, map_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hMil : M i l = (Mᵀ) l i := rfl
    rw [hMil, hw, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      simp only [Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def]; ring
  rw [← hquad_sum] at hquad0
  have hre0 : ∑ m : Fin d, ‖∑ l : Fin d, w m l * ψ l‖ ^ 2 = 0 := by exact_mod_cast hquad0
  have hm_zero : ∀ m : Fin d, ∑ l : Fin d, w m l * ψ l = 0 := fun m ↦
    norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _)).mp hre0 m (Finset.mem_univ m)))
  have hF_zero : ∀ m, F m *ᵥ ψ = 0 := fun m ↦ by
    ext i
    simp only [Matrix.mulVec, dotProduct, F, Matrix.of_apply, Pi.zero_apply]
    by_cases him : i = m
    · subst him; simp [hm_zero i]
    · simp [him]
  exact ⟨F, hF_supp, hF_zero, hF_sum⟩

/-- Sufficient residual PSD condition for uniform-protocol maximality: if for every unit state
`ketVec c φ` the residual `G - uniformS1GramSum c ψ φ` is positive semidefinite and annihilates
`ψ`, then `ψ` is uniform-protocol maximal. -/
theorem isUniformProtocolMaximal_of_residual_posSemidef {c : Fin d → H}
    (hc : ∀ m, ‖c m‖ = 1) {ψ : Fin d → ℂ} (hψ_norm : ‖ketVec c ψ‖ = 1)
    (hψ_ne : ∀ j, ψ j ≠ 0)
    (hres : ∀ φ : Fin d → ℂ, ‖ketVec c φ‖ = 1 →
      (superpositionGramMatrix c - uniformS1GramSum c ψ φ).PosSemidef ∧
      (superpositionGramMatrix c - uniformS1GramSum c ψ φ) *ᵥ ψ = 0) :
    IsUniformProtocolMaximal c ψ := by
  rw [isUniformProtocolMaximal_iff]
  refine ⟨hψ_norm, hψ_ne, fun φ hφ ↦ ?_⟩
  obtain ⟨hRpsd, hRψ⟩ := hres φ hφ
  obtain ⟨F, hF_supp, hF_zero, hF_sum⟩ :=
    exists_s2_matrices_of_posSemidef_mulVec_zero hc hRpsd hRψ
  rw [isUniformProtocolConvertible_iff]
  refine ⟨F, hF_supp, hF_zero, ?_⟩
  change uniformS1GramSum c ψ φ + ∑ m : Fin d, (F m)ᴴ * superpositionGramMatrix c * F m =
    superpositionGramMatrix c
  rw [hF_sum, add_sub_cancel]

private lemma minEigenvalue_mul_norm_sq_eq_of_prop1 [NeZero d] {c : Fin d → H}
    {ψ : Fin d → ℂ}
    (heig : superpositionGramMatrix c *ᵥ ψ =
      ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • ψ)
    (hmaj : ∀ i : Fin d, majorizationVec (superpositionGramMatrix c) ψ i = 1 / (d : ℂ))
    (i : Fin d) :
    (isHermitian_superpositionGramMatrix c).minEigenvalue * ‖ψ i‖ ^ 2 = 1 / (d : ℝ) := by
  have h1 := hmaj i
  rw [majorizationVec_apply, heig, Pi.smul_apply, smul_eq_mul] at h1
  have h2 : star (ψ i) *
      (((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) * ψ i) =
      (((isHermitian_superpositionGramMatrix c).minEigenvalue * ‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← star_mul_self_eq_ofReal_norm_sq]
    ring
  rw [h2, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div] at h1
  exact Complex.ofReal_injective h1

/-- Every entry `ψ i` is nonzero when `ψ` is a minimum-eigenvalue eigenvector with uniform
majorization vector `1 / d`. -/
lemma psi_ne_zero_of_prop1 [NeZero d] {c : Fin d → H} {ψ : Fin d → ℂ}
    (heig : superpositionGramMatrix c *ᵥ ψ =
      ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • ψ)
    (hmaj : ∀ i : Fin d, majorizationVec (superpositionGramMatrix c) ψ i = 1 / (d : ℂ))
    (i : Fin d) : ψ i ≠ 0 := norm_ne_zero_iff.mp fun h0 ↦ by
  have hprod := minEigenvalue_mul_norm_sq_eq_of_prop1 heig hmaj i
  rw [h0, sq, mul_zero, mul_zero] at hprod
  exact (one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))).ne' hprod.symm

private lemma minEigenvalue_ne_zero_of_prop1 [NeZero d] {c : Fin d → H} {ψ : Fin d → ℂ}
    (heig : superpositionGramMatrix c *ᵥ ψ =
      ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • ψ)
    (hmaj : ∀ i : Fin d, majorizationVec (superpositionGramMatrix c) ψ i = 1 / (d : ℂ)) :
    (isHermitian_superpositionGramMatrix c).minEigenvalue ≠ 0 := fun h0 ↦ by
  have hprod := minEigenvalue_mul_norm_sq_eq_of_prop1 heig hmaj 0
  rw [h0, zero_mul] at hprod
  exact (one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))).ne' hprod.symm

/-- Diagonal entry of the residual matrix `G - uniformS1GramSum c ψ φ` when `ψ` satisfies the
necessary eigenvector and uniform majorization conditions. -/
theorem residual_diag_eq [NeZero d] {c : Fin d → H} (hc : ∀ i, ‖c i‖ = 1) {ψ : Fin d → ℂ}
    (heig : superpositionGramMatrix c *ᵥ ψ =
      ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • ψ)
    (hmaj : ∀ i : Fin d, majorizationVec (superpositionGramMatrix c) ψ i = 1 / (d : ℂ))
    (φ : Fin d → ℂ) (i : Fin d) :
    (superpositionGramMatrix c - uniformS1GramSum c ψ φ) i i =
      ((1 - (isHermitian_superpositionGramMatrix c).minEigenvalue *
        ∑ j : Fin d, ‖φ j‖ ^ 2 : ℝ) : ℂ) := by
  have hψ_ne : ∀ j, ψ j ≠ 0 := psi_ne_zero_of_prop1 heig hmaj
  rw [Matrix.sub_apply, superpositionGramMatrix_diag_eq_one c hc i,
    uniformS1GramSum_diag hc hψ_ne φ i]
  have hprod := minEigenvalue_mul_norm_sq_eq_of_prop1 heig hmaj i
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hmin_ne := minEigenvalue_ne_zero_of_prop1 heig hmaj
  have hdψ : (d : ℝ) * ‖ψ i‖ ^ 2 =
      ((isHermitian_superpositionGramMatrix c).minEigenvalue)⁻¹ := by
    rw [eq_div_iff hd_ne] at hprod; field_simp; linarith
  have hdψ_c : (d : ℂ) * ((‖ψ i‖ ^ 2 : ℝ) : ℂ) =
      (((isHermitian_superpositionGramMatrix c).minEigenvalue : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, hdψ, Complex.ofReal_inv]
  rw [hdψ_c, div_inv_eq_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul]; ring

private lemma norm_eq_of_prop1 [NeZero d] {c : Fin d → H} {ψ : Fin d → ℂ}
    (heig : superpositionGramMatrix c *ᵥ ψ =
      ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • ψ)
    (hmaj : ∀ i : Fin d, majorizationVec (superpositionGramMatrix c) ψ i = 1 / (d : ℂ))
    (i l : Fin d) : ‖ψ i‖ = ‖ψ l‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (mul_left_cancel₀
    (minEigenvalue_ne_zero_of_prop1 heig hmaj)
    ((minEigenvalue_mul_norm_sq_eq_of_prop1 heig hmaj i).trans
      (minEigenvalue_mul_norm_sq_eq_of_prop1 heig hmaj l).symm))

/-- Off-diagonal entry of the residual matrix `G - uniformS1GramSum c ψ φ` for `2 ≤ d` and
`i ≠ l` when `ψ` satisfies the necessary eigenvector and uniform majorization conditions and
`ketVec c φ` has unit norm. -/
theorem residual_offDiag_eq [NeZero d] (hd : 2 ≤ d) {c : Fin d → H} (hc : ∀ i, ‖c i‖ = 1)
    {ψ : Fin d → ℂ}
    (heig : superpositionGramMatrix c *ᵥ ψ =
      ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • ψ)
    (hmaj : ∀ i : Fin d, majorizationVec (superpositionGramMatrix c) ψ i = 1 / (d : ℂ))
    {φ : Fin d → ℂ} (hφ : ‖ketVec c φ‖ = 1) {i l : Fin d} (hil : i ≠ l) :
    (superpositionGramMatrix c - uniformS1GramSum c ψ φ) i l =
      superpositionGramMatrix c i l -
        (((isHermitian_superpositionGramMatrix c).minEigenvalue / (d - 1 : ℝ) *
          (1 - ∑ j : Fin d, ‖φ j‖ ^ 2) : ℝ) : ℂ) *
        (ψ i / ((‖ψ i‖ : ℝ) : ℂ)) * star (ψ l / ((‖ψ l‖ : ℝ) : ℂ)) := by
  have hψ_ne : ∀ j, ψ j ≠ 0 := psi_ne_zero_of_prop1 heig hmaj
  rw [Matrix.sub_apply, uniformS1GramSum_offDiag hd c hψ_ne φ hil]
  congr 1
  have hnum : (∑ j : Fin d, ∑ k : Fin d,
      if j ≠ k then star (φ j) * superpositionGramMatrix c j k * φ k else 0) =
      ((1 - ∑ j : Fin d, ‖φ j‖ ^ 2 : ℝ) : ℂ) := by
    have hquad : star φ ⬝ᵥ (superpositionGramMatrix c *ᵥ φ) = 1 :=
      (norm_ketVec_eq_one_iff c φ).mp hφ
    have hsplit := star_dotProduct_gram_mulVec_split hc φ
    rw [hquad] at hsplit
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    exact eq_sub_of_add_eq' hsplit.symm
  rw [hnum]
  have hpi := minEigenvalue_mul_norm_sq_eq_of_prop1 heig hmaj i
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hnorm_eq : ‖ψ i‖ = ‖ψ l‖ := norm_eq_of_prop1 heig hmaj i l
  have hmin_ne := minEigenvalue_ne_zero_of_prop1 heig hmaj
  have hd_mul_c : (d : ℂ) * (((‖ψ i‖ : ℝ) : ℂ) * ((‖ψ l‖ : ℝ) : ℂ)) =
      (((isHermitian_superpositionGramMatrix c).minEigenvalue : ℝ) : ℂ)⁻¹ := by
    have hd_mul : (d : ℝ) * (‖ψ i‖ * ‖ψ l‖) =
        ((isHermitian_superpositionGramMatrix c).minEigenvalue)⁻¹ := by
      rw [← hnorm_eq, ← sq]
      have hpi' := hpi
      rw [eq_div_iff hd_pos.ne'] at hpi'
      field_simp; linarith
    rw [← Complex.ofReal_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, hd_mul,
      Complex.ofReal_inv]
  have hψi_ne : ((‖ψ i‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (hψ_ne i)).ne'
  have hψl_ne : ((‖ψ l‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (hψ_ne l)).ne'
  have hd1_c : ((d - 1 : ℕ) : ℂ) = (d : ℂ) - 1 := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ d)]; ring
  have hd1_r : ((d - 1 : ℝ) : ℂ) = (d : ℂ) - 1 := by push_cast; ring
  have hmin_c : (((isHermitian_superpositionGramMatrix c).minEigenvalue : ℝ) : ℂ) =
      ((d : ℂ) * (((‖ψ i‖ : ℝ) : ℂ) * ((‖ψ l‖ : ℝ) : ℂ)))⁻¹ := by rw [hd_mul_c, inv_inv]
  rw [hd1_c, Complex.ofReal_mul, Complex.ofReal_div, hd1_r, hmin_c, star_div₀, Complex.star_def,
    Complex.conj_ofReal]
  have hd_c_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hd1_c_ne : (d : ℂ) - 1 ≠ 0 := by rw [← hd1_c]; exact Nat.cast_ne_zero.mpr (by omega)
  have hsi_ne : star (ψ i) ≠ 0 := star_ne_zero.mpr (hψ_ne i)
  have hsl_ne : ψ l ≠ 0 := hψ_ne l
  have hsi_sq : star (ψ i) * ψ i = ((‖ψ i‖ : ℝ) : ℂ) ^ 2 := by
    rw [star_mul_self_eq_ofReal_norm_sq, Complex.ofReal_pow]
  have hsl_sq : starRingEnd ℂ (ψ l) * ψ l = ((‖ψ l‖ : ℝ) : ℂ) ^ 2 := RCLike.conj_mul (ψ l)
  calc
    ((1 - ∑ j : Fin d, ‖φ j‖ ^ 2 : ℝ) : ℂ) / ((d : ℂ) * ((d : ℂ) - 1) * star (ψ i) * ψ l) =
      ((1 - ∑ j : Fin d, ‖φ j‖ ^ 2 : ℝ) : ℂ) * (star (ψ i) * ψ i) *
        (starRingEnd ℂ (ψ l) * ψ l) /
        ((d : ℂ) * ((d : ℂ) - 1) * star (ψ i) * ψ l *
          (((‖ψ i‖ : ℝ) : ℂ) ^ 2 * ((‖ψ l‖ : ℝ) : ℂ) ^ 2)) := by
      rw [hsi_sq, hsl_sq]; field_simp
    _ = ((d : ℂ) * (((‖ψ i‖ : ℝ) : ℂ) * ((‖ψ l‖ : ℝ) : ℂ)))⁻¹ / ((d : ℂ) - 1) *
          ((1 - ∑ j : Fin d, ‖φ j‖ ^ 2 : ℝ) : ℂ) *
          (ψ i / ((‖ψ i‖ : ℝ) : ℂ)) * (starRingEnd ℂ (ψ l) / ((‖ψ l‖ : ℝ) : ℂ)) := by field_simp

/-- Zero-eigenvalue residual identity `(G - uniformS1GramSum c ψ φ) *ᵥ ψ = 0` when `ψ` satisfies
the necessary eigenvector and uniform majorization conditions and `ketVec c φ` has unit norm. -/
theorem residual_mulVec_self_eq_zero [NeZero d] {c : Fin d → H} (hc : ∀ i, ‖c i‖ = 1)
    {ψ : Fin d → ℂ}
    (heig : superpositionGramMatrix c *ᵥ ψ =
      ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • ψ)
    (hmaj : ∀ i : Fin d, majorizationVec (superpositionGramMatrix c) ψ i = 1 / (d : ℂ))
    {φ : Fin d → ℂ} (hφ : ‖ketVec c φ‖ = 1) :
    (superpositionGramMatrix c - uniformS1GramSum c ψ φ) *ᵥ ψ = 0 := by
  ext i
  simp only [Pi.zero_apply]
  by_cases hd1 : d = 1
  · subst hd1
    have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    have hdiag := residual_diag_eq hc heig hmaj φ 0
    have hmin_eq : (isHermitian_superpositionGramMatrix c).minEigenvalue = 1 := by
      have h0 := congrFun heig 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one,
        superpositionGramMatrix_diag_eq_one c hc 0, one_mul, Pi.smul_apply, smul_eq_mul] at h0
      have hψ0 : ψ 0 ≠ 0 := psi_ne_zero_of_prop1 heig hmaj 0
      have hmin_c : ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) = 1 :=
        mul_right_cancel₀ hψ0 (by simpa using h0.symm)
      exact_mod_cast hmin_c
    have hφ0 : ‖φ 0‖ ^ 2 = 1 := by
      have hquad := (norm_ketVec_eq_one_iff c φ).mp hφ
      rw [dotProduct, Fin.sum_univ_one, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
        superpositionGramMatrix_diag_eq_one c hc 0, one_mul, Pi.star_apply,
        star_mul_self_eq_ofReal_norm_sq] at hquad
      exact_mod_cast hquad
    rw [Fin.sum_univ_one, hmin_eq, hφ0, mul_one, sub_self, Complex.ofReal_zero] at hdiag
    rw [hdiag, zero_mul]
  · have hd2 : 2 ≤ d := by
      have hd0 : d ≠ 0 := NeZero.ne d
      omega
    rw [Matrix.sub_mulVec, Pi.sub_apply, heig, Pi.smul_apply, smul_eq_mul, sub_eq_zero]
    symm
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hψ_ne : ∀ j, ψ j ≠ 0 := psi_ne_zero_of_prop1 heig hmaj
    have hdiag : uniformS1GramSum c ψ φ i i * ψ i =
        (((isHermitian_superpositionGramMatrix c).minEigenvalue *
          ∑ j : Fin d, ‖φ j‖ ^ 2 : ℝ) : ℂ) * ψ i := by
      have hres_ii := residual_diag_eq hc heig hmaj φ i
      rw [Matrix.sub_apply, superpositionGramMatrix_diag_eq_one c hc i] at hres_ii
      rw [Complex.ofReal_sub, Complex.ofReal_one] at hres_ii
      rw [sub_right_inj.mp hres_ii]
    have hoff : (∑ l ∈ Finset.univ.erase i, uniformS1GramSum c ψ φ i l * ψ l) =
        (((isHermitian_superpositionGramMatrix c).minEigenvalue *
          (1 - ∑ j : Fin d, ‖φ j‖ ^ 2) : ℝ) : ℂ) * ψ i := by
      have hterm : ∀ l ∈ Finset.univ.erase i,
          uniformS1GramSum c ψ φ i l * ψ l =
            (((isHermitian_superpositionGramMatrix c).minEigenvalue / (d - 1 : ℝ) *
              (1 - ∑ j : Fin d, ‖φ j‖ ^ 2) : ℝ) : ℂ) * ψ i := fun l hl ↦ by
        have hil : i ≠ l := (Finset.mem_erase.mp hl).1.symm
        have hres_il := residual_offDiag_eq hd2 hc heig hmaj hφ hil
        rw [Matrix.sub_apply] at hres_il
        rw [sub_right_inj.mp hres_il]
        have hnorm_eq : ‖ψ i‖ = ‖ψ l‖ := norm_eq_of_prop1 heig hmaj i l
        have hψi_ne : ((‖ψ i‖ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (hψ_ne i)).ne'
        have hψl_ne : ((‖ψ l‖ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (hψ_ne l)).ne'
        rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
        set coeff : ℂ := (((isHermitian_superpositionGramMatrix c).minEigenvalue / (d - 1 : ℝ) *
          (1 - ∑ j : Fin d, ‖φ j‖ ^ 2) : ℝ) : ℂ)
        have hsl_sq : starRingEnd ℂ (ψ l) * ψ l = ((‖ψ l‖ : ℝ) : ℂ) ^ 2 := RCLike.conj_mul (ψ l)
        calc
          coeff * (ψ i / ((‖ψ i‖ : ℝ) : ℂ)) * (starRingEnd ℂ (ψ l) / ((‖ψ l‖ : ℝ) : ℂ)) * ψ l =
            coeff * (ψ i * (starRingEnd ℂ (ψ l) * ψ l) /
              (((‖ψ i‖ : ℝ) : ℂ) * ((‖ψ l‖ : ℝ) : ℂ))) := by ring
          _ = coeff * ψ i := by
            rw [hsl_sq, ← hnorm_eq]
            field_simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      simp only [nsmul_eq_mul]
      have hd1_c : ((d - 1 : ℕ) : ℂ) = ((d - 1 : ℝ) : ℂ) := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ d)]
        ring
      have hd1_ne : (d : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : d ≠ 1))
      rw [hd1_c, ← mul_assoc, ← Complex.ofReal_mul]
      congr 2; field_simp
    rw [hdiag, hoff, ← add_mul, ← Complex.ofReal_add]
    congr 2; ring

end S2FactorizationAndResiduals

end Papers.arxiv_2111_05690
