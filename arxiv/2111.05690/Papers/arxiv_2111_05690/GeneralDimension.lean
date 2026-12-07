module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hüseyin Talha Şenyaşa and Gökhan Torun, "Golden states in resource theory of superposition",
arXiv:2111.05690 (v2), https://arxiv.org/abs/2111.05690, Phys. Rev. A 105, 042410 (2022),
DOI: 10.1103/PhysRevA.105.042410. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2111_05690.ResourceMonotones

import PaperLib.LinearAlgebra.Matrix.DiagDominant
import Mathlib.Algebra.Order.Chebyshev

/-!
# Maximal Superposition States in Arbitrary Finite Dimension

Formalizes Gram-matrix basis realization (`exists_basis_of_posDef_diag_eq_one`), the general
equiangular phase-modulated Gram matrix family (`equiangularPhaseGram`,
`equiangularPhaseMaximalVec`, `equiangular_phase_maximal_state`), and Proposition 3
(`psiPlusD`, `proposition3_d_dim_maximal_state`, `exists_proposition3_basis`) for $d$-dimensional
systems with equal real inner products $s \in \bigl(\frac{1}{1-d}, 0\bigr]$, together with their
$l_1$-norm, relative entropy, and constant-trace evaluations.

## Main declarations

- Gram-matrix basis realization: `exists_basis_of_posDef_diag_eq_one`.
- Equiangular phase family: `equiangularPhaseGram`, `equiangularPhaseGram_isHermitian`,
  `equiangularPhaseGram_mulVec_self`, `equiangularPhaseGram_posDef`,
  `equiangularPhaseGram_minEigenvalue`, `equiangularPhaseMaximalVec`,
  `equiangular_phase_maximal_state`.
- General-dimension Proposition 3 (``, ``):
  `psiPlusD`, `ketVec_psiPlusD`, `proposition3_d_dim_maximal_state`,
  `l1Superposition_psiPlusD`, `relativeEntropyOfSuperposition_psiPlusD`,
  `constant_trace_psiPlusD`, `exists_proposition3_basis`.

## Source correspondence

Formalizes Section IV.C (``, ``, and lines 597–672) of
`arXiv:2111.05690v2`, and provides the general equiangular-phase sufficiency theorem used across
Sections IV.A and IV.B.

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

/-! ### Gram-Matrix Basis Realization -/

section GramBasisRealization

/-- Any positive-definite complex matrix `G : Matrix (Fin d) (Fin d) ℂ` with unit diagonal entries
`G i i = 1` is the Gram matrix `superpositionGramMatrix c` of a normalized linearly independent
spanning family `c : Fin d → EuclideanSpace ℂ (Fin d)`. -/
theorem exists_basis_of_posDef_diag_eq_one {d : ℕ} {G : Matrix (Fin d) (Fin d) ℂ}
    (hG : G.PosDef) (hdiag : ∀ i : Fin d, G i i = 1) :
    ∃ c : Fin d → EuclideanSpace ℂ (Fin d),
      (∀ i : Fin d, ‖c i‖ = 1) ∧ LinearIndependent ℂ c ∧
        Submodule.span ℂ (Set.range c) = ⊤ ∧ superpositionGramMatrix c = G := by
  have hGT : Gᵀ.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
      exact hG.isHermitian.apply j i
    · have hquad : star x ⬝ᵥ (Gᵀ *ᵥ x) = star (star x) ⬝ᵥ (G *ᵥ star x) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, star_star,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hquad]
      exact hG.dotProduct_mulVec_pos (fun h ↦ hx (star_eq_zero.mp h))
  obtain ⟨w, hw⟩ := hGT.posSemidef.eq_sum_vecMulVec_mul_star
  let c : Fin d → EuclideanSpace ℂ (Fin d) := fun i ↦ WithLp.toLp 2 (fun k ↦ w k i)
  have hgram : superpositionGramMatrix c = G := by
    ext i j
    rw [superpositionGramMatrix_apply, EuclideanSpace.inner_eq_star_dotProduct]
    have hGij : G i j = (Gᵀ) j i := rfl
    rw [hGij, hw, Matrix.sum_apply]
    simp only [dotProduct, Pi.star_apply, Matrix.vecMulVec_apply, c]
  have hc_li : LinearIndependent ℂ c :=
    Matrix.linearIndependent_of_posDef_gram
      (by rw [← superpositionGramMatrix_def, hgram]; exact hG)
  have hc_span : Submodule.span ℂ (Set.range c) = ⊤ := by
    by_cases hd0 : d = 0
    · subst hd0
      exact Submodule.eq_top_of_finrank_eq (by simp)
    · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
      exact hc_li.span_eq_top_of_card_eq_finrank (by simp)
  have hc_norm : ∀ i : Fin d, ‖c i‖ = 1 := fun i ↦ by
    have hket : ketVec c (Pi.single i (1 : ℂ)) = c i := by simp [ketVec_def]
    have hquad : star (Pi.single i (1 : ℂ)) ⬝ᵥ (G *ᵥ Pi.single i (1 : ℂ)) = 1 := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply, hdiag i]
    have hsq : ((‖c i‖ : ℂ) ^ 2) = 1 := by
      rw [← hket, norm_ketVec_sq_eq_dotProduct, hgram]
      exact hquad
    have hsq_r : ‖c i‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using hsq)
    nlinarith [norm_nonneg (c i)]
  exact ⟨c, hc_norm, hc_li, hc_span, hgram⟩

end GramBasisRealization

/-! ### Equiangular Phase-Modulated Gram Matrices -/

section EquiangularPhaseFamily

variable {d : ℕ}

/-- The `d × d` equiangular phase-modulated Gram matrix with diagonal `1` and off-diagonal entries
`(r : ℂ) * u i * star (u j)` for `i ≠ j`. -/
def equiangularPhaseGram (u : Fin d → ℂ) (r : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j ↦ if i = j then 1 else (r : ℂ) * u i * star (u j)

theorem equiangularPhaseGram_def (u : Fin d → ℂ) (r : ℝ) :
    equiangularPhaseGram u r =
      Matrix.of fun i j ↦ if i = j then 1 else (r : ℂ) * u i * star (u j) := rfl

@[simp, grind =] theorem equiangularPhaseGram_apply (u : Fin d → ℂ) (r : ℝ) (i j : Fin d) :
    equiangularPhaseGram u r i j = if i = j then 1 else (r : ℂ) * u i * star (u j) := rfl

/-- `equiangularPhaseGram u r` is Hermitian for every `u : Fin d → ℂ` and `r : ℝ`. -/
theorem equiangularPhaseGram_isHermitian (u : Fin d → ℂ) (r : ℝ) :
    (equiangularPhaseGram u r).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, equiangularPhaseGram_apply, equiangularPhaseGram_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, star_mul, Complex.star_def, Complex.conj_ofReal,
      starRingEnd_self_apply]
    ring

/-- Any unit-modulus phase vector `u` (`∀ i, ‖u i‖ = 1`) is an eigenvector of
`equiangularPhaseGram u r` with eigenvalue `1 + (d - 1) * r`. -/
theorem equiangularPhaseGram_mulVec_self [NeZero d] {u : Fin d → ℂ} (hu : ∀ i, ‖u i‖ = 1)
    (r : ℝ) :
    equiangularPhaseGram u r *ᵥ u = ((1 + ((d : ℝ) - 1) * r : ℝ) : ℂ) • u := by
  ext i
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    Pi.smul_apply, smul_eq_mul]
  have hdiag : equiangularPhaseGram u r i i * u i = u i := by simp
  have hoff : (∑ j ∈ Finset.univ.erase i, equiangularPhaseGram u r i j * u j) =
      ((((d : ℝ) - 1) * r : ℝ) : ℂ) * u i := by
    have hterm : ∀ j ∈ Finset.univ.erase i,
        equiangularPhaseGram u r i j * u j = (r : ℂ) * u i := fun j hj ↦ by
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [equiangularPhaseGram_apply]
      simp only [hij, ↓reduceIte]
      rw [mul_assoc, mul_assoc, star_mul_self_eq_ofReal_norm_sq, hu j, one_pow, Complex.ofReal_one,
        mul_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, nsmul_eq_mul]
    have hd1 : ((d - 1 : ℕ) : ℂ) = (((d : ℝ) - 1 : ℝ) : ℂ) := by
      push_cast [Nat.cast_sub (NeZero.pos d)]; ring
    rw [hd1, Complex.ofReal_mul]; ring
  rw [hdiag, hoff, Complex.ofReal_add, Complex.ofReal_one]; ring

private lemma equiangularPhaseGram_eq_add_vecMulVec {u : Fin d → ℂ} (hu : ∀ i, ‖u i‖ = 1)
    (r : ℝ) :
    equiangularPhaseGram u r =
      ((1 - r : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
        (r : ℂ) • Matrix.vecMulVec u (star u) := by
  ext i j
  simp only [equiangularPhaseGram_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  split_ifs with hij
  · subst hij
    have hu_sq : u i * star (u i) = 1 := by
      rw [mul_comm, star_mul_self_eq_ofReal_norm_sq, hu i, one_pow, Complex.ofReal_one]
    rw [mul_one, hu_sq, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  · rw [mul_zero, zero_add, mul_assoc]

private lemma equiangularPhaseGram_quad_ge {u : Fin d → ℂ} (hu : ∀ i, ‖u i‖ = 1)
    {r : ℝ} (hr_le : r ≤ 0) (v : Fin d → ℂ) :
    (1 + ((d : ℝ) - 1) * r) * (∑ i : Fin d, ‖v i‖ ^ 2) ≤
      RCLike.re (star v ⬝ᵥ (equiangularPhaseGram u r *ᵥ v)) := by
  have hmat : star v ⬝ᵥ (equiangularPhaseGram u r *ᵥ v) =
      ((1 - r : ℝ) : ℂ) * ((∑ i : Fin d, ‖v i‖ ^ 2 : ℝ) : ℂ) +
        ((r * ‖∑ i : Fin d, star (v i) * u i‖ ^ 2 : ℝ) : ℂ) := by
    rw [equiangularPhaseGram_eq_add_vecMulVec hu r, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    have h1 : star v ⬝ᵥ v = ((∑ i : Fin d, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, star_mul_self_eq_ofReal_norm_sq, Complex.ofReal_sum]
    have h2 : star v ⬝ᵥ (Matrix.vecMulVec u (star u) *ᵥ v) =
        ((‖∑ i : Fin d, star (v i) * u i‖ ^ 2 : ℝ) : ℂ) := by
      have hfac : star v ⬝ᵥ (Matrix.vecMulVec u (star u) *ᵥ v) =
          (∑ i : Fin d, star (v i) * u i) * (∑ j : Fin d, star (u j) * v j) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hconj : (∑ j : Fin d, star (u j) * v j) = star (∑ i : Fin d, star (v i) * u i) := by
        rw [star_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [star_mul, star_star, mul_comm]
      rw [hfac, hconj, mul_comm, star_mul_self_eq_ofReal_norm_sq]
    rw [h1, h2, Complex.ofReal_mul]
  have hre : RCLike.re (star v ⬝ᵥ (equiangularPhaseGram u r *ᵥ v)) =
      (1 - r) * (∑ i : Fin d, ‖v i‖ ^ 2) + r * ‖∑ i : Fin d, star (v i) * u i‖ ^ 2 := by
    rw [hmat, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    exact RCLike.ofReal_re _
  have hcs : ‖∑ i : Fin d, star (v i) * u i‖ ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, ‖v i‖ ^ 2 := by
    have htri : ‖∑ i : Fin d, star (v i) * u i‖ ≤ ∑ i : Fin d, ‖v i‖ := by
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [norm_mul, norm_star, hu i, mul_one]
    have hsq1 : ‖∑ i : Fin d, star (v i) * u i‖ ^ 2 ≤ (∑ i : Fin d, ‖v i‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (∑ i : Fin d, star (v i) * u i),
        Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) ↦ norm_nonneg (v i))]) htri
    have hsq2 : (∑ i : Fin d, ‖v i‖) ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, ‖v i‖ ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin d ↦ ‖v i‖)
    exact hsq1.trans hsq2
  have hmul_r : r * ((d : ℝ) * ∑ i : Fin d, ‖v i‖ ^ 2) ≤
      r * ‖∑ i : Fin d, star (v i) * u i‖ ^ 2 :=
    mul_le_mul_of_nonpos_left hcs hr_le
  rw [hre]
  linarith

private lemma one_add_sub_one_mul_pos (hd : 2 ≤ d) {r : ℝ} (hr_gt : 1 / (1 - (d : ℝ)) < r) :
    0 < 1 + ((d : ℝ) - 1) * r := by
  have hd_gt : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have h1d_neg : 1 - (d : ℝ) < 0 := sub_neg.mpr hd_gt
  have hmul : r * (1 - (d : ℝ)) < (1 / (1 - (d : ℝ))) * (1 - (d : ℝ)) :=
    mul_lt_mul_of_neg_right hr_gt h1d_neg
  rw [one_div_mul_cancel h1d_neg.ne] at hmul
  linarith

/-- For `2 ≤ d`, unit phases `u`, and `1 / (1 - d) < r ≤ 0`, `equiangularPhaseGram u r` is
positive definite. -/
theorem equiangularPhaseGram_posDef (hd : 2 ≤ d) {u : Fin d → ℂ} (hu : ∀ i, ‖u i‖ = 1)
    {r : ℝ} (hr_gt : 1 / (1 - (d : ℝ)) < r) (hr_le : r ≤ 0) :
    (equiangularPhaseGram u r).PosDef := by
  have : NeZero d := ⟨by omega⟩
  have hlam_pos : 0 < 1 + ((d : ℝ) - 1) * r := one_add_sub_one_mul_pos hd hr_gt
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (equiangularPhaseGram_isHermitian u r) fun v hv ↦ ?_
  have hv_pos : 0 < ∑ i : Fin d, ‖v i‖ ^ 2 := by
    by_contra hle; push Not at hle
    exact hv (funext fun i ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp
        (le_antisymm hle (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)) i (Finset.mem_univ i))))
  have hre : 0 < RCLike.re (star v ⬝ᵥ (equiangularPhaseGram u r *ᵥ v)) :=
    (mul_pos hlam_pos hv_pos).trans_le (equiangularPhaseGram_quad_ge hu hr_le v)
  exact Complex.pos_iff.mpr
    ⟨hre, ((equiangularPhaseGram_isHermitian u r).im_star_dotProduct_mulVec_self v).symm⟩

/-- For `[NeZero d]`, unit phases `u`, and `r ≤ 0`, the minimum eigenvalue of
`equiangularPhaseGram u r` equals `1 + (d - 1) * r`. -/
theorem equiangularPhaseGram_minEigenvalue [NeZero d] {u : Fin d → ℂ}
    (hu : ∀ i, ‖u i‖ = 1) {r : ℝ} (hr_le : r ≤ 0) :
    (equiangularPhaseGram_isHermitian u r).minEigenvalue = 1 + ((d : ℝ) - 1) * r := by
  set G := equiangularPhaseGram u r
  set hG := equiangularPhaseGram_isHermitian u r
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have h1 := hu ⟨0, NeZero.pos d⟩
    rw [congrFun h0 ⟨0, NeZero.pos d⟩, Pi.zero_apply, norm_zero] at h1
    exact zero_ne_one h1
  have hu_norm : ∑ i : Fin d, ‖u i‖ ^ 2 = d := by simp [hu]
  have hle : hG.minEigenvalue ≤ 1 + ((d : ℝ) - 1) * r := by
    have hray := minEigenvalue_le_rayleighQuotient hG hu_ne
    rw [rayleighQuotient_def, equiangularPhaseGram_mulVec_self hu r, dotProduct_smul,
      smul_eq_mul] at hray
    have hdot : star u ⬝ᵥ u = (d : ℂ) := by
      simp only [dotProduct, Pi.star_apply, star_mul_self_eq_ofReal_norm_sq, hu, one_pow,
        Complex.ofReal_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
    rw [hdot, ← Complex.ofReal_natCast, ← Complex.ofReal_mul] at hray
    have hre : RCLike.re (((1 + ((d : ℝ) - 1) * r) * (d : ℝ) : ℝ) : ℂ) =
        (1 + ((d : ℝ) - 1) * r) * (d : ℝ) := Complex.ofReal_re _
    rw [hre, hu_norm] at hray
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    rwa [mul_div_cancel_right₀ _ hd_pos.ne'] at hray
  have hge : 1 + ((d : ℝ) - 1) * r ≤ hG.minEigenvalue := by
    obtain ⟨k, hk⟩ := hG.isLeast_range_eigenvalues_minEigenvalue.1
    let v : Fin d → ℂ := hG.eigenvectorBasis k
    have hv_norm : ∑ i : Fin d, ‖v i‖ ^ 2 = 1 := by
      have h1 : ‖hG.eigenvectorBasis k‖ ^ 2 = 1 := by
        rw [hG.eigenvectorBasis.orthonormal.norm_eq_one k, one_pow]
      rwa [EuclideanSpace.norm_sq_eq] at h1
    have hv_eig : G *ᵥ v = (hG.minEigenvalue : ℂ) • v := by
      dsimp [G, v]
      rw [← hk]
      exact hG.mulVec_eigenvectorBasis k
    have hquad : RCLike.re (star v ⬝ᵥ (G *ᵥ v)) = hG.minEigenvalue := by
      rw [hv_eig, dotProduct_smul, smul_eq_mul]
      have hdot : star v ⬝ᵥ v = 1 := by
        simp only [dotProduct, Pi.star_apply, star_mul_self_eq_ofReal_norm_sq, ← Complex.ofReal_sum,
          hv_norm, Complex.ofReal_one]
      rw [hdot, mul_one]
      exact Complex.ofReal_re _
    have hq := equiangularPhaseGram_quad_ge hu hr_le v
    rw [hv_norm, mul_one, hquad] at hq
    exact hq
  exact le_antisymm hle hge

/-- Normalized candidate maximal state vector `(1 / √(d * (1 + (d - 1) * r))) • u` for an
equiangular phase-modulated Gram matrix. -/
noncomputable def equiangularPhaseMaximalVec (d : ℕ) (u : Fin d → ℂ) (r : ℝ) : Fin d → ℂ :=
  ((Real.sqrt (1 / ((d : ℝ) * (1 + ((d : ℝ) - 1) * r))) : ℝ) : ℂ) • u

theorem equiangularPhaseMaximalVec_def (d : ℕ) (u : Fin d → ℂ) (r : ℝ) :
    equiangularPhaseMaximalVec d u r =
      ((Real.sqrt (1 / ((d : ℝ) * (1 + ((d : ℝ) - 1) * r))) : ℝ) : ℂ) • u := rfl

@[simp, grind =] theorem equiangularPhaseMaximalVec_apply (d : ℕ) (u : Fin d → ℂ) (r : ℝ)
    (i : Fin d) :
    equiangularPhaseMaximalVec d u r i =
      ((Real.sqrt (1 / ((d : ℝ) * (1 + ((d : ℝ) - 1) * r))) : ℝ) : ℂ) * u i := rfl

private lemma isHermitian_uniformS1GramSum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (c : Fin d → H) (ψ φ : Fin d → ℂ) :
    (uniformS1GramSum c ψ φ).IsHermitian := by
  rw [uniformS1GramSum_def]
  change (∑ σ : Equiv.Perm (Fin d),
      (uniformProtocolS1Matrix σ ψ φ)ᴴ * superpositionGramMatrix c *
        uniformProtocolS1Matrix σ ψ φ)ᴴ =
    ∑ σ : Equiv.Perm (Fin d),
      (uniformProtocolS1Matrix σ ψ φ)ᴴ * superpositionGramMatrix c *
        uniformProtocolS1Matrix σ ψ φ
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (isHermitian_superpositionGramMatrix c).eq, Matrix.mul_assoc]

/-- Any basis `c : Fin d → H` (`2 ≤ d`) whose Gram matrix has the equiangular phase-modulated form
`equiangularPhaseGram u r` (`∀ i, ‖u i‖ = 1`, `1 / (1 - d) < r ≤ 0`) admits
`equiangularPhaseMaximalVec d u r` as a uniform-protocol, pure-state, and mixed-state maximal
superposition state. -/
theorem equiangular_phase_maximal_state {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [NeZero d] (hd : 2 ≤ d) (c : Fin d → H)
    (hc : ∀ i, ‖c i‖ = 1) (hc_span : Submodule.span ℂ (Set.range c) = ⊤)
    {u : Fin d → ℂ} (hu : ∀ i, ‖u i‖ = 1) {r : ℝ} (hr_gt : 1 / (1 - (d : ℝ)) < r)
    (hr_le : r ≤ 0) (hgram : superpositionGramMatrix c = equiangularPhaseGram u r) :
    let ψ := equiangularPhaseMaximalVec d u r
    superpositionGramMatrix c *ᵥ ψ =
        ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • ψ ∧
      (∀ i : Fin d, majorizationVec (superpositionGramMatrix c) ψ i = 1 / (d : ℂ)) ∧
      IsUniformProtocolMaximal c ψ ∧
      IsMaximalSuperpositionState c ψ ∧
      IsMixedMaximalSuperpositionState c ψ := by
  dsimp only
  set ψ := equiangularPhaseMaximalVec d u r
  set G := superpositionGramMatrix c
  set hG := isHermitian_superpositionGramMatrix c
  have hGpd : G.PosDef := by
    rw [hgram]
    exact equiangularPhaseGram_posDef hd hu hr_gt hr_le
  have hc_li : LinearIndependent ℂ c :=
    Matrix.linearIndependent_of_posDef_gram (superpositionGramMatrix_def c ▸ hGpd)
  have hmin : hG.minEigenvalue = 1 + ((d : ℝ) - 1) * r := by
    rw [hG.minEigenvalue_congr hgram (equiangularPhaseGram_isHermitian u r)]
    exact equiangularPhaseGram_minEigenvalue hu hr_le
  have hmin_pos : 0 < hG.minEigenvalue := hGpd.minEigenvalue_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  set α : ℝ := Real.sqrt (1 / ((d : ℝ) * hG.minEigenvalue))
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (one_div_pos.mpr (mul_pos hd_pos hmin_pos))
  have hα_sq : α ^ 2 = 1 / ((d : ℝ) * hG.minEigenvalue) :=
    Real.sq_sqrt (one_div_nonneg.mpr (mul_nonneg hd_pos.le hmin_pos.le))
  have hψ_eq : ψ = (α : ℂ) • u := by
    ext i
    simp [ψ, α, hmin]
  have heig : G *ᵥ ψ = (hG.minEigenvalue : ℂ) • ψ := by
    rw [hψ_eq, Matrix.mulVec_smul, hgram, equiangularPhaseGram_mulVec_self hu r, ← hmin,
      smul_comm]
  have hmaj : ∀ i : Fin d, majorizationVec G ψ i = 1 / (d : ℂ) := fun i ↦ by
    rw [majorizationVec_apply, heig, Pi.smul_apply, smul_eq_mul, hψ_eq, Pi.smul_apply, smul_eq_mul,
      star_mul, Complex.star_def, Complex.conj_ofReal]
    have hu_sq : star (u i) * u i = 1 := by
      rw [star_mul_self_eq_ofReal_norm_sq, hu i, one_pow, Complex.ofReal_one]
    have hcalc : star (u i) * (α : ℂ) * ((hG.minEigenvalue : ℂ) * ((α : ℂ) * u i)) =
        ((hG.minEigenvalue * α ^ 2 : ℝ) : ℂ) * (star (u i) * u i) := by
      rw [Complex.ofReal_mul, Complex.ofReal_pow]; ring
    change star (u i) * (α : ℂ) * ((hG.minEigenvalue : ℂ) * ((α : ℂ) * u i)) = 1 / (d : ℂ)
    rw [hcalc, hu_sq, mul_one, hα_sq]
    have hmin_ne : hG.minEigenvalue ≠ 0 := hmin_pos.ne'
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    have hre_eq : hG.minEigenvalue * (1 / ((d : ℝ) * hG.minEigenvalue)) = 1 / (d : ℝ) := by
      field_simp
    rw [hre_eq, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  have hψ_norm : ‖ketVec c ψ‖ = 1 := by
    rw [norm_ketVec_eq_one_iff, ← sum_majorizationVec_eq_dotProduct]
    have hsum : (∑ i : Fin d, majorizationVec G ψ i) = ∑ _i : Fin d, (1 / (d : ℂ)) :=
      Finset.sum_congr rfl fun i _ ↦ hmaj i
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hd_ne]
  have hψ_ne : ∀ j, ψ j ≠ 0 := fun j ↦ by
    rw [hψ_eq, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hα_pos.ne')
      (norm_pos_iff.mp (by rw [hu j]; exact zero_lt_one))
  have humax : IsUniformProtocolMaximal c ψ := by
    refine isUniformProtocolMaximal_of_residual_posSemidef hc hψ_norm hψ_ne fun φ hφ ↦ ?_
    refine ⟨?_, residual_mulVec_self_eq_zero hc heig hmaj hφ⟩
    let R := superpositionGramMatrix c - uniformS1GramSum c ψ φ
    have hRH : R.IsHermitian :=
      (isHermitian_superpositionGramMatrix c).sub (isHermitian_uniformS1GramSum c ψ φ)
    let S : ℝ := ∑ j : Fin d, ‖φ j‖ ^ 2
    let Δ : ℝ := 1 - hG.minEigenvalue * S
    have hΔ_nn : 0 ≤ Δ :=
      one_sub_minEigenvalue_mul_sum_norm_sq_nonneg hGpd ((norm_ketVec_eq_one_iff c φ).mp hφ)
    have hdiag_nn : ∀ i : Fin d, 0 ≤ RCLike.re (R i i) := fun i ↦ by
      change 0 ≤ RCLike.re ((superpositionGramMatrix c - uniformS1GramSum c ψ φ) i i)
      rw [residual_diag_eq hc heig hmaj φ i]
      change 0 ≤ (Δ : ℂ).re
      rw [Complex.ofReal_re]
      exact hΔ_nn
    have hdom : R.IsRowDiagDominant := by
      rw [Matrix.isRowDiagDominant_iff]
      intro i
      rw [Matrix.offDiagRowSum_def]
      have hRii : ‖R i i‖ = Δ := by
        change ‖(superpositionGramMatrix c - uniformS1GramSum c ψ φ) i i‖ = Δ
        rw [residual_diag_eq hc heig hmaj φ i]
        change ‖(Δ : ℂ)‖ = Δ
        rw [Complex.norm_real, Real.norm_of_nonneg hΔ_nn]
      have hnorm_ψ : ∀ k : Fin d, ‖ψ k‖ = α := fun k ↦ by
        rw [hψ_eq, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hα_pos.le, hu k, mul_one]
      have hψ_div : ∀ k : Fin d, ψ k / ((‖ψ k‖ : ℝ) : ℂ) = u k := fun k ↦ by
        rw [hnorm_ψ k, hψ_eq, Pi.smul_apply, smul_eq_mul,
          mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hα_pos.ne')]
      have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
        have hd_gt : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
        linarith
      have hoff_norm : ∀ l ∈ Finset.univ.erase i, ‖R i l‖ = Δ / ((d : ℝ) - 1) := fun l hl ↦ by
        have hil : i ≠ l := (Finset.mem_erase.mp hl).1.symm
        change ‖(superpositionGramMatrix c - uniformS1GramSum c ψ φ) i l‖ = Δ / ((d : ℝ) - 1)
        rw [residual_offDiag_eq hd hc heig hmaj hφ hil, hψ_div i, hψ_div l]
        have hGil : G i l = (r : ℂ) * u i * star (u l) := by
          rw [hgram, equiangularPhaseGram_apply]
          simp [hil]
        have hcoeff : r - (isHermitian_superpositionGramMatrix c).minEigenvalue / ((d : ℝ) - 1) *
            (1 - S) = -Δ / ((d : ℝ) - 1) := by
          have hmin' : (isHermitian_superpositionGramMatrix c).minEigenvalue =
              1 + ((d : ℝ) - 1) * r := hmin
          have hΔ' : Δ = 1 - (1 + ((d : ℝ) - 1) * r) * S := by rw [← hmin']
          rw [hmin', hΔ']
          have hd1_ne : (d : ℝ) - 1 ≠ 0 := hd1_pos.ne'
          field_simp
          ring
        have hRil : superpositionGramMatrix c i l -
            (((isHermitian_superpositionGramMatrix c).minEigenvalue / ((d : ℝ) - 1) *
              (1 - ∑ j : Fin d, ‖φ j‖ ^ 2) : ℝ) : ℂ) * u i * star (u l) =
            ((-Δ / ((d : ℝ) - 1) : ℝ) : ℂ) * u i * star (u l) := by
          change G i l - ((((isHermitian_superpositionGramMatrix c).minEigenvalue /
            ((d : ℝ) - 1) * (1 - S) : ℝ) : ℂ) * u i * star (u l)) = _
          rw [hGil, ← hcoeff]
          push_cast
          ring
        rw [hRil, norm_mul, norm_mul, Complex.norm_real, norm_star, hu i, hu l, mul_one, mul_one,
          Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg hΔ_nn, abs_of_pos hd1_pos]
      rw [Finset.sum_congr rfl hoff_norm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, nsmul_eq_mul]
      have hd1_nat : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ d)]; ring
      rw [hd1_nat, mul_div_cancel₀ _ hd1_pos.ne', hRii]
    exact hRH.posSemidef_of_isRowDiagDominant hdiag_nn hdom
  have hpmax : IsMaximalSuperpositionState c ψ :=
    humax.isMaximalSuperpositionState hc_li hc_span
  exact ⟨heig, hmaj, humax, hpmax, hpmax.isMixedMaximalSuperpositionState hc_span⟩

end EquiangularPhaseFamily

/-! ### General $d$-Dimensional Equal Real Inner-Product Setting (`Prop:3`) -/

section Proposition3

/-- Candidate maximal state vector `psiPlusD d s` for `d`-dimensional systems with equal real
overlaps `s ∈ (1 / (1 - d), 0]`:
`ketVec c (psiPlusD d s) = (1 / √(d * (1 + (d - 1) * s))) • ∑ j, c j`. -/
noncomputable def psiPlusD (d : ℕ) (s : ℝ) : Fin d → ℂ :=
  equiangularPhaseMaximalVec d (fun _ ↦ 1) s

theorem psiPlusD_def (d : ℕ) (s : ℝ) :
    psiPlusD d s = equiangularPhaseMaximalVec d (fun _ ↦ 1) s := rfl

@[simp, grind =] theorem psiPlusD_apply (d : ℕ) (s : ℝ) (j : Fin d) :
    psiPlusD d s j = ((Real.sqrt (1 / ((d : ℝ) * (1 + ((d : ℝ) - 1) * s))) : ℝ) : ℂ) := by
  simp [psiPlusD]

/-- Dirac-ket expansion of `ketVec c (psiPlusD d s)`. -/
theorem ketVec_psiPlusD {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (d : ℕ) (c : Fin d → H) (s : ℝ) :
    ketVec c (psiPlusD d s) =
      ((Real.sqrt (1 / ((d : ℝ) * (1 + ((d : ℝ) - 1) * s))) : ℝ) : ℂ) • ∑ j : Fin d, c j := by
  rw [ketVec_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [psiPlusD_apply]

/-- For any `2 ≤ d` and any normalized spanning family `c : Fin d → H` with equal real
off-diagonal inner products `⟪c i, c j⟫_ℂ = s` (`i ≠ j`) in the range `1 / (1 - d) < s ≤ 0`, the
state `psiPlusD d s` is a maximal superposition state (for both pure and mixed target states), with
minimum Gram eigenvalue `1 + (d - 1) * s`. -/
theorem proposition3_d_dim_maximal_state {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (c : Fin d → H) (hc : ∀ i, ‖c i‖ = 1) (hc_span : Submodule.span ℂ (Set.range c) = ⊤)
    {s : ℝ} (hs_gt : 1 / (1 - (d : ℝ)) < s) (hs_le : s ≤ 0)
    (hs_inner : ∀ i j : Fin d, i ≠ j → ⟪c i, c j⟫_ℂ = (s : ℂ)) :
    (isHermitian_superpositionGramMatrix c).minEigenvalue = 1 + ((d : ℝ) - 1) * s ∧
      superpositionGramMatrix c *ᵥ psiPlusD d s =
        ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • psiPlusD d s ∧
      (∀ i : Fin d,
        majorizationVec (superpositionGramMatrix c) (psiPlusD d s) i = 1 / (d : ℂ)) ∧
      IsUniformProtocolMaximal c (psiPlusD d s) ∧
      IsMaximalSuperpositionState c (psiPlusD d s) ∧
      IsMixedMaximalSuperpositionState c (psiPlusD d s) := by
  have hu : ∀ i : Fin d, ‖(1 : ℂ)‖ = 1 := fun _ ↦ norm_one
  have hgram : superpositionGramMatrix c = equiangularPhaseGram (fun _ ↦ 1) s := by
    ext i j
    rw [superpositionGramMatrix_apply, equiangularPhaseGram_apply]
    split_ifs with hij
    · subst hij
      rw [inner_self_eq_norm_sq_to_K, hc i]
      simp
    · rw [hs_inner i j hij, star_one, mul_one, mul_one]
  have hmin : (isHermitian_superpositionGramMatrix c).minEigenvalue = 1 + ((d : ℝ) - 1) * s := by
    rw [(isHermitian_superpositionGramMatrix c).minEigenvalue_congr hgram
      (equiangularPhaseGram_isHermitian _ s)]
    exact equiangularPhaseGram_minEigenvalue hu hs_le
  obtain ⟨heig, hmaj, humax, hpmax, hmmax⟩ :=
    equiangular_phase_maximal_state hd c hc hc_span hu hs_gt hs_le hgram
  exact ⟨hmin, heig, hmaj, humax, hpmax, hmmax⟩

/-- Exact $l_1$-norm of superposition `(d - 1) / (1 + (d - 1) * s)` attained by `psiPlusD d s`
for equal real off-diagonal inner products `s ∈ (1 / (1 - d), 0]`. -/
theorem l1Superposition_psiPlusD {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (c : Fin d → H) (hc : ∀ i, ‖c i‖ = 1) (hc_li : LinearIndependent ℂ c)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤)
    {s : ℝ} (hs_gt : 1 / (1 - (d : ℝ)) < s) (hs_le : s ≤ 0)
    (hs_inner : ∀ i j : Fin d, i ≠ j → ⟪c i, c j⟫_ℂ = (s : ℂ)) :
    l1Superposition c hc_li hc_span
        (InnerProductSpace.rankOne ℂ (ketVec c (psiPlusD d s)) (ketVec c (psiPlusD d s)) :
          H →ₗ[ℂ] H) =
      ((d : ℝ) - 1) / (1 + ((d : ℝ) - 1) * s) := by
  obtain ⟨hmin, heig, hmaj, _⟩ :=
    proposition3_d_dim_maximal_state hd c hc hc_span hs_gt hs_le hs_inner
  rw [l1Superposition_rankOne_eq_of_prop1 c hc_li hc_span heig hmaj, hmin]

/-- Exact Umegaki relative entropy of superposition `Real.log (d / (1 + (d - 1) * s))` attained
by `psiPlusD d s` for equal real off-diagonal inner products `s ∈ (1 / (1 - d), 0]`. -/
theorem relativeEntropyOfSuperposition_psiPlusD {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (c : Fin d → H) (hc : ∀ i, ‖c i‖ = 1) (hc_li : LinearIndependent ℂ c)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤)
    {s : ℝ} (hs_gt : 1 / (1 - (d : ℝ)) < s) (hs_le : s ≤ 0)
    (hs_inner : ∀ i j : Fin d, i ≠ j → ⟪c i, c j⟫_ℂ = (s : ℂ)) :
    relativeEntropyOfSuperposition c
        (InnerProductSpace.rankOne ℂ (ketVec c (psiPlusD d s)) (ketVec c (psiPlusD d s)) :
          H →ₗ[ℂ] H) =
      (Real.log ((d : ℝ) / (1 + ((d : ℝ) - 1) * s)) : EReal) := by
  obtain ⟨hmin, heig, hmaj, _⟩ :=
    proposition3_d_dim_maximal_state hd c hc hc_span hs_gt hs_le hs_inner
  rw [relativeEntropyOfSuperposition_rankOne_eq_of_prop1 c hc hc_li hc_span heig hmaj, hmin]

/-- Constant-trace overlap `Tr(|Ψ_d^+⟩⟨Ψ_d^+| σ) = (1 + (d - 1) * s) / d` with every
superposition-free state `σ` for equal real off-diagonal inner products `s ∈ (1 / (1 - d), 0]`. -/
theorem constant_trace_psiPlusD {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (c : Fin d → H) (hc : ∀ i, ‖c i‖ = 1) (hc_li : LinearIndependent ℂ c)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤)
    {s : ℝ} (hs_gt : 1 / (1 - (d : ℝ)) < s) (hs_le : s ≤ 0)
    (hs_inner : ∀ i j : Fin d, i ≠ j → ⟪c i, c j⟫_ℂ = (s : ℂ))
    {σ : H →ₗ[ℂ] H} (hσ : IsFreeSuperpositionState c σ) :
    LinearMap.trace ℂ H
        ((InnerProductSpace.rankOne ℂ (ketVec c (psiPlusD d s)) (ketVec c (psiPlusD d s)) :
          H →ₗ[ℂ] H) * σ) =
      (((1 + ((d : ℝ) - 1) * s) / (d : ℝ) : ℝ) : ℂ) := by
  obtain ⟨hmin, heig, hmaj, _⟩ :=
    proposition3_d_dim_maximal_state hd c hc hc_span hs_gt hs_le hs_inner
  rw [constant_trace_free_of_prop1 hc_li heig hmaj hσ, hmin]

/-- Non-vacuity realization: for every dimension `2 ≤ d` and every real overlap
`s ∈ (1 / (1 - d), 0]`, there exists a normalized linearly independent spanning family
`c : Fin d → EuclideanSpace ℂ (Fin d)` with `⟪c i, c j⟫_ℂ = s` for all `i ≠ j`. -/
theorem exists_proposition3_basis {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : 1 / (1 - (d : ℝ)) < s) (hs_le : s ≤ 0) :
    ∃ c : Fin d → EuclideanSpace ℂ (Fin d),
      (∀ i, ‖c i‖ = 1) ∧ LinearIndependent ℂ c ∧
        Submodule.span ℂ (Set.range c) = ⊤ ∧
        (∀ i j : Fin d, i ≠ j → ⟪c i, c j⟫_ℂ = (s : ℂ)) := by
  have hu : ∀ i : Fin d, ‖(1 : ℂ)‖ = 1 := fun _ ↦ norm_one
  have hpd := equiangularPhaseGram_posDef hd hu hs_gt hs_le
  have hdiag : ∀ i : Fin d, equiangularPhaseGram (fun _ ↦ 1) s i i = 1 := fun i ↦ by simp
  obtain ⟨c, hc_norm, hc_li, hc_span, hgram⟩ := exists_basis_of_posDef_diag_eq_one hpd hdiag
  refine ⟨c, hc_norm, hc_li, hc_span, fun i j hij ↦ ?_⟩
  rw [← superpositionGramMatrix_apply, hgram, equiangularPhaseGram_apply]
  simp [hij]

end Proposition3

end Papers.arxiv_2111_05690
