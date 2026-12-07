/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Centner, "Optimal Polynomial
   Approximants in $L^p$", arXiv:2112.14002v3, https://arxiv.org/abs/2112.14002. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2112_14002.Defs

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Optimal Polynomial Approximants in $L^2$

This module formalizes Section 3 and Example 4.4 of Raymond Centner's paper
*Optimal Polynomial Approximants in $L^p$* (`arXiv:2112.14002v3`) under standard Lean axioms:

- **Proposition 3.1** (`polyMulLp_opaTwo_eq_starProjection`, `opaTwo_add`, `opaTwo_smul`,
  `opaTwo_linear_comb`): identification of $q_{n,2}[f, g] f$ with the orthogonal projection of
  $g$ onto $f\mathcal{P}_n$, and linearity in $g$.
- **Proposition 3.2** (`eq_opaTwo_iff_inner_eq_zero`): orthogonality characterization of
  $q_{n,2}[f, g]$.
- **Theorem 3.3** (`opaGramMatrix`, `opaRhsVec`, `opaTwo_gram_mulVec`,
  `opaGramMatrix_det_ne_zero`): Gram linear system for the coefficients of $q_{n,2}[f, g]$
  and nonsingularity of the Gram matrix.
- **Example 3.4** (`example_opaTwo_one_sub_X`): explicit degree-$1$ OPA for $f(z) = 1 - z$,
  $g = 1$.
- **Theorem 3.5** (`norm_inner_shift_lt_norm_sq`, `opaTwo_one_zeroFree_closedBall_iff`):
  criterion for $q_{1,2}[f, g]$ to be zero-free in $\overline{\mathbb{D}}$.
- **Example 3.6** (`example_zero_in_closedBall_norm_inner_fg`,
  `example_zero_in_closedBall_norm_inner_Xfg`, `example_zero_in_closedBall`): example of a
  degree-$1$ $L^2$-OPA vanishing in $\overline{\mathbb{D}}$.
- **Example 4.4** (`example_opaTwo_weighted_eq`, `example_opaTwo_weighted_zero_in_ball`):
  weighted $L^2$-OPA $q_{1,2}[fg, g]$ for $f(z) = 2z + 1$, $g(z) = 1 - z$, vanishing at
  $-1/6 \in \mathbb{D}$.

## Inner product convention

In Mathlib, `inner ℂ x y` on `LpCircle 2` is conjugate-linear in the first argument and
linear in the second, whereas the paper writes $\langle u, v \rangle = \frac{1}{2\pi}\int u
\overline{v}$ (linear in the first argument, conjugate-linear in the second). Thus
$\langle u, v \rangle_{\mathrm{paper}} = \mathrm{inner}\ \mathbb{C}\ v\ u$.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate Polynomial

namespace Papers.arxiv_2112_14002

/-- Strict inequality $1 < 2$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem one_lt_two_ennreal : (1 : ℝ≥0∞) < 2 := by
  norm_num

/-- The $n$-th optimal polynomial approximant $q_{n,2}[f, g]$ in $L^2(\mathbb{T})$. -/
noncomputable abbrev opaTwo (n : ℕ) (f g : LpCircle 2) (hf : f ≠ 0) : ℂ[X] :=
  opa 2 one_lt_two_ennreal ENNReal.ofNat_ne_top n f g hf

/-- Definitional unfolding lemma for `opaTwo`. -/
theorem opaTwo_def (n : ℕ) (f g : LpCircle 2) (hf : f ≠ 0) :
    opaTwo n f g hf = opa 2 one_lt_two_ennreal ENNReal.ofNat_ne_top n f g hf := rfl

/-- Finite-dimensionality gives an orthogonal projection onto $f\mathcal{P}_n \subseteq L^2$. -/
instance instHasOrthogonalProjectionPolyMulSubspace (n : ℕ) (f : LpCircle 2) :
    (polyMulSubspace 2 n f).HasOrthogonalProjection := by
  have : FiniteDimensional ℂ (polyMulSubspace 2 n f) :=
    finiteDimensional_polyMulSubspace 2 n f
  have : CompleteSpace (polyMulSubspace 2 n f) :=
    FiniteDimensional.completeSpace ℂ (polyMulSubspace 2 n f)
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace (polyMulSubspace 2 n f)

/-! ### Proposition 3.1: Orthogonal Projection and Linearity -/

/-- The product $q_{n,2}[f, g] \cdot f$ equals the orthogonal projection of $g$ onto
$f\mathcal{P}_n$ in $L^2(\mathbb{T})$. -/
theorem polyMulLp_opaTwo_eq_starProjection (n : ℕ) (f g : LpCircle 2) (hf : f ≠ 0) :
    polyMulLp 2 f (opaTwo n f g hf) = (polyMulSubspace 2 n f).starProjection g := by
  rw [opaTwo, polyMulLp_opa_eq_chebyshevProj, Submodule.chebyshevProj_eq_starProjection]

/-- Additivity of $q_{n,2}[f, g]$ in the second function $g \in L^2(\mathbb{T})$. -/
theorem opaTwo_add (n : ℕ) (f g h : LpCircle 2) (hf : f ≠ 0) :
    opaTwo n f (g + h) hf = opaTwo n f g hf + opaTwo n f h hf := by
  apply polyMulLp_injective hf
  rw [map_add, polyMulLp_opaTwo_eq_starProjection, polyMulLp_opaTwo_eq_starProjection,
    polyMulLp_opaTwo_eq_starProjection, map_add]

/-- Homogeneity of $q_{n,2}[f, g]$ in the second function $g \in L^2(\mathbb{T})$. -/
theorem opaTwo_smul (n : ℕ) (f g : LpCircle 2) (hf : f ≠ 0) (α : ℂ) :
    opaTwo n f (α • g) hf = α • opaTwo n f g hf := by
  apply polyMulLp_injective hf
  rw [map_smul, polyMulLp_opaTwo_eq_starProjection, polyMulLp_opaTwo_eq_starProjection,
    map_smul]

/-- Linearity of $q_{n,2}[f, \cdot]$ on $L^2(\mathbb{T})$:
$q_{n,2}[f, \alpha g + \beta h] = \alpha q_{n,2}[f, g] + \beta q_{n,2}[f, h]$. -/
theorem opaTwo_linear_comb (n : ℕ) (f g h : LpCircle 2) (hf : f ≠ 0) (α β : ℂ) :
    opaTwo n f (α • g + β • h) hf = α • opaTwo n f g hf + β • opaTwo n f h hf := by
  rw [opaTwo_add, opaTwo_smul, opaTwo_smul]

/-! ### Proposition 3.2: Orthogonality Characterization -/

private lemma poly_eq_sum_range_of_mem_polySubspace {n : ℕ} {q : ℂ[X]} (hq : q ∈ polySubspace n) :
    q = ∑ k ∈ Finset.range (n + 1), Polynomial.C (q.coeff k) * Polynomial.X ^ k := by
  have hlt : q.natDegree < n + 1 := Nat.lt_succ_of_le (mem_polySubspace_iff_natDegree.mp hq)
  simpa only [Polynomial.C_mul_X_pow_eq_monomial] using (Polynomial.as_sum_range' q (n + 1) hlt)

private lemma polyMulLp_eq_sum_range_of_mem {n : ℕ} (f : LpCircle 2) {q : ℂ[X]}
    (hq : q ∈ polySubspace n) :
    polyMulLp 2 f q =
      ∑ k ∈ Finset.range (n + 1), q.coeff k • polyMulLp 2 f (Polynomial.X ^ k) := by
  conv_lhs => rw [poly_eq_sum_range_of_mem_polySubspace hq]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Polynomial.smul_eq_C_mul, map_smul]

private lemma polyMulLp_eq_sum_fin_of_mem {n : ℕ} (f : LpCircle 2) {q : ℂ[X]}
    (hq : q ∈ polySubspace n) :
    polyMulLp 2 f q =
      ∑ j : Fin (n + 1), q.coeff (j : ℕ) • polyMulLp 2 f (Polynomial.X ^ (j : ℕ)) := by
  rw [polyMulLp_eq_sum_range_of_mem f hq, ← Fin.sum_univ_eq_sum_range]

/-- Orthogonality characterization of $q_{n,2}[f, g]$: a polynomial $Q \in \mathcal{P}_n$
equals $q_{n,2}[f, g]$ if and only if $Qf - g$ is orthogonal to $z^k f$ for all $0 \le k \le n$. -/
theorem eq_opaTwo_iff_inner_eq_zero (n : ℕ) (f g : LpCircle 2) (hf : f ≠ 0) {Q : ℂ[X]}
    (hQ : Q ∈ polySubspace n) :
    (∀ k ≤ n, inner ℂ (polyMulLp 2 f (Polynomial.X ^ k)) (polyMulLp 2 f Q - g) = 0) ↔
      Q = opaTwo n f g hf := by
  have hmem : polyMulLp 2 f Q ∈ polyMulSubspace 2 n f :=
    mem_polyMulSubspace_iff.mpr ⟨Q, hQ, rfl⟩
  have hproj_iff :
      Q = opaTwo n f g hf ↔
        polyMulLp 2 f Q = (polyMulSubspace 2 n f).starProjection g := by
    rw [← polyMulLp_opaTwo_eq_starProjection n f g hf]
    exact ⟨fun h ↦ by rw [h], fun h ↦ polyMulLp_injective hf h⟩
  rw [hproj_iff]
  constructor
  · intro horth
    have hsub : g - polyMulLp 2 f Q ∈ (polyMulSubspace 2 n f)ᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro u hu
      obtain ⟨q, hq, rfl⟩ := mem_polyMulSubspace_iff.mp hu
      rw [polyMulLp_eq_sum_range_of_mem f hq, sum_inner]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [inner_smul_left, show g - polyMulLp 2 f Q = -(polyMulLp 2 f Q - g) by abel,
        inner_neg_right, horth k hk_le, neg_zero, mul_zero]
    have h1 := Submodule.starProjection_eq_self_iff.mpr hmem
    have h2 : (polyMulSubspace 2 n f).starProjection (g - polyMulLp 2 f Q) = 0 := by
      have hker : g - polyMulLp 2 f Q ∈ (polyMulSubspace 2 n f).starProjection.ker := by
        rwa [Submodule.ker_starProjection]
      exact hker
    rw [map_sub, h1, sub_eq_zero] at h2
    exact h2.symm
  · intro heq k hk
    have hu : polyMulLp 2 f (Polynomial.X ^ k) ∈ polyMulSubspace 2 n f :=
      mem_polyMulSubspace_iff.mpr ⟨Polynomial.X ^ k, X_pow_mem_polySubspace hk, rfl⟩
    have hsub : g - (polyMulSubspace 2 n f).starProjection g ∈ (polyMulSubspace 2 n f)ᗮ :=
      Submodule.sub_starProjection_mem_orthogonal g
    have h0 : inner ℂ (polyMulLp 2 f (Polynomial.X ^ k))
        (g - (polyMulSubspace 2 n f).starProjection g) = 0 :=
      Submodule.inner_right_of_mem_orthogonal hu hsub
    rw [heq, show (polyMulSubspace 2 n f).starProjection g - g =
      -(g - (polyMulSubspace 2 n f).starProjection g) by abel, inner_neg_right, h0, neg_zero]

/-! ### Theorem 3.3: Gram Matrix Linear System for the Coefficients -/

/-- The $(n+1) \times (n+1)$ Gram matrix with $(k, j)$-entry
$\langle z^j f, z^k f \rangle_{\mathrm{paper}} = \mathrm{inner}\ \mathbb{C}\ (z^k f)\ (z^j f)$. -/
noncomputable def opaGramMatrix (n : ℕ) (f : LpCircle 2) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun k j ↦
    inner ℂ (polyMulLp 2 f (Polynomial.X ^ (k : ℕ))) (polyMulLp 2 f (Polynomial.X ^ (j : ℕ)))

/-- Entrywise formula for `opaGramMatrix`. -/
@[simp]
theorem opaGramMatrix_apply (n : ℕ) (f : LpCircle 2) (k j : Fin (n + 1)) :
    opaGramMatrix n f k j =
      inner ℂ (polyMulLp 2 f (Polynomial.X ^ (k : ℕ)))
        (polyMulLp 2 f (Polynomial.X ^ (j : ℕ))) := by
  simp only [opaGramMatrix, Matrix.of_apply]

/-- The right-hand side vector $y_k = \langle g, z^k f \rangle_{\mathrm{paper}}
= \mathrm{inner}\ \mathbb{C}\ (z^k f)\ g$ of the Gram linear system. -/
noncomputable def opaRhsVec (n : ℕ) (f g : LpCircle 2) : Fin (n + 1) → ℂ :=
  fun k ↦ inner ℂ (polyMulLp 2 f (Polynomial.X ^ (k : ℕ))) g

/-- Entrywise formula for `opaRhsVec`. -/
@[simp]
theorem opaRhsVec_apply (n : ℕ) (f g : LpCircle 2) (k : Fin (n + 1)) :
    opaRhsVec n f g k = inner ℂ (polyMulLp 2 f (Polynomial.X ^ (k : ℕ))) g := by
  simp only [opaRhsVec]

/-- The coefficient vector of $q_{n,2}[f, g]$ satisfies the Gram linear system $Ba = y$. -/
theorem opaTwo_gram_mulVec (n : ℕ) (f g : LpCircle 2) (hf : f ≠ 0) :
    (opaGramMatrix n f).mulVec (fun j : Fin (n + 1) ↦ (opaTwo n f g hf).coeff j) =
      opaRhsVec n f g := by
  ext k
  have hQ : opaTwo n f g hf ∈ polySubspace n :=
    opa_mem_polySubspace one_lt_two_ennreal ENNReal.ofNat_ne_top n f g hf
  have horth := (eq_opaTwo_iff_inner_eq_zero n f g hf hQ).mpr rfl k (Nat.lt_succ_iff.mp k.isLt)
  rw [inner_sub_right, sub_eq_zero] at horth
  rw [Matrix.mulVec, dotProduct, opaRhsVec_apply, ← horth, polyMulLp_eq_sum_fin_of_mem f hQ,
    inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [opaGramMatrix_apply, inner_smul_right, mul_comm]

/-- A polynomial $Q \in \mathcal{P}_n$ whose coefficient vector solves the Gram system $Ba = y$
is equal to $q_{n,2}[f, g]$. -/
theorem eq_opaTwo_of_gram_mulVec (n : ℕ) (f g : LpCircle 2) (hf : f ≠ 0) {Q : ℂ[X]}
    (hQ : Q ∈ polySubspace n)
    (hsys : (opaGramMatrix n f).mulVec (fun j : Fin (n + 1) ↦ Q.coeff j) = opaRhsVec n f g) :
    Q = opaTwo n f g hf := by
  rw [← eq_opaTwo_iff_inner_eq_zero n f g hf hQ]
  intro k hk
  have hk' : k < n + 1 := Nat.lt_succ_of_le hk
  have hrow := congr_fun hsys ⟨k, hk'⟩
  rw [inner_sub_right, sub_eq_zero, polyMulLp_eq_sum_fin_of_mem f hQ, inner_sum]
  simpa [Matrix.mulVec, dotProduct, mul_comm, inner_smul_right] using hrow

/-- The Gram matrix `opaGramMatrix n f` is nonsingular whenever $f \neq 0$ in $L^2(\mathbb{T})$. -/
theorem opaGramMatrix_det_ne_zero (n : ℕ) (f : LpCircle 2) (hf : f ≠ 0) :
    (opaGramMatrix n f).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let q : ℂ[X] := ∑ j : Fin (n + 1), Polynomial.C (v j) * Polynomial.X ^ (j : ℕ)
  have hq_mul :
      polyMulLp 2 f q = ∑ j : Fin (n + 1), v j • polyMulLp 2 f (Polynomial.X ^ (j : ℕ)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Polynomial.smul_eq_C_mul, map_smul]
  have hinner : inner ℂ (polyMulLp 2 f q) (polyMulLp 2 f q) = 0 := by
    rw [hq_mul, sum_inner]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [inner_smul_left, inner_sum]
    have hrow :
        ∑ j : Fin (n + 1),
          inner ℂ (polyMulLp 2 f (Polynomial.X ^ (k : ℕ)))
            (v j • polyMulLp 2 f (Polynomial.X ^ (j : ℕ))) = 0 := by
      have h0 := congr_fun hv_zero k
      simpa [Matrix.mulVec, dotProduct, inner_smul_right, mul_comm] using h0
    rw [hrow, mul_zero]
  have hq0 : q = 0 := polyMulLp_injective hf (by simpa using inner_self_eq_zero.mp hinner)
  apply hv_ne
  ext k
  have hcoeff : q.coeff (k : ℕ) = 0 := by rw [hq0, Polynomial.coeff_zero]
  have hcalc : q.coeff (k : ℕ) = v k := by
    change Polynomial.lcoeff ℂ (k : ℕ) q = v k
    rw [map_sum]
    rw [Finset.sum_eq_single k]
    · simp [Polynomial.lcoeff_apply]
    · intro j _ hjk
      have hne : (k : ℕ) ≠ (j : ℕ) := fun h ↦ hjk (Fin.ext h.symm)
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, hne]
    · intro hk_not
      exact absurd (Finset.mem_univ k) hk_not
  exact hcalc.symm.trans hcoeff

/-! ### Polynomial Inner Product Formula -/

/-- Multiplying the embedded polynomial `polyToLp 2 p` by `q` gives `polyToLp 2 (q * p)`. -/
theorem polyToLp_mul (p q : ℂ[X]) :
    polyMulLp 2 (polyToLp 2 p) q = polyToLp 2 (q * p) := by
  apply Lp.ext
  filter_upwards [polyMulLp_ae_eq 2 (polyToLp 2 p) q, polyToLp_ae_eq 2 p,
    polyToLp_ae_eq 2 (q * p)] with θ h1 h2 h3
  rw [h1, h2, h3, Polynomial.eval_mul]

/-- A nonzero complex polynomial has a nonzero image under `polyToLp 2`. -/
theorem polyToLp_ne_zero_of_ne_zero {q : ℂ[X]} (hq : q ≠ 0) : polyToLp 2 q ≠ 0 := by
  have h1 : constOneLp 2 ≠ 0 := by
    intro h0
    have hn := norm_constOneLp 2
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  intro hzero
  rw [← polyMulLp_constOneLp 2 q] at hzero
  exact hq (polyMulLp_injective h1 (by simpa using hzero))

private lemma inner_polyToLp_X_pow (k j : ℕ) :
    inner ℂ (polyToLp 2 (Polynomial.X ^ k)) (polyToLp 2 (Polynomial.X ^ j)) =
      if k = j then 1 else 0 := by
  have hT : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have horth := orthonormal_iff_ite.mp (@orthonormal_fourier 1 hT) (k : ℤ) (j : ℤ)
  have h1 : inner ℂ (polyToLp 2 (Polynomial.X ^ k)) (polyToLp 2 (Polynomial.X ^ j)) =
      ∫ θ, inner ℂ (fourier (T := 1) (k : ℤ) θ) (fourier (T := 1) (j : ℤ) θ) ∂circleMeasure := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [polyToLp_ae_eq 2 (Polynomial.X ^ k), polyToLp_ae_eq 2 (Polynomial.X ^ j)]
      with θ hk hj
    rw [hk, hj, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_X]
    exact congrArg₂ (inner ℂ) (PolydiscHardyCore.circleChar_pow k θ)
      (PolydiscHardyCore.circleChar_pow j θ)
  have h2 : inner ℂ (@fourierLp 1 hT 2 _ (k : ℤ)) (@fourierLp 1 hT 2 _ (j : ℤ)) =
      ∫ θ, inner ℂ (fourier (T := 1) (k : ℤ) θ) (fourier (T := 1) (j : ℤ) θ)
        ∂(@AddCircle.haarAddCircle 1 hT) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [@coeFn_fourierLp 1 hT 2 _ (k : ℤ), @coeFn_fourierLp 1 hT 2 _ (j : ℤ)]
      with θ hk hj
    rw [hk, hj]
  have hmeas : circleMeasure = @AddCircle.haarAddCircle 1 hT :=
    PolydiscHardyCore.unitCircleMeasure_def
  rw [h1, hmeas, ← h2, horth]
  simp

/-- In $L^2(\mathbb{T})$, the inner product of two polynomials equals the $\ell^2$ inner product
of their coefficient sequences. -/
theorem inner_polyToLp_eq_sum_coeff (p q : ℂ[X]) :
    inner ℂ (polyToLp 2 p) (polyToLp 2 q) =
      ∑ k ∈ Finset.range (max p.natDegree q.natDegree + 1), star (p.coeff k) * q.coeff k := by
  set N := max p.natDegree q.natDegree
  have hp : p ∈ polySubspace N := mem_polySubspace_iff_natDegree.mpr (le_max_left _ _)
  have hq : q ∈ polySubspace N := mem_polySubspace_iff_natDegree.mpr (le_max_right _ _)
  have hp_lp :
      polyToLp 2 p = ∑ k ∈ Finset.range (N + 1), p.coeff k • polyToLp 2 (Polynomial.X ^ k) := by
    conv_lhs => rw [poly_eq_sum_range_of_mem_polySubspace hp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Polynomial.smul_eq_C_mul, map_smul]
  have hq_lp :
      polyToLp 2 q = ∑ j ∈ Finset.range (N + 1), q.coeff j • polyToLp 2 (Polynomial.X ^ j) := by
    conv_lhs => rw [poly_eq_sum_range_of_mem_polySubspace hq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Polynomial.smul_eq_C_mul, map_smul]
  rw [hp_lp, hq_lp, sum_inner]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [inner_smul_left, inner_sum]
  have hsum :
      ∑ j ∈ Finset.range (N + 1),
        inner ℂ (polyToLp 2 (Polynomial.X ^ k)) (q.coeff j • polyToLp 2 (Polynomial.X ^ j)) =
      q.coeff k := by
    rw [Finset.sum_eq_single k]
    · rw [inner_smul_right, inner_polyToLp_X_pow]
      simp
    · intro j _ hjk
      rw [inner_smul_right, inner_polyToLp_X_pow]
      simp [Ne.symm hjk]
    · intro hk_not
      exact absurd hk hk_not
  rw [hsum, ← Complex.star_def]

/-! ### Example 3.4: Degree-$1$ OPA for $f(z) = 1 - z$, $g(z) = 1$ -/

private lemma inner_polyToLp_eq_sum_of_natDegree_le {p q : ℂ[X]} {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) :
    inner ℂ (polyToLp 2 p) (polyToLp 2 q) =
      ∑ k ∈ Finset.range (N + 1), star (p.coeff k) * q.coeff k := by
  rw [inner_polyToLp_eq_sum_coeff]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (max_le hp hq))) ?_
  intro k _ hk_not
  have hgt : max p.natDegree q.natDegree < k := by
    rw [Finset.mem_range] at hk_not
    omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_left _ _) hgt),
    star_zero, zero_mul]

/-- For $f(z) = 1 - z$, the degree-$1$ $L^2$-OPA to $1/f$ is $q_{1,2}[f, 1](z) =
\frac{1}{3} z + \frac{2}{3}$. -/
theorem example_opaTwo_one_sub_X
    (hf : polyToLp 2 (1 - Polynomial.X) ≠ 0) :
    opaTwo 1 (polyToLp 2 (1 - Polynomial.X)) (constOneLp 2) hf =
      Polynomial.C (1 / 3 : ℂ) * Polynomial.X + Polynomial.C (2 / 3 : ℂ) := by
  let f_p : ℂ[X] := 1 - Polynomial.X
  let Q : ℂ[X] := Polynomial.C (1 / 3 : ℂ) * Polynomial.X + Polynomial.C (2 / 3 : ℂ)
  have hQ_mem : Q ∈ polySubspace 1 := by
    rw [mem_polySubspace_iff_natDegree]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)) (by simp))
  symm
  refine eq_opaTwo_of_gram_mulVec 1 (polyToLp 2 f_p) (constOneLp 2) hf hQ_mem ?_
  have hf_deg : f_p.natDegree ≤ 2 :=
    le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (by simp))
  have hXf_deg : (Polynomial.X * f_p).natDegree ≤ 2 := by
    have h1 : f_p.natDegree ≤ 1 :=
      le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (by simp))
    refine le_trans Polynomial.natDegree_mul_le ?_
    simp only [Polynomial.natDegree_X]
    omega
  have h1_deg : (1 : ℂ[X]).natDegree ≤ 2 := by simp
  have h00 : opaGramMatrix 1 (polyToLp 2 f_p) 0 0 = 2 := by
    simp only [opaGramMatrix_apply, Fin.val_zero, pow_zero, polyMulLp_one]
    rw [inner_polyToLp_eq_sum_of_natDegree_le hf_deg hf_deg]
    simp [Finset.sum_range_succ, f_p, Polynomial.coeff_one, Polynomial.coeff_X]
    norm_num
  have h01 : opaGramMatrix 1 (polyToLp 2 f_p) 0 1 = -1 := by
    simp only [opaGramMatrix_apply, Fin.val_zero, Fin.val_one, pow_zero, pow_one, polyMulLp_one,
      polyToLp_mul]
    rw [inner_polyToLp_eq_sum_of_natDegree_le hf_deg hXf_deg]
    simp [Finset.sum_range_succ, f_p, mul_sub, Polynomial.coeff_one, Polynomial.coeff_X]
  have h10 : opaGramMatrix 1 (polyToLp 2 f_p) 1 0 = -1 := by
    simp only [opaGramMatrix_apply, Fin.val_zero, Fin.val_one, pow_zero, pow_one, polyMulLp_one,
      polyToLp_mul]
    rw [inner_polyToLp_eq_sum_of_natDegree_le hXf_deg hf_deg]
    simp [f_p, mul_sub, Polynomial.coeff_one, Polynomial.coeff_X]
  have h11 : opaGramMatrix 1 (polyToLp 2 f_p) 1 1 = 2 := by
    simp only [opaGramMatrix_apply, Fin.val_one, pow_one, polyToLp_mul]
    rw [inner_polyToLp_eq_sum_of_natDegree_le hXf_deg hXf_deg]
    simp [Finset.sum_range_succ, f_p, mul_sub, Polynomial.coeff_X]
    norm_num
  have hy0 : opaRhsVec 1 (polyToLp 2 f_p) (constOneLp 2) 0 = 1 := by
    simp only [opaRhsVec_apply, Fin.val_zero, pow_zero, polyMulLp_one, constOneLp_def]
    rw [inner_polyToLp_eq_sum_of_natDegree_le hf_deg h1_deg]
    simp [f_p, Polynomial.coeff_one, Polynomial.coeff_X]
  have hy1 : opaRhsVec 1 (polyToLp 2 f_p) (constOneLp 2) 1 = 0 := by
    simp only [opaRhsVec_apply, Fin.val_one, pow_one, polyToLp_mul, constOneLp_def]
    rw [inner_polyToLp_eq_sum_of_natDegree_le hXf_deg h1_deg]
    simp [f_p, mul_sub, Polynomial.coeff_one, Polynomial.coeff_X]
  have hQ0 : Q.coeff 0 = 2 / 3 := by simp [Q]
  have hQ1 : Q.coeff 1 = 1 / 3 := by simp [Q]
  ext k
  fin_cases k
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change opaGramMatrix 1 (polyToLp 2 f_p) 0 0 * Q.coeff 0 +
        opaGramMatrix 1 (polyToLp 2 f_p) 0 1 * Q.coeff 1 =
      opaRhsVec 1 (polyToLp 2 f_p) (constOneLp 2) 0
    rw [h00, h01, hy0, hQ0, hQ1]
    norm_num
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change opaGramMatrix 1 (polyToLp 2 f_p) 1 0 * Q.coeff 0 +
        opaGramMatrix 1 (polyToLp 2 f_p) 1 1 * Q.coeff 1 =
      opaRhsVec 1 (polyToLp 2 f_p) (constOneLp 2) 1
    rw [h10, h11, hy1, hQ0, hQ1]
    norm_num

/-! ### Theorem 3.5: Zero-Free Criterion for $q_{1,2}[f, g]$ -/

/-- Strict Cauchy–Schwarz inequality for multiplication by $z$ on $L^2(\mathbb{T})$:
$|\langle f, zf \rangle| < \|f\|_2^2$ for every nonzero $f \in L^2(\mathbb{T})$. -/
theorem norm_inner_shift_lt_norm_sq {f : LpCircle 2} (hf : f ≠ 0) :
    ‖inner ℂ (polyMulLp 2 f Polynomial.X) f‖ < ‖f‖ ^ 2 := by
  set xf := polyMulLp 2 f Polynomial.X
  have hxf_norm : ‖xf‖ = ‖f‖ := by
    simpa only [pow_one] using norm_polyMulLp_X_pow 2 f 1
  have hle : ‖inner ℂ xf f‖ ≤ ‖f‖ ^ 2 := by
    calc ‖inner ℂ xf f‖ ≤ ‖xf‖ * ‖f‖ := norm_inner_le_norm xf f
      _ = ‖f‖ ^ 2 := by rw [hxf_norm, sq]
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hfn2 : (‖f‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 hf_pos.ne'
  have hfn2C : ((‖f‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfn2
  set c : ℂ := inner ℂ f xf / ((‖f‖ ^ 2 : ℝ) : ℂ)
  have hre : inner ℂ (xf - c • f) (xf - c • f) = 0 := by
    have hff : inner ℂ f f = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
      simp [inner_self_eq_norm_sq_to_K]
    have hxfxf : inner ℂ xf xf = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
      simp [inner_self_eq_norm_sq_to_K, hxf_norm]
    have hconj : inner ℂ f xf = star (inner ℂ xf f) := by
      rw [← inner_conj_symm, ← Complex.star_def]
    have hconj' : star (inner ℂ f xf) = inner ℂ xf f := by
      rw [hconj, star_star]
    have hprod : inner ℂ f xf * inner ℂ xf f = ((‖inner ℂ xf f‖ ^ 2 : ℝ) : ℂ) := by
      rw [hconj, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hnorm_c : star c * c * ((‖f‖ ^ 2 : ℝ) : ℂ) =
        ((‖inner ℂ xf f‖ ^ 2 : ℝ) : ℂ) / ((‖f‖ ^ 2 : ℝ) : ℂ) := by
      simp only [c, star_div₀, Complex.star_def, Complex.conj_ofReal]
      rw [div_mul_div_comm, ← Complex.star_def, hconj']
      have h1 : inner ℂ xf f * inner ℂ f xf = ((‖inner ℂ xf f‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, hprod]
      rw [h1]
      field_simp [hfn2C]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hxfxf, inner_smul_right,
      inner_smul_left, inner_smul_left, inner_smul_right, hff, ← Complex.star_def]
    have hterm1 : c * inner ℂ xf f = ((‖inner ℂ xf f‖ ^ 2 : ℝ) : ℂ) / ((‖f‖ ^ 2 : ℝ) : ℂ) := by
      simp only [c, div_mul_eq_mul_div, hprod]
    have hterm2 : star c * inner ℂ f xf =
        ((‖inner ℂ xf f‖ ^ 2 : ℝ) : ℂ) / ((‖f‖ ^ 2 : ℝ) : ℂ) := by
      simp only [c, star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div]
      rw [← Complex.star_def, hconj', mul_comm, hprod]
    have hterm3 : star c * (c * ((‖f‖ ^ 2 : ℝ) : ℂ)) =
        ((‖inner ℂ xf f‖ ^ 2 : ℝ) : ℂ) / ((‖f‖ ^ 2 : ℝ) : ℂ) := by
      rw [← mul_assoc, hnorm_c]
    rw [hterm1, hterm2, hterm3, heq]
    field_simp [hfn2C]
    push_cast
    ring
  have hxf_eq : xf = polyMulLp 2 f (Polynomial.C c) := by
    rw [polyMulLp_C]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hre)
  have hX_eq : Polynomial.X = Polynomial.C c := polyMulLp_injective hf hxf_eq
  have hdeg := congr_arg Polynomial.natDegree hX_eq
  simp at hdeg

private lemma mobius_norm_sq_sub (d : ℝ) (b y₀ y₁ : ℂ) :
    ‖(d : ℂ) * y₀ - b * y₁‖ ^ 2 - ‖(d : ℂ) * y₁ - star b * y₀‖ ^ 2 =
      (d ^ 2 - ‖b‖ ^ 2) * (‖y₀‖ ^ 2 - ‖y₁‖ ^ 2) := by
  have hC :
      (((‖(d : ℂ) * y₀ - b * y₁‖ ^ 2 - ‖(d : ℂ) * y₁ - star b * y₀‖ ^ 2 : ℝ) : ℂ)) =
        (((d ^ 2 - ‖b‖ ^ 2) * (‖y₀‖ ^ 2 - ‖y₁‖ ^ 2) : ℝ) : ℂ) := by
    have hsq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z := fun z ↦ by
      rw [Complex.star_def, Complex.mul_conj']
    push_cast
    rw [hsq, hsq, hsq, hsq, hsq]
    simp only [star_sub, star_mul', star_star]
    simp only [Complex.star_def, Complex.conj_ofReal]
    ring
  exact Complex.ofReal_injective hC

/-- Criterion for a degree-$1$ $L^2$-OPA to be zero-free in the closed unit disk:
$q_{1,2}[f, g]$ has no zeros in $\overline{\mathbb{D}}$ if and only if
$|\langle g, zf \rangle| < |\langle g, f \rangle|$. -/
theorem opaTwo_one_zeroFree_closedBall_iff (f g : LpCircle 2) (hf : f ≠ 0) :
    ZeroFreeOn (Metric.closedBall (0 : ℂ) 1) (opaTwo 1 f g hf) ↔
      ‖inner ℂ (polyMulLp 2 f Polynomial.X) g‖ < ‖inner ℂ f g‖ := by
  set Q := opaTwo 1 f g hf
  set a₀ := Q.coeff 0
  set a₁ := Q.coeff 1
  set xf := polyMulLp 2 f Polynomial.X
  set d : ℝ := ‖f‖ ^ 2
  set b : ℂ := inner ℂ f xf
  set y₀ : ℂ := inner ℂ f g
  set y₁ : ℂ := inner ℂ xf g
  have hQ_mem : Q ∈ polySubspace 1 :=
    opa_mem_polySubspace one_lt_two_ennreal ENNReal.ofNat_ne_top 1 f g hf
  have hQ_eval : ∀ z : ℂ, Q.eval z = a₀ + a₁ * z := by
    intro z
    conv_lhs => rw [poly_eq_sum_range_of_mem_polySubspace hQ_mem]
    simp [Finset.sum_range_succ, a₀, a₁]
  have hff : inner ℂ f f = (d : ℂ) := by
    simp [inner_self_eq_norm_sq_to_K, d]
  have hxfxf : inner ℂ xf xf = (d : ℂ) := by
    have hxf_norm : ‖xf‖ = ‖f‖ := by simpa only [pow_one] using norm_polyMulLp_X_pow 2 f 1
    simp [inner_self_eq_norm_sq_to_K, hxf_norm, d]
  have hconj_b : inner ℂ xf f = star b := by
    rw [← inner_conj_symm, ← Complex.star_def]
  have hb_lt : ‖b‖ < d := by
    have h1 := norm_inner_shift_lt_norm_sq hf
    rwa [show ‖inner ℂ xf f‖ = ‖b‖ by rw [hconj_b, norm_star]] at h1
  have hsys := opaTwo_gram_mulVec 1 f g hf
  have hrow0 : (d : ℂ) * a₀ + b * a₁ = y₀ := by
    have h0 := congr_fun hsys 0
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    simp only [opaGramMatrix_apply, opaRhsVec_apply, Fin.val_zero, Fin.val_one, pow_zero,
      pow_one, polyMulLp_one] at h0
    rw [hff] at h0
    exact h0
  have hrow1 : star b * a₀ + (d : ℂ) * a₁ = y₁ := by
    have h1 := congr_fun hsys 1
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
    simp only [opaGramMatrix_apply, opaRhsVec_apply, Fin.val_zero, Fin.val_one, pow_zero,
      pow_one, polyMulLp_one] at h1
    change inner ℂ xf f * a₀ + inner ℂ xf xf * a₁ = y₁ at h1
    rw [hconj_b, hxfxf] at h1
    exact h1
  have hΔ_pos : 0 < d ^ 2 - ‖b‖ ^ 2 := by
    have hsq : ‖b‖ ^ 2 < d ^ 2 := sq_lt_sq' (by linarith [norm_nonneg b]) hb_lt
    linarith
  have hΔ_eq : (d : ℂ) * (d : ℂ) - b * star b = ((d ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) := by
    have hb2 : b * star b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    rw [hb2]
    push_cast
    ring
  have hΔ_a0 : ((d ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) * a₀ = (d : ℂ) * y₀ - b * y₁ := by
    rw [← hΔ_eq, ← hrow0, ← hrow1]
    ring
  have hΔ_a1 : ((d ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) * a₁ = (d : ℂ) * y₁ - star b * y₀ := by
    rw [← hΔ_eq, ← hrow0, ← hrow1]
    ring
  by_cases ha1 : a₁ = 0
  · -- Case 1: $a_1 = 0$, so $Q$ is the constant polynomial $a_0$.
    have hy0_eq : y₀ = (d : ℂ) * a₀ := by rw [← hrow0, ha1, mul_zero, add_zero]
    have hy1_eq : y₁ = star b * a₀ := by rw [← hrow1, ha1, mul_zero, add_zero]
    have hzf : ZeroFreeOn (Metric.closedBall (0 : ℂ) 1) Q ↔ a₀ ≠ 0 := by
      rw [zeroFreeOn_iff]
      constructor
      · intro h
        have h0 := h 0 (mem_closedBall_self zero_le_one)
        simpa [hQ_eval, ha1] using h0
      · intro ha0 z _
        simpa [hQ_eval, ha1] using ha0
    rw [hzf]
    have hny0 : ‖y₀‖ = d * ‖a₀‖ := by
      rw [hy0_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hny1 : ‖y₁‖ = ‖b‖ * ‖a₀‖ := by
      rw [hy1_eq, norm_mul, norm_star]
    rw [hny0, hny1]
    constructor
    · intro ha0
      exact mul_lt_mul_of_pos_right hb_lt (norm_pos_iff.mpr ha0)
    · intro hlt ha0
      simp [ha0] at hlt
  · -- Case 2: $a_1 \neq 0$, so $Q$ has unique zero $z_0 = -a_0 / a_1$.
    have hzf : ZeroFreeOn (Metric.closedBall (0 : ℂ) 1) Q ↔ ‖a₁‖ < ‖a₀‖ := by
      rw [zeroFreeOn_iff]
      constructor
      · intro h
        by_contra hle
        push Not at hle
        set z₀ : ℂ := -a₀ / a₁
        have hz₀_mem : z₀ ∈ Metric.closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, norm_div, norm_neg]
          exact (div_le_one (norm_pos_iff.mpr ha1)).mpr hle
        have hz₀_root : Q.eval z₀ = 0 := by
          rw [hQ_eval]
          simp only [z₀]
          field_simp [ha1]
          ring
        exact h z₀ hz₀_mem hz₀_root
      · intro hlt z hz hev
        rw [hQ_eval] at hev
        have h1 : a₁ * z = -a₀ := eq_neg_of_add_eq_zero_right hev
        have h2 : ‖a₀‖ = ‖a₁‖ * ‖z‖ := by
          rw [← norm_neg, ← h1, norm_mul]
        have hz_le : ‖z‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hz
        have h3 : ‖a₁‖ * ‖z‖ ≤ ‖a₁‖ * 1 := mul_le_mul_of_nonneg_left hz_le (norm_nonneg _)
        linarith
    rw [hzf]
    have hscale : ‖a₁‖ < ‖a₀‖ ↔
        ‖(d : ℂ) * y₁ - star b * y₀‖ < ‖(d : ℂ) * y₀ - b * y₁‖ := by
      rw [← hΔ_a0, ← hΔ_a1, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hΔ_pos.le]
      exact (mul_lt_mul_iff_right₀ hΔ_pos).symm
    rw [hscale]
    have hsq_iff :
        ‖(d : ℂ) * y₁ - star b * y₀‖ < ‖(d : ℂ) * y₀ - b * y₁‖ ↔
          0 < ‖(d : ℂ) * y₀ - b * y₁‖ ^ 2 - ‖(d : ℂ) * y₁ - star b * y₀‖ ^ 2 := by
      constructor
      · intro h
        exact sub_pos.mpr (sq_lt_sq' (by linarith [norm_nonneg ((d : ℂ) * y₁ - star b * y₀)]) h)
      · intro h
        have hlt : ‖(d : ℂ) * y₁ - star b * y₀‖ ^ 2 < ‖(d : ℂ) * y₀ - b * y₁‖ ^ 2 := sub_pos.mp h
        nlinarith [norm_nonneg ((d : ℂ) * y₁ - star b * y₀),
          norm_nonneg ((d : ℂ) * y₀ - b * y₁)]
    rw [hsq_iff, mobius_norm_sq_sub, mul_pos_iff_of_pos_left hΔ_pos, sub_pos]
    constructor
    · intro h
      nlinarith [norm_nonneg y₀, norm_nonneg y₁]
    · intro h
      exact sq_lt_sq' (by linarith [norm_nonneg y₁]) h

/-! ### Example 3.6: Degree-$1$ $L^2$-OPA Vanishing in $\overline{\mathbb{D}}$ -/

/-- For $f(z) = z^2 + 1$ and $g(z) = 2z - 1$, $|\langle g, f \rangle| = 1$. -/
theorem example_zero_in_closedBall_norm_inner_fg :
    ‖inner ℂ (polyToLp 2 (Polynomial.X ^ 2 + 1))
      (polyToLp 2 (Polynomial.C 2 * Polynomial.X - 1))‖ = 1 := by
  let f_p : ℂ[X] := Polynomial.X ^ 2 + 1
  let g_p : ℂ[X] := Polynomial.C 2 * Polynomial.X - 1
  have hf_deg : f_p.natDegree ≤ 3 :=
    le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))
  have hg_deg : g_p.natDegree ≤ 3 :=
    le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)) (by simp))
  have hinner : inner ℂ (polyToLp 2 f_p) (polyToLp 2 g_p) = -1 := by
    rw [inner_polyToLp_eq_sum_of_natDegree_le hf_deg hg_deg]
    simp [Finset.sum_range_succ, f_p, g_p, Polynomial.coeff_one, Polynomial.coeff_X,
      Polynomial.coeff_X_pow]
  rw [hinner, norm_neg, norm_one]

/-- For $f(z) = z^2 + 1$ and $g(z) = 2z - 1$, $|\langle g, zf \rangle| = 2$. -/
theorem example_zero_in_closedBall_norm_inner_Xfg :
    ‖inner ℂ (polyMulLp 2 (polyToLp 2 (Polynomial.X ^ 2 + 1)) Polynomial.X)
      (polyToLp 2 (Polynomial.C 2 * Polynomial.X - 1))‖ = 2 := by
  let f_p : ℂ[X] := Polynomial.X ^ 2 + 1
  let g_p : ℂ[X] := Polynomial.C 2 * Polynomial.X - 1
  have hXf_deg : (Polynomial.X * f_p).natDegree ≤ 3 := by
    have hf2 : f_p.natDegree ≤ 2 :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))
    refine le_trans Polynomial.natDegree_mul_le ?_
    simp only [Polynomial.natDegree_X]
    omega
  have hg_deg : g_p.natDegree ≤ 3 :=
    le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)) (by simp))
  have hinner : inner ℂ (polyMulLp 2 (polyToLp 2 f_p) Polynomial.X) (polyToLp 2 g_p) = 2 := by
    rw [polyToLp_mul, inner_polyToLp_eq_sum_of_natDegree_le hXf_deg hg_deg]
    simp [Finset.sum_range_succ, f_p, g_p, mul_add, Polynomial.coeff_one, Polynomial.coeff_X,
      Polynomial.coeff_X_pow]
  rw [hinner]
  norm_num

/-- For $f(z) = z^2 + 1$ and $g(z) = 2z - 1$, the degree-$1$ $L^2$-OPA $q_{1,2}[f, g]$ is not
zero-free in $\overline{\mathbb{D}}$. -/
theorem example_zero_in_closedBall
    (hf : polyToLp 2 (Polynomial.X ^ 2 + 1) ≠ 0) :
    ¬ ZeroFreeOn (Metric.closedBall (0 : ℂ) 1)
      (opaTwo 1 (polyToLp 2 (Polynomial.X ^ 2 + 1))
        (polyToLp 2 (Polynomial.C 2 * Polynomial.X - 1)) hf) := by
  rw [opaTwo_one_zeroFree_closedBall_iff, example_zero_in_closedBall_norm_inner_fg,
    example_zero_in_closedBall_norm_inner_Xfg]
  norm_num

/-! ### Example 4.4: Weighted $L^2$-OPA Vanishing in $\mathbb{D}$ -/

/-- For $f(z) = 2z + 1$ and $g(z) = 1 - z$, the weighted $L^2$-OPA satisfies
$q_{1,2}[fg, g](z) = -\frac{6}{35} z - \frac{1}{35}$. -/
theorem example_opaTwo_weighted_eq
    (hfg : polyToLp 2 ((Polynomial.C 2 * Polynomial.X + 1) * (1 - Polynomial.X)) ≠ 0) :
    opaTwo 1
      (polyToLp 2 ((Polynomial.C 2 * Polynomial.X + 1) * (1 - Polynomial.X)))
      (polyToLp 2 (1 - Polynomial.X)) hfg =
      Polynomial.C (-6 / 35 : ℂ) * Polynomial.X + Polynomial.C (-1 / 35 : ℂ) := by
  let h_p : ℂ[X] := (Polynomial.C 2 * Polynomial.X + 1) * (1 - Polynomial.X)
  let g_p : ℂ[X] := 1 - Polynomial.X
  let Q : ℂ[X] := Polynomial.C (-6 / 35 : ℂ) * Polynomial.X + Polynomial.C (-1 / 35 : ℂ)
  have hh_eq : h_p = 1 + Polynomial.X - Polynomial.C 2 * Polynomial.X ^ 2 := by
    simp only [h_p, map_ofNat]
    ring
  have hXh_eq : Polynomial.X * h_p =
      Polynomial.X + Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X ^ 3 := by
    rw [hh_eq]
    ring
  have hh_deg : h_p.natDegree ≤ 3 := by
    rw [hh_eq]
    exact le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp)))
        (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)))
  have hXh_deg : (Polynomial.X * h_p).natDegree ≤ 3 := by
    rw [hXh_eq]
    exact le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp)))
        (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)))
  have hg_deg : g_p.natDegree ≤ 3 :=
    le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (by simp))
  have hQ_mem : Q ∈ polySubspace 1 := by
    rw [mem_polySubspace_iff_natDegree]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)) (by simp))
  symm
  refine eq_opaTwo_of_gram_mulVec 1 (polyToLp 2 h_p) (polyToLp 2 g_p) hfg hQ_mem ?_
  have h00 : opaGramMatrix 1 (polyToLp 2 h_p) 0 0 = 6 := by
    simp only [opaGramMatrix_apply, Fin.val_zero, pow_zero, polyMulLp_one]
    rw [inner_polyToLp_eq_sum_of_natDegree_le hh_deg hh_deg, hh_eq]
    simp [Finset.sum_range_succ, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow,
      map_ofNat]
    norm_num
  have h01 : opaGramMatrix 1 (polyToLp 2 h_p) 0 1 = -1 := by
    simp only [opaGramMatrix_apply, Fin.val_zero, Fin.val_one, pow_zero, pow_one, polyMulLp_one,
      polyToLp_mul]
    rw [inner_polyToLp_eq_sum_of_natDegree_le hh_deg hXh_deg, hXh_eq, hh_eq]
    simp [Finset.sum_range_succ, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow,
      map_ofNat]
    norm_num
  have h10 : opaGramMatrix 1 (polyToLp 2 h_p) 1 0 = -1 := by
    simp only [opaGramMatrix_apply, Fin.val_zero, Fin.val_one, pow_zero, pow_one, polyMulLp_one,
      polyToLp_mul]
    rw [inner_polyToLp_eq_sum_of_natDegree_le hXh_deg hh_deg, hXh_eq, hh_eq]
    simp [Finset.sum_range_succ, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow,
      map_ofNat]
    norm_num
  have h11 : opaGramMatrix 1 (polyToLp 2 h_p) 1 1 = 6 := by
    simp only [opaGramMatrix_apply, Fin.val_one, pow_one, polyToLp_mul]
    rw [inner_polyToLp_eq_sum_of_natDegree_le hXh_deg hXh_deg, hXh_eq]
    simp [Finset.sum_range_succ, Polynomial.coeff_X, Polynomial.coeff_X_pow, map_ofNat]
    norm_num
  have hy0 : opaRhsVec 1 (polyToLp 2 h_p) (polyToLp 2 g_p) 0 = 0 := by
    simp only [opaRhsVec_apply, Fin.val_zero, pow_zero, polyMulLp_one]
    rw [inner_polyToLp_eq_sum_of_natDegree_le hh_deg hg_deg, hh_eq]
    simp [Finset.sum_range_succ, g_p, Polynomial.coeff_one, Polynomial.coeff_X,
      Polynomial.coeff_X_pow]
  have hy1 : opaRhsVec 1 (polyToLp 2 h_p) (polyToLp 2 g_p) 1 = -1 := by
    simp only [opaRhsVec_apply, Fin.val_one, pow_one, polyToLp_mul]
    rw [inner_polyToLp_eq_sum_of_natDegree_le hXh_deg hg_deg, hXh_eq]
    simp [Finset.sum_range_succ, g_p, Polynomial.coeff_one, Polynomial.coeff_X,
      Polynomial.coeff_X_pow]
  have hQ0 : Q.coeff 0 = -1 / 35 := by simp [Q]
  have hQ1 : Q.coeff 1 = -6 / 35 := by simp [Q]
  ext k
  fin_cases k
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change opaGramMatrix 1 (polyToLp 2 h_p) 0 0 * Q.coeff 0 +
        opaGramMatrix 1 (polyToLp 2 h_p) 0 1 * Q.coeff 1 =
      opaRhsVec 1 (polyToLp 2 h_p) (polyToLp 2 g_p) 0
    rw [h00, h01, hy0, hQ0, hQ1]
    norm_num
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change opaGramMatrix 1 (polyToLp 2 h_p) 1 0 * Q.coeff 0 +
        opaGramMatrix 1 (polyToLp 2 h_p) 1 1 * Q.coeff 1 =
      opaRhsVec 1 (polyToLp 2 h_p) (polyToLp 2 g_p) 1
    rw [h10, h11, hy1, hQ0, hQ1]
    norm_num

/-- The weighted $L^2$-OPA $q_{1,2}[fg, g]$ for $f(z) = 2z + 1$ and $g(z) = 1 - z$ vanishes at
$-1/6 \in \mathbb{D}$. -/
theorem example_opaTwo_weighted_zero_in_ball
    (hfg : polyToLp 2 ((Polynomial.C 2 * Polynomial.X + 1) * (1 - Polynomial.X)) ≠ 0) :
    (-1 / 6 : ℂ) ∈ Metric.ball (0 : ℂ) 1 ∧
      (opaTwo 1
        (polyToLp 2 ((Polynomial.C 2 * Polynomial.X + 1) * (1 - Polynomial.X)))
        (polyToLp 2 (1 - Polynomial.X)) hfg).eval (-1 / 6 : ℂ) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [mem_ball_zero_iff]
    norm_num
  · rw [example_opaTwo_weighted_eq hfg]
    simp
    norm_num

end Papers.arxiv_2112_14002
