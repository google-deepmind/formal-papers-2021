module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xingde Dai and Wei Huang, "Euclidean Algebras", arXiv:2107.04896v2 (v1, 2021-07-10),
https://arxiv.org/abs/2107.04896. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Papers.arxiv_2107_04896.Algebra

import Mathlib.FieldTheory.Separable
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Zero Divisors and the Unit Group of Euclidean Algebras

This module formalizes Section 4 of Xingde Dai and Wei Huang, *Euclidean Algebras*
(`arXiv:2107.04896v2`, 2021-07-10): vanishing Lebesgue measure of real polynomial zero sets, the
zero-divisor set `EuclideanAlgebra.zeroDivisorSet`, the open topological abelian unit group
`EuclideanAlgebra.UnitGroup`, the structural properties of zero divisors and units, and the
explicit `n = 4` zero-divisor decomposition.

## Main declarations

- **Polynomial zero sets**: `EuclideanAlgebra.volume_mvPolynomial_zeroSet_eq_zero`,
  `EuclideanAlgebra.volume_mvPolynomial_zeroSet_euclideanSpace_eq_zero`,
  `EuclideanAlgebra.volume_mvPolynomial_zeroSet_euclideanAlgebra_eq_zero`.
- **Zero divisors and determinant polynomial**: `EuclideanAlgebra.zeroDivisorSet`,
  `EuclideanAlgebra.unitSet`, `EuclideanAlgebra.mem_zeroDivisorSet_iff_det_eq_zero`,
  `EuclideanAlgebra.mem_zeroDivisorSet_iff_detNorm_eq_zero`,
  `EuclideanAlgebra.mem_zeroDivisorSet_iff_not_isUnit`, `EuclideanAlgebra.mem_unitSet_iff_isUnit`,
  `EuclideanAlgebra.mem_unitSet_iff_det_ne_zero`,
  `EuclideanAlgebra.mem_unitSet_iff_detNorm_ne_zero`, `EuclideanAlgebra.detVarsigPoly`,
  `EuclideanAlgebra.eval_detVarsigPoly`, `EuclideanAlgebra.detVarsigPoly_ne_zero`.
- **Properties of zero divisors and the unit group**:
  `EuclideanAlgebra.isClosed_zeroDivisorSet`, `EuclideanAlgebra.measurableSet_zeroDivisorSet`,
  `EuclideanAlgebra.zero_mem_zeroDivisorSet`, `EuclideanAlgebra.mul_mem_zeroDivisorSet_left`,
  `EuclideanAlgebra.mul_mem_zeroDivisorSet_right`, `EuclideanAlgebra.three_zeroDivisor_add_notMem`,
  `EuclideanAlgebra.exists_zeroDivisor_add_notMem`,
  `EuclideanAlgebra.not_exists_ideal_zeroDivisorSet`, `EuclideanAlgebra.volume_zeroDivisorSet`,
  `EuclideanAlgebra.isOpen_unitSet`, `EuclideanAlgebra.measurableSet_unitSet`,
  `EuclideanAlgebra.UnitGroup`, `EuclideanAlgebra.unitGroupMulEquiv`,
  `EuclideanAlgebra.unitGroup_spec`, `EuclideanAlgebra.smul_mem_zeroDivisorSet`.
- **Four-dimensional example**: `EuclideanAlgebra.det_varsigMatrix_four`,
  `EuclideanAlgebra.mem_zeroDivisorSet_four_iff`, `EuclideanAlgebra.four_paper_plane_two_notMem`,
  `EuclideanAlgebra.four_zeroDivisor_add_notMem`,
  `EuclideanAlgebra.four_zeroDivisor_add_smul_one_notMem`.

## Source correspondence

All references are to `main.tex` (`arXiv:2107.04896v2`, Section 4):
- Lemma `\label{lm:zero}`: `volume_mvPolynomial_zeroSet_eq_zero`,
  `volume_mvPolynomial_zeroSet_euclideanSpace_eq_zero`,
  `volume_mvPolynomial_zeroSet_euclideanAlgebra_eq_zero`.
- Theorem `\label{thm:zero}`: `isClosed_zeroDivisorSet`, `zero_mem_zeroDivisorSet`,
  `mul_mem_zeroDivisorSet_left`, `mul_mem_zeroDivisorSet_right`,
  `not_exists_ideal_zeroDivisorSet`, `volume_zeroDivisorSet`, `isOpen_unitSet`, `UnitGroup`,
  `unitGroupMulEquiv`, `unitGroup_spec`, `smul_mem_zeroDivisorSet`.
- Example `\label{ex:42}`: `det_varsigMatrix_four`, `mem_zeroDivisorSet_four_iff`,
  `four_paper_plane_two_notMem`, `four_zeroDivisor_add_notMem`.

-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2107_04896

namespace EuclideanAlgebra

/-! ### Measure-zero locus of real multivariate polynomials -/

section PolynomialZeroSet

/-- Every nonzero real multivariate polynomial in `n` variables vanishes on a set of Lebesgue
measure zero in `Fin n → ℝ`. -/
theorem volume_mvPolynomial_zeroSet_eq_zero {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p ≠ 0) :
    MeasureTheory.volume {x : Fin n → ℝ | MvPolynomial.eval x p = 0} = 0 :=
  MvPolynomial.volume_setOfPred_eval_eq_zero p hp

/-- Every nonzero real multivariate polynomial in `n` variables vanishes on a set of Lebesgue
measure zero in `EuclideanSpace ℝ (Fin n)`. -/
theorem volume_mvPolynomial_zeroSet_euclideanSpace_eq_zero {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (hp : p ≠ 0) :
    MeasureTheory.volume
      {x : EuclideanSpace ℝ (Fin n) | MvPolynomial.eval x.ofLp p = 0} = 0 := by
  have hmp := PiLp.volume_preserving_ofLp (Fin n)
  change MeasureTheory.volume
    (WithLp.ofLp ⁻¹' {x : Fin n → ℝ | MvPolynomial.eval x p = 0}) = 0
  rw [hmp.measure_preimage
    (MvPolynomial.measurableSet_setOfPred_eval_eq_zero p).nullMeasurableSet]
  exact volume_mvPolynomial_zeroSet_eq_zero p hp

/-- Every nonzero real multivariate polynomial in `n` variables vanishes on a set of Lebesgue
measure zero in `EuclideanAlgebra n`. -/
theorem volume_mvPolynomial_zeroSet_euclideanAlgebra_eq_zero {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (hp : p ≠ 0) :
    MeasureTheory.volume
      {x : EuclideanAlgebra n | MvPolynomial.eval x.toEuclidean.ofLp p = 0} = 0 := by
  have hmp := measurePreserving_ofLp_toEuclidean n
  change MeasureTheory.volume
    ((fun x : EuclideanAlgebra n ↦ x.toEuclidean.ofLp) ⁻¹'
      {x : Fin n → ℝ | MvPolynomial.eval x p = 0}) = 0
  rw [hmp.measure_preimage
    (MvPolynomial.measurableSet_setOfPred_eval_eq_zero p).nullMeasurableSet]
  exact volume_mvPolynomial_zeroSet_eq_zero p hp

end PolynomialZeroSet

/-! ### Zero divisors, units, and the determinant polynomial -/

section ZeroDivisorDefs

/-- The set of zero divisors `{x | ∃ y ≠ 0, x * y = 0}` in `EuclideanAlgebra n`. -/
def zeroDivisorSet (n : ℕ) : Set (EuclideanAlgebra n) :=
  {x | ∃ y ≠ 0, x * y = 0}

/-- Defining formula for `zeroDivisorSet`. -/
theorem zeroDivisorSet_def (n : ℕ) :
    zeroDivisorSet n = {x | ∃ y ≠ 0, x * y = 0} := by rfl

/-- Membership characterization for `zeroDivisorSet`. -/
theorem mem_zeroDivisorSet_iff {n : ℕ} {x : EuclideanAlgebra n} :
    x ∈ zeroDivisorSet n ↔ ∃ y ≠ 0, x * y = 0 := by rfl

/-- The set of non-zero-divisors `(zeroDivisorSet n)ᶜ` in `EuclideanAlgebra n`. -/
def unitSet (n : ℕ) : Set (EuclideanAlgebra n) :=
  (zeroDivisorSet n)ᶜ

/-- Defining formula for `unitSet`. -/
theorem unitSet_def (n : ℕ) : unitSet n = (zeroDivisorSet n)ᶜ := by rfl

/-- Membership characterization for `unitSet`. -/
theorem mem_unitSet_iff {n : ℕ} {x : EuclideanAlgebra n} :
    x ∈ unitSet n ↔ x ∉ zeroDivisorSet n := by rfl

/-- An element `x : EuclideanAlgebra n` is a zero divisor if and only if
`det (varsigMatrix n x.toEuclidean) = 0`. -/
theorem mem_zeroDivisorSet_iff_det_eq_zero {n : ℕ} {x : EuclideanAlgebra n} :
    x ∈ zeroDivisorSet n ↔ (varsigMatrix n x.toEuclidean).det = 0 := by
  rw [mem_zeroDivisorSet_iff, ← Matrix.exists_vecMul_eq_zero_iff]
  constructor
  · rintro ⟨y, hy0, hxy⟩
    refine ⟨y.toEuclidean.ofLp, fun h ↦ hy0 ?_, ?_⟩
    · apply toEuclidean_injective
      exact WithLp.ofLp_injective 2 (by simpa using h)
    · rw [← mul_eq_vecMul_varsigMatrix, hxy]
      simp
  · rintro ⟨v, hv0, hv⟩
    refine ⟨⟨WithLp.toLp 2 v⟩, fun h ↦ hv0 ?_, ?_⟩
    · simpa using congrArg (fun z : EuclideanAlgebra n ↦ z.toEuclidean.ofLp) h
    · apply toEuclidean_injective
      apply WithLp.ofLp_injective 2
      rw [mul_eq_vecMul_varsigMatrix]
      simpa using hv

/-- An element `x : EuclideanAlgebra n` is a zero divisor if and only if `detNorm x = 0`. -/
theorem mem_zeroDivisorSet_iff_detNorm_eq_zero {n : ℕ} {x : EuclideanAlgebra n} :
    x ∈ zeroDivisorSet n ↔ detNorm x = 0 := by
  rw [mem_zeroDivisorSet_iff_det_eq_zero, detNorm_def, abs_eq_zero]

/-- An element `x : EuclideanAlgebra n` is a zero divisor if and only if it is not a unit. -/
theorem mem_zeroDivisorSet_iff_not_isUnit {n : ℕ} {x : EuclideanAlgebra n} :
    x ∈ zeroDivisorSet n ↔ ¬IsUnit x := by
  rw [mem_zeroDivisorSet_iff_det_eq_zero, isUnit_iff_det_varsigMatrix_ne_zero, not_not]

/-- An element `x : EuclideanAlgebra n` belongs to `unitSet n` if and only if it is a unit. -/
theorem mem_unitSet_iff_isUnit {n : ℕ} {x : EuclideanAlgebra n} :
    x ∈ unitSet n ↔ IsUnit x := by
  rw [mem_unitSet_iff, mem_zeroDivisorSet_iff_not_isUnit, not_not]

/-- An element `x : EuclideanAlgebra n` belongs to `unitSet n` if and only if
`det (varsigMatrix n x.toEuclidean) ≠ 0`. -/
theorem mem_unitSet_iff_det_ne_zero {n : ℕ} {x : EuclideanAlgebra n} :
    x ∈ unitSet n ↔ (varsigMatrix n x.toEuclidean).det ≠ 0 := by
  rw [mem_unitSet_iff, mem_zeroDivisorSet_iff_det_eq_zero]

/-- An element `x : EuclideanAlgebra n` belongs to `unitSet n` if and only if `detNorm x ≠ 0`. -/
theorem mem_unitSet_iff_detNorm_ne_zero {n : ℕ} {x : EuclideanAlgebra n} :
    x ∈ unitSet n ↔ detNorm x ≠ 0 := by
  rw [mem_unitSet_iff, mem_zeroDivisorSet_iff_detNorm_eq_zero]

/-- The multivariate polynomial in `n` variables representing `det (varsigMatrix n x)`. -/
noncomputable def detVarsigPoly (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  (Matrix.of fun i j : Fin n ↦
    if h : i.1 ≤ j.1 then MvPolynomial.X ⟨j.1 - i.1, by omega⟩
    else -MvPolynomial.X ⟨n + j.1 - i.1, by omega⟩).det

/-- Evaluating `detVarsigPoly n` at the coordinates of `x : EuclideanAlgebra n` equals
`det (varsigMatrix n x.toEuclidean)`. -/
theorem eval_detVarsigPoly (n : ℕ) (x : EuclideanAlgebra n) :
    MvPolynomial.eval x.toEuclidean.ofLp (detVarsigPoly n) =
      (varsigMatrix n x.toEuclidean).det := by
  unfold detVarsigPoly
  rw [(MvPolynomial.eval x.toEuclidean.ofLp).map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  split_ifs with h
  · rw [MvPolynomial.eval_X, varsigMatrix_apply_of_le x.toEuclidean h]
  · rw [map_neg, MvPolynomial.eval_X, varsigMatrix_apply_of_lt x.toEuclidean (not_le.mp h)]

/-- The determinant polynomial `detVarsigPoly n` is nonzero for every `n`. -/
theorem detVarsigPoly_ne_zero (n : ℕ) : detVarsigPoly n ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval (1 : EuclideanAlgebra n).toEuclidean.ofLp) h0
  rw [eval_detVarsigPoly, map_zero] at hev
  exact isUnit_iff_det_varsigMatrix_ne_zero.mp isUnit_one hev

end ZeroDivisorDefs

/-! ### Topological, measure-theoretic, and algebraic properties of zero divisors -/

section ZeroDivisorProperties

/-- The zero-divisor set `zeroDivisorSet n` is closed in `EuclideanAlgebra n`. -/
theorem isClosed_zeroDivisorSet (n : ℕ) : IsClosed (zeroDivisorSet n) := by
  have heq : zeroDivisorSet n = (fun x : EuclideanAlgebra n ↦ detNorm x) ⁻¹' {0} := by
    ext x
    exact mem_zeroDivisorSet_iff_detNorm_eq_zero
  rw [heq]
  exact isClosed_singleton.preimage (continuous_detNorm n)

/-- For `n ≥ 1`, `0` lies in `zeroDivisorSet n`. -/
theorem zero_mem_zeroDivisorSet {n : ℕ} (hn : 1 ≤ n) :
    (0 : EuclideanAlgebra n) ∈ zeroDivisorSet n :=
  mem_zeroDivisorSet_iff_detNorm_eq_zero.mpr (detNorm_zero hn)

/-- Left multiplicative absorption: if `x ∈ zeroDivisorSet n`, then `x * y ∈ zeroDivisorSet n`. -/
theorem mul_mem_zeroDivisorSet_left {n : ℕ} {x : EuclideanAlgebra n}
    (hx : x ∈ zeroDivisorSet n) (y : EuclideanAlgebra n) :
    x * y ∈ zeroDivisorSet n := by
  rw [mem_zeroDivisorSet_iff_detNorm_eq_zero, detNorm_mul,
    mem_zeroDivisorSet_iff_detNorm_eq_zero.mp hx, zero_mul]

/-- Right multiplicative absorption: if `x ∈ zeroDivisorSet n`, then `y * x ∈ zeroDivisorSet n`. -/
theorem mul_mem_zeroDivisorSet_right {n : ℕ} {x : EuclideanAlgebra n}
    (hx : x ∈ zeroDivisorSet n) (y : EuclideanAlgebra n) :
    y * x ∈ zeroDivisorSet n := by
  rw [mul_comm]
  exact mul_mem_zeroDivisorSet_left hx y

/-- Scalar homogeneity (star-shapedness): if `x ∈ zeroDivisorSet n` and `t : ℝ`, then
`t • x ∈ zeroDivisorSet n`. -/
theorem smul_mem_zeroDivisorSet {n : ℕ} {x : EuclideanAlgebra n}
    (hx : x ∈ zeroDivisorSet n) (t : ℝ) :
    t • x ∈ zeroDivisorSet n := by
  rw [mem_zeroDivisorSet_iff_detNorm_eq_zero, detNorm_smul,
    mem_zeroDivisorSet_iff_detNorm_eq_zero.mp hx, mul_zero]

/-- Explicit `n = 3` counterexample showing `zeroDivisorSet 3` is not closed under addition:
`x = e₀ - e₁ + e₂` and `y = 2•e₀ + e₁ - e₂` lie in `zeroDivisorSet 3`, while `x + y = 3•e₀`
does not. -/
theorem three_zeroDivisor_add_notMem :
    let x : EuclideanAlgebra 3 := basisVec 3 0 - basisVec 3 1 + basisVec 3 2
    let y : EuclideanAlgebra 3 := 2 • basisVec 3 0 + basisVec 3 1 - basisVec 3 2
    x ∈ zeroDivisorSet 3 ∧ y ∈ zeroDivisorSet 3 ∧ x + y ∉ zeroDivisorSet 3 := by
  intro x y
  have hxy : x * y = 0 := by
    dsimp only [x, y]
    simp only [two_smul, sub_eq_add_neg, add_mul, mul_add, neg_mul, mul_neg]
    simp only [basisVec_mul_basisVec, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
    norm_num
    abel
  have hx0 : x ≠ 0 := by
    intro h0
    have hc := congrArg (coord 0) h0
    simp [x] at hc
  have hy0 : y ≠ 0 := by
    intro h0
    have hc := congrArg (coord 0) h0
    simp [y, two_smul] at hc
  have hsum : x + y = (3 : ℝ) • 1 := by
    dsimp only [x, y]
    rw [← Nat.cast_smul_eq_nsmul ℝ 2, ← basisVec_zero_eq_one (by decide : 1 ≤ 3)]
    norm_num
    module
  refine ⟨mem_zeroDivisorSet_iff.mpr ⟨y, hy0, hxy⟩,
    mem_zeroDivisorSet_iff.mpr ⟨x, hx0, by rw [mul_comm, hxy]⟩, ?_⟩
  rw [hsum, mem_zeroDivisorSet_iff_not_isUnit, not_not]
  exact isUnit_iff_exists_inv.mpr ⟨(3 : ℝ)⁻¹ • 1, by rw [smul_mul_smul_comm, mul_inv_cancel₀
    (by norm_num), one_mul, one_smul]⟩

private lemma exists_monic_divisor_X_pow_add_one {n : ℕ} (hn : 3 ≤ n) :
    ∃ p : Polynomial ℝ, p.Monic ∧ p ∣ (Polynomial.X : Polynomial ℝ) ^ n + 1 ∧
      1 ≤ p.natDegree ∧ p.natDegree < n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hodd
  · have hk : 2 ≤ k := by omega
    let θ : ℝ := Real.pi / (k + k : ℕ)
    have hθ_pos : 0 < θ := div_pos Real.pi_pos (by exact_mod_cast (by omega : 0 < k + k))
    have hθ_lt : θ < Real.pi := by
      rw [div_lt_iff₀ (by exact_mod_cast (by omega : 0 < k + k) : (0 : ℝ) < ↑(k + k))]
      exact lt_mul_of_one_lt_right Real.pi_pos (by exact_mod_cast (by omega : 1 < k + k))
    let p : Polynomial ℝ :=
      Polynomial.X ^ 2 - Polynomial.C (2 * Real.cos θ) * Polynomial.X + 1
    have hp_eq : p = Polynomial.C 1 * Polynomial.X ^ 2 +
        Polynomial.C (-(2 * Real.cos θ)) * Polynomial.X + Polynomial.C 1 := by
      simp [p, sub_eq_add_neg]
    have hp_deg : p.natDegree = 2 := by
      rw [hp_eq]
      exact Polynomial.natDegree_quadratic one_ne_zero
    have hp_monic : p.Monic := by
      rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hp_deg, hp_eq]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
    refine ⟨p, hp_monic, ?_, by omega, by omega⟩
    rw [← Polynomial.map_dvd_map' (algebraMap ℝ ℂ)]
    let z : ℂ := Complex.exp (θ * Complex.I)
    let w : ℂ := Complex.exp (-(θ * Complex.I))
    have hzw_add : z + w = (2 * Real.cos θ : ℝ) := by
      have hz_eq : z = Complex.cos θ + Complex.sin θ * Complex.I := by
        simpa [z] using Complex.exp_mul_I (θ : ℂ)
      have hw_eq : w = Complex.cos θ - Complex.sin θ * Complex.I := by
        have h := Complex.exp_mul_I (-θ : ℂ)
        simpa [w, neg_mul, Complex.cos_neg, Complex.sin_neg, sub_eq_add_neg] using h
      rw [hz_eq, hw_eq]
      push_cast
      ring
    have hzw_mul : z * w = 1 := by
      simp [z, w, ← Complex.exp_add]
    have hpmap : p.map (algebraMap ℝ ℂ) =
        (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C w) := by
      have h1 : Polynomial.C (algebraMap ℝ ℂ (2 * Real.cos θ)) = Polynomial.C (z + w) := by
        rw [hzw_add]; rfl
      simp only [p, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, Polynomial.map_one, h1, map_add]
      rw [show Polynomial.X ^ 2 - (Polynomial.C z + Polynomial.C w) * Polynomial.X + 1 =
        (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C w) +
          (1 - Polynomial.C z * Polynomial.C w) by ring,
        ← Polynomial.C.map_mul, hzw_mul, Polynomial.C.map_one, sub_self, add_zero]
    have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hz_pow : z ^ (k + k) = -1 := by
      dsimp [z]
      rw [← Complex.exp_nat_mul]
      have harg : ((k + k : ℕ) : ℂ) * (θ * Complex.I) = Real.pi * Complex.I := by
        dsimp [θ]
        push_cast
        field_simp [hk0]
      rw [harg, Complex.exp_pi_mul_I]
    have hw_pow : w ^ (k + k) = -1 := by
      dsimp [w]
      rw [← Complex.exp_nat_mul]
      have harg : ((k + k : ℕ) : ℂ) * (-(θ * Complex.I)) = -(Real.pi * Complex.I) := by
        dsimp [θ]
        push_cast
        field_simp [hk0]
      rw [harg, Complex.exp_neg_pi_mul_I]
    have hzdvd : Polynomial.X - Polynomial.C z ∣
        ((Polynomial.X : Polynomial ℝ) ^ (k + k) + 1).map (algebraMap ℝ ℂ) := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp [hz_pow]
    have hwdvd : Polynomial.X - Polynomial.C w ∣
        ((Polynomial.X : Polynomial ℝ) ^ (k + k) + 1).map (algebraMap ℝ ℂ) := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp [hw_pow]
    have hne : z ≠ w := by
      intro heq
      have him := congrArg Complex.im heq
      have hsin : Real.sin θ = 0 := by
        have hz_im : z.im = Real.sin θ := by
          simp [z]
        have hw_im : w.im = -Real.sin θ := by
          simpa [w, neg_mul] using Complex.exp_ofReal_mul_I_im (-θ)
        linarith
      exact (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).ne' hsin
    have hcop : IsCoprime (Polynomial.X - Polynomial.C z) (Polynomial.X - Polynomial.C w) :=
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit
    rw [hpmap]
    exact hcop.mul_dvd hzdvd hwdvd
  · refine ⟨Polynomial.X + 1, Polynomial.monic_X_add_C 1, ?_, by simp, by simp; omega⟩
    rw [show (Polynomial.X : Polynomial ℝ) + 1 = Polynomial.X - Polynomial.C (-1) by simp,
      Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    simp [hodd.neg_one_pow]

/-- For every `n ≥ 3`, there exist `x, y ∈ zeroDivisorSet n` whose sum `x + y = 1` does not
lie in `zeroDivisorSet n`. -/
theorem exists_zeroDivisor_add_notMem {n : ℕ} (hn : 3 ≤ n) :
    ∃ x ∈ zeroDivisorSet n, ∃ y ∈ zeroDivisorSet n, x + y ∉ zeroDivisorSet n := by
  let f : Polynomial ℝ := Polynomial.X ^ n + 1
  have hf_ne : f ≠ 0 := (Polynomial.monic_X_pow_add_C (1 : ℝ) (by omega)).ne_zero
  have hf_deg : f.natDegree = n := Polynomial.natDegree_X_pow_add_C
  have hf_sep : f.Separable :=
    by simpa [f] using
      Polynomial.separable_X_pow_sub_C (-1 : ℝ) (by positivity : (n : ℝ) ≠ 0) (by norm_num)
  have hf_sq : Squarefree f := hf_sep.squarefree
  obtain ⟨p, _, ⟨q, hfq⟩, hp_ge, hp_lt⟩ := exists_monic_divisor_X_pow_add_one hn
  change f = p * q at hfq
  have hp_ne : p ≠ 0 := fun h ↦ hf_ne (by rw [hfq, h, zero_mul])
  have hq_ne : q ≠ 0 := fun h ↦ hf_ne (by rw [hfq, h, mul_zero])
  have hdeg_sum : p.natDegree + q.natDegree = n := by
    rw [← Polynomial.natDegree_mul hp_ne hq_ne, ← hfq, hf_deg]
  have hq_lt : q.natDegree < n := by omega
  have hcop : IsCoprime p q := by
    rw [← EuclideanDomain.gcd_isUnit_iff]
    exact hf_sq (EuclideanDomain.gcd p q) (by
      rw [hfq]
      exact mul_dvd_mul (EuclideanDomain.gcd_dvd_left p q) (EuclideanDomain.gcd_dvd_right p q))
  obtain ⟨a, b, hab⟩ := hcop
  let I : Ideal (Polynomial ℝ) := Ideal.span {f}
  let mk : Polynomial ℝ →+* Polynomial ℝ ⧸ I := Ideal.Quotient.mk I
  let e := algEquivPolyQuot n
  let x : EuclideanAlgebra n := e.symm (mk (a * p))
  let y : EuclideanAlgebra n := e.symm (mk (b * q))
  let zq : EuclideanAlgebra n := e.symm (mk q)
  let zp : EuclideanAlgebra n := e.symm (mk p)
  have hzq_ne : zq ≠ 0 := by
    intro h0
    have hmk : mk q = 0 := by simpa [zq] using congrArg e h0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hmk
    have hle := Polynomial.natDegree_le_of_dvd hmk hq_ne
    omega
  have hzp_ne : zp ≠ 0 := by
    intro h0
    have hmk : mk p = 0 := by simpa [zp] using congrArg e h0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hmk
    have hle := Polynomial.natDegree_le_of_dvd hmk hp_ne
    omega
  have hxz : x * zq = 0 := by
    apply e.injective
    simp only [x, zq, map_zero, AlgEquiv.apply_symm_apply, ← map_mul,
      show a * p * q = a * f by rw [mul_assoc, ← hfq]]
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact dvd_mul_left f a
  have hyw : y * zp = 0 := by
    apply e.injective
    simp only [y, zp, map_zero, AlgEquiv.apply_symm_apply, ← map_mul,
      show b * q * p = b * f by rw [mul_assoc, mul_comm q p, ← hfq]]
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact dvd_mul_left f b
  have hxy_sum : x + y = 1 := by
    apply e.injective
    simp only [x, y, map_one, ← map_add, hab]
  refine ⟨x, mem_zeroDivisorSet_iff.mpr ⟨zq, hzq_ne, hxz⟩,
    y, mem_zeroDivisorSet_iff.mpr ⟨zp, hzp_ne, hyw⟩, ?_⟩
  rw [hxy_sum, mem_zeroDivisorSet_iff_not_isUnit, not_not]
  exact isUnit_one

/-- For every `n ≥ 3`, `zeroDivisorSet n` is not the underlying set of any `Ideal` of
`EuclideanAlgebra n`. -/
theorem not_exists_ideal_zeroDivisorSet {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ I : Ideal (EuclideanAlgebra n), (I : Set (EuclideanAlgebra n)) = zeroDivisorSet n := by
  rintro ⟨I, hI⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_zeroDivisor_add_notMem hn
  rw [← hI] at hx hy hxy
  exact hxy (I.add_mem hx hy)

/-- The zero-divisor set `zeroDivisorSet n` is Borel measurable in `EuclideanAlgebra n`. -/
theorem measurableSet_zeroDivisorSet (n : ℕ) : MeasurableSet (zeroDivisorSet n) :=
  (isClosed_zeroDivisorSet n).measurableSet

/-- The zero-divisor set `zeroDivisorSet n` has Lebesgue measure zero in `EuclideanAlgebra n`. -/
theorem volume_zeroDivisorSet (n : ℕ) :
    MeasureTheory.volume (zeroDivisorSet n) = 0 := by
  have heq : zeroDivisorSet n =
      {x : EuclideanAlgebra n | MvPolynomial.eval x.toEuclidean.ofLp (detVarsigPoly n) = 0} := by
    ext x
    change x ∈ zeroDivisorSet n ↔ MvPolynomial.eval x.toEuclidean.ofLp (detVarsigPoly n) = 0
    rw [mem_zeroDivisorSet_iff_det_eq_zero, eval_detVarsigPoly]
  rw [heq]
  exact volume_mvPolynomial_zeroSet_euclideanAlgebra_eq_zero (detVarsigPoly n)
    (detVarsigPoly_ne_zero n)

end ZeroDivisorProperties

/-! ### The open topological abelian unit group `UnitGroup n` -/

section UnitGroupSection

/-- The unit set `unitSet n` is open in `EuclideanAlgebra n`. -/
theorem isOpen_unitSet (n : ℕ) : IsOpen (unitSet n) :=
  (isClosed_zeroDivisorSet n).isOpen_compl

/-- The unit set `unitSet n` is Borel measurable in `EuclideanAlgebra n`. -/
theorem measurableSet_unitSet (n : ℕ) : MeasurableSet (unitSet n) :=
  (isOpen_unitSet n).measurableSet

/-- The open group of units `UnitGroup n := {x : EuclideanAlgebra n // x ∈ unitSet n}` of
`EuclideanAlgebra n`. -/
abbrev UnitGroup (n : ℕ) : Type :=
  {x : EuclideanAlgebra n // x ∈ unitSet n}

/-- Commutative group structure on `UnitGroup n` under multiplication in `EuclideanAlgebra n`. -/
noncomputable instance instCommGroupUnitGroup (n : ℕ) : CommGroup (UnitGroup n) where
  one := ⟨1, mem_unitSet_iff_isUnit.mpr isUnit_one⟩
  mul a b := ⟨a.1 * b.1,
    mem_unitSet_iff_isUnit.mpr ((mem_unitSet_iff_isUnit.mp a.2).mul
      (mem_unitSet_iff_isUnit.mp b.2))⟩
  inv a := ⟨Ring.inverse a.1,
    mem_unitSet_iff_isUnit.mpr (by
      have h := (mem_unitSet_iff_isUnit.mp a.2).unit⁻¹.isUnit
      rwa [← Ring.inverse_unit, IsUnit.unit_spec] at h)⟩
  mul_assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)
  one_mul _ := Subtype.ext (one_mul _)
  mul_one _ := Subtype.ext (mul_one _)
  inv_mul_cancel a := Subtype.ext (Ring.inverse_mul_cancel a.1 (mem_unitSet_iff_isUnit.mp a.2))
  mul_comm _ _ := Subtype.ext (mul_comm _ _)

@[simp]
theorem unitGroup_coe_one (n : ℕ) : ((1 : UnitGroup n) : EuclideanAlgebra n) = 1 := by rfl

@[simp]
theorem unitGroup_coe_mul {n : ℕ} (a b : UnitGroup n) :
    ((a * b : UnitGroup n) : EuclideanAlgebra n) = (a : EuclideanAlgebra n) * b := by rfl

@[simp]
theorem unitGroup_coe_inv {n : ℕ} (a : UnitGroup n) :
    ((a⁻¹ : UnitGroup n) : EuclideanAlgebra n) = Ring.inverse (a : EuclideanAlgebra n) := by rfl

@[simp]
theorem unitGroup_coe_div {n : ℕ} (a b : UnitGroup n) :
    ((a / b : UnitGroup n) : EuclideanAlgebra n) =
      (a : EuclideanAlgebra n) * Ring.inverse (b : EuclideanAlgebra n) := by
  rw [div_eq_mul_inv, unitGroup_coe_mul, unitGroup_coe_inv]

@[simp]
theorem unitGroup_coe_pow {n : ℕ} (a : UnitGroup n) (k : ℕ) :
    ((a ^ k : UnitGroup n) : EuclideanAlgebra n) = (a : EuclideanAlgebra n) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, unitGroup_coe_mul, ih, pow_succ]

@[simp]
theorem unitGroup_coe_zpow {n : ℕ} (a : UnitGroup n) (k : ℤ) :
    ((a ^ k : UnitGroup n) : EuclideanAlgebra n) =
      (((mem_unitSet_iff_isUnit.mp a.2).unit ^ k : (EuclideanAlgebra n)ˣ) :
        EuclideanAlgebra n) := by
  cases k with
  | ofNat m => simp
  | negSucc m =>
    rw [zpow_negSucc, zpow_negSucc, unitGroup_coe_inv, unitGroup_coe_pow, ← Ring.inverse_unit,
      Units.val_pow_eq_pow_val, IsUnit.unit_spec]

/-- The group isomorphism between `UnitGroup n` and `(EuclideanAlgebra n)ˣ`. -/
noncomputable def unitGroupMulEquiv (n : ℕ) : UnitGroup n ≃* (EuclideanAlgebra n)ˣ where
  toFun a := (mem_unitSet_iff_isUnit.mp a.2).unit
  invFun u := ⟨(u : EuclideanAlgebra n), mem_unitSet_iff_isUnit.mpr u.isUnit⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

@[simp]
theorem coe_unitGroupMulEquiv_apply {n : ℕ} (a : UnitGroup n) :
    ((unitGroupMulEquiv n a : (EuclideanAlgebra n)ˣ) : EuclideanAlgebra n) = a := by
  unfold unitGroupMulEquiv
  rfl

@[simp]
theorem coe_unitGroupMulEquiv_symm_apply {n : ℕ} (u : (EuclideanAlgebra n)ˣ) :
    ((unitGroupMulEquiv n).symm u : EuclideanAlgebra n) = u := by
  unfold unitGroupMulEquiv
  rfl

private lemma varsigMatrix_unitGroup_inv (n : ℕ) (a : UnitGroup n) :
    varsigMatrix n (a⁻¹ : UnitGroup n).1.toEuclidean =
      (varsigMatrix n a.1.toEuclidean).det⁻¹ • (varsigMatrix n a.1.toEuclidean).adjugate := by
  have ha : (a : EuclideanAlgebra n) * (a⁻¹ : UnitGroup n) = 1 :=
    congrArg Subtype.val (mul_inv_cancel a)
  have hmul : varsigMatrix n a.1.toEuclidean *
      varsigMatrix n (a⁻¹ : UnitGroup n).1.toEuclidean = 1 := by
    have h := congrArg (fun x ↦ (varsigAlgEquiv n x : Matrix (Fin n) (Fin n) ℝ)) ha
    simpa [map_mul, map_one] using h
  have hdet : (varsigMatrix n a.1.toEuclidean).det ≠ 0 := mem_unitSet_iff_det_ne_zero.mp a.2
  have hisu : IsUnit (varsigMatrix n a.1.toEuclidean).det := Ne.isUnit hdet
  calc
    varsigMatrix n (a⁻¹ : UnitGroup n).1.toEuclidean
        = (varsigMatrix n a.1.toEuclidean)⁻¹ *
            (varsigMatrix n a.1.toEuclidean *
              varsigMatrix n (a⁻¹ : UnitGroup n).1.toEuclidean) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hisu, Matrix.one_mul]
    _ = (varsigMatrix n a.1.toEuclidean)⁻¹ := by rw [hmul, Matrix.mul_one]
    _ = (varsigMatrix n a.1.toEuclidean).det⁻¹ • (varsigMatrix n a.1.toEuclidean).adjugate := by
          rw [Matrix.inv_def, Ring.inverse_eq_inv]

/-- `UnitGroup n` is a topological group with respect to the subspace topology from
`EuclideanAlgebra n`. -/
instance instIsTopologicalGroupUnitGroup (n : ℕ) : IsTopologicalGroup (UnitGroup n) where
  continuous_mul :=
    Continuous.subtype_mk (continuous_subtype_val.fst'.mul continuous_subtype_val.snd') _
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    let mat : UnitGroup n → Matrix (Fin n) (Fin n) ℝ :=
      fun a ↦ varsigMatrix n a.1.toEuclidean
    have hmat : Continuous mat :=
      (varsigMatrix n).continuous_of_finiteDimensional.comp
        ((toEuclideanEquiv n).continuous.comp continuous_subtype_val)
    have hinvMat : Continuous fun a ↦ (mat a).det⁻¹ • (mat a).adjugate :=
      (Continuous.inv₀ hmat.matrix_det fun a ↦ mem_unitSet_iff_det_ne_zero.mp a.2).smul
        hmat.matrix_adjugate
    have hvec : Continuous fun a : UnitGroup n ↦
        WithLp.toLp 2 fun j : Fin n ↦
          ((mat a).det⁻¹ • (mat a).adjugate) ⟨0, Nat.zero_lt_of_lt j.isLt⟩ j := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
      exact hinvMat.matrix_elem ⟨0, Nat.zero_lt_of_lt j.isLt⟩ j
    have heq : (fun a : UnitGroup n ↦ (a⁻¹ : UnitGroup n).1) =
        fun a ↦ (toEuclideanEquiv n).symm (WithLp.toLp 2 fun j : Fin n ↦
          ((mat a).det⁻¹ • (mat a).adjugate) ⟨0, Nat.zero_lt_of_lt j.isLt⟩ j) := by
      funext a
      apply toEuclidean_injective
      ext j
      simp only [toEuclideanEquiv_symm_apply, toEuclidean_mk, PiLp.toLp_apply, mat]
      rw [← varsigMatrix_unitGroup_inv n a, varsigMatrix_zero_row]
    change Continuous fun a : UnitGroup n ↦ (a⁻¹ : UnitGroup n).1
    rw [heq]
    exact (toEuclideanEquiv n).symm.continuous.comp hvec

/-- `UnitGroup n` is locally compact as an open subset of `EuclideanAlgebra n`. -/
instance instLocallyCompactSpaceUnitGroup (n : ℕ) : LocallyCompactSpace (UnitGroup n) :=
  (isOpen_unitSet n).locallyCompactSpace

/-- Structural characterization of `zeroDivisorSet n` and `unitSet n` for every `n ≥ 3`:
1. `zeroDivisorSet n` is closed, contains `0`, and is closed under multiplication by arbitrary
   elements of `EuclideanAlgebra n`, yet fails additive closure and is not an ideal;
2. `zeroDivisorSet n` has Lebesgue measure zero;
3. `unitSet n` is open, closed under `1`, multiplication, and inversion, and `UnitGroup n` is
   isomorphic to `(EuclideanAlgebra n)ˣ`;
4. `zeroDivisorSet n` is closed under real scalar multiplication. -/
theorem unitGroup_spec {n : ℕ} (hn : 3 ≤ n) :
    (IsClosed (zeroDivisorSet n) ∧
      (0 : EuclideanAlgebra n) ∈ zeroDivisorSet n ∧
      (∀ x ∈ zeroDivisorSet n, ∀ y : EuclideanAlgebra n,
        x * y ∈ zeroDivisorSet n ∧ y * x ∈ zeroDivisorSet n) ∧
      ¬ ∃ I : Ideal (EuclideanAlgebra n),
        (I : Set (EuclideanAlgebra n)) = zeroDivisorSet n) ∧
    MeasureTheory.volume (zeroDivisorSet n) = 0 ∧
    (IsOpen (unitSet n) ∧
      (1 : EuclideanAlgebra n) ∈ unitSet n ∧
      (∀ a ∈ unitSet n, ∀ b ∈ unitSet n, a * b ∈ unitSet n) ∧
      (∀ a ∈ unitSet n, Ring.inverse a ∈ unitSet n ∧ a * Ring.inverse a = 1) ∧
      Nonempty (UnitGroup n ≃* (EuclideanAlgebra n)ˣ)) ∧
    (∀ x ∈ zeroDivisorSet n, ∀ t : ℝ, t • x ∈ zeroDivisorSet n) := by
  refine ⟨⟨isClosed_zeroDivisorSet n, zero_mem_zeroDivisorSet (by omega),
    fun _ hx y ↦ ⟨mul_mem_zeroDivisorSet_left hx y, mul_mem_zeroDivisorSet_right hx y⟩,
    not_exists_ideal_zeroDivisorSet hn⟩,
    volume_zeroDivisorSet n,
    ⟨isOpen_unitSet n, mem_unitSet_iff_isUnit.mpr isUnit_one,
      fun _ ha _ hb ↦ mem_unitSet_iff_isUnit.mpr
        ((mem_unitSet_iff_isUnit.mp ha).mul (mem_unitSet_iff_isUnit.mp hb)),
      fun a ha ↦ ⟨(⟨a, ha⟩ : UnitGroup n)⁻¹.2,
        Ring.mul_inverse_cancel a (mem_unitSet_iff_isUnit.mp ha)⟩,
      ⟨unitGroupMulEquiv n⟩⟩,
    fun _ hx t ↦ smul_mem_zeroDivisorSet hx t⟩

end UnitGroupSection

/-! ### Four-dimensional zero divisors -/

section FourDimensional

/-- Explicit determinant formula in `EuclideanAlgebra 4`:
`det (varsigMatrix 4 u) = (u₀² - u₂² + 2 u₁ u₃)² + (u₃² - u₁² + 2 u₀ u₂)²`. -/
theorem det_varsigMatrix_four (u : EuclideanAlgebra 4) :
    (varsigMatrix 4 u.toEuclidean).det =
      (coord 0 u ^ 2 - coord 2 u ^ 2 + 2 * coord 1 u * coord 3 u) ^ 2 +
        (coord 3 u ^ 2 - coord 1 u ^ 2 + 2 * coord 0 u * coord 2 u) ^ 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.submatrix_apply, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
    Fin.val_castSucc, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
  simp only [Nat.not_lt_zero, ↓reduceIte, zero_lt_one, Nat.one_lt_two,
    show (0 : ℕ) < 2 by decide, show ¬((1 : ℕ) < 1) by decide,
    show ¬((2 : ℕ) < 1) by decide, show ¬((2 : ℕ) < 2) by decide,
    Fin.castSucc_zero, Fin.castSucc_one,
    show (Fin.castSucc 2 : Fin 4) = 2 from rfl,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (Fin.succ 2 : Fin 4) = 3 from rfl, Fin.isValue]
  have hM : ∀ i j : Fin 4, varsigMatrix 4 u.toEuclidean i j =
      if h : i.1 ≤ j.1 then coord ⟨j.1 - i.1, by omega⟩ u
      else -coord ⟨4 + j.1 - i.1, by omega⟩ u := by
    intro i j
    rw [varsigMatrix_apply]
    simp [coord_def]
  simp only [hM, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
  norm_num
  ring

/-- Characterization of zero divisors in `EuclideanAlgebra 4` as the union of two planes:
either `(u₂ = -u₀ + √2 u₁ ∧ u₃ = -√2 u₀ + u₁)` or `(u₂ = -u₀ - √2 u₁ ∧ u₃ = √2 u₀ + u₁)`. -/
theorem mem_zeroDivisorSet_four_iff (u : EuclideanAlgebra 4) :
    u ∈ zeroDivisorSet 4 ↔
      (coord 2 u = -coord 0 u + Real.sqrt 2 * coord 1 u ∧
        coord 3 u = -Real.sqrt 2 * coord 0 u + coord 1 u) ∨
      (coord 2 u = -coord 0 u - Real.sqrt 2 * coord 1 u ∧
        coord 3 u = Real.sqrt 2 * coord 0 u + coord 1 u) := by
  rw [mem_zeroDivisorSet_iff_det_eq_zero, det_varsigMatrix_four]
  let u₀ := coord 0 u
  let u₁ := coord 1 u
  let u₂ := coord 2 u
  let u₃ := coord 3 u
  let A := u₀ ^ 2 - u₂ ^ 2 + 2 * u₁ * u₃
  let B := u₃ ^ 2 - u₁ ^ 2 + 2 * u₀ * u₂
  let r := Real.sqrt 2
  have hr2 : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr0 : r ≠ 0 := by positivity
  let a₁ := r * u₀ - u₁ + u₃
  let b₁ := u₁ - r * u₂ + u₃
  let a₂ := r * u₀ + u₁ - u₃
  let b₂ := u₁ + r * u₂ + u₃
  have hid : (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) = 4 * (A ^ 2 + B ^ 2) := by
    have h1 : a₁ * a₂ + b₁ * b₂ = 2 * A := by
      dsimp [a₁, a₂, b₁, b₂, A]
      linear_combination (u₀ ^ 2 - u₂ ^ 2) * hr2
    have h2 : a₁ * b₂ - b₁ * a₂ = 2 * B := by
      dsimp [a₁, a₂, b₁, b₂, B]
      linear_combination (u₀ * u₂ * 2) * hr2
    calc
      (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2)
          = (a₁ * a₂ + b₁ * b₂) ^ 2 + (a₁ * b₂ - b₁ * a₂) ^ 2 := by ring
      _ = (2 * A) ^ 2 + (2 * B) ^ 2 := by rw [h1, h2]
      _ = 4 * (A ^ 2 + B ^ 2) := by ring
  have hprod : A ^ 2 + B ^ 2 = 0 ↔ (a₁ = 0 ∧ b₁ = 0) ∨ (a₂ = 0 ∧ b₂ = 0) := by
    constructor
    · intro h0
      have hmul : (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) = 0 := by rw [hid, h0, mul_zero]
      rcases mul_eq_zero.mp hmul with h1 | h2
      · left
        have hs := (add_eq_zero_iff_of_nonneg (sq_nonneg a₁) (sq_nonneg b₁)).mp h1
        exact ⟨sq_eq_zero_iff.mp hs.1, sq_eq_zero_iff.mp hs.2⟩
      · right
        have hs := (add_eq_zero_iff_of_nonneg (sq_nonneg a₂) (sq_nonneg b₂)).mp h2
        exact ⟨sq_eq_zero_iff.mp hs.1, sq_eq_zero_iff.mp hs.2⟩
    · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
      · have hmul : 4 * (A ^ 2 + B ^ 2) = 0 := by rw [← hid, ha, hb]; norm_num
        linarith
      · have hmul : 4 * (A ^ 2 + B ^ 2) = 0 := by rw [← hid, ha, hb]; norm_num
        linarith
  rw [hprod]
  refine or_congr ?_ ?_
  · constructor
    · rintro ⟨ha, hb⟩
      have hu₃ : u₃ = -r * u₀ + u₁ := by dsimp [a₁] at ha; linarith
      have hsub : r * (u₂ + u₀) = 2 * u₁ := by dsimp [a₁, b₁] at ha hb; linarith
      have hu₂ : u₂ = -u₀ + r * u₁ := by
        apply mul_left_cancel₀ hr0
        linear_combination hsub - u₁ * hr2
      exact ⟨hu₂, hu₃⟩
    · rintro ⟨hu₂, hu₃⟩
      constructor
      · dsimp [a₁]; linarith
      · dsimp only [b₁, u₀, u₁, u₂, u₃]
        rw [hu₂, hu₃]
        linear_combination -coord 1 u * hr2
  · constructor
    · rintro ⟨ha, hb⟩
      have hu₃ : u₃ = r * u₀ + u₁ := by dsimp [a₂] at ha; linarith
      have hsub : r * (u₂ + u₀) = -(2 * u₁) := by dsimp [a₂, b₂] at ha hb; linarith
      have hu₂ : u₂ = -u₀ - r * u₁ := by
        apply mul_left_cancel₀ hr0
        linear_combination hsub + u₁ * hr2
      exact ⟨hu₂, hu₃⟩
    · rintro ⟨hu₂, hu₃⟩
      constructor
      · dsimp [a₂]; linarith
      · dsimp only [b₂, u₀, u₁, u₂, u₃]
        rw [hu₂, hu₃]
        linear_combination -coord 1 u * hr2

/-- Explicit unit on the plane `u₂ = u₀ - √2 u₁`, `u₃ = √2 u₀ - u₁`:
`u = basisVec 4 0 + basisVec 4 2 + √2 • basisVec 4 3` satisfies those equations, yet has
determinant `16`, does not lie in `zeroDivisorSet 4`, and is a unit in `EuclideanAlgebra 4`. -/
theorem four_paper_plane_two_notMem :
    let u : EuclideanAlgebra 4 :=
      basisVec 4 0 + basisVec 4 2 + Real.sqrt 2 • basisVec 4 3
    coord 2 u = coord 0 u - Real.sqrt 2 * coord 1 u ∧
      coord 3 u = Real.sqrt 2 * coord 0 u - coord 1 u ∧
      (varsigMatrix 4 u.toEuclidean).det = 16 ∧
      u ∉ zeroDivisorSet 4 ∧
      IsUnit u := by
  intro u
  have hc0 : coord 0 u = 1 := by simp [u]
  have hc1 : coord 1 u = 0 := by simp [u]
  have hc2 : coord 2 u = 1 := by simp [u]
  have hc3 : coord 3 u = Real.sqrt 2 := by simp [u]
  have hdet : (varsigMatrix 4 u.toEuclidean).det = 16 := by
    rw [det_varsigMatrix_four, hc0, hc1, hc2, hc3]
    norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨by rw [hc0, hc1, hc2]; ring, by rw [hc0, hc1, hc3]; ring, hdet, ?_, ?_⟩
  · rw [mem_zeroDivisorSet_iff_det_eq_zero, hdet]; norm_num
  · rw [isUnit_iff_det_varsigMatrix_ne_zero, hdet]; norm_num

/-- Explicit `n = 4` counterexample showing `zeroDivisorSet 4` is not closed under addition:
the `s = 1, t = 0` points of the two zero-divisor planes lie in `zeroDivisorSet 4`, while their
sum `2 • (basisVec 4 0 - basisVec 4 2)` does not. -/
theorem four_zeroDivisor_add_notMem :
    let x : EuclideanAlgebra 4 :=
      basisVec 4 0 - basisVec 4 2 - Real.sqrt 2 • basisVec 4 3
    let y : EuclideanAlgebra 4 :=
      basisVec 4 0 - basisVec 4 2 + Real.sqrt 2 • basisVec 4 3
    x ∈ zeroDivisorSet 4 ∧ y ∈ zeroDivisorSet 4 ∧ x + y ∉ zeroDivisorSet 4 := by
  intro x y
  have hx : x ∈ zeroDivisorSet 4 := by
    rw [mem_zeroDivisorSet_four_iff]
    left
    simp [x]
  have hy : y ∈ zeroDivisorSet 4 := by
    rw [mem_zeroDivisorSet_four_iff]
    right
    simp [y]
  have hsum : x + y ∉ zeroDivisorSet 4 := by
    rw [mem_zeroDivisorSet_iff_det_eq_zero, det_varsigMatrix_four]
    have h0 : coord 0 (x + y) = 2 := by simp [x, y]; norm_num
    have h1 : coord 1 (x + y) = 0 := by simp [x, y]
    have h2 : coord 2 (x + y) = -2 := by simp [x, y]; norm_num
    have h3 : coord 3 (x + y) = 0 := by simp [x, y]
    rw [h0, h1, h2, h3]
    norm_num
  exact ⟨hx, hy, hsum⟩

/-- Explicit `n = 4` counterexample whose sum is a nonzero real multiple of `1`:
`x = √2•e₀ + e₁ - e₃` and `y = √2•e₀ - e₁ + e₃` lie in `zeroDivisorSet 4`, while
`x + y = (2 * √2)•1 ∉ zeroDivisorSet 4`. -/
theorem four_zeroDivisor_add_smul_one_notMem :
    let x : EuclideanAlgebra 4 :=
      Real.sqrt 2 • basisVec 4 0 + basisVec 4 1 - basisVec 4 3
    let y : EuclideanAlgebra 4 :=
      Real.sqrt 2 • basisVec 4 0 - basisVec 4 1 + basisVec 4 3
    x ∈ zeroDivisorSet 4 ∧ y ∈ zeroDivisorSet 4 ∧ x + y ∉ zeroDivisorSet 4 := by
  intro x y
  have hx : x ∈ zeroDivisorSet 4 := by
    rw [mem_zeroDivisorSet_four_iff]
    left
    simp only [x, coord_sub, coord_add, coord_smul, coord_basisVec]
    norm_num [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hy : y ∈ zeroDivisorSet 4 := by
    rw [mem_zeroDivisorSet_four_iff]
    right
    simp only [y, coord_sub, coord_add, coord_smul, coord_basisVec]
    norm_num [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsum : x + y = (2 * Real.sqrt 2) • 1 := by
    dsimp only [x, y]
    rw [← basisVec_zero_eq_one (by decide : 1 ≤ 4), two_mul, add_smul]
    abel
  refine ⟨hx, hy, ?_⟩
  rw [hsum, mem_zeroDivisorSet_iff_not_isUnit, not_not]
  exact isUnit_iff_exists_inv.mpr ⟨(2 * Real.sqrt 2)⁻¹ • 1, by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ (by positivity), one_mul, one_smul]⟩

end FourDimensional

end EuclideanAlgebra

end Papers.arxiv_2107_04896
