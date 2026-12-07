module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephan Mohr, Yuji Nakatsukasa, Carolina
   Urzúa-Torres, "Full operator preconditioning and the accuracy of solving linear systems",
   arXiv:2105.07963v1, https://arxiv.org/abs/2105.07963v1, DOI:
   https://doi.org/10.1093/imanum/drad104. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.QuasimatrixConditioning
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cubic Hermite Mass Matrix, `prop:condM` Erratum, and Sharp `κ₂(M) ≤ 210` Bound (Section 5.2)

Formalization of the cubic Hermite mass matrix $\mathbf{M}$ (`eq:M`, `main_plain.tex` lines
1609–1660) on a uniform `(n + 1)`-cell mesh of `(-1, 1)` with mesh size `Δx = 2 / (n + 1)`,
together with the Section 5.2 Erratum (`prop:condM`) and its repaired uniform condition-number
bound:

1. **Reference cubic Hermite shape functions & exact cell mass integrals**:
   `hermiteRefH00`, `hermiteRefH01`, `hermiteRefH10`, `hermiteRefH11` on `[0, 1]` and their exact
   rational $L^2(0, 1)$ inner products reproducing the $2 \times 2$ diagonal block
   $\mathbf{A} = \mathrm{diag}(26/35, 2/105)$ and off-diagonal block
   $\mathbf{B} = \begin{pmatrix} 9/70 & 13/420 \\ -13/420 & -1/140 \end{pmatrix}$.
2. **Block-tridiagonal mass matrix `hermiteMassMatrix n`**:
   Symmetry `isSymm_hermiteMassMatrix`, exact quadratic-form expansion
   `quadForm_hermiteMassMatrixUnit_two_hundred_ten`, positive definiteness
   `posDef_hermiteMassMatrix`, and the repaired uniform spectral / $\ell^2$ condition-number
   bound `(hermiteMassMatrix n).l2CondNumber ≤ 210` (`prop_condM_repaired`), plus exact `n = 1`
   value `(hermiteMassMatrix 1).l2CondNumber = 39` (`l2CondNumber_hermiteMassMatrix_one`).
3. **Section 5.2 Erratum (`prop:condM`, line 1625)**:
   `prop:condM` claims $\kappa(\mathbf{M}) \le 39 \frac{1 + \delta}{1 - \delta} \approx 174.82$
   with $\delta = \frac{3 + \sqrt{13/3}}{8}$ for all $n \in \mathbb{N}$ by applying Gerschgorin's
   circle theorem to $\tilde{\mathbf{M}} = \mathbf{D}\mathbf{M}\mathbf{D}$. The off-diagonal row
   sum of the second row of $\tilde{\mathbf{B}}$ is $\frac{\sqrt{13}}{8\sqrt{3}} + \frac{3}{8} =
   \delta$, so two off-diagonal blocks give Gerschgorin radius $2\delta > 1$ (non-positive lower
   bound $1 - 2\delta < 0$). Moreover, the inequality $\kappa(\mathbf{M}) \le 39 \frac{1 + \delta}
   {1 - \delta}$ itself is **false** for all $n \ge 17$: Rayleigh quotients on constant-value and
   constant-slope vectors yield $\kappa_2(\mathbf{M}_n) \ge \frac{210 n - 54}{n + 3}$, so at
   $n = 17$, $\kappa_2(\mathbf{M}_{17}) \ge \frac{879}{5} = 175.8 >
   39 \frac{1 + \delta}{1 - \delta}$ (`erratum_prop_condM_gt`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2105_07963`:
* `hermiteRefH00`, `hermiteRefH01`, `hermiteRefH10`, `hermiteRefH11`.
* `hermiteMeshStep`, `hermiteNode`, `hermiteMassMatrixUnit`, `hermiteMassMatrix`,
  `isSymm_hermiteMassMatrix`, `posDef_hermiteMassMatrix`, `prop_condM_repaired`,
  `l2CondNumber_hermiteMassMatrix_one`.
* `claimedDeltaPropCondM`, `erratum_prop_condM_gt`.

## Source correspondence

`main_plain.tex`, Section 5.2 (``,
``, lines 1609–1660).

## Formalization Notes

* Proposition 5.1 (``, lines 1622–1660): the Gerschgorin proof omits the factor
  of `2` from two neighboring blocks $\tilde{\mathbf{B}}$ and $\tilde{\mathbf{B}}^\top$ (radius
  $2\delta > 1$), and the stated bound $\kappa(\mathbf{M}) \le 39 \frac{1 + \delta}{1 - \delta}$
  fails for all $n \ge 17$ (`erratum_prop_condM_gt`), while $\kappa(\mathbf{M}) \le 210$ holds
  for all $n \ge 1$ (`prop_condM_repaired`).
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2105_07963

open MeasureTheory

/-! ### 1. Cubic Hermite Reference Shape Functions and Exact Cell Integrals -/

section HermiteReference

/-- Value-`1` left-node cubic Hermite shape function `h_{00}(t) = (1 - t)^2 (1 + 2t)` on `[0, 1]`.
-/
def hermiteRefH00 (t : ℝ) : ℝ := (1 - t) ^ 2 * (1 + 2 * t)

/-- Definitional expansion of `hermiteRefH00`. -/
@[simp, grind =]
theorem hermiteRefH00_def (t : ℝ) : hermiteRefH00 t = (1 - t) ^ 2 * (1 + 2 * t) := rfl

/-- Value-`1` right-node cubic Hermite shape function `h_{01}(t) = t^2 (3 - 2t)` on `[0, 1]`. -/
def hermiteRefH01 (t : ℝ) : ℝ := t ^ 2 * (3 - 2 * t)

/-- Definitional expansion of `hermiteRefH01`. -/
@[simp, grind =]
theorem hermiteRefH01_def (t : ℝ) : hermiteRefH01 t = t ^ 2 * (3 - 2 * t) := rfl

/-- Slope-`1` left-node cubic Hermite shape function `h_{10}(t) = -t (1 - t)^2` on `[0, 1]`. -/
def hermiteRefH10 (t : ℝ) : ℝ := -t * (1 - t) ^ 2

/-- Definitional expansion of `hermiteRefH10`. -/
@[simp, grind =]
theorem hermiteRefH10_def (t : ℝ) : hermiteRefH10 t = -t * (1 - t) ^ 2 := rfl

/-- Slope-`1` right-node cubic Hermite shape function `h_{11}(t) = t^2 (1 - t)` on `[0, 1]`. -/
def hermiteRefH11 (t : ℝ) : ℝ := t ^ 2 * (1 - t)

/-- Definitional expansion of `hermiteRefH11`. -/
@[simp, grind =]
theorem hermiteRefH11_def (t : ℝ) : hermiteRefH11 t = t ^ 2 * (1 - t) := rfl

theorem hermiteRefH00_endpoints :
    hermiteRefH00 0 = 1 ∧ hermiteRefH00 1 = 0 ∧
      deriv hermiteRefH00 0 = 0 ∧ deriv hermiteRefH00 1 = 0 := by
  have hd : ∀ t : ℝ, deriv hermiteRefH00 t = 6 * t * (t - 1) := fun t ↦ by
    have hfun : hermiteRefH00 = fun x : ℝ ↦ (1 - x) ^ 2 * (1 + 2 * x) := rfl
    rw [hfun]
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2 * (1 + 2 * x)) (6 * t * (t - 1)) t := by
      have ha : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2)
          ((2 : ℕ) * (1 - t) ^ (2 - 1) * (-1)) t :=
        ((hasDerivAt_id' t).const_sub 1).fun_pow 2
      have hb : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x) (2 * 1) t :=
        ((hasDerivAt_id' t).const_mul 2).const_add 1
      convert ha.mul hb using 1
      norm_num
      ring
    exact h1.deriv
  refine ⟨by norm_num [hermiteRefH00], by norm_num [hermiteRefH00], ?_, ?_⟩ <;> simp [hd]

theorem hermiteRefH01_endpoints :
    hermiteRefH01 0 = 0 ∧ hermiteRefH01 1 = 1 ∧
      deriv hermiteRefH01 0 = 0 ∧ deriv hermiteRefH01 1 = 0 := by
  have hd : ∀ t : ℝ, deriv hermiteRefH01 t = 6 * t * (1 - t) := fun t ↦ by
    have hfun : hermiteRefH01 = fun x : ℝ ↦ x ^ 2 * (3 - 2 * x) := rfl
    rw [hfun]
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 * (3 - 2 * x)) (6 * t * (1 - t)) t := by
      have ha : HasDerivAt (fun x : ℝ ↦ x ^ 2) ((2 : ℕ) * t ^ (2 - 1) * 1) t :=
        (hasDerivAt_id' t).fun_pow 2
      have hb : HasDerivAt (fun x : ℝ ↦ 3 - 2 * x) (-(2 * 1)) t :=
        ((hasDerivAt_id' t).const_mul 2).const_sub 3
      convert ha.mul hb using 1
      norm_num
      ring
    exact h1.deriv
  refine ⟨by norm_num [hermiteRefH01], by norm_num [hermiteRefH01], ?_, ?_⟩ <;> simp [hd]

theorem hermiteRefH10_endpoints :
    hermiteRefH10 0 = 0 ∧ hermiteRefH10 1 = 0 ∧
      deriv hermiteRefH10 0 = -1 ∧ deriv hermiteRefH10 1 = 0 := by
  have hd : ∀ t : ℝ, deriv hermiteRefH10 t = -(1 - t) * (1 - 3 * t) := fun t ↦ by
    have hfun : hermiteRefH10 = fun x : ℝ ↦ -x * (1 - x) ^ 2 := rfl
    rw [hfun]
    have h1 : HasDerivAt (fun x : ℝ ↦ -x * (1 - x) ^ 2) (-(1 - t) * (1 - 3 * t)) t := by
      have ha : HasDerivAt (fun x : ℝ ↦ -x) (-1) t := (hasDerivAt_id' t).neg
      have hb : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2)
          ((2 : ℕ) * (1 - t) ^ (2 - 1) * (-1)) t :=
        ((hasDerivAt_id' t).const_sub 1).fun_pow 2
      convert ha.mul hb using 1
      norm_num
      ring
    exact h1.deriv
  refine ⟨by norm_num [hermiteRefH10], by norm_num [hermiteRefH10], ?_, ?_⟩ <;> simp [hd]

theorem hermiteRefH11_endpoints :
    hermiteRefH11 0 = 0 ∧ hermiteRefH11 1 = 0 ∧
      deriv hermiteRefH11 0 = 0 ∧ deriv hermiteRefH11 1 = -1 := by
  have hd : ∀ t : ℝ, deriv hermiteRefH11 t = t * (2 - 3 * t) := fun t ↦ by
    have hfun : hermiteRefH11 = fun x : ℝ ↦ x ^ 2 * (1 - x) := rfl
    rw [hfun]
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 * (1 - x)) (t * (2 - 3 * t)) t := by
      have ha : HasDerivAt (fun x : ℝ ↦ x ^ 2) ((2 : ℕ) * t ^ (2 - 1) * 1) t :=
        (hasDerivAt_id' t).fun_pow 2
      have hb : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := (hasDerivAt_id' t).const_sub 1
      convert ha.mul hb using 1
      norm_num
      ring
    exact h1.deriv
  refine ⟨by norm_num [hermiteRefH11], by norm_num [hermiteRefH11], ?_, ?_⟩
  · simp [hd]
  · rw [hd]; norm_num

private lemma integral_unit_poly7 (c0 c1 c2 c3 c4 c5 c6 : ℝ) :
    (∫ t in (0 : ℝ)..1,
      c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 + c5 * t ^ 5 + c6 * t ^ 6) =
      c0 + c1 / 2 + c2 / 3 + c3 / 4 + c4 / 5 + c5 / 6 + c6 / 7 := by
  let F : ℝ → ℝ := fun t ↦
    c0 * t + c1 / 2 * t ^ 2 + c2 / 3 * t ^ 3 + c3 / 4 * t ^ 4 +
      c4 / 5 * t ^ 5 + c5 / 6 * t ^ 6 + c6 / 7 * t ^ 7
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F
        (c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 + c5 * t ^ 5 + c6 * t ^ 6) t := by
    intro t _
    have h0 := (hasDerivAt_id' t).const_mul c0
    have h1 := ((hasDerivAt_id' t).fun_pow 2).const_mul (c1 / 2)
    have h2 := ((hasDerivAt_id' t).fun_pow 3).const_mul (c2 / 3)
    have h3 := ((hasDerivAt_id' t).fun_pow 4).const_mul (c3 / 4)
    have h4 := ((hasDerivAt_id' t).fun_pow 5).const_mul (c4 / 5)
    have h5 := ((hasDerivAt_id' t).fun_pow 6).const_mul (c5 / 6)
    have h6 := ((hasDerivAt_id' t).fun_pow 7).const_mul (c6 / 7)
    convert (((((h0.add h1).add h2).add h3).add h4).add h5).add h6 using 1
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  dsimp [F]
  ring

/-- Exact cell mass integrals on `[0, 1]` yielding blocks `A` and `B` of `eq:M`. -/
theorem hermiteRef_integrals :
    (∫ t in (0 : ℝ)..1, hermiteRefH00 t ^ 2 + hermiteRefH01 t ^ 2) = 26 / 35 ∧
    (∫ t in (0 : ℝ)..1, hermiteRefH10 t ^ 2 + hermiteRefH11 t ^ 2) = 2 / 105 ∧
    (∫ t in (0 : ℝ)..1, hermiteRefH00 t * hermiteRefH10 t + hermiteRefH01 t * hermiteRefH11 t) = 0 ∧
    (∫ t in (0 : ℝ)..1, hermiteRefH00 t * hermiteRefH01 t) = 9 / 70 ∧
    (∫ t in (0 : ℝ)..1, hermiteRefH00 t * hermiteRefH11 t) = 13 / 420 ∧
    (∫ t in (0 : ℝ)..1, hermiteRefH10 t * hermiteRefH01 t) = -(13 / 420) ∧
    (∫ t in (0 : ℝ)..1, hermiteRefH10 t * hermiteRefH11 t) = -(1 / 140) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : (fun t ↦ hermiteRefH00 t ^ 2 + hermiteRefH01 t ^ 2) =
        fun t ↦ 1 + 0 * t + (-6) * t ^ 2 + 4 * t ^ 3 + 18 * t ^ 4 + (-24) * t ^ 5 + 8 * t ^ 6 := by
      ext t; unfold hermiteRefH00 hermiteRefH01; ring
    rw [h, integral_unit_poly7]; norm_num
  · have h : (fun t ↦ hermiteRefH10 t ^ 2 + hermiteRefH11 t ^ 2) =
        fun t ↦ 0 + 0 * t + 1 * t ^ 2 + (-4) * t ^ 3 + 7 * t ^ 4 + (-6) * t ^ 5 + 2 * t ^ 6 := by
      ext t; unfold hermiteRefH10 hermiteRefH11; ring
    rw [h, integral_unit_poly7]; norm_num
  · have h : (fun t ↦ hermiteRefH00 t * hermiteRefH10 t + hermiteRefH01 t * hermiteRefH11 t) =
        fun t ↦ 0 + (-1) * t + 2 * t ^ 2 + 2 * t ^ 3 + (-5) * t ^ 4 + 2 * t ^ 5 + 0 * t ^ 6 := by
      ext t; unfold hermiteRefH00 hermiteRefH10 hermiteRefH01 hermiteRefH11; ring
    rw [h, integral_unit_poly7]; norm_num
  · have h : (fun t ↦ hermiteRefH00 t * hermiteRefH01 t) =
        fun t ↦
          0 + 0 * t + 3 * t ^ 2 + (-2) * t ^ 3 + (-9) * t ^ 4 + 12 * t ^ 5 + (-4) * t ^ 6 := by
      ext t; unfold hermiteRefH00 hermiteRefH01; ring
    rw [h, integral_unit_poly7]; norm_num
  · have h : (fun t ↦ hermiteRefH00 t * hermiteRefH11 t) =
        fun t ↦ 0 + 0 * t + 1 * t ^ 2 + (-1) * t ^ 3 + (-3) * t ^ 4 + 5 * t ^ 5 + (-2) * t ^ 6 := by
      ext t; unfold hermiteRefH00 hermiteRefH11; ring
    rw [h, integral_unit_poly7]; norm_num
  · have h : (fun t ↦ hermiteRefH10 t * hermiteRefH01 t) =
        fun t ↦ 0 + 0 * t + 0 * t ^ 2 + (-3) * t ^ 3 + 8 * t ^ 4 + (-7) * t ^ 5 + 2 * t ^ 6 := by
      ext t; unfold hermiteRefH10 hermiteRefH01; ring
    rw [h, integral_unit_poly7]; norm_num
  · have h : (fun t ↦ hermiteRefH10 t * hermiteRefH11 t) =
        fun t ↦ 0 + 0 * t + 0 * t ^ 2 + (-1) * t ^ 3 + 3 * t ^ 4 + (-3) * t ^ 5 + 1 * t ^ 6 := by
      ext t; unfold hermiteRefH10 hermiteRefH11; ring
    rw [h, integral_unit_poly7]; norm_num

end HermiteReference

/-! ### 2. Hermite Mass Matrix `M`, Positive Definiteness, and Repaired Conditioning Bound -/

section HermiteMassMatrix

/-- Uniform mesh width `Δx = 2 / (n + 1)` for `(n + 1)` cells on `(-1, 1)`. -/
noncomputable def hermiteMeshStep (n : ℕ) : ℝ := 2 / ((n : ℝ) + 1)

/-- Definitional expansion of `hermiteMeshStep`. -/
theorem hermiteMeshStep_def (n : ℕ) : hermiteMeshStep n = 2 / ((n : ℝ) + 1) := rfl

theorem hermiteMeshStep_pos (n : ℕ) : 0 < hermiteMeshStep n := by
  unfold hermiteMeshStep; positivity

/-- `m`-th mesh grid point `x_m = -1 + m * Δx` for `m ∈ {0, …, n + 1}`. -/
noncomputable def hermiteNode (n m : ℕ) : ℝ := -1 + (m : ℝ) * hermiteMeshStep n

/-- Definitional expansion of `hermiteNode`. -/
theorem hermiteNode_def (n m : ℕ) : hermiteNode n m = -1 + (m : ℝ) * hermiteMeshStep n := rfl

/-- `2 × 2` diagonal block `A` of the cubic Hermite mass matrix (`eq:M`, line 1618). -/
noncomputable def hermiteBlockA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 26 / 35 else if i = 1 ∧ j = 1 then 2 / 105 else 0

/-- Entrywise expansion of `hermiteBlockA`. -/
@[simp, grind =]
theorem hermiteBlockA_apply (i j : Fin 2) :
    hermiteBlockA i j =
      if i = 0 ∧ j = 0 then 26 / 35 else if i = 1 ∧ j = 1 then 2 / 105 else 0 := rfl

/-- `2 × 2` superdiagonal block `B` of the cubic Hermite mass matrix (`eq:M`, line 1619). -/
noncomputable def hermiteBlockB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 9 / 70
    else if i = 0 ∧ j = 1 then 13 / 420
    else if i = 1 ∧ j = 0 then -(13 / 420)
    else -(1 / 140)

/-- Entrywise expansion of `hermiteBlockB`. -/
@[simp, grind =]
theorem hermiteBlockB_apply (i j : Fin 2) :
    hermiteBlockB i j =
      if i = 0 ∧ j = 0 then 9 / 70
      else if i = 0 ∧ j = 1 then 13 / 420
      else if i = 1 ∧ j = 0 then -(13 / 420)
      else -(1 / 140) := rfl

/-- Dimensionless block-tridiagonal cubic Hermite mass matrix `M_0 ∈ ℝ^{(n × 2) × (n × 2)}`
(`eq:M` without the `Δx` prefactor). -/
noncomputable def hermiteMassMatrixUnit (n : ℕ) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then hermiteBlockA p.2 q.2
    else if q.1.1 = p.1.1 + 1 then hermiteBlockB p.2 q.2
    else if p.1.1 = q.1.1 + 1 then hermiteBlockB q.2 p.2
    else 0

/-- Entrywise expansion of `hermiteMassMatrixUnit`. -/
@[simp, grind =]
theorem hermiteMassMatrixUnit_apply (n : ℕ) (p q : Fin n × Fin 2) :
    hermiteMassMatrixUnit n p q =
      if p.1 = q.1 then hermiteBlockA p.2 q.2
      else if q.1.1 = p.1.1 + 1 then hermiteBlockB p.2 q.2
      else if p.1.1 = q.1.1 + 1 then hermiteBlockB q.2 p.2
      else 0 := rfl

/-- Cubic Hermite mass matrix `M = Δx * M_0` (`eq:M`, line 1610). -/
noncomputable def hermiteMassMatrix (n : ℕ) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  hermiteMeshStep n • hermiteMassMatrixUnit n

/-- Definitional expansion of `hermiteMassMatrix`. -/
theorem hermiteMassMatrix_def (n : ℕ) :
    hermiteMassMatrix n = hermiteMeshStep n • hermiteMassMatrixUnit n := rfl

/-- Entrywise formula for `hermiteMassMatrix`. -/
@[simp, grind =]
theorem hermiteMassMatrix_apply (n : ℕ) (p q : Fin n × Fin 2) :
    hermiteMassMatrix n p q = hermiteMeshStep n * hermiteMassMatrixUnit n p q := rfl

private lemma hermiteMassMatrixUnit_diag {n : ℕ} (i : Fin n) (a b : Fin 2) :
    hermiteMassMatrixUnit n (i, a) (i, b) = hermiteBlockA a b := by
  simp [hermiteMassMatrixUnit]

private lemma hermiteMassMatrixUnit_adj {n : ℕ} (k : ℕ) (hk : k + 1 < n) (a b : Fin 2) :
    hermiteMassMatrixUnit n (⟨k, by omega⟩, a) (⟨k + 1, hk⟩, b) = hermiteBlockB a b := by
  have h1 : (⟨k, by omega⟩ : Fin n) ≠ ⟨k + 1, hk⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  simp [hermiteMassMatrixUnit, h1]

private lemma hermiteMassMatrixUnit_adj_symm {n : ℕ} (k : ℕ) (hk : k + 1 < n) (a b : Fin 2) :
    hermiteMassMatrixUnit n (⟨k + 1, hk⟩, a) (⟨k, by omega⟩, b) = hermiteBlockB b a := by
  have h1 : (⟨k + 1, hk⟩ : Fin n) ≠ ⟨k, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have h2 : k ≠ k + 1 + 1 := by omega
  simp [hermiteMassMatrixUnit, h1, h2]

theorem isSymm_hermiteMassMatrixUnit (n : ℕ) : (hermiteMassMatrixUnit n).IsSymm := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [Matrix.transpose_apply]
  by_cases h1 : p1 = q1
  · subst h1
    fin_cases p2 <;> fin_cases q2 <;> simp [hermiteMassMatrixUnit, hermiteBlockA]
  · have hne : q1 ≠ p1 := Ne.symm h1
    by_cases h2 : q1.1 = p1.1 + 1
    · simp only [hermiteMassMatrixUnit, Matrix.of_apply, h1, hne, h2, ↓reduceIte]
      split_ifs <;> [omega; rfl]
    · by_cases h3 : p1.1 = q1.1 + 1
      · simp only [hermiteMassMatrixUnit, Matrix.of_apply, h1, hne, h3, ↓reduceIte]
        split_ifs <;> [omega; rfl]
      · simp only [hermiteMassMatrixUnit, Matrix.of_apply, h1, hne, h2, h3, ↓reduceIte]

theorem isSymm_hermiteMassMatrix (n : ℕ) : (hermiteMassMatrix n).IsSymm := by
  rw [hermiteMassMatrix, Matrix.IsSymm, Matrix.transpose_smul, isSymm_hermiteMassMatrixUnit n]

private lemma quadForm_hermiteMassMatrixUnit_two_hundred_ten (n : ℕ)
    (v : Fin n × Fin 2 → ℝ) :
    210 * (v ⬝ᵥ (hermiteMassMatrixUnit n *ᵥ v)) =
      (∑ k : Fin n, (156 * v (k, 0) ^ 2 + 4 * v (k, 1) ^ 2)) +
        ∑ k : Fin (n - 1),
          (54 * v (⟨k.1, by omega⟩, 0) * v (⟨k.1 + 1, by omega⟩, 0) +
            13 * (v (⟨k.1, by omega⟩, 0) * v (⟨k.1 + 1, by omega⟩, 1) -
              v (⟨k.1, by omega⟩, 1) * v (⟨k.1 + 1, by omega⟩, 0)) -
            3 * v (⟨k.1, by omega⟩, 1) * v (⟨k.1 + 1, by omega⟩, 1)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rcases m with _ | m'
    · have hemp : (∑ k : Fin (0 + 1 - 1),
          (54 * v (⟨k.1, by omega⟩, 0) * v (⟨k.1 + 1, by omega⟩, 0) +
            13 * (v (⟨k.1, by omega⟩, 0) * v (⟨k.1 + 1, by omega⟩, 1) -
              v (⟨k.1, by omega⟩, 1) * v (⟨k.1 + 1, by omega⟩, 0)) -
            3 * v (⟨k.1, by omega⟩, 1) * v (⟨k.1 + 1, by omega⟩, 1))) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ Fin.elim0 k
      rw [hemp, add_zero]
      simp [hermiteMassMatrixUnit, hermiteBlockA, dotProduct, Matrix.mulVec, Fintype.sum_prod_type]
      ring
    · rw [Fin.sum_univ_castSucc]
      have hquad : v ⬝ᵥ (hermiteMassMatrixUnit (m' + 1 + 1) *ᵥ v) =
          ∑ p : Fin (m' + 1 + 1) × Fin 2, ∑ q : Fin (m' + 1 + 1) × Fin 2,
            v p * hermiteMassMatrixUnit (m' + 1 + 1) p q * v q := by
        simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      rw [hquad, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      let v' : Fin (m' + 1) × Fin 2 → ℝ := fun p ↦ v (p.1.castSucc, p.2)
      have ih' := ih v'
      have hquad' : v' ⬝ᵥ (hermiteMassMatrixUnit (m' + 1) *ᵥ v') =
          ∑ i : Fin (m' + 1),
            ((∑ j : Fin (m' + 1),
              (v' (i, 0) * hermiteMassMatrixUnit (m' + 1) (i, 0) (j, 0) * v' (j, 0) +
               v' (i, 0) * hermiteMassMatrixUnit (m' + 1) (i, 0) (j, 1) * v' (j, 1))) +
             ∑ j : Fin (m' + 1),
              (v' (i, 1) * hermiteMassMatrixUnit (m' + 1) (i, 1) (j, 0) * v' (j, 0) +
               v' (i, 1) * hermiteMassMatrixUnit (m' + 1) (i, 1) (j, 1) * v' (j, 1))) := by
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
          Finset.mul_sum, mul_add, mul_assoc]
      have hsub : ∀ (i j : Fin (m' + 1)) (a b : Fin 2),
          hermiteMassMatrixUnit (m' + 1 + 1) (i.castSucc, a) (j.castSucc, b) =
            hermiteMassMatrixUnit (m' + 1) (i, a) (j, b) := fun i j a b ↦ by
        simp [hermiteMassMatrixUnit]
      have hdiag_last :
          v (Fin.last (m' + 1), 0) *
              hermiteMassMatrixUnit (m' + 1 + 1) (Fin.last (m' + 1), 0) (Fin.last (m' + 1), 0) *
              v (Fin.last (m' + 1), 0) +
            v (Fin.last (m' + 1), 0) *
              hermiteMassMatrixUnit (m' + 1 + 1) (Fin.last (m' + 1), 0) (Fin.last (m' + 1), 1) *
              v (Fin.last (m' + 1), 1) +
            v (Fin.last (m' + 1), 1) *
              hermiteMassMatrixUnit (m' + 1 + 1) (Fin.last (m' + 1), 1) (Fin.last (m' + 1), 0) *
              v (Fin.last (m' + 1), 0) +
            v (Fin.last (m' + 1), 1) *
              hermiteMassMatrixUnit (m' + 1 + 1) (Fin.last (m' + 1), 1) (Fin.last (m' + 1), 1) *
              v (Fin.last (m' + 1), 1) =
          (26 / 35) * v (Fin.last (m' + 1), 0) ^ 2 + (2 / 105) * v (Fin.last (m' + 1), 1) ^ 2 := by
        simp only [hermiteMassMatrixUnit_diag, hermiteBlockA, Matrix.of_apply]
        norm_num
        ring
      have hrow_last : ∀ i : Fin (m' + 1),
          (v (i.castSucc, 0) *
              hermiteMassMatrixUnit (m' + 1 + 1) (i.castSucc, 0) (Fin.last (m' + 1), 0) *
              v (Fin.last (m' + 1), 0) +
            v (i.castSucc, 0) *
              hermiteMassMatrixUnit (m' + 1 + 1) (i.castSucc, 0) (Fin.last (m' + 1), 1) *
              v (Fin.last (m' + 1), 1) +
            v (i.castSucc, 1) *
              hermiteMassMatrixUnit (m' + 1 + 1) (i.castSucc, 1) (Fin.last (m' + 1), 0) *
              v (Fin.last (m' + 1), 0) +
            v (i.castSucc, 1) *
              hermiteMassMatrixUnit (m' + 1 + 1) (i.castSucc, 1) (Fin.last (m' + 1), 1) *
              v (Fin.last (m' + 1), 1)) =
          if i = Fin.last m' then
            (9 / 70) * v ((Fin.last m').castSucc, 0) * v (Fin.last (m' + 1), 0) +
              (13 / 420) * v ((Fin.last m').castSucc, 0) * v (Fin.last (m' + 1), 1) -
              (13 / 420) * v ((Fin.last m').castSucc, 1) * v (Fin.last (m' + 1), 0) -
              (1 / 140) * v ((Fin.last m').castSucc, 1) * v (Fin.last (m' + 1), 1)
          else 0 := fun i ↦ by
        by_cases hi : i = Fin.last m'
        · subst hi
          have h1 : (Fin.last m').castSucc = (⟨m', by omega⟩ : Fin (m' + 1 + 1)) := by ext; simp
          have h2 : Fin.last (m' + 1) = (⟨m' + 1, by omega⟩ : Fin (m' + 1 + 1)) := by ext; simp
          rw [h1, h2]
          simp only [↓reduceIte, hermiteMassMatrixUnit_adj, hermiteBlockB, Matrix.of_apply]
          norm_num
          ring
        · have hne1 : i.castSucc ≠ Fin.last (m' + 1) := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          have hne2 : (Fin.last (m' + 1)).1 ≠ i.castSucc.1 + 1 := by
            simp only [Fin.val_last, Fin.val_castSucc]
            intro h; exact hi (Fin.ext (by simp; omega))
          have hne3 : i.castSucc.1 ≠ (Fin.last (m' + 1)).1 + 1 := by
            simp only [Fin.val_last, Fin.val_castSucc]; omega
          simp only [hi, hermiteMassMatrixUnit, Matrix.of_apply, hne1, hne2, hne3, ↓reduceIte,
            mul_zero, zero_mul, add_zero]
      have hcol_last : ∀ j : Fin (m' + 1),
          (v (Fin.last (m' + 1), 0) *
              hermiteMassMatrixUnit (m' + 1 + 1) (Fin.last (m' + 1), 0) (j.castSucc, 0) *
              v (j.castSucc, 0) +
            v (Fin.last (m' + 1), 0) *
              hermiteMassMatrixUnit (m' + 1 + 1) (Fin.last (m' + 1), 0) (j.castSucc, 1) *
              v (j.castSucc, 1) +
            v (Fin.last (m' + 1), 1) *
              hermiteMassMatrixUnit (m' + 1 + 1) (Fin.last (m' + 1), 1) (j.castSucc, 0) *
              v (j.castSucc, 0) +
            v (Fin.last (m' + 1), 1) *
              hermiteMassMatrixUnit (m' + 1 + 1) (Fin.last (m' + 1), 1) (j.castSucc, 1) *
              v (j.castSucc, 1)) =
          if j = Fin.last m' then
            (9 / 70) * v ((Fin.last m').castSucc, 0) * v (Fin.last (m' + 1), 0) +
              (13 / 420) * v ((Fin.last m').castSucc, 0) * v (Fin.last (m' + 1), 1) -
              (13 / 420) * v ((Fin.last m').castSucc, 1) * v (Fin.last (m' + 1), 0) -
              (1 / 140) * v ((Fin.last m').castSucc, 1) * v (Fin.last (m' + 1), 1)
          else 0 := fun j ↦ by
        by_cases hj : j = Fin.last m'
        · subst hj
          have h1 : (Fin.last m').castSucc = (⟨m', by omega⟩ : Fin (m' + 1 + 1)) := by ext; simp
          have h2 : Fin.last (m' + 1) = (⟨m' + 1, by omega⟩ : Fin (m' + 1 + 1)) := by ext; simp
          rw [h1, h2]
          simp only [↓reduceIte, hermiteMassMatrixUnit_adj_symm, hermiteBlockB, Matrix.of_apply]
          norm_num
          ring
        · have hne1 : Fin.last (m' + 1) ≠ j.castSucc := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          have hne2 : j.castSucc.1 ≠ (Fin.last (m' + 1)).1 + 1 := by
            simp only [Fin.val_last, Fin.val_castSucc]; omega
          have hne3 : (Fin.last (m' + 1)).1 ≠ j.castSucc.1 + 1 := by
            simp only [Fin.val_last, Fin.val_castSucc]
            intro h; exact hj (Fin.ext (by simp; omega))
          simp only [hj, hermiteMassMatrixUnit, Matrix.of_apply, hne1, hne2, hne3, ↓reduceIte,
            mul_zero, zero_mul, add_zero]
      have hsum_row :
          (∑ i : Fin (m' + 1),
            (v (i.castSucc, 0) *
                hermiteMassMatrixUnit (m' + 1 + 1) (i.castSucc, 0) (Fin.last (m' + 1), 0) *
                v (Fin.last (m' + 1), 0) +
              v (i.castSucc, 0) *
                hermiteMassMatrixUnit (m' + 1 + 1) (i.castSucc, 0) (Fin.last (m' + 1), 1) *
                v (Fin.last (m' + 1), 1) +
              v (i.castSucc, 1) *
                hermiteMassMatrixUnit (m' + 1 + 1) (i.castSucc, 1) (Fin.last (m' + 1), 0) *
                v (Fin.last (m' + 1), 0) +
              v (i.castSucc, 1) *
                hermiteMassMatrixUnit (m' + 1 + 1) (i.castSucc, 1) (Fin.last (m' + 1), 1) *
                v (Fin.last (m' + 1), 1))) =
          (9 / 70) * v ((Fin.last m').castSucc, 0) * v (Fin.last (m' + 1), 0) +
            (13 / 420) * v ((Fin.last m').castSucc, 0) * v (Fin.last (m' + 1), 1) -
            (13 / 420) * v ((Fin.last m').castSucc, 1) * v (Fin.last (m' + 1), 0) -
            (1 / 140) * v ((Fin.last m').castSucc, 1) * v (Fin.last (m' + 1), 1) := by
        rw [Finset.sum_congr rfl fun i _ ↦ hrow_last i, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      have hsum_col :
          (∑ j : Fin (m' + 1),
            (v (Fin.last (m' + 1), 0) *
                hermiteMassMatrixUnit (m' + 1 + 1) (Fin.last (m' + 1), 0) (j.castSucc, 0) *
                v (j.castSucc, 0) +
              v (Fin.last (m' + 1), 0) *
                hermiteMassMatrixUnit (m' + 1 + 1) (Fin.last (m' + 1), 0) (j.castSucc, 1) *
                v (j.castSucc, 1) +
              v (Fin.last (m' + 1), 1) *
                hermiteMassMatrixUnit (m' + 1 + 1) (Fin.last (m' + 1), 1) (j.castSucc, 0) *
                v (j.castSucc, 0) +
              v (Fin.last (m' + 1), 1) *
                hermiteMassMatrixUnit (m' + 1 + 1) (Fin.last (m' + 1), 1) (j.castSucc, 1) *
                v (j.castSucc, 1))) =
          (9 / 70) * v ((Fin.last m').castSucc, 0) * v (Fin.last (m' + 1), 0) +
            (13 / 420) * v ((Fin.last m').castSucc, 0) * v (Fin.last (m' + 1), 1) -
            (13 / 420) * v ((Fin.last m').castSucc, 1) * v (Fin.last (m' + 1), 0) -
            (1 / 140) * v ((Fin.last m').castSucc, 1) * v (Fin.last (m' + 1), 1) := by
        rw [Finset.sum_congr rfl fun j _ ↦ hcol_last j, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      have hsub_sum :
          (∑ i : Fin (m' + 1),
            ((∑ j : Fin (m' + 1),
              (v (i.castSucc, 0) *
                  hermiteMassMatrixUnit (m' + 1 + 1) (i.castSucc, 0) (j.castSucc, 0) *
                  v (j.castSucc, 0) +
                v (i.castSucc, 0) *
                  hermiteMassMatrixUnit (m' + 1 + 1) (i.castSucc, 0) (j.castSucc, 1) *
                  v (j.castSucc, 1))) +
             ∑ j : Fin (m' + 1),
              (v (i.castSucc, 1) *
                  hermiteMassMatrixUnit (m' + 1 + 1) (i.castSucc, 1) (j.castSucc, 0) *
                  v (j.castSucc, 0) +
                v (i.castSucc, 1) *
                  hermiteMassMatrixUnit (m' + 1 + 1) (i.castSucc, 1) (j.castSucc, 1) *
                  v (j.castSucc, 1)))) =
          v' ⬝ᵥ (hermiteMassMatrixUnit (m' + 1) *ᵥ v') := by
        rw [hquad']
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_ <;>
          simp only [v', hsub]
      have hquad_split :
          (∑ i : Fin (m' + 1 + 1),
            ((∑ j : Fin (m' + 1 + 1),
              (v (i, 0) * hermiteMassMatrixUnit (m' + 1 + 1) (i, 0) (j, 0) * v (j, 0) +
                v (i, 0) * hermiteMassMatrixUnit (m' + 1 + 1) (i, 0) (j, 1) * v (j, 1))) +
             ∑ j : Fin (m' + 1 + 1),
              (v (i, 1) * hermiteMassMatrixUnit (m' + 1 + 1) (i, 1) (j, 0) * v (j, 0) +
                v (i, 1) * hermiteMassMatrixUnit (m' + 1 + 1) (i, 1) (j, 1) * v (j, 1)))) =
          (∑ i : Fin (m' + 1),
            ((∑ j : Fin (m' + 1),
              (v (i.castSucc, 0) *
                  hermiteMassMatrixUnit (m' + 1 + 1) (i.castSucc, 0) (j.castSucc, 0) *
                  v (j.castSucc, 0) +
                v (i.castSucc, 0) *
                  hermiteMassMatrixUnit (m' + 1 + 1) (i.castSucc, 0) (j.castSucc, 1) *
                  v (j.castSucc, 1))) +
             ∑ j : Fin (m' + 1),
              (v (i.castSucc, 1) *
                  hermiteMassMatrixUnit (m' + 1 + 1) (i.castSucc, 1) (j.castSucc, 0) *
                  v (j.castSucc, 0) +
                v (i.castSucc, 1) *
                  hermiteMassMatrixUnit (m' + 1 + 1) (i.castSucc, 1) (j.castSucc, 1) *
                  v (j.castSucc, 1)))) +
          (∑ i : Fin (m' + 1),
            (v (i.castSucc, 0) *
                hermiteMassMatrixUnit (m' + 1 + 1) (i.castSucc, 0) (Fin.last (m' + 1), 0) *
                v (Fin.last (m' + 1), 0) +
              v (i.castSucc, 0) *
                hermiteMassMatrixUnit (m' + 1 + 1) (i.castSucc, 0) (Fin.last (m' + 1), 1) *
                v (Fin.last (m' + 1), 1) +
              v (i.castSucc, 1) *
                hermiteMassMatrixUnit (m' + 1 + 1) (i.castSucc, 1) (Fin.last (m' + 1), 0) *
                v (Fin.last (m' + 1), 0) +
              v (i.castSucc, 1) *
                hermiteMassMatrixUnit (m' + 1 + 1) (i.castSucc, 1) (Fin.last (m' + 1), 1) *
                v (Fin.last (m' + 1), 1))) +
          (∑ j : Fin (m' + 1),
            (v (Fin.last (m' + 1), 0) *
                hermiteMassMatrixUnit (m' + 1 + 1) (Fin.last (m' + 1), 0) (j.castSucc, 0) *
                v (j.castSucc, 0) +
              v (Fin.last (m' + 1), 0) *
                hermiteMassMatrixUnit (m' + 1 + 1) (Fin.last (m' + 1), 0) (j.castSucc, 1) *
                v (j.castSucc, 1) +
              v (Fin.last (m' + 1), 1) *
                hermiteMassMatrixUnit (m' + 1 + 1) (Fin.last (m' + 1), 1) (j.castSucc, 0) *
                v (j.castSucc, 0) +
              v (Fin.last (m' + 1), 1) *
                hermiteMassMatrixUnit (m' + 1 + 1) (Fin.last (m' + 1), 1) (j.castSucc, 1) *
                v (j.castSucc, 1))) +
          (v (Fin.last (m' + 1), 0) *
              hermiteMassMatrixUnit (m' + 1 + 1) (Fin.last (m' + 1), 0) (Fin.last (m' + 1), 0) *
              v (Fin.last (m' + 1), 0) +
            v (Fin.last (m' + 1), 0) *
              hermiteMassMatrixUnit (m' + 1 + 1) (Fin.last (m' + 1), 0) (Fin.last (m' + 1), 1) *
              v (Fin.last (m' + 1), 1) +
            v (Fin.last (m' + 1), 1) *
              hermiteMassMatrixUnit (m' + 1 + 1) (Fin.last (m' + 1), 1) (Fin.last (m' + 1), 0) *
              v (Fin.last (m' + 1), 0) +
            v (Fin.last (m' + 1), 1) *
              hermiteMassMatrixUnit (m' + 1 + 1) (Fin.last (m' + 1), 1) (Fin.last (m' + 1), 1) *
              v (Fin.last (m' + 1), 1)) := by
        rw [Fin.sum_univ_castSucc]
        have hS : ∀ i : Fin (m' + 1),
            ((∑ j : Fin (m' + 1 + 1),
              (v (i.castSucc, 0) * hermiteMassMatrixUnit (m' + 1 + 1) (i.castSucc, 0) (j, 0) *
                  v (j, 0) +
                v (i.castSucc, 0) * hermiteMassMatrixUnit (m' + 1 + 1) (i.castSucc, 0) (j, 1) *
                  v (j, 1))) +
             ∑ j : Fin (m' + 1 + 1),
              (v (i.castSucc, 1) * hermiteMassMatrixUnit (m' + 1 + 1) (i.castSucc, 1) (j, 0) *
                  v (j, 0) +
                v (i.castSucc, 1) * hermiteMassMatrixUnit (m' + 1 + 1) (i.castSucc, 1) (j, 1) *
                  v (j, 1))) =
            (((∑ j : Fin (m' + 1),
              (v (i.castSucc, 0) *
                  hermiteMassMatrixUnit (m' + 1 + 1) (i.castSucc, 0) (j.castSucc, 0) *
                  v (j.castSucc, 0) +
                v (i.castSucc, 0) *
                  hermiteMassMatrixUnit (m' + 1 + 1) (i.castSucc, 0) (j.castSucc, 1) *
                  v (j.castSucc, 1))) +
              (v (i.castSucc, 0) *
                  hermiteMassMatrixUnit (m' + 1 + 1) (i.castSucc, 0) (Fin.last (m' + 1), 0) *
                  v (Fin.last (m' + 1), 0) +
                v (i.castSucc, 0) *
                  hermiteMassMatrixUnit (m' + 1 + 1) (i.castSucc, 0) (Fin.last (m' + 1), 1) *
                  v (Fin.last (m' + 1), 1))) +
             ((∑ j : Fin (m' + 1),
              (v (i.castSucc, 1) *
                  hermiteMassMatrixUnit (m' + 1 + 1) (i.castSucc, 1) (j.castSucc, 0) *
                  v (j.castSucc, 0) +
                v (i.castSucc, 1) *
                  hermiteMassMatrixUnit (m' + 1 + 1) (i.castSucc, 1) (j.castSucc, 1) *
                  v (j.castSucc, 1))) +
              (v (i.castSucc, 1) *
                  hermiteMassMatrixUnit (m' + 1 + 1) (i.castSucc, 1) (Fin.last (m' + 1), 0) *
                  v (Fin.last (m' + 1), 0) +
                v (i.castSucc, 1) *
                  hermiteMassMatrixUnit (m' + 1 + 1) (i.castSucc, 1) (Fin.last (m' + 1), 1) *
                  v (Fin.last (m' + 1), 1)))) := fun i ↦ by
          congr 1 <;> exact Fin.sum_univ_castSucc _
        have hT0 :
            (∑ j : Fin (m' + 1 + 1),
              (v (Fin.last (m' + 1), 0) *
                  hermiteMassMatrixUnit (m' + 1 + 1) (Fin.last (m' + 1), 0) (j, 0) *
                  v (j, 0) +
                v (Fin.last (m' + 1), 0) *
                  hermiteMassMatrixUnit (m' + 1 + 1) (Fin.last (m' + 1), 0) (j, 1) *
                  v (j, 1))) =
            (∑ j : Fin (m' + 1),
              (v (Fin.last (m' + 1), 0) *
                  hermiteMassMatrixUnit (m' + 1 + 1) (Fin.last (m' + 1), 0) (j.castSucc, 0) *
                  v (j.castSucc, 0) +
                v (Fin.last (m' + 1), 0) *
                  hermiteMassMatrixUnit (m' + 1 + 1) (Fin.last (m' + 1), 0) (j.castSucc, 1) *
                  v (j.castSucc, 1))) +
            (v (Fin.last (m' + 1), 0) *
                hermiteMassMatrixUnit (m' + 1 + 1) (Fin.last (m' + 1), 0) (Fin.last (m' + 1), 0) *
                v (Fin.last (m' + 1), 0) +
              v (Fin.last (m' + 1), 0) *
                hermiteMassMatrixUnit (m' + 1 + 1) (Fin.last (m' + 1), 0) (Fin.last (m' + 1), 1) *
                v (Fin.last (m' + 1), 1)) :=
          Fin.sum_univ_castSucc _
        have hT1 :
            (∑ j : Fin (m' + 1 + 1),
              (v (Fin.last (m' + 1), 1) *
                  hermiteMassMatrixUnit (m' + 1 + 1) (Fin.last (m' + 1), 1) (j, 0) *
                  v (j, 0) +
                v (Fin.last (m' + 1), 1) *
                  hermiteMassMatrixUnit (m' + 1 + 1) (Fin.last (m' + 1), 1) (j, 1) *
                  v (j, 1))) =
            (∑ j : Fin (m' + 1),
              (v (Fin.last (m' + 1), 1) *
                  hermiteMassMatrixUnit (m' + 1 + 1) (Fin.last (m' + 1), 1) (j.castSucc, 0) *
                  v (j.castSucc, 0) +
                v (Fin.last (m' + 1), 1) *
                  hermiteMassMatrixUnit (m' + 1 + 1) (Fin.last (m' + 1), 1) (j.castSucc, 1) *
                  v (j.castSucc, 1))) +
            (v (Fin.last (m' + 1), 1) *
                hermiteMassMatrixUnit (m' + 1 + 1) (Fin.last (m' + 1), 1) (Fin.last (m' + 1), 0) *
                v (Fin.last (m' + 1), 0) +
              v (Fin.last (m' + 1), 1) *
                hermiteMassMatrixUnit (m' + 1 + 1) (Fin.last (m' + 1), 1) (Fin.last (m' + 1), 1) *
                v (Fin.last (m' + 1), 1)) :=
          Fin.sum_univ_castSucc _
        simp_rw [hS]
        rw [hT0, hT1]
        simp only [Finset.sum_add_distrib]
        ring
      rw [hquad_split, hsub_sum, hsum_row, hsum_col, hdiag_last]
      conv_rhs => arg 2; exact Fin.sum_univ_castSucc _
      have hfin_last :
          (⟨(Fin.last m').1, by omega⟩ : Fin (m' + 1 + 1)) = (Fin.last m').castSucc := rfl
      have hfin_last1 :
          (⟨(Fin.last m').1 + 1, by omega⟩ : Fin (m' + 1 + 1)) = Fin.last (m' + 1) := by
        ext; simp
      rw [hfin_last, hfin_last1]
      have hrange_eq : ∑ k : Fin m',
          (54 * v (⟨k.castSucc.1, by omega⟩, 0) * v (⟨k.castSucc.1 + 1, by omega⟩, 0) +
            13 * (v (⟨k.castSucc.1, by omega⟩, 0) * v (⟨k.castSucc.1 + 1, by omega⟩, 1) -
              v (⟨k.castSucc.1, by omega⟩, 1) * v (⟨k.castSucc.1 + 1, by omega⟩, 0)) -
            3 * v (⟨k.castSucc.1, by omega⟩, 1) * v (⟨k.castSucc.1 + 1, by omega⟩, 1)) =
          ∑ k : Fin (m' + 1 - 1),
          (54 * v' (⟨k.1, by omega⟩, 0) * v' (⟨k.1 + 1, by omega⟩, 0) +
            13 * (v' (⟨k.1, by omega⟩, 0) * v' (⟨k.1 + 1, by omega⟩, 1) -
              v' (⟨k.1, by omega⟩, 1) * v' (⟨k.1 + 1, by omega⟩, 0)) -
            3 * v' (⟨k.1, by omega⟩, 1) * v' (⟨k.1 + 1, by omega⟩, 1)) := rfl
      rw [hrange_eq]
      linarith [ih']

private lemma dotProduct_prod_finTwo {n : ℕ} (v : Fin n × Fin 2 → ℝ) :
    v ⬝ᵥ v = ∑ k : Fin n, (v (k, 0) ^ 2 + v (k, 1) ^ 2) := by
  simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, sq]

private lemma sum_edge_endpoints_succ (m : ℕ) (f : Fin (m + 2) → ℝ) :
    (∑ k : Fin (m + 1), (f ⟨k.1, by omega⟩ + f ⟨k.1 + 1, by omega⟩)) =
      2 * (∑ k : Fin (m + 2), f k) - f ⟨0, by omega⟩ - f ⟨m + 1, by omega⟩ := by
  induction m with
  | zero =>
    simp [Fin.sum_univ_two]; ring
  | succ m ih =>
    have ih' := ih (fun k ↦ f ⟨k.1, by omega⟩)
    rw [Fin.sum_univ_castSucc]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    have hlast : f (Fin.last (m + 1 + 1)) = f ⟨m + 1 + 1, by omega⟩ := rfl
    rw [hlast]
    simp only [Fin.val_castSucc, Fin.val_last] at ih' ⊢
    rw [ih']
    have hsum : (∑ i : Fin (m + 1 + 1), f i.castSucc) =
        ∑ k : Fin (m + 1 + 1), f ⟨k.1, by omega⟩ := rfl
    rw [hsum]
    ring

private lemma sum_edge_diff_succ (m : ℕ) (f : Fin (m + 2) → ℝ) :
    (∑ k : Fin (m + 1), (f ⟨k.1, by omega⟩ - f ⟨k.1 + 1, by omega⟩)) =
      f ⟨0, by omega⟩ - f ⟨m + 1, by omega⟩ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih (fun k ↦ f ⟨k.1, by omega⟩)
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last] at ih' ⊢
    rw [ih']
    ring

private lemma rayleigh_hermiteMassMatrixUnit_bounds_ge_two (m : ℕ)
    (v : Fin (m + 2) × Fin 2 → ℝ) :
    (1 / 210 : ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (hermiteMassMatrixUnit (m + 2) *ᵥ v) ∧
      v ⬝ᵥ (hermiteMassMatrixUnit (m + 2) *ᵥ v) ≤ v ⬝ᵥ v := by
  let x : Fin (m + 2) → ℝ := fun k ↦ v (k, 0)
  let y : Fin (m + 2) → ℝ := fun k ↦ v (k, 1)
  have hQ : 210 * (v ⬝ᵥ (hermiteMassMatrixUnit (m + 2) *ᵥ v)) =
      156 * (∑ k : Fin (m + 2), x k ^ 2) + 4 * (∑ k : Fin (m + 2), y k ^ 2) +
        ∑ k : Fin (m + 1),
          (54 * x ⟨k.1, by omega⟩ * x ⟨k.1 + 1, by omega⟩ +
            13 * (x ⟨k.1, by omega⟩ * y ⟨k.1 + 1, by omega⟩ -
              y ⟨k.1, by omega⟩ * x ⟨k.1 + 1, by omega⟩) -
            3 * y ⟨k.1, by omega⟩ * y ⟨k.1 + 1, by omega⟩) := by
    have h0 := quadForm_hermiteMassMatrixUnit_two_hundred_ten (m + 2) v
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h0
    exact h0
  have hvv : v ⬝ᵥ v = (∑ k : Fin (m + 2), x k ^ 2) + ∑ k : Fin (m + 2), y k ^ 2 := by
    have h0 := dotProduct_prod_finTwo v
    rw [Finset.sum_add_distrib] at h0
    exact h0
  have hsum_x2 := sum_edge_endpoints_succ m (fun k ↦ x k ^ 2)
  have hsum_y2 := sum_edge_endpoints_succ m (fun k ↦ y k ^ 2)
  have hsum_xy := sum_edge_diff_succ m (fun k ↦ x k * y k)
  have hlow_edge : 0 ≤ ∑ k : Fin (m + 1),
      (42 * (x ⟨k.1, by omega⟩ + x ⟨k.1 + 1, by omega⟩) ^ 2 -
        13 * (x ⟨k.1, by omega⟩ + x ⟨k.1 + 1, by omega⟩) *
          (y ⟨k.1, by omega⟩ - y ⟨k.1 + 1, by omega⟩) +
        (3 / 2) * (y ⟨k.1, by omega⟩ - y ⟨k.1 + 1, by omega⟩) ^ 2 +
        15 * (x ⟨k.1, by omega⟩ - x ⟨k.1 + 1, by omega⟩) ^ 2) := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    set u := x ⟨k.1, by omega⟩ + x ⟨k.1 + 1, by omega⟩
    set w := y ⟨k.1, by omega⟩ - y ⟨k.1 + 1, by omega⟩
    have h1 : 0 ≤ 42 * u ^ 2 - 13 * u * w + (3 / 2) * w ^ 2 := by
      nlinarith [sq_nonneg (84 * u - 13 * w), sq_nonneg w]
    linarith [sq_nonneg (x ⟨k.1, by omega⟩ - x ⟨k.1 + 1, by omega⟩)]
  have hlow_ep0 : 0 ≤ 50 * x ⟨0, by omega⟩ ^ 2 +
      13 * x ⟨0, by omega⟩ * y ⟨0, by omega⟩ + y ⟨0, by omega⟩ ^ 2 := by
    nlinarith [sq_nonneg (100 * x ⟨0, by omega⟩ + 13 * y ⟨0, by omega⟩),
      sq_nonneg (y ⟨0, by omega⟩)]
  have hlow_ep1 : 0 ≤ 50 * x ⟨m + 1, by omega⟩ ^ 2 -
      13 * x ⟨m + 1, by omega⟩ * y ⟨m + 1, by omega⟩ + y ⟨m + 1, by omega⟩ ^ 2 := by
    nlinarith [sq_nonneg (100 * x ⟨m + 1, by omega⟩ - 13 * y ⟨m + 1, by omega⟩),
      sq_nonneg (y ⟨m + 1, by omega⟩)]
  have hlow_rest : 0 ≤ (1 / 2) * y ⟨0, by omega⟩ ^ 2 + (1 / 2) * y ⟨m + 1, by omega⟩ ^ 2 +
      7 * x ⟨0, by omega⟩ ^ 2 + 7 * x ⟨m + 1, by omega⟩ ^ 2 +
      ∑ k : Fin (m + 2), 41 * x k ^ 2 := by
    have : 0 ≤ ∑ k : Fin (m + 2), 41 * x k ^ 2 := Finset.sum_nonneg fun k _ ↦ by positivity
    linarith [sq_nonneg (y ⟨0, by omega⟩), sq_nonneg (y ⟨m + 1, by omega⟩),
      sq_nonneg (x ⟨0, by omega⟩), sq_nonneg (x ⟨m + 1, by omega⟩)]
  have hlow_term : (∑ k : Fin (m + 1),
      (42 * (x ⟨k.1, by omega⟩ + x ⟨k.1 + 1, by omega⟩) ^ 2 -
        13 * (x ⟨k.1, by omega⟩ + x ⟨k.1 + 1, by omega⟩) *
          (y ⟨k.1, by omega⟩ - y ⟨k.1 + 1, by omega⟩) +
        (3 / 2) * (y ⟨k.1, by omega⟩ - y ⟨k.1 + 1, by omega⟩) ^ 2 +
        15 * (x ⟨k.1, by omega⟩ - x ⟨k.1 + 1, by omega⟩) ^ 2)) =
      57 * (∑ k : Fin (m + 1), (x ⟨k.1, by omega⟩ ^ 2 + x ⟨k.1 + 1, by omega⟩ ^ 2)) +
      (3 / 2) * (∑ k : Fin (m + 1), (y ⟨k.1, by omega⟩ ^ 2 + y ⟨k.1 + 1, by omega⟩ ^ 2)) -
      13 * (∑ k : Fin (m + 1),
        (x ⟨k.1, by omega⟩ * y ⟨k.1, by omega⟩ - x ⟨k.1 + 1, by omega⟩ * y ⟨k.1 + 1, by omega⟩)) +
      ∑ k : Fin (m + 1),
        (54 * x ⟨k.1, by omega⟩ * x ⟨k.1 + 1, by omega⟩ +
          13 * (x ⟨k.1, by omega⟩ * y ⟨k.1 + 1, by omega⟩ -
            y ⟨k.1, by omega⟩ * x ⟨k.1 + 1, by omega⟩) -
          3 * y ⟨k.1, by omega⟩ * y ⟨k.1 + 1, by omega⟩) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum41 : (∑ k : Fin (m + 2), 41 * x k ^ 2) = 41 * ∑ k : Fin (m + 2), x k ^ 2 := by
    rw [Finset.mul_sum]
  have hup_edge : 0 ≤ ∑ k : Fin (m + 1),
      (27 * (x ⟨k.1, by omega⟩ - x ⟨k.1 + 1, by omega⟩) ^ 2 -
        13 * (x ⟨k.1, by omega⟩ - x ⟨k.1 + 1, by omega⟩) *
          (y ⟨k.1, by omega⟩ + y ⟨k.1 + 1, by omega⟩) +
        (7 / 4) * (y ⟨k.1, by omega⟩ + y ⟨k.1 + 1, by omega⟩) ^ 2 +
        (1 / 4) * (y ⟨k.1, by omega⟩ - y ⟨k.1 + 1, by omega⟩) ^ 2) := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    set u := x ⟨k.1, by omega⟩ - x ⟨k.1 + 1, by omega⟩
    set w := y ⟨k.1, by omega⟩ + y ⟨k.1 + 1, by omega⟩
    have h1 : 0 ≤ 27 * u ^ 2 - 13 * u * w + (7 / 4) * w ^ 2 := by
      nlinarith [sq_nonneg (54 * u - 13 * w), sq_nonneg w]
    linarith [sq_nonneg (y ⟨k.1, by omega⟩ - y ⟨k.1 + 1, by omega⟩)]
  have hup_ep0 : 0 ≤ 27 * x ⟨0, by omega⟩ ^ 2 +
      13 * x ⟨0, by omega⟩ * y ⟨0, by omega⟩ + 2 * y ⟨0, by omega⟩ ^ 2 := by
    nlinarith [sq_nonneg (54 * x ⟨0, by omega⟩ + 13 * y ⟨0, by omega⟩),
      sq_nonneg (y ⟨0, by omega⟩)]
  have hup_ep1 : 0 ≤ 27 * x ⟨m + 1, by omega⟩ ^ 2 -
      13 * x ⟨m + 1, by omega⟩ * y ⟨m + 1, by omega⟩ + 2 * y ⟨m + 1, by omega⟩ ^ 2 := by
    nlinarith [sq_nonneg (54 * x ⟨m + 1, by omega⟩ - 13 * y ⟨m + 1, by omega⟩),
      sq_nonneg (y ⟨m + 1, by omega⟩)]
  have hup_rest : 0 ≤ ∑ k : Fin (m + 2), 202 * y k ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ by positivity
  have hup_term : (∑ k : Fin (m + 1),
      (27 * (x ⟨k.1, by omega⟩ - x ⟨k.1 + 1, by omega⟩) ^ 2 -
        13 * (x ⟨k.1, by omega⟩ - x ⟨k.1 + 1, by omega⟩) *
          (y ⟨k.1, by omega⟩ + y ⟨k.1 + 1, by omega⟩) +
        (7 / 4) * (y ⟨k.1, by omega⟩ + y ⟨k.1 + 1, by omega⟩) ^ 2 +
        (1 / 4) * (y ⟨k.1, by omega⟩ - y ⟨k.1 + 1, by omega⟩) ^ 2)) =
      27 * (∑ k : Fin (m + 1), (x ⟨k.1, by omega⟩ ^ 2 + x ⟨k.1 + 1, by omega⟩ ^ 2)) +
      2 * (∑ k : Fin (m + 1), (y ⟨k.1, by omega⟩ ^ 2 + y ⟨k.1 + 1, by omega⟩ ^ 2)) -
      13 * (∑ k : Fin (m + 1),
        (x ⟨k.1, by omega⟩ * y ⟨k.1, by omega⟩ - x ⟨k.1 + 1, by omega⟩ * y ⟨k.1 + 1, by omega⟩)) -
      ∑ k : Fin (m + 1),
        (54 * x ⟨k.1, by omega⟩ * x ⟨k.1 + 1, by omega⟩ +
          13 * (x ⟨k.1, by omega⟩ * y ⟨k.1 + 1, by omega⟩ -
            y ⟨k.1, by omega⟩ * x ⟨k.1 + 1, by omega⟩) -
          3 * y ⟨k.1, by omega⟩ * y ⟨k.1 + 1, by omega⟩) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum202 : (∑ k : Fin (m + 2), 202 * y k ^ 2) = 202 * ∑ k : Fin (m + 2), y k ^ 2 := by
    rw [Finset.mul_sum]
  set Q := v ⬝ᵥ (hermiteMassMatrixUnit (m + 2) *ᵥ v)
  set V2 := v ⬝ᵥ v
  set Sx := ∑ k : Fin (m + 2), x k ^ 2
  set Sy := ∑ k : Fin (m + 2), y k ^ 2
  set a0 := x ⟨0, by omega⟩
  set a1 := x ⟨m + 1, by omega⟩
  set b0 := y ⟨0, by omega⟩
  set b1 := y ⟨m + 1, by omega⟩
  set Ex := ∑ k : Fin (m + 1), (x ⟨k.1, by omega⟩ ^ 2 + x ⟨k.1 + 1, by omega⟩ ^ 2)
  set Ey := ∑ k : Fin (m + 1), (y ⟨k.1, by omega⟩ ^ 2 + y ⟨k.1 + 1, by omega⟩ ^ 2)
  set Exy := ∑ k : Fin (m + 1),
    (x ⟨k.1, by omega⟩ * y ⟨k.1, by omega⟩ - x ⟨k.1 + 1, by omega⟩ * y ⟨k.1 + 1, by omega⟩)
  set Cross := ∑ k : Fin (m + 1),
    (54 * x ⟨k.1, by omega⟩ * x ⟨k.1 + 1, by omega⟩ +
      13 * (x ⟨k.1, by omega⟩ * y ⟨k.1 + 1, by omega⟩ -
        y ⟨k.1, by omega⟩ * x ⟨k.1 + 1, by omega⟩) -
      3 * y ⟨k.1, by omega⟩ * y ⟨k.1 + 1, by omega⟩)
  set LowE := ∑ k : Fin (m + 1),
    (42 * (x ⟨k.1, by omega⟩ + x ⟨k.1 + 1, by omega⟩) ^ 2 -
      13 * (x ⟨k.1, by omega⟩ + x ⟨k.1 + 1, by omega⟩) *
        (y ⟨k.1, by omega⟩ - y ⟨k.1 + 1, by omega⟩) +
      (3 / 2) * (y ⟨k.1, by omega⟩ - y ⟨k.1 + 1, by omega⟩) ^ 2 +
      15 * (x ⟨k.1, by omega⟩ - x ⟨k.1 + 1, by omega⟩) ^ 2)
  set UpE := ∑ k : Fin (m + 1),
    (27 * (x ⟨k.1, by omega⟩ - x ⟨k.1 + 1, by omega⟩) ^ 2 -
      13 * (x ⟨k.1, by omega⟩ - x ⟨k.1 + 1, by omega⟩) *
        (y ⟨k.1, by omega⟩ + y ⟨k.1 + 1, by omega⟩) +
      (7 / 4) * (y ⟨k.1, by omega⟩ + y ⟨k.1 + 1, by omega⟩) ^ 2 +
      (1 / 4) * (y ⟨k.1, by omega⟩ - y ⟨k.1 + 1, by omega⟩) ^ 2)
  set S41 := ∑ k : Fin (m + 2), 41 * x k ^ 2
  set S202 := ∑ k : Fin (m + 2), 202 * y k ^ 2
  clear_value x y Q V2 Sx Sy a0 a1 b0 b1 Ex Ey Exy Cross LowE UpE S41 S202
  constructor <;> linarith

private lemma quadForm_hermiteMassMatrixUnit_two_hundred_ten_one
    (v : Fin 1 × Fin 2 → ℝ) :
    210 * (v ⬝ᵥ (hermiteMassMatrixUnit 1 *ᵥ v)) =
      156 * v (0, 0) ^ 2 + 4 * v (0, 1) ^ 2 := by
  have hQ := quadForm_hermiteMassMatrixUnit_two_hundred_ten 1 v
  have hemp : (∑ k : Fin (1 - 1),
      (54 * v (⟨k.1, by omega⟩, 0) * v (⟨k.1 + 1, by omega⟩, 0) +
        13 * (v (⟨k.1, by omega⟩, 0) * v (⟨k.1 + 1, by omega⟩, 1) -
          v (⟨k.1, by omega⟩, 1) * v (⟨k.1 + 1, by omega⟩, 0)) -
        3 * v (⟨k.1, by omega⟩, 1) * v (⟨k.1 + 1, by omega⟩, 1))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ Fin.elim0 k
  rw [hemp, add_zero] at hQ
  simpa only [Fin.sum_univ_one] using hQ

/-- Uniform Rayleigh spectral bounds `(1 / 210) ‖v‖² ≤ vᵀ M₀ v ≤ ‖v‖²` for all `n` and `v`. -/
theorem rayleigh_hermiteMassMatrixUnit_bounds (n : ℕ) (v : Fin n × Fin 2 → ℝ) :
    (1 / 210 : ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (hermiteMassMatrixUnit n *ᵥ v) ∧
      v ⬝ᵥ (hermiteMassMatrixUnit n *ᵥ v) ≤ v ⬝ᵥ v := by
  rcases n with _ | _ | m
  · simp
  · have hQ := quadForm_hermiteMassMatrixUnit_two_hundred_ten_one v
    have hvv : v ⬝ᵥ v = v (0, 0) ^ 2 + v (0, 1) ^ 2 := by
      simp [dotProduct, Fintype.sum_prod_type, sq]
    constructor <;> linarith [sq_nonneg (v (0, 0)), sq_nonneg (v (0, 1))]
  · exact rayleigh_hermiteMassMatrixUnit_bounds_ge_two m v

/-- Positive definiteness of `hermiteMassMatrix n` for all `n`. -/
theorem posDef_hermiteMassMatrix (n : ℕ) : (hermiteMassMatrix n).PosDef := by
  refine ⟨isSymm_hermiteMassMatrix n, fun x hx ↦ ?_⟩
  have hx0 : 0 < (x : Fin n × Fin 2 → ℝ) ⬝ᵥ (x : Fin n × Fin 2 → ℝ) := by
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _)
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr (Finsupp.mem_support_iff.mp hi)⟩
  have hlow := (rayleigh_hermiteMassMatrixUnit_bounds n x).1
  have hsum_eq : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * hermiteMassMatrix n i j * xj) =
      hermiteMeshStep n * ((x : Fin n × Fin 2 → ℝ) ⬝ᵥ
        (hermiteMassMatrixUnit n *ᵥ (x : Fin n × Fin 2 → ℝ))) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    conv_lhs => arg 2; ext i; rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [star_trivial, hermiteMassMatrix, Matrix.smul_apply, smul_eq_mul, dotProduct,
      Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_eq]
  exact mul_pos (hermiteMeshStep_pos n) (by linarith)

private lemma isSymm_maxEigenvalue_le_of_dotProduct_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) {C : ℝ}
    (hC : ∀ v : ι → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ C * (v ⬝ᵥ v)) :
    Matrix.IsSymm.maxEigenvalue hA ≤ C := by
  classical
  rw [Matrix.IsSymm.maxEigenvalue_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨i, rfl⟩
  let hH := Matrix.isHermitian_iff_isSymm.mpr hA
  let v : ι → ℝ := hH.eigenvectorBasis i
  have hv_norm : v ⬝ᵥ v = 1 := by
    have hn := hH.eigenvectorBasis.orthonormal.1 i
    have hn2 : ‖hH.eigenvectorBasis i‖ ^ 2 = 1 := by rw [hn]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at hn2
    simpa [v, dotProduct, Real.norm_eq_abs, sq] using hn2
  have hv_mul : A *ᵥ v = hH.eigenvalues i • v := hH.mulVec_eigenvectorBasis i
  have h1 := hC v
  rw [hv_mul, dotProduct_smul, smul_eq_mul, hv_norm, mul_one, mul_one] at h1
  exact h1

private lemma le_isSymm_minEigenvalue_of_le_dotProduct {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) {c : ℝ}
    (hc : ∀ v : ι → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)) :
    c ≤ Matrix.IsSymm.minEigenvalue hA := by
  classical
  rw [Matrix.IsSymm.minEigenvalue_def]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨i, rfl⟩
  let hH := Matrix.isHermitian_iff_isSymm.mpr hA
  let v : ι → ℝ := hH.eigenvectorBasis i
  have hv_norm : v ⬝ᵥ v = 1 := by
    have hn := hH.eigenvectorBasis.orthonormal.1 i
    have hn2 : ‖hH.eigenvectorBasis i‖ ^ 2 = 1 := by rw [hn]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at hn2
    simpa [v, dotProduct, Real.norm_eq_abs, sq] using hn2
  have hv_mul : A *ᵥ v = hH.eigenvalues i • v := hH.mulVec_eigenvectorBasis i
  have h1 := hc v
  rw [hv_mul, dotProduct_smul, smul_eq_mul, hv_norm, mul_one, mul_one] at h1
  exact h1

/-- **Repaired Proposition 5.1 (`prop:condM`)**: for EVERY `n : ℕ`, the cubic Hermite mass matrix
`M = hermiteMassMatrix n` satisfies `κ₂(M) ≤ 210` (independent of `n`). -/
theorem prop_condM_repaired (n : ℕ) : (hermiteMassMatrix n).l2CondNumber ≤ 210 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · open scoped Matrix.Norms.L2Operator in
    have h0 : ‖(0 : Matrix (Fin 0 × Fin 2) (Fin 0 × Fin 2) ℝ)‖ = 0 := norm_zero
    rw [Matrix.l2CondNumber_def, Subsingleton.elim (hermiteMassMatrix 0) 0, h0, zero_mul]
    norm_num
  · have hne : Nonempty (Fin n × Fin 2) := ⟨(⟨0, hn⟩, 0)⟩
    have hpos : (hermiteMassMatrix n).PosDef := posDef_hermiteMassMatrix n
    have hstep := hermiteMeshStep_pos n
    have hmax : Matrix.IsSymm.maxEigenvalue (Matrix.PosDef.isHermitian hpos).isSymm ≤
        hermiteMeshStep n := by
      refine isSymm_maxEigenvalue_le_of_dotProduct_le _ fun v ↦ ?_
      have hup := (rayleigh_hermiteMassMatrixUnit_bounds n v).2
      have hquad : v ⬝ᵥ (hermiteMassMatrix n *ᵥ v) =
          hermiteMeshStep n * (v ⬝ᵥ (hermiteMassMatrixUnit n *ᵥ v)) := by
        simp [hermiteMassMatrix, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [hquad]
      exact mul_le_mul_of_nonneg_left hup hstep.le
    have hmin : (1 / 210 : ℝ) * hermiteMeshStep n ≤
        Matrix.IsSymm.minEigenvalue (Matrix.PosDef.isHermitian hpos).isSymm := by
      refine le_isSymm_minEigenvalue_of_le_dotProduct _ fun v ↦ ?_
      have hlow := (rayleigh_hermiteMassMatrixUnit_bounds n v).1
      have hquad : v ⬝ᵥ (hermiteMassMatrix n *ᵥ v) =
          hermiteMeshStep n * (v ⬝ᵥ (hermiteMassMatrixUnit n *ᵥ v)) := by
        simp [hermiteMassMatrix, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [hquad]
      calc
        (1 / 210 : ℝ) * hermiteMeshStep n * (v ⬝ᵥ v) =
            hermiteMeshStep n * ((1 / 210 : ℝ) * (v ⬝ᵥ v)) := by ring
        _ ≤ hermiteMeshStep n * (v ⬝ᵥ (hermiteMassMatrixUnit n *ᵥ v)) :=
            mul_le_mul_of_nonneg_left hlow hstep.le
    have hmin_pos : 0 < Matrix.IsSymm.minEigenvalue (Matrix.PosDef.isHermitian hpos).isSymm := by
      linarith
    rw [Matrix.l2CondNumber_def, hpos.l2_opNorm_eq_maxEigenvalue,
      hpos.l2_opNorm_inv_eq_inv_isSymm_minEigenvalue, ← div_eq_mul_inv, div_le_iff₀ hmin_pos]
    linarith

/-- At `n = 1` (single interior mesh node), `κ₂(M₁) = (26/35) / (2/105) = 39`. -/
theorem l2CondNumber_hermiteMassMatrix_one : (hermiteMassMatrix 1).l2CondNumber = 39 := by
  have hpos : (hermiteMassMatrix 1).PosDef := posDef_hermiteMassMatrix 1
  have hstep : hermiteMeshStep 1 = 1 := by unfold hermiteMeshStep; norm_num
  have hmax_le : Matrix.IsSymm.maxEigenvalue (Matrix.PosDef.isHermitian hpos).isSymm ≤ 26 / 35 := by
    refine isSymm_maxEigenvalue_le_of_dotProduct_le _ fun v ↦ ?_
    have hq := quadForm_hermiteMassMatrixUnit_two_hundred_ten_one v
    have hv := dotProduct_prod_finTwo v
    simp only [Fin.sum_univ_one] at hv
    have hquad : v ⬝ᵥ (hermiteMassMatrix 1 *ᵥ v) = v ⬝ᵥ (hermiteMassMatrixUnit 1 *ᵥ v) := by
      simp [hermiteMassMatrix, hstep]
    rw [hquad, hv]
    linarith [sq_nonneg (v (0, 1))]
  have hmax_ge : (26 / 35 : ℝ) ≤
      Matrix.IsSymm.maxEigenvalue (Matrix.PosDef.isHermitian hpos).isSymm := by
    let e0 : Fin 1 × Fin 2 → ℝ := fun p ↦ if p = (0, 0) then 1 else 0
    have h := Matrix.IsSymm.dotProduct_mulVec_le_maxEigenvalue_mul
      (Matrix.PosDef.isHermitian hpos).isSymm e0
    have he0 : e0 ⬝ᵥ e0 = 1 := by
      simp [e0, dotProduct]
    have hq : e0 ⬝ᵥ (hermiteMassMatrix 1 *ᵥ e0) = 26 / 35 := by
      simp [e0, hermiteMassMatrix, hermiteMassMatrixUnit, hermiteBlockA, hstep, dotProduct,
        Matrix.mulVec, Fintype.sum_prod_type]
    rw [hq, he0, mul_one] at h
    exact h
  have hmin_ge : (2 / 105 : ℝ) ≤
      Matrix.IsSymm.minEigenvalue (Matrix.PosDef.isHermitian hpos).isSymm := by
    refine le_isSymm_minEigenvalue_of_le_dotProduct _ fun v ↦ ?_
    have hq := quadForm_hermiteMassMatrixUnit_two_hundred_ten_one v
    have hv := dotProduct_prod_finTwo v
    simp only [Fin.sum_univ_one] at hv
    have hquad : v ⬝ᵥ (hermiteMassMatrix 1 *ᵥ v) = v ⬝ᵥ (hermiteMassMatrixUnit 1 *ᵥ v) := by
      simp [hermiteMassMatrix, hstep]
    rw [hquad, hv]
    linarith [sq_nonneg (v (0, 0))]
  have hmin_le : Matrix.IsSymm.minEigenvalue (Matrix.PosDef.isHermitian hpos).isSymm ≤ 2 / 105 := by
    let e1 : Fin 1 × Fin 2 → ℝ := fun p ↦ if p = (0, 1) then 1 else 0
    have h := Matrix.IsSymm.minEigenvalue_mul_dotProduct_le
      (Matrix.PosDef.isHermitian hpos).isSymm e1
    have he1 : e1 ⬝ᵥ e1 = 1 := by
      simp [e1, dotProduct]
    have hq : e1 ⬝ᵥ (hermiteMassMatrix 1 *ᵥ e1) = 2 / 105 := by
      simp [e1, hermiteMassMatrix, hermiteMassMatrixUnit, hermiteBlockA, hstep, dotProduct,
        Matrix.mulVec, Fintype.sum_prod_type]
    rw [hq, he1, mul_one] at h
    exact h
  rw [Matrix.l2CondNumber_def, hpos.l2_opNorm_eq_maxEigenvalue,
    hpos.l2_opNorm_inv_eq_inv_isSymm_minEigenvalue, ← div_eq_mul_inv,
    le_antisymm hmax_le hmax_ge, le_antisymm hmin_le hmin_ge]
  norm_num

end HermiteMassMatrix

/-! ### 3. Section 5.2 Erratum (`prop:condM`) -/

section PropCondMErratum

/-- The constant `δ = (3 + √(13 / 3)) / 8` defined in `prop:condM` (`main_plain.tex` line 1626). -/
noncomputable def claimedDeltaPropCondM : ℝ := (3 + Real.sqrt (13 / 3)) / 8

/-- Explicit Rayleigh-quotient lower bound `(210 n - 54) / (n + 3) ≤ κ₂(M_n)` for every `n ≥ 1`,
obtained from constant-value and constant-slope test vectors. -/
theorem rayleigh_lowerBound_l2CondNumber_hermiteMassMatrix {n : ℕ} (hn : 1 ≤ n) :
    ((210 * (n : ℝ) - 54) / ((n : ℝ) + 3)) ≤ (hermiteMassMatrix n).l2CondNumber := by
  have hne : Nonempty (Fin n × Fin 2) := ⟨(⟨0, hn⟩, 0)⟩
  have hpos : (hermiteMassMatrix n).PosDef := posDef_hermiteMassMatrix n
  have hstep := hermiteMeshStep_pos n
  let v0 : Fin n × Fin 2 → ℝ := fun p ↦ if p.2 = 0 then 1 else 0
  let v1 : Fin n × Fin 2 → ℝ := fun p ↦ if p.2 = 1 then 1 else 0
  have hv0_norm : v0 ⬝ᵥ v0 = (n : ℝ) := by
    simp [v0, dotProduct, Fintype.sum_prod_type]
  have hv1_norm : v1 ⬝ᵥ v1 = (n : ℝ) := by
    simp [v1, dotProduct, Fintype.sum_prod_type]
  have hv0_q : v0 ⬝ᵥ (hermiteMassMatrix n *ᵥ v0) =
      hermiteMeshStep n * ((210 * (n : ℝ) - 54) / 210) := by
    have hq := quadForm_hermiteMassMatrixUnit_two_hundred_ten n v0
    simp only [v0, ↓reduceIte, Fin.isValue, one_ne_zero, mul_one, one_pow, mul_zero,
      zero_pow (show 2 ≠ 0 by omega), add_zero, sub_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hq
    rw [Nat.cast_sub hn, Nat.cast_one] at hq
    have hquad : v0 ⬝ᵥ (hermiteMassMatrix n *ᵥ v0) =
        hermiteMeshStep n * (v0 ⬝ᵥ (hermiteMassMatrixUnit n *ᵥ v0)) := by
      simp [hermiteMassMatrix, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hquad, show v0 ⬝ᵥ (hermiteMassMatrixUnit n *ᵥ v0) = (210 * (n : ℝ) - 54) / 210 by linarith]
  have hv1_q : v1 ⬝ᵥ (hermiteMassMatrix n *ᵥ v1) =
      hermiteMeshStep n * (((n : ℝ) + 3) / 210) := by
    have hq := quadForm_hermiteMassMatrixUnit_two_hundred_ten n v1
    simp only [v1, ↓reduceIte, Fin.isValue, zero_ne_one, mul_one, one_pow, mul_zero,
      zero_pow (show 2 ≠ 0 by omega), zero_add, sub_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hq
    rw [Nat.cast_sub hn, Nat.cast_one] at hq
    have hquad : v1 ⬝ᵥ (hermiteMassMatrix n *ᵥ v1) =
        hermiteMeshStep n * (v1 ⬝ᵥ (hermiteMassMatrixUnit n *ᵥ v1)) := by
      simp [hermiteMassMatrix, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hquad, show v1 ⬝ᵥ (hermiteMassMatrixUnit n *ᵥ v1) = ((n : ℝ) + 3) / 210 by linarith]
  have hmax0 := Matrix.IsSymm.dotProduct_mulVec_le_maxEigenvalue_mul
    (Matrix.PosDef.isHermitian hpos).isSymm v0
  have hmin0 := Matrix.IsSymm.minEigenvalue_mul_dotProduct_le
    (Matrix.PosDef.isHermitian hpos).isSymm v1
  rw [hv0_q, hv0_norm] at hmax0
  rw [hv1_q, hv1_norm] at hmin0
  have hmin_pos : 0 < Matrix.IsSymm.minEigenvalue (Matrix.PosDef.isHermitian hpos).isSymm :=
    Matrix.PosDef.isSymm_minEigenvalue_pos hpos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmax : hermiteMeshStep n * ((210 * (n : ℝ) - 54) / 210) / (n : ℝ) ≤
      Matrix.IsSymm.maxEigenvalue (Matrix.PosDef.isHermitian hpos).isSymm := by
    rw [div_le_iff₀ hn_pos]; linarith
  have hmin : Matrix.IsSymm.minEigenvalue (Matrix.PosDef.isHermitian hpos).isSymm ≤
      hermiteMeshStep n * (((n : ℝ) + 3) / 210) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]; linarith
  have hden_pos : 0 < hermiteMeshStep n * (((n : ℝ) + 3) / 210) / (n : ℝ) := by positivity
  have hnum_nonneg : 0 ≤ hermiteMeshStep n * ((210 * (n : ℝ) - 54) / 210) / (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    exact div_nonneg (mul_nonneg hstep.le (div_nonneg (by linarith) (by norm_num))) hn_pos.le
  rw [Matrix.l2CondNumber_def, hpos.l2_opNorm_eq_maxEigenvalue,
    hpos.l2_opNorm_inv_eq_inv_isSymm_minEigenvalue, ← div_eq_mul_inv]
  calc
    (210 * (n : ℝ) - 54) / ((n : ℝ) + 3) =
        (hermiteMeshStep n * ((210 * (n : ℝ) - 54) / 210) / (n : ℝ)) /
          (hermiteMeshStep n * (((n : ℝ) + 3) / 210) / (n : ℝ)) := by
      have hst : hermiteMeshStep n ≠ 0 := hstep.ne'
      have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hn3 : (n : ℝ) + 3 ≠ 0 := by linarith
      field_simp [hst, hn0, hn3]
    _ ≤ Matrix.IsSymm.maxEigenvalue (Matrix.PosDef.isHermitian hpos).isSymm /
          Matrix.IsSymm.minEigenvalue (Matrix.PosDef.isHermitian hpos).isSymm :=
      div_le_div₀ (le_trans hnum_nonneg hmax) hmax hmin_pos hmin

/-- **Section 5.2 Erratum (`prop:condM`, line 1625)**: at `n = 17` (and all `n ≥ 17`), the
cubic Hermite mass matrix `M` satisfies `κ₂(M) > 39 * (1 + δ) / (1 - δ)`, directly refuting
Proposition 5.1 (`prop:condM`). -/
theorem erratum_prop_condM_gt :
    39 * ((1 + claimedDeltaPropCondM) / (1 - claimedDeltaPropCondM)) <
      (hermiteMassMatrix 17).l2CondNumber := by
  have hlow := rayleigh_lowerBound_l2CondNumber_hermiteMassMatrix (n := 17) (by omega)
  norm_num at hlow
  have hsqrt : Real.sqrt (13 / 3) < 20817 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hdelta : claimedDeltaPropCondM < (3 + 20817 / 10000) / 8 := by
    unfold claimedDeltaPropCondM; linarith
  have h1m : 0 < 1 - claimedDeltaPropCondM := by linarith
  have hnum : 39 * (1 + claimedDeltaPropCondM) < (879 / 5) * (1 - claimedDeltaPropCondM) := by
    linarith
  have hlt : 39 * ((1 + claimedDeltaPropCondM) / (1 - claimedDeltaPropCondM)) < 879 / 5 := by
    rw [mul_div_assoc', div_lt_iff₀ h1m]
    exact hnum
  linarith

end PropCondMErratum

end Papers.arxiv_2105_07963
