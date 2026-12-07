module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Marquette, C. Quesne, "Algebraic
   construction of associated functions of nondiagonalizable models with anharmonic oscillator
   complex interaction", arXiv:2111.01617 (v1), https://arxiv.org/abs/2111.01617. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01617.PolarMoments
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Polynomial-Gaussian Subspace, Polar Linearity, and Eigenstate Pairings

This module sets up the polynomial-Gaussian function space `P(z, \bar z) \Psi_0(z)` for arbitrary
polynomial potentials `F(\bar z)` and complex parameters `a` with `0 < a.re`, proves full
bilinearity of `polarBilinear` on this space, and computes the exact norms and orthogonality
relations for all eigenstates `\Psi_{n,0}` (Section 3.1 of `arXiv:2111.01617v3`).

## Main declarations

- `Papers.«arxiv-2111.01617».evalBivar`, `Papers.«arxiv-2111.01617».IsPolyGaussian`:
  bivariate polynomial evaluation in `(z, \bar z)` and closure of `P(z, \bar z) \Psi_0(z)` under
  linear operations, Wirtinger derivations, ladder operators, `hamiltonianOp`, and `p2TOp`.
- `Papers.«arxiv-2111.01617».IsPolarIntegrable`,
  `Papers.«arxiv-2111.01617».polarIntegral_add`, `Papers.«arxiv-2111.01617».polarIntegral_smul`:
  iterated polar integrability predicate and linearity of `polarIntegral`.
- `Papers.«arxiv-2111.01617».polarBilinear_add_left`,
  `Papers.«arxiv-2111.01617».polarBilinear_smul_left`,
  `Papers.«arxiv-2111.01617».polarBilinear_sum_left`: full bilinearity of `polarBilinear` on
  polynomial-Gaussian functions.
- `Papers.«arxiv-2111.01617».polarBilinear_psiEig_psiEig`,
  `Papers.«arxiv-2111.01617».polarBilinear_psiEig_self`,
  `Papers.«arxiv-2111.01617».polarPairing_psiEig_self`: exact ground-state norm and
  self-orthogonality of excited eigenstates (`n ≥ 1`).

## Source correspondence

- `main.tex`, Section 3.1 (`\label{eq:sp}`).
-/

public section

namespace Papers.arxiv_2111_01617

open Complex Polynomial MeasureTheory
open scoped ComplexConjugate Topology Real

/-! ### Bivariate polynomial evaluation and polynomial-Gaussian closure -/

/-- Evaluation of a bivariate polynomial in `(z, \bar z)` inside `SmoothPlane`. -/
noncomputable def evalBivar (P : MvPolynomial (Fin 2) ℂ) : SmoothPlane :=
  MvPolynomial.aeval ![zCoord, zBarCoord] P

lemma evalBivar_def (P : MvPolynomial (Fin 2) ℂ) :
    evalBivar P = MvPolynomial.aeval ![zCoord, zBarCoord] P := by rfl

@[simp] lemma evalBivar_zero : evalBivar 0 = 0 := map_zero _
@[simp] lemma evalBivar_one : evalBivar 1 = 1 := map_one _
@[simp] lemma evalBivar_add (P Q : MvPolynomial (Fin 2) ℂ) :
    evalBivar (P + Q) = evalBivar P + evalBivar Q := map_add _ P Q
@[simp] lemma evalBivar_sub (P Q : MvPolynomial (Fin 2) ℂ) :
    evalBivar (P - Q) = evalBivar P - evalBivar Q := map_sub _ P Q
@[simp] lemma evalBivar_neg (P : MvPolynomial (Fin 2) ℂ) :
    evalBivar (-P) = -evalBivar P := map_neg _ P
@[simp] lemma evalBivar_mul (P Q : MvPolynomial (Fin 2) ℂ) :
    evalBivar (P * Q) = evalBivar P * evalBivar Q := map_mul _ P Q
@[simp] lemma evalBivar_smul (c : ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    evalBivar (c • P) = c • evalBivar P := map_smul _ c P
@[simp] lemma evalBivar_pow (P : MvPolynomial (Fin 2) ℂ) (n : ℕ) :
    evalBivar (P ^ n) = evalBivar P ^ n := map_pow _ P n
@[simp] lemma evalBivar_C (c : ℂ) :
    evalBivar (MvPolynomial.C c) = algebraMap ℂ SmoothPlane c := AlgHom.commutes _ c
@[simp] lemma evalBivar_X_zero : evalBivar (MvPolynomial.X 0) = zCoord := by
  simp [evalBivar]
@[simp] lemma evalBivar_X_one : evalBivar (MvPolynomial.X 1) = zBarCoord := by
  simp [evalBivar]

lemma evalBivar_monomial (d : Fin 2 →₀ ℕ) (c : ℂ) :
    evalBivar (MvPolynomial.monomial d c) = c • (zCoord ^ d 0 * zBarCoord ^ d 1) := by
  have hd : MvPolynomial.monomial d c =
      c • (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1) := by
    ext e
    simp only [MvPolynomial.coeff_monomial, MvPolynomial.coeff_smul, smul_eq_mul]
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial]
    have heq : Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) = d := by
      ext i
      fin_cases i <;> simp
    rw [heq]
    by_cases h : d = e <;> simp [h]
  rw [hd, evalBivar_smul, evalBivar_mul]
  simp only [evalBivar_pow, evalBivar_X_zero, evalBivar_X_one]

/-- Predicate classifying smooth planar functions of the form `P(z, \bar z) \Psi_0(z)`. -/
def IsPolyGaussian (a : ℂ) (F : Polynomial ℂ) (f : SmoothPlane) : Prop :=
  ∃ P : MvPolynomial (Fin 2) ℂ, f = evalBivar P * psiZero a F

lemma isPolyGaussian_iff (a : ℂ) (F : Polynomial ℂ) (f : SmoothPlane) :
    IsPolyGaussian a F f ↔ ∃ P : MvPolynomial (Fin 2) ℂ, f = evalBivar P * psiZero a F :=
  Iff.rfl

lemma isPolyGaussian_zero (a : ℂ) (F : Polynomial ℂ) : IsPolyGaussian a F 0 :=
  ⟨0, by simp⟩

lemma isPolyGaussian_add {a : ℂ} {F : Polynomial ℂ} {f g : SmoothPlane}
    (hf : IsPolyGaussian a F f) (hg : IsPolyGaussian a F g) : IsPolyGaussian a F (f + g) := by
  rcases hf with ⟨P, rfl⟩
  rcases hg with ⟨Q, rfl⟩
  exact ⟨P + Q, by rw [evalBivar_add, add_mul]⟩

lemma isPolyGaussian_sub {a : ℂ} {F : Polynomial ℂ} {f g : SmoothPlane}
    (hf : IsPolyGaussian a F f) (hg : IsPolyGaussian a F g) : IsPolyGaussian a F (f - g) := by
  rcases hf with ⟨P, rfl⟩
  rcases hg with ⟨Q, rfl⟩
  exact ⟨P - Q, by rw [evalBivar_sub, sub_mul]⟩

lemma isPolyGaussian_neg {a : ℂ} {F : Polynomial ℂ} {f : SmoothPlane}
    (hf : IsPolyGaussian a F f) : IsPolyGaussian a F (-f) := by
  rcases hf with ⟨P, rfl⟩
  exact ⟨-P, by rw [evalBivar_neg, neg_mul]⟩

lemma isPolyGaussian_smul {a : ℂ} {F : Polynomial ℂ} (c : ℂ) {f : SmoothPlane}
    (hf : IsPolyGaussian a F f) : IsPolyGaussian a F (c • f) := by
  rcases hf with ⟨P, rfl⟩
  exact ⟨c • P, by rw [evalBivar_smul, smul_mul_assoc]⟩

lemma isPolyGaussian_sum {ι : Type*} (s : Finset ι) (a : ℂ) (F : Polynomial ℂ)
    (f : ι → SmoothPlane) (hf : ∀ i ∈ s, IsPolyGaussian a F (f i)) :
    IsPolyGaussian a F (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isPolyGaussian_zero a F
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact isPolyGaussian_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

lemma isPolyGaussian_psiZero (a : ℂ) (F : Polynomial ℂ) :
    IsPolyGaussian a F (psiZero a F) :=
  ⟨1, by simp⟩

lemma isPolyGaussian_psiEig (a : ℂ) (F : Polynomial ℂ) (c : ℂ) (n : ℕ) :
    IsPolyGaussian a F (psiEig a F c n) :=
  ⟨c • MvPolynomial.X 1 ^ n, by
    ext z
    simp [psiEig_apply, mul_assoc]⟩

private lemma polyZBar_eq_evalBivar (Q : Polynomial ℂ) :
    ∃ R : MvPolynomial (Fin 2) ℂ, polyZBar Q = evalBivar R := by
  refine ⟨Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1) Q, ?_⟩
  ext z
  rw [polyZBar_apply]
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add, evalBivar_add, SmoothPlane.coe_add, hp, hq,
      Polynomial.eval_add]
  | monomial n c =>
    simp [Polynomial.eval₂_monomial]

lemma isPolyGaussian_mul_evalBivar {a : ℂ} {F : Polynomial ℂ} (R : MvPolynomial (Fin 2) ℂ)
    {f : SmoothPlane} (hf : IsPolyGaussian a F f) :
    IsPolyGaussian a F (evalBivar R * f) := by
  rcases hf with ⟨P, rfl⟩
  exact ⟨R * P, by rw [evalBivar_mul, mul_assoc]⟩

lemma isPolyGaussian_dz {a : ℂ} {F : Polynomial ℂ} {f : SmoothPlane}
    (hf : IsPolyGaussian a F f) : IsPolyGaussian a F (dz f) := by
  rcases hf with ⟨P, rfl⟩
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [evalBivar_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Derivation.map_smul, dz_psiZero]
    exact isPolyGaussian_smul c (isPolyGaussian_neg (isPolyGaussian_smul a (by
      simpa using isPolyGaussian_mul_evalBivar (MvPolynomial.X 1) (isPolyGaussian_psiZero a F))))
  | add P Q hP hQ =>
    rw [evalBivar_add, add_mul, map_add]
    exact isPolyGaussian_add hP hQ
  | mul_X P i hP =>
    rw [evalBivar_mul, mul_comm (evalBivar P), mul_assoc, Derivation.leibniz]
    simp only [smul_eq_mul]
    have hi : dz (evalBivar (MvPolynomial.X i)) = 0 ∨ dz (evalBivar (MvPolynomial.X i)) = 1 := by
      fin_cases i
      · right; simp
      · left; simp
    refine isPolyGaussian_add (isPolyGaussian_mul_evalBivar (MvPolynomial.X i) hP) ?_
    rcases hi with h0 | h1
    · rw [h0, mul_zero]
      exact isPolyGaussian_zero a F
    · rw [h1, mul_one]
      exact ⟨P, rfl⟩

lemma isPolyGaussian_dzBar {a : ℂ} {F : Polynomial ℂ} {f : SmoothPlane}
    (hf : IsPolyGaussian a F f) : IsPolyGaussian a F (dzBar f) := by
  rcases hf with ⟨P, rfl⟩
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [evalBivar_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Derivation.map_smul, dzBar_psiZero]
    obtain ⟨R, hR⟩ := polyZBar_eq_evalBivar (Polynomial.derivative F)
    rw [hR, sub_mul]
    refine isPolyGaussian_smul c (isPolyGaussian_sub ?_ ?_)
    · rw [← neg_smul, smul_mul_assoc]
      exact isPolyGaussian_smul (-a) (by
        simpa using isPolyGaussian_mul_evalBivar (MvPolynomial.X 0) (isPolyGaussian_psiZero a F))
    · exact isPolyGaussian_mul_evalBivar R (isPolyGaussian_psiZero a F)
  | add P Q hP hQ =>
    rw [evalBivar_add, add_mul, map_add]
    exact isPolyGaussian_add hP hQ
  | mul_X P i hP =>
    rw [evalBivar_mul, mul_comm (evalBivar P), mul_assoc, Derivation.leibniz]
    simp only [smul_eq_mul]
    have hi : dzBar (evalBivar (MvPolynomial.X i)) = 0 ∨
        dzBar (evalBivar (MvPolynomial.X i)) = 1 := by
      fin_cases i
      · left; simp
      · right; simp
    refine isPolyGaussian_add (isPolyGaussian_mul_evalBivar (MvPolynomial.X i) hP) ?_
    rcases hi with h0 | h1
    · rw [h0, mul_zero]
      exact isPolyGaussian_zero a F
    · rw [h1, mul_one]
      exact ⟨P, rfl⟩

lemma isPolyGaussian_apOp {a : ℂ} {F : Polynomial ℂ} {f : SmoothPlane}
    (hf : IsPolyGaussian a F f) : IsPolyGaussian a F (apOp a f) := by
  rw [apOp_apply]
  exact isPolyGaussian_sub (isPolyGaussian_dz hf)
    (isPolyGaussian_smul a (by simpa using isPolyGaussian_mul_evalBivar (MvPolynomial.X 1) hf))

lemma isPolyGaussian_amOp {a : ℂ} {F : Polynomial ℂ} {f : SmoothPlane}
    (hf : IsPolyGaussian a F f) : IsPolyGaussian a F (amOp a f) := by
  rw [amOp_apply]
  exact isPolyGaussian_add (isPolyGaussian_dz hf)
    (isPolyGaussian_smul a (by simpa using isPolyGaussian_mul_evalBivar (MvPolynomial.X 1) hf))

lemma isPolyGaussian_bpOp {a : ℂ} {F : Polynomial ℂ} {f : SmoothPlane}
    (hf : IsPolyGaussian a F f) : IsPolyGaussian a F (bpOp a F f) := by
  rw [bpOp_apply]
  obtain ⟨R, hR⟩ := polyZBar_eq_evalBivar (Polynomial.derivative F)
  rw [hR]
  exact isPolyGaussian_sub
    (isPolyGaussian_sub (isPolyGaussian_dzBar hf)
      (isPolyGaussian_smul a (by simpa using isPolyGaussian_mul_evalBivar (MvPolynomial.X 0) hf)))
    (isPolyGaussian_mul_evalBivar R hf)

lemma isPolyGaussian_bmOp {a : ℂ} {F : Polynomial ℂ} {f : SmoothPlane}
    (hf : IsPolyGaussian a F f) : IsPolyGaussian a F (bmOp a F f) := by
  rw [bmOp_apply]
  obtain ⟨R, hR⟩ := polyZBar_eq_evalBivar (Polynomial.derivative F)
  rw [hR]
  exact isPolyGaussian_add
    (isPolyGaussian_add (isPolyGaussian_dzBar hf)
      (isPolyGaussian_smul a (by simpa using isPolyGaussian_mul_evalBivar (MvPolynomial.X 0) hf)))
    (isPolyGaussian_mul_evalBivar R hf)

lemma isPolyGaussian_apOp_pow {a : ℂ} {F : Polynomial ℂ} (k : ℕ) {f : SmoothPlane}
    (hf : IsPolyGaussian a F f) : IsPolyGaussian a F ((apOp a ^ k) f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact isPolyGaussian_apOp ih

lemma isPolyGaussian_bpOp_pow {a : ℂ} {F : Polynomial ℂ} (k : ℕ) {f : SmoothPlane}
    (hf : IsPolyGaussian a F f) : IsPolyGaussian a F ((bpOp a F ^ k) f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact isPolyGaussian_bpOp ih

lemma isPolyGaussian_hamiltonianOp {a : ℂ} {F : Polynomial ℂ} {f : SmoothPlane}
    (hf : IsPolyGaussian a F f) : IsPolyGaussian a F (hamiltonianOp a F f) := by
  rw [hamiltonianOp_eq_ladder_algebra]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, one_apply_eq_self]
  exact isPolyGaussian_add
    (isPolyGaussian_smul (-2)
      (isPolyGaussian_add (isPolyGaussian_apOp (isPolyGaussian_bmOp hf))
        (isPolyGaussian_bpOp (isPolyGaussian_amOp hf))))
    (isPolyGaussian_smul (4 * a) hf)

lemma isPolyGaussian_p2TOp {a : ℂ} {F : Polynomial ℂ} (ha : a.im = 0)
    (hF : ∀ k, (F.coeff k).im = 0) {f : SmoothPlane} (hf : IsPolyGaussian a F f) :
    IsPolyGaussian a F (p2TOp f) := by
  rcases hf with ⟨P, rfl⟩
  have hpsi : p2TOp (psiZero a F) = psiZero a F := by
    simpa [psiEig_zero] using p2TOp_psiEig ha hF (by simp : (1 : ℂ).im = 0) 0
  rw [p2TOp_mul, hpsi]
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [evalBivar_monomial, p2TOp_smul, p2TOp_mul,
      show p2TOp (zCoord ^ d 0) = zCoord ^ d 0 from by ext z; simp,
      show p2TOp (zBarCoord ^ d 1) = zBarCoord ^ d 1 from by ext z; simp,
      smul_mul_assoc]
    exact isPolyGaussian_smul (conj c) ⟨MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1, by simp⟩
  | add P Q hP hQ =>
    rw [evalBivar_add, p2TOp_add, add_mul]
    exact isPolyGaussian_add hP hQ

/-! ### Iterated polar integrability and bilinearity of `polarBilinear` -/

/-- Iterated polar integrability predicate: angular `IntervalIntegrable` on `(-π)..π` for every
`r > 0` and radial `IntegrableOn` on `(0, ∞)`. -/
structure IsPolarIntegrable (φ : ℂ → ℂ) : Prop where
  /-- Angular slice `θ ↦ φ (r exp(iθ))` is interval integrable on `[-π, π]` for each `r > 0`. -/
  ang : ∀ r : ℝ, 0 < r →
    IntervalIntegrable (fun θ : ℝ ↦ φ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
      volume (-Real.pi) Real.pi
  /-- Radial integral `r ↦ r * ∫ θ in (-π)..π, φ (r exp(iθ))` is integrable on `(0, ∞)`. -/
  rad : IntegrableOn (fun r : ℝ ↦
      (r : ℂ) * ∫ θ in (-Real.pi)..Real.pi, φ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
    (Set.Ioi 0)

lemma isPolarIntegrable_zero : IsPolarIntegrable (0 : ℂ → ℂ) where
  ang _ _ := Continuous.intervalIntegrable continuous_const _ _
  rad := by simp

lemma isPolarIntegrable_add {φ ψ : ℂ → ℂ} (hφ : IsPolarIntegrable φ)
    (hψ : IsPolarIntegrable ψ) : IsPolarIntegrable (fun z ↦ φ z + ψ z) where
  ang r hr := (hφ.ang r hr).add (hψ.ang r hr)
  rad := by
    have hsum := hφ.rad.add hψ.rad
    refine MeasureTheory.Integrable.congr hsum ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Set.mem_Ioi] at hr
    dsimp only [Pi.add_apply]
    rw [intervalIntegral.integral_add (hφ.ang r hr) (hψ.ang r hr), mul_add]

lemma isPolarIntegrable_smul (c : ℂ) {φ : ℂ → ℂ} (hφ : IsPolarIntegrable φ) :
    IsPolarIntegrable (fun z ↦ c * φ z) where
  ang r hr := (hφ.ang r hr).const_mul c
  rad := by
    have hm := hφ.rad.const_mul c
    refine MeasureTheory.Integrable.congr hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
    rw [intervalIntegral.integral_const_mul]
    ring

/-- Additivity of `polarIntegral` for iterated polar integrable functions. -/
theorem polarIntegral_add {φ ψ : ℂ → ℂ} (hφ : IsPolarIntegrable φ)
    (hψ : IsPolarIntegrable ψ) :
    polarIntegral (fun z ↦ φ z + ψ z) = polarIntegral φ + polarIntegral ψ := by
  simp only [polarIntegral_def]
  have hcongr :
      Set.EqOn
        (fun r : ℝ ↦ (r : ℂ) *
          ∫ θ in (-Real.pi)..Real.pi,
            φ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) +
              ψ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
        (fun r : ℝ ↦
          ((r : ℂ) * ∫ θ in (-Real.pi)..Real.pi,
              φ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) +
            ((r : ℂ) * ∫ θ in (-Real.pi)..Real.pi,
              ψ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
        (Set.Ioi 0) := by
    intro r hr
    rw [Set.mem_Ioi] at hr
    dsimp only
    rw [intervalIntegral.integral_add (hφ.ang r hr) (hψ.ang r hr), mul_add]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr]
  exact MeasureTheory.integral_add hφ.rad hψ.rad

/-- Homogeneity of `polarIntegral` under scalar multiplication. -/
theorem polarIntegral_smul (c : ℂ) (φ : ℂ → ℂ) :
    polarIntegral (fun z ↦ c * φ z) = c * polarIntegral φ := by
  simp only [polarIntegral_def]
  have hcongr :
      Set.EqOn
        (fun r : ℝ ↦ (r : ℂ) *
          ∫ θ in (-Real.pi)..Real.pi, c * φ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
        (fun r : ℝ ↦
          c * ((r : ℂ) * ∫ θ in (-Real.pi)..Real.pi,
            φ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
        (Set.Ioi 0) := by
    intro r _
    dsimp only
    rw [intervalIntegral.integral_const_mul]
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
    MeasureTheory.integral_const_mul]

lemma isPolarIntegrable_monomial_psiZero_sq {a : ℂ} (ha : 0 < a.re) (F : Polynomial ℂ)
    (q p : ℕ) :
    IsPolarIntegrable (fun z ↦ z ^ q * conj z ^ p * (psiZero a F z) ^ 2) where
  ang r _ := by
    have hψ : Continuous (psiZero a F : ℂ → ℂ) := (psiZero a F).contDiff.continuous
    have hz : Continuous (fun θ : ℝ ↦ (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) :=
      continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have hcont : Continuous (fun θ : ℝ ↦
        ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ q *
          (conj ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) ^ p *
          (psiZero a F ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) ^ 2) :=
      ((hz.pow q).mul ((conjCLE.continuous.comp hz).pow p)).mul ((hψ.comp hz).pow 2)
    exact hcont.intervalIntegrable _ _
  rad := by
    have hbase : IntegrableOn (fun r : ℝ ↦ if p ≤ q then
        (2 * (Real.pi : ℂ) * Complex.exp (-2 * F.eval 0) *
          (expTailPoly F (q - p)).coeff (q - p)) *
          ((r : ℂ) ^ (2 * q + 1) * Complex.exp (-(2 * a) * (r : ℂ) ^ 2)) else 0)
        (Set.Ioi 0) := by
      split_ifs
      · exact (integrableOn_Ioi_rpow_mul_cexp_neg_mul_sq (b := 2 * a) (by simp; linarith)
          (2 * q + 1)).const_mul _
      · exact integrableOn_zero
    refine MeasureTheory.Integrable.congr hbase ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Set.mem_Ioi] at hr
    rw [angular_psiZero_sq_integral (a := a) F hr q p]
    split_ifs with hpq
    · have hexp : (-2 : ℂ) * a * (r : ℂ) ^ 2 = -(2 * a) * (r : ℂ) ^ 2 := by ring
      rw [hexp]
      ring
    · simp

lemma isPolarIntegrable_evalBivar_psiZero_sq {a : ℂ} (ha : 0 < a.re) (F : Polynomial ℂ)
    (P : MvPolynomial (Fin 2) ℂ) :
    IsPolarIntegrable (fun z ↦ evalBivar P z * (psiZero a F z) ^ 2) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    have hfun : (fun z : ℂ ↦ evalBivar (MvPolynomial.monomial d c) z * (psiZero a F z) ^ 2) =
        fun z ↦ c * (z ^ d 0 * conj z ^ d 1 * (psiZero a F z) ^ 2) := by
      ext z
      rw [evalBivar_monomial]
      simp [mul_assoc]
    rw [hfun]
    exact isPolarIntegrable_smul c (isPolarIntegrable_monomial_psiZero_sq ha F (d 0) (d 1))
  | add P Q hP hQ =>
    have hfun : (fun z : ℂ ↦ evalBivar (P + Q) z * (psiZero a F z) ^ 2) =
        fun z ↦ evalBivar P z * (psiZero a F z) ^ 2 +
          evalBivar Q z * (psiZero a F z) ^ 2 := by
      ext z
      simp [add_mul]
    rw [hfun]
    exact isPolarIntegrable_add hP hQ

lemma isPolarIntegrable_polyGaussian_mul {a : ℂ} (ha : 0 < a.re) {F : Polynomial ℂ}
    {f g : SmoothPlane} (hf : IsPolyGaussian a F f) (hg : IsPolyGaussian a F g) :
    IsPolarIntegrable (fun z ↦ f z * g z) := by
  rcases hf with ⟨P, rfl⟩
  rcases hg with ⟨Q, rfl⟩
  have hfun : (fun z : ℂ ↦ (evalBivar P * psiZero a F) z * (evalBivar Q * psiZero a F) z) =
      fun z ↦ evalBivar (P * Q) z * (psiZero a F z) ^ 2 := by
    ext z
    simp [sq]
    ring
  rw [hfun]
  exact isPolarIntegrable_evalBivar_psiZero_sq ha F (P * Q)

/-- `polarBilinear` additivity on the left for polynomial-Gaussian states. -/
theorem polarBilinear_add_left {a : ℂ} (ha : 0 < a.re) {F : Polynomial ℂ}
    {f₁ f₂ g : SmoothPlane} (hf₁ : IsPolyGaussian a F f₁) (hf₂ : IsPolyGaussian a F f₂)
    (hg : IsPolyGaussian a F g) :
    polarBilinear (f₁ + f₂) g = polarBilinear f₁ g + polarBilinear f₂ g := by
  simp only [polarBilinear_def, SmoothPlane.coe_add, add_mul]
  exact polarIntegral_add (isPolarIntegrable_polyGaussian_mul ha hf₁ hg)
    (isPolarIntegrable_polyGaussian_mul ha hf₂ hg)

/-- `polarBilinear` additivity on the right for polynomial-Gaussian states. -/
theorem polarBilinear_add_right {a : ℂ} (ha : 0 < a.re) {F : Polynomial ℂ}
    {f g₁ g₂ : SmoothPlane} (hf : IsPolyGaussian a F f) (hg₁ : IsPolyGaussian a F g₁)
    (hg₂ : IsPolyGaussian a F g₂) :
    polarBilinear f (g₁ + g₂) = polarBilinear f g₁ + polarBilinear f g₂ := by
  rw [polarBilinear_symm f (g₁ + g₂), polarBilinear_add_left ha hg₁ hg₂ hf,
    polarBilinear_symm g₁ f, polarBilinear_symm g₂ f]

/-- `polarBilinear` left `ℂ`-linearity (`•`). -/
theorem polarBilinear_smul_left (c : ℂ) (f g : SmoothPlane) :
    polarBilinear (c • f) g = c * polarBilinear f g := by
  simp only [polarBilinear_def, SmoothPlane.coe_smul, mul_assoc]
  exact polarIntegral_smul c _

/-- `polarBilinear` right `ℂ`-linearity (`•`). -/
theorem polarBilinear_smul_right (c : ℂ) (f g : SmoothPlane) :
    polarBilinear f (c • g) = c * polarBilinear f g := by
  rw [polarBilinear_symm f (c • g), polarBilinear_smul_left c g f, polarBilinear_symm g f]

@[simp]
lemma polarBilinear_zero_left (g : SmoothPlane) : polarBilinear 0 g = 0 := by
  simp [polarBilinear_def, polarIntegral_def]

@[simp]
lemma polarBilinear_zero_right (f : SmoothPlane) : polarBilinear f 0 = 0 := by
  simp [polarBilinear_def, polarIntegral_def]

/-- `polarBilinear` subtraction on the left for polynomial-Gaussian states. -/
theorem polarBilinear_sub_left {a : ℂ} (ha : 0 < a.re) {F : Polynomial ℂ}
    {f₁ f₂ g : SmoothPlane} (hf₁ : IsPolyGaussian a F f₁) (hf₂ : IsPolyGaussian a F f₂)
    (hg : IsPolyGaussian a F g) :
    polarBilinear (f₁ - f₂) g = polarBilinear f₁ g - polarBilinear f₂ g := by
  rw [sub_eq_add_neg, polarBilinear_add_left ha hf₁ (isPolyGaussian_neg hf₂) hg,
    show -f₂ = (-1 : ℂ) • f₂ from by ext z; simp,
    polarBilinear_smul_left (-1) f₂ g]
  ring

/-- `polarBilinear` subtraction on the right for polynomial-Gaussian states. -/
theorem polarBilinear_sub_right {a : ℂ} (ha : 0 < a.re) {F : Polynomial ℂ}
    {f g₁ g₂ : SmoothPlane} (hf : IsPolyGaussian a F f) (hg₁ : IsPolyGaussian a F g₁)
    (hg₂ : IsPolyGaussian a F g₂) :
    polarBilinear f (g₁ - g₂) = polarBilinear f g₁ - polarBilinear f g₂ := by
  rw [polarBilinear_symm f (g₁ - g₂), polarBilinear_sub_left ha hg₁ hg₂ hf,
    polarBilinear_symm g₁ f, polarBilinear_symm g₂ f]

/-- `polarBilinear` finite sum on the left for polynomial-Gaussian states. -/
theorem polarBilinear_sum_left {ι : Type*} (s : Finset ι) {a : ℂ} (ha : 0 < a.re)
    {F : Polynomial ℂ} (f : ι → SmoothPlane) (hf : ∀ i ∈ s, IsPolyGaussian a F (f i))
    {g : SmoothPlane} (hg : IsPolyGaussian a F g) :
    polarBilinear (∑ i ∈ s, f i) g = ∑ i ∈ s, polarBilinear (f i) g := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      polarBilinear_add_left ha (hf i (Finset.mem_insert_self i s))
        (isPolyGaussian_sum s a F f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) hg,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- `polarBilinear` finite sum on the right for polynomial-Gaussian states. -/
theorem polarBilinear_sum_right {ι : Type*} (s : Finset ι) {a : ℂ} (ha : 0 < a.re)
    {F : Polynomial ℂ} {f : SmoothPlane} (hf : IsPolyGaussian a F f)
    (g : ι → SmoothPlane) (hg : ∀ i ∈ s, IsPolyGaussian a F (g i)) :
    polarBilinear f (∑ i ∈ s, g i) = ∑ i ∈ s, polarBilinear f (g i) := by
  rw [polarBilinear_symm, polarBilinear_sum_left s ha g hg hf]
  refine Finset.sum_congr rfl fun i _ ↦ polarBilinear_symm _ _

/-! ### Eigenstate orthogonality and ground-state norm -/

/-- Orthogonality and ground-state norm formula for eigenstates `Ψ_{n,0}` under `polarBilinear`. -/
theorem polarBilinear_psiEig_psiEig {a : ℂ} (ha : 0 < a.re) (F : Polynomial ℂ) (c₁ c₂ : ℂ)
    (n₁ n₂ : ℕ) :
    polarBilinear (psiEig a F c₁ n₁) (psiEig a F c₂ n₂) =
      if n₁ + n₂ = 0 then (Real.pi : ℂ) * c₁ * c₂ / (2 * a) * Complex.exp (-2 * F.eval 0)
      else 0 := by
  have hfun : (fun z : ℂ ↦ psiEig a F c₁ n₁ z * psiEig a F c₂ n₂ z) =
      fun z ↦ (c₁ * c₂) * (z ^ 0 * conj z ^ (n₁ + n₂) * (psiZero a F z) ^ 2) := by
    ext z
    simp only [psiEig_apply, pow_zero, one_mul, pow_add, sq]
    ring
  rw [polarBilinear_def, hfun,
    polarIntegral_smul (c₁ * c₂) _,
    polarIntegral_monomial_psiZero_sq ha F 0 (n₁ + n₂)]
  cases h : n₁ + n₂ with
  | zero =>
    simp only [polarMoment_zero_zero, ↓reduceIte]
    ring
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [polarMoment_of_lt a F (Nat.zero_lt_succ k), mul_zero]

/-- Self-orthogonality of excited eigenstates (`n ≥ 1`) under `polarBilinear`. -/
theorem polarBilinear_psiEig_self {a : ℂ} (ha : 0 < a.re) (F : Polynomial ℂ) (c : ℂ) (n : ℕ) :
    polarBilinear (psiEig a F c n) (psiEig a F c n) =
      if n = 0 then (Real.pi : ℂ) * c ^ 2 / (2 * a) * Complex.exp (-2 * F.eval 0) else 0 := by
  rw [polarBilinear_psiEig_psiEig ha F c c n n]
  cases n with
  | zero => simp [sq]; ring
  | succ k => simp

/-- Self-orthogonality of excited eigenstates (`n ≥ 1`) under the `P₂T` polar pairing
`polarPairing` when `a`, `c`, and the coefficients of `F` are real. -/
theorem polarPairing_psiEig_self {a : ℂ} (ha_pos : 0 < a.re) (ha_im : a.im = 0)
    {F : Polynomial ℂ} (hF : ∀ k, (F.coeff k).im = 0) {c : ℂ} (hc : c.im = 0) (n : ℕ) :
    polarPairing (psiEig a F c n) (psiEig a F c n) =
      if n = 0 then (Real.pi : ℂ) * c ^ 2 / (2 * a) * Complex.exp (-2 * F.eval 0) else 0 := by
  rw [polarPairing_eq_polarBilinear_of_p2TOp (p2TOp_psiEig ha_im hF hc n),
    polarBilinear_psiEig_self ha_pos F c n]

end Papers.arxiv_2111_01617
