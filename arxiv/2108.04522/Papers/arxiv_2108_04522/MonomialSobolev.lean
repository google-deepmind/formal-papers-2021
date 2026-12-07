module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Kömbe, S. Bakım, R. Tellioğlu Balekoğlu,
   "Several Weighted Hardy, Hardy-Sobolev-Maz'ya and Related Inequalities", arXiv:2108.04522 (v1),
   https://arxiv.org/abs/2108.04522. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.SharpEuclidean.Profile
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Monomial Weights, Sharp Constants, Polar Integration, and Radial Extremal Bubbles

This module develops the monomial-weight Sobolev objects and radial extremal profiles on open
orthant-type cones in `EuclideanSpace ℝ (Fin n)`:

1. The open cone `monomialDomain A = {x | ∀ i, 0 < A i → 0 < x i}`, the monomial weight
   `monomialWeight A x = ∏ i, |x i| ^ A i`, the effective homogeneous dimension
   `monomialDim A = n + ∑ i, A i`, and the critical and interpolation exponents
   `monomialConjugate` and `monomialInterpExp`.
2. The weighted unit-sphere polar constant `monomialSphereConst`, the exact Cabré--Ros-Oton sharp
   monomial Sobolev constant `monomialSobolevConst`, and the orthant (`p = 2`) and upper half-space
   (`A = (0, ..., 0, p - 1)`) specializations `orthantHomogSobolevConst` and
   `halfSpaceSobolevConst`.
3. Radial spherical-polar integration (`setIntegral_monomialWeight_mul_norm_comp`) and radial
   integrability (`integrableOn_monomialWeight_mul_norm_comp`) on `monomialDomain A` via Fubini's
   theorem on Gaussian moments and `homeomorphUnitSphereProd`.
4. The normalized radial extremal profile `monomialProfile`, Cabré--Ros-Oton's two-parameter bubble
   family `monomialBubble`, and exact attainment of `monomialSobolevConst A p`
   (`monomialBubble_extremal_eq`).

The mass-transport proof of the sharp Cabré--Ros-Oton monomial-weight Sobolev inequality on test
functions and open subdomains is given in `Papers.arxiv_2108_04522.MonomialTransport`.

## Main declarations

* `Papers.arxiv_2108_04522.monomialDomain`: the open cone `{x | ∀ i, 0 < A i → 0 < x i}`.
* `Papers.arxiv_2108_04522.monomialWeight`: the monomial weight `x^A = ∏ i, |x i| ^ A i`.
* `Papers.arxiv_2108_04522.monomialDim`: the effective homogeneous dimension `D = n + ∑ i, A i`.
* `Papers.arxiv_2108_04522.monomialConjugate`, `Papers.arxiv_2108_04522.monomialInterpExp`:
  critical weighted Sobolev exponent `D p / (D - p)` and Hardy--Sobolev interpolation exponent
  `p * ((D - s) / (D - p))`.
* `Papers.arxiv_2108_04522.monomialSphereConst`,
  `Papers.arxiv_2108_04522.monomialSobolevConst`,
  `Papers.arxiv_2108_04522.orthantHomogSobolevConst`,
  `Papers.arxiv_2108_04522.halfSpaceSobolevConst`:
  weighted polar constant `K_A` and exact Cabré--Ros-Oton sharp constants.
* `Papers.arxiv_2108_04522.setIntegral_monomialWeight_mul_norm_comp`:
  radial integration formula `∫ x in monomialDomain A, x^A h(‖x‖) = K_A ∫_0^∞ r^(D - 1) h(r) dr`.
* `Papers.arxiv_2108_04522.monomialProfile`, `Papers.arxiv_2108_04522.monomialBubble`,
  `Papers.arxiv_2108_04522.monomialBubble_extremal_eq`:
  unit-normalized extremal profile and attainment of the sharp constant by
  `(a + b ‖x‖^(p / (p - 1)))^(1 - D / p)`.

## Source correspondence

* I. Kömbe, S. Bakım, R. Tellioğlu Balekoğlu, *Several Weighted Hardy, Hardy-Sobolev-Maz'ya and
  Related Inequalities*, arXiv:2108.04522v1: Section 1 (Eq. (1.15)), Section 2 (Corollary (2.6)),
  Section 3 (Theorem 3.1), and Section 4 (Lemma (4.1), Theorem 4.1, Corollaries (4.10)--(4.11)).
  Note on Eq. (1.15): line 156 writes `x_i > 0` when `A_i ≥ 0`, whereas Cabré--Ros-Oton's
  domain and Section 4's half-space applications (`A = (0, ..., 0, p - 1)`) use
  `monomialDomain A = {x | ∀ i, 0 < A i → 0 < x i}`, which subsumes `{x | ∀ i, 0 < x i}`.
* X. Cabré, X. Ros-Oton, *Sobolev and isoperimetric inequalities with monomial weights*,
  J. Differential Equations 255 (2013), 4312--4336, Theorem 1.3.
* V. H. Nguyen, *Sharp weighted Sobolev and Gagliardo--Nirenberg inequalities on half-spaces via
  mass transport*, Proc. Lond. Math. Soc. 111 (2015), 127--148, Proposition 1.1.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module ProbabilityTheory Real Set
  TopologicalSpace Topology
open scoped ENNReal Gradient NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2108_04522

/-! ### 1. Monomial domain, monomial weight, homogeneous dimension, and critical exponents -/

/-- The open cone `{x ∈ ℝⁿ | ∀ i, 0 < A i → 0 < x i}` on which the monomial weight `x^A` is smooth
and strictly positive. -/
@[expose] def monomialDomain {n : ℕ} (A : Fin n → ℝ) : Opens (EuclideanSpace ℝ (Fin n)) where
  carrier := {x | ∀ i : Fin n, 0 < A i → 0 < x i}
  is_open' := by
    have h : {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 < A i → 0 < x i} =
        ⋂ i : Fin n, {x | 0 < A i → 0 < x i} := by
      ext x; simp
    rw [h]
    refine isOpen_iInter_of_finite fun i ↦ ?_
    by_cases hAi : 0 < A i
    · have heq : {x : EuclideanSpace ℝ (Fin n) | 0 < A i → 0 < x i} = {x | 0 < x i} := by
        ext x; simp [hAi]
      rw [heq]
      exact isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)
    · have heq : {x : EuclideanSpace ℝ (Fin n) | 0 < A i → 0 < x i} = univ := by
        ext x; simp [hAi]
      rw [heq]
      exact isOpen_univ

/-- Unfolding lemma for `monomialDomain`. -/
theorem monomialDomain_def {n : ℕ} (A : Fin n → ℝ) :
    monomialDomain A =
      ⟨{x | ∀ i : Fin n, 0 < A i → 0 < x i}, (monomialDomain A).isOpen⟩ := rfl

/-- Carrier characterization for `monomialDomain`. -/
@[simp, grind =]
theorem coe_monomialDomain {n : ℕ} (A : Fin n → ℝ) :
    (monomialDomain A : Set (EuclideanSpace ℝ (Fin n))) =
      {x | ∀ i : Fin n, 0 < A i → 0 < x i} := rfl

/-- Membership characterization for `monomialDomain`. -/
@[simp, grind =]
theorem mem_monomialDomain_iff {n : ℕ} {A : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ monomialDomain A ↔ ∀ i : Fin n, 0 < A i → 0 < x i := Iff.rfl

/-- `monomialDomain A` is closed under positive scalar multiplication. -/
theorem smul_mem_monomialDomain {n : ℕ} {A : Fin n → ℝ} {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monomialDomain A) :
    t • x ∈ monomialDomain A := fun i hi ↦ by
  rw [PiLp.smul_apply, smul_eq_mul]
  exact mul_pos ht (hx i hi)

/-- The monomial weight `x^A = ∏ i, |x i| ^ A i` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def monomialWeight {n : ℕ} (A : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i : Fin n, |x i| ^ A i

/-- Unfolding lemma for `monomialWeight`. -/
theorem monomialWeight_def {n : ℕ} (A : Fin n → ℝ) :
    monomialWeight A = fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ i : Fin n, |x i| ^ A i := rfl

/-- Evaluation formula for `monomialWeight`. -/
@[simp, grind =]
theorem monomialWeight_apply {n : ℕ} (A : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    monomialWeight A x = ∏ i : Fin n, |x i| ^ A i := rfl

/-- `monomialWeight A x` is nonnegative everywhere on `ℝⁿ`. -/
theorem monomialWeight_nonneg {n : ℕ} (A : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ monomialWeight A x :=
  Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) (A i)

/-- `monomialWeight A x` is strictly positive for every `x ∈ monomialDomain A` when `A ≥ 0`. -/
theorem monomialWeight_pos_of_mem_monomialDomain {n : ℕ} {A : Fin n → ℝ}
    (hA : ∀ i, 0 ≤ A i) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monomialDomain A) :
    0 < monomialWeight A x := by
  rw [monomialWeight_apply]
  refine Finset.prod_pos fun i _ ↦ ?_
  rcases eq_or_lt_of_le (hA i) with h0 | hpos
  · rw [← h0, Real.rpow_zero]; exact one_pos
  · exact Real.rpow_pos_of_pos (abs_pos.mpr (hx i hpos).ne') _

/-- Homogeneous scaling of `monomialWeight A` under nonnegative scalar multiplication when
`∀ i, 0 ≤ A i`. -/
theorem monomialWeight_smul {n : ℕ} {A : Fin n → ℝ} (hA : ∀ i, 0 ≤ A i)
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin n)) :
    monomialWeight A (t • x) = t ^ (∑ i : Fin n, A i) * monomialWeight A x := by
  rw [monomialWeight_apply, monomialWeight_apply]
  have hterm : ∀ i : Fin n, |(t • x) i| ^ A i = t ^ A i * |x i| ^ A i := fun i ↦ by
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht,
      Real.mul_rpow ht (abs_nonneg (x i))]
  simp_rw [hterm, Finset.prod_mul_distrib]
  congr 1
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · by_cases hall : ∀ i : Fin n, A i = 0
    · simp [hall]
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have hsum_pos : 0 < ∑ i : Fin n, A i :=
        Finset.sum_pos' (fun i _ ↦ hA i)
          ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne (hA i₀) hi₀.symm⟩
      rw [Real.zero_rpow hsum_pos.ne',
        Finset.prod_eq_zero (Finset.mem_univ i₀) (Real.zero_rpow hi₀)]
  · exact (Real.rpow_sum_of_pos ht_pos A Finset.univ).symm

/-- Global continuity of `monomialWeight A` on `ℝⁿ` when `∀ i, 0 ≤ A i`. -/
theorem continuous_monomialWeight {n : ℕ} {A : Fin n → ℝ} (hA : ∀ i, 0 ≤ A i) :
    Continuous (monomialWeight A) := by
  rw [monomialWeight_def]
  exact continuous_finsetProd Finset.univ fun i _ ↦
    ((PiLp.continuous_apply 2 _ i).abs).rpow_const fun _ ↦ Or.inr (hA i)

/-- Effective homogeneous dimension `D = n + ∑ i, A i` associated with a monomial weight `x^A`. -/
@[expose] def monomialDim {n : ℕ} (A : Fin n → ℝ) : ℝ :=
  (n : ℝ) + ∑ i : Fin n, A i

/-- Unfolding lemma for `monomialDim`. -/
theorem monomialDim_def {n : ℕ} (A : Fin n → ℝ) :
    monomialDim A = (n : ℝ) + ∑ i : Fin n, A i := rfl

/-- Evaluation formula for `monomialDim`. -/
@[simp, grind =]
theorem monomialDim_apply {n : ℕ} (A : Fin n → ℝ) :
    monomialDim A = (n : ℝ) + ∑ i : Fin n, A i := rfl

/-- Strict positivity of `monomialDim A` when `1 ≤ n` and `∀ i, 0 ≤ A i`. -/
theorem monomialDim_pos {n : ℕ} (hn : 1 ≤ n) {A : Fin n → ℝ} (hA : ∀ i, 0 ≤ A i) :
    0 < monomialDim A := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : 0 ≤ ∑ i : Fin n, A i := Finset.sum_nonneg fun i _ ↦ hA i
  rw [monomialDim_apply]
  linarith

/-- Homogeneous dimension of the isotropic weight `A = (α, ..., α)` is `n * (1 + α)`. -/
theorem monomialDim_const (n : ℕ) (α : ℝ) :
    monomialDim (fun _ : Fin n ↦ α) = (n : ℝ) * (1 + α) := by
  rw [monomialDim_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Homogeneous dimension of the upper-half-space weight `(0, ..., 0, p - 1)` is `n + p - 1`
when `1 ≤ n`. -/
theorem monomialDim_last_sub_one {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    monomialDim (fun i : Fin n ↦ if i.1 = n - 1 then p - 1 else 0) = (n : ℝ) + p - 1 := by
  rw [monomialDim_apply]
  let iLast : Fin n := ⟨n - 1, by omega⟩
  have hsum : (∑ i : Fin n, if i.1 = n - 1 then p - 1 else 0) = p - 1 := by
    rw [Finset.sum_eq_single iLast]
    · simp [iLast]
    · intro j _ hj
      have hjv : j.1 ≠ n - 1 := fun h ↦ hj (Fin.ext h)
      simp [hjv]
    · intro h; exact (h (Finset.mem_univ iLast)).elim
  rw [hsum]; ring

/-- Critical weighted Sobolev conjugate exponent `p* = D * p / (D - p)`. -/
@[expose] def monomialConjugate (D p : ℝ) : ℝ :=
  D * p / (D - p)

/-- Unfolding lemma for `monomialConjugate`. -/
theorem monomialConjugate_def (D p : ℝ) :
    monomialConjugate D p = D * p / (D - p) := rfl

/-- Evaluation formula for `monomialConjugate`. -/
@[simp, grind =]
theorem monomialConjugate_apply (D p : ℝ) :
    monomialConjugate D p = D * p / (D - p) := rfl

/-- Strict positivity of `monomialConjugate D p` for `0 < p < D`. -/
theorem monomialConjugate_pos {D p : ℝ} (hp : 0 < p) (hpD : p < D) :
    0 < monomialConjugate D p :=
  div_pos (mul_pos (hp.trans hpD) hp) (sub_pos.mpr hpD)

/-- For `0 < p < D`, `p < monomialConjugate D p`. -/
theorem lt_monomialConjugate {D p : ℝ} (hp : 0 < p) (hpD : p < D) :
    p < monomialConjugate D p := by
  rw [monomialConjugate_def, lt_div_iff₀ (sub_pos.mpr hpD)]
  nlinarith [sq_pos_of_pos hp]

/-- Hardy--Sobolev interpolation exponent `p*(s) = p * ((D - s) / (D - p))`. -/
@[expose] def monomialInterpExp (D p s : ℝ) : ℝ :=
  p * ((D - s) / (D - p))

/-- Unfolding lemma for `monomialInterpExp`. -/
theorem monomialInterpExp_def (D p s : ℝ) :
    monomialInterpExp D p s = p * ((D - s) / (D - p)) := rfl

/-- At `s = 0`, `monomialInterpExp D p 0` coincides with `monomialConjugate D p`. -/
@[simp, grind =]
theorem monomialInterpExp_zero (D p : ℝ) :
    monomialInterpExp D p 0 = monomialConjugate D p := by
  rw [monomialInterpExp_def, monomialConjugate_def]; ring

/-- At `s = p` (with `D ≠ p`), `monomialInterpExp D p p = p`. -/
@[simp, grind =]
theorem monomialInterpExp_self {D p : ℝ} (hDp : D ≠ p) :
    monomialInterpExp D p p = p := by
  rw [monomialInterpExp_def, div_self (sub_ne_zero.mpr hDp), mul_one]

/-- Strict positivity of `monomialInterpExp D p s` when `0 < p < D` and `s < D`. -/
theorem monomialInterpExp_pos {D p s : ℝ} (hp : 0 < p) (hpD : p < D) (hsD : s < D) :
    0 < monomialInterpExp D p s :=
  mul_pos hp (div_pos (sub_pos.mpr hsD) (sub_pos.mpr hpD))

/-! ### 2. Weighted polar constant, sharp Sobolev constant, and specializations -/

/-- The weighted polar integration constant
`K_A = 2 * (∏ i, (if 0 < A i then 1 / 2 else 1) * Γ((A i + 1) / 2)) / Γ(D / 2)`
for `x^A` over `monomialDomain A`. -/
@[expose] def monomialSphereConst {n : ℕ} (A : Fin n → ℝ) : ℝ :=
  2 * (∏ i : Fin n, (if 0 < A i then (1 / 2 : ℝ) else 1) * Real.Gamma ((A i + 1) / 2)) /
    Real.Gamma (monomialDim A / 2)

/-- Unfolding lemma for `monomialSphereConst`. -/
theorem monomialSphereConst_def {n : ℕ} (A : Fin n → ℝ) :
    monomialSphereConst A =
      2 * (∏ i : Fin n, (if 0 < A i then (1 / 2 : ℝ) else 1) * Real.Gamma ((A i + 1) / 2)) /
        Real.Gamma (monomialDim A / 2) := rfl

/-- Strict positivity of `monomialSphereConst A` when `1 ≤ n` and `∀ i, 0 ≤ A i`. -/
theorem monomialSphereConst_pos {n : ℕ} (hn : 1 ≤ n) {A : Fin n → ℝ} (hA : ∀ i, 0 ≤ A i) :
    0 < monomialSphereConst A := by
  rw [monomialSphereConst_def]
  have hD : 0 < monomialDim A / 2 := div_pos (monomialDim_pos hn hA) two_pos
  have hden : 0 < Real.Gamma (monomialDim A / 2) := Real.Gamma_pos_of_pos hD
  have hnum : 0 < ∏ i : Fin n, (if 0 < A i then (1 / 2 : ℝ) else 1) *
      Real.Gamma ((A i + 1) / 2) := by
    refine Finset.prod_pos fun i _ ↦ mul_pos ?_ (Real.Gamma_pos_of_pos (by linarith [hA i]))
    split_ifs <;> positivity
  positivity

/-- Cabré--Ros-Oton's sharp monomial-weight Sobolev constant `S_p(A)` such that
`monomialSobolevConst A p * ‖φ‖_{L^{p*}(x^A)} ≤ ‖∇φ‖_{L^p(x^A)}`. -/
@[expose] def monomialSobolevConst {n : ℕ} (A : Fin n → ℝ) (p : ℝ) : ℝ :=
  let D := monomialDim A
  (D - p) / (p - 1) * (D * (p - 1) / (D - p)) ^ (1 / p) *
    (monomialSphereConst A * ((p - 1) / p) *
      beta (D * (p - 1) / p) (D / p)) ^ (1 / D)

/-- Unfolding lemma for `monomialSobolevConst`. -/
theorem monomialSobolevConst_def {n : ℕ} (A : Fin n → ℝ) (p : ℝ) :
    monomialSobolevConst A p =
      (monomialDim A - p) / (p - 1) *
        (monomialDim A * (p - 1) / (monomialDim A - p)) ^ (1 / p) *
        (monomialSphereConst A * ((p - 1) / p) *
          beta (monomialDim A * (p - 1) / p) (monomialDim A / p)) ^
          (1 / monomialDim A) := rfl

/-- Strict positivity of `monomialSobolevConst A p` when `1 ≤ n`, `∀ i, 0 ≤ A i`, and
`1 < p < monomialDim A`. -/
theorem monomialSobolevConst_pos {n : ℕ} (hn : 1 ≤ n) {A : Fin n → ℝ} (hA : ∀ i, 0 ≤ A i)
    {p : ℝ} (hp : 1 < p) (hpD : p < monomialDim A) :
    0 < monomialSobolevConst A p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hD0 : 0 < monomialDim A := monomialDim_pos hn hA
  have hDp : 0 < monomialDim A - p := sub_pos.mpr hpD
  have hK : 0 < monomialSphereConst A := monomialSphereConst_pos hn hA
  have hB : 0 < beta (monomialDim A * (p - 1) / p) (monomialDim A / p) :=
    beta_pos (by positivity) (by positivity)
  rw [monomialSobolevConst_def]
  positivity

/-- Sharp homogeneous-weight Sobolev constant on the positive orthant with weight
`(x₁ ⋯ xₙ)^α`, corresponding to `A = (α, ..., α)` (`D = n * (1 + α)`). -/
@[expose] def orthantHomogSobolevConst (n : ℕ) (α p : ℝ) : ℝ :=
  monomialSobolevConst (fun _ : Fin n ↦ α) p

/-- Unfolding lemma for `orthantHomogSobolevConst`. -/
theorem orthantHomogSobolevConst_def (n : ℕ) (α p : ℝ) :
    orthantHomogSobolevConst n α p = monomialSobolevConst (fun _ : Fin n ↦ α) p := rfl

/-- Strict positivity of `orthantHomogSobolevConst n α p` for `1 ≤ n`, `0 ≤ α`, and
`1 < p < n * (1 + α)`. -/
theorem orthantHomogSobolevConst_pos {n : ℕ} (hn : 1 ≤ n) {α p : ℝ} (hα : 0 ≤ α)
    (hp : 1 < p) (hpD : p < (n : ℝ) * (1 + α)) :
    0 < orthantHomogSobolevConst n α p := by
  rw [orthantHomogSobolevConst_def]
  exact monomialSobolevConst_pos hn (fun _ ↦ hα) hp (by rwa [monomialDim_const])

/-- Sharp upper-half-space Sobolev constant with weight `xₙ ^ (p - 1)`, corresponding to
`A = (0, ..., 0, p - 1)` (`D = n + p - 1`). -/
@[expose] def halfSpaceSobolevConst (n : ℕ) (p : ℝ) : ℝ :=
  monomialSobolevConst (fun i : Fin n ↦ if i.1 = n - 1 then p - 1 else 0) p

/-- Unfolding lemma for `halfSpaceSobolevConst`. -/
theorem halfSpaceSobolevConst_def (n : ℕ) (p : ℝ) :
    halfSpaceSobolevConst n p =
      monomialSobolevConst (fun i : Fin n ↦ if i.1 = n - 1 then p - 1 else 0) p := rfl

/-- Strict positivity of `halfSpaceSobolevConst n p` for `2 ≤ n` and `1 < p`. -/
theorem halfSpaceSobolevConst_pos {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p) :
    0 < halfSpaceSobolevConst n p := by
  have hn1 : 1 ≤ n := by omega
  have hA : ∀ i : Fin n, 0 ≤ (if i.1 = n - 1 then p - 1 else 0) := fun i ↦ by
    split_ifs <;> linarith
  have hpD : p < monomialDim (fun i : Fin n ↦ if i.1 = n - 1 then p - 1 else 0) := by
    rw [monomialDim_last_sub_one hn1]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact monomialSobolevConst_pos hn1 hA hp hpD

/-! ### 3. Radial polar integration for monomial weights on `monomialDomain A` -/

/-- One-dimensional Gaussian moment on `{t | 0 < a → 0 < t}` for `0 ≤ a`. -/
private theorem integral_coord_gaussian {a : ℝ} (ha : 0 ≤ a) :
    (∫ t : ℝ, (if 0 < a → 0 < t then |t| ^ a * Real.exp (-(t ^ 2)) else 0)) =
      (if 0 < a then (1 / 2 : ℝ) else 1) * Real.Gamma ((a + 1) / 2) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [lt_irrefl, IsEmpty.forall_iff, ↓reduceIte, Real.rpow_zero, one_mul, zero_add]
    have h1 : (∫ t : ℝ, Real.exp (-(t ^ 2))) = ∫ t : ℝ, Real.exp (-1 * t ^ 2) := by
      congr 1 with t; ring_nf
    rw [h1, integral_gaussian 1, div_one, ← Real.Gamma_one_half_eq]
  · simp only [ha_pos, forall_const, ↓reduceIte]
    have hcongr : (fun t : ℝ ↦ if 0 < t then |t| ^ a * Real.exp (-(t ^ 2)) else 0) =
        (Ioi (0 : ℝ)).indicator fun t ↦ t ^ a * Real.exp (-t ^ (2 : ℝ)) := by
      ext t
      by_cases ht : 0 < t
      · rw [ite_eq_left ht, indicator_of_mem ht, abs_of_pos ht, Real.rpow_two]
      · simp [ht]
    rw [hcongr, integral_indicator measurableSet_Ioi,
      integral_rpow_mul_exp_neg_rpow two_pos (by linarith)]

/-- Evaluation of the Gaussian integral `∫ x in monomialDomain A, x^A * exp (-‖x‖ ^ 2)` via
Fubini's theorem on `Fin n → ℝ`. -/
private theorem setIntegral_monomialWeight_mul_exp_neg_norm_sq {n : ℕ} {A : Fin n → ℝ}
    (hA : ∀ i, 0 ≤ A i) :
    (∫ x in (monomialDomain A : Set (EuclideanSpace ℝ (Fin n))),
      monomialWeight A x * Real.exp (-‖x‖ ^ 2)) =
      ∏ i : Fin n, (if 0 < A i then (1 / 2 : ℝ) else 1) * Real.Gamma ((A i + 1) / 2) := by
  rw [← integral_indicator (monomialDomain A).isOpen.measurableSet]
  let fi : Fin n → ℝ → ℝ := fun i t ↦
    if 0 < A i → 0 < t then |t| ^ A i * Real.exp (-(t ^ 2)) else 0
  have hpoint : ∀ x : EuclideanSpace ℝ (Fin n),
      (monomialDomain A : Set (EuclideanSpace ℝ (Fin n))).indicator
          (fun x ↦ monomialWeight A x * Real.exp (-‖x‖ ^ 2)) x =
        ∏ i : Fin n, fi i (x i) := fun x ↦ by
    by_cases hx : x ∈ monomialDomain A
    · rw [indicator_of_mem hx, monomialWeight_apply, EuclideanSpace.real_norm_sq_eq,
        ← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hxi : 0 < A i → 0 < x i := hx i
      dsimp [fi]
      rw [ite_eq_left hxi]
    · rw [indicator_of_notMem hx]
      rw [mem_monomialDomain_iff] at hx
      push Not at hx
      obtain ⟨i₀, hi₀A, hxi₀⟩ := hx
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      have hnot : ¬(0 < A i₀ → 0 < x i₀) := by push Not; exact ⟨hi₀A, hxi₀⟩
      dsimp [fi]
      rw [ite_eq_right hnot]
  simp_rw [hpoint]
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  change (∫ y : Fin n → ℝ, ∏ i : Fin n, fi i (y i)) = _
  rw [integral_fintype_prod_volume_eq_prod fi]
  exact Finset.prod_congr rfl fun i _ ↦ integral_coord_gaussian (hA i)

/-- Weighted spherical-polar decomposition on `monomialDomain A`:
for `1 ≤ n`, `∀ i, 0 ≤ A i`, and any `g : ℝ → ℝ`,
`∫ x in monomialDomain A, monomialWeight A x * g ‖x‖ =
  monomialSphereConst A * ∫ r in Ioi 0, r ^ (monomialDim A - 1) * g r`. -/
theorem setIntegral_monomialWeight_mul_norm_comp {n : ℕ} (hn : 1 ≤ n) {A : Fin n → ℝ}
    (hA : ∀ i, 0 ≤ A i) (g : ℝ → ℝ) :
    (∫ x in (monomialDomain A : Set (EuclideanSpace ℝ (Fin n))),
      monomialWeight A x * g ‖x‖) =
      monomialSphereConst A * ∫ r in Ioi (0 : ℝ), r ^ (monomialDim A - 1) * g r := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let E := EuclideanSpace ℝ (Fin n)
  let S := sphere (0 : E) 1
  let ψ : E → ℝ := (monomialDomain A : Set E).indicator (monomialWeight A)
  have hψ_smul : ∀ (r : ℝ), 0 < r → ∀ u : S, ψ (r • (u : E)) =
      r ^ (∑ i : Fin n, A i) * ψ (u : E) := fun r hr u ↦ by
    dsimp [ψ]
    by_cases hu : (u : E) ∈ monomialDomain A
    · have hru : r • (u : E) ∈ monomialDomain A := smul_mem_monomialDomain hr hu
      rw [indicator_of_mem hru, indicator_of_mem hu, monomialWeight_smul hA hr.le]
    · have hru : r • (u : E) ∉ monomialDomain A := fun h ↦ by
        have h1 := smul_mem_monomialDomain (inv_pos.mpr hr) h
        rw [inv_smul_smul₀ hr.ne'] at h1
        exact hu h1
      rw [indicator_of_notMem hru, indicator_of_notMem hu, mul_zero]
  -- General polar identity with an unknown constant `C_A = ∫ u : S, ψ u ∂volume.toSphere`.
  have hpolar : ∀ h : ℝ → ℝ,
      (∫ x in (monomialDomain A : Set E), monomialWeight A x * h ‖x‖) =
        (∫ u : S, ψ (u : E) ∂(volume : Measure E).toSphere) *
          ∫ r in Ioi (0 : ℝ), r ^ (monomialDim A - 1) * h r := fun h ↦ by
    rw [← integral_indicator (monomialDomain A).isOpen.measurableSet]
    have hind : (monomialDomain A : Set E).indicator (fun x ↦ monomialWeight A x * h ‖x‖) =
        fun x ↦ ψ x * h ‖x‖ := by
      ext x; by_cases hx : x ∈ monomialDomain A <;> simp [ψ, hx]
    rw [hind]
    calc
      (∫ x : E, ψ x * h ‖x‖)
          = ∫ x : ({(0 : E)}ᶜ : Set E), ψ x.1 * h ‖x.1‖ ∂((volume : Measure E).comap (↑)) := by
            rw [integral_subtype_comap (measurableSet_singleton _).compl fun x ↦ ψ x * h ‖x‖,
              restrict_compl_singleton]
      _ = ∫ p : S × Ioi (0 : ℝ), ψ (p.2.1 • p.1.1) * h p.2.1
            ∂((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
            have hmp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
            rw [finrank_euclideanSpace_fin] at hmp
            have heq := hmp.integral_comp (Homeomorph.measurableEmbedding _)
              (fun p : S × Ioi (0 : ℝ) ↦ ψ (p.2.1 • p.1.1) * h p.2.1)
            refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans heq
            have hx0 : (x : E) ≠ 0 := x.2
            have hnorm_pos : 0 < ‖(x : E)‖ := norm_pos_iff.mpr hx0
            have hfst : ((homeomorphUnitSphereProd E x).1 : E) = ‖(x : E)‖⁻¹ • (x : E) := by
              simp [homeomorphUnitSphereProd]
            have hsnd : ((homeomorphUnitSphereProd E x).2 : ℝ) = ‖(x : E)‖ := by
              simp [homeomorphUnitSphereProd]
            change ψ x.1 * h ‖x.1‖ =
              ψ (((homeomorphUnitSphereProd E x).2 : ℝ) • ((homeomorphUnitSphereProd E x).1 : E)) *
                h ((homeomorphUnitSphereProd E x).2 : ℝ)
            rw [hfst, hsnd, smul_inv_smul₀ hnorm_pos.ne']
      _ = (∫ u : S, ψ (u : E) ∂(volume : Measure E).toSphere) *
            ∫ r : Ioi (0 : ℝ), r.1 ^ (∑ i : Fin n, A i) * h r.1
              ∂Measure.volumeIoiPow (n - 1) := by
            have hprod_fn : (fun p : S × Ioi (0 : ℝ) ↦ ψ (p.2.1 • p.1.1) * h p.2.1) =
                fun p ↦ (fun u : S ↦ ψ (u : E)) p.1 *
                  (fun r : Ioi (0 : ℝ) ↦ r.1 ^ (∑ i : Fin n, A i) * h r.1) p.2 := by
              ext ⟨u, r⟩; dsimp only; rw [hψ_smul r.1 r.2 u]; ring
            rw [hprod_fn]
            exact integral_prod_mul (L := ℝ)
              (μ := (volume : Measure E).toSphere) (ν := Measure.volumeIoiPow (n - 1))
              (fun u : S ↦ ψ (u : E))
              (fun r : Ioi (0 : ℝ) ↦ r.1 ^ (∑ i : Fin n, A i) * h r.1)
      _ = (∫ u : S, ψ (u : E) ∂(volume : Measure E).toSphere) *
            ∫ r in Ioi (0 : ℝ), r ^ (monomialDim A - 1) * h r := by
            congr 1
            simp only [Measure.volumeIoiPow, ENNReal.ofReal]
            rw [integral_withDensity_eq_integral_smul
              ((measurable_subtype_coe.pow_const _).real_toNNReal),
              integral_subtype_comap measurableSet_Ioi
                fun a ↦ Real.toNNReal (a ^ (n - 1)) • (a ^ (∑ i : Fin n, A i) * h a)]
            refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
            rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (pow_nonneg hr.le _),
              ← mul_assoc, ← Real.rpow_natCast r (n - 1), ← Real.rpow_add hr,
              Nat.cast_sub hn, Nat.cast_one, monomialDim_apply]
            ring_nf
  -- Evaluate `∫ u : S, ψ u` by testing `hpolar` on `r ↦ exp (-r ^ 2)`.
  have hgauss := hpolar (fun r ↦ Real.exp (-(r ^ 2)))
  have hgauss_lhs := setIntegral_monomialWeight_mul_exp_neg_norm_sq hA
  have hD_pos : 0 < monomialDim A := monomialDim_pos hn hA
  have hgauss_rhs : (∫ r in Ioi (0 : ℝ), r ^ (monomialDim A - 1) * Real.exp (-(r ^ 2))) =
      (1 / 2 : ℝ) * Real.Gamma (monomialDim A / 2) := by
    have hcongr : EqOn (fun r : ℝ ↦ r ^ (monomialDim A - 1) * Real.exp (-(r ^ 2)))
        (fun r : ℝ ↦ r ^ (monomialDim A - 1) * Real.exp (-r ^ (2 : ℝ))) (Ioi 0) :=
      fun r _ ↦ by dsimp only; rw [Real.rpow_two]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_rpow_mul_exp_neg_rpow two_pos (by linarith), sub_add_cancel]
  rw [hgauss_lhs, hgauss_rhs] at hgauss
  have hΓ_pos : 0 < Real.Gamma (monomialDim A / 2) :=
    Real.Gamma_pos_of_pos (div_pos hD_pos two_pos)
  have hCA : (∫ u : S, ψ (u : E) ∂(volume : Measure E).toSphere) = monomialSphereConst A := by
    rw [monomialSphereConst_def, eq_div_iff hΓ_pos.ne']
    linarith
  rw [hpolar g, hCA]

/-- Radial integrability criterion with monomial weight on `monomialDomain A` (`1 ≤ n`, `A ≥ 0`). -/
theorem integrableOn_monomialWeight_mul_norm_comp {n : ℕ} (hn : 1 ≤ n) {A : Fin n → ℝ}
    (hA : ∀ i, 0 ≤ A i) {g : ℝ → ℝ}
    (hg_int : IntegrableOn (fun r : ℝ ↦ r ^ (monomialDim A - 1) * g r) (Ioi 0)) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ monomialWeight A x * g ‖x‖)
      (monomialDomain A) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let E := EuclideanSpace ℝ (Fin n)
  let S := sphere (0 : E) 1
  let ψ : E → ℝ := (monomialDomain A : Set E).indicator (monomialWeight A)
  have hψ_cont_bdd : ∃ M : ℝ, ∀ u : S, ‖ψ (u : E)‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn
      (continuous_monomialWeight hA).continuousOn
    refine ⟨max M 0, fun u ↦ ?_⟩
    dsimp [ψ]
    by_cases hu : (u : E) ∈ monomialDomain A
    · rw [indicator_of_mem hu]; exact (hM u.1 u.2).trans (le_max_left _ _)
    · rw [indicator_of_notMem hu, abs_zero]; exact le_max_right _ _
  obtain ⟨M, hM⟩ := hψ_cont_bdd
  have hψ_int_S : Integrable (fun u : S ↦ ψ (u : E)) (volume : Measure E).toSphere := by
    have hm : Measurable (fun u : S ↦ ψ (u : E)) :=
      ((continuous_monomialWeight hA).measurable.indicator
        (monomialDomain A).isOpen.measurableSet).comp measurable_subtype_coe
    exact Integrable.of_bound hm.aestronglyMeasurable M (.of_forall hM)
  have hr_int : Integrable (fun r : Ioi (0 : ℝ) ↦ r.1 ^ (∑ i : Fin n, A i) * g r.1)
      (Measure.volumeIoiPow (n - 1)) := by
    rw [Measure.volumeIoiPow, integrable_withDensity_iff_integrable_smul'
      ((measurable_subtype_coe.pow_const _).ennreal_ofReal)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have h1 : IntegrableOn (fun a : ℝ ↦ (ENNReal.ofReal (a ^ (n - 1))).toReal •
        (a ^ (∑ i : Fin n, A i) * g a)) (Ioi 0) := by
      refine hg_int.congr_fun (fun r (hr : 0 < r) ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [ENNReal.toReal_ofReal (pow_nonneg hr.le _), smul_eq_mul, ← mul_assoc,
        ← Real.rpow_natCast r (n - 1), ← Real.rpow_add hr, Nat.cast_sub hn, Nat.cast_one,
        monomialDim_apply]
      ring_nf
    exact (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp h1
  have hprod_int := hψ_int_S.mul_prod hr_int
  have hmp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hmp
  have hcomap_int := (hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)
    (g := fun p : S × Ioi (0 : ℝ) ↦ ψ (p.1 : E) * (p.2.1 ^ (∑ i : Fin n, A i) * g p.2.1))).mpr
    hprod_int
  have hψ_smul : ∀ (r : ℝ), 0 < r → ∀ u : S, ψ (r • (u : E)) =
      r ^ (∑ i : Fin n, A i) * ψ (u : E) := fun r hr u ↦ by
    dsimp [ψ]
    by_cases hu : (u : E) ∈ monomialDomain A
    · have hru : r • (u : E) ∈ monomialDomain A := smul_mem_monomialDomain hr hu
      rw [indicator_of_mem hru, indicator_of_mem hu, monomialWeight_smul hA hr.le]
    · have hru : r • (u : E) ∉ monomialDomain A := fun h ↦ by
        have h1 := smul_mem_monomialDomain (inv_pos.mpr hr) h
        rw [inv_smul_smul₀ hr.ne'] at h1
        exact hu h1
      rw [indicator_of_notMem hru, indicator_of_notMem hu, mul_zero]
  have hcompl_int : IntegrableOn (fun x : E ↦ ψ x * g ‖x‖) ({(0 : E)}ᶜ) := by
    rw [integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    refine hcomap_int.congr (.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_def]
    have hnorm_pos : 0 < ‖(x : E)‖ := norm_pos_iff.mpr x.2
    have hfst : ((homeomorphUnitSphereProd E x).1 : E) = ‖(x : E)‖⁻¹ • (x : E) := by
      simp [homeomorphUnitSphereProd]
    have hsnd : ((homeomorphUnitSphereProd E x).2 : ℝ) = ‖(x : E)‖ := by
      simp [homeomorphUnitSphereProd]
    rw [hsnd]
    have hscale := hψ_smul ‖(x : E)‖ hnorm_pos (homeomorphUnitSphereProd E x).1
    rw [hfst, smul_inv_smul₀ hnorm_pos.ne'] at hscale
    rw [hfst, hscale]; ring
  have hall_int : Integrable (fun x : E ↦ ψ x * g ‖x‖) volume := by
    rwa [IntegrableOn, restrict_compl_singleton] at hcompl_int
  rw [← integrable_indicator_iff (monomialDomain A).isOpen.measurableSet]
  refine hall_int.congr (.of_forall fun x ↦ ?_)
  dsimp only [ψ]
  by_cases hx : x ∈ (monomialDomain A : Set E)
  · rw [indicator_of_mem hx, indicator_of_mem hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]

/-! ### 4. Radial extremal bubble family and attainment of the sharp constant -/

/-- Mass factor `M_A(p) = K_A * ((p - 1) / p) * B(D (p - 1) / p, D / p)` of the unnormalized
monomial Talenti profile `(1 + ‖y‖ ^ (p / (p - 1))) ^ (-D)`. -/
@[expose] def monomialMassFactor {n : ℕ} (A : Fin n → ℝ) (p : ℝ) : ℝ :=
  monomialSphereConst A * ((p - 1) / p) *
    beta (monomialDim A * (p - 1) / p) (monomialDim A / p)

/-- Unfolding lemma for `monomialMassFactor`. -/
theorem monomialMassFactor_def {n : ℕ} (A : Fin n → ℝ) (p : ℝ) :
    monomialMassFactor A p =
      monomialSphereConst A * ((p - 1) / p) *
        beta (monomialDim A * (p - 1) / p) (monomialDim A / p) := rfl

/-- Strict positivity of `monomialMassFactor A p` for `1 ≤ n`, `A ≥ 0`, and `1 < p`. -/
theorem monomialMassFactor_pos {n : ℕ} (hn : 1 ≤ n) {A : Fin n → ℝ} (hA : ∀ i, 0 ≤ A i)
    {p : ℝ} (hp : 1 < p) :
    0 < monomialMassFactor A p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hD : 0 < monomialDim A := monomialDim_pos hn hA
  have hK : 0 < monomialSphereConst A := monomialSphereConst_pos hn hA
  have hB : 0 < beta (monomialDim A * (p - 1) / p) (monomialDim A / p) :=
    beta_pos (by positivity) (by positivity)
  rw [monomialMassFactor_def]
  positivity

/-- Unit-mass normalization constant `κ_A(p) = M_A(p) ^ (-(D - p) / (D * p))` so that
`∫_{monomialDomain A} x^A * (monomialProfile A p x) ^ (monomialConjugate D p) = 1`. -/
@[expose] def monomialNormConst {n : ℕ} (A : Fin n → ℝ) (p : ℝ) : ℝ :=
  monomialMassFactor A p ^ (-(monomialDim A - p) / (monomialDim A * p))

/-- Unfolding lemma for `monomialNormConst`. -/
theorem monomialNormConst_def {n : ℕ} (A : Fin n → ℝ) (p : ℝ) :
    monomialNormConst A p =
      monomialMassFactor A p ^ (-(monomialDim A - p) / (monomialDim A * p)) := rfl

/-- Strict positivity of `monomialNormConst A p` for `1 ≤ n`, `A ≥ 0`, and `1 < p`. -/
theorem monomialNormConst_pos {n : ℕ} (hn : 1 ≤ n) {A : Fin n → ℝ} (hA : ∀ i, 0 ≤ A i)
    {p : ℝ} (hp : 1 < p) :
    0 < monomialNormConst A p :=
  Real.rpow_pos_of_pos (monomialMassFactor_pos hn hA hp) _

/-- `monomialNormConst A p ^ monomialConjugate (monomialDim A) p * monomialMassFactor A p = 1`
when `1 ≤ n`, `A ≥ 0`, `1 < p < monomialDim A`. -/
theorem monomialNormConst_rpow_mul_massFactor {n : ℕ} (hn : 1 ≤ n) {A : Fin n → ℝ}
    (hA : ∀ i, 0 ≤ A i) {p : ℝ} (hp : 1 < p) (hpD : p < monomialDim A) :
    monomialNormConst A p ^ monomialConjugate (monomialDim A) p * monomialMassFactor A p = 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hD : 0 < monomialDim A := monomialDim_pos hn hA
  have hDp : 0 < monomialDim A - p := sub_pos.mpr hpD
  have hM : 0 < monomialMassFactor A p := monomialMassFactor_pos hn hA hp
  rw [monomialNormConst_def, ← Real.rpow_mul hM.le, ← Real.rpow_add_one hM.ne']
  rw [show -(monomialDim A - p) / (monomialDim A * p) *
      monomialConjugate (monomialDim A) p + 1 = 0 by
    rw [monomialConjugate_def]; field_simp [hp0.ne', hD.ne', hDp.ne']; ring, Real.rpow_zero]

/-- Unit-normalized monomial extremal profile
`U_{A,p}(y) = κ_A(p) * (1 + ‖y‖ ^ (p / (p - 1))) ^ (-(D - p) / p)` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def monomialProfile {n : ℕ} (A : Fin n → ℝ) (p : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  monomialNormConst A p * (1 + ‖y‖ ^ (p / (p - 1))) ^ (-(monomialDim A - p) / p)

/-- Unfolding lemma for `monomialProfile`. -/
theorem monomialProfile_def {n : ℕ} (A : Fin n → ℝ) (p : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    monomialProfile A p y =
      monomialNormConst A p * (1 + ‖y‖ ^ (p / (p - 1))) ^ (-(monomialDim A - p) / p) := rfl

/-- Strict positivity of `monomialProfile A p y` for `1 ≤ n`, `A ≥ 0`, `1 < p`. -/
theorem monomialProfile_pos {n : ℕ} (hn : 1 ≤ n) {A : Fin n → ℝ} (hA : ∀ i, 0 ≤ A i)
    {p : ℝ} (hp : 1 < p) (y : EuclideanSpace ℝ (Fin n)) :
    0 < monomialProfile A p y :=
  mul_pos (monomialNormConst_pos hn hA hp)
    (Real.rpow_pos_of_pos
      (add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg (norm_nonneg y) _)) _)

/-- `monomialProfile A p` is globally `C¹` on `EuclideanSpace ℝ (Fin n)` when `1 < p`. -/
theorem contDiff_monomialProfile {n : ℕ} (A : Fin n → ℝ) {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (monomialProfile A p) := by
  have hconj : 1 < p / (p - 1) := by rw [one_lt_div (sub_pos.mpr hp)]; linarith
  have hbase : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ 1 + ‖y‖ ^ (p / (p - 1))) :=
    contDiff_const.add (contDiff_norm_rpow hconj)
  refine contDiff_const.mul (contDiff_iff_contDiffAt.mpr fun y ↦ ?_)
  exact (hbase.contDiffAt (x := y)).rpow_const_of_ne
    (add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg (norm_nonneg y) _)).ne'

/-- Explicit `HasFDerivAt` for `monomialProfile A p` (`1 < p`). -/
theorem hasFDerivAt_monomialProfile {n : ℕ} (A : Fin n → ℝ) {p : ℝ} (hp : 1 < p)
    (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (monomialProfile A p)
      ((-(monomialNormConst A p * ((monomialDim A - p) / (p - 1)) *
        ‖y‖ ^ ((2 - p) / (p - 1)) *
        (1 + ‖y‖ ^ (p / (p - 1))) ^ (-monomialDim A / p))) • innerSL ℝ y) y := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have hconj : 1 < p / (p - 1) := by rw [one_lt_div (sub_pos.mpr hp)]; linarith
  have hpos : 0 < 1 + ‖y‖ ^ (p / (p - 1)) :=
    add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg (norm_nonneg y) _)
  have hinner : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ 1 + ‖z‖ ^ (p / (p - 1)))
      ((p / (p - 1) * ‖y‖ ^ (p / (p - 1) - 2)) • innerSL ℝ y) y := by
    simpa using (hasFDerivAt_norm_rpow y hconj).const_add 1
  have houter : HasDerivAt (fun t : ℝ ↦ monomialNormConst A p * t ^ (-(monomialDim A - p) / p))
      (monomialNormConst A p * (-(monomialDim A - p) / p *
        (1 + ‖y‖ ^ (p / (p - 1))) ^ (-(monomialDim A - p) / p - 1)))
      (1 + ‖y‖ ^ (p / (p - 1))) := by
    simpa [mul_comm] using
      (Real.hasDerivAt_rpow_const (p := -(monomialDim A - p) / p) (Or.inl hpos.ne')).const_mul
        (monomialNormConst A p)
  refine (houter.comp_hasFDerivAt y hinner).congr_fderiv ?_
  ext v; simp only [smul_apply, smul_eq_mul]
  rw [show p / (p - 1) - 2 = (2 - p) / (p - 1) by field_simp; ring,
    show -(monomialDim A - p) / p - 1 = -monomialDim A / p by field_simp; ring]
  field_simp

/-- Norm of the gradient of `monomialProfile A p` (`1 ≤ n`, `A ≥ 0`, `1 < p < D`). -/
theorem norm_gradient_monomialProfile {n : ℕ} (hn : 1 ≤ n) {A : Fin n → ℝ} (hA : ∀ i, 0 ≤ A i)
    {p : ℝ} (hp : 1 < p) (hpD : p < monomialDim A) (y : EuclideanSpace ℝ (Fin n)) :
    ‖gradient (monomialProfile A p) y‖ =
      monomialNormConst A p * ((monomialDim A - p) / (p - 1)) * ‖y‖ ^ (1 / (p - 1)) *
        (1 + ‖y‖ ^ (p / (p - 1))) ^ (-monomialDim A / p) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hDp : 0 < monomialDim A - p := sub_pos.mpr hpD
  have hκ : 0 < monomialNormConst A p := monomialNormConst_pos hn hA hp
  have hpos : 0 < 1 + ‖y‖ ^ (p / (p - 1)) :=
    add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg (norm_nonneg y) _)
  rw [gradient, LinearIsometryEquiv.norm_map, (hasFDerivAt_monomialProfile A hp y).fderiv,
    norm_smul, innerSL_apply_norm]
  by_cases hy : y = 0
  · subst hy; rw [norm_zero, Real.zero_rpow (one_div_ne_zero hp1.ne')]; ring
  · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    have hpow : ‖y‖ ^ ((2 - p) / (p - 1)) * ‖y‖ = ‖y‖ ^ (1 / (p - 1)) := by
      rw [← Real.rpow_add_one hyn.ne']; congr 1; field_simp [hp1.ne']; ring
    calc
      monomialNormConst A p * ((monomialDim A - p) / (p - 1)) * ‖y‖ ^ ((2 - p) / (p - 1)) *
          (1 + ‖y‖ ^ (p / (p - 1))) ^ (-monomialDim A / p) * ‖y‖
          = monomialNormConst A p * ((monomialDim A - p) / (p - 1)) *
              (‖y‖ ^ ((2 - p) / (p - 1)) * ‖y‖) *
              (1 + ‖y‖ ^ (p / (p - 1))) ^ (-monomialDim A / p) := by ring
      _ = _ := by rw [hpow]

/-- Pointwise `p*`-th power of `monomialProfile A p` (`1 ≤ n`, `A ≥ 0`, `1 < p < D`). -/
theorem monomialProfile_rpow_monomialConjugate {n : ℕ} (hn : 1 ≤ n) {A : Fin n → ℝ}
    (hA : ∀ i, 0 ≤ A i) {p : ℝ} (hp : 1 < p) (hpD : p < monomialDim A)
    (y : EuclideanSpace ℝ (Fin n)) :
    monomialProfile A p y ^ monomialConjugate (monomialDim A) p =
      monomialNormConst A p ^ monomialConjugate (monomialDim A) p *
        (1 + ‖y‖ ^ (p / (p - 1))) ^ (-monomialDim A) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hDp : 0 < monomialDim A - p := sub_pos.mpr hpD
  have hpos : 0 < 1 + ‖y‖ ^ (p / (p - 1)) :=
    add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg (norm_nonneg y) _)
  rw [monomialProfile_def,
    Real.mul_rpow (monomialNormConst_pos hn hA hp).le (Real.rpow_nonneg hpos.le _),
    ← Real.rpow_mul hpos.le]
  congr 2
  rw [monomialConjugate_def]
  field_simp [hp0.ne', hDp.ne']

/-- Integrability of `x^A * U_{A,p}(x) ^ p*` on `monomialDomain A`. -/
theorem integrableOn_monomialWeight_mul_profile_rpow {n : ℕ} (hn : 1 ≤ n) {A : Fin n → ℝ}
    (hA : ∀ i, 0 ≤ A i) {p : ℝ} (hp : 1 < p) (hpD : p < monomialDim A) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
      monomialWeight A y * monomialProfile A p y ^ monomialConjugate (monomialDim A) p)
      (monomialDomain A) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hD : 0 < monomialDim A := monomialDim_pos hn hA
  have hq : 0 < p / (p - 1) := div_pos hp0 (sub_pos.mpr hp)
  have hτ : monomialDim A / (p / (p - 1)) < monomialDim A := by
    rw [div_div_eq_mul_div, div_lt_iff₀ hp0]; nlinarith
  have hg := (TauCeti.integrableOn_rpow_mul_one_add_rpow_neg hq hD hτ).const_mul
    (monomialNormConst A p ^ monomialConjugate (monomialDim A) p)
  have hg' : IntegrableOn (fun r : ℝ ↦ r ^ (monomialDim A - 1) *
      (monomialNormConst A p ^ monomialConjugate (monomialDim A) p *
        (1 + r ^ (p / (p - 1))) ^ (-monomialDim A))) (Ioi 0) :=
    IntegrableOn.congr_fun hg (fun r _ ↦ by ring) measurableSet_Ioi
  exact (integrableOn_monomialWeight_mul_norm_comp hn hA hg').congr_fun
    (fun y _ ↦ by dsimp only; rw [monomialProfile_rpow_monomialConjugate hn hA hp hpD y])
    (monomialDomain A).isOpen.measurableSet

/-- Unit weighted `L^{p*}` mass of `monomialProfile A p` on `monomialDomain A`. -/
theorem setIntegral_monomialWeight_mul_profile_rpow {n : ℕ} (hn : 1 ≤ n) {A : Fin n → ℝ}
    (hA : ∀ i, 0 ≤ A i) {p : ℝ} (hp : 1 < p) (hpD : p < monomialDim A) :
    (∫ y in (monomialDomain A : Set (EuclideanSpace ℝ (Fin n))),
      monomialWeight A y * monomialProfile A p y ^ monomialConjugate (monomialDim A) p) = 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hD : 0 < monomialDim A := monomialDim_pos hn hA
  have hq : 0 < p / (p - 1) := div_pos hp0 (sub_pos.mpr hp)
  have hτ : monomialDim A / (p / (p - 1)) < monomialDim A := by
    rw [div_div_eq_mul_div, div_lt_iff₀ hp0]; nlinarith
  simp_rw [monomialProfile_rpow_monomialConjugate hn hA hp hpD]
  rw [setIntegral_monomialWeight_mul_norm_comp hn hA
    (fun r ↦ monomialNormConst A p ^ monomialConjugate (monomialDim A) p *
      (1 + r ^ (p / (p - 1))) ^ (-monomialDim A))]
  have hpull : (fun r : ℝ ↦ r ^ (monomialDim A - 1) *
      (monomialNormConst A p ^ monomialConjugate (monomialDim A) p *
        (1 + r ^ (p / (p - 1))) ^ (-monomialDim A))) =
      fun r ↦ monomialNormConst A p ^ monomialConjugate (monomialDim A) p *
        (r ^ (monomialDim A - 1) * (1 + r ^ (p / (p - 1))) ^ (-monomialDim A)) := by
    ext r; ring
  rw [hpull, integral_const_mul, TauCeti.integral_rpow_mul_one_add_rpow_neg hq hD hτ, inv_div]
  have hb_eq : beta (monomialDim A / (p / (p - 1)))
      (monomialDim A - monomialDim A / (p / (p - 1))) =
      beta (monomialDim A * (p - 1) / p) (monomialDim A / p) := by
    congr 1
    · field_simp
    · field_simp; ring
  rw [hb_eq]
  calc
    monomialSphereConst A *
        (monomialNormConst A p ^ monomialConjugate (monomialDim A) p *
          ((p - 1) / p * beta (monomialDim A * (p - 1) / p) (monomialDim A / p)))
        = monomialNormConst A p ^ monomialConjugate (monomialDim A) p *
            monomialMassFactor A p := by rw [monomialMassFactor_def]; ring
    _ = 1 := monomialNormConst_rpow_mul_massFactor hn hA hp hpD

/-- Weighted `p' = p / (p - 1)`-th moment of `U_{A,p} ^ p*` on `monomialDomain A`:
`∫_{monomialDomain A} x^A * U_{A,p}(x) ^ p* * ‖x‖ ^ (p / (p - 1)) = (D * (p - 1)) / (D - p)`. -/
theorem setIntegral_monomialWeight_mul_profile_rpow_mul_norm {n : ℕ} (hn : 1 ≤ n)
    {A : Fin n → ℝ} (hA : ∀ i, 0 ≤ A i) {p : ℝ} (hp : 1 < p) (hpD : p < monomialDim A) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
      monomialWeight A y * monomialProfile A p y ^ monomialConjugate (monomialDim A) p *
        ‖y‖ ^ (p / (p - 1))) (monomialDomain A) ∧
    (∫ y in (monomialDomain A : Set (EuclideanSpace ℝ (Fin n))),
      monomialWeight A y * monomialProfile A p y ^ monomialConjugate (monomialDim A) p *
        ‖y‖ ^ (p / (p - 1))) =
      monomialDim A * (p - 1) / (monomialDim A - p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hD : 0 < monomialDim A := monomialDim_pos hn hA
  have hDp : 0 < monomialDim A - p := sub_pos.mpr hpD
  set q := p / (p - 1)
  have hq : 0 < q := div_pos hp0 hp1
  have hsq : (monomialDim A + q) / q = monomialDim A * (p - 1) / p + 1 := by
    dsimp [q]; field_simp
  have htq : monomialDim A - (monomialDim A * (p - 1) / p + 1) = monomialDim A / p - 1 := by
    field_simp; ring
  have hb1 : 1 < monomialDim A / p := (one_lt_div hp0).mpr hpD
  have hτ : (monomialDim A + q) / q < monomialDim A := by rw [hsq]; linarith [htq, hb1]
  have hrad_int := (TauCeti.integrableOn_rpow_mul_one_add_rpow_neg hq (by positivity) hτ).const_mul
    (monomialNormConst A p ^ monomialConjugate (monomialDim A) p)
  have hrad_int' : IntegrableOn (fun r : ℝ ↦ r ^ (monomialDim A - 1) *
      (monomialNormConst A p ^ monomialConjugate (monomialDim A) p *
        (1 + r ^ q) ^ (-monomialDim A) * r ^ q)) (Ioi 0) :=
    IntegrableOn.congr_fun hrad_int (fun r (hr : 0 < r) ↦ by
      have hpow : r ^ (monomialDim A + q - 1) = r ^ (monomialDim A - 1) * r ^ q := by
        rw [← Real.rpow_add hr]; congr 1; ring
      rw [hpow]; ring) measurableSet_Ioi
  have hint : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
      monomialWeight A y * monomialProfile A p y ^ monomialConjugate (monomialDim A) p *
        ‖y‖ ^ q) (monomialDomain A) :=
    (integrableOn_monomialWeight_mul_norm_comp hn hA hrad_int').congr_fun
      (fun y _ ↦ by
        dsimp only
        rw [monomialProfile_rpow_monomialConjugate hn hA hp hpD y]; ring)
      (monomialDomain A).isOpen.measurableSet
  refine ⟨hint, ?_⟩
  let gMom : ℝ → ℝ := fun r ↦
    monomialNormConst A p ^ monomialConjugate (monomialDim A) p *
      (1 + r ^ q) ^ (-monomialDim A) * r ^ q
  have hrew : (fun y : EuclideanSpace ℝ (Fin n) ↦
      monomialWeight A y * monomialProfile A p y ^ monomialConjugate (monomialDim A) p *
        ‖y‖ ^ q) =
      fun y ↦ monomialWeight A y * gMom ‖y‖ := by
    ext y; dsimp only [gMom]; rw [monomialProfile_rpow_monomialConjugate hn hA hp hpD y]; ring
  rw [hrew, setIntegral_monomialWeight_mul_norm_comp hn hA gMom]
  have hr_eq : EqOn (fun r : ℝ ↦ r ^ (monomialDim A - 1) * gMom r)
      (fun r ↦ monomialNormConst A p ^ monomialConjugate (monomialDim A) p *
        (r ^ (monomialDim A + q - 1) * (1 + r ^ q) ^ (-monomialDim A))) (Ioi 0) :=
    fun r (hr : 0 < r) ↦ by
      dsimp only [gMom]
      have hpow : r ^ (monomialDim A + q - 1) = r ^ (monomialDim A - 1) * r ^ q := by
        rw [← Real.rpow_add hr]; congr 1; ring
      rw [hpow]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hr_eq, integral_const_mul,
    TauCeti.integral_rpow_mul_one_add_rpow_neg hq (by positivity) hτ, hsq, htq]
  have ha : 0 < monomialDim A * (p - 1) / p := by positivity
  have hbeta := (div_eq_iff (beta_pos ha (zero_lt_one.trans hb1)).ne').mp
    (beta_add_one_sub_one_div ha hb1)
  rw [hbeta, show q⁻¹ = (p - 1) / p from inv_div p (p - 1),
    show monomialDim A * (p - 1) / p / (monomialDim A / p - 1) =
      monomialDim A * (p - 1) / (monomialDim A - p) by field_simp [hp0.ne', hDp.ne']]
  calc
    monomialSphereConst A *
        (monomialNormConst A p ^ monomialConjugate (monomialDim A) p *
          ((p - 1) / p * (monomialDim A * (p - 1) / (monomialDim A - p) *
            beta (monomialDim A * (p - 1) / p) (monomialDim A / p))))
        = (monomialNormConst A p ^ monomialConjugate (monomialDim A) p *
            monomialMassFactor A p) *
            (monomialDim A * (p - 1) / (monomialDim A - p)) := by
          rw [monomialMassFactor_def]; ring
    _ = monomialDim A * (p - 1) / (monomialDim A - p) := by
          rw [monomialNormConst_rpow_mul_massFactor hn hA hp hpD, one_mul]

/-- Exact weighted `L^p` gradient energy of `monomialProfile A p` on `monomialDomain A`:
`∫_{monomialDomain A} x^A * ‖∇ U_{A,p}(x)‖ ^ p = monomialSobolevConst A p ^ p`. -/
theorem setIntegral_monomialWeight_mul_norm_gradient_profile_rpow {n : ℕ} (hn : 1 ≤ n)
    {A : Fin n → ℝ} (hA : ∀ i, 0 ≤ A i) {p : ℝ} (hp : 1 < p) (hpD : p < monomialDim A) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
      monomialWeight A y * ‖gradient (monomialProfile A p) y‖ ^ p) (monomialDomain A) ∧
    (∫ y in (monomialDomain A : Set (EuclideanSpace ℝ (Fin n))),
      monomialWeight A y * ‖gradient (monomialProfile A p) y‖ ^ p) =
      monomialSobolevConst A p ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hD : 0 < monomialDim A := monomialDim_pos hn hA
  have hDp : 0 < monomialDim A - p := sub_pos.mpr hpD
  have hκ : 0 < monomialNormConst A p := monomialNormConst_pos hn hA hp
  have hM : 0 < monomialMassFactor A p := monomialMassFactor_pos hn hA hp
  have hpt : ∀ y : EuclideanSpace ℝ (Fin n),
      monomialWeight A y * ‖gradient (monomialProfile A p) y‖ ^ p =
        ((monomialNormConst A p * ((monomialDim A - p) / (p - 1))) ^ p /
          monomialNormConst A p ^ monomialConjugate (monomialDim A) p) *
          (monomialWeight A y *
            monomialProfile A p y ^ monomialConjugate (monomialDim A) p *
            ‖y‖ ^ (p / (p - 1))) := fun y ↦ by
    have hbase : 0 < 1 + ‖y‖ ^ (p / (p - 1)) :=
      add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg (norm_nonneg y) _)
    rw [norm_gradient_monomialProfile hn hA hp hpD y,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hbase.le _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg y) _),
      ← Real.rpow_mul (norm_nonneg y), ← Real.rpow_mul hbase.le,
      show 1 / (p - 1) * p = p / (p - 1) by ring,
      show -monomialDim A / p * p = -monomialDim A by field_simp [hp0.ne'],
      monomialProfile_rpow_monomialConjugate hn hA hp hpD y]
    have hκstar : monomialNormConst A p ^ monomialConjugate (monomialDim A) p ≠ 0 :=
      (Real.rpow_pos_of_pos hκ _).ne'
    field_simp [hκstar]
  obtain ⟨hmom_int, hmom_eq⟩ := setIntegral_monomialWeight_mul_profile_rpow_mul_norm hn hA hp hpD
  have hint : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
      monomialWeight A y * ‖gradient (monomialProfile A p) y‖ ^ p) (monomialDomain A) :=
    IntegrableOn.congr_fun (hmom_int.const_mul _) (fun y _ ↦ (hpt y).symm)
      (monomialDomain A).isOpen.measurableSet
  refine ⟨hint, ?_⟩
  simp_rw [hpt]
  rw [integral_const_mul, hmom_eq]
  have hκ_ratio : (monomialNormConst A p * ((monomialDim A - p) / (p - 1))) ^ p /
      monomialNormConst A p ^ monomialConjugate (monomialDim A) p =
      ((monomialDim A - p) / (p - 1)) ^ p * monomialMassFactor A p ^ (p / monomialDim A) := by
    rw [Real.mul_rpow hκ.le (by positivity),
      show monomialNormConst A p ^ p * ((monomialDim A - p) / (p - 1)) ^ p /
        monomialNormConst A p ^ monomialConjugate (monomialDim A) p =
        ((monomialDim A - p) / (p - 1)) ^ p *
          (monomialNormConst A p ^ p /
            monomialNormConst A p ^ monomialConjugate (monomialDim A) p) by ring]
    congr 1
    rw [monomialNormConst_def, ← Real.rpow_mul hM.le, ← Real.rpow_mul hM.le,
      div_eq_iff (Real.rpow_pos_of_pos hM _).ne', ← Real.rpow_add hM]
    congr 1
    rw [monomialConjugate_def]
    field_simp [hp0.ne', hD.ne', hDp.ne']
    ring
  rw [hκ_ratio, monomialSobolevConst_def, ← monomialMassFactor_def,
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul hM.le,
    one_div_mul_cancel hp0.ne', Real.rpow_one, one_div_mul_eq_div]
  ring

/-- Cabré--Ros-Oton's two-parameter radial extremal bubble family
`u_{a,b}(x) = (a + b * ‖x‖ ^ (p / (p - 1))) ^ (1 - D / p)` for `a > 0`, `b > 0`. -/
@[expose] def monomialBubble {n : ℕ} (A : Fin n → ℝ) (p a b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (a + b * ‖x‖ ^ (p / (p - 1))) ^ (1 - monomialDim A / p)

/-- Unfolding lemma for `monomialBubble`. -/
theorem monomialBubble_def {n : ℕ} (A : Fin n → ℝ) (p a b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    monomialBubble A p a b x = (a + b * ‖x‖ ^ (p / (p - 1))) ^ (1 - monomialDim A / p) := rfl

/-- Evaluation formula for `monomialBubble`. -/
@[simp, grind =]
theorem monomialBubble_apply {n : ℕ} (A : Fin n → ℝ) (p a b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    monomialBubble A p a b x = (a + b * ‖x‖ ^ (p / (p - 1))) ^ (1 - monomialDim A / p) := rfl

/-- Relation between `monomialBubble A p a b` and a rescaled `monomialProfile A p`:
for `a > 0`, `b > 0`, `1 < p`, setting `λ = (a / b) ^ ((p - 1) / p)` gives
`monomialBubble A p a b x = (a ^ (1 - D / p) / κ_A(p)) * U_{A,p}(λ⁻¹ • x)`. -/
theorem monomialBubble_eq_scale_monomialProfile {n : ℕ} (hn : 1 ≤ n) {A : Fin n → ℝ}
    (hA : ∀ i, 0 ≤ A i) {p a b : ℝ} (hp : 1 < p) (ha : 0 < a) (hb : 0 < b)
    (x : EuclideanSpace ℝ (Fin n)) :
    let lam := (a / b) ^ ((p - 1) / p)
    monomialBubble A p a b x =
      (a ^ (1 - monomialDim A / p) / monomialNormConst A p) *
        monomialProfile A p (lam⁻¹ • x) := by
  intro lam
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (div_pos ha hb) _
  have hκ : 0 < monomialNormConst A p := monomialNormConst_pos hn hA hp
  have hnorm_smul : ‖lam⁻¹ • x‖ ^ (p / (p - 1)) = (b / a) * ‖x‖ ^ (p / (p - 1)) := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hlam_pos.le,
      Real.mul_rpow (inv_nonneg.mpr hlam_pos.le) (norm_nonneg x),
      Real.inv_rpow hlam_pos.le]
    congr 1
    dsimp [lam]
    rw [← Real.rpow_mul (div_nonneg ha.le hb.le),
      show (p - 1) / p * (p / (p - 1)) = 1 by field_simp [hp0.ne', hp1.ne'],
      Real.rpow_one, inv_div]
  have hexp : 1 - monomialDim A / p = -(monomialDim A - p) / p := by field_simp [hp0.ne']; ring
  have h1pos : 0 < 1 + b / a * ‖x‖ ^ (p / (p - 1)) :=
    add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (div_nonneg hb.le ha.le) (Real.rpow_nonneg (norm_nonneg x) _))
  rw [monomialBubble_def, monomialProfile_def, hnorm_smul, hexp]
  have hfactor : a + b * ‖x‖ ^ (p / (p - 1)) = a * (1 + b / a * ‖x‖ ^ (p / (p - 1))) := by
    field_simp [ha.ne']
  rw [hfactor, Real.mul_rpow ha.le h1pos.le]
  field_simp [hκ.ne']

/-- Every `monomialBubble A p a b` (`a > 0`, `b > 0`, `1 < p`) is `C¹` on `ℝⁿ`. -/
theorem contDiff_monomialBubble {n : ℕ} (hn : 1 ≤ n) {A : Fin n → ℝ} (hA : ∀ i, 0 ≤ A i)
    {p a b : ℝ} (hp : 1 < p) (ha : 0 < a) (hb : 0 < b) :
    ContDiff ℝ 1 (monomialBubble A p a b) := by
  have hfn : monomialBubble A p a b = fun x ↦
      (a ^ (1 - monomialDim A / p) / monomialNormConst A p) *
        monomialProfile A p (((a / b) ^ ((p - 1) / p))⁻¹ • x) :=
    funext (monomialBubble_eq_scale_monomialProfile hn hA hp ha hb)
  rw [hfn]
  exact contDiff_const.mul ((contDiff_monomialProfile A hp).comp (contDiff_id.const_smul _))

/-- Scaling of weighted integrals on the cone `monomialDomain A` under `x ↦ t⁻¹ • x` (`t > 0`):
`∫ x in monomialDomain A, x^A * F (t⁻¹ • x) = t ^ D * ∫ z in monomialDomain A, z^A * F z`. -/
theorem setIntegral_monomialDomain_comp_inv_smul {n : ℕ} {A : Fin n → ℝ}
    (hA : ∀ i, 0 ≤ A i) {t : ℝ} (ht : 0 < t) (F : EuclideanSpace ℝ (Fin n) → ℝ) :
    (∫ x in (monomialDomain A : Set (EuclideanSpace ℝ (Fin n))),
      monomialWeight A x * F (t⁻¹ • x)) =
      t ^ monomialDim A *
        ∫ z in (monomialDomain A : Set (EuclideanSpace ℝ (Fin n))),
          monomialWeight A z * F z := by
  let E := EuclideanSpace ℝ (Fin n)
  rw [← integral_indicator (monomialDomain A).isOpen.measurableSet,
    ← integral_indicator (monomialDomain A).isOpen.measurableSet]
  have hind : (monomialDomain A : Set E).indicator (fun x ↦ monomialWeight A x * F (t⁻¹ • x)) =
      fun x ↦ t ^ (∑ i : Fin n, A i) *
        (monomialDomain A : Set E).indicator (fun z ↦ monomialWeight A z * F z) (t⁻¹ • x) := by
    ext x
    by_cases hx : x ∈ monomialDomain A
    · have htx : t⁻¹ • x ∈ monomialDomain A := smul_mem_monomialDomain (inv_pos.mpr ht) hx
      rw [indicator_of_mem hx, indicator_of_mem htx]
      have hw := monomialWeight_smul hA ht.le (t⁻¹ • x)
      rw [smul_inv_smul₀ ht.ne'] at hw
      rw [hw]; ring
    · have htx : t⁻¹ • x ∉ monomialDomain A := fun h ↦ by
        have h1 := smul_mem_monomialDomain ht h
        rw [smul_inv_smul₀ ht.ne'] at h1
        exact hx h1
      rw [indicator_of_notMem hx, indicator_of_notMem htx, mul_zero]
  rw [hind, integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume _ ht.le,
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
    ← Real.rpow_natCast t n, ← Real.rpow_add ht, monomialDim_apply, add_comm]

/-- Integrability on `monomialDomain A` is preserved under `x ↦ t⁻¹ • x` (`t > 0`). -/
theorem integrableOn_monomialDomain_comp_inv_smul {n : ℕ} {A : Fin n → ℝ}
    (hA : ∀ i, 0 ≤ A i) {t : ℝ} (ht : 0 < t) {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IntegrableOn (fun z ↦ monomialWeight A z * F z) (monomialDomain A)) :
    IntegrableOn (fun x ↦ monomialWeight A x * F (t⁻¹ • x)) (monomialDomain A) := by
  let E := EuclideanSpace ℝ (Fin n)
  rw [← integrable_indicator_iff (monomialDomain A).isOpen.measurableSet] at hF ⊢
  have hind : (monomialDomain A : Set E).indicator (fun x ↦ monomialWeight A x * F (t⁻¹ • x)) =
      fun x ↦ t ^ (∑ i : Fin n, A i) *
        (monomialDomain A : Set E).indicator (fun z ↦ monomialWeight A z * F z) (t⁻¹ • x) := by
    ext x
    by_cases hx : x ∈ monomialDomain A
    · have htx : t⁻¹ • x ∈ monomialDomain A := smul_mem_monomialDomain (inv_pos.mpr ht) hx
      rw [indicator_of_mem hx, indicator_of_mem htx]
      have hw := monomialWeight_smul hA ht.le (t⁻¹ • x)
      rw [smul_inv_smul₀ ht.ne'] at hw
      rw [hw]; ring
    · have htx : t⁻¹ • x ∉ monomialDomain A := fun h ↦ by
        have h1 := smul_mem_monomialDomain ht h
        rw [smul_inv_smul₀ ht.ne'] at h1
        exact hx h1
      rw [indicator_of_notMem hx, indicator_of_notMem htx, mul_zero]
  rw [hind]
  have hsmul : Integrable (fun x : E ↦
      (monomialDomain A : Set E).indicator (fun z ↦ monomialWeight A z * F z) (t⁻¹ • x)) :=
    (integrable_comp_smul_iff (volume : Measure E)
      ((monomialDomain A : Set E).indicator fun z ↦ monomialWeight A z * F z)
      (inv_ne_zero ht.ne')).mpr hF
  exact hsmul.const_mul _

/-- **Attainment of the sharp monomial Sobolev constant**: for `1 ≤ n`, `∀ i, 0 ≤ A i`,
`1 < p < monomialDim A`, and `a > 0`, `b > 0`, the radial bubble
`u_{a,b}(x) = (a + b ‖x‖ ^ (p / (p - 1))) ^ (1 - D / p)` satisfies both finite positive weighted
norms and exact equality
`monomialSobolevConst A p * (∫_{monomialDomain A} x^A |u_{a,b}|^{p*}) ^ (1 / p*) =
  (∫_{monomialDomain A} x^A ‖∇u_{a,b}‖^p) ^ (1 / p)`. -/
theorem monomialBubble_extremal_eq {n : ℕ} (hn : 1 ≤ n) {A : Fin n → ℝ} (hA : ∀ i, 0 ≤ A i)
    {p a b : ℝ} (hp : 1 < p) (hpD : p < monomialDim A) (ha : 0 < a) (hb : 0 < b) :
    let pStar := monomialConjugate (monomialDim A) p
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
      monomialWeight A x * |monomialBubble A p a b x| ^ pStar) (monomialDomain A) ∧
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
      monomialWeight A x * ‖gradient (monomialBubble A p a b) x‖ ^ p) (monomialDomain A) ∧
    0 < (∫ x in (monomialDomain A : Set (EuclideanSpace ℝ (Fin n))),
      monomialWeight A x * |monomialBubble A p a b x| ^ pStar) ∧
    monomialSobolevConst A p *
        (∫ x in (monomialDomain A : Set (EuclideanSpace ℝ (Fin n))),
          monomialWeight A x * |monomialBubble A p a b x| ^ pStar) ^ (1 / pStar) =
      (∫ x in (monomialDomain A : Set (EuclideanSpace ℝ (Fin n))),
        monomialWeight A x * ‖gradient (monomialBubble A p a b) x‖ ^ p) ^ (1 / p) := by
  intro pStar
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hD : 0 < monomialDim A := monomialDim_pos hn hA
  have hDp : 0 < monomialDim A - p := sub_pos.mpr hpD
  have hpStar_pos : 0 < pStar := monomialConjugate_pos hp0 hpD
  have hS_pos : 0 < monomialSobolevConst A p := monomialSobolevConst_pos hn hA hp hpD
  set lam : ℝ := (a / b) ^ ((p - 1) / p)
  have hlam : 0 < lam := Real.rpow_pos_of_pos (div_pos ha hb) _
  set α : ℝ := a ^ (1 - monomialDim A / p) / monomialNormConst A p
  have hα : 0 < α := div_pos (Real.rpow_pos_of_pos ha _) (monomialNormConst_pos hn hA hp)
  have hbubble_eq : monomialBubble A p a b = fun x ↦ α * monomialProfile A p (lam⁻¹ • x) :=
    funext (monomialBubble_eq_scale_monomialProfile hn hA hp ha hb)
  have hgrad_bubble : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖gradient (monomialBubble A p a b) x‖ =
        α * lam⁻¹ * ‖gradient (monomialProfile A p) (lam⁻¹ • x)‖ := fun x ↦ by
    rw [hbubble_eq]
    have hd1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ lam⁻¹ • z)
        (lam⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
      (hasFDerivAt_id x).const_smul lam⁻¹
    have hd2 := hasFDerivAt_monomialProfile A hp (lam⁻¹ • x)
    have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦
        α * monomialProfile A p (lam⁻¹ • z))
        ((α * lam⁻¹) • fderiv ℝ (monomialProfile A p) (lam⁻¹ • x)) x := by
      refine ((hd2.comp x hd1).const_mul α).congr_fderiv ?_
      rw [hd2.fderiv]
      ext v; simp [mul_assoc]
    rw [gradient, gradient, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
      hd.fderiv, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hval_pt : ∀ x : EuclideanSpace ℝ (Fin n),
      monomialWeight A x * |monomialBubble A p a b x| ^ pStar =
        α ^ pStar * (monomialWeight A x *
          monomialProfile A p (lam⁻¹ • x) ^ pStar) := fun x ↦ by
    rw [hbubble_eq, abs_of_pos (mul_pos hα (monomialProfile_pos hn hA hp _)),
      Real.mul_rpow hα.le (monomialProfile_pos hn hA hp _).le]
    ring
  have hgrad_pt : ∀ x : EuclideanSpace ℝ (Fin n),
      monomialWeight A x * ‖gradient (monomialBubble A p a b) x‖ ^ p =
        (α * lam⁻¹) ^ p * (monomialWeight A x *
          ‖gradient (monomialProfile A p) (lam⁻¹ • x)‖ ^ p) := fun x ↦ by
    rw [hgrad_bubble x, Real.mul_rpow (by positivity) (norm_nonneg _)]
    ring
  have hval_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
      monomialWeight A x * |monomialBubble A p a b x| ^ pStar) (monomialDomain A) :=
    IntegrableOn.congr_fun
      ((integrableOn_monomialDomain_comp_inv_smul hA hlam
        (integrableOn_monomialWeight_mul_profile_rpow hn hA hp hpD)).const_mul (α ^ pStar))
      (fun x _ ↦ (hval_pt x).symm) (monomialDomain A).isOpen.measurableSet
  obtain ⟨hprof_grad_int, hprof_grad_eq⟩ :=
    setIntegral_monomialWeight_mul_norm_gradient_profile_rpow hn hA hp hpD
  have hgrad_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
      monomialWeight A x * ‖gradient (monomialBubble A p a b) x‖ ^ p) (monomialDomain A) :=
    IntegrableOn.congr_fun
      ((integrableOn_monomialDomain_comp_inv_smul hA hlam hprof_grad_int).const_mul
        ((α * lam⁻¹) ^ p))
      (fun x _ ↦ (hgrad_pt x).symm) (monomialDomain A).isOpen.measurableSet
  have hval_eq : (∫ x in (monomialDomain A : Set (EuclideanSpace ℝ (Fin n))),
      monomialWeight A x * |monomialBubble A p a b x| ^ pStar) =
      α ^ pStar * lam ^ monomialDim A := by
    simp_rw [hval_pt]
    rw [integral_const_mul, setIntegral_monomialDomain_comp_inv_smul hA hlam
      (fun z ↦ monomialProfile A p z ^ pStar),
      setIntegral_monomialWeight_mul_profile_rpow hn hA hp hpD, mul_one]
  have hgrad_eq : (∫ x in (monomialDomain A : Set (EuclideanSpace ℝ (Fin n))),
      monomialWeight A x * ‖gradient (monomialBubble A p a b) x‖ ^ p) =
      (α * lam⁻¹) ^ p * (lam ^ monomialDim A * monomialSobolevConst A p ^ p) := by
    simp_rw [hgrad_pt]
    rw [integral_const_mul, setIntegral_monomialDomain_comp_inv_smul hA hlam
      (fun z ↦ ‖gradient (monomialProfile A p) z‖ ^ p), hprof_grad_eq]
  refine ⟨hval_int, hgrad_int, by rw [hval_eq]; positivity, ?_⟩
  have hαlam_nn : 0 ≤ α * lam⁻¹ := by positivity
  rw [hval_eq, hgrad_eq,
    Real.mul_rpow (Real.rpow_nonneg hα.le pStar) (Real.rpow_nonneg hlam.le _),
    Real.mul_rpow (Real.rpow_nonneg hαlam_nn p)
      (mul_nonneg (Real.rpow_nonneg hlam.le _) (Real.rpow_nonneg hS_pos.le p)),
    Real.mul_rpow (Real.rpow_nonneg hlam.le _) (Real.rpow_nonneg hS_pos.le p),
    ← Real.rpow_mul hα.le, mul_one_div_cancel hpStar_pos.ne', Real.rpow_one,
    ← Real.rpow_mul hαlam_nn, mul_one_div_cancel hp0.ne', Real.rpow_one,
    ← Real.rpow_mul hS_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one,
    ← Real.rpow_mul hlam.le, ← Real.rpow_mul hlam.le]
  have hlam_exp : lam⁻¹ * lam ^ (monomialDim A * (1 / p)) =
      lam ^ (monomialDim A * (1 / pStar)) := by
    rw [← Real.rpow_neg_one lam, ← Real.rpow_add hlam]
    congr 1
    change -1 + monomialDim A * (1 / p) =
      monomialDim A * (1 / (monomialDim A * p / (monomialDim A - p)))
    field_simp [hp0.ne', hD.ne', hDp.ne']
    ring
  calc
    monomialSobolevConst A p * (α * lam ^ (monomialDim A * (1 / pStar)))
        = α * (lam ^ (monomialDim A * (1 / pStar))) * monomialSobolevConst A p := by ring
    _ = α * (lam⁻¹ * lam ^ (monomialDim A * (1 / p))) * monomialSobolevConst A p := by
          rw [← hlam_exp]
    _ = α * lam⁻¹ * (lam ^ (monomialDim A * (1 / p)) * monomialSobolevConst A p) := by ring

end Papers.arxiv_2108_04522
