module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Yaskov, "Marchenko-Pastur law for a
   random tensor model", arXiv:2111.04296, https://arxiv.org/abs/2111.04296, DOI:
   https://doi.org/10.1214/23-ecp527. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04296.SubsetQuadrupleCounting
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Probability.Independence.Integration

/-!
# Quadratic-Form Variance Inequalities for the Random Tensor Model (`arXiv:2111.04296`)

This module establishes the concentration inequalities for variances of quadratic forms
`x_pᵀ A_p x_p` in the symmetric random tensor model from Yaskov (*Electron. Commun. Probab.*
**28**, 2023, `arXiv:2111.04296`), covering diagonal matrices, zero-diagonal matrices, and
arbitrary matrices under `2 K_n d^2 ≤ n` using standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_04296.maxFourthMoment`: maximal fourth moment
  `K_n = \max_{1 ≤ α ≤ n} 𝔼[X_α^4]` of the generating coordinates `X : Fin n → Ω → ℝ`.
* `Papers.arxiv_2111_04296.IsRandomTensorModelWith`: predicate expressing that independent
  centered unit-variance coordinates `X : Fin n → Ω → ℝ` constitute `x : Ω → [n]_d → ℝ` according
  to the random tensor model, equivalent to `IsRandomTensorModel` via
  `isRandomTensorModel_iff_exists_with`.
* `Papers.arxiv_2111_04296.theorem_2_2_diag`: variance upper bound for diagonal `A_p`.
* `Papers.arxiv_2111_04296.theorem_2_2_offDiag`: variance upper bound for zero-diagonal `A_p`.
* `Papers.arxiv_2111_04296.theorem_2_2_general`: variance upper bound
  `64 K_n p d^2 / n · tr(A Aᵀ)` for arbitrary `A_p` when `2 K_n d^2 ≤ n`.
* `Papers.arxiv_2111_04296.theorem_2_2`: combined three-case variance theorem.
* `Papers.arxiv_2111_04296.variance_quadForm_symmetricTensorVector_le`: direct specialization of
  the general bound to `symmetricTensorVector (fun α ↦ X α ω)`.
* `Papers.arxiv_2111_04296.rademacherTensorModelWith_nonvacuous`: Rademacher joint non-vacuity
  witness for `IsRandomTensorModelWith` and the variance hypotheses.

## Source correspondence

* `main.tex`:
  * Theorem 2.2 (lines 128–135): `maxFourthMoment`, `IsRandomTensorModelWith`,
    `theorem_2_2_diag`, `theorem_2_2_offDiag`, `theorem_2_2_general`, `theorem_2_2`,
    `variance_quadForm_symmetricTensorVector_le`.
  * Proof of Theorem 2.2 (lines 173–217, mislabeled "Proof of Theorem 2.1." in
    the source text): diagonal covariance expansion and hypergeometric-to-binomial bound
    (lines 173–182), zero-diagonal intersection-size decomposition `Δ_t`, `Λ_c` fourth-moment
    factorization, `Γ(s, t)` fiber bound via `lemma_3_1`, and geometric series estimate
    (lines 184–211), and diagonal/off-diagonal decomposition for general `A_p` (line 212).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory

namespace Papers.arxiv_2111_04296

/-! ### Maximal fourth moment `K_n` and explicit-generator random tensor model -/

/-- Maximal fourth moment `K_n = \sup_{α : Fin n} 𝔼[X_α^4]` of a coordinate vector
`X : Fin n → Ω → ℝ` under a measure `P`. -/
def maxFourthMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) : ℝ :=
  ⨆ α : Fin n, ∫ ω, X α ω ^ 4 ∂P

lemma maxFourthMoment_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) :
    maxFourthMoment P X = ⨆ α : Fin n, ∫ ω, X α ω ^ 4 ∂P := by rfl

/-- For `1 ≤ n`, `maxFourthMoment P X` coincides with the finite maximum over `Fin n`. -/
lemma maxFourthMoment_eq_sup' {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (hn : 1 ≤ n) (X : Fin n → Ω → ℝ) :
    maxFourthMoment P X =
      (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun α ↦ ∫ ω, X α ω ^ 4 ∂P) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact (Finset.sup'_univ_eq_ciSup (fun α : Fin n ↦ ∫ ω, X α ω ^ 4 ∂P)).symm

lemma le_maxFourthMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) (α : Fin n) :
    (∫ ω, X α ω ^ 4 ∂P) ≤ maxFourthMoment P X := by
  have : Nonempty (Fin n) := ⟨α⟩
  exact le_ciSup (Finite.bddAbove_range fun β : Fin n ↦ ∫ ω, X β ω ^ 4 ∂P) α

lemma maxFourthMoment_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) :
    0 ≤ maxFourthMoment P X := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [maxFourthMoment_def]
  · exact (integral_nonneg fun _ ↦ by positivity).trans (le_maxFourthMoment P X ⟨0, hn⟩)

lemma maxFourthMoment_le_of_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (hn : 1 ≤ n) {X : Fin n → Ω → ℝ} {C : ℝ}
    (hC : ∀ α : Fin n, (∫ ω, X α ω ^ 4 ∂P) ≤ C) :
    maxFourthMoment P X ≤ C := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ciSup_le hC

lemma maxFourthMoment_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    {X : Fin n → Ω → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ α : Fin n, (∫ ω, X α ω ^ 4 ∂P) ≤ C) :
    maxFourthMoment P X ≤ C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [maxFourthMoment_def] using hC0
  · exact maxFourthMoment_le_of_pos P hn hC

/-- Predicate expressing that independent centered unit-variance coordinates `X : Fin n → Ω → ℝ`
constitute the random vector `x : Ω → [n]_d → ℝ` according to the symmetric random tensor model. -/
def IsRandomTensorModelWith {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n d : ℕ} (X : Fin n → Ω → ℝ) (x : Ω → tensorProductIndex n d → ℝ) : Prop :=
  d ≤ n ∧
  (∀ α, Measurable (X α)) ∧
  iIndepFun X P ∧
  (∀ α, Integrable (X α) P) ∧
  (∀ α, ∫ ω, X α ω ∂P = 0) ∧
  (∀ α, Integrable (fun ω ↦ X α ω ^ 2) P) ∧
  (∀ α, ∫ ω, X α ω ^ 2 ∂P = 1) ∧
  (∀ ω i, x ω i = ∏ α ∈ i.1, X α ω)

lemma isRandomTensorModelWith_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n d : ℕ} (X : Fin n → Ω → ℝ) (x : Ω → tensorProductIndex n d → ℝ) :
    IsRandomTensorModelWith P X x =
      (d ≤ n ∧ (∀ α, Measurable (X α)) ∧ iIndepFun X P ∧ (∀ α, Integrable (X α) P) ∧
        (∀ α, ∫ ω, X α ω ∂P = 0) ∧ (∀ α, Integrable (fun ω ↦ X α ω ^ 2) P) ∧
        (∀ α, ∫ ω, X α ω ^ 2 ∂P = 1) ∧ (∀ ω i, x ω i = ∏ α ∈ i.1, X α ω)) := by rfl

@[simp]
lemma isRandomTensorModelWith_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n d : ℕ} (X : Fin n → Ω → ℝ) (x : Ω → tensorProductIndex n d → ℝ) :
    IsRandomTensorModelWith P X x ↔
      d ≤ n ∧ (∀ α, Measurable (X α)) ∧ iIndepFun X P ∧ (∀ α, Integrable (X α) P) ∧
        (∀ α, ∫ ω, X α ω ∂P = 0) ∧ (∀ α, Integrable (fun ω ↦ X α ω ^ 2) P) ∧
        (∀ α, ∫ ω, X α ω ^ 2 ∂P = 1) ∧ (∀ ω i, x ω i = ∏ α ∈ i.1, X α ω) := by rfl

/-- Any explicit-generator tensor realization satisfies the standing `IsRandomTensorModel`
predicate of Definition 1.1. -/
lemma IsRandomTensorModelWith.isRandomTensorModel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n d : ℕ} {X : Fin n → Ω → ℝ} {x : Ω → tensorProductIndex n d → ℝ}
    (hx : IsRandomTensorModelWith P X x) :
    IsRandomTensorModel P n d x := by
  exact ⟨hx.1, X, hx.2⟩

/-- Equivalence between Definition 1.1 (`IsRandomTensorModel`) and the existence of explicit
generating coordinates satisfying `IsRandomTensorModelWith`. -/
lemma isRandomTensorModel_iff_exists_with {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (n d : ℕ) (x : Ω → tensorProductIndex n d → ℝ) :
    IsRandomTensorModel P n d x ↔ ∃ X : Fin n → Ω → ℝ, IsRandomTensorModelWith P X x :=
  ⟨fun ⟨hd, X, hX⟩ ↦ ⟨X, hd, hX⟩, fun ⟨_, hx⟩ ↦ hx.isRandomTensorModel⟩

/-! ### Moment, integrability, and `L^2` helper lemmas -/

private lemma abs_pow_le_one_add_pow_four (y : ℝ) {c : ℕ} (hc : c ≤ 4) :
    |y ^ c| ≤ 1 + y ^ 4 := by
  have hy4 : |y| ^ 4 = y ^ 4 := by
    calc
      |y| ^ 4 = (|y| ^ 2) ^ 2 := by ring
      _ = (y ^ 2) ^ 2 := by rw [sq_abs]
      _ = y ^ 4 := by ring
  rw [abs_pow]
  by_cases h1 : |y| ≤ 1
  · linarith [pow_le_one₀ (n := c) (abs_nonneg y) h1, show (0 : ℝ) ≤ y ^ 4 by positivity]
  · push Not at h1
    linarith [pow_le_pow_right₀ h1.le hc, hy4]

private lemma integrable_pow_of_le_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf_meas : Measurable f)
    (hf4 : Integrable (fun ω ↦ f ω ^ 4) P) {c : ℕ} (hc : c ≤ 4) :
    Integrable (fun ω ↦ f ω ^ c) P :=
  ((integrable_const (1 : ℝ)).add hf4).mono' (hf_meas.pow_const c).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ abs_pow_le_one_add_pow_four (f ω) hc)

/-- Smart constructor building `IsRandomTensorModelWith` from finite fourth moments without
requiring separate first- and second-moment integrability proofs. -/
lemma IsRandomTensorModelWith.of_fourthMoment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n d : ℕ} (hd : d ≤ n) {X : Fin n → Ω → ℝ}
    (hX_meas : ∀ α, Measurable (X α)) (hX_indep : iIndepFun X P)
    (hX_mean : ∀ α, ∫ ω, X α ω ∂P = 0) (hX_sq : ∀ α, ∫ ω, X α ω ^ 2 ∂P = 1)
    (hX4 : ∀ α, Integrable (fun ω ↦ X α ω ^ 4) P)
    {x : Ω → tensorProductIndex n d → ℝ} (hx : ∀ ω i, x ω i = ∏ α ∈ i.1, X α ω) :
    IsRandomTensorModelWith P X x := by
  have : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  exact ⟨hd, hX_meas, hX_indep,
    fun α ↦ by simpa using integrable_pow_of_le_four (hX_meas α) (hX4 α) (c := 1) (by omega),
    hX_mean,
    fun α ↦ integrable_pow_of_le_four (hX_meas α) (hX4 α) (c := 2) (by omega),
    hX_sq, hx⟩

private lemma one_le_integral_fourth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf2_int : Integrable (fun ω ↦ f ω ^ 2) P)
    (hf2 : ∫ ω, f ω ^ 2 ∂P = 1) (hf4 : Integrable (fun ω ↦ f ω ^ 4) P) :
    1 ≤ ∫ ω, f ω ^ 4 ∂P := by
  have hnonneg : 0 ≤ ∫ ω, (f ω ^ 2 - 1) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have heq : (fun ω ↦ (f ω ^ 2 - 1) ^ 2) = fun ω ↦ (f ω ^ 4 - 2 * f ω ^ 2) + 1 := by
    ext ω; ring
  have hsub : Integrable (fun ω ↦ f ω ^ 4 - 2 * f ω ^ 2) P :=
    Integrable.sub hf4 (hf2_int.const_mul 2)
  rw [heq, integral_add hsub (integrable_const 1),
    integral_sub hf4 (hf2_int.const_mul 2), integral_const_mul, hf2] at hnonneg
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hnonneg
  linarith

/-- Under unit second moments and finite fourth moments on `1 ≤ n` independent coordinates, the
maximal fourth moment satisfies `1 ≤ K_n`. -/
lemma one_le_maxFourthMoment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ℝ}
    (hX_indep : iIndepFun X P)
    (hX_sq_int : ∀ α, Integrable (fun ω ↦ X α ω ^ 2) P)
    (hX_sq : ∀ α, ∫ ω, X α ω ^ 2 ∂P = 1)
    (hX4 : ∀ α, Integrable (fun ω ↦ X α ω ^ 4) P) :
    1 ≤ maxFourthMoment P X := by
  have : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  let α₀ : Fin n := ⟨0, hn⟩
  exact (one_le_integral_fourth (hX_sq_int α₀) (hX_sq α₀) (hX4 α₀)).trans
    (le_maxFourthMoment P X α₀)

lemma IsRandomTensorModelWith.one_le_maxFourthMoment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n d : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ℝ}
    {x : Ω → tensorProductIndex n d → ℝ}
    (hx : IsRandomTensorModelWith P X x)
    (hX4 : ∀ α, Integrable (fun ω ↦ X α ω ^ 4) P) :
    1 ≤ maxFourthMoment P X :=
  Papers.arxiv_2111_04296.one_le_maxFourthMoment hn hx.2.2.1 hx.2.2.2.2.2.1
    hx.2.2.2.2.2.2.1 hX4

private lemma abs_integral_cube_le_sqrt_fourth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf_meas : Measurable f)
    (hf2_int : Integrable (fun ω ↦ f ω ^ 2) P) (hf2 : ∫ ω, f ω ^ 2 ∂P = 1)
    (hf4 : Integrable (fun ω ↦ f ω ^ 4) P) :
    |∫ ω, f ω ^ 3 ∂P| ≤ Real.sqrt (∫ ω, f ω ^ 4 ∂P) := by
  have hf3 : Integrable (fun ω ↦ f ω ^ 3) P :=
    integrable_pow_of_le_four hf_meas hf4 (by omega)
  let b : ℝ := ∫ ω, f ω ^ 3 ∂P
  have hnonneg : 0 ≤ ∫ ω, (f ω ^ 2 - b * f ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have heq : (fun ω ↦ (f ω ^ 2 - b * f ω) ^ 2) =
      fun ω ↦ (f ω ^ 4 - 2 * b * f ω ^ 3) + b ^ 2 * f ω ^ 2 := by ext ω; ring
  have hsub : Integrable (fun ω ↦ f ω ^ 4 - 2 * b * f ω ^ 3) P :=
    Integrable.sub hf4 (hf3.const_mul (2 * b))
  rw [heq, integral_add hsub (hf2_int.const_mul (b ^ 2)),
    integral_sub hf4 (hf3.const_mul (2 * b)), integral_const_mul, integral_const_mul,
    hf2] at hnonneg
  simpa [Real.sqrt_sq_eq_abs, b] using Real.sqrt_le_sqrt (show b ^ 2 ≤ ∫ ω, f ω ^ 4 ∂P by nlinarith)

private lemma integrable_finset_prod_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ι → Ω → ℝ} (hf_meas : ∀ α, Measurable (f α))
    (hf_indep : iIndepFun f P) (hf_int : ∀ α, Integrable (f α) P) (s : Finset ι) :
    Integrable (fun ω ↦ ∏ α ∈ s, f α ω) P := by
  classical
  have : IsProbabilityMeasure P := hf_indep.isProbabilityMeasure
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hind : IndepFun (∏ β ∈ s, f β) (f a) P :=
      hf_indep.indepFun_finsetProd_of_notMem hf_meas ha
    have ih' : Integrable (∏ β ∈ s, f β) P := by
      rwa [show (∏ β ∈ s, f β) = fun ω ↦ ∏ β ∈ s, f β ω from by ext ω; simp]
    have hfun : (fun ω ↦ ∏ α ∈ insert a s, f α ω) = (∏ β ∈ s, f β) * f a := by
      ext ω; simp [Finset.prod_insert ha, mul_comm]
    rw [hfun]
    exact hind.integrable_mul ih' (hf_int a)

private lemma integrable_prod_pow_of_le_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ α, Measurable (X α))
    (hX_indep : iIndepFun X P) (hX4 : ∀ α, Integrable (fun ω ↦ X α ω ^ 4) P)
    (e : Fin n → ℕ) (he : ∀ α, e α ≤ 4) :
    Integrable (fun ω ↦ ∏ α : Fin n, X α ω ^ e α) P := by
  have : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  exact integrable_finset_prod_of_iIndepFun
    (fun α ↦ (hX_meas α).pow_const (e α))
    (hX_indep.comp (fun α (y : ℝ) ↦ y ^ e α) (fun α ↦ measurable_id.pow_const (e α)))
    (fun α ↦ integrable_pow_of_le_four (hX_meas α) (hX4 α) (he α)) Finset.univ

private lemma integral_prod_pow_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ α, Measurable (X α))
    (hX_indep : iIndepFun X P) (e : Fin n → ℕ) :
    ∫ ω, (∏ α : Fin n, X α ω ^ e α) ∂P = ∏ α : Fin n, ∫ ω, X α ω ^ e α ∂P :=
  hX_indep.integral_fun_prod_comp (f := fun α (y : ℝ) ↦ y ^ e α)
    (fun α ↦ (hX_meas α).aemeasurable)
    (fun α ↦ (measurable_id.pow_const (e α)).aestronglyMeasurable)

private lemma integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, Integrable (f i) P := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
      clear ha ih hf
      induction s using Finset.induction_on with
      | empty => simp
      | insert b t hb iht =>
        have ht : ∀ i ∈ t, Integrable (f i) P := fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
        have hfun : (fun ω ↦ ∑ i ∈ insert b t, f i ω) = fun ω ↦ f b ω + ∑ i ∈ t, f i ω := by
          ext ω; exact Finset.sum_insert hb
        rw [hfun]
        exact (hs b (Finset.mem_insert_self b t)).add (iht ht)
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s)) hsum_int,
      Finset.sum_insert ha, ih hs]

private lemma norm_toLp_two_eq_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ‖hf.toLp f‖ = Real.sqrt (∫ ω, f ω ^ 2 ∂P) := by
  have hsq : ‖hf.toLp f‖ ^ 2 = ∫ ω, f ω ^ 2 ∂P := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with ω hω
    simp [hω, sq]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma sqrt_integral_add_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Real.sqrt (∫ ω, (f ω + g ω) ^ 2 ∂P) ≤
      Real.sqrt (∫ ω, f ω ^ 2 ∂P) + Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  let hfg : MemLp (f + g) 2 P := hf.add hg
  change Real.sqrt (∫ ω, (f + g) ω ^ 2 ∂P) ≤ _
  rw [← norm_toLp_two_eq_sqrt_integral_sq hfg, ← norm_toLp_two_eq_sqrt_integral_sq hf,
    ← norm_toLp_two_eq_sqrt_integral_sq hg, MemLp.toLp_add hf hg]
  exact norm_add_le _ _

private lemma memLp_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sqrt_integral_finset_sum_sq_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    Real.sqrt (∫ ω, (∑ i ∈ s, f i ω) ^ 2 ∂P) ≤
      ∑ i ∈ s, Real.sqrt (∫ ω, f i ω ^ 2 ∂P) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun ω ↦ (∑ i ∈ insert a s, f i ω) ^ 2) =
        fun ω ↦ (f a ω + ∑ i ∈ s, f i ω) ^ 2 := by
      ext ω; rw [Finset.sum_insert ha]
    have hs_mem : ∀ i ∈ s, MemLp (f i) 2 P := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [hfun, Finset.sum_insert ha]
    linarith [sqrt_integral_add_sq_le (hf a (Finset.mem_insert_self a s))
      (memLp_finset_sum hs_mem), ih hs_mem]

private lemma sqrt_variance_add_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Real.sqrt (variance (fun ω ↦ f ω + g ω) P) ≤
      Real.sqrt (variance f P) + Real.sqrt (variance g P) := by
  have hfg : MemLp (fun ω ↦ f ω + g ω) 2 P := hf.add hg
  rw [variance_eq_integral hf.aestronglyMeasurable.aemeasurable,
    variance_eq_integral hg.aestronglyMeasurable.aemeasurable,
    variance_eq_integral hfg.aestronglyMeasurable.aemeasurable]
  have heq : (fun ω ↦ ((f ω + g ω) - ∫ ω', (f ω' + g ω') ∂P) ^ 2) =
      fun ω ↦ ((f ω - ∫ ω', f ω' ∂P) + (g ω - ∫ ω', g ω' ∂P)) ^ 2 := by
    ext ω; rw [integral_add (hf.integrable one_le_two) (hg.integrable one_le_two)]; ring
  rw [heq]
  exact sqrt_integral_add_sq_le (hf.sub (memLp_const _)) (hg.sub (memLp_const _))

private lemma sum_mul_sq_le_sq_mul_sq {ι : Type*} (s : Finset ι) (u v : ι → ℝ) :
    (∑ i ∈ s, u i * v i) ^ 2 ≤ (∑ i ∈ s, u i ^ 2) * (∑ i ∈ s, v i ^ 2) := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (u i * v j - u j * v i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hid : (∑ i ∈ s, ∑ j ∈ s, (u i * v j - u j * v i) ^ 2) =
      2 * ((∑ i ∈ s, u i ^ 2) * (∑ j ∈ s, v j ^ 2) - (∑ i ∈ s, u i * v i) ^ 2) := by
    have hstep : ∀ i j, (u i * v j - u j * v i) ^ 2 =
        u i ^ 2 * v j ^ 2 + v i ^ 2 * u j ^ 2 - 2 * ((u i * v i) * (u j * v j)) :=
      fun _ _ ↦ by ring
    simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  linarith

private lemma trace_mul_transpose_eq_sum_sq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    (A * Aᵀ).trace = ∑ i : ι, ∑ j : ι, A i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

private lemma trace_mul_transpose_eq_sum_prod {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    (A * Aᵀ).trace = ∑ p : ι × ι, A p.1 p.2 ^ 2 := by
  rw [trace_mul_transpose_eq_sum_sq]
  exact (Fintype.sum_prod_type' fun i j ↦ A i j ^ 2).symm

private lemma trace_mul_transpose_nonneg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    0 ≤ (A * Aᵀ).trace := by
  rw [trace_mul_transpose_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma quadForm_eq_sum {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (A *ᵥ v) = ∑ i : ι, ∑ j : ι, A i j * (v i * v j) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma quadForm_eq_sum_prod {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (A *ᵥ v) = ∑ p : ι × ι, A p.1 p.2 * (v p.1 * v p.2) := by
  rw [quadForm_eq_sum]
  exact (Fintype.sum_prod_type' fun i j ↦ A i j * (v i * v j)).symm

private lemma entry_eq_prod_pow {Ω : Type*} {n d : ℕ} {X : Fin n → Ω → ℝ}
    {x : Ω → tensorProductIndex n d → ℝ} (hx : ∀ ω i, x ω i = ∏ α ∈ i.1, X α ω)
    (ω : Ω) (i : tensorProductIndex n d) :
    x ω i = ∏ α : Fin n, X α ω ^ (if α ∈ i.1 then 1 else 0) := by
  rw [hx ω i, ← Finset.univ_inter i.1, ← Finset.prod_ite_mem]
  exact Finset.prod_congr rfl fun α _ ↦ by by_cases hα : α ∈ i.1 <;> simp [hα]

private lemma x_mul_x_eq_prod_pow {Ω : Type*} {n d : ℕ} {X : Fin n → Ω → ℝ}
    {x : Ω → tensorProductIndex n d → ℝ} (hx : ∀ ω i, x ω i = ∏ α ∈ i.1, X α ω)
    (ω : Ω) (i j : tensorProductIndex n d) :
    x ω i * x ω j =
      ∏ α : Fin n, X α ω ^ ((if α ∈ i.1 then 1 else 0) + (if α ∈ j.1 then 1 else 0)) := by
  rw [entry_eq_prod_pow hx ω i, entry_eq_prod_pow hx ω j, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun α _ ↦ (pow_add (X α ω) _ _).symm

private lemma x_sq_eq_prod_pow {Ω : Type*} {n d : ℕ} {X : Fin n → Ω → ℝ}
    {x : Ω → tensorProductIndex n d → ℝ} (hx : ∀ ω i, x ω i = ∏ α ∈ i.1, X α ω)
    (ω : Ω) (i : tensorProductIndex n d) :
    x ω i ^ 2 = ∏ α : Fin n, X α ω ^ (if α ∈ i.1 then 2 else 0) := by
  rw [sq, x_mul_x_eq_prod_pow hx ω i i]
  exact Finset.prod_congr rfl fun α _ ↦ by by_cases hα : α ∈ i.1 <;> simp [hα]

private lemma x_mul_four_eq_prod_coverCount {Ω : Type*} {n d : ℕ} {X : Fin n → Ω → ℝ}
    {x : Ω → tensorProductIndex n d → ℝ} (hx : ∀ ω i, x ω i = ∏ α ∈ i.1, X α ω)
    (ω : Ω) (i j k l : tensorProductIndex n d) :
    x ω i * x ω j * x ω k * x ω l = ∏ α : Fin n, X α ω ^ coverCount i j k l α := by
  rw [mul_assoc (x ω i * x ω j), x_mul_x_eq_prod_pow hx ω i j, x_mul_x_eq_prod_pow hx ω k l,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α _ ↦ ?_
  rw [← pow_add, coverCount_apply]
  congr 1; omega

private lemma memLp_two_entry_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} {X : Fin n → Ω → ℝ} {x : Ω → tensorProductIndex n d → ℝ}
    (hx : IsRandomTensorModelWith P X x) (hX4 : ∀ α, Integrable (fun ω ↦ X α ω ^ 4) P)
    (i j : tensorProductIndex n d) :
    MemLp (fun ω ↦ x ω i * x ω j) 2 P := by
  rcases hx with ⟨_, hX_meas, hX_indep, _, _, _, _, hx_eq⟩
  have hmeas : Measurable (fun ω ↦ x ω i * x ω j) := by
    have hfun : (fun ω ↦ x ω i * x ω j) = fun ω ↦ (∏ α ∈ i.1, X α ω) * (∏ α ∈ j.1, X α ω) := by
      ext ω; rw [hx_eq, hx_eq]
    rw [hfun]
    exact (Finset.measurable_prod i.1 fun α _ ↦ hX_meas α).mul
      (Finset.measurable_prod j.1 fun α _ ↦ hX_meas α)
  rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
  have hfun4 : (fun ω ↦ (x ω i * x ω j) ^ 2) =
      fun ω ↦ ∏ α : Fin n, X α ω ^ coverCount i j i j α := by
    ext ω
    exact (by ring : (x ω i * x ω j) ^ 2 = x ω i * x ω j * x ω i * x ω j).trans
      (x_mul_four_eq_prod_coverCount hx_eq ω i j i j)
  rw [hfun4]
  exact integrable_prod_pow_of_le_four hX_meas hX_indep hX4 _ (coverCount_le_four i j i j)

private lemma memLp_two_entry_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} {X : Fin n → Ω → ℝ} {x : Ω → tensorProductIndex n d → ℝ}
    (hx : IsRandomTensorModelWith P X x) (hX4 : ∀ α, Integrable (fun ω ↦ X α ω ^ 4) P)
    (i : tensorProductIndex n d) :
    MemLp (fun ω ↦ x ω i ^ 2) 2 P := by
  simpa [sq] using memLp_two_entry_mul hx hX4 i i

/-! ### Diagonal case of the variance inequality -/

private lemma card_inter_eq_of_fixed_left {n d t : ℕ} (ht : t ≤ d)
    (i : tensorProductIndex n d) :
    (Finset.univ.filter fun j : tensorProductIndex n d ↦ (i.1 ∩ j.1).card = t).card =
      d.choose t * (n - d).choose (d - t) := by
  let S := i.1.powersetCard t ×ˢ (Finset.univ \ i.1).powersetCard (d - t)
  have hS_card : S.card = d.choose t * (n - d).choose (d - t) := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ i.1), Finset.card_univ, Fintype.card_fin,
      i.2]
  rw [← hS_card]
  refine Finset.card_bij
    (fun j _ ↦ (i.1 ∩ j.1, j.1 \ i.1))
    (fun j hj ↦ ?_)
    (fun j₁ _ j₂ _ h ↦ ?_)
    (fun uv huv ↦ ?_)
  · have hij : (i.1 ∩ j.1).card = t := (Finset.mem_filter.1 hj).2
    have hdiff_card : (j.1 \ i.1).card = d - t := by
      have h := Finset.card_sdiff_add_card_inter j.1 i.1
      rw [j.2, Finset.inter_comm, hij] at h; omega
    exact Finset.mem_product.2
      ⟨Finset.mem_powersetCard.2 ⟨Finset.inter_subset_left, hij⟩,
        Finset.mem_powersetCard.2 ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _)
          (Finset.Subset.refl _), hdiff_card⟩⟩
  · rcases Prod.ext_iff.1 h with ⟨h1, h2⟩
    dsimp only at h1 h2
    apply Subtype.ext
    rw [← Finset.sdiff_union_inter j₁.1 i.1, ← Finset.sdiff_union_inter j₂.1 i.1,
      Finset.inter_comm j₁.1, Finset.inter_comm j₂.1, h1, h2]
  · rcases Finset.mem_product.1 huv with ⟨hu, hv⟩
    rcases Finset.mem_powersetCard.1 hu with ⟨hu_sub, hu_card⟩
    rcases Finset.mem_powersetCard.1 hv with ⟨hv_sub, hv_card⟩
    have hv_disj_i : Disjoint i.1 uv.2 :=
      Finset.disjoint_of_subset_right hv_sub Finset.disjoint_sdiff
    have huv_disj : Disjoint uv.1 uv.2 := Finset.disjoint_of_subset_left hu_sub hv_disj_i
    let j : tensorProductIndex n d :=
      ⟨uv.1 ∪ uv.2, by rw [Finset.card_union_of_disjoint huv_disj, hu_card, hv_card]; omega⟩
    have hij_eq : i.1 ∩ j.1 = uv.1 := by
      change i.1 ∩ (uv.1 ∪ uv.2) = uv.1
      rw [Finset.inter_union_distrib_left, Finset.inter_eq_right.2 hu_sub,
        Finset.disjoint_iff_inter_eq_empty.1 hv_disj_i, Finset.union_empty]
    have hji_eq : j.1 \ i.1 = uv.2 := by
      change (uv.1 ∪ uv.2) \ i.1 = uv.2
      rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.2 hu_sub,
        Finset.sdiff_eq_self_of_disjoint hv_disj_i.symm, Finset.empty_union]
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, by rw [hij_eq, hu_card]⟩,
      Prod.ext hij_eq hji_eq⟩

private lemma choose_sub_pow_le {n d t : ℕ} (ht : t ≤ d) (hd : d ≤ n) :
    (n - d).choose (d - t) * n ^ t ≤ n.choose d * d ^ t := by
  let b := d - t
  have hdesc1 : (n - d).descFactorial b ≤ (n - t).descFactorial b :=
    Nat.descFactorial_le b (Nat.sub_le_sub_left ht n)
  have hdesc2 : d.descFactorial t * n ^ t ≤ d ^ t * n.descFactorial t := by
    have hnt : n ^ t = ∏ _m ∈ Finset.range t, n := by simp
    have hdt : d ^ t = ∏ _m ∈ Finset.range t, d := by simp
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, hnt, hdt,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun m _ ↦ ?_
    by_cases hmd : m ≤ d
    · have hmn : m ≤ n := hmd.trans hd
      zify [hmd, hmn]; nlinarith
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hmd), zero_mul]; exact Nat.zero_le _
  have hfact : b.factorial * d.descFactorial t = d.factorial :=
    Nat.factorial_mul_descFactorial ht
  have hmul :
      d.factorial * ((n - d).choose b * n ^ t) ≤ d.factorial * (n.choose d * d ^ t) := by
    calc
      d.factorial * ((n - d).choose b * n ^ t)
          = (b.factorial * (n - d).choose b) * (d.descFactorial t * n ^ t) := by
        rw [← hfact]; ring
      _ = (n - d).descFactorial b * (d.descFactorial t * n ^ t) := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
      _ ≤ (n - t).descFactorial b * (d ^ t * n.descFactorial t) := Nat.mul_le_mul hdesc1 hdesc2
      _ = ((n - t).descFactorial (d - t) * n.descFactorial t) * d ^ t := by ring
      _ = n.descFactorial d * d ^ t := by rw [Nat.descFactorial_mul_descFactorial ht]
      _ = d.factorial * (n.choose d * d ^ t) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
  exact Nat.le_of_mul_le_mul_left hmul (Nat.factorial_pos d)

private lemma choose_sub_le_choose_mul_div_pow {n d t : ℕ} (hn : 1 ≤ n) (ht : t ≤ d)
    (hd : d ≤ n) :
    ((n - d).choose (d - t) : ℝ) ≤ (n.choose d : ℝ) * ((d : ℝ) / (n : ℝ)) ^ t := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hn_pos t)]
  exact_mod_cast choose_sub_pow_le ht hd

private lemma covariance_entry_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} {X : Fin n → Ω → ℝ} {x : Ω → tensorProductIndex n d → ℝ}
    (hx : IsRandomTensorModelWith P X x) (hX4 : ∀ α, Integrable (fun ω ↦ X α ω ^ 4) P)
    (i j : tensorProductIndex n d) :
    covariance (fun ω ↦ x ω i ^ 2) (fun ω ↦ x ω j ^ 2) P =
      (∏ β ∈ i.1 ∩ j.1, ∫ ω, X β ω ^ 4 ∂P) - 1 := by
  have hmem_i := memLp_two_entry_sq hx hX4 i
  have hmem_j := memLp_two_entry_sq hx hX4 j
  rcases hx with ⟨_, hX_meas, hX_indep, _, _, _, hX_sq, hx_eq⟩
  have : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  rw [covariance_eq_sub hmem_i hmem_j]
  have hint_single : ∀ m : tensorProductIndex n d, ∫ ω, x ω m ^ 2 ∂P = 1 := fun m ↦ by
    have hfun : (fun ω ↦ x ω m ^ 2) = fun ω ↦ ∏ α : Fin n, X α ω ^ (if α ∈ m.1 then 2 else 0) := by
      ext ω; exact x_sq_eq_prod_pow hx_eq ω m
    rw [hfun, integral_prod_pow_eq hX_meas hX_indep]
    exact Finset.prod_eq_one fun α _ ↦ by by_cases hα : α ∈ m.1 <;> simp [hα, hX_sq α]
  have hint_prod :
      ∫ ω, x ω i ^ 2 * x ω j ^ 2 ∂P = ∏ β ∈ i.1 ∩ j.1, ∫ ω, X β ω ^ 4 ∂P := by
    have hfun : (fun ω ↦ x ω i ^ 2 * x ω j ^ 2) =
        fun ω ↦ ∏ α : Fin n,
          X α ω ^ ((if α ∈ i.1 then 2 else 0) + (if α ∈ j.1 then 2 else 0)) := by
      ext ω
      rw [x_sq_eq_prod_pow hx_eq ω i, x_sq_eq_prod_pow hx_eq ω j, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun α _ ↦ (pow_add (X α ω) _ _).symm
    rw [hfun, integral_prod_pow_eq hX_meas hX_indep, ← Finset.univ_inter (i.1 ∩ j.1),
      ← Finset.prod_ite_mem]
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    by_cases hi : α ∈ i.1 <;> by_cases hj : α ∈ j.1 <;> simp [hi, hj, hX_sq α]
  change (∫ ω, x ω i ^ 2 * x ω j ^ 2 ∂P) - (∫ ω, x ω i ^ 2 ∂P) * (∫ ω, x ω j ^ 2 ∂P) = _
  rw [hint_prod, hint_single i, hint_single j, mul_one]

/-- Variance upper bound for quadratic forms `xᵀ A x` of a diagonal matrix `A` in the symmetric
random tensor model: `Var(xᵀ A x) ≤ \binom{n}{d} tr(A Aᵀ) ((1 + K_n d / n)^d - 1)`. -/
theorem theorem_2_2_diag {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} (hd : 1 ≤ d) (hdn : 16 * d ≤ n)
    {X : Fin n → Ω → ℝ} {x : Ω → tensorProductIndex n d → ℝ}
    (hx : IsRandomTensorModelWith P X x)
    (hX4 : ∀ α, Integrable (fun ω ↦ X α ω ^ 4) P)
    (A : Matrix (tensorProductIndex n d) (tensorProductIndex n d) ℝ)
    (hA_diag : ∀ i j, i ≠ j → A i j = 0) :
    ProbabilityTheory.variance (fun ω ↦ x ω ⬝ᵥ (A *ᵥ x ω)) P ≤
      (n.choose d : ℝ) * (A * Aᵀ).trace *
        ((1 + maxFourthMoment P X * (d : ℝ) / (n : ℝ)) ^ d - 1) := by
  have hn1 : 1 ≤ n := by omega
  have hd_le_n : d ≤ n := hx.1
  have : IsProbabilityMeasure P := hx.2.2.1.isProbabilityMeasure
  let K := maxFourthMoment P X
  have hK0 : 0 ≤ K := maxFourthMoment_nonneg P X
  have hquad_diag : (fun ω ↦ x ω ⬝ᵥ (A *ᵥ x ω)) =
      fun ω ↦ ∑ i : tensorProductIndex n d, A i i * x ω i ^ 2 := by
    ext ω
    rw [quadForm_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · ring
    · intro j _ hji; rw [hA_diag i j hji.symm, zero_mul]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have htrace_diag : (A * Aᵀ).trace = ∑ i : tensorProductIndex n d, A i i ^ 2 := by
    rw [trace_mul_transpose_eq_sum_sq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_eq_single i ?_ ?_
    · intro j _ hji; rw [hA_diag i j hji.symm, zero_pow two_ne_zero]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hmem : ∀ i : tensorProductIndex n d, MemLp (fun ω ↦ A i i * x ω i ^ 2) 2 P :=
    fun i ↦ (memLp_two_entry_sq hx hX4 i).const_mul (A i i)
  rw [hquad_diag, variance_fun_sum hmem]
  have hcov_bound : ∀ i j : tensorProductIndex n d,
      covariance (fun ω ↦ A i i * x ω i ^ 2) (fun ω ↦ A j j * x ω j ^ 2) P ≤
        if (i.1 ∩ j.1).card = 0 then 0
        else ((A i i ^ 2 + A j j ^ 2) / 2) * K ^ (i.1 ∩ j.1).card := by
    intro i j
    rw [covariance_const_mul_left, covariance_const_mul_right, covariance_entry_sq_eq hx hX4 i j]
    split_ifs with h0
    · rw [Finset.card_eq_zero.1 h0, Finset.prod_empty, sub_self, mul_zero, mul_zero]
    · have hprod_ge : 1 ≤ ∏ β ∈ i.1 ∩ j.1, ∫ ω, X β ω ^ 4 ∂P :=
        Finset.one_le_prod₀ fun β _ ↦
          one_le_integral_fourth (hx.2.2.2.2.2.1 β) (hx.2.2.2.2.2.2.1 β) (hX4 β)
      have hprod_le : (∏ β ∈ i.1 ∩ j.1, ∫ ω, X β ω ^ 4 ∂P) ≤ K ^ (i.1 ∩ j.1).card := by
        calc
          (∏ β ∈ i.1 ∩ j.1, ∫ ω, X β ω ^ 4 ∂P) ≤ ∏ _β ∈ i.1 ∩ j.1, K :=
            Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ by positivity)
              (fun β _ ↦ le_maxFourthMoment P X β)
          _ = K ^ (i.1 ∩ j.1).card := Finset.prod_const _
      have hab : A i i * A j j ≤ (A i i ^ 2 + A j j ^ 2) / 2 := by
        nlinarith [sq_nonneg (A i i - A j j)]
      calc
        A i i * (A j j * ((∏ β ∈ i.1 ∩ j.1, ∫ ω, X β ω ^ 4 ∂P) - 1))
            = (A i i * A j j) * ((∏ β ∈ i.1 ∩ j.1, ∫ ω, X β ω ^ 4 ∂P) - 1) := by ring
        _ ≤ ((A i i ^ 2 + A j j ^ 2) / 2) * ((∏ β ∈ i.1 ∩ j.1, ∫ ω, X β ω ^ 4 ∂P) - 1) :=
          mul_le_mul_of_nonneg_right hab (by linarith)
        _ ≤ ((A i i ^ 2 + A j j ^ 2) / 2) * K ^ (i.1 ∩ j.1).card :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hsymm_sum :
      (∑ i : tensorProductIndex n d, ∑ j : tensorProductIndex n d,
        if (i.1 ∩ j.1).card = 0 then (0 : ℝ)
        else ((A i i ^ 2 + A j j ^ 2) / 2) * K ^ (i.1 ∩ j.1).card) =
      ∑ i : tensorProductIndex n d, A i i ^ 2 *
        (∑ j ∈ Finset.univ.filter (fun j : tensorProductIndex n d ↦ (i.1 ∩ j.1).card ≠ 0),
          K ^ (i.1 ∩ j.1).card) := by
    have hswap :
        (∑ i : tensorProductIndex n d, ∑ j : tensorProductIndex n d,
          if (i.1 ∩ j.1).card = 0 then (0 : ℝ) else A j j ^ 2 * K ^ (i.1 ∩ j.1).card) =
        ∑ i : tensorProductIndex n d, ∑ j : tensorProductIndex n d,
          if (i.1 ∩ j.1).card = 0 then (0 : ℝ) else A i i ^ 2 * K ^ (i.1 ∩ j.1).card := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [Finset.inter_comm]
    have hsplit : ∀ i j : tensorProductIndex n d,
        (if (i.1 ∩ j.1).card = 0 then (0 : ℝ)
          else ((A i i ^ 2 + A j j ^ 2) / 2) * K ^ (i.1 ∩ j.1).card) =
        (1 / 2 : ℝ) * (if (i.1 ∩ j.1).card = 0 then 0 else A i i ^ 2 * K ^ (i.1 ∩ j.1).card) +
        (1 / 2 : ℝ) * (if (i.1 ∩ j.1).card = 0 then 0 else A j j ^ 2 * K ^ (i.1 ∩ j.1).card) := by
      intro i j; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hswap]
    rw [show ∀ y : ℝ, (1 / 2 : ℝ) * y + (1 / 2 : ℝ) * y = y from fun _ ↦ by ring]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp_all
  have hinner_eq : ∀ i : tensorProductIndex n d,
      (∑ j ∈ Finset.univ.filter (fun j : tensorProductIndex n d ↦ (i.1 ∩ j.1).card ≠ 0),
        K ^ (i.1 ∩ j.1).card) =
      ∑ t ∈ Finset.Icc 1 d, K ^ t * (d.choose t : ℝ) * ((n - d).choose (d - t) : ℝ) := by
    intro i
    have hmaps : ∀ j ∈ Finset.univ.filter (fun j : tensorProductIndex n d ↦ (i.1 ∩ j.1).card ≠ 0),
        (i.1 ∩ j.1).card ∈ Finset.Icc 1 d := fun j hj ↦
      Finset.mem_Icc.2 ⟨Nat.pos_of_ne_zero (Finset.mem_filter.1 hj).2,
        (Finset.card_le_card Finset.inter_subset_left).trans_eq i.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht_mem := Finset.mem_Icc.1 ht
    have hfilt :
        ((Finset.univ.filter (fun j : tensorProductIndex n d ↦ (i.1 ∩ j.1).card ≠ 0)).filter
          (fun j ↦ (i.1 ∩ j.1).card = t)) =
        Finset.univ.filter (fun j : tensorProductIndex n d ↦ (i.1 ∩ j.1).card = t) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt, Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.1 hj).2],
      Finset.sum_const, card_inter_eq_of_fixed_left ht_mem.2 i, nsmul_eq_mul, Nat.cast_mul]
    ring
  have hsum_t_le :
      (∑ t ∈ Finset.Icc 1 d, K ^ t * (d.choose t : ℝ) * ((n - d).choose (d - t) : ℝ)) ≤
      (n.choose d : ℝ) * ((1 + K * (d : ℝ) / (n : ℝ)) ^ d - 1) := by
    have hbinom :
        (1 + K * (d : ℝ) / (n : ℝ)) ^ d - 1 =
          ∑ t ∈ Finset.Icc 1 d, (d.choose t : ℝ) * (K * (d : ℝ) / (n : ℝ)) ^ t := by
      have hpow := add_pow (K * (d : ℝ) / (n : ℝ)) 1 d
      rw [add_comm (K * (d : ℝ) / (n : ℝ)) 1] at hpow
      have hrange : Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) := by
        ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hpow, hrange, Finset.sum_insert (by simp)]
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
        add_sub_cancel_left]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hbinom, Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have hch := choose_sub_le_choose_mul_div_pow hn1 (Finset.mem_Icc.1 ht).2 hd_le_n
    calc
      K ^ t * (d.choose t : ℝ) * ((n - d).choose (d - t) : ℝ)
          ≤ K ^ t * (d.choose t : ℝ) * ((n.choose d : ℝ) * ((d : ℝ) / (n : ℝ)) ^ t) :=
        mul_le_mul_of_nonneg_left hch (by positivity)
      _ = (n.choose d : ℝ) * ((d.choose t : ℝ) * (K * (d : ℝ) / (n : ℝ)) ^ t) := by
        rw [mul_div_assoc, mul_pow]; ring
  calc
    (∑ i : tensorProductIndex n d, ∑ j : tensorProductIndex n d,
      covariance (fun ω ↦ A i i * x ω i ^ 2) (fun ω ↦ A j j * x ω j ^ 2) P)
        ≤ ∑ i : tensorProductIndex n d, ∑ j : tensorProductIndex n d,
            if (i.1 ∩ j.1).card = 0 then (0 : ℝ)
            else ((A i i ^ 2 + A j j ^ 2) / 2) * K ^ (i.1 ∩ j.1).card :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcov_bound i j
    _ = (∑ i : tensorProductIndex n d, A i i ^ 2) *
          (∑ t ∈ Finset.Icc 1 d, K ^ t * (d.choose t : ℝ) * ((n - d).choose (d - t) : ℝ)) := by
      rw [hsymm_sum, Finset.sum_congr rfl fun i _ ↦ by rw [hinner_eq i], ← Finset.sum_mul]
    _ ≤ (A * Aᵀ).trace * ((n.choose d : ℝ) * ((1 + K * (d : ℝ) / (n : ℝ)) ^ d - 1)) := by
      rw [← htrace_diag]
      exact mul_le_mul_of_nonneg_left hsum_t_le (trace_mul_transpose_nonneg A)
    _ = (n.choose d : ℝ) * (A * Aᵀ).trace * ((1 + K * (d : ℝ) / (n : ℝ)) ^ d - 1) := by ring

/-! ### Zero-diagonal case of the variance inequality -/

private def pairLayer (n d t : ℕ) :
    Finset (tensorProductIndex n d × tensorProductIndex n d) :=
  Finset.univ.filter fun p ↦ (p.1.1 ∩ p.2.1).card = t

private def deltaTerm {Ω : Type*} {n d : ℕ}
    (A : Matrix (tensorProductIndex n d) (tensorProductIndex n d) ℝ)
    (x : Ω → tensorProductIndex n d → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ p ∈ pairLayer n d t, A p.1 p.2 * (x ω p.1 * x ω p.2)

private lemma eq_of_card_inter_eq_d {n d : ℕ} {i j : tensorProductIndex n d}
    (h : (i.1 ∩ j.1).card = d) : i = j := by
  apply Subtype.ext
  have hi_eq : i.1 ∩ j.1 = i.1 :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [i.2, h])
  exact Finset.eq_of_subset_of_card_le (hi_eq ▸ Finset.inter_subset_right) (by rw [i.2, j.2])

private lemma integral_entry_mul_eq_zero_of_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} {X : Fin n → Ω → ℝ} {x : Ω → tensorProductIndex n d → ℝ}
    (hx : IsRandomTensorModelWith P X x) {i j : tensorProductIndex n d} (hij : i ≠ j) :
    ∫ ω, x ω i * x ω j ∂P = 0 := by
  rcases hx with ⟨_, hX_meas, hX_indep, _, hX_mean, _, _, hx_eq⟩
  have hnot_sub : ¬ i.1 ⊆ j.1 := fun hsub ↦
    hij (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [i.2, j.2])))
  obtain ⟨α₀, hα₀_i, hα₀_j⟩ := Finset.not_subset.1 hnot_sub
  have hfun : (fun ω ↦ x ω i * x ω j) =
      fun ω ↦ ∏ α : Fin n, X α ω ^ ((if α ∈ i.1 then 1 else 0) + (if α ∈ j.1 then 1 else 0)) := by
    ext ω; exact x_mul_x_eq_prod_pow hx_eq ω i j
  rw [hfun, integral_prod_pow_eq hX_meas hX_indep]
  exact Finset.prod_eq_zero (Finset.mem_univ α₀) (by simp [hα₀_i, hα₀_j, hX_mean α₀])

private lemma integral_four_entries_eq_prod_lambdaSet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n d : ℕ} {X : Fin n → Ω → ℝ} {x : Ω → tensorProductIndex n d → ℝ}
    (hx : IsRandomTensorModelWith P X x) (i j k l : tensorProductIndex n d) :
    ∫ ω, x ω i * x ω j * x ω k * x ω l ∂P =
      (∏ α ∈ lambdaSet 1 i j k l, ∫ ω, X α ω ∂P) *
      (∏ β ∈ lambdaSet 2 i j k l, ∫ ω, X β ω ^ 2 ∂P) *
      (∏ γ ∈ lambdaSet 3 i j k l, ∫ ω, X γ ω ^ 3 ∂P) *
      (∏ δ ∈ lambdaSet 4 i j k l, ∫ ω, X δ ω ^ 4 ∂P) := by
  rcases hx with ⟨_, hX_meas, hX_indep, _, _, _, _, hx_eq⟩
  have : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  have hfun : (fun ω ↦ x ω i * x ω j * x ω k * x ω l) =
      fun ω ↦ ∏ α : Fin n, X α ω ^ coverCount i j k l α := by
    ext ω; exact x_mul_four_eq_prod_coverCount hx_eq ω i j k l
  rw [hfun, integral_prod_pow_eq hX_meas hX_indep]
  have hmaps : ∀ α ∈ (Finset.univ : Finset (Fin n)), coverCount i j k l α ∈ Finset.range 5 :=
    fun α _ ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (coverCount_le_four i j k l α))
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  have hstep : ∀ c : ℕ,
      (∏ α ∈ Finset.univ.filter (fun α ↦ coverCount i j k l α = c),
        ∫ ω, X α ω ^ coverCount i j k l α ∂P) =
      ∏ α ∈ lambdaSet c i j k l, ∫ ω, X α ω ^ c ∂P := fun c ↦ by
    rw [← lambdaSet_def]
    exact Finset.prod_congr rfl fun α hα ↦ by rw [mem_lambdaSet.1 hα]
  simp only [hstep, Finset.prod_range_succ, Finset.prod_range_zero, pow_zero, integral_const,
    probReal_univ, smul_eq_mul, mul_one, Finset.prod_const_one, pow_one, one_mul]

private lemma integral_four_entries_eq_zero_of_lambdaSet_one_ne_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n d : ℕ}
    {X : Fin n → Ω → ℝ} {x : Ω → tensorProductIndex n d → ℝ}
    (hx : IsRandomTensorModelWith P X x) {i j k l : tensorProductIndex n d}
    (h1 : (lambdaSet 1 i j k l).card ≠ 0) :
    ∫ ω, x ω i * x ω j * x ω k * x ω l ∂P = 0 := by
  rw [integral_four_entries_eq_prod_lambdaSet hx i j k l]
  obtain ⟨α₀, hα₀⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h1)
  rw [Finset.prod_eq_zero hα₀ (hx.2.2.2.2.1 α₀), zero_mul, zero_mul, zero_mul]

private lemma abs_integral_four_entries_le_of_lambdaSet_one_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n d : ℕ}
    {X : Fin n → Ω → ℝ} {x : Ω → tensorProductIndex n d → ℝ}
    (hx : IsRandomTensorModelWith P X x)
    (hX4 : ∀ α, Integrable (fun ω ↦ X α ω ^ 4) P)
    {i j k l : tensorProductIndex n d}
    (h1 : (lambdaSet 1 i j k l).card = 0) :
    |∫ ω, x ω i * x ω j * x ω k * x ω l ∂P| ≤
      maxFourthMoment P X ^
        ((lambdaSet 3 i j k l).card / 2 + (lambdaSet 4 i j k l).card) := by
  have : IsProbabilityMeasure P := hx.2.2.1.isProbabilityMeasure
  let K := maxFourthMoment P X
  have hK0 : 0 ≤ K := maxFourthMoment_nonneg P X
  rw [integral_four_entries_eq_prod_lambdaSet hx i j k l, Finset.card_eq_zero.1 h1,
    Finset.prod_empty, one_mul, Finset.prod_eq_one (fun β _ ↦ hx.2.2.2.2.2.2.1 β),
    one_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
  let m := (lambdaSet 3 i j k l).card / 2
  have hcard_eq : (lambdaSet 3 i j k l).card = 2 * m := by
    have hm := Nat.even_iff.1 (even_card_lambdaSet_three h1); omega
  have hprod3 : (∏ γ ∈ lambdaSet 3 i j k l, |∫ ω, X γ ω ^ 3 ∂P|) ≤ K ^ m := by
    calc
      (∏ γ ∈ lambdaSet 3 i j k l, |∫ ω, X γ ω ^ 3 ∂P|)
          ≤ ∏ _γ ∈ lambdaSet 3 i j k l, Real.sqrt K :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun γ _ ↦
          (abs_integral_cube_le_sqrt_fourth (hx.2.1 γ) (hx.2.2.2.2.2.1 γ)
            (hx.2.2.2.2.2.2.1 γ) (hX4 γ)).trans (Real.sqrt_le_sqrt (le_maxFourthMoment P X γ))
      _ = Real.sqrt K ^ (lambdaSet 3 i j k l).card := Finset.prod_const _
      _ = (Real.sqrt K ^ 2) ^ m := by rw [hcard_eq, pow_mul]
      _ = K ^ m := by rw [Real.sq_sqrt hK0]
  have hprod4 :
      (∏ δ ∈ lambdaSet 4 i j k l, |∫ ω, X δ ω ^ 4 ∂P|) ≤ K ^ (lambdaSet 4 i j k l).card := by
    calc
      (∏ δ ∈ lambdaSet 4 i j k l, |∫ ω, X δ ω ^ 4 ∂P|) ≤ ∏ _δ ∈ lambdaSet 4 i j k l, K :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun δ _ ↦ by
          rw [abs_of_nonneg (integral_nonneg fun _ ↦ by positivity)]
          exact le_maxFourthMoment P X δ
      _ = K ^ (lambdaSet 4 i j k l).card := Finset.prod_const _
  calc
    (∏ γ ∈ lambdaSet 3 i j k l, |∫ ω, X γ ω ^ 3 ∂P|) *
        (∏ δ ∈ lambdaSet 4 i j k l, |∫ ω, X δ ω ^ 4 ∂P|)
        ≤ K ^ m * K ^ (lambdaSet 4 i j k l).card :=
      mul_le_mul hprod3 hprod4 (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (pow_nonneg hK0 _)
    _ = K ^ (m + (lambdaSet 4 i j k l).card) := (pow_add K _ _).symm

private lemma integral_deltaTerm_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} {X : Fin n → Ω → ℝ} {x : Ω → tensorProductIndex n d → ℝ}
    (hx : IsRandomTensorModelWith P X x)
    (hX4 : ∀ α, Integrable (fun ω ↦ X α ω ^ 4) P)
    (A : Matrix (tensorProductIndex n d) (tensorProductIndex n d) ℝ) (t : ℕ) :
    ∫ ω, deltaTerm A x t ω ^ 2 ∂P ≤
      (∑ p ∈ pairLayer n d t, A p.1 p.2 ^ 2) *
        (∑ s ∈ Finset.range (t + 1), maxFourthMoment P X ^ s * (gammaCount n d s t : ℝ)) := by
  let K := maxFourthMoment P X
  have hK0 : 0 ≤ K := maxFourthMoment_nonneg P X
  have hexpand : (fun ω ↦ deltaTerm A x t ω ^ 2) =
      fun ω ↦ ∑ r ∈ pairLayer n d t ×ˢ pairLayer n d t,
        (A r.1.1 r.1.2 * A r.2.1 r.2.2) * (x ω r.1.1 * x ω r.1.2 * x ω r.2.1 * x ω r.2.2) := by
    ext ω
    simp only [deltaTerm, sq, Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint : ∀ r ∈ pairLayer n d t ×ˢ pairLayer n d t,
      Integrable (fun ω ↦ (A r.1.1 r.1.2 * A r.2.1 r.2.2) *
        (x ω r.1.1 * x ω r.1.2 * x ω r.2.1 * x ω r.2.2)) P := fun r _ ↦ by
    refine Integrable.const_mul ?_ _
    have hfun : (fun ω ↦ x ω r.1.1 * x ω r.1.2 * x ω r.2.1 * x ω r.2.2) =
        fun ω ↦ ∏ α : Fin n, X α ω ^ coverCount r.1.1 r.1.2 r.2.1 r.2.2 α := by
      ext ω; exact x_mul_four_eq_prod_coverCount hx.2.2.2.2.2.2.2 ω _ _ _ _
    rw [hfun]
    exact integrable_prod_pow_of_le_four hx.2.1 hx.2.2.1 hX4 _ (coverCount_le_four _ _ _ _)
  rw [hexpand, integral_sum_finset _ hint]
  let P0 := (pairLayer n d t ×ˢ pairLayer n d t).filter fun r ↦
    (lambdaSet 1 r.1.1 r.1.2 r.2.1 r.2.2).card = 0
  have hfilter_zero :
      (∑ r ∈ pairLayer n d t ×ˢ pairLayer n d t,
        ∫ ω, (A r.1.1 r.1.2 * A r.2.1 r.2.2) *
          (x ω r.1.1 * x ω r.1.2 * x ω r.2.1 * x ω r.2.2) ∂P) =
      ∑ r ∈ P0, (A r.1.1 r.1.2 * A r.2.1 r.2.2) *
        ∫ ω, x ω r.1.1 * x ω r.1.2 * x ω r.2.1 * x ω r.2.2 ∂P := by
    simp_rw [integral_const_mul]
    rw [← Finset.sum_filter_add_sum_filter_not (pairLayer n d t ×ˢ pairLayer n d t)
      (fun r ↦ (lambdaSet 1 r.1.1 r.1.2 r.2.1 r.2.2).card = 0)]
    have hvanish :
        (∑ r ∈ (pairLayer n d t ×ˢ pairLayer n d t).filter
          (fun r ↦ ¬ (lambdaSet 1 r.1.1 r.1.2 r.2.1 r.2.2).card = 0),
          (A r.1.1 r.1.2 * A r.2.1 r.2.2) *
            ∫ ω, x ω r.1.1 * x ω r.1.2 * x ω r.2.1 * x ω r.2.2 ∂P) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        rw [integral_four_entries_eq_zero_of_lambdaSet_one_ne_zero hx (Finset.mem_filter.1 hr).2,
          mul_zero]
    rw [hvanish, add_zero]
  rw [hfilter_zero]
  have hmaps_s : ∀ r ∈ P0,
      ((lambdaSet 3 r.1.1 r.1.2 r.2.1 r.2.2).card / 2 +
        (lambdaSet 4 r.1.1 r.1.2 r.2.1 r.2.2).card) ∈ Finset.range (t + 1) := by
    intro r hr
    rcases Finset.mem_filter.1 hr with ⟨hr_prod, hr_1⟩
    rcases Finset.mem_product.1 hr_prod with ⟨hr_p, hr_q⟩
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (le_of_mem_quadrupleSet
      (mem_quadrupleSet_iff_div.2
        ⟨(Finset.mem_filter.1 hr_p).2, (Finset.mem_filter.1 hr_q).2, hr_1, rfl⟩)))
  have hstep_r :
      (∑ r ∈ P0, (A r.1.1 r.1.2 * A r.2.1 r.2.2) *
        ∫ ω, x ω r.1.1 * x ω r.1.2 * x ω r.2.1 * x ω r.2.2 ∂P) ≤
      ∑ r ∈ P0, |A r.1.1 r.1.2 * A r.2.1 r.2.2| *
        K ^ ((lambdaSet 3 r.1.1 r.1.2 r.2.1 r.2.2).card / 2 +
          (lambdaSet 4 r.1.1 r.1.2 r.2.1 r.2.2).card) := by
    refine Finset.sum_le_sum fun r hr ↦ ?_
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_integral_four_entries_le_of_lambdaSet_one_zero hx hX4 (Finset.mem_filter.1 hr).2)
      (abs_nonneg _)
  have hfiber_s :
      (∑ r ∈ P0, |A r.1.1 r.1.2 * A r.2.1 r.2.2| *
        K ^ ((lambdaSet 3 r.1.1 r.1.2 r.2.1 r.2.2).card / 2 +
          (lambdaSet 4 r.1.1 r.1.2 r.2.1 r.2.2).card)) =
      ∑ s ∈ Finset.range (t + 1), K ^ s *
        ∑ q ∈ quadrupleSet n d s t, |A q.1 q.2.1 * A q.2.2.1 q.2.2.2| := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_s]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun r _ ↦ (r.1.1, r.1.2, r.2.1, r.2.2))
      (fun r hr ↦ ?_) (fun _ _ _ _ h ↦ ?_) (fun q hq ↦ ?_) (fun r hr ↦ ?_)
    · rcases Finset.mem_filter.1 hr with ⟨hr_P0, hs_eq⟩
      rcases Finset.mem_filter.1 hr_P0 with ⟨hr_prod, hr_1⟩
      rcases Finset.mem_product.1 hr_prod with ⟨hr_p, hr_q⟩
      exact mem_quadrupleSet_iff_div.2
        ⟨(Finset.mem_filter.1 hr_p).2, (Finset.mem_filter.1 hr_q).2, hr_1, hs_eq⟩
    · rcases Prod.ext_iff.1 h with ⟨h1, h2⟩
      rcases Prod.ext_iff.1 h2 with ⟨h21, h22⟩
      rcases Prod.ext_iff.1 h22 with ⟨h3, h4⟩
      exact Prod.ext (Prod.ext h1 h21) (Prod.ext h3 h4)
    · rcases mem_quadrupleSet_iff_div.1
        (show (q.1, q.2.1, q.2.2.1, q.2.2.2) ∈ quadrupleSet n d s t from hq) with
        ⟨hij, hkl, h1, hs_eq⟩
      exact ⟨((q.1, q.2.1), (q.2.2.1, q.2.2.2)), Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hkl⟩⟩, h1⟩, hs_eq⟩, rfl⟩
    · rw [(Finset.mem_filter.1 hr).2, mul_comm]
  have hquad_cauchy : ∀ s : ℕ,
      (∑ q ∈ quadrupleSet n d s t, |A q.1 q.2.1 * A q.2.2.1 q.2.2.2|) ≤
        (gammaCount n d s t : ℝ) * ∑ p ∈ pairLayer n d t, A p.1 p.2 ^ 2 := fun s ↦ by
    have hle :
        (∑ q ∈ quadrupleSet n d s t, |A q.1 q.2.1 * A q.2.2.1 q.2.2.2|) ≤
        ∑ q ∈ quadrupleSet n d s t, (A q.1 q.2.1 ^ 2 + A q.2.2.1 q.2.2.2 ^ 2) / 2 := by
      refine Finset.sum_le_sum fun q _ ↦ ?_
      rw [abs_mul]
      nlinarith [sq_nonneg (|A q.1 q.2.1| - |A q.2.2.1 q.2.2.2|), sq_abs (A q.1 q.2.1),
        sq_abs (A q.2.2.1 q.2.2.2)]
    have heq :
        (∑ q ∈ quadrupleSet n d s t, (A q.1 q.2.1 ^ 2 + A q.2.2.1 q.2.2.2 ^ 2) / 2) =
        (gammaCount n d s t : ℝ) * ∑ p ∈ pairLayer n d t, A p.1 p.2 ^ 2 := by
      simp_rw [show ∀ q : tensorProductIndex n d × tensorProductIndex n d ×
          tensorProductIndex n d × tensorProductIndex n d,
          (A q.1 q.2.1 ^ 2 + A q.2.2.1 q.2.2.2 ^ 2) / 2 =
            (1 / 2 : ℝ) * A q.1 q.2.1 ^ 2 + (1 / 2 : ℝ) * A q.2.2.1 q.2.2.2 ^ 2 from
        fun _ ↦ by ring, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [sum_quadrupleSet_fst_eq n d s t (fun i j ↦ A i j ^ 2),
        sum_quadrupleSet_snd_eq n d s t (fun i j ↦ A i j ^ 2), ← pairLayer]
      ring
    exact hle.trans_eq heq
  calc
    (∑ r ∈ P0, (A r.1.1 r.1.2 * A r.2.1 r.2.2) *
        ∫ ω, x ω r.1.1 * x ω r.1.2 * x ω r.2.1 * x ω r.2.2 ∂P)
        ≤ ∑ s ∈ Finset.range (t + 1), K ^ s *
            ∑ q ∈ quadrupleSet n d s t, |A q.1 q.2.1 * A q.2.2.1 q.2.2.2| :=
      hstep_r.trans_eq hfiber_s
    _ ≤ ∑ s ∈ Finset.range (t + 1),
          K ^ s * ((gammaCount n d s t : ℝ) * ∑ p ∈ pairLayer n d t, A p.1 p.2 ^ 2) :=
      Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hquad_cauchy s) (pow_nonneg hK0 s)
    _ = (∑ p ∈ pairLayer n d t, A p.1 p.2 ^ 2) *
          (∑ s ∈ Finset.range (t + 1), K ^ s * (gammaCount n d s t : ℝ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma geom_sum_two_telescoping (a b : ℝ) (m : ℕ) :
    (b - a) * (∑ t ∈ Finset.range m, a ^ (m - 1 - t) * b ^ t) = b ^ m - a ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hsplit :
        (∑ t ∈ Finset.range m, a ^ (m - t) * b ^ t) =
          a * ∑ t ∈ Finset.range m, a ^ (m - 1 - t) * b ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hexp : m - t = (m - 1 - t) + 1 := by have := Finset.mem_range.1 ht; omega
      rw [hexp, pow_succ]; ring
    rw [hsplit]
    calc
      (b - a) * (a * (∑ t ∈ Finset.range m, a ^ (m - 1 - t) * b ^ t) + b ^ m)
          = a * ((b - a) * ∑ t ∈ Finset.range m, a ^ (m - 1 - t) * b ^ t) + (b - a) * b ^ m := by
        ring
      _ = a * (b ^ m - a ^ m) + (b - a) * b ^ m := by rw [ih]
      _ = b ^ (m + 1) - a ^ (m + 1) := by ring

private lemma offDiag_series_le {n d : ℕ} (hd : 1 ≤ d) (hdn : 16 * d ≤ n)
    {K : ℝ} (hK1 : 1 ≤ K) :
    (∑ t ∈ Finset.range d,
      (16 * (d : ℝ) / (n : ℝ)) ^ (d - t) * (1 + 2 * K * (d : ℝ) / (n : ℝ)) ^ t) ≤
    (1 + 2 * K * (d : ℝ) / (n : ℝ)) ^ d * (16 * (d : ℝ) / (n : ℝ)) * (min d 8 : ℕ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hdn_real : 16 * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
  let a : ℝ := 16 * (d : ℝ) / (n : ℝ)
  let b : ℝ := 1 + 2 * K * (d : ℝ) / (n : ℝ)
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := (div_le_one hn_pos).2 hdn_real
  have hb1 : 1 ≤ b := by
    have h0 : 0 ≤ 2 * K * (d : ℝ) / (n : ℝ) := by positivity
    linarith
  have hb0 : 0 ≤ b := by linarith
  have hbound_d :
      (∑ t ∈ Finset.range d, a ^ (d - t) * b ^ t) ≤ b ^ d * a * (d : ℝ) := by
    calc
      (∑ t ∈ Finset.range d, a ^ (d - t) * b ^ t) ≤ ∑ _t ∈ Finset.range d, a * b ^ d := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have ht_lt : t < d := Finset.mem_range.1 ht
        have ha_pow : a ^ (d - t) ≤ a := by
          simpa using pow_le_pow_of_le_one ha0 ha1 (show 1 ≤ d - t by omega)
        exact mul_le_mul ha_pow (pow_le_pow_right₀ hb1 ht_lt.le) (pow_nonneg hb0 t) ha0
      _ = b ^ d * a * (d : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hbound_8 :
      (∑ t ∈ Finset.range d, a ^ (d - t) * b ^ t) ≤ b ^ d * a * 8 := by
    have hfactor_a :
        (∑ t ∈ Finset.range d, a ^ (d - t) * b ^ t) =
          a * ∑ t ∈ Finset.range d, a ^ (d - 1 - t) * b ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hexp : d - t = (d - 1 - t) + 1 := by have := Finset.mem_range.1 ht; omega
      rw [hexp, pow_succ]; ring
    have hba_ge : (1 / 8 : ℝ) ≤ b - a := by
      have hd_div : (d : ℝ) / (n : ℝ) ≤ 1 / 16 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
      have hKd : (d : ℝ) / (n : ℝ) ≤ K * (d : ℝ) / (n : ℝ) := by
        rw [mul_div_assoc]; exact le_mul_of_one_le_left (by positivity) hK1
      have hsub : b - a = 1 + 2 * (K * (d : ℝ) / (n : ℝ)) - 16 * ((d : ℝ) / (n : ℝ)) := by
        simp only [a, b]; ring
      linarith
    have htel : (b - a) * (∑ t ∈ Finset.range d, a ^ (d - t) * b ^ t) ≤ a * b ^ d := by
      rw [hfactor_a, ← mul_assoc, mul_comm (b - a) a, mul_assoc, geom_sum_two_telescoping]
      nlinarith [pow_nonneg ha0 d]
    have hS_nonneg : 0 ≤ ∑ t ∈ Finset.range d, a ^ (d - t) * b ^ t :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg ha0 _) (pow_nonneg hb0 _)
    linarith [(mul_le_mul_of_nonneg_right hba_ge hS_nonneg).trans htel]
  by_cases hd8 : d ≤ 8
  · rw [Nat.min_eq_left hd8]; exact hbound_d
  · rw [Nat.min_eq_right (by omega)]; simpa using hbound_8

/-- Variance upper bound for quadratic forms `xᵀ A x` of a zero-diagonal matrix `A` in the
symmetric random tensor model:
`Var(xᵀ A x) ≤ \binom{n}{d} tr(A Aᵀ) (1 + 2 K_n d / n)^d (16 d / n) (d ∧ 8)`. -/
theorem theorem_2_2_offDiag {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} (hd : 1 ≤ d) (hdn : 16 * d ≤ n)
    {X : Fin n → Ω → ℝ} {x : Ω → tensorProductIndex n d → ℝ}
    (hx : IsRandomTensorModelWith P X x)
    (hX4 : ∀ α, Integrable (fun ω ↦ X α ω ^ 4) P)
    (A : Matrix (tensorProductIndex n d) (tensorProductIndex n d) ℝ)
    (hA_zeroDiag : ∀ i, A i i = 0) :
    ProbabilityTheory.variance (fun ω ↦ x ω ⬝ᵥ (A *ᵥ x ω)) P ≤
      (n.choose d : ℝ) * (A * Aᵀ).trace *
        ((1 + 2 * maxFourthMoment P X * (d : ℝ) / (n : ℝ)) ^ d *
          (16 * (d : ℝ) / (n : ℝ)) * (min d 8 : ℕ)) := by
  have hd_le_n : d ≤ n := hx.1
  have : IsProbabilityMeasure P := hx.2.2.1.isProbabilityMeasure
  let K := maxFourthMoment P X
  have hK1 : 1 ≤ K := hx.one_le_maxFourthMoment (by omega) hX4
  have hK0 : 0 ≤ K := maxFourthMoment_nonneg P X
  have hmaps_pair : ∀ p ∈ (Finset.univ :
      Finset (tensorProductIndex n d × tensorProductIndex n d)),
      (p.1.1 ∩ p.2.1).card ∈ Finset.range (d + 1) := fun p _ ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le
      ((Finset.card_le_card Finset.inter_subset_left).trans_eq p.1.2))
  have hquad_decomp : ∀ ω, x ω ⬝ᵥ (A *ᵥ x ω) = ∑ t ∈ Finset.range d, deltaTerm A x t ω := by
    intro ω
    rw [quadForm_eq_sum_prod, ← Finset.sum_fiberwise_of_maps_to hmaps_pair, Finset.sum_range_succ]
    have hd_zero :
        (∑ p ∈ Finset.univ.filter
          (fun p : tensorProductIndex n d × tensorProductIndex n d ↦ (p.1.1 ∩ p.2.1).card = d),
          A p.1 p.2 * (x ω p.1 * x ω p.2)) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        rw [eq_of_card_inter_eq_d (Finset.mem_filter.1 hp).2, hA_zeroDiag p.2, zero_mul]
    rw [hd_zero, add_zero]
    rfl
  have hmem_delta : ∀ t ∈ Finset.range d, MemLp (deltaTerm A x t) 2 P := fun _ _ ↦
    memLp_finset_sum fun p _ ↦ (memLp_two_entry_mul hx hX4 p.1 p.2).const_mul (A p.1 p.2)
  have hmem_quad : MemLp (fun ω ↦ x ω ⬝ᵥ (A *ᵥ x ω)) 2 P := by
    have hfun : (fun ω ↦ x ω ⬝ᵥ (A *ᵥ x ω)) = fun ω ↦ ∑ t ∈ Finset.range d, deltaTerm A x t ω :=
      funext hquad_decomp
    rw [hfun]; exact memLp_finset_sum hmem_delta
  have hmean_zero : ∫ ω, (x ω ⬝ᵥ (A *ᵥ x ω)) ∂P = 0 := by
    have hfun : (fun ω ↦ x ω ⬝ᵥ (A *ᵥ x ω)) =
        fun ω ↦ ∑ p : tensorProductIndex n d × tensorProductIndex n d,
          A p.1 p.2 * (x ω p.1 * x ω p.2) := funext fun ω ↦ quadForm_eq_sum_prod A (x ω)
    rw [hfun, integral_sum_finset Finset.univ fun p _ ↦
      ((memLp_two_entry_mul hx hX4 p.1 p.2).const_mul (A p.1 p.2)).integrable one_le_two]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hp : p.1 = p.2
    · rw [hp, hA_zeroDiag p.2]; simp
    · rw [integral_const_mul, integral_entry_mul_eq_zero_of_ne hx hp, mul_zero]
  have hvar_eq :
      variance (fun ω ↦ x ω ⬝ᵥ (A *ᵥ x ω)) P = ∫ ω, (x ω ⬝ᵥ (A *ᵥ x ω)) ^ 2 ∂P :=
    variance_of_integral_eq_zero hmem_quad.aestronglyMeasurable.aemeasurable hmean_zero
  have hsqrt_minkowski :
      Real.sqrt (variance (fun ω ↦ x ω ⬝ᵥ (A *ᵥ x ω)) P) ≤
        ∑ t ∈ Finset.range d, Real.sqrt (∫ ω, deltaTerm A x t ω ^ 2 ∂P) := by
    rw [hvar_eq]
    simp_rw [hquad_decomp]
    exact sqrt_integral_finset_sum_sq_le hmem_delta
  have hsqrt_step :
      (∑ t ∈ Finset.range d, Real.sqrt (∫ ω, deltaTerm A x t ω ^ 2 ∂P)) ≤
        ∑ t ∈ Finset.range d,
          Real.sqrt (∑ p ∈ pairLayer n d t, A p.1 p.2 ^ 2) *
            Real.sqrt (∑ s ∈ Finset.range (t + 1), K ^ s * (gammaCount n d s t : ℝ)) :=
    Finset.sum_le_sum fun t _ ↦
      (Real.sqrt_le_sqrt (integral_deltaTerm_sq_le hx hX4 A t)).trans_eq
        (Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
  have hvar_cs :
      variance (fun ω ↦ x ω ⬝ᵥ (A *ᵥ x ω)) P ≤
        (∑ t ∈ Finset.range d, ∑ p ∈ pairLayer n d t, A p.1 p.2 ^ 2) *
          (∑ t ∈ Finset.range d,
            ∑ s ∈ Finset.range (t + 1), K ^ s * (gammaCount n d s t : ℝ)) := by
    have hsq_le := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hsqrt_minkowski.trans hsqrt_step) 2
    rw [Real.sq_sqrt (variance_nonneg _ _)] at hsq_le
    refine hsq_le.trans ((sum_mul_sq_le_sq_mul_sq (Finset.range d) _ _).trans_eq ?_)
    congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    · exact Finset.sum_congr rfl fun _ _ ↦
        Real.sq_sqrt (Finset.sum_nonneg fun s _ ↦
          mul_nonneg (pow_nonneg hK0 s) (Nat.cast_nonneg _))
  have hlayer_le_trace :
      (∑ t ∈ Finset.range d, ∑ p ∈ pairLayer n d t, A p.1 p.2 ^ 2) ≤ (A * Aᵀ).trace := by
    rw [trace_mul_transpose_eq_sum_prod, ← Finset.sum_fiberwise_of_maps_to hmaps_pair,
      Finset.sum_range_succ]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hgamma_sum_le :
      (∑ t ∈ Finset.range d, ∑ s ∈ Finset.range (t + 1), K ^ s * (gammaCount n d s t : ℝ)) ≤
        (n.choose d : ℝ) *
          (∑ t ∈ Finset.range d,
            (16 * (d : ℝ) / (n : ℝ)) ^ (d - t) * (1 + 2 * K * (d : ℝ) / (n : ℝ)) ^ t) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht_lt : t < d := Finset.mem_range.1 ht
    have hbinom_t :
        (1 + 2 * K * (d : ℝ) / (n : ℝ)) ^ t =
          ∑ s ∈ Finset.range (t + 1), (t.choose s : ℝ) * (2 * K * (d : ℝ) / (n : ℝ)) ^ s := by
      have hpow := add_pow (2 * K * (d : ℝ) / (n : ℝ)) 1 t
      rw [add_comm (2 * K * (d : ℝ) / (n : ℝ)) 1] at hpow
      rw [hpow]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
    rw [hbinom_t, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hs_le : s ≤ t := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
    have hl3 := lemma_3_1 ht_lt hd_le_n s
    simp only [hs_le, ↓reduceIte, mul_one] at hl3
    have hexp_split : d - (t - s) = (d - t) + s := by omega
    calc
      K ^ s * (gammaCount n d s t : ℝ)
          ≤ K ^ s * ((2 : ℝ) ^ (4 * (d - t)) * (n.choose d : ℝ) * (t.choose s : ℝ) *
              (2 : ℝ) ^ s * ((d : ℝ) / (n : ℝ)) ^ (d - (t - s))) :=
        mul_le_mul_of_nonneg_left hl3 (pow_nonneg hK0 s)
      _ = (n.choose d : ℝ) * (16 * (d : ℝ) / (n : ℝ)) ^ (d - t) *
            ((t.choose s : ℝ) * (2 * K * (d : ℝ) / (n : ℝ)) ^ s) := by
        rw [hexp_split, pow_add ((d : ℝ) / (n : ℝ)), pow_mul (2 : ℝ) 4 (d - t)]
        norm_num
        rw [mul_div_assoc (16 : ℝ), mul_pow (16 : ℝ), mul_div_assoc (2 * K), mul_pow (2 * K)]
        ring
  have hsum_gamma_nonneg :
      0 ≤ ∑ t ∈ Finset.range d, ∑ s ∈ Finset.range (t + 1), K ^ s * (gammaCount n d s t : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun s _ ↦
      mul_nonneg (pow_nonneg hK0 s) (Nat.cast_nonneg _)
  calc
    variance (fun ω ↦ x ω ⬝ᵥ (A *ᵥ x ω)) P
        ≤ (∑ t ∈ Finset.range d, ∑ p ∈ pairLayer n d t, A p.1 p.2 ^ 2) *
            (∑ t ∈ Finset.range d,
              ∑ s ∈ Finset.range (t + 1), K ^ s * (gammaCount n d s t : ℝ)) := hvar_cs
    _ ≤ (A * Aᵀ).trace *
          ((n.choose d : ℝ) *
            (∑ t ∈ Finset.range d,
              (16 * (d : ℝ) / (n : ℝ)) ^ (d - t) * (1 + 2 * K * (d : ℝ) / (n : ℝ)) ^ t)) :=
      mul_le_mul hlayer_le_trace hgamma_sum_le hsum_gamma_nonneg (trace_mul_transpose_nonneg A)
    _ ≤ (A * Aᵀ).trace * ((n.choose d : ℝ) *
          ((1 + 2 * K * (d : ℝ) / (n : ℝ)) ^ d *
            (16 * (d : ℝ) / (n : ℝ)) * (min d 8 : ℕ))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (offDiag_series_le hd hdn hK1) (Nat.cast_nonneg _))
        (trace_mul_transpose_nonneg A)
    _ = (n.choose d : ℝ) * (A * Aᵀ).trace *
          ((1 + 2 * K * (d : ℝ) / (n : ℝ)) ^ d *
            (16 * (d : ℝ) / (n : ℝ)) * (min d 8 : ℕ)) := by
      ring

/-! ### Arbitrary matrix case under `2 K_n d^2 ≤ n` and combined theorem -/

private lemma exp_sub_one_le_mul_exp {z : ℝ} :
    Real.exp z - 1 ≤ z * Real.exp z := by
  have h1 : 1 - z ≤ Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg z)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  linarith

private lemma exp_half_le_sq : Real.exp (1 / 2 : ℝ) ≤ ((16 / 15 : ℝ) ^ 4) ^ 2 := by
  have h16 : Real.exp (1 / 16 : ℝ) ≤ 16 / 15 := by
    have h := Real.add_one_le_exp (-1 / 16 : ℝ)
    have hmul := mul_le_mul_of_nonneg_right (show (15 / 16 : ℝ) ≤ Real.exp (-1 / 16) by linarith)
      (Real.exp_nonneg (1 / 16 : ℝ))
    rw [← Real.exp_add, show (-1 / 16 : ℝ) + 1 / 16 = 0 by ring, Real.exp_zero] at hmul
    linarith
  have heq : Real.exp (1 / 2 : ℝ) = Real.exp (1 / 16 : ℝ) ^ 8 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [heq, show ((16 / 15 : ℝ) ^ 4) ^ 2 = (16 / 15 : ℝ) ^ 8 by ring]
  exact pow_le_pow_left₀ (Real.exp_nonneg _) h16 8

private lemma exp_one_le_sq : Real.exp 1 ≤ ((16 / 15 : ℝ) ^ 8) ^ 2 := by
  have heq : Real.exp (1 : ℝ) = Real.exp (1 / 2 : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h1 : Real.exp (1 / 2 : ℝ) ≤ (16 / 15 : ℝ) ^ 8 := by
    simpa [show ((16 / 15 : ℝ) ^ 4) ^ 2 = (16 / 15 : ℝ) ^ 8 by ring] using exp_half_le_sq
  rw [heq]
  exact pow_le_pow_left₀ (Real.exp_nonneg _) h1 2

private lemma memLp_two_quadForm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} {X : Fin n → Ω → ℝ} {x : Ω → tensorProductIndex n d → ℝ}
    (hx : IsRandomTensorModelWith P X x) (hX4 : ∀ α, Integrable (fun ω ↦ X α ω ^ 4) P)
    (A : Matrix (tensorProductIndex n d) (tensorProductIndex n d) ℝ) :
    MemLp (fun ω ↦ x ω ⬝ᵥ (A *ᵥ x ω)) 2 P := by
  have hfun : (fun ω ↦ x ω ⬝ᵥ (A *ᵥ x ω)) =
      fun ω ↦ ∑ p : tensorProductIndex n d × tensorProductIndex n d,
        A p.1 p.2 * (x ω p.1 * x ω p.2) := funext fun ω ↦ quadForm_eq_sum_prod A (x ω)
  rw [hfun]
  exact memLp_finset_sum fun p _ ↦
    (memLp_two_entry_mul hx hX4 p.1 p.2).const_mul (A p.1 p.2)

/-- Variance upper bound for quadratic forms `xᵀ A x` of an arbitrary matrix `A` in the symmetric
random tensor model under `2 K_n d^2 ≤ n`:
`Var(xᵀ A x) ≤ \binom{n}{d} tr(A Aᵀ) (64 K_n d^2 / n)`. -/
theorem theorem_2_2_general {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} (hd : 1 ≤ d) (hdn : 16 * d ≤ n)
    {X : Fin n → Ω → ℝ} {x : Ω → tensorProductIndex n d → ℝ}
    (hx : IsRandomTensorModelWith P X x)
    (hX4 : ∀ α, Integrable (fun ω ↦ X α ω ^ 4) P)
    (A : Matrix (tensorProductIndex n d) (tensorProductIndex n d) ℝ)
    (hK : 2 * maxFourthMoment P X * (d : ℝ) ^ 2 ≤ (n : ℝ)) :
    ProbabilityTheory.variance (fun ω ↦ x ω ⬝ᵥ (A *ᵥ x ω)) P ≤
      (n.choose d : ℝ) * (A * Aᵀ).trace *
        (64 * maxFourthMoment P X * (d : ℝ) ^ 2 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 1 ≤ n by omega)
  have : IsProbabilityMeasure P := hx.2.2.1.isProbabilityMeasure
  let K := maxFourthMoment P X
  have hK1 : 1 ≤ K := hx.one_le_maxFourthMoment (by omega) hX4
  let A₀ : Matrix (tensorProductIndex n d) (tensorProductIndex n d) ℝ := Matrix.diagonal A.diag
  let A₁ : Matrix (tensorProductIndex n d) (tensorProductIndex n d) ℝ := A - A₀
  have hA₀_diag : ∀ i j, i ≠ j → A₀ i j = 0 := fun i j hij ↦ Matrix.diagonal_apply_ne _ hij
  have hA₁_zero : ∀ i, A₁ i i = 0 := fun i ↦ by simp [A₁, A₀]
  have hA_split : (fun ω ↦ x ω ⬝ᵥ (A *ᵥ x ω)) =
      fun ω ↦ (x ω ⬝ᵥ (A₀ *ᵥ x ω)) + (x ω ⬝ᵥ (A₁ *ᵥ x ω)) := by
    ext ω
    have hA_eq : A = A₀ + A₁ := by simp [A₁]
    conv_lhs => rw [hA_eq]
    rw [Matrix.add_mulVec, dotProduct_add]
  have htrace_split : (A₀ * A₀ᵀ).trace + (A₁ * A₁ᵀ).trace = (A * Aᵀ).trace := by
    simp only [trace_mul_transpose_eq_sum_sq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j <;> simp [A₀, A₁, hij]
  have hτ₀_le : (A₀ * A₀ᵀ).trace ≤ (A * Aᵀ).trace := by
    linarith [trace_mul_transpose_nonneg A₁, htrace_split]
  have hτ₁_le : (A₁ * A₁ᵀ).trace ≤ (A * Aᵀ).trace := by
    linarith [trace_mul_transpose_nonneg A₀, htrace_split]
  let z : ℝ := K * (d : ℝ) ^ 2 / (n : ℝ)
  have hz_nonneg : 0 ≤ z := by positivity
  have hz_half : z ≤ 1 / 2 := by
    have h : 2 * z ≤ 1 := by
      simp only [z]; rw [← mul_div_assoc, div_le_one hn_pos]; linarith
    linarith
  have hc₀_le :
      (1 + K * (d : ℝ) / (n : ℝ)) ^ d - 1 ≤ ((16 / 15 : ℝ) ^ 4) ^ 2 * z := by
    have hpow_exp : (1 + K * (d : ℝ) / (n : ℝ)) ^ d ≤ Real.exp z := by
      have h1 : 1 + K * (d : ℝ) / (n : ℝ) ≤ Real.exp (K * (d : ℝ) / (n : ℝ)) := by
        linarith [Real.add_one_le_exp (K * (d : ℝ) / (n : ℝ))]
      refine (pow_le_pow_left₀ (by positivity) h1 d).trans_eq ?_
      rw [← Real.exp_nat_mul]; congr 1; simp only [z]; ring
    have hexp_le : Real.exp z ≤ ((16 / 15 : ℝ) ^ 4) ^ 2 :=
      (Real.exp_le_exp.2 hz_half).trans exp_half_le_sq
    linarith [exp_sub_one_le_mul_exp (z := z), mul_le_mul_of_nonneg_left hexp_le hz_nonneg]
  have hc₁_le :
      (1 + 2 * K * (d : ℝ) / (n : ℝ)) ^ d * (16 * (d : ℝ) / (n : ℝ)) * (min d 8 : ℕ) ≤
        (4 * (16 / 15 : ℝ) ^ 8) ^ 2 * z := by
    have hpow_le : (1 + 2 * K * (d : ℝ) / (n : ℝ)) ^ d ≤ ((16 / 15 : ℝ) ^ 8) ^ 2 := by
      have h1 : 1 + 2 * K * (d : ℝ) / (n : ℝ) ≤ Real.exp (2 * K * (d : ℝ) / (n : ℝ)) := by
        linarith [Real.add_one_le_exp (2 * K * (d : ℝ) / (n : ℝ))]
      have h2 : Real.exp (2 * K * (d : ℝ) / (n : ℝ)) ^ d = Real.exp (2 * z) := by
        rw [← Real.exp_nat_mul]; congr 1; simp only [z]; ring
      exact (pow_le_pow_left₀ (by positivity) h1 d).trans
        (h2.le.trans ((Real.exp_le_exp.2 (by linarith)).trans exp_one_le_sq))
    have hmin_le : ((min d 8 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.min_le_left d 8
    have hfac_le : (16 * (d : ℝ) / (n : ℝ)) * (min d 8 : ℕ) ≤ 16 * z := by
      calc
        (16 * (d : ℝ) / (n : ℝ)) * (min d 8 : ℕ) ≤ (16 * (d : ℝ) / (n : ℝ)) * (d : ℝ) :=
          mul_le_mul_of_nonneg_left hmin_le (by positivity)
        _ = 16 * (1 * (d : ℝ) ^ 2 / (n : ℝ)) := by ring
        _ ≤ 16 * (K * (d : ℝ) ^ 2 / (n : ℝ)) := by gcongr
    calc
      (1 + 2 * K * (d : ℝ) / (n : ℝ)) ^ d * (16 * (d : ℝ) / (n : ℝ)) * (min d 8 : ℕ)
          = (1 + 2 * K * (d : ℝ) / (n : ℝ)) ^ d * ((16 * (d : ℝ) / (n : ℝ)) * (min d 8 : ℕ)) := by
        ring
      _ ≤ ((16 / 15 : ℝ) ^ 8) ^ 2 * (16 * z) :=
        mul_le_mul hpow_le hfac_le (by positivity) (by positivity)
      _ = (4 * (16 / 15 : ℝ) ^ 8) ^ 2 * z := by ring
  let M : ℝ := (n.choose d : ℝ) * (A * Aᵀ).trace * z
  have hM_nonneg : 0 ≤ M := mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (trace_mul_transpose_nonneg A)) hz_nonneg
  have hc₀_nonneg : 0 ≤ (1 + K * (d : ℝ) / (n : ℝ)) ^ d - 1 := by
    have h0_div : 0 ≤ K * (d : ℝ) / (n : ℝ) := by positivity
    have h1 : 1 ≤ (1 + K * (d : ℝ) / (n : ℝ)) ^ d := one_le_pow₀ (by linarith)
    linarith
  have hvar₀_M : variance (fun ω ↦ x ω ⬝ᵥ (A₀ *ᵥ x ω)) P ≤ ((16 / 15 : ℝ) ^ 4) ^ 2 * M := by
    refine (theorem_2_2_diag hd hdn hx hX4 A₀ hA₀_diag).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hτ₀_le (Nat.cast_nonneg _)) hc₀_le hc₀_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (trace_mul_transpose_nonneg A))).trans_eq ?_
    simp only [M]; ring
  have hvar₁_M : variance (fun ω ↦ x ω ⬝ᵥ (A₁ *ᵥ x ω)) P ≤ (4 * (16 / 15 : ℝ) ^ 8) ^ 2 * M := by
    refine (theorem_2_2_offDiag hd hdn hx hX4 A₁ hA₁_zero).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hτ₁_le (Nat.cast_nonneg _)) hc₁_le (by positivity)
      (mul_nonneg (Nat.cast_nonneg _) (trace_mul_transpose_nonneg A))).trans_eq ?_
    simp only [M]; ring
  have hsqrt_sum :
      Real.sqrt (variance (fun ω ↦ x ω ⬝ᵥ (A *ᵥ x ω)) P) ≤ 8 * Real.sqrt M := by
    have htri :
        Real.sqrt (variance (fun ω ↦ x ω ⬝ᵥ (A *ᵥ x ω)) P) ≤
          Real.sqrt (variance (fun ω ↦ x ω ⬝ᵥ (A₀ *ᵥ x ω)) P) +
            Real.sqrt (variance (fun ω ↦ x ω ⬝ᵥ (A₁ *ᵥ x ω)) P) := by
      rw [hA_split]
      exact sqrt_variance_add_le (memLp_two_quadForm hx hX4 A₀) (memLp_two_quadForm hx hX4 A₁)
    have hs0 : Real.sqrt (variance (fun ω ↦ x ω ⬝ᵥ (A₀ *ᵥ x ω)) P) ≤
        (16 / 15 : ℝ) ^ 4 * Real.sqrt M := by
      refine (Real.sqrt_le_sqrt hvar₀_M).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hs1 : Real.sqrt (variance (fun ω ↦ x ω ⬝ᵥ (A₁ *ᵥ x ω)) P) ≤
        (4 * (16 / 15 : ℝ) ^ 8) * Real.sqrt M := by
      refine (Real.sqrt_le_sqrt hvar₁_M).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hnum : (16 / 15 : ℝ) ^ 4 + 4 * (16 / 15 : ℝ) ^ 8 ≤ 8 := by norm_num
    exact (by linarith : Real.sqrt (variance (fun ω ↦ x ω ⬝ᵥ (A *ᵥ x ω)) P) ≤
      ((16 / 15 : ℝ) ^ 4 + 4 * (16 / 15 : ℝ) ^ 8) * Real.sqrt M).trans
      (mul_le_mul_of_nonneg_right hnum (Real.sqrt_nonneg M))
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_sum 2
  rw [Real.sq_sqrt (variance_nonneg _ _), mul_pow, Real.sq_sqrt hM_nonneg] at hsq
  exact hsq.trans_eq (by simp only [M, z]; ring)

/-- Combined quadratic-form variance theorem for the symmetric random tensor model, packaging the
diagonal, zero-diagonal, and general (`2 K_n d^2 ≤ n`) concentration bounds. -/
theorem theorem_2_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} (hd : 1 ≤ d) (hdn : 16 * d ≤ n)
    {X : Fin n → Ω → ℝ} {x : Ω → tensorProductIndex n d → ℝ}
    (hx : IsRandomTensorModelWith P X x)
    (hX4 : ∀ α, Integrable (fun ω ↦ X α ω ^ 4) P)
    (A : Matrix (tensorProductIndex n d) (tensorProductIndex n d) ℝ) :
    ((∀ i j, i ≠ j → A i j = 0) →
      ProbabilityTheory.variance (fun ω ↦ x ω ⬝ᵥ (A *ᵥ x ω)) P ≤
        (n.choose d : ℝ) * (A * Aᵀ).trace *
          ((1 + maxFourthMoment P X * (d : ℝ) / (n : ℝ)) ^ d - 1)) ∧
    ((∀ i, A i i = 0) →
      ProbabilityTheory.variance (fun ω ↦ x ω ⬝ᵥ (A *ᵥ x ω)) P ≤
        (n.choose d : ℝ) * (A * Aᵀ).trace *
          ((1 + 2 * maxFourthMoment P X * (d : ℝ) / (n : ℝ)) ^ d *
            (16 * (d : ℝ) / (n : ℝ)) * (min d 8 : ℕ))) ∧
    (2 * maxFourthMoment P X * (d : ℝ) ^ 2 ≤ (n : ℝ) →
      ProbabilityTheory.variance (fun ω ↦ x ω ⬝ᵥ (A *ᵥ x ω)) P ≤
        (n.choose d : ℝ) * (A * Aᵀ).trace *
          (64 * maxFourthMoment P X * (d : ℝ) ^ 2 / (n : ℝ))) :=
  ⟨theorem_2_2_diag hd hdn hx hX4 A,
    theorem_2_2_offDiag hd hdn hx hX4 A,
    theorem_2_2_general hd hdn hx hX4 A⟩

/-- Direct specialization of the general variance inequality to
`symmetricTensorVector (fun α ↦ X α ω)` generated by independent centered unit-variance
coordinates `X : Fin n → Ω → ℝ` with finite fourth moments. -/
theorem variance_quadForm_symmetricTensorVector_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} (hd : 1 ≤ d) (hdn : 16 * d ≤ n)
    {X : Fin n → Ω → ℝ}
    (hX_meas : ∀ α, Measurable (X α))
    (hX_indep : iIndepFun X P)
    (hX_mean : ∀ α, ∫ ω, X α ω ∂P = 0)
    (hX_sq : ∀ α, ∫ ω, X α ω ^ 2 ∂P = 1)
    (hX4 : ∀ α, Integrable (fun ω ↦ X α ω ^ 4) P)
    (A : Matrix (tensorProductIndex n d) (tensorProductIndex n d) ℝ)
    (hK : 2 * maxFourthMoment P X * (d : ℝ) ^ 2 ≤ (n : ℝ)) :
    ProbabilityTheory.variance
      (fun ω ↦ symmetricTensorVector (d := d) (fun α ↦ X α ω) ⬝ᵥ
        (A *ᵥ symmetricTensorVector (d := d) (fun α ↦ X α ω))) P ≤
      (n.choose d : ℝ) * (A * Aᵀ).trace *
        (64 * maxFourthMoment P X * (d : ℝ) ^ 2 / (n : ℝ)) :=
  theorem_2_2_general hd hdn
    (IsRandomTensorModelWith.of_fourthMoment (by omega) hX_meas hX_indep hX_mean hX_sq hX4
      (fun _ _ ↦ rfl))
    hX4 A hK

/-- Non-vacuity witness: for every `1 ≤ d` and `n = max (16 * d) (2 * d ^ 2)`, independent
Rademacher coordinates on `(Fin n → Bool)` equipped with the uniform product probability measure
satisfy `16 * d ≤ n`, `IsRandomTensorModelWith`, finite fourth moments with
`maxFourthMoment P X = 1`, and `2 * maxFourthMoment P X * d ^ 2 ≤ n`. -/
theorem rademacherTensorModelWith_nonvacuous {d : ℕ} (hd : 1 ≤ d) :
    let n := max (16 * d) (2 * d ^ 2)
    ∃ (P : Measure (Fin n → Bool)) (_ : IsProbabilityMeasure P)
      (X : Fin n → (Fin n → Bool) → ℝ)
      (x : (Fin n → Bool) → tensorProductIndex n d → ℝ),
      16 * d ≤ n ∧
      IsRandomTensorModelWith P X x ∧
      (∀ α, Integrable (fun ω ↦ X α ω ^ 4) P) ∧
      maxFourthMoment P X = 1 ∧
      2 * maxFourthMoment P X * (d : ℝ) ^ 2 ≤ (n : ℝ) := by
  intro n
  have hdn : 16 * d ≤ n := Nat.le_max_left _ _
  have hd2 : 2 * d ^ 2 ≤ n := Nat.le_max_right _ _
  have hn1 : 1 ≤ n := by omega
  have hd_le_n : d ≤ n := by omega
  open scoped ENNReal in
  let μ₁ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true
  let μ₂ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have : IsFiniteMeasure μ₁ := ⟨by simp [μ₁]⟩
  have : IsFiniteMeasure μ₂ := ⟨by simp [μ₂]⟩
  let μ₀ : Measure Bool := μ₁ + μ₂
  have : IsProbabilityMeasure μ₀ := by
    constructor
    simp only [μ₀, μ₁, μ₂, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  let P : Measure (Fin n → Bool) := Measure.pi fun _ ↦ μ₀
  let X : Fin n → (Fin n → Bool) → ℝ := fun α ω ↦ if ω α then 1 else -1
  let x : (Fin n → Bool) → tensorProductIndex n d → ℝ :=
    fun ω ↦ symmetricTensorVector (d := d) (fun α ↦ X α ω)
  have hX_meas : ∀ α, Measurable (X α) := fun _ ↦ measurable_of_finite _
  have hX_indep : iIndepFun X P :=
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp
      (fun _ (b : Bool) ↦ if b then (1 : ℝ) else -1) (fun _ ↦ measurable_of_finite _)
  have hX_mean : ∀ α, ∫ ω, X α ω ∂P = 0 := fun α ↦ by
    have hmap : Measure.map (fun ω : Fin n → Bool ↦ ω α) P = μ₀ :=
      (measurePreserving_eval (fun _ : Fin n ↦ μ₀) α).map_eq
    rw [show (∫ ω, X α ω ∂P) = ∫ b : Bool, (if b then (1 : ℝ) else -1) ∂μ₀ from by
      rw [← hmap, integral_map (measurable_pi_apply α).aemeasurable
        (measurable_of_finite _).aestronglyMeasurable]]
    simp only [μ₀]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite]
    simp [μ₁, μ₂]
  have hX_sq : ∀ α, ∫ ω, X α ω ^ 2 ∂P = 1 := fun α ↦ by
    have hsq1 : (fun ω ↦ X α ω ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext ω; by_cases h : ω α <;> simp [X, h]
    simp [hsq1]
  have hX4 : ∀ α, Integrable (fun ω ↦ X α ω ^ 4) P := fun _ ↦ Integrable.of_finite
  have hX4_eq : ∀ α, ∫ ω, X α ω ^ 4 ∂P = 1 := fun α ↦ by
    have h4 : (fun ω ↦ X α ω ^ 4) = fun _ ↦ (1 : ℝ) := by
      ext ω; by_cases h : ω α <;> norm_num [X, h]
    simp [h4]
  have hx_mod : IsRandomTensorModelWith P X x :=
    IsRandomTensorModelWith.of_fourthMoment hd_le_n hX_meas hX_indep hX_mean hX_sq hX4
      (fun _ _ ↦ rfl)
  have hK_eq : maxFourthMoment P X = 1 := le_antisymm
    (maxFourthMoment_le_of_pos P hn1 fun α ↦ (hX4_eq α).le)
    (hx_mod.one_le_maxFourthMoment hn1 hX4)
  refine ⟨P, inferInstance, X, x, hdn, hx_mod, hX4, hK_eq, ?_⟩
  rw [hK_eq, mul_one]
  exact_mod_cast hd2

end Papers.arxiv_2111_04296
