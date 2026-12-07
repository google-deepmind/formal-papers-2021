module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Eskenazis, Paata Ivanisvili,
   "Learning low-degree functions from a logarithmic number of random queries", arXiv:2109.10162
   (v1), https://arxiv.org/abs/2109.10162. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.SubexponentialBohnenblustHille
public import PaperLib.Analysis.BooleanFunction.ComplexSpectral

import Mathlib.Probability.Moments.SubGaussian

/-!
# Empirical Walsh–Fourier Coefficients, Concentration, and Thresholded Support Estimation

Formalizes the random query sampling model, empirical Walsh–Fourier coefficient estimators,
Hoeffding–Chernoff sub-Gaussian tail bounds, the uniform low-degree approximation event $G_b$,
the thresholded support estimator $\mathscr{S}_a$, Bohnenblust–Hille support-size control, and the
Parseval $L_2$-approximation error analysis for low-degree functions on the Boolean hypercube
from Section 1 and the first part of Section 2 (Equations (1)–(17)) of Eskenazis and Ivanisvili
(`arXiv:2109.10162v3`).

## Main declarations

- `Papers.arxiv_2109_10162.SampleCube`, `Papers.arxiv_2109_10162.sampleMeasure`,
  `Papers.arxiv_2109_10162.instIsProbabilityMeasureSampleMeasure`,
  `Papers.arxiv_2109_10162.querySample`, `Papers.arxiv_2109_10162.IsUnitBounded`,
  `Papers.arxiv_2109_10162.isUnitBounded_iff_norm_le_one`: the $N$-sample discrete hypercube
  product probability space, labelled query sample map, and $[-1, 1]$-boundedness predicate.
- `Papers.arxiv_2109_10162.empiricalWalshCoeffFromQueries`,
  `Papers.arxiv_2109_10162.empiricalWalshCoeff`,
  `Papers.arxiv_2109_10162.empiricalWalshCoeffFromQueries_querySample`,
  `Papers.arxiv_2109_10162.integral_empiricalWalshCoeff`: empirical Walsh–Fourier coefficients
  $\alpha_S = \frac{1}{N} \sum_{j=1}^N f(X_j)\,w_S(X_j)$ and their unbiasedness
  $\mathbb{E}[\alpha_S] = \widehat{f}(S)$.
- `Papers.arxiv_2109_10162.measureReal_abs_empiricalWalshCoeff_sub_ge_le`,
  `Papers.arxiv_2109_10162.measureReal_abs_empiricalWalshCoeff_sub_gt_le`: two-sided
  Hoeffding–Chernoff concentration bound
  $\mathbb{P}\{|\alpha_S - \widehat{f}(S)| > b\} \le 2\exp(-N b^2 / 2)$.
- `Papers.arxiv_2109_10162.goodWalshEvent`,
  `Papers.arxiv_2109_10162.card_lowDegreeSubsets_eq_sum_choose`,
  `Papers.arxiv_2109_10162.measureReal_goodWalshEvent_ge`,
  `Papers.arxiv_2109_10162.measureReal_goodWalshEvent_ge_one_sub_delta`: the uniform low-degree
  approximation event $G_b$ and its union-bound confidence guarantee
  $\mathbb{P}(G_b) \ge 1 - \delta$.
- `Papers.arxiv_2109_10162.thresholdSupportFromQueries`,
  `Papers.arxiv_2109_10162.thresholdSupport`,
  `Papers.arxiv_2109_10162.abs_fourierCoeff_lt_of_notMem_thresholdSupport`,
  `Papers.arxiv_2109_10162.le_abs_fourierCoeff_of_mem_thresholdSupport`,
  `Papers.arxiv_2109_10162.card_thresholdSupport_le`: the thresholded support set
  $\mathscr{S}_a = \{S \subseteq [n] : |S| \le d,\ |\alpha_S| \ge a\}$, coefficient separation on
  $G_b$, and the Bohnenblust–Hille cardinality bound
  $|\mathscr{S}_a| \le (a - b)^{-2d/(d+1)} (B_d^{\{\pm 1\}})^{2d/(d+1)}$.
- `Papers.arxiv_2109_10162.thresholdHypothesisFromQueries`,
  `Papers.arxiv_2109_10162.thresholdHypothesis`,
  `Papers.arxiv_2109_10162.cubeExpect_thresholdHypothesis_sub_sq`,
  `Papers.arxiv_2109_10162.cubeExpect_thresholdHypothesis_sub_sq_le`,
  `Papers.arxiv_2109_10162.cubeExpect_thresholdHypothesis_opt_sub_sq_le`: the random hypothesis
  $h_{a,b}(x) = \sum_{S \in \mathscr{S}_a} \alpha_S w_S(x)$, its exact Parseval $L_2$-error
  decomposition, the general $(a, b)$-threshold $L_2$-error bound, and the specialized bound at
  $a = b(1 + \sqrt{d + 1})$.

## Source correspondence

- `BH-learning.tex`:
  - Section 1 (`\section{Introduction}`, lines 110–176): Walsh–Fourier expansion, random query
    model, and discrete Bohnenblust–Hille inequality \eqref{eq:dmp}.
  - Section 2 (`\section{Proofs}`, lines 180–229): Equations \eqref{eq:defN}–\eqref{uto2} in the
    proof of Theorem 2.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2109_10162

open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-! ### Section 1: Random Query Model, Product Hypercube Measure, and Unit-Bounded Functions -/

/-- The sample space of $N$ independent query points in the $n$-dimensional Boolean hypercube
$(\mathrm{Fin}\,n \to \mathrm{Bool})$. -/
abbrev SampleCube (n N : ℕ) : Type := Fin N → (Fin n → Bool)

/-- The uniform product probability measure $\mu_n^{\otimes N}$ on `SampleCube n N`, under which
$X_1, \ldots, X_N$ are independent and uniformly distributed on
$\mathrm{Fin}\,n \to \mathrm{Bool}$. -/
def sampleMeasure (n N : ℕ) : Measure (SampleCube n N) :=
  Measure.pi (fun _ : Fin N ↦ BooleanFunction.uniformCubeMeasure (Fin n))

lemma sampleMeasure_def (n N : ℕ) :
    sampleMeasure n N =
      Measure.pi (fun _ : Fin N ↦ BooleanFunction.uniformCubeMeasure (Fin n)) := rfl

/-- `sampleMeasure n N` is a probability measure on `SampleCube n N`. -/
scoped instance instIsProbabilityMeasureSampleMeasure (n N : ℕ) :
    IsProbabilityMeasure (sampleMeasure n N) := by
  rw [sampleMeasure_def]
  infer_instance

/-- The $N$-tuple of labelled query pairs $((X_1, f(X_1)), \ldots, (X_N, f(X_N)))$ observed by a
random query algorithm on sample points $X \in \mathrm{SampleCube}\,n\,N$. -/
def querySample {n N : ℕ} (f : (Fin n → Bool) → ℝ) (X : SampleCube n N) :
    Fin N → (Fin n → Bool) × ℝ :=
  fun j ↦ (X j, f (X j))

lemma querySample_def {n N : ℕ} (f : (Fin n → Bool) → ℝ) (X : SampleCube n N) :
    querySample f X = fun j ↦ (X j, f (X j)) := rfl

@[simp, grind =]
lemma querySample_apply {n N : ℕ} (f : (Fin n → Bool) → ℝ) (X : SampleCube n N) (j : Fin N) :
    querySample f X j = (X j, f (X j)) := rfl

@[simp, grind =]
lemma querySample_fst {n N : ℕ} (f : (Fin n → Bool) → ℝ) (X : SampleCube n N) (j : Fin N) :
    (querySample f X j).1 = X j := rfl

@[simp, grind =]
lemma querySample_snd {n N : ℕ} (f : (Fin n → Bool) → ℝ) (X : SampleCube n N) (j : Fin N) :
    (querySample f X j).2 = f (X j) := rfl

/-- Predicate asserting that $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$ takes values
in $[-1, 1]$. -/
def IsUnitBounded {n : ℕ} (f : (Fin n → Bool) → ℝ) : Prop :=
  ∀ x : Fin n → Bool, f x ∈ Set.Icc (-1 : ℝ) 1

lemma isUnitBounded_def {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    IsUnitBounded f = (∀ x : Fin n → Bool, f x ∈ Set.Icc (-1 : ℝ) 1) := rfl

@[simp, grind =]
lemma isUnitBounded_iff {n : ℕ} {f : (Fin n → Bool) → ℝ} :
    IsUnitBounded f ↔ ∀ x : Fin n → Bool, f x ∈ Set.Icc (-1 : ℝ) 1 := Iff.rfl

lemma isUnitBounded_iff_abs_le_one {n : ℕ} {f : (Fin n → Bool) → ℝ} :
    IsUnitBounded f ↔ ∀ x : Fin n → Bool, |f x| ≤ 1 := by
  simp only [isUnitBounded_iff, Set.mem_Icc, abs_le]

lemma IsUnitBounded.abs_le_one {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsUnitBounded f) (x : Fin n → Bool) : |f x| ≤ 1 :=
  isUnitBounded_iff_abs_le_one.mp hf x

lemma IsUnitBounded.mem_Icc {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsUnitBounded f) (x : Fin n → Bool) : f x ∈ Set.Icc (-1 : ℝ) 1 :=
  hf x

/-- Characterization of `IsUnitBounded` via the $L_\infty$ supremum norm $\|f\| \le 1$. -/
theorem isUnitBounded_iff_norm_le_one {n : ℕ} {f : (Fin n → Bool) → ℝ} :
    IsUnitBounded f ↔ ‖f‖ ≤ 1 := by
  rw [isUnitBounded_iff_abs_le_one, pi_norm_le_iff_of_nonneg zero_le_one]
  simp only [Real.norm_eq_abs]

lemma IsUnitBounded.norm_le_one {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsUnitBounded f) :
    ‖f‖ ≤ 1 :=
  isUnitBounded_iff_norm_le_one.mp hf

/-- For a unit-bounded function $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to [-1, 1]$ of degree at
most $d \ge 1$, the $\ell_{2d/(d+1)}$-sum of Walsh–Fourier coefficients satisfies
$\sum_{S \subseteq [n]} |\widehat{f}(S)|^{2d/(d+1)} \le (B_d^{\{\pm 1\}})^{2d/(d+1)}$. -/
theorem sum_rpow_fourierCoeff_le_discreteBohnenblustHilleConst_rpow
    {n d : ℕ} (hd : 1 ≤ d) {f : (Fin n → Bool) → ℝ}
    (hf_deg : BooleanFunction.HasFourierDegreeLE d f) (hf : IsUnitBounded f) :
    ∑ S : Finset (Fin n), |BooleanFunction.fourierCoeff f S| ^ TauCeti.bhExponent d ≤
      (BooleanFunction.discreteBohnenblustHilleConst d) ^ TauCeti.bhExponent d := by
  have hp : 0 < TauCeti.bhExponent d := by
    have hdR : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    rw [TauCeti.bhExponent_def]
    positivity
  have hbh := hf_deg.sum_rpow_fourierCoeff_le_discreteBohnenblustHilleConst_fin hd
  have hB0 : 0 ≤ BooleanFunction.discreteBohnenblustHilleConst d :=
    (BooleanFunction.discreteBohnenblustHilleConst_pos hd).le
  have hle :
      (∑ S : Finset (Fin n), |BooleanFunction.fourierCoeff f S| ^ TauCeti.bhExponent d) ^
          (1 / TauCeti.bhExponent d) ≤
        BooleanFunction.discreteBohnenblustHilleConst d := by
    calc (∑ S : Finset (Fin n), |BooleanFunction.fourierCoeff f S| ^ TauCeti.bhExponent d) ^
            (1 / TauCeti.bhExponent d)
        ≤ BooleanFunction.discreteBohnenblustHilleConst d * ‖f‖ := hbh
      _ ≤ BooleanFunction.discreteBohnenblustHilleConst d * 1 :=
          mul_le_mul_of_nonneg_left hf.norm_le_one hB0
      _ = BooleanFunction.discreteBohnenblustHilleConst d := mul_one _
  have hsum_nonneg :
      0 ≤ ∑ S : Finset (Fin n), |BooleanFunction.fourierCoeff f S| ^ TauCeti.bhExponent d :=
    Finset.sum_nonneg fun S _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hsum_nonneg _) hle hp.le
  rwa [← Real.rpow_mul hsum_nonneg, one_div_mul_cancel hp.ne', Real.rpow_one] at hrpow

/-! ### Section 2: Empirical Walsh–Fourier Coefficients and Unbiasedness -/

/-- Empirical Walsh–Fourier coefficient $\alpha_S = \frac{1}{N} \sum_{j=1}^N y_j w_S(x_j)$ computed
directly from $N$ labelled query pairs $q_j = (x_j, y_j)$. -/
def empiricalWalshCoeffFromQueries {n N : ℕ} (q : Fin N → (Fin n → Bool) × ℝ)
    (S : Finset (Fin n)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, (q j).2 * BooleanFunction.walshChar S (q j).1

lemma empiricalWalshCoeffFromQueries_def {n N : ℕ} (q : Fin N → (Fin n → Bool) × ℝ)
    (S : Finset (Fin n)) :
    empiricalWalshCoeffFromQueries q S =
      (N : ℝ)⁻¹ * ∑ j : Fin N, (q j).2 * BooleanFunction.walshChar S (q j).1 := rfl

/-- Empirical Walsh–Fourier coefficient
$\alpha_S = \frac{1}{N} \sum_{j=1}^N f(X_j)\,w_S(X_j)$ of $f$ on the random sample
$X = (X_1, \ldots, X_N)$. -/
def empiricalWalshCoeff {n N : ℕ} (f : (Fin n → Bool) → ℝ) (X : SampleCube n N)
    (S : Finset (Fin n)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, f (X j) * BooleanFunction.walshChar S (X j)

lemma empiricalWalshCoeff_def {n N : ℕ} (f : (Fin n → Bool) → ℝ) (X : SampleCube n N)
    (S : Finset (Fin n)) :
    empiricalWalshCoeff f X S =
      (N : ℝ)⁻¹ * ∑ j : Fin N, f (X j) * BooleanFunction.walshChar S (X j) := rfl

/-- Evaluating `empiricalWalshCoeffFromQueries` on `querySample f X` recovers
`empiricalWalshCoeff f X S`. -/
@[simp, grind =]
theorem empiricalWalshCoeffFromQueries_querySample {n N : ℕ} (f : (Fin n → Bool) → ℝ)
    (X : SampleCube n N) (S : Finset (Fin n)) :
    empiricalWalshCoeffFromQueries (querySample f X) S = empiricalWalshCoeff f X S := rfl

private lemma integral_eval_sampleMeasure {n N : ℕ} (j : Fin N) (g : (Fin n → Bool) → ℝ) :
    ∫ X : SampleCube n N, g (X j) ∂(sampleMeasure n N) = BooleanFunction.cubeExpect g := by
  have hmp : MeasurePreserving (Function.eval j) (sampleMeasure n N)
      (BooleanFunction.uniformCubeMeasure (Fin n)) := by
    rw [sampleMeasure_def]
    exact MeasureTheory.measurePreserving_eval
      (fun _ : Fin N ↦ BooleanFunction.uniformCubeMeasure (Fin n)) j
  have hint :
      ∫ X : SampleCube n N, g (X j) ∂(sampleMeasure n N) =
        ∫ x : Fin n → Bool, g x ∂(BooleanFunction.uniformCubeMeasure (Fin n)) := by
    rw [← hmp.map_eq,
      integral_map Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
  rw [hint, BooleanFunction.integral_uniformCubeMeasure_eq_cubeExpect]

private lemma integral_coord_walshTerm {n N : ℕ} (j : Fin N) (f : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n)) :
    ∫ X : SampleCube n N, f (X j) * BooleanFunction.walshChar S (X j) ∂(sampleMeasure n N) =
      BooleanFunction.fourierCoeff f S := by
  simpa only [BooleanFunction.fourierCoeff_def, BooleanFunction.cubeInner_def] using
    integral_eval_sampleMeasure j (fun x ↦ f x * BooleanFunction.walshChar S x)

/-- Unbiasedness of the empirical Walsh–Fourier coefficient estimator: for $N \ge 1$,
$\mathbb{E}[\alpha_S] = \widehat{f}(S)$. -/
theorem integral_empiricalWalshCoeff {n N : ℕ} (hN : 1 ≤ N) (f : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n)) :
    ∫ X : SampleCube n N, empiricalWalshCoeff f X S ∂(sampleMeasure n N) =
      BooleanFunction.fourierCoeff f S := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [empiricalWalshCoeff_def]
  rw [integral_const_mul,
    integral_finsetSum Finset.univ (fun j _ ↦ Integrable.of_finite)]
  simp_rw [integral_coord_walshTerm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hN0]

/-! ### Section 3: Hoeffding–Chernoff Sub-Gaussian Concentration Bound -/

private lemma walshTerm_mem_Icc {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsUnitBounded f)
    (S : Finset (Fin n)) (x : Fin n → Bool) :
    f x * BooleanFunction.walshChar S x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [Set.mem_Icc, ← abs_le, abs_mul, BooleanFunction.abs_walshChar, mul_one]
  exact hf.abs_le_one x

private lemma norm_one_sub_neg_one_div_two_sq :
    ((‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 : NNReal) = 1 := by
  ext
  push_cast
  norm_num

private lemma hasSubgaussianMGF_centered_walshTerm {n N : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsUnitBounded f) (S : Finset (Fin n)) (j : Fin N) :
    HasSubgaussianMGF
      (fun X : SampleCube n N ↦
        f (X j) * BooleanFunction.walshChar S (X j) - BooleanFunction.fourierCoeff f S)
      1 (sampleMeasure n N) := by
  have hsub :=
    ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := sampleMeasure n N)
      (X := fun X : SampleCube n N ↦ f (X j) * BooleanFunction.walshChar S (X j))
      (a := -1) (b := 1) Measurable.of_discrete.aemeasurable
      (Filter.Eventually.of_forall fun X ↦ walshTerm_mem_Icc hf S (X j))
  rwa [integral_coord_walshTerm, norm_one_sub_neg_one_div_two_sq] at hsub

private lemma iIndepFun_centered_walshTerm {n N : ℕ} (f : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n)) :
    iIndepFun
      (fun (j : Fin N) (X : SampleCube n N) ↦
        f (X j) * BooleanFunction.walshChar S (X j) - BooleanFunction.fourierCoeff f S)
      (sampleMeasure n N) := by
  rw [sampleMeasure_def]
  exact ProbabilityTheory.iIndepFun_pi (X := fun (_ : Fin N) (x : Fin n → Bool) ↦
    f x * BooleanFunction.walshChar S x - BooleanFunction.fourierCoeff f S)
    (fun _ ↦ Measurable.of_discrete.aemeasurable)

private lemma iIndepFun_neg_centered_walshTerm {n N : ℕ} (f : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n)) :
    iIndepFun
      (fun (j : Fin N) (X : SampleCube n N) ↦
        -(f (X j) * BooleanFunction.walshChar S (X j) - BooleanFunction.fourierCoeff f S))
      (sampleMeasure n N) := by
  rw [sampleMeasure_def]
  exact ProbabilityTheory.iIndepFun_pi (X := fun (_ : Fin N) (x : Fin n → Bool) ↦
    -(f x * BooleanFunction.walshChar S x - BooleanFunction.fourierCoeff f S))
    (fun _ ↦ Measurable.of_discrete.aemeasurable)

private lemma sum_centered_walshTerm_eq {n N : ℕ} (hN : 1 ≤ N) (f : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n)) (X : SampleCube n N) :
    (∑ j : Fin N,
        (f (X j) * BooleanFunction.walshChar S (X j) - BooleanFunction.fourierCoeff f S)) =
      (N : ℝ) * (empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, empiricalWalshCoeff_def, mul_sub, mul_inv_cancel_left₀ hN0]

/-- Upper tail Hoeffding bound for the empirical Walsh–Fourier coefficient:
$\mathbb{P}\{\alpha_S - \widehat{f}(S) \ge b\} \le \exp(-N b^2 / 2)$. -/
theorem measureReal_empiricalWalshCoeff_sub_ge_le {n N : ℕ} (hN : 1 ≤ N)
    {f : (Fin n → Bool) → ℝ} (hf : IsUnitBounded f) (S : Finset (Fin n))
    {b : ℝ} (hb : 0 ≤ b) :
    (sampleMeasure n N).real
        {X : SampleCube n N | b ≤ empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S} ≤
      Real.exp (-(N : ℝ) * b ^ 2 / 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hset :
      {X : SampleCube n N | b ≤ empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S} =
        {X : SampleCube n N |
          (N : ℝ) * b ≤
            ∑ j : Fin N,
              (f (X j) * BooleanFunction.walshChar S (X j) -
                BooleanFunction.fourierCoeff f S)} := by
    ext X
    simp only [Set.mem_ofPred_eq, sum_centered_walshTerm_eq hN]
    exact ⟨fun h ↦ mul_le_mul_of_nonneg_left h hNpos.le,
      fun h ↦ le_of_mul_le_mul_left h hNpos⟩
  rw [hset]
  have hhoeff :=
    HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      (iIndepFun_centered_walshTerm f S)
      (c := fun _ : Fin N ↦ (1 : NNReal)) (s := Finset.univ)
      (fun j _ ↦ hasSubgaussianMGF_centered_walshTerm hf S j)
      (ε := (N : ℝ) * b) (mul_nonneg hNpos.le hb)
  refine hhoeff.trans_eq ?_
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    NNReal.coe_natCast]
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  field_simp

/-- Lower tail Hoeffding bound for the empirical Walsh–Fourier coefficient:
$\mathbb{P}\{-(\alpha_S - \widehat{f}(S)) \ge b\} \le \exp(-N b^2 / 2)$. -/
theorem measureReal_neg_empiricalWalshCoeff_sub_ge_le {n N : ℕ} (hN : 1 ≤ N)
    {f : (Fin n → Bool) → ℝ} (hf : IsUnitBounded f) (S : Finset (Fin n))
    {b : ℝ} (hb : 0 ≤ b) :
    (sampleMeasure n N).real
        {X : SampleCube n N |
          b ≤ -(empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S)} ≤
      Real.exp (-(N : ℝ) * b ^ 2 / 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hset :
      {X : SampleCube n N |
          b ≤ -(empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S)} =
        {X : SampleCube n N |
          (N : ℝ) * b ≤
            ∑ j : Fin N,
              -(f (X j) * BooleanFunction.walshChar S (X j) -
                BooleanFunction.fourierCoeff f S)} := by
    ext X
    simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib, sum_centered_walshTerm_eq hN,
      ← mul_neg]
    exact ⟨fun h ↦ mul_le_mul_of_nonneg_left h hNpos.le,
      fun h ↦ le_of_mul_le_mul_left h hNpos⟩
  rw [hset]
  have hhoeff :=
    HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      (iIndepFun_neg_centered_walshTerm f S)
      (c := fun _ : Fin N ↦ (1 : NNReal)) (s := Finset.univ)
      (fun j _ ↦ (hasSubgaussianMGF_centered_walshTerm hf S j).neg)
      (ε := (N : ℝ) * b) (mul_nonneg hNpos.le hb)
  refine hhoeff.trans_eq ?_
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    NNReal.coe_natCast]
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  field_simp

/-- Two-sided Hoeffding–Chernoff concentration bound (weak inequality tail):
$\mathbb{P}\{|\alpha_S - \widehat{f}(S)| \ge b\} \le 2\exp(-N b^2 / 2)$. -/
theorem measureReal_abs_empiricalWalshCoeff_sub_ge_le {n N : ℕ} (hN : 1 ≤ N)
    {f : (Fin n → Bool) → ℝ} (hf : IsUnitBounded f) (S : Finset (Fin n))
    {b : ℝ} (hb : 0 ≤ b) :
    (sampleMeasure n N).real
        {X : SampleCube n N |
          b ≤ |empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S|} ≤
      2 * Real.exp (-(N : ℝ) * b ^ 2 / 2) := by
  have hunion :
      {X : SampleCube n N |
          b ≤ |empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S|} ⊆
        {X : SampleCube n N |
            b ≤ empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S} ∪
          {X : SampleCube n N |
            b ≤ -(empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S)} := by
    intro X hX
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hX ⊢
    rcases le_total 0 (empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S) with h0 | h0
    · left; rwa [abs_of_nonneg h0] at hX
    · right; rwa [abs_of_nonpos h0] at hX
  calc (sampleMeasure n N).real
          {X : SampleCube n N |
            b ≤ |empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S|}
      ≤ (sampleMeasure n N).real
          ({X : SampleCube n N |
              b ≤ empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S} ∪
            {X : SampleCube n N |
              b ≤ -(empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S)}) :=
        measureReal_mono hunion
    _ ≤ (sampleMeasure n N).real
          {X : SampleCube n N |
            b ≤ empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S} +
        (sampleMeasure n N).real
          {X : SampleCube n N |
            b ≤ -(empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S)} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-(N : ℝ) * b ^ 2 / 2) + Real.exp (-(N : ℝ) * b ^ 2 / 2) :=
        add_le_add (measureReal_empiricalWalshCoeff_sub_ge_le hN hf S hb)
          (measureReal_neg_empiricalWalshCoeff_sub_ge_le hN hf S hb)
    _ = 2 * Real.exp (-(N : ℝ) * b ^ 2 / 2) := by ring

/-- Two-sided Hoeffding–Chernoff concentration bound (strict inequality tail):
$\mathbb{P}\{|\alpha_S - \widehat{f}(S)| > b\} \le 2\exp(-N b^2 / 2)$. -/
theorem measureReal_abs_empiricalWalshCoeff_sub_gt_le {n N : ℕ} (hN : 1 ≤ N)
    {f : (Fin n → Bool) → ℝ} (hf : IsUnitBounded f) (S : Finset (Fin n))
    {b : ℝ} (hb : 0 ≤ b) :
    (sampleMeasure n N).real
        {X : SampleCube n N |
          b < |empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S|} ≤
      2 * Real.exp (-(N : ℝ) * b ^ 2 / 2) := by
  have hsub :
      {X : SampleCube n N |
          b < |empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S|} ⊆
        {X : SampleCube n N |
          b ≤ |empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S|} := by
    intro X hX
    simp only [Set.mem_ofPred_eq] at hX ⊢
    exact le_of_lt hX
  exact (measureReal_mono hsub).trans
    (measureReal_abs_empiricalWalshCoeff_sub_ge_le hN hf S hb)

/-! ### Section 4: The Uniform Low-Degree Approximation Event $G_b$ and Union Bound -/

/-- The good empirical Walsh approximation event
$G_b := \{X : \forall S \subseteq [n] \text{ with } |S| \le d,\
|\alpha_S - \widehat{f}(S)| \le b\}$. -/
def goodWalshEvent {n N : ℕ} (d : ℕ) (b : ℝ) (f : (Fin n → Bool) → ℝ) :
    Set (SampleCube n N) :=
  {X : SampleCube n N |
    ∀ S : Finset (Fin n), S.card ≤ d →
      |empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S| ≤ b}

lemma goodWalshEvent_def {n N : ℕ} (d : ℕ) (b : ℝ) (f : (Fin n → Bool) → ℝ) :
    goodWalshEvent d b f =
      {X : SampleCube n N |
        ∀ S : Finset (Fin n), S.card ≤ d →
          |empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S| ≤ b} := rfl

@[simp, grind =]
lemma mem_goodWalshEvent {n N : ℕ} {d : ℕ} {b : ℝ} {f : (Fin n → Bool) → ℝ}
    {X : SampleCube n N} :
    X ∈ goodWalshEvent d b f ↔
      ∀ S : Finset (Fin n), S.card ≤ d →
        |empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S| ≤ b := Iff.rfl

/-- The cardinality of $\{S \subseteq \mathrm{Fin}\,n : |S| \le d\}$ equals
$\sum_{k=0}^d \binom{n}{k}$. -/
theorem card_lowDegreeSubsets_eq_sum_choose (n d : ℕ) :
    (Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ d)).card =
      ∑ k ∈ Finset.range (d + 1), n.choose k := by
  have hpart :
      (Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ d)).card =
        ∑ k ∈ Finset.range (d + 1),
          ((Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ d)).filter
            (fun S : Finset (Fin n) ↦ S.card = k)).card := by
    exact Finset.card_eq_sum_card_fiberwise
      (fun S hS ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2))
  rw [hpart]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfib :
      (Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ d)).filter
          (fun S : Finset (Fin n) ↦ S.card = k) =
        (Finset.univ : Finset (Fin n)).powersetCard k := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ hkd, h⟩⟩
  rw [hfib, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Real-cast form of `card_lowDegreeSubsets_eq_sum_choose`. -/
theorem card_lowDegreeSubsets_cast_eq_sum_choose (n d : ℕ) :
    ((Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ d)).card : ℝ) =
      ∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ) := by
  exact_mod_cast card_lowDegreeSubsets_eq_sum_choose n d

lemma one_le_sum_choose (n d : ℕ) :
    (1 : ℝ) ≤ ∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ) := by
  have h0 : (0 : ℕ) ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.succ_pos d)
  calc (1 : ℝ) = (n.choose 0 : ℝ) := by simp
    _ ≤ ∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ) :=
        Finset.single_le_sum (fun k _ ↦ Nat.cast_nonneg (n.choose k)) h0

/-- Union-bound probability estimate for $G_b$:
$\mathbb{P}(G_b) \ge 1 - 2 \sum_{k=0}^d \binom{n}{k} \exp(-N b^2 / 2)$. -/
theorem measureReal_goodWalshEvent_ge {n N : ℕ} (d : ℕ) (hN : 1 ≤ N)
    {f : (Fin n → Bool) → ℝ} (hf : IsUnitBounded f) {b : ℝ} (hb : 0 ≤ b) :
    1 - 2 * (∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ)) *
        Real.exp (-(N : ℝ) * b ^ 2 / 2) ≤
      (sampleMeasure n N).real (goodWalshEvent d b f) := by
  let L : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ d)
  have hcompl :
      (goodWalshEvent d b f)ᶜ =
        ⋃ S ∈ L,
          {X : SampleCube n N |
            b < |empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S|} := by
    ext X
    simp only [goodWalshEvent_def, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le,
      Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, L, exists_prop]
  have hcompl_le :
      (sampleMeasure n N).real (goodWalshEvent d b f)ᶜ ≤
        2 * (∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ)) *
          Real.exp (-(N : ℝ) * b ^ 2 / 2) := by
    rw [hcompl]
    calc (sampleMeasure n N).real
            (⋃ S ∈ L,
              {X : SampleCube n N |
                b < |empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S|})
        ≤ ∑ S ∈ L,
            (sampleMeasure n N).real
              {X : SampleCube n N |
                b < |empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S|} :=
          measureReal_biUnion_finset_le L _
      _ ≤ ∑ _S ∈ L, 2 * Real.exp (-(N : ℝ) * b ^ 2 / 2) :=
          Finset.sum_le_sum fun S _ ↦ measureReal_abs_empiricalWalshCoeff_sub_gt_le hN hf S hb
      _ = (L.card : ℝ) * (2 * Real.exp (-(N : ℝ) * b ^ 2 / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 2 * (∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ)) *
            Real.exp (-(N : ℝ) * b ^ 2 / 2) := by
          dsimp [L]
          rw [card_lowDegreeSubsets_cast_eq_sum_choose]
          ring
  have hprob :
      (sampleMeasure n N).real (goodWalshEvent d b f) +
        (sampleMeasure n N).real (goodWalshEvent d b f)ᶜ = 1 := by
    simpa using
      measureReal_add_measureReal_compl (μ := sampleMeasure n N)
        (s := goodWalshEvent d b f) MeasurableSet.of_discrete
  linarith

/-- Sample-complexity confidence bound for $G_b$:
whenever $N \ge \frac{2}{b^2} \log\bigl(\frac{2}{\delta} \sum_{k=0}^d \binom{n}{k}\bigr)$, one has
$\mathbb{P}(G_b) \ge 1 - \delta$. -/
theorem measureReal_goodWalshEvent_ge_one_sub_delta {n N : ℕ} (d : ℕ)
    {f : (Fin n → Bool) → ℝ} (hf : IsUnitBounded f) {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (hN_log :
      (2 / b ^ 2) * Real.log ((2 / δ) * ∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ)) ≤
        (N : ℝ)) :
    1 - δ ≤ (sampleMeasure n N).real (goodWalshEvent d b f) := by
  set M : ℝ := ∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ)
  have hM1 : 1 ≤ M := one_le_sum_choose n d
  have hMpos : 0 < M := zero_lt_one.trans_le hM1
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have hlog_nonpos : Real.log ((2 / δ) * M) ≤ 0 := by
      have h2b : 0 < 2 / b ^ 2 := by positivity
      exact nonpos_of_mul_nonpos_right (by simpa using hN_log) h2b
    have harg_pos : 0 < (2 / δ) * M := by positivity
    have hle1 : (2 / δ) * M ≤ 1 := by
      rw [← Real.exp_le_one_iff, Real.exp_log harg_pos] at hlog_nonpos
      exact hlog_nonpos
    have h2δ : 2 / δ ≤ 1 := by
      have : 2 / δ * 1 ≤ (2 / δ) * M := mul_le_mul_of_nonneg_left hM1 (by positivity)
      linarith
    have h2leδ : 2 ≤ δ := (div_le_one hδ).mp h2δ
    have hprob_nonneg : 0 ≤ (sampleMeasure n 0).real (goodWalshEvent d b f) :=
      measureReal_nonneg
    linarith
  · have h1N : 1 ≤ N := hNpos
    have harg_pos : 0 < (2 / δ) * M := by positivity
    have hlog_le : Real.log ((2 / δ) * M) ≤ (N : ℝ) * b ^ 2 / 2 := by
      have hb2 : 0 < b ^ 2 / 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hN_log hb2.le
      have hne : b ^ 2 ≠ 0 := (sq_pos_of_pos hb).ne'
      have hcancel : (2 / b ^ 2) * Real.log ((2 / δ) * M) * (b ^ 2 / 2) =
          Real.log ((2 / δ) * M) := by
        field_simp
      linarith
    have hexp_le : Real.exp (-(N : ℝ) * b ^ 2 / 2) ≤ δ / (2 * M) := by
      have hneg : -(N : ℝ) * b ^ 2 / 2 ≤ -Real.log ((2 / δ) * M) := by linarith
      calc Real.exp (-(N : ℝ) * b ^ 2 / 2)
          ≤ Real.exp (-Real.log ((2 / δ) * M)) := Real.exp_le_exp.mpr hneg
        _ = ((2 / δ) * M)⁻¹ := by rw [Real.exp_neg, Real.exp_log harg_pos]
        _ = δ / (2 * M) := by field_simp
    have hterm_le : 2 * M * Real.exp (-(N : ℝ) * b ^ 2 / 2) ≤ δ := by
      calc 2 * M * Real.exp (-(N : ℝ) * b ^ 2 / 2)
          ≤ 2 * M * (δ / (2 * M)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = δ := mul_div_cancel₀ δ (by positivity)
    have hunion := measureReal_goodWalshEvent_ge d h1N hf hb.le
    dsimp [M] at hterm_le
    linarith

/-! ### Section 5: Thresholded Support Set $\mathscr{S}_a$ and Bohnenblust–Hille Size Bound -/

/-- The thresholded low-degree support set
$\mathscr{S}_a = \{S \subseteq [n] : |S| \le d,\ |\alpha_S| \ge a\}$ computed from $N$ query pairs
$q$. -/
def thresholdSupportFromQueries {n N : ℕ} (d : ℕ) (a : ℝ)
    (q : Fin N → (Fin n → Bool) × ℝ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S : Finset (Fin n) ↦
    S.card ≤ d ∧ a ≤ |empiricalWalshCoeffFromQueries q S|)

lemma thresholdSupportFromQueries_def {n N : ℕ} (d : ℕ) (a : ℝ)
    (q : Fin N → (Fin n → Bool) × ℝ) :
    thresholdSupportFromQueries d a q =
      Finset.univ.filter (fun S : Finset (Fin n) ↦
        S.card ≤ d ∧ a ≤ |empiricalWalshCoeffFromQueries q S|) := rfl

@[simp, grind =]
lemma mem_thresholdSupportFromQueries {n N : ℕ} {d : ℕ} {a : ℝ}
    {q : Fin N → (Fin n → Bool) × ℝ} {S : Finset (Fin n)} :
    S ∈ thresholdSupportFromQueries d a q ↔
      S.card ≤ d ∧ a ≤ |empiricalWalshCoeffFromQueries q S| := by
  simp [thresholdSupportFromQueries_def]

/-- The thresholded low-degree support set
$\mathscr{S}_a = \{S \subseteq [n] : |S| \le d,\ |\alpha_S| \ge a\}$ on sample $X$. -/
def thresholdSupport {n N : ℕ} (d : ℕ) (a : ℝ) (f : (Fin n → Bool) → ℝ)
    (X : SampleCube n N) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S : Finset (Fin n) ↦
    S.card ≤ d ∧ a ≤ |empiricalWalshCoeff f X S|)

lemma thresholdSupport_def {n N : ℕ} (d : ℕ) (a : ℝ) (f : (Fin n → Bool) → ℝ)
    (X : SampleCube n N) :
    thresholdSupport d a f X =
      Finset.univ.filter (fun S : Finset (Fin n) ↦
        S.card ≤ d ∧ a ≤ |empiricalWalshCoeff f X S|) := rfl

@[simp, grind =]
lemma mem_thresholdSupport {n N : ℕ} {d : ℕ} {a : ℝ} {f : (Fin n → Bool) → ℝ}
    {X : SampleCube n N} {S : Finset (Fin n)} :
    S ∈ thresholdSupport d a f X ↔
      S.card ≤ d ∧ a ≤ |empiricalWalshCoeff f X S| := by
  simp [thresholdSupport_def]

@[simp, grind =]
theorem thresholdSupportFromQueries_querySample {n N : ℕ} (d : ℕ) (a : ℝ)
    (f : (Fin n → Bool) → ℝ) (X : SampleCube n N) :
    thresholdSupportFromQueries d a (querySample f X) = thresholdSupport d a f X := rfl

/-- Coefficient upper bound outside $\mathscr{S}_a$ on the event $G_b$:
for $f$ of degree at most $d$, $0 \le b < a$, and $S \notin \mathscr{S}_a$,
$|\widehat{f}(S)| < a + b$. -/
theorem abs_fourierCoeff_lt_of_notMem_thresholdSupport {n N : ℕ} {d : ℕ} {a b : ℝ}
    (hb : 0 ≤ b) (hab : b < a) {f : (Fin n → Bool) → ℝ}
    (hf_deg : BooleanFunction.HasFourierDegreeLE d f) {X : SampleCube n N}
    (hX : X ∈ goodWalshEvent d b f) {S : Finset (Fin n)}
    (hS : S ∉ thresholdSupport d a f X) :
    |BooleanFunction.fourierCoeff f S| < a + b := by
  rw [mem_thresholdSupport, not_and] at hS
  by_cases hcard : S.card ≤ d
  · have hlt : |empiricalWalshCoeff f X S| < a := lt_of_not_ge (hS hcard)
    have hgood : |empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S| ≤ b :=
      hX S hcard
    have htri :
        |BooleanFunction.fourierCoeff f S| ≤
          |empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S| +
            |empiricalWalshCoeff f X S| := by
      have h1 := abs_sub_comm (empiricalWalshCoeff f X S) (BooleanFunction.fourierCoeff f S)
      have h2 := abs_add_le
        (BooleanFunction.fourierCoeff f S - empiricalWalshCoeff f X S)
        (empiricalWalshCoeff f X S)
      simpa [h1] using h2
    linarith
  · rw [hf_deg S (lt_of_not_ge hcard), abs_zero]
    linarith

/-- Coefficient lower bound inside $\mathscr{S}_a$ on the event $G_b$:
for every $S \in \mathscr{S}_a$, $|\widehat{f}(S)| \ge a - b$. -/
theorem le_abs_fourierCoeff_of_mem_thresholdSupport {n N : ℕ} {d : ℕ} {a b : ℝ}
    {f : (Fin n → Bool) → ℝ} {X : SampleCube n N} (hX : X ∈ goodWalshEvent d b f)
    {S : Finset (Fin n)} (hS : S ∈ thresholdSupport d a f X) :
    a - b ≤ |BooleanFunction.fourierCoeff f S| := by
  obtain ⟨hcard, ha⟩ := mem_thresholdSupport.mp hS
  have hgood : |empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S| ≤ b :=
    hX S hcard
  have htri :
      |empiricalWalshCoeff f X S| ≤
        |empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S| +
          |BooleanFunction.fourierCoeff f S| := by
    simpa using abs_add_le
      (empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S)
      (BooleanFunction.fourierCoeff f S)
  linarith

/-- Intermediate support cardinality bound via
$\sum_{S \in \mathscr{S}_a} |\widehat{f}(S)|^{2d/(d+1)}$. -/
theorem card_thresholdSupport_le_sum_rpow {n N : ℕ} {d : ℕ} (hd : 1 ≤ d) {a b : ℝ}
    (hab : b < a) {f : (Fin n → Bool) → ℝ} {X : SampleCube n N}
    (hX : X ∈ goodWalshEvent d b f) :
    ((thresholdSupport d a f X).card : ℝ) ≤
      (a - b) ^ (-TauCeti.bhExponent d) *
        ∑ S ∈ thresholdSupport d a f X,
          |BooleanFunction.fourierCoeff f S| ^ TauCeti.bhExponent d := by
  have hp : 0 < TauCeti.bhExponent d := by
    have hdR : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    rw [TauCeti.bhExponent_def]; positivity
  have hab_pos : 0 < a - b := sub_pos.mpr hab
  have hsum :
      ((thresholdSupport d a f X).card : ℝ) * (a - b) ^ TauCeti.bhExponent d ≤
        ∑ S ∈ thresholdSupport d a f X,
          |BooleanFunction.fourierCoeff f S| ^ TauCeti.bhExponent d := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun S hS ↦ ?_
    exact Real.rpow_le_rpow hab_pos.le (le_abs_fourierCoeff_of_mem_thresholdSupport hX hS) hp.le
  calc ((thresholdSupport d a f X).card : ℝ)
      = (a - b) ^ (-TauCeti.bhExponent d) *
          (((thresholdSupport d a f X).card : ℝ) * (a - b) ^ TauCeti.bhExponent d) := by
        rw [mul_left_comm, ← Real.rpow_add hab_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    _ ≤ (a - b) ^ (-TauCeti.bhExponent d) *
          ∑ S ∈ thresholdSupport d a f X,
            |BooleanFunction.fourierCoeff f S| ^ TauCeti.bhExponent d :=
        mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hab_pos.le _)

/-- Bohnenblust–Hille bound on the size of the thresholded support set $\mathscr{S}_a$ on $G_b$:
$|\mathscr{S}_a| \le (a - b)^{-2d/(d+1)} (B_d^{\{\pm 1\}})^{2d/(d+1)}$. -/
theorem card_thresholdSupport_le {n N : ℕ} {d : ℕ} (hd : 1 ≤ d) {a b : ℝ}
    (hab : b < a) {f : (Fin n → Bool) → ℝ}
    (hf_deg : BooleanFunction.HasFourierDegreeLE d f) (hf : IsUnitBounded f)
    {X : SampleCube n N} (hX : X ∈ goodWalshEvent d b f) :
    ((thresholdSupport d a f X).card : ℝ) ≤
      (a - b) ^ (-TauCeti.bhExponent d) *
        (BooleanFunction.discreteBohnenblustHilleConst d) ^ TauCeti.bhExponent d := by
  have hab_pos : 0 < a - b := sub_pos.mpr hab
  have hsub :
      ∑ S ∈ thresholdSupport d a f X,
          |BooleanFunction.fourierCoeff f S| ^ TauCeti.bhExponent d ≤
        ∑ S : Finset (Fin n),
          |BooleanFunction.fourierCoeff f S| ^ TauCeti.bhExponent d :=
    Finset.sum_le_univ_sum_of_nonneg fun S ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hbh := sum_rpow_fourierCoeff_le_discreteBohnenblustHilleConst_rpow hd hf_deg hf
  exact (card_thresholdSupport_le_sum_rpow hd hab hX).trans
    (mul_le_mul_of_nonneg_left (hsub.trans hbh) (Real.rpow_nonneg hab_pos.le _))

/-! ### Section 6: Thresholded Hypothesis Function $h_{a,b}$ and Parseval $L_2$-Error Bounds -/

/-- The random hypothesis function $h_{a,b}(x) = \sum_{S \in \mathscr{S}_a} \alpha_S w_S(x)$
constructed directly from $N$ query pairs $q$. -/
def thresholdHypothesisFromQueries {n N : ℕ} (d : ℕ) (a : ℝ)
    (q : Fin N → (Fin n → Bool) × ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ S ∈ thresholdSupportFromQueries d a q,
    empiricalWalshCoeffFromQueries q S * BooleanFunction.walshChar S x

lemma thresholdHypothesisFromQueries_def {n N : ℕ} (d : ℕ) (a : ℝ)
    (q : Fin N → (Fin n → Bool) × ℝ) (x : Fin n → Bool) :
    thresholdHypothesisFromQueries d a q x =
      ∑ S ∈ thresholdSupportFromQueries d a q,
        empiricalWalshCoeffFromQueries q S * BooleanFunction.walshChar S x := rfl

/-- The random hypothesis function $h_{a,b}(x) = \sum_{S \in \mathscr{S}_a} \alpha_S w_S(x)$
on sample $X$. -/
def thresholdHypothesis {n N : ℕ} (d : ℕ) (a : ℝ) (f : (Fin n → Bool) → ℝ)
    (X : SampleCube n N) (x : Fin n → Bool) : ℝ :=
  ∑ S ∈ thresholdSupport d a f X,
    empiricalWalshCoeff f X S * BooleanFunction.walshChar S x

lemma thresholdHypothesis_def {n N : ℕ} (d : ℕ) (a : ℝ) (f : (Fin n → Bool) → ℝ)
    (X : SampleCube n N) (x : Fin n → Bool) :
    thresholdHypothesis d a f X x =
      ∑ S ∈ thresholdSupport d a f X,
        empiricalWalshCoeff f X S * BooleanFunction.walshChar S x := rfl

@[simp, grind =]
theorem thresholdHypothesisFromQueries_querySample {n N : ℕ} (d : ℕ) (a : ℝ)
    (f : (Fin n → Bool) → ℝ) (X : SampleCube n N) :
    thresholdHypothesisFromQueries d a (querySample f X) = thresholdHypothesis d a f X := rfl

/-- Walsh–Fourier coefficients of `thresholdHypothesis d a f X`. -/
@[simp, grind =]
theorem fourierCoeff_thresholdHypothesis {n N : ℕ} (d : ℕ) (a : ℝ)
    (f : (Fin n → Bool) → ℝ) (X : SampleCube n N) (S : Finset (Fin n)) :
    BooleanFunction.fourierCoeff (thresholdHypothesis d a f X) S =
      if S ∈ thresholdSupport d a f X then empiricalWalshCoeff f X S else 0 := by
  change BooleanFunction.fourierCoeff
    (fun x ↦ ∑ T ∈ thresholdSupport d a f X,
      empiricalWalshCoeff f X T * BooleanFunction.walshChar T x) S = _
  rw [BooleanFunction.fourierCoeff_sum]
  simp_rw [BooleanFunction.fourierCoeff_smul, BooleanFunction.fourierCoeff_walshChar]
  split_ifs with hS
  · rw [Finset.sum_eq_single S (fun T _ hTS ↦ by simp [hTS])
      (fun hm ↦ absurd hS hm)]
    simp
  · exact Finset.sum_eq_zero fun T hT ↦ by
      simp [show T ≠ S from fun h ↦ hS (h ▸ hT)]

/-- The hypothesis function `thresholdHypothesis d a f X` has Walsh–Fourier degree at most $d$. -/
theorem hasFourierDegreeLE_thresholdHypothesis {n N : ℕ} (d : ℕ) (a : ℝ)
    (f : (Fin n → Bool) → ℝ) (X : SampleCube n N) :
    BooleanFunction.HasFourierDegreeLE d (thresholdHypothesis d a f X) := by
  intro S hS
  rw [fourierCoeff_thresholdHypothesis, ite_eq_right_iff]
  intro hmem
  exact absurd (mem_thresholdSupport.mp hmem).1 (not_le_of_gt hS)

/-- Exact Parseval $L_2$-error decomposition for `thresholdHypothesis d a f X`:
$\|h_{a,b} - f\|_{L_2}^2 = \sum_{S \in \mathscr{S}_a} |\alpha_S - \widehat{f}(S)|^2 +
\sum_{S \notin \mathscr{S}_a} |\widehat{f}(S)|^2$. -/
theorem cubeExpect_thresholdHypothesis_sub_sq {n N : ℕ} (d : ℕ) (a : ℝ)
    (f : (Fin n → Bool) → ℝ) (X : SampleCube n N) :
    BooleanFunction.cubeExpect (fun x ↦ (thresholdHypothesis d a f X x - f x) ^ 2) =
      (∑ S ∈ thresholdSupport d a f X,
          (empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S) ^ 2) +
        ∑ S ∈ (thresholdSupport d a f X)ᶜ,
          BooleanFunction.fourierCoeff f S ^ 2 := by
  rw [BooleanFunction.parseval,
    ← Finset.sum_add_sum_compl (thresholdSupport d a f X)]
  congr 1
  · refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [BooleanFunction.fourierCoeff_sub, fourierCoeff_thresholdHypothesis,
      ite_eq_left hS]
  · refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hnot : S ∉ thresholdSupport d a f X := Finset.mem_compl.mp hS
    rw [BooleanFunction.fourierCoeff_sub, fourierCoeff_thresholdHypothesis,
      ite_eq_right hnot, zero_sub, neg_sq]

private lemma two_div_add_bhExponent (d : ℕ) :
    2 / ((d : ℝ) + 1) + TauCeti.bhExponent d = 2 := by
  rw [TauCeti.bhExponent_def]
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private lemma sq_le_rpow_mul_rpow_bhExponent {d : ℕ} {r M : ℝ}
    (hr : 0 ≤ r) (hM : 0 < M) (hrM : r ≤ M) :
    r ^ 2 ≤ M ^ (2 / ((d : ℝ) + 1)) * r ^ TauCeti.bhExponent d := by
  have hexp : (0 : ℝ) ≤ 2 / ((d : ℝ) + 1) := by positivity
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hlhs : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [hlhs]
    exact mul_nonneg (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg le_rfl _)
  · calc r ^ 2 = r ^ (2 : ℝ) := (Real.rpow_two r).symm
      _ = r ^ (2 / ((d : ℝ) + 1) + TauCeti.bhExponent d) := by
          rw [two_div_add_bhExponent]
      _ = r ^ (2 / ((d : ℝ) + 1)) * r ^ TauCeti.bhExponent d :=
          Real.rpow_add hr_pos _ _
      _ ≤ M ^ (2 / ((d : ℝ) + 1)) * r ^ TauCeti.bhExponent d :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hr_pos.le hrM hexp)
            (Real.rpow_nonneg hr_pos.le _)

private lemma sq_lt_rpow_mul_rpow_bhExponent {d : ℕ} {r M : ℝ}
    (hr : 0 < r) (hrM : r < M) :
    r ^ 2 < M ^ (2 / ((d : ℝ) + 1)) * r ^ TauCeti.bhExponent d := by
  have hexp : (0 : ℝ) < 2 / ((d : ℝ) + 1) := by positivity
  calc r ^ 2 = r ^ (2 : ℝ) := (Real.rpow_two r).symm
    _ = r ^ (2 / ((d : ℝ) + 1) + TauCeti.bhExponent d) := by
        rw [two_div_add_bhExponent]
    _ = r ^ (2 / ((d : ℝ) + 1)) * r ^ TauCeti.bhExponent d :=
        Real.rpow_add hr _ _
    _ < M ^ (2 / ((d : ℝ) + 1)) * r ^ TauCeti.bhExponent d :=
        mul_lt_mul_of_pos_right
          (Real.rpow_lt_rpow hr.le hrM hexp)
          (Real.rpow_pos_of_pos hr _)

/-- Parseval $L_2$-error bound for `thresholdHypothesis d a f X` on the event $G_b$:
$\|h_{a,b} - f\|_{L_2}^2 \le (B_d^{\{\pm 1\}})^{2d/(d+1)}
\bigl((a - b)^{-2d/(d+1)} b^2 + (a + b)^{2/(d+1)}\bigr)$. -/
theorem cubeExpect_thresholdHypothesis_sub_sq_le {n N : ℕ} {d : ℕ} (hd : 1 ≤ d)
    {a b : ℝ} (hb : 0 ≤ b) (hab : b < a) {f : (Fin n → Bool) → ℝ}
    (hf_deg : BooleanFunction.HasFourierDegreeLE d f) (hf : IsUnitBounded f)
    {X : SampleCube n N} (hX : X ∈ goodWalshEvent d b f) :
    BooleanFunction.cubeExpect (fun x ↦ (thresholdHypothesis d a f X x - f x) ^ 2) ≤
      (BooleanFunction.discreteBohnenblustHilleConst d) ^ TauCeti.bhExponent d *
        ((a - b) ^ (-TauCeti.bhExponent d) * b ^ 2 +
          (a + b) ^ (2 / ((d : ℝ) + 1))) := by
  rw [cubeExpect_thresholdHypothesis_sub_sq]
  have h1 :
      ∑ S ∈ thresholdSupport d a f X,
          (empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S) ^ 2 ≤
        ((thresholdSupport d a f X).card : ℝ) * b ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun S hS ↦ ?_
    have hgood := hX S (mem_thresholdSupport.mp hS).1
    rw [← sq_abs (empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S)]
    exact pow_le_pow_left₀ (abs_nonneg _) hgood 2
  have h1' :
      ((thresholdSupport d a f X).card : ℝ) * b ^ 2 ≤
        (BooleanFunction.discreteBohnenblustHilleConst d) ^ TauCeti.bhExponent d *
          ((a - b) ^ (-TauCeti.bhExponent d) * b ^ 2) := by
    have hcard := card_thresholdSupport_le hd hab hf_deg hf hX
    calc ((thresholdSupport d a f X).card : ℝ) * b ^ 2
        ≤ ((a - b) ^ (-TauCeti.bhExponent d) *
            (BooleanFunction.discreteBohnenblustHilleConst d) ^ TauCeti.bhExponent d) *
            b ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (sq_nonneg b)
      _ = (BooleanFunction.discreteBohnenblustHilleConst d) ^ TauCeti.bhExponent d *
            ((a - b) ^ (-TauCeti.bhExponent d) * b ^ 2) := by ring
  have hab_pos : 0 < a + b := by linarith
  have h2 :
      ∑ S ∈ (thresholdSupport d a f X)ᶜ, BooleanFunction.fourierCoeff f S ^ 2 ≤
        (a + b) ^ (2 / ((d : ℝ) + 1)) *
          ∑ S ∈ (thresholdSupport d a f X)ᶜ,
            |BooleanFunction.fourierCoeff f S| ^ TauCeti.bhExponent d := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS ↦ ?_
    have hnot : S ∉ thresholdSupport d a f X := Finset.mem_compl.mp hS
    have hlt := abs_fourierCoeff_lt_of_notMem_thresholdSupport hb hab hf_deg hX hnot
    rw [← sq_abs (BooleanFunction.fourierCoeff f S)]
    exact sq_le_rpow_mul_rpow_bhExponent (abs_nonneg _) hab_pos hlt.le
  have h2' :
      (a + b) ^ (2 / ((d : ℝ) + 1)) *
          ∑ S ∈ (thresholdSupport d a f X)ᶜ,
            |BooleanFunction.fourierCoeff f S| ^ TauCeti.bhExponent d ≤
        (BooleanFunction.discreteBohnenblustHilleConst d) ^ TauCeti.bhExponent d *
          (a + b) ^ (2 / ((d : ℝ) + 1)) := by
    have hsub :
        ∑ S ∈ (thresholdSupport d a f X)ᶜ,
            |BooleanFunction.fourierCoeff f S| ^ TauCeti.bhExponent d ≤
          ∑ S : Finset (Fin n),
            |BooleanFunction.fourierCoeff f S| ^ TauCeti.bhExponent d :=
      Finset.sum_le_univ_sum_of_nonneg fun S ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hbh := sum_rpow_fourierCoeff_le_discreteBohnenblustHilleConst_rpow hd hf_deg hf
    calc (a + b) ^ (2 / ((d : ℝ) + 1)) *
            ∑ S ∈ (thresholdSupport d a f X)ᶜ,
              |BooleanFunction.fourierCoeff f S| ^ TauCeti.bhExponent d
        ≤ (a + b) ^ (2 / ((d : ℝ) + 1)) *
            (BooleanFunction.discreteBohnenblustHilleConst d) ^ TauCeti.bhExponent d :=
          mul_le_mul_of_nonneg_left (hsub.trans hbh) (Real.rpow_nonneg hab_pos.le _)
      _ = (BooleanFunction.discreteBohnenblustHilleConst d) ^ TauCeti.bhExponent d *
            (a + b) ^ (2 / ((d : ℝ) + 1)) := mul_comm _ _
  linarith

/-- Strict Parseval $L_2$-error bound for `thresholdHypothesis d a f X` on $G_b$ whenever at least
one nonzero Walsh–Fourier coefficient of $f$ lies outside $\mathscr{S}_a$:
$\|h_{a,b} - f\|_{L_2}^2 < (B_d^{\{\pm 1\}})^{2d/(d+1)}
\bigl((a - b)^{-2d/(d+1)} b^2 + (a + b)^{2/(d+1)}\bigr)$. -/
theorem cubeExpect_thresholdHypothesis_sub_sq_lt {n N : ℕ} {d : ℕ} (hd : 1 ≤ d)
    {a b : ℝ} (hb : 0 ≤ b) (hab : b < a) {f : (Fin n → Bool) → ℝ}
    (hf_deg : BooleanFunction.HasFourierDegreeLE d f) (hf : IsUnitBounded f)
    {X : SampleCube n N} (hX : X ∈ goodWalshEvent d b f)
    (hnot0 : ∃ S ∉ thresholdSupport d a f X, BooleanFunction.fourierCoeff f S ≠ 0) :
    BooleanFunction.cubeExpect (fun x ↦ (thresholdHypothesis d a f X x - f x) ^ 2) <
      (BooleanFunction.discreteBohnenblustHilleConst d) ^ TauCeti.bhExponent d *
        ((a - b) ^ (-TauCeti.bhExponent d) * b ^ 2 +
          (a + b) ^ (2 / ((d : ℝ) + 1))) := by
  rw [cubeExpect_thresholdHypothesis_sub_sq]
  have h1 :
      ∑ S ∈ thresholdSupport d a f X,
          (empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S) ^ 2 ≤
        (BooleanFunction.discreteBohnenblustHilleConst d) ^ TauCeti.bhExponent d *
          ((a - b) ^ (-TauCeti.bhExponent d) * b ^ 2) := by
    have hsum :
        ∑ S ∈ thresholdSupport d a f X,
            (empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S) ^ 2 ≤
          ((thresholdSupport d a f X).card : ℝ) * b ^ 2 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun S hS ↦ ?_
      have hgood := hX S (mem_thresholdSupport.mp hS).1
      rw [← sq_abs (empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S)]
      exact pow_le_pow_left₀ (abs_nonneg _) hgood 2
    have hcard := card_thresholdSupport_le hd hab hf_deg hf hX
    calc ∑ S ∈ thresholdSupport d a f X,
            (empiricalWalshCoeff f X S - BooleanFunction.fourierCoeff f S) ^ 2
        ≤ ((thresholdSupport d a f X).card : ℝ) * b ^ 2 := hsum
      _ ≤ ((a - b) ^ (-TauCeti.bhExponent d) *
            (BooleanFunction.discreteBohnenblustHilleConst d) ^ TauCeti.bhExponent d) *
            b ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (sq_nonneg b)
      _ = (BooleanFunction.discreteBohnenblustHilleConst d) ^ TauCeti.bhExponent d *
            ((a - b) ^ (-TauCeti.bhExponent d) * b ^ 2) := by ring
  have hab_pos : 0 < a + b := by linarith
  obtain ⟨S₀, hS₀_not, hS₀_ne⟩ := hnot0
  have h2 :
      ∑ S ∈ (thresholdSupport d a f X)ᶜ, BooleanFunction.fourierCoeff f S ^ 2 <
        (a + b) ^ (2 / ((d : ℝ) + 1)) *
          ∑ S ∈ (thresholdSupport d a f X)ᶜ,
            |BooleanFunction.fourierCoeff f S| ^ TauCeti.bhExponent d := by
    rw [Finset.mul_sum]
    refine Finset.sum_lt_sum (fun S hS ↦ ?_) ⟨S₀, Finset.mem_compl.mpr hS₀_not, ?_⟩
    · have hnot : S ∉ thresholdSupport d a f X := Finset.mem_compl.mp hS
      have hlt := abs_fourierCoeff_lt_of_notMem_thresholdSupport hb hab hf_deg hX hnot
      rw [← sq_abs (BooleanFunction.fourierCoeff f S)]
      exact sq_le_rpow_mul_rpow_bhExponent (abs_nonneg _) hab_pos hlt.le
    · have hlt := abs_fourierCoeff_lt_of_notMem_thresholdSupport hb hab hf_deg hX hS₀_not
      rw [← sq_abs (BooleanFunction.fourierCoeff f S₀)]
      exact sq_lt_rpow_mul_rpow_bhExponent (abs_pos.mpr hS₀_ne) hlt
  have h2' :
      (a + b) ^ (2 / ((d : ℝ) + 1)) *
          ∑ S ∈ (thresholdSupport d a f X)ᶜ,
            |BooleanFunction.fourierCoeff f S| ^ TauCeti.bhExponent d ≤
        (BooleanFunction.discreteBohnenblustHilleConst d) ^ TauCeti.bhExponent d *
          (a + b) ^ (2 / ((d : ℝ) + 1)) := by
    have hsub :
        ∑ S ∈ (thresholdSupport d a f X)ᶜ,
            |BooleanFunction.fourierCoeff f S| ^ TauCeti.bhExponent d ≤
          ∑ S : Finset (Fin n),
            |BooleanFunction.fourierCoeff f S| ^ TauCeti.bhExponent d :=
      Finset.sum_le_univ_sum_of_nonneg fun S ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hbh := sum_rpow_fourierCoeff_le_discreteBohnenblustHilleConst_rpow hd hf_deg hf
    calc (a + b) ^ (2 / ((d : ℝ) + 1)) *
            ∑ S ∈ (thresholdSupport d a f X)ᶜ,
              |BooleanFunction.fourierCoeff f S| ^ TauCeti.bhExponent d
        ≤ (a + b) ^ (2 / ((d : ℝ) + 1)) *
            (BooleanFunction.discreteBohnenblustHilleConst d) ^ TauCeti.bhExponent d :=
          mul_le_mul_of_nonneg_left (hsub.trans hbh) (Real.rpow_nonneg hab_pos.le _)
      _ = (BooleanFunction.discreteBohnenblustHilleConst d) ^ TauCeti.bhExponent d *
            (a + b) ^ (2 / ((d : ℝ) + 1)) := mul_comm _ _
  linarith

private lemma opt_threshold_terms_eq (d : ℕ) {b : ℝ} (hb : 0 < b) :
    let a := b * (1 + Real.sqrt ((d : ℝ) + 1))
    (a - b) ^ (-TauCeti.bhExponent d) * b ^ 2 + (a + b) ^ (2 / ((d : ℝ) + 1)) =
      b ^ (2 / ((d : ℝ) + 1)) *
        (((d : ℝ) + 1) ^ (-(d : ℝ) / ((d : ℝ) + 1)) +
          (2 + Real.sqrt ((d : ℝ) + 1)) ^ (2 / ((d : ℝ) + 1))) := by
  intro a
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hsqrt : (0 : ℝ) < Real.sqrt ((d : ℝ) + 1) := Real.sqrt_pos.mpr hd1
  have hsub : a - b = b * Real.sqrt ((d : ℝ) + 1) := by dsimp [a]; ring
  have hadd : a + b = b * (2 + Real.sqrt ((d : ℝ) + 1)) := by dsimp [a]; ring
  have h1 :
      (a - b) ^ (-TauCeti.bhExponent d) * b ^ 2 =
        b ^ (2 / ((d : ℝ) + 1)) * ((d : ℝ) + 1) ^ (-(d : ℝ) / ((d : ℝ) + 1)) := by
    rw [hsub, Real.mul_rpow hb.le hsqrt.le, mul_right_comm, ← Real.rpow_two b,
      ← Real.rpow_add hb]
    have hexp_b : -TauCeti.bhExponent d + 2 = 2 / ((d : ℝ) + 1) := by
      linarith [two_div_add_bhExponent d]
    have hexp_d :
        (Real.sqrt ((d : ℝ) + 1)) ^ (-TauCeti.bhExponent d) =
          ((d : ℝ) + 1) ^ (-(d : ℝ) / ((d : ℝ) + 1)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd1.le, TauCeti.bhExponent_def]
      congr 1
      have hd_ne : (d : ℝ) + 1 ≠ 0 := hd1.ne'
      field_simp
    rw [hexp_b, hexp_d]
  have h2 :
      (a + b) ^ (2 / ((d : ℝ) + 1)) =
        b ^ (2 / ((d : ℝ) + 1)) * (2 + Real.sqrt ((d : ℝ) + 1)) ^ (2 / ((d : ℝ) + 1)) := by
    rw [hadd, Real.mul_rpow hb.le (by positivity)]
  rw [h1, h2, ← mul_add]

/-- Parseval $L_2$-error bound at the optimal threshold $a = b(1 + \sqrt{d + 1})$ on $G_b$:
$\|h_{b(1 + \sqrt{d+1}), b} - f\|_{L_2}^2 \le (B_d^{\{\pm 1\}})^{2d/(d+1)} b^{2/(d+1)}
\bigl((d + 1)^{-d/(d+1)} + (2 + \sqrt{d + 1})^{2/(d+1)}\bigr)$. -/
theorem cubeExpect_thresholdHypothesis_opt_sub_sq_le {n N : ℕ} {d : ℕ} (hd : 1 ≤ d)
    {b : ℝ} (hb : 0 < b) {f : (Fin n → Bool) → ℝ}
    (hf_deg : BooleanFunction.HasFourierDegreeLE d f) (hf : IsUnitBounded f)
    {X : SampleCube n N} (hX : X ∈ goodWalshEvent d b f) :
    BooleanFunction.cubeExpect
        (fun x ↦
          (thresholdHypothesis d (b * (1 + Real.sqrt ((d : ℝ) + 1))) f X x - f x) ^ 2) ≤
      (BooleanFunction.discreteBohnenblustHilleConst d) ^ TauCeti.bhExponent d *
        b ^ (2 / ((d : ℝ) + 1)) *
        (((d : ℝ) + 1) ^ (-(d : ℝ) / ((d : ℝ) + 1)) +
          (2 + Real.sqrt ((d : ℝ) + 1)) ^ (2 / ((d : ℝ) + 1))) := by
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hsqrt : (0 : ℝ) < Real.sqrt ((d : ℝ) + 1) := Real.sqrt_pos.mpr hd1
  have hab : b < b * (1 + Real.sqrt ((d : ℝ) + 1)) := by
    calc b = b * 1 := (mul_one b).symm
      _ < b * (1 + Real.sqrt ((d : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left (by linarith) hb
  have hgen := cubeExpect_thresholdHypothesis_sub_sq_le hd hb.le hab hf_deg hf hX
  rw [opt_threshold_terms_eq d hb, ← mul_assoc] at hgen
  exact hgen

/-- Strict Parseval $L_2$-error bound at the optimal threshold $a = b(1 + \sqrt{d + 1})$ on $G_b$
whenever at least one nonzero Walsh–Fourier coefficient of $f$ lies outside $\mathscr{S}_a$. -/
theorem cubeExpect_thresholdHypothesis_opt_sub_sq_lt {n N : ℕ} {d : ℕ} (hd : 1 ≤ d)
    {b : ℝ} (hb : 0 < b) {f : (Fin n → Bool) → ℝ}
    (hf_deg : BooleanFunction.HasFourierDegreeLE d f) (hf : IsUnitBounded f)
    {X : SampleCube n N} (hX : X ∈ goodWalshEvent d b f)
    (hnot0 :
      ∃ S ∉ thresholdSupport d (b * (1 + Real.sqrt ((d : ℝ) + 1))) f X,
        BooleanFunction.fourierCoeff f S ≠ 0) :
    BooleanFunction.cubeExpect
        (fun x ↦
          (thresholdHypothesis d (b * (1 + Real.sqrt ((d : ℝ) + 1))) f X x - f x) ^ 2) <
      (BooleanFunction.discreteBohnenblustHilleConst d) ^ TauCeti.bhExponent d *
        b ^ (2 / ((d : ℝ) + 1)) *
        (((d : ℝ) + 1) ^ (-(d : ℝ) / ((d : ℝ) + 1)) +
          (2 + Real.sqrt ((d : ℝ) + 1)) ^ (2 / ((d : ℝ) + 1))) := by
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hsqrt : (0 : ℝ) < Real.sqrt ((d : ℝ) + 1) := Real.sqrt_pos.mpr hd1
  have hab : b < b * (1 + Real.sqrt ((d : ℝ) + 1)) := by
    calc b = b * 1 := (mul_one b).symm
      _ < b * (1 + Real.sqrt ((d : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left (by linarith) hb
  have hgen := cubeExpect_thresholdHypothesis_sub_sq_lt hd hb.le hab hf_deg hf hX hnot0
  rw [opt_threshold_terms_eq d hb, ← mul_assoc] at hgen
  exact hgen

end Papers.arxiv_2109_10162

end
