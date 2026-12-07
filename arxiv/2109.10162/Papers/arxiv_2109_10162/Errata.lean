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

public import Papers.arxiv_2109_10162.LearningTheorems

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Boundary Counterexamples for Combined Low-Degree Learning and Degree-Two Non-Vacuity

Establishes genuine counterexamples on the Boolean hypercube to the unguarded boundary cases
$n = 1$ and $d = 1$ of Theorem 1 of Eskenazis and Ivanisvili
(`arXiv:2109.10162v3`), valid simultaneously against every real constant $C \in \mathbb{R}$ and
every deterministic sample-map query learner, together with a concrete degree-$2$ Boolean
multiplexer non-vacuity witness on $n = 3, d = 2$ jointly satisfying all hypotheses and the
learning guarantee of `exists_const_queryLearner_cubeExpect_lt_min_exp`.

## Main declarations

- `Papers.arxiv_2109_10162.exists_unitBounded_degOne_queryLearner_fails_min_exp_dim_one`,
  `Papers.arxiv_2109_10162.not_exists_const_queryLearner_cubeExpect_lt_min_exp_dim_one`:
  counterexample to the combined $\min$-sample-complexity bound at $n = 1, d = 1, N = 1,
  \varepsilon = 1/8, \delta = \exp(-1/32)$ for all $C \in \mathbb{R}$ and all deterministic
  $1$-query sample-map algorithms.
- `Papers.arxiv_2109_10162.exists_unitBounded_degOne_queryLearner_fails_min_exp_deg_one`,
  `Papers.arxiv_2109_10162.not_exists_const_queryLearner_cubeExpect_lt_min_exp_deg_one`:
  counterexample to the combined $\min$-sample-complexity bound at $n = 2^{100} \ge 2, d = 1,
  N = 95, \varepsilon = 9/10, \delta = 1/2$ for all $C \in \mathbb{R}$ and all deterministic
  $95$-query sample-map algorithms via dictator Walsh characters, Parseval orthogonality, and
  fiberwise trace counting.
- `Papers.arxiv_2109_10162.muxThree`, `Papers.arxiv_2109_10162.muxThree_eq_walsh`,
  `Papers.arxiv_2109_10162.isBoolValued_muxThree`,
  `Papers.arxiv_2109_10162.isUnitBounded_muxThree`,
  `Papers.arxiv_2109_10162.hasFourierDegreeLE_two_muxThree`,
  `Papers.arxiv_2109_10162.fourierCoeff_muxThree_zero_two_ne_zero`,
  `Papers.arxiv_2109_10162.nonvacuous_exists_const_queryLearner_muxThree`: the $3$-variable
  Boolean multiplexer function of exact Walsh–Fourier degree $2$ and its intended-domain joint
  non-vacuity instantiation of `exists_const_queryLearner_cubeExpect_lt_min_exp`.

## Source correspondence

- `BH-learning.tex`: Section 1, Theorem 1 (`\label{thm:main}`,
  Equation (3)) and Theorem 2 (`\label{thm:main2}`, Equation (4)).

## Formalization Notes

1. **Boundary case $n = 1, d = 1$ in Theorem 1**: At $n = 1, d = 1, N = 1,
   \varepsilon = 1/8, \delta = \exp(-1/32) \in (0, 1)$, the Low-Degree Algorithm branch of
   Equation (3) equals $(4 \cdot 1 \cdot 1^1 / (1/8)) \log(1 / \exp(-1/32)) = 1 \le N$ for every
   $C \in \mathbb{R}$, yet every deterministic $1$-query sample-map algorithm fails with
   probability $1$ on some unit-bounded degree-$\le 1$ function (randomized learners with internal
   coin flips are not ruled out at $n = 1$)
   (`exists_unitBounded_degOne_queryLearner_fails_min_exp_dim_one`).
2. **Boundary case $d = 1, n \ge 2$ in Theorem 1**: At $d = 1$,
   $\log d = \log 1 = 0$ collapses $\exp(C d^{3/2} \sqrt{\log d}) = 1$ independently of
   $C \in \mathbb{R}$. Consequently, at $n = 2^{100} \ge 2, d = 1, N = 95, \varepsilon = 9/10,
   \delta = 1/2$, Equation (3) holds for every $C \in \mathbb{R}$, yet for every deterministic
   $95$-query sample-map algorithm (and hence also for randomized algorithms by averaging) there
   exists a coordinate dictator $w_{\{i\}}$ on which the success probability is strictly less than
   $1 - \delta = 1/2$
   (`exists_unitBounded_degOne_queryLearner_fails_min_exp_deg_one`). Theorem 1 holds with
   $\sqrt{\log d}$ for all $2 \le d \le n$ (`exists_const_queryLearner_cubeExpect_lt_min_exp`),
   and for all $1 \le d \le n$ ($n \ge 2$) with $\log(d + 1)$
   (`exists_const_queryLearner_cubeExpect_lt_min_exp_log_succ`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2109_10162

open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-! ### Section 1: Dimension-One Counterexample ($n = 1, d = 1$) for All $C \in \mathbb{R}$ -/

/-- Genuine counterexample at $n = 1, d = 1, N = 1, \varepsilon = 1/8 \in (0, 1)$, and
$\delta = \exp(-1/32) \in (0, 1)$: for every real constant $C \in \mathbb{R}$, the combined
$\min$-sample-complexity bound does not exceed $N = 1$, yet for every deterministic $1$-query
sample-map algorithm `alg` there exists a unit-bounded function
$f : (\mathrm{Fin}\,1 \to \mathrm{Bool}) \to [-1, 1]$ of Walsh–Fourier degree at most $1$ on
which the event $\{\| \mathrm{alg}(\text{querySample } f\, X) - f \|_{L_2}^2 < \varepsilon\}$ has
measure $0$. -/
theorem exists_unitBounded_degOne_queryLearner_fails_min_exp_dim_one :
    let ε : ℝ := 1 / 8
    let δ : ℝ := Real.exp (-1 / 32)
    0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 ∧
      (∀ C : ℝ,
        min (Real.exp (C * (1 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log (1 : ℝ))) /
              ε ^ (1 + 1))
            (4 * (1 : ℝ) * (1 : ℝ) ^ 1 / ε) * Real.log ((1 : ℝ) / δ) ≤ (1 : ℝ)) ∧
      ∀ alg : (Fin 1 → (Fin 1 → Bool) × ℝ) → (Fin 1 → Bool) → ℝ,
        ∃ f : (Fin 1 → Bool) → ℝ,
          BooleanFunction.HasFourierDegreeLE 1 f ∧ IsUnitBounded f ∧
            (sampleMeasure 1 1).real
              {X : SampleCube 1 1 |
                BooleanFunction.cubeExpect
                  (fun x ↦ (alg (querySample f X) x - f x) ^ 2) < ε} = 0 ∧
            ¬ (1 - δ ≤ (sampleMeasure 1 1).real
                {X : SampleCube 1 1 |
                  BooleanFunction.cubeExpect
                    (fun x ↦ (alg (querySample f X) x - f x) ^ 2) < ε}) := by
  intro ε δ
  have hε0 : 0 < ε := by dsimp [ε]; norm_num
  have hε1 : ε < 1 := by dsimp [ε]; norm_num
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ1 : δ < 1 := by dsimp [δ]; rw [Real.exp_lt_one_iff]; norm_num
  have hlog : Real.log ((1 : ℝ) / δ) = 1 / 32 := by
    dsimp [δ]
    rw [one_div, ← Real.exp_neg, show -(-1 / 32 : ℝ) = 1 / 32 by ring, Real.log_exp]
  refine ⟨hε0, hε1, hδ0, hδ1, fun C ↦ ?_, fun alg ↦ ?_⟩
  · have hmin :
        min (Real.exp (C * (1 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log (1 : ℝ))) /
              ε ^ (1 + 1))
            (4 * (1 : ℝ) * (1 : ℝ) ^ 1 / ε) ≤ 32 := by
      refine (min_le_right _ _).trans ?_
      dsimp [ε]; norm_num
    rw [hlog]
    linarith
  · obtain ⟨f, hf_deg, hf_bdd, hprob0, -⟩ :=
      exists_unitBounded_degOne_queryLearner_fails_dim_one.2.2.2.2.2 alg
    refine ⟨f, hf_deg, hf_bdd, hprob0, ?_⟩
    rw [hprob0]
    linarith

/-- Dropping the dimension lower bound $n \ge 2$ falsifies the universal combined
$\min$-sample-complexity learning statement at $n = 1, d = 1$. -/
theorem not_exists_const_queryLearner_cubeExpect_lt_min_exp_dim_one :
    ¬ ∃ C : ℝ,
        ∀ {n N d : ℕ}, 1 ≤ n → 1 ≤ d → d ≤ n →
          ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ < 1 →
            min (Real.exp (C * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log (d : ℝ))) /
                  ε ^ (d + 1))
                (4 * (d : ℝ) * (n : ℝ) ^ d / ε) * Real.log ((n : ℝ) / δ) ≤ (N : ℝ) →
              ∃ alg : (Fin N → (Fin n → Bool) × ℝ) → (Fin n → Bool) → ℝ,
                ∀ f : (Fin n → Bool) → ℝ,
                  BooleanFunction.HasFourierDegreeLE d f → IsUnitBounded f →
                    1 - δ ≤ (sampleMeasure n N).real
                      {X : SampleCube n N |
                        BooleanFunction.cubeExpect
                          (fun x ↦ (alg (querySample f X) x - f x) ^ 2) < ε} := by
  rintro ⟨C, hC⟩
  obtain ⟨hε0, hε1, hδ0, hδ1, hN, hfail⟩ :=
    exists_unitBounded_degOne_queryLearner_fails_min_exp_dim_one
  have hN' :
      min (Real.exp (C * ((1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log ((1 : ℕ) : ℝ))) /
            (1 / 8 : ℝ) ^ (1 + 1))
          (4 * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 1 / (1 / 8 : ℝ)) *
        Real.log (((1 : ℕ) : ℝ) / Real.exp (-1 / 32)) ≤ ((1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_one] using hN C
  obtain ⟨alg, halg⟩ := hC (n := 1) (N := 1) (d := 1) le_rfl le_rfl le_rfl hε0 hδ0 hδ1 hN'
  obtain ⟨f, hf_deg, hf_bdd, -, hnot⟩ := hfail alg
  exact hnot (halg f hf_deg hf_bdd)

/-! ### Section 2: Degree-One Counterexample ($d = 1, n \ge 2$) for All $C \in \mathbb{R}$ -/

private lemma log_two_le_319_div_420 : Real.log 2 ≤ 319 / 420 := by
  have hprod : (2 : ℝ) = (8 / 7 : ℝ) * (7 / 6 : ℝ) * (6 / 5 : ℝ) * (5 / 4 : ℝ) := by norm_num
  have h1 : Real.log (8 / 7 : ℝ) ≤ 8 / 7 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h2 : Real.log (7 / 6 : ℝ) ≤ 7 / 6 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h3 : Real.log (6 / 5 : ℝ) ≤ 6 / 5 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h4 : Real.log (5 / 4 : ℝ) ≤ 5 / 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have hlog : Real.log 2 =
      Real.log (8 / 7 : ℝ) + Real.log (7 / 6 : ℝ) +
        Real.log (6 / 5 : ℝ) + Real.log (5 / 4 : ℝ) := by
    conv_lhs => rw [hprod]
    rw [Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  linarith

private lemma cubeExpect_sum_singleton_walshChar_sq {m : ℕ} (I : Finset (Fin m)) :
    BooleanFunction.cubeExpect
        (fun x : Fin m → Bool ↦ (∑ i ∈ I, BooleanFunction.walshChar {i} x) ^ 2) =
      (I.card : ℝ) := by
  have hexpand :
      (fun x : Fin m → Bool ↦ (∑ i ∈ I, BooleanFunction.walshChar {i} x) ^ 2) =
        fun x ↦ ∑ i ∈ I, ∑ j ∈ I,
          BooleanFunction.walshChar {i} x * BooleanFunction.walshChar {j} x := by
    ext x
    rw [sq, Finset.sum_mul_sum]
  rw [hexpand, BooleanFunction.cubeExpect_sum]
  have hinner (i : Fin m) (hi : i ∈ I) :
      BooleanFunction.cubeExpect
          (fun x : Fin m → Bool ↦
            ∑ j ∈ I, BooleanFunction.walshChar {i} x * BooleanFunction.walshChar {j} x) = 1 := by
    rw [BooleanFunction.cubeExpect_sum]
    have hterm (j : Fin m) :
        BooleanFunction.cubeExpect
            (fun x : Fin m → Bool ↦
              BooleanFunction.walshChar {i} x * BooleanFunction.walshChar {j} x) =
          if i = j then 1 else 0 := by
      have hf := BooleanFunction.fourierCoeff_walshChar ({i} : Finset (Fin m)) {j}
      rw [BooleanFunction.fourierCoeff_def, BooleanFunction.cubeInner_def] at hf
      simpa only [Finset.singleton_inj] using hf
    simp_rw [hterm]
    simp [hi]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma nine_le_sum_cubeExpect_sub_walshChar_sq {m : ℕ} (h : (Fin m → Bool) → ℝ)
    {I : Finset (Fin m)} (hI : I.card = 10) :
    (9 : ℝ) ≤
      ∑ i ∈ I, BooleanFunction.cubeExpect
        (fun x : Fin m → Bool ↦ (h x - BooleanFunction.walshChar {i} x) ^ 2) := by
  have hI_cast : (I.card : ℝ) = 10 := by exact_mod_cast hI
  have hpt (x : Fin m → Bool) :
      (10 : ℝ) - (1 / 10 : ℝ) * (∑ i ∈ I, BooleanFunction.walshChar {i} x) ^ 2 ≤
        ∑ i ∈ I, (h x - BooleanFunction.walshChar {i} x) ^ 2 := by
    have hsum_eq :
        ∑ i ∈ I, (h x - BooleanFunction.walshChar {i} x) ^ 2 =
          (I.card : ℝ) * h x ^ 2 - 2 * h x * (∑ i ∈ I, BooleanFunction.walshChar {i} x) +
            (I.card : ℝ) := by
      have hterm (i : Fin m) :
          (h x - BooleanFunction.walshChar {i} x) ^ 2 =
            h x ^ 2 - 2 * h x * BooleanFunction.walshChar {i} x + 1 := by
        have hsq := BooleanFunction.walshChar_sq ({i} : Finset (Fin m)) x
        linear_combination hsq
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_eq, hI_cast]
    have hnonneg : 0 ≤ (10 * h x - ∑ i ∈ I, BooleanFunction.walshChar {i} x) ^ 2 := sq_nonneg _
    linarith
  have hmono := BooleanFunction.cubeExpect_mono hpt
  rw [BooleanFunction.cubeExpect_sub, BooleanFunction.cubeExpect_const,
    BooleanFunction.cubeExpect_smul, cubeExpect_sum_singleton_walshChar_sq, hI_cast,
    BooleanFunction.cubeExpect_sum] at hmono
  linarith

private lemma card_le_nine_of_forall_cubeExpect_lt {m : ℕ} (h : (Fin m → Bool) → ℝ)
    {S : Finset (Fin m)}
    (hS : ∀ i ∈ S, BooleanFunction.cubeExpect
      (fun x : Fin m → Bool ↦ (h x - BooleanFunction.walshChar {i} x) ^ 2) < 9 / 10) :
    S.card ≤ 9 := by
  by_contra hgt
  obtain ⟨I, hIS, hIcard⟩ := Finset.exists_subset_card_eq (by omega : 10 ≤ S.card)
  have hInonempty : I.Nonempty := Finset.card_pos.mp (by omega)
  have hlt :
      ∑ i ∈ I, BooleanFunction.cubeExpect
          (fun x : Fin m → Bool ↦ (h x - BooleanFunction.walshChar {i} x) ^ 2) <
        ∑ _i ∈ I, (9 / 10 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hInonempty fun i hi ↦ hS i (hIS hi)
  rw [Finset.sum_const, hIcard, nsmul_eq_mul] at hlt
  linarith [nine_le_sum_cubeExpect_sub_walshChar_sq h hIcard]

private lemma card_goodDictators_le {m N : ℕ}
    (alg : (Fin N → (Fin m → Bool) × ℝ) → (Fin m → Bool) → ℝ) (X : SampleCube m N) :
    (Finset.univ.filter (fun i : Fin m ↦
      BooleanFunction.cubeExpect
        (fun x ↦ (alg (querySample (BooleanFunction.walshChar {i}) X) x -
          BooleanFunction.walshChar {i} x) ^ 2) < 9 / 10)).card ≤ 9 * 2 ^ N := by
  classical
  set G : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦
    BooleanFunction.cubeExpect
      (fun x ↦ (alg (querySample (BooleanFunction.walshChar {i}) X) x -
        BooleanFunction.walshChar {i} x) ^ 2) < 9 / 10)
  let τ : Fin m → (Fin N → Bool) := fun i k ↦ X k i
  have hfiber (v : Fin N → Bool) : (G.filter (fun i ↦ τ i = v)).card ≤ 9 := by
    let qv : Fin N → (Fin m → Bool) × ℝ :=
      fun k ↦ (X k, CommunicationComplexity.boolSign (v k))
    refine card_le_nine_of_forall_cubeExpect_lt (alg qv) fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi
    rcases hi with ⟨hiG, hτ⟩
    rw [Finset.mem_filter] at hiG
    have hq : querySample (BooleanFunction.walshChar {i}) X = qv := by
      ext k : 1
      rw [querySample_apply, BooleanFunction.walshChar_singleton]
      have hvk : X k i = v k := congr_fun hτ k
      rw [hvk]
    simpa only [hq] using hiG.2
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := G) (t := (Finset.univ : Finset (Fin N → Bool)))
    (f := τ) (fun i _ ↦ Finset.mem_univ (τ i))
  calc G.card
      = ∑ v ∈ (Finset.univ : Finset (Fin N → Bool)), (G.filter (fun i ↦ τ i = v)).card := hsum
    _ ≤ ∑ _v ∈ (Finset.univ : Finset (Fin N → Bool)), 9 :=
        Finset.sum_le_sum fun v _ ↦ hfiber v
    _ = 9 * 2 ^ N := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, smul_eq_mul, mul_comm]

private lemma sum_measureReal_goodDictators_le {m N : ℕ}
    (alg : (Fin N → (Fin m → Bool) × ℝ) → (Fin m → Bool) → ℝ) :
    (∑ i : Fin m,
      (sampleMeasure m N).real
        {X : SampleCube m N |
          BooleanFunction.cubeExpect
            (fun x ↦ (alg (querySample (BooleanFunction.walshChar {i}) X) x -
              BooleanFunction.walshChar {i} x) ^ 2) < 9 / 10}) ≤
      9 * (2 : ℝ) ^ N := by
  classical
  let E : Fin m → Set (SampleCube m N) := fun i ↦
    {X : SampleCube m N |
      BooleanFunction.cubeExpect
        (fun x ↦ (alg (querySample (BooleanFunction.walshChar {i}) X) x -
          BooleanFunction.walshChar {i} x) ^ 2) < 9 / 10}
  have hmeas (i : Fin m) : MeasurableSet (E i) := MeasurableSet.of_discrete
  have heq (i : Fin m) :
      (sampleMeasure m N).real (E i) =
        ∫ X : SampleCube m N, (E i).indicator (1 : SampleCube m N → ℝ) X ∂(sampleMeasure m N) :=
    (integral_indicator_one (hmeas i)).symm
  change (∑ i : Fin m, (sampleMeasure m N).real (E i)) ≤ 9 * (2 : ℝ) ^ N
  simp_rw [heq]
  rw [← integral_finsetSum Finset.univ (fun i _ ↦ Integrable.of_finite)]
  have hpt (X : SampleCube m N) :
      (∑ i : Fin m, (E i).indicator (1 : SampleCube m N → ℝ) X) ≤ 9 * (2 : ℝ) ^ N := by
    have hind (i : Fin m) :
        (E i).indicator (1 : SampleCube m N → ℝ) X = if X ∈ E i then (1 : ℝ) else 0 := by
      rw [Set.indicator_apply, Pi.one_apply]
    simp_rw [hind]
    rw [Finset.sum_boole]
    exact_mod_cast card_goodDictators_le alg X
  calc ∫ X : SampleCube m N,
          (∑ i : Fin m, (E i).indicator (1 : SampleCube m N → ℝ) X) ∂(sampleMeasure m N)
      ≤ ∫ _X : SampleCube m N, (9 * (2 : ℝ) ^ N) ∂(sampleMeasure m N) :=
        integral_mono Integrable.of_finite Integrable.of_finite hpt
    _ = 9 * (2 : ℝ) ^ N := by
        rw [integral_const]; simp

/-- Genuine counterexample at $n = 2^{100} \ge 2$, $d = 1$, $N = 95$, $\varepsilon = 9/10 \in
(0, 1)$, and $\delta = 1/2 \in (0, 1)$: because $\log 1 = 0$ collapses
$\exp(C \cdot 1^{3/2} \sqrt{\log 1}) = 1$ independently of $C$, the combined
$\min$-sample-complexity bound does not exceed $N = 95$ for every real constant $C \in \mathbb{R}$,
yet for every deterministic $95$-query sample-map algorithm `alg` there exists a coordinate dictator
$f = w_{\{i\}}$ ($i \in \mathrm{Fin}\,2^{100}$) that is Boolean-valued, unit-bounded, and of
Walsh–Fourier degree at most $1$, on which `alg` fails to achieve squared $L_2$-error
$< \varepsilon$ with probability at least $1 - \delta$. -/
theorem exists_unitBounded_degOne_queryLearner_fails_min_exp_deg_one :
    let ε : ℝ := 9 / 10
    let δ : ℝ := 1 / 2
    2 ≤ (2 ^ 100 : ℕ) ∧ 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 2 ^ 100 ∧
      0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 ∧
      (∀ C : ℝ,
        min (Real.exp (C * (1 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log (1 : ℝ))) /
              ε ^ (1 + 1))
            (4 * (1 : ℝ) * ((2 ^ 100 : ℕ) : ℝ) ^ 1 / ε) *
          Real.log (((2 ^ 100 : ℕ) : ℝ) / δ) ≤ (95 : ℝ)) ∧
      ∀ alg : (Fin 95 → (Fin (2 ^ 100) → Bool) × ℝ) → (Fin (2 ^ 100) → Bool) → ℝ,
        ∃ i : Fin (2 ^ 100),
          let f : (Fin (2 ^ 100) → Bool) → ℝ := BooleanFunction.walshChar {i}
          BooleanFunction.HasFourierDegreeLE 1 f ∧
            BooleanFunction.IsBoolValued f ∧
            IsUnitBounded f ∧
            ¬ (1 - δ ≤ (sampleMeasure (2 ^ 100) 95).real
                {X : SampleCube (2 ^ 100) 95 |
                  BooleanFunction.cubeExpect
                    (fun x ↦ (alg (querySample f X) x - f x) ^ 2) < ε}) := by
  intro ε δ
  have hn2 : 2 ≤ (2 ^ 100 : ℕ) := by norm_num
  have hd1 : 1 ≤ (1 : ℕ) := le_rfl
  have hdn : (1 : ℕ) ≤ 2 ^ 100 := by norm_num
  have hε0 : 0 < ε := by dsimp [ε]; norm_num
  have hε1 : ε < 1 := by dsimp [ε]; norm_num
  have hδ0 : 0 < δ := by dsimp [δ]; norm_num
  have hδ1 : δ < 1 := by dsimp [δ]; norm_num
  refine ⟨hn2, hd1, hdn, hε0, hε1, hδ0, hδ1, fun C ↦ ?_, fun alg ↦ ?_⟩
  · have hmin_le :
        min (Real.exp (C * (1 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log (1 : ℝ))) /
              ε ^ (1 + 1))
            (4 * (1 : ℝ) * ((2 ^ 100 : ℕ) : ℝ) ^ 1 / ε) ≤ 100 / 81 := by
      refine (min_le_left _ _).trans ?_
      rw [exp_subexponential_factor_at_deg_one C]
      dsimp [ε]; norm_num
    have hlog_eq : Real.log (((2 ^ 100 : ℕ) : ℝ) / δ) = 101 * Real.log 2 := by
      change Real.log (((2 ^ 100 : ℕ) : ℝ) / (1 / 2 : ℝ)) = 101 * Real.log 2
      rw [Nat.cast_pow, Nat.cast_ofNat,
        show (2 : ℝ) ^ 100 / (1 / 2 : ℝ) = (2 : ℝ) ^ 101 by ring,
        Real.log_pow, Nat.cast_ofNat]
    have hlog_nonneg : 0 ≤ Real.log (((2 ^ 100 : ℕ) : ℝ) / δ) := by
      rw [hlog_eq]
      exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
    have hlog_le : Real.log (((2 ^ 100 : ℕ) : ℝ) / δ) ≤ 101 * (319 / 420) := by
      rw [hlog_eq]
      exact mul_le_mul_of_nonneg_left log_two_le_319_div_420 (by norm_num)
    calc min (Real.exp (C * (1 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log (1 : ℝ))) /
              ε ^ (1 + 1))
            (4 * (1 : ℝ) * ((2 ^ 100 : ℕ) : ℝ) ^ 1 / ε) *
            Real.log (((2 ^ 100 : ℕ) : ℝ) / δ)
        ≤ (100 / 81 : ℝ) * Real.log (((2 ^ 100 : ℕ) : ℝ) / δ) :=
          mul_le_mul_of_nonneg_right hmin_le hlog_nonneg
      _ ≤ (100 / 81 : ℝ) * (101 * (319 / 420)) :=
          mul_le_mul_of_nonneg_left hlog_le (by norm_num)
      _ ≤ 95 := by norm_num
  · have hnot_all :
        ¬ ∀ i : Fin (2 ^ 100),
            1 - δ ≤ (sampleMeasure (2 ^ 100) 95).real
              {X : SampleCube (2 ^ 100) 95 |
                BooleanFunction.cubeExpect
                  (fun x ↦ (alg (querySample (BooleanFunction.walshChar {i}) X) x -
                    BooleanFunction.walshChar {i} x) ^ 2) < ε} := by
      intro hall
      have hsum_ge :
          (∑ _i : Fin (2 ^ 100), (1 - δ)) ≤
            ∑ i : Fin (2 ^ 100),
              (sampleMeasure (2 ^ 100) 95).real
                {X : SampleCube (2 ^ 100) 95 |
                  BooleanFunction.cubeExpect
                    (fun x ↦ (alg (querySample (BooleanFunction.walshChar {i}) X) x -
                      BooleanFunction.walshChar {i} x) ^ 2) < ε} :=
        Finset.sum_le_sum fun i _ ↦ hall i
      have hsum_le :
          (∑ i : Fin (2 ^ 100),
            (sampleMeasure (2 ^ 100) 95).real
              {X : SampleCube (2 ^ 100) 95 |
                BooleanFunction.cubeExpect
                  (fun x ↦ (alg (querySample (BooleanFunction.walshChar {i}) X) x -
                    BooleanFunction.walshChar {i} x) ^ 2) < ε}) ≤
            9 * (2 : ℝ) ^ 95 :=
        sum_measureReal_goodDictators_le alg
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat] at hsum_ge
      dsimp [δ] at hsum_ge
      have hcontra : (2 : ℝ) ^ 100 * (1 - 1 / 2) ≤ 9 * (2 : ℝ) ^ 95 :=
        hsum_ge.trans hsum_le
      norm_num at hcontra
    obtain ⟨i, hi⟩ := not_forall.mp hnot_all
    refine ⟨i, BooleanFunction.hasFourierDegreeLE_walshChar (by simp),
      BooleanFunction.isBoolValued_iff.mpr (BooleanFunction.walshChar_eq_one_or_neg_one {i}),
      isUnitBounded_iff_abs_le_one.mpr fun x ↦ (BooleanFunction.abs_walshChar {i} x).le, hi⟩

/-- Replacing $2 \le d$ by $1 \le d$ in `exists_const_queryLearner_cubeExpect_lt_min_exp` (even
while retaining $n \ge 2$) is false: no real constant $C \in \mathbb{R}$ satisfies the universal
combined $\min$-sample-complexity learning bound with $\sqrt{\log d}$ across $1 \le d \le n$. -/
theorem not_exists_const_queryLearner_cubeExpect_lt_min_exp_deg_one :
    ¬ ∃ C : ℝ,
        ∀ {n N d : ℕ}, 2 ≤ n → 1 ≤ d → d ≤ n →
          ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ < 1 →
            min (Real.exp (C * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log (d : ℝ))) /
                  ε ^ (d + 1))
                (4 * (d : ℝ) * (n : ℝ) ^ d / ε) * Real.log ((n : ℝ) / δ) ≤ (N : ℝ) →
              ∃ alg : (Fin N → (Fin n → Bool) × ℝ) → (Fin n → Bool) → ℝ,
                ∀ f : (Fin n → Bool) → ℝ,
                  BooleanFunction.HasFourierDegreeLE d f → IsUnitBounded f →
                    1 - δ ≤ (sampleMeasure n N).real
                      {X : SampleCube n N |
                        BooleanFunction.cubeExpect
                          (fun x ↦ (alg (querySample f X) x - f x) ^ 2) < ε} := by
  rintro ⟨C, hC⟩
  obtain ⟨hn2, hd1, hdn, hε0, hε1, hδ0, hδ1, hN, hfail⟩ :=
    exists_unitBounded_degOne_queryLearner_fails_min_exp_deg_one
  have hN' :
      min (Real.exp (C * ((1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log ((1 : ℕ) : ℝ))) /
            (9 / 10 : ℝ) ^ (1 + 1))
          (4 * ((1 : ℕ) : ℝ) * ((2 ^ 100 : ℕ) : ℝ) ^ 1 / (9 / 10 : ℝ)) *
        Real.log (((2 ^ 100 : ℕ) : ℝ) / (1 / 2 : ℝ)) ≤ ((95 : ℕ) : ℝ) := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using hN C
  obtain ⟨alg, halg⟩ :=
    hC (n := 2 ^ 100) (N := 95) (d := 1) hn2 hd1 hdn hε0 hδ0 hδ1 hN'
  obtain ⟨i, hf_deg, -, hf_bdd, hnot⟩ := hfail alg
  exact hnot (halg (BooleanFunction.walshChar {i}) hf_deg hf_bdd)

/-! ### Section 3: Concrete Degree-Two Multiplexer Non-Vacuity Witness on $n = 3, d = 2$ -/

/-- The three-variable Boolean multiplexer (address) function on $\mathrm{Fin}\,3 \to \mathrm{Bool}$
selecting $\sigma(x_1)$ when $x_2 = \mathrm{true}$ and $\sigma(x_0)$ when
$x_2 = \mathrm{false}$. -/
def muxThree (x : Fin 3 → Bool) : ℝ :=
  if x 2 then CommunicationComplexity.boolSign (x 1) else CommunicationComplexity.boolSign (x 0)

lemma muxThree_def (x : Fin 3 → Bool) :
    muxThree x =
      if x 2 then CommunicationComplexity.boolSign (x 1)
      else CommunicationComplexity.boolSign (x 0) := rfl

/-- Exact Walsh–Fourier expansion of `muxThree`:
$\mathrm{muxThree}(x) = \frac{1}{2} w_{\{0\}}(x) + \frac{1}{2} w_{\{1\}}(x) +
\frac{1}{2} w_{\{0,2\}}(x) - \frac{1}{2} w_{\{1,2\}}(x)$. -/
theorem muxThree_eq_walsh (x : Fin 3 → Bool) :
    muxThree x =
      (1 / 2 : ℝ) * BooleanFunction.walshChar {0} x +
        (1 / 2 : ℝ) * BooleanFunction.walshChar {1} x +
        (1 / 2 : ℝ) * BooleanFunction.walshChar {0, 2} x -
        (1 / 2 : ℝ) * BooleanFunction.walshChar {1, 2} x := by
  have hw02 : BooleanFunction.walshChar ({0, 2} : Finset (Fin 3)) x =
      CommunicationComplexity.boolSign (x 0) * CommunicationComplexity.boolSign (x 2) := by
    rw [BooleanFunction.walshChar_insert (by decide), BooleanFunction.walshChar_singleton]
  have hw12 : BooleanFunction.walshChar ({1, 2} : Finset (Fin 3)) x =
      CommunicationComplexity.boolSign (x 1) * CommunicationComplexity.boolSign (x 2) := by
    rw [BooleanFunction.walshChar_insert (by decide), BooleanFunction.walshChar_singleton]
  rw [muxThree_def, BooleanFunction.walshChar_singleton, BooleanFunction.walshChar_singleton,
    hw02, hw12]
  cases x 2
  · simp; ring
  · simp; ring

/-- `muxThree` is $\{\pm 1\}$-valued on the Boolean cube $\mathrm{Fin}\,3 \to \mathrm{Bool}$. -/
theorem isBoolValued_muxThree : BooleanFunction.IsBoolValued muxThree := by
  rw [BooleanFunction.isBoolValued_iff]
  intro x
  rw [muxThree_def]
  split_ifs <;> exact CommunicationComplexity.boolSign_eq_one_or_neg_one _

/-- `muxThree` takes values in $[-1, 1]$. -/
theorem isUnitBounded_muxThree : IsUnitBounded muxThree := by
  rw [isUnitBounded_iff_abs_le_one]
  intro x
  rw [muxThree_def]
  split_ifs <;> simp

/-- `muxThree` has Walsh–Fourier degree at most $2$. -/
theorem hasFourierDegreeLE_two_muxThree : BooleanFunction.HasFourierDegreeLE 2 muxThree := by
  have hfun : muxThree = fun x : Fin 3 → Bool ↦
      ((1 / 2 : ℝ) * BooleanFunction.walshChar {0} x +
        (1 / 2 : ℝ) * BooleanFunction.walshChar {1} x +
        (1 / 2 : ℝ) * BooleanFunction.walshChar {0, 2} x) -
        (1 / 2 : ℝ) * BooleanFunction.walshChar {1, 2} x := by
    ext x
    exact muxThree_eq_walsh x
  rw [hfun]
  exact ((((BooleanFunction.hasFourierDegreeLE_walshChar (by decide)).smul _).add
    ((BooleanFunction.hasFourierDegreeLE_walshChar (by decide)).smul _)).add
    ((BooleanFunction.hasFourierDegreeLE_walshChar (by decide)).smul _)).sub
    ((BooleanFunction.hasFourierDegreeLE_walshChar (by decide)).smul _)

/-- The degree-$2$ Walsh–Fourier coefficient $\widehat{\mathrm{muxThree}}(\{0, 2\})$ is nonzero,
confirming that `muxThree` has genuine degree $2$ rather than degree at most $1$. -/
theorem fourierCoeff_muxThree_zero_two_ne_zero :
    BooleanFunction.fourierCoeff muxThree {0, 2} ≠ 0 := by
  have hfun : muxThree = fun x : Fin 3 → Bool ↦
      ((1 / 2 : ℝ) * BooleanFunction.walshChar {0} x +
        (1 / 2 : ℝ) * BooleanFunction.walshChar {1} x +
        (1 / 2 : ℝ) * BooleanFunction.walshChar {0, 2} x) -
        (1 / 2 : ℝ) * BooleanFunction.walshChar {1, 2} x := by
    ext x
    exact muxThree_eq_walsh x
  rw [hfun, BooleanFunction.fourierCoeff_sub, BooleanFunction.fourierCoeff_add,
    BooleanFunction.fourierCoeff_add, BooleanFunction.fourierCoeff_smul,
    BooleanFunction.fourierCoeff_smul, BooleanFunction.fourierCoeff_smul,
    BooleanFunction.fourierCoeff_smul, BooleanFunction.fourierCoeff_walshChar,
    BooleanFunction.fourierCoeff_walshChar, BooleanFunction.fourierCoeff_walshChar,
    BooleanFunction.fourierCoeff_walshChar]
  have h0 : ({0} : Finset (Fin 3)) ≠ {0, 2} := by decide
  have h1 : ({1} : Finset (Fin 3)) ≠ {0, 2} := by decide
  have h12 : ({1, 2} : Finset (Fin 3)) ≠ {0, 2} := by decide
  simp only [h0, h1, h12, ↓reduceIte]
  norm_num

/-- `muxThree` does not have Walsh–Fourier degree at most $1$. -/
theorem not_hasFourierDegreeLE_one_muxThree :
    ¬ BooleanFunction.HasFourierDegreeLE 1 muxThree := by
  intro hdeg
  exact fourierCoeff_muxThree_zero_two_ne_zero
    (hdeg ({0, 2} : Finset (Fin 3)) (by decide))

/-- Intended-domain joint non-vacuity witness for `exists_const_queryLearner_cubeExpect_lt_min_exp`
at $n = 3, d = 2, \varepsilon = 1/2, \delta = 1/2$, and $f = \mathrm{muxThree}$: exhibits a
positive constant $C > 0$, sample size $N \in \mathbb{N}$, and $N$-query learner `alg` jointly
satisfying all numerical, degree, and unit-boundedness hypotheses together with the probabilistic
$L_2$-learning conclusion on the genuinely degree-$2$ Boolean function `muxThree`. -/
theorem nonvacuous_exists_const_queryLearner_muxThree :
    let ε : ℝ := 1 / 2
    let δ : ℝ := 1 / 2
    ∃ C : ℝ, ∃ N : ℕ, ∃ alg : (Fin N → (Fin 3 → Bool) × ℝ) → (Fin 3 → Bool) → ℝ,
      0 < C ∧
      2 ≤ (3 : ℕ) ∧ 2 ≤ (2 : ℕ) ∧ (2 : ℕ) ≤ 3 ∧
      0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 ∧
      min (Real.exp (C * (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log (2 : ℝ))) /
            ε ^ (2 + 1))
          (4 * (2 : ℝ) * (3 : ℝ) ^ 2 / ε) * Real.log ((3 : ℝ) / δ) ≤ (N : ℝ) ∧
      BooleanFunction.IsBoolValued muxThree ∧
      BooleanFunction.HasFourierDegreeLE 2 muxThree ∧
      ¬ BooleanFunction.HasFourierDegreeLE 1 muxThree ∧
      IsUnitBounded muxThree ∧
      1 - δ ≤ (sampleMeasure 3 N).real
        {X : SampleCube 3 N |
          BooleanFunction.cubeExpect
            (fun x ↦ (alg (querySample muxThree X) x - muxThree x) ^ 2) < ε} := by
  intro ε δ
  obtain ⟨C, hC_pos, hlearn⟩ := exists_const_queryLearner_cubeExpect_lt_min_exp
  let B : ℝ :=
    min (Real.exp (C * (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log (2 : ℝ))) /
          ε ^ (2 + 1))
        (4 * (2 : ℝ) * (3 : ℝ) ^ 2 / ε) * Real.log ((3 : ℝ) / δ)
  let N : ℕ := ⌈B⌉₊
  have hN : B ≤ (N : ℝ) := Nat.le_ceil B
  have hN' :
      min (Real.exp (C * ((2 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log ((2 : ℕ) : ℝ))) /
            ε ^ (2 + 1))
          (4 * ((2 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) ^ 2 / ε) * Real.log (((3 : ℕ) : ℝ) / δ) ≤
        (N : ℝ) := by
    simpa only [Nat.cast_ofNat] using hN
  obtain ⟨alg, halg⟩ := hlearn (n := 3) (N := N) (d := 2)
    (by decide) (by decide) (by decide)
    (by dsimp [ε]; norm_num) (by dsimp [δ]; norm_num) (by dsimp [δ]; norm_num) hN'
  refine ⟨C, N, alg, hC_pos, by decide, by decide, by decide,
    by dsimp [ε]; norm_num, by dsimp [ε]; norm_num,
    by dsimp [δ]; norm_num, by dsimp [δ]; norm_num, hN,
    isBoolValued_muxThree, hasFourierDegreeLE_two_muxThree,
    not_hasFourierDegreeLE_one_muxThree, isUnitBounded_muxThree,
    halg muxThree hasFourierDegreeLE_two_muxThree isUnitBounded_muxThree⟩

end Papers.arxiv_2109_10162

end
