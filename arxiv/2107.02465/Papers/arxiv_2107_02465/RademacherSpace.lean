module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingshang Hu, Xiaojuan Li, Xinpeng Li, "A
   note on the convergence rate of Peng's law of large numbers under sublinear expectations",
   arXiv:2107.02465, https://arxiv.org/abs/2107.02465. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02465.UpperVarianceRate
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Reference Rademacher Product Space on `ℕ → Bool`

This module constructs the fair Rademacher product probability space `(ℕ → Bool, fairProd)` and
finite-cylinder sum calculus used to build the Knightian witness and Remark 3.1 counterexample
in `Papers.«arxiv-2107.02465».KnightianWitness` and `Papers.«arxiv-2107.02465».Counterexample`.

## Main declarations

* `Papers.«arxiv-2107.02465».fairProd`: infinite product probability measure of fair Bernoulli
  measures on `ℕ → Bool`.
* `Papers.«arxiv-2107.02465».boolBit`, `Papers.«arxiv-2107.02465».rad`: `±1` Rademacher coordinate
  functions on `ℕ → Bool`.
* `Papers.«arxiv-2107.02465».restrictFin`, `Papers.«arxiv-2107.02465».fairFinSum`: finite-horizon
  coordinate restriction and exact expectation sum over `{true, false}^k`.
* `Papers.«arxiv-2107.02465».fairProd_limsup_eq_zero`: Borel–Cantelli null-set lemma for
  exponentially decaying events under `fairProd`.

## Source correspondence

* Section 3 (Corollary 3.1, Remark 3.1): reference product probability space used to instantiate
  the joint non-vacuity witness and Remark 3.1 counterexample.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2107_02465

open scoped Papers.arxiv_2107_02465

/-- Fair Bernoulli probability measure on `Bool`. -/
def fairCoin : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma fairCoin_singleton (b : Bool) : fairCoin ({b} : Set Bool) = (1 / 2 : ℝ≥0∞) := by
  cases b <;> simp [fairCoin]

scoped instance instIsProbabilityMeasureFairCoin : IsProbabilityMeasure fairCoin where
  measure_univ := by
    simp only [fairCoin, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1

/-- Infinite product probability measure of fair Bernoulli coin flips on `ℕ → Bool`. -/
def fairProd : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ fairCoin)

scoped instance instIsProbabilityMeasureFairProd : IsProbabilityMeasure fairProd := by
  dsimp [fairProd]
  infer_instance

/-- Rademacher sign map `Bool → ℝ` sending `true ↦ 1` and `false ↦ -1`. -/
@[expose] def boolBit (b : Bool) : ℝ := if b then 1 else -1

/-- `boolBit true = 1`. -/
@[simp] theorem boolBit_true : boolBit true = 1 := rfl

/-- `boolBit false = -1`. -/
@[simp] theorem boolBit_false : boolBit false = -1 := rfl

/-- `(boolBit b) ^ 2 = 1`. -/
theorem boolBit_sq (b : Bool) : (boolBit b) ^ 2 = 1 := by
  cases b <;> norm_num [boolBit]

/-- `|boolBit b| = 1`. -/
theorem abs_boolBit (b : Bool) : |boolBit b| = 1 := by
  cases b <;> norm_num [boolBit]

/-- `i`-th Rademacher coordinate random variable on `ℕ → Bool`. -/
@[expose] def rad (i : ℕ) (ω : ℕ → Bool) : ℝ := boolBit (ω i)

/-- Pointwise evaluation of `rad`. -/
@[simp] theorem rad_apply (i : ℕ) (ω : ℕ → Bool) : rad i ω = boolBit (ω i) := rfl

/-- `rad i` is measurable on `ℕ → Bool`. -/
theorem measurable_rad (i : ℕ) : Measurable (rad i) := by
  have : rad i = (fun b : Bool ↦ boolBit b) ∘ (fun ω : ℕ → Bool ↦ ω i) := rfl
  rw [this]
  exact Measurable.comp (measurable_of_countable _) (measurable_pi_apply i)

/-- `(rad i ω) ^ 2 = 1`. -/
theorem rad_sq (i : ℕ) (ω : ℕ → Bool) : (rad i ω) ^ 2 = 1 :=
  boolBit_sq (ω i)

/-- Restriction of `ω : ℕ → Bool` to its first `k` coordinates. -/
@[expose] def restrictFin (k : ℕ) (ω : ℕ → Bool) : Fin k → Bool :=
  fun i ↦ ω i.1

/-- Pointwise evaluation of `restrictFin`. -/
@[simp] theorem restrictFin_apply (k : ℕ) (ω : ℕ → Bool) (i : Fin k) :
    restrictFin k ω i = ω i.1 := rfl

/-- `restrictFin k` is measurable. -/
theorem measurable_restrictFin (k : ℕ) : Measurable (restrictFin k) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1

private def cylSet (k : ℕ) (x : Fin k → Bool) : Set (ℕ → Bool) :=
  Set.pi (Finset.range k : Set ℕ) fun i ↦
    {if h : i < k then x ⟨i, h⟩ else true}

private lemma measurableSet_cylSet (k : ℕ) (x : Fin k → Bool) : MeasurableSet (cylSet k x) :=
  MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ measurableSet_singleton _

private lemma mem_cylSet_iff (k : ℕ) (x : Fin k → Bool) (ω : ℕ → Bool) :
    ω ∈ cylSet k x ↔ restrictFin k ω = x := by
  simp only [cylSet, Set.mem_pi, Finset.mem_coe, Finset.mem_range, Set.mem_singleton_iff]
  constructor
  · intro h
    ext i
    simpa [restrictFin, i.2] using h i.1 i.2
  · intro h i hi
    subst h
    simp [restrictFin, hi]

private lemma fairProd_cylSet (k : ℕ) (x : Fin k → Bool) :
    fairProd (cylSet k x) = ((1 / 2 : ℝ≥0∞)) ^ k := by
  rw [fairProd, cylSet, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _]
  simp only [fairCoin_singleton, Finset.prod_const, Finset.card_range]

private lemma fairProd_real_cylSet (k : ℕ) (x : Fin k → Bool) :
    fairProd.real (cylSet k x) = (1 / 2 : ℝ) ^ k := by
  rw [Measure.real_def, fairProd_cylSet, ENNReal.toReal_pow]
  norm_num

private lemma integral_restrictFin_eq_sum (k : ℕ) (H : (Fin k → Bool) → ℝ) :
    ∫ ω, H (restrictFin k ω) ∂fairProd =
      ∑ x : Fin k → Bool, (1 / 2 : ℝ) ^ k * H x := by
  have hexp : (fun ω : ℕ → Bool ↦ H (restrictFin k ω)) =
      fun ω ↦ ∑ x : Fin k → Bool, (cylSet k x).indicator (fun _ ↦ H x) ω := by
    ext ω
    have hmem : ω ∈ cylSet k (restrictFin k ω) := (mem_cylSet_iff k (restrictFin k ω) ω).mpr rfl
    rw [Finset.sum_eq_single (restrictFin k ω)]
    · simp [hmem]
    · intro x _ hx
      have hn : ω ∉ cylSet k x := fun h ↦ hx ((mem_cylSet_iff k x ω).mp h).symm
      simp [hn]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hint : ∀ x ∈ (Finset.univ : Finset (Fin k → Bool)),
      Integrable (fun ω ↦ (cylSet k x).indicator (fun _ ↦ H x) ω) fairProd := fun x _ ↦
    (integrable_const (H x)).indicator (measurableSet_cylSet k x)
  rw [hexp, integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_indicator_const _ (measurableSet_cylSet k x), smul_eq_mul, fairProd_real_cylSet]

/-- Fair coin-flip expectation of a `k`-coordinate function `H : (Fin k → Bool) → ℝ`. -/
@[expose] def fairFinSum : (k : ℕ) → ((Fin k → Bool) → ℝ) → ℝ
  | 0, H => H Fin.elim0
  | k + 1, H => (1 / 2 : ℝ) * fairFinSum k (fun x ↦ H (Fin.snoc x true)) +
      (1 / 2 : ℝ) * fairFinSum k (fun x ↦ H (Fin.snoc x false))

/-- Base equation `fairFinSum 0 H = H Fin.elim0`. -/
@[simp] theorem fairFinSum_zero (H : (Fin 0 → Bool) → ℝ) :
    fairFinSum 0 H = H Fin.elim0 := rfl

/-- Recursive equation for `fairFinSum (k + 1) H`. -/
theorem fairFinSum_succ (k : ℕ) (H : (Fin (k + 1) → Bool) → ℝ) :
    fairFinSum (k + 1) H = (1 / 2 : ℝ) * fairFinSum k (fun x ↦ H (Fin.snoc x true)) +
      (1 / 2 : ℝ) * fairFinSum k (fun x ↦ H (Fin.snoc x false)) := rfl

/-- Closed-form sum representation `fairFinSum k H = ∑ x, (1 / 2)^k * H x`. -/
theorem fairFinSum_eq_sum (k : ℕ) (H : (Fin k → Bool) → ℝ) :
    fairFinSum k H = ∑ x : Fin k → Bool, (1 / 2 : ℝ) ^ k * H x := by
  induction k with
  | zero =>
    rw [fairFinSum_zero]
    simp only [pow_zero, one_mul, Finset.univ_unique, Finset.sum_singleton]
    rfl
  | succ k ih =>
    rw [fairFinSum_succ, ih, ih]
    have heq : (∑ x : Fin (k + 1) → Bool, (1 / 2 : ℝ) ^ (k + 1) * H x) =
        ∑ p : Bool × (Fin k → Bool), (1 / 2 : ℝ) ^ (k + 1) * H (Fin.snoc p.2 p.1) :=
      (Fintype.sum_equiv (Fin.snocEquiv fun _ : Fin (k + 1) ↦ Bool)
        (fun p : Bool × (Fin k → Bool) ↦ (1 / 2 : ℝ) ^ (k + 1) * H (Fin.snoc p.2 p.1))
        (fun x : Fin (k + 1) → Bool ↦ (1 / 2 : ℝ) ^ (k + 1) * H x)
        fun _ ↦ rfl).symm
    rw [heq, ← Finset.univ_product_univ, Finset.sum_product]
    rw [Fintype.sum_bool (fun b ↦ ∑ x : Fin k → Bool, (1 / 2 : ℝ) ^ (k + 1) * H (Fin.snoc x b))]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr (rfl : (Finset.univ : Finset (Fin k → Bool)) = Finset.univ)
      fun x _ ↦ ?_
    ring

/-- Integral of `H ∘ restrictFin k` under `fairProd` equals `fairFinSum k H`. -/
theorem integral_restrictFin_eq_fairFinSum (k : ℕ) (H : (Fin k → Bool) → ℝ) :
    ∫ ω, H (restrictFin k ω) ∂fairProd = fairFinSum k H := by
  rw [integral_restrictFin_eq_sum, fairFinSum_eq_sum]

/-- `fairFinSum k` preserves constants. -/
theorem fairFinSum_const (k : ℕ) (c : ℝ) : fairFinSum k (fun _ ↦ c) = c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [fairFinSum, ih]
    ring

/-- Monotonicity of `fairFinSum k`. -/
theorem fairFinSum_mono (k : ℕ) {H₁ H₂ : (Fin k → Bool) → ℝ}
    (hH : ∀ x, H₁ x ≤ H₂ x) : fairFinSum k H₁ ≤ fairFinSum k H₂ := by
  induction k with
  | zero => exact hH Fin.elim0
  | succ k ih =>
    simp only [fairFinSum]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih fun x ↦ hH _) (by norm_num))
      (mul_le_mul_of_nonneg_left (ih fun x ↦ hH _) (by norm_num))

/-- Additivity of `fairFinSum k`. -/
theorem fairFinSum_add (k : ℕ) (H₁ H₂ : (Fin k → Bool) → ℝ) :
    fairFinSum k (fun x ↦ H₁ x + H₂ x) = fairFinSum k H₁ + fairFinSum k H₂ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [fairFinSum, ih]
    ring

/-- Scalar multiplication law for `fairFinSum k`. -/
theorem fairFinSum_mul_const (k : ℕ) (c : ℝ) (H : (Fin k → Bool) → ℝ) :
    fairFinSum k (fun x ↦ c * H x) = c * fairFinSum k H := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [fairFinSum, ih]
    ring

/-- Expectation of a single Rademacher coordinate under `fairFinSum k` is zero. -/
theorem fairFinSum_zero_coord (k : ℕ) (j : Fin k) :
    fairFinSum k (fun x ↦ boolBit (x j)) = 0 := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    simp only [fairFinSum]
    rcases Fin.lastCases
        (motive := fun m : Fin (k + 1) ↦ m = Fin.last k ∨ ∃ i : Fin k, m = i.castSucc)
        (Or.inl rfl) (fun i ↦ Or.inr ⟨i, rfl⟩) j with rfl | ⟨i, rfl⟩
    · simp only [Fin.snoc_last]
      have hconst1 : (fun _ : Fin k → Bool ↦ boolBit true) = fun _ ↦ (1 : ℝ) := rfl
      have hconst0 : (fun _ : Fin k → Bool ↦ boolBit false) = fun _ ↦ (-1 : ℝ) := rfl
      rw [hconst1, hconst0, fairFinSum_const, fairFinSum_const]
      norm_num
    · have h1 : (fun x : Fin k → Bool ↦ boolBit (Fin.snoc (α := fun _ ↦ Bool) x true i.castSucc)) =
          fun x ↦ boolBit (x i) := by
        ext x; rw [Fin.snoc_castSucc]
      have h2 : (fun x : Fin k → Bool ↦ boolBit (Fin.snoc (α := fun _ ↦ Bool) x false i.castSucc)) =
          fun x ↦ boolBit (x i) := by
        ext x; rw [Fin.snoc_castSucc]
      rw [h1, h2, ih i]
      ring

/-- Distinct Rademacher coordinates are uncorrelated under `fairFinSum k`. -/
theorem fairFinSum_mul_coords (k : ℕ) {i j : Fin k} (hij : i ≠ j) :
    fairFinSum k (fun x ↦ boolBit (x i) * boolBit (x j)) = 0 := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    simp only [fairFinSum]
    rcases Fin.lastCases
        (motive := fun m : Fin (k + 1) ↦ m = Fin.last k ∨ ∃ i' : Fin k, m = i'.castSucc)
        (Or.inl rfl) (fun i' ↦ Or.inr ⟨i', rfl⟩) i with rfl | ⟨i', rfl⟩
    · obtain ⟨j', rfl⟩ : ∃ j' : Fin k, j = j'.castSucc := by
        rcases Fin.lastCases
            (motive := fun m : Fin (k + 1) ↦ m = Fin.last k ∨ ∃ j' : Fin k, m = j'.castSucc)
            (Or.inl rfl) (fun j' ↦ Or.inr ⟨j', rfl⟩) j with h | ⟨j', hj⟩
        · exact absurd h.symm hij
        · exact ⟨j', hj⟩
      have h1 : (fun x : Fin k → Bool ↦
          boolBit (Fin.snoc (α := fun _ ↦ Bool) x true (Fin.last k)) *
          boolBit (Fin.snoc (α := fun _ ↦ Bool) x true j'.castSucc)) =
          fun x ↦ boolBit (x j') := by
        ext x
        rw [Fin.snoc_last, Fin.snoc_castSucc]
        cases x j' <;> norm_num [boolBit]
      have h2 : (fun x : Fin k → Bool ↦
          boolBit (Fin.snoc (α := fun _ ↦ Bool) x false (Fin.last k)) *
          boolBit (Fin.snoc (α := fun _ ↦ Bool) x false j'.castSucc)) =
          fun x ↦ -boolBit (x j') := by
        ext x
        rw [Fin.snoc_last, Fin.snoc_castSucc]
        cases x j' <;> norm_num [boolBit]
      rw [h1, h2, fairFinSum_zero_coord]
      have hneg : (fun x : Fin k → Bool ↦ -boolBit (x j')) =
          fun x ↦ (-1 : ℝ) * boolBit (x j') := by ext x; ring
      rw [hneg, fairFinSum_mul_const, fairFinSum_zero_coord]
      ring
    · rcases Fin.lastCases
          (motive := fun m : Fin (k + 1) ↦ m = Fin.last k ∨ ∃ j' : Fin k, m = j'.castSucc)
          (Or.inl rfl) (fun j' ↦ Or.inr ⟨j', rfl⟩) j with rfl | ⟨j', rfl⟩
      · have h1 : (fun x : Fin k → Bool ↦
            boolBit (Fin.snoc (α := fun _ ↦ Bool) x true i'.castSucc) *
            boolBit (Fin.snoc (α := fun _ ↦ Bool) x true (Fin.last k))) =
            fun x ↦ boolBit (x i') := by
          ext x
          rw [Fin.snoc_castSucc, Fin.snoc_last]
          cases x i' <;> norm_num [boolBit]
        have h2 : (fun x : Fin k → Bool ↦
            boolBit (Fin.snoc (α := fun _ ↦ Bool) x false i'.castSucc) *
            boolBit (Fin.snoc (α := fun _ ↦ Bool) x false (Fin.last k))) =
            fun x ↦ -boolBit (x i') := by
          ext x
          rw [Fin.snoc_castSucc, Fin.snoc_last]
          cases x i' <;> norm_num [boolBit]
        rw [h1, h2, fairFinSum_zero_coord]
        have hneg : (fun x : Fin k → Bool ↦ -boolBit (x i')) =
            fun x ↦ (-1 : ℝ) * boolBit (x i') := by ext x; ring
        rw [hneg, fairFinSum_mul_const, fairFinSum_zero_coord]
        ring
      · have hij' : i' ≠ j' := fun h ↦ hij (by rw [h])
        have h1 : (fun x : Fin k → Bool ↦
            boolBit (Fin.snoc (α := fun _ ↦ Bool) x true i'.castSucc) *
            boolBit (Fin.snoc (α := fun _ ↦ Bool) x true j'.castSucc)) =
            fun x ↦ boolBit (x i') * boolBit (x j') := by
          ext x
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        have h2 : (fun x : Fin k → Bool ↦
            boolBit (Fin.snoc (α := fun _ ↦ Bool) x false i'.castSucc) *
            boolBit (Fin.snoc (α := fun _ ↦ Bool) x false j'.castSucc)) =
            fun x ↦ boolBit (x i') * boolBit (x j') := by
          ext x
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        rw [h1, h2, ih hij']
        ring

/-- Mean square of the empirical Rademacher average under `fairFinSum n` is `1 / n`. -/
theorem fairFinSum_avg_sq {n : ℕ} (hn : 1 ≤ n) :
    fairFinSum n (fun x ↦ ((∑ i : Fin n, boolBit (x i)) / (n : ℝ)) ^ 2) =
      1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hexp : (fun x : Fin n → Bool ↦ ((∑ i : Fin n, boolBit (x i)) / (n : ℝ)) ^ 2) =
      fun x ↦ (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n,
        (boolBit (x i) * boolBit (x j)) := by
    ext x
    rw [div_pow, div_eq_inv_mul, ← one_div]
    congr 1
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Finset.mul_sum _ _ _
  rw [hexp, fairFinSum_mul_const]
  have hsum : ∀ s : Finset (Fin n),
      fairFinSum n (fun x ↦ ∑ i ∈ s, ∑ j : Fin n, boolBit (x i) * boolBit (x j)) =
        (s.card : ℝ) := by
    intro s
    induction s using Finset.induction with
    | empty => simp [fairFinSum_const]
    | insert a s ha ih =>
      have hpt : (fun x : Fin n → Bool ↦
          ∑ i ∈ insert a s, ∑ j : Fin n, boolBit (x i) * boolBit (x j)) =
          fun x ↦ (∑ j : Fin n, boolBit (x a) * boolBit (x j)) +
            ∑ i ∈ s, ∑ j : Fin n, boolBit (x i) * boolBit (x j) := by
        ext x; rw [Finset.sum_insert ha]
      rw [hpt, fairFinSum_add, ih, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      have hrow : fairFinSum n (fun x ↦ ∑ j : Fin n, boolBit (x a) * boolBit (x j)) = 1 := by
        have hdecomp : ∀ x : Fin n → Bool,
            ∑ j : Fin n, boolBit (x a) * boolBit (x j) =
              1 + ∑ j ∈ Finset.univ.erase a, boolBit (x a) * boolBit (x j) := fun x ↦ by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), ← sq, boolBit_sq]
        simp_rw [hdecomp]
        rw [fairFinSum_add, fairFinSum_const]
        have hzeros : ∀ t : Finset (Fin n), (∀ j ∈ t, a ≠ j) →
            fairFinSum n (fun x ↦ ∑ j ∈ t, boolBit (x a) * boolBit (x j)) = 0 := by
          intro t ht
          induction t using Finset.induction with
          | empty => simp [fairFinSum_const]
          | insert b t hb iht =>
            have hpt' : (fun x : Fin n → Bool ↦
                ∑ j ∈ insert b t, boolBit (x a) * boolBit (x j)) =
                fun x ↦ boolBit (x a) * boolBit (x b) +
                  ∑ j ∈ t, boolBit (x a) * boolBit (x j) := by
              ext x; rw [Finset.sum_insert hb]
            rw [hpt', fairFinSum_add,
              fairFinSum_mul_coords n (ht b (Finset.mem_insert_self b t)),
              iht fun j hj ↦ ht j (Finset.mem_insert_of_mem hj), zero_add]
        rw [hzeros _ fun j hj ↦ (Finset.ne_of_mem_erase hj).symm, add_zero]
      rw [hrow, add_comm]
  rw [hsum Finset.univ, Finset.card_fin]
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  field_simp

/-- Marginalization identity for `fairFinSum (k + 1)` over the last coordinate. -/
theorem fairFinSum_snoc_marginal (k : ℕ) (H : (Fin (k + 1) → Bool) → ℝ) :
    fairFinSum k (fun x : Fin k → Bool ↦
      fairFinSum 1 (fun b : Fin 1 → Bool ↦ H (Fin.snoc x (b 0)))) =
    fairFinSum (k + 1) H := by
  have h1 : ∀ x : Fin k → Bool,
      fairFinSum 1 (fun b : Fin 1 → Bool ↦ H (Fin.snoc x (b 0))) =
        (1 / 2 : ℝ) * H (Fin.snoc x true) + (1 / 2 : ℝ) * H (Fin.snoc x false) := fun x ↦ by
    simp only [fairFinSum]
    have ht : (Fin.snoc Fin.elim0 true : Fin 1 → Bool) 0 = true := rfl
    have hf : (Fin.snoc Fin.elim0 false : Fin 1 → Bool) 0 = false := rfl
    rw [ht, hf]
  simp_rw [h1, fairFinSum_eq_sum]
  have heq : (∑ x : Fin (k + 1) → Bool, (1 / 2 : ℝ) ^ (k + 1) * H x) =
      ∑ p : Bool × (Fin k → Bool), (1 / 2 : ℝ) ^ (k + 1) * H (Fin.snoc p.2 p.1) :=
    (Fintype.sum_equiv (Fin.snocEquiv fun _ : Fin (k + 1) ↦ Bool)
      (fun p : Bool × (Fin k → Bool) ↦ (1 / 2 : ℝ) ^ (k + 1) * H (Fin.snoc p.2 p.1))
      (fun x : Fin (k + 1) → Bool ↦ (1 / 2 : ℝ) ^ (k + 1) * H x)
      fun _ ↦ rfl).symm
  rw [heq, ← Finset.univ_product_univ, Finset.sum_product, Fintype.sum_bool,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- First Borel–Cantelli lemma for events with `fairProd (E j) ≤ (1 / 2) ^ j`. -/
theorem fairProd_limsup_eq_zero {E : ℕ → Set (ℕ → Bool)}
    (hE : ∀ j, fairProd (E j) ≤ (1 / 2 : ℝ≥0∞) ^ j) :
    fairProd (⋂ m : ℕ, ⋃ j ≥ m, E j) = 0 := by
  rw [← nonpos_iff_eq_zero]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := (ENNReal.tendsto_nhds_zero.mp
    (by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (1 / 2 : ℝ≥0∞) < 1))
        (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ⊤)))
    ε hε).exists_forall_of_atTop
  have hm' := hm m le_rfl
  refine le_trans (measure_mono (iInter_subset _ m)) ?_
  have hunion : fairProd (⋃ j ≥ m, E j) ≤ ∑' i : ℕ, fairProd (E (m + i)) := by
    have heq : (⋃ j ≥ m, E j) = ⋃ i : ℕ, E (m + i) := by
      ext ω; simp only [mem_iUnion, exists_prop]
      exact ⟨fun ⟨j, hj, hω⟩ ↦ ⟨j - m, by rw [Nat.add_sub_cancel' hj]; exact hω⟩,
        fun ⟨i, hω⟩ ↦ ⟨m + i, Nat.le_add_right m i, hω⟩⟩
    rw [heq]; exact measure_iUnion_le _
  have htsum_le : (∑' i : ℕ, fairProd (E (m + i))) ≤ 2 * (1 / 2 : ℝ≥0∞) ^ m := by
    refine (tsum_le_tsum fun i ↦ hE (m + i)).trans_eq ?_
    simp_rw [pow_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hinv : (1 - (1 / 2 : ℝ≥0∞))⁻¹ = 2 := by norm_num
    rw [hinv, mul_comm]
  exact (hunion.trans htsum_le).trans (by simpa only [zero_add] using hm')

end Papers.arxiv_2107_02465
