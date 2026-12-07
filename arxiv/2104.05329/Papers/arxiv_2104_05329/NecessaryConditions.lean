module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Ling, Jinjie Liu, Chen Ouyang, Liqun
   Qi, "ST-SVD Factorization and s-Diagonal Tensors", arXiv:2104.05329 (v3),
   https://arxiv.org/abs/2104.05329. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_05329.KilmerMartin

/-!
# Necessary Conditions for s-Diagonal Tensors

This module formalizes the four structural necessary conditions for third-order s-diagonal real
tensors under standard Lean axioms, proves that every s-diagonal tensor `S ∈ S(m, n, p)`
satisfies all four properties, derives zero-vanishing criteria from the leading diagonal entries,
and constructs the explicit `3 × 3 × 3` f-diagonal counterexample demonstrating that the four
conditions are not jointly sufficient for s-diagonality.

## Main declarations

* `Papers.arxiv_2104_05329.HasTubalTwoNormDecay`,
  `Papers.arxiv_2104_05329.hasTubalTwoNormDecay_iff_sqrt`:
  tubal 2-norm decay property asserting that `i ↦ ∑ k, (diagTube S i k)^2` (equivalently the
  Euclidean 2-norm of the `i`-th diagonal tube) is nonincreasing in `i`.
* `Papers.arxiv_2104_05329.HasFirstSliceDecay`:
  first frontal slice decay property asserting that `diagTube S i 0` is nonnegative and
  nonincreasing in `i`.
* `Papers.arxiv_2104_05329.HasThirdModeSymmetry`,
  `Papers.arxiv_2104_05329.hasThirdModeSymmetry_iff_neg`,
  `Papers.arxiv_2104_05329.IsFDiagonal.hasThirdModeSymmetry_iff_isBlockSymmetric`,
  `Papers.arxiv_2104_05329.hasThirdModeSymmetry_two`:
  third-mode symmetry of diagonal tubes, equivalence with modular negation invariance `k ↦ -k` and
  (on f-diagonal tensors) block symmetry of `bcirc(S)`, and automatic satisfaction when `p = 2`.
* `Papers.arxiv_2104_05329.HasTubalLeadingMax`:
  tubal leading entry maximum property `|diagTube S i k| ≤ diagTube S i 0`.
* `Papers.arxiv_2104_05329.IsSDiagonal.hasTubalTwoNormDecay`,
  `Papers.arxiv_2104_05329.IsSDiagonal.hasFirstSliceDecay`,
  `Papers.arxiv_2104_05329.IsSDiagonal.hasThirdModeSymmetry`,
  `Papers.arxiv_2104_05329.IsSDiagonal.hasTubalLeadingMax`,
  `Papers.arxiv_2104_05329.necessary_conditions_of_isSDiagonal`,
  `Papers.arxiv_2104_05329.IsSDiagonal.eq_zero_iff_diagTube_zero_eq_zero`,
  `Papers.arxiv_2104_05329.sDiagonalSet_ssubset_fDiagonalSubmodule`:
  proof that every s-diagonal tensor satisfies all four properties, leading-slice characterizations
  of the zero s-diagonal tensor, and strict inclusion `S(m, n, p) ⊊ F(m, n, p)` for all positive
  dimensions.
* `Papers.arxiv_2104_05329.insufficiencyWitness333`,
  `Papers.arxiv_2104_05329.kilmerMartin_insufficiencyWitness333_ne_self`,
  `Papers.arxiv_2104_05329.not_isSDiagonal_insufficiencyWitness333`,
  `Papers.arxiv_2104_05329.insufficiency_of_four_necessary_conditions`:
  explicit `3 × 3 × 3` f-diagonal tensor satisfying all four necessary conditions while failing
  `kilmerMartin S = S` and `IsSDiagonal S`.

## Source correspondence

Corresponds to `LLOQnew.tex` (`arXiv:2104.05329v3`), Section 5
("Necessary Conditions for s-Diagonal Tensors", lines 339–416):
* Lines 345–350 (`\label{e4.1}`, tubal 2-norm decay property): `HasTubalTwoNormDecay`,
  `hasTubalTwoNormDecay_def`, `hasTubalTwoNormDecay_iff`, `hasTubalTwoNormDecay_iff_sqrt`.
* Lines 354–358 (`\label{e4.2}`, first frontal slice decay property): `HasFirstSliceDecay`,
  `hasFirstSliceDecay_def`, `hasFirstSliceDecay_iff`.
* Lines 362–368 and line 479 (`\label{e4.2a}`, third mode symmetry property, block-symmetry
  equivalence, and vacuity for `p = 2`): `HasThirdModeSymmetry`, `hasThirdModeSymmetry_def`,
  `hasThirdModeSymmetry_iff`, `hasThirdModeSymmetry_iff_neg`,
  `IsFDiagonal.hasThirdModeSymmetry_iff_isBlockSymmetric`, `hasThirdModeSymmetry_two`.
* Lines 371–376 (`\label{e4.3}`, tubal leading entry maximum property): `HasTubalLeadingMax`,
  `hasTubalLeadingMax_def`, `hasTubalLeadingMax_iff`.
* Theorem 5.1 (`\label{t4.1}`, lines 381–410): `IsSDiagonal.hasTubalTwoNormDecay`,
  `IsSDiagonal.hasFirstSliceDecay`, `IsSDiagonal.hasThirdModeSymmetry`,
  `IsSDiagonal.hasTubalLeadingMax`, `necessary_conditions_of_isSDiagonal`,
  `IsSDiagonal.eq_zero_iff_diagTube_zero_eq_zero`, `sDiagonalSet_ssubset_fDiagonalSubmodule`.
* Lines 412–416 (`3 × 3 × 3` insufficiency counterexample): `insufficiencyWitness333`,
  `isFDiagonal_insufficiencyWitness333`, `hasTubalTwoNormDecay_insufficiencyWitness333`,
  `hasFirstSliceDecay_insufficiencyWitness333`, `hasThirdModeSymmetry_insufficiencyWitness333`,
  `hasTubalLeadingMax_insufficiencyWitness333`, `kilmerMartin_insufficiencyWitness333_ne_self`,
  `not_isSDiagonal_insufficiencyWitness333`, `insufficiency_of_four_necessary_conditions`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_05329

open scoped BigOperators Matrix

/-! ### 1. The four necessary condition predicates -/

/-- A third-order real tensor `S : Tensor3 m n p` has the **tubal 2-norm decay property** if the
squared Euclidean 2-norms `\sum_{k=0}^{p-1} S(i, i, k)^2` of its diagonal tubes form a
nonincreasing sequence in `i : Fin (min m n)`. -/
def HasTubalTwoNormDecay {m n p : ℕ} (S : Tensor3 m n p) : Prop :=
  Antitone (fun i : Fin (min m n) ↦ ∑ k : Fin p, (diagTube S i k) ^ 2)

/-- Definitional characterization of `HasTubalTwoNormDecay`. -/
theorem hasTubalTwoNormDecay_def {m n p : ℕ} (S : Tensor3 m n p) :
    HasTubalTwoNormDecay S ↔
      Antitone (fun i : Fin (min m n) ↦ ∑ k : Fin p, (diagTube S i k) ^ 2) :=
  Iff.rfl

@[simp, grind =]
theorem hasTubalTwoNormDecay_iff {m n p : ℕ} {S : Tensor3 m n p} :
    HasTubalTwoNormDecay S ↔
      Antitone (fun i : Fin (min m n) ↦ ∑ k : Fin p, (diagTube S i k) ^ 2) :=
  Iff.rfl

/-- Pairwise squared-norm monotonicity extracted from `HasTubalTwoNormDecay`. -/
theorem HasTubalTwoNormDecay.sum_sq_le {m n p : ℕ} {S : Tensor3 m n p}
    (hS : HasTubalTwoNormDecay S) {i j : Fin (min m n)} (hij : i ≤ j) :
    ∑ k : Fin p, (diagTube S j k) ^ 2 ≤ ∑ k : Fin p, (diagTube S i k) ^ 2 :=
  hS hij

/-- Tubal 2-norm decay of squared tube norms is equivalent to nonincreasing order of the Euclidean
tube 2-norms `\sqrt{\sum_k S(i, i, k)^2}`. -/
theorem hasTubalTwoNormDecay_iff_sqrt {m n p : ℕ} {S : Tensor3 m n p} :
    HasTubalTwoNormDecay S ↔
      Antitone (fun i : Fin (min m n) ↦ Real.sqrt (∑ k : Fin p, (diagTube S i k) ^ 2)) := by
  rw [hasTubalTwoNormDecay_def]
  refine ⟨fun h i j hij ↦ Real.sqrt_le_sqrt (h hij), fun h i j hij ↦ ?_⟩
  exact (Real.sqrt_le_sqrt_iff (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp (h hij)

theorem hasTubalTwoNormDecay_zero {m n p : ℕ} : HasTubalTwoNormDecay (0 : Tensor3 m n p) := by
  intro i j _; simp

theorem HasTubalTwoNormDecay.smul {m n p : ℕ} (c : ℝ) {S : Tensor3 m n p}
    (hS : HasTubalTwoNormDecay S) : HasTubalTwoNormDecay (c • S) := by
  intro i j hij; dsimp only
  have hscale (r : Fin (min m n)) :
      ∑ k : Fin p, (diagTube (c • S) r k) ^ 2 = c ^ 2 * ∑ k : Fin p, (diagTube S r k) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [diagTube_smul, mul_pow]
  rw [hscale, hscale]
  exact mul_le_mul_of_nonneg_left (hS hij) (sq_nonneg c)

theorem HasTubalTwoNormDecay.neg {m n p : ℕ} {S : Tensor3 m n p}
    (hS : HasTubalTwoNormDecay S) : HasTubalTwoNormDecay (-S) := by
  simpa using hS.smul (-1 : ℝ)

/-- A third-order real tensor `S : Tensor3 m n p` (`[NeZero p]`) has the **first frontal slice
decay property** if the diagonal entries `diagTube S i 0` of its initial frontal slice are
nonnegative and nonincreasing in `i : Fin (min m n)`. -/
def HasFirstSliceDecay {m n p : ℕ} [NeZero p] (S : Tensor3 m n p) : Prop :=
  (∀ i : Fin (min m n), 0 ≤ diagTube S i 0) ∧ Antitone (fun i : Fin (min m n) ↦ diagTube S i 0)

/-- Definitional characterization of `HasFirstSliceDecay`. -/
theorem hasFirstSliceDecay_def {m n p : ℕ} [NeZero p] (S : Tensor3 m n p) :
    HasFirstSliceDecay S ↔
      (∀ i : Fin (min m n), 0 ≤ diagTube S i 0) ∧
        Antitone (fun i : Fin (min m n) ↦ diagTube S i 0) :=
  Iff.rfl

@[simp, grind =]
theorem hasFirstSliceDecay_iff {m n p : ℕ} [NeZero p] {S : Tensor3 m n p} :
    HasFirstSliceDecay S ↔
      (∀ i : Fin (min m n), 0 ≤ diagTube S i 0) ∧
        Antitone (fun i : Fin (min m n) ↦ diagTube S i 0) :=
  Iff.rfl

theorem HasFirstSliceDecay.diagTube_zero_nonneg {m n p : ℕ} [NeZero p] {S : Tensor3 m n p}
    (hS : HasFirstSliceDecay S) (i : Fin (min m n)) : 0 ≤ diagTube S i 0 := hS.1 i

theorem HasFirstSliceDecay.antitone_diagTube_zero {m n p : ℕ} [NeZero p] {S : Tensor3 m n p}
    (hS : HasFirstSliceDecay S) : Antitone (fun i : Fin (min m n) ↦ diagTube S i 0) := hS.2

theorem HasFirstSliceDecay.diagTube_zero_le {m n p : ℕ} [NeZero p] {S : Tensor3 m n p}
    (hS : HasFirstSliceDecay S) {i j : Fin (min m n)} (hij : i ≤ j) :
    diagTube S j 0 ≤ diagTube S i 0 := hS.2 hij

theorem hasFirstSliceDecay_zero {m n p : ℕ} [NeZero p] :
    HasFirstSliceDecay (0 : Tensor3 m n p) :=
  ⟨fun _ ↦ le_rfl, fun _ _ _ ↦ le_rfl⟩

theorem HasFirstSliceDecay.add {m n p : ℕ} [NeZero p] {S T : Tensor3 m n p}
    (hS : HasFirstSliceDecay S) (hT : HasFirstSliceDecay T) : HasFirstSliceDecay (S + T) :=
  ⟨fun i ↦ add_nonneg (hS.1 i) (hT.1 i), fun _ _ hij ↦ add_le_add (hS.2 hij) (hT.2 hij)⟩

theorem HasFirstSliceDecay.smul_of_nonneg {m n p : ℕ} [NeZero p] {c : ℝ} (hc : 0 ≤ c)
    {S : Tensor3 m n p} (hS : HasFirstSliceDecay S) : HasFirstSliceDecay (c • S) :=
  ⟨fun i ↦ mul_nonneg hc (hS.1 i), fun _ _ hij ↦ mul_le_mul_of_nonneg_left (hS.2 hij) hc⟩

/-- A third-order real tensor `S : Tensor3 m n p` has the **third mode symmetry property** if
`diagTube S i k = diagTube S i (p - k)` for all `i : Fin (min m n)` and `1 ≤ k ≤ (p - 1) / 2`
(corresponding in 1-indexed notation to `S(i, i, k') = S(i, i, p - k' + 2)` for
`k' = 2, …, 1 + ⌊(p - 1) / 2⌋`). -/
def HasThirdModeSymmetry {m n p : ℕ} (S : Tensor3 m n p) : Prop :=
  ∀ (i : Fin (min m n)) (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ (p - 1) / 2),
    diagTube S i ⟨k, by omega⟩ = diagTube S i ⟨p - k, by omega⟩

/-- Definitional characterization of `HasThirdModeSymmetry`. -/
theorem hasThirdModeSymmetry_def {m n p : ℕ} (S : Tensor3 m n p) :
    HasThirdModeSymmetry S ↔
      ∀ (i : Fin (min m n)) (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ (p - 1) / 2),
        diagTube S i ⟨k, by omega⟩ = diagTube S i ⟨p - k, by omega⟩ :=
  Iff.rfl

@[simp, grind =]
theorem hasThirdModeSymmetry_iff {m n p : ℕ} {S : Tensor3 m n p} :
    HasThirdModeSymmetry S ↔
      ∀ (i : Fin (min m n)) (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ (p - 1) / 2),
        diagTube S i ⟨k, by omega⟩ = diagTube S i ⟨p - k, by omega⟩ :=
  Iff.rfl

/-- Third mode symmetry is equivalent to invariance of every diagonal tube under modular negation
`k ↦ -k` on `Fin p`. -/
theorem hasThirdModeSymmetry_iff_neg {m n p : ℕ} {S : Tensor3 m n p} :
    HasThirdModeSymmetry S ↔
      ∀ (i : Fin (min m n)) (k : Fin p), diagTube S i k = diagTube S i (-k) := by
  have h1 := (isFDiagonal_ofDiagTube (diagTube S)).isBlockSymmetric_iff_diagTube
  have h2 := (isFDiagonal_ofDiagTube (diagTube S)).isBlockSymmetric_iff_diagTube_neg
  simpa only [diagTube_ofDiagTube, ← hasThirdModeSymmetry_def] using h1.symm.trans h2

theorem HasThirdModeSymmetry.diagTube_neg_index {m n p : ℕ} {S : Tensor3 m n p}
    (hS : HasThirdModeSymmetry S) (i : Fin (min m n)) (k : Fin p) :
    diagTube S i (-k) = diagTube S i k :=
  (hasThirdModeSymmetry_iff_neg.mp hS i k).symm

/-- For an f-diagonal tensor `S`, the third mode symmetry property is equivalent to block symmetry
`IsBlockSymmetric S` of `bcirc(S)`. -/
theorem IsFDiagonal.hasThirdModeSymmetry_iff_isBlockSymmetric {m n p : ℕ} {S : Tensor3 m n p}
    (hS : IsFDiagonal S) : HasThirdModeSymmetry S ↔ IsBlockSymmetric S :=
  hS.isBlockSymmetric_iff_diagTube.symm

/-- For an f-diagonal tensor `S`, third mode symmetry is equivalent to block-index symmetry
`bcirc S (r, i) (c, j) = bcirc S (c, i) (r, j)`. -/
theorem IsFDiagonal.hasThirdModeSymmetry_iff_bcirc_comm {m n p : ℕ} {S : Tensor3 m n p}
    (hS : IsFDiagonal S) :
    HasThirdModeSymmetry S ↔
      ∀ (r c : Fin p) (i : Fin m) (j : Fin n),
        bcirc S (r, i) (c, j) = bcirc S (c, i) (r, j) :=
  hS.hasThirdModeSymmetry_iff_isBlockSymmetric.trans isBlockSymmetric_iff_bcirc_comm

/-- Whenever `p ≤ 2`, the index range `1 ≤ k ≤ (p - 1) / 2` is empty, so `HasThirdModeSymmetry`
holds vacuously. -/
theorem hasThirdModeSymmetry_of_le_two {m n p : ℕ} (hp : p ≤ 2) (S : Tensor3 m n p) :
    HasThirdModeSymmetry S :=
  fun _ _ _ hk₂ ↦ absurd hk₂ (by omega)

/-- Every `m × n × 1` tensor vacuously satisfies `HasThirdModeSymmetry`. -/
theorem hasThirdModeSymmetry_one {m n : ℕ} (S : Tensor3 m n 1) : HasThirdModeSymmetry S :=
  hasThirdModeSymmetry_of_le_two (by decide) S

/-- Every `m × n × 2` tensor vacuously satisfies `HasThirdModeSymmetry`. -/
theorem hasThirdModeSymmetry_two {m n : ℕ} (S : Tensor3 m n 2) : HasThirdModeSymmetry S :=
  hasThirdModeSymmetry_of_le_two le_rfl S

theorem hasThirdModeSymmetry_zero {m n p : ℕ} : HasThirdModeSymmetry (0 : Tensor3 m n p) :=
  fun _ _ _ _ ↦ rfl

theorem HasThirdModeSymmetry.add {m n p : ℕ} {S T : Tensor3 m n p}
    (hS : HasThirdModeSymmetry S) (hT : HasThirdModeSymmetry T) :
    HasThirdModeSymmetry (S + T) := by
  rw [hasThirdModeSymmetry_iff_neg] at hS hT ⊢
  intro i k; rw [diagTube_add, diagTube_add, hS i k, hT i k]

theorem HasThirdModeSymmetry.neg {m n p : ℕ} {S : Tensor3 m n p}
    (hS : HasThirdModeSymmetry S) : HasThirdModeSymmetry (-S) := by
  rw [hasThirdModeSymmetry_iff_neg] at hS ⊢
  intro i k; rw [diagTube_neg, diagTube_neg, hS i k]

theorem HasThirdModeSymmetry.sub {m n p : ℕ} {S T : Tensor3 m n p}
    (hS : HasThirdModeSymmetry S) (hT : HasThirdModeSymmetry T) :
    HasThirdModeSymmetry (S - T) := by
  rw [hasThirdModeSymmetry_iff_neg] at hS hT ⊢
  intro i k; rw [diagTube_sub, diagTube_sub, hS i k, hT i k]

theorem HasThirdModeSymmetry.smul {m n p : ℕ} (c : ℝ) {S : Tensor3 m n p}
    (hS : HasThirdModeSymmetry S) : HasThirdModeSymmetry (c • S) := by
  rw [hasThirdModeSymmetry_iff_neg] at hS ⊢
  intro i k; rw [diagTube_smul, diagTube_smul, hS i k]

/-- A third-order real tensor `S : Tensor3 m n p` (`[NeZero p]`) has the **tubal leading entry
maximum property** if `|diagTube S i k| ≤ diagTube S i 0` for every diagonal tube `i` and frontal
mode `k : Fin p`. -/
def HasTubalLeadingMax {m n p : ℕ} [NeZero p] (S : Tensor3 m n p) : Prop :=
  ∀ (i : Fin (min m n)) (k : Fin p), |diagTube S i k| ≤ diagTube S i 0

/-- Definitional characterization of `HasTubalLeadingMax`. -/
theorem hasTubalLeadingMax_def {m n p : ℕ} [NeZero p] (S : Tensor3 m n p) :
    HasTubalLeadingMax S ↔
      ∀ (i : Fin (min m n)) (k : Fin p), |diagTube S i k| ≤ diagTube S i 0 :=
  Iff.rfl

@[simp, grind =]
theorem hasTubalLeadingMax_iff {m n p : ℕ} [NeZero p] {S : Tensor3 m n p} :
    HasTubalLeadingMax S ↔
      ∀ (i : Fin (min m n)) (k : Fin p), |diagTube S i k| ≤ diagTube S i 0 :=
  Iff.rfl

theorem HasTubalLeadingMax.abs_diagTube_le {m n p : ℕ} [NeZero p] {S : Tensor3 m n p}
    (hS : HasTubalLeadingMax S) (i : Fin (min m n)) (k : Fin p) :
    |diagTube S i k| ≤ diagTube S i 0 := hS i k

theorem HasTubalLeadingMax.diagTube_le {m n p : ℕ} [NeZero p] {S : Tensor3 m n p}
    (hS : HasTubalLeadingMax S) (i : Fin (min m n)) (k : Fin p) :
    diagTube S i k ≤ diagTube S i 0 := (le_abs_self _).trans (hS i k)

theorem HasTubalLeadingMax.neg_diagTube_le {m n p : ℕ} [NeZero p] {S : Tensor3 m n p}
    (hS : HasTubalLeadingMax S) (i : Fin (min m n)) (k : Fin p) :
    -diagTube S i k ≤ diagTube S i 0 := (neg_le_abs _).trans (hS i k)

/-- The tubal leading entry maximum property forces every initial-slice diagonal entry
`diagTube S i 0` to be nonnegative. -/
theorem HasTubalLeadingMax.diagTube_zero_nonneg {m n p : ℕ} [NeZero p] {S : Tensor3 m n p}
    (hS : HasTubalLeadingMax S) (i : Fin (min m n)) : 0 ≤ diagTube S i 0 :=
  (abs_nonneg (diagTube S i 0)).trans (hS i 0)

/-- Under `HasTubalLeadingMax`, an entire diagonal tube vanishes whenever its leading entry
`diagTube S i 0` vanishes. -/
theorem HasTubalLeadingMax.diagTube_eq_zero_of_diagTube_zero_eq_zero {m n p : ℕ} [NeZero p]
    {S : Tensor3 m n p} (hS : HasTubalLeadingMax S) {i : Fin (min m n)}
    (hi : diagTube S i 0 = 0) (k : Fin p) : diagTube S i k = 0 :=
  abs_nonpos_iff.mp ((hS i k).trans hi.le)

theorem hasTubalLeadingMax_zero {m n p : ℕ} [NeZero p] :
    HasTubalLeadingMax (0 : Tensor3 m n p) := by
  intro i k; simp

theorem HasTubalLeadingMax.add {m n p : ℕ} [NeZero p] {S T : Tensor3 m n p}
    (hS : HasTubalLeadingMax S) (hT : HasTubalLeadingMax T) : HasTubalLeadingMax (S + T) :=
  fun i k ↦ (abs_add_le (diagTube S i k) (diagTube T i k)).trans (add_le_add (hS i k) (hT i k))

theorem HasTubalLeadingMax.smul_of_nonneg {m n p : ℕ} [NeZero p] {c : ℝ} (hc : 0 ≤ c)
    {S : Tensor3 m n p} (hS : HasTubalLeadingMax S) : HasTubalLeadingMax (c • S) := by
  intro i k
  rw [diagTube_smul, diagTube_smul, abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (hS i k) hc

/-! ### 2. Necessity of the four properties for s-diagonal tensors -/

/-- For every third-order real tensor `A`, `kilmerMartin A` satisfies `HasTubalTwoNormDecay`. -/
theorem hasTubalTwoNormDecay_kilmerMartin {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) :
    HasTubalTwoNormDecay (kilmerMartin A) :=
  (hasTubalTwoNormDecay_def _).mpr (antitone_sum_diagTube_kilmerMartin_sq A)

/-- Every s-diagonal tensor satisfies the tubal 2-norm decay property. -/
theorem IsSDiagonal.hasTubalTwoNormDecay {m n p : ℕ} [NeZero p] {S : Tensor3 m n p}
    (hS : IsSDiagonal S) :
    HasTubalTwoNormDecay S := by
  have h := hasTubalTwoNormDecay_kilmerMartin S
  rwa [hS.kilmerMartin_eq] at h

/-- For every third-order real tensor `A`, `kilmerMartin A` satisfies `HasFirstSliceDecay`. -/
theorem hasFirstSliceDecay_kilmerMartin {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) :
    HasFirstSliceDecay (kilmerMartin A) := by
  rw [hasFirstSliceDecay_def]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [diagTube_kilmerMartin_zero]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p))
      (Finset.sum_nonneg fun l _ ↦ svdDiagEntry_nonneg A i l)
  · dsimp only
    rw [diagTube_kilmerMartin_zero, diagTube_kilmerMartin_zero]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun l _ ↦ svdDiagEntry_antitone A l hij)
      (inv_nonneg.mpr (Nat.cast_nonneg p))

/-- Every s-diagonal tensor satisfies the first frontal slice decay property. -/
theorem IsSDiagonal.hasFirstSliceDecay {m n p : ℕ} [NeZero p] {S : Tensor3 m n p}
    (hS : IsSDiagonal S) :
    HasFirstSliceDecay S := by
  have h := hasFirstSliceDecay_kilmerMartin S
  rwa [hS.kilmerMartin_eq] at h

/-- For every third-order real tensor `A`, `kilmerMartin A` satisfies `HasThirdModeSymmetry`. -/
theorem hasThirdModeSymmetry_kilmerMartin {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) :
    HasThirdModeSymmetry (kilmerMartin A) := by
  rw [hasThirdModeSymmetry_iff_neg]
  intro i k
  rw [diagTube_kilmerMartin, diagTube_kilmerMartin]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hpow : star (omegaRoot p) ^ (((-k : Fin p) : ℕ) * (l : ℕ)) =
      omegaRoot p ^ ((k : ℕ) * (l : ℕ)) := by
    rw [pow_star_omegaRoot_fin (-k) l, neg_neg]
  have hconj :
      star (omegaRoot p) ^ ((k : ℕ) * (l : ℕ)) * (svdDiagEntry A i l : ℂ) =
        (starRingEnd ℂ) (omegaRoot p ^ ((k : ℕ) * (l : ℕ)) * (svdDiagEntry A i l : ℂ)) := by
    rw [map_mul, map_pow, Complex.conj_ofReal, ← RCLike.star_def]
  rw [hpow, hconj, Complex.conj_re]

/-- Every s-diagonal tensor satisfies the third mode symmetry property. -/
theorem IsSDiagonal.hasThirdModeSymmetry {m n p : ℕ} [NeZero p] {S : Tensor3 m n p}
    (hS : IsSDiagonal S) :
    HasThirdModeSymmetry S := by
  have h := hasThirdModeSymmetry_kilmerMartin S
  rwa [hS.kilmerMartin_eq] at h

/-- Every s-diagonal tensor is block symmetric (`bcirc(S)` is symmetric in the sense of blocks). -/
theorem IsSDiagonal.isBlockSymmetric {m n p : ℕ} [NeZero p] {S : Tensor3 m n p}
    (hS : IsSDiagonal S) :
    IsBlockSymmetric S :=
  (hS.isFDiagonal.hasThirdModeSymmetry_iff_isBlockSymmetric).mp hS.hasThirdModeSymmetry

/-- For every third-order real tensor `A`, `kilmerMartin A` satisfies `HasTubalLeadingMax`. -/
theorem hasTubalLeadingMax_kilmerMartin {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) :
    HasTubalLeadingMax (kilmerMartin A) := by
  rw [hasTubalLeadingMax_def]
  intro i k
  calc
    |diagTube (kilmerMartin A) i k|
        = ‖(diagTube (kilmerMartin A) i k : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖(p : ℂ)⁻¹ * ∑ l : Fin p,
          star (omegaRoot p) ^ ((k : ℕ) * (l : ℕ)) * (svdDiagEntry A i l : ℂ)‖ := by
          rw [diagTube_kilmerMartin_ofReal]
    _ = (p : ℝ)⁻¹ * ‖∑ l : Fin p,
          star (omegaRoot p) ^ ((k : ℕ) * (l : ℕ)) * (svdDiagEntry A i l : ℂ)‖ := by
          rw [norm_mul, norm_inv, Complex.norm_natCast]
    _ ≤ (p : ℝ)⁻¹ * ∑ l : Fin p,
          ‖star (omegaRoot p) ^ ((k : ℕ) * (l : ℕ)) * (svdDiagEntry A i l : ℂ)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg p))
    _ = (p : ℝ)⁻¹ * ∑ l : Fin p, svdDiagEntry A i l := by
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [norm_mul, norm_pow, norm_star, norm_omegaRoot, one_pow, one_mul,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (svdDiagEntry_nonneg A i l)]
    _ = diagTube (kilmerMartin A) i 0 := (diagTube_kilmerMartin_zero A i).symm

/-- Every s-diagonal tensor satisfies the tubal leading entry maximum property. -/
theorem IsSDiagonal.hasTubalLeadingMax {m n p : ℕ} [NeZero p] {S : Tensor3 m n p}
    (hS : IsSDiagonal S) :
    HasTubalLeadingMax S := by
  have h := hasTubalLeadingMax_kilmerMartin S
  rwa [hS.kilmerMartin_eq] at h

/-- Every s-diagonal tensor `S ∈ S(m, n, p)` satisfies the tubal 2-norm decay property, the first
frontal slice decay property, the third mode symmetry property, and the tubal leading entry maximum
property. -/
theorem necessary_conditions_of_isSDiagonal {m n p : ℕ} [NeZero p] {S : Tensor3 m n p}
    (hS : IsSDiagonal S) :
    HasTubalTwoNormDecay S ∧ HasFirstSliceDecay S ∧
      HasThirdModeSymmetry S ∧ HasTubalLeadingMax S :=
  ⟨hS.hasTubalTwoNormDecay, hS.hasFirstSliceDecay,
    hS.hasThirdModeSymmetry, hS.hasTubalLeadingMax⟩

/-- An s-diagonal tensor vanishes identically if and only if all diagonal entries of its initial
frontal slice vanish. -/
theorem IsSDiagonal.eq_zero_iff_diagTube_zero_eq_zero {m n p : ℕ} [NeZero p]
    {S : Tensor3 m n p} (hS : IsSDiagonal S) :
    S = 0 ↔ ∀ i : Fin (min m n), diagTube S i 0 = 0 := by
  refine ⟨by rintro rfl; exact fun _ ↦ rfl, fun h0 ↦ ?_⟩
  have htube : diagTube S = 0 := by
    ext i k
    exact hS.hasTubalLeadingMax.diagTube_eq_zero_of_diagTube_zero_eq_zero (h0 i) k
  rw [← hS.isFDiagonal.ofDiagTube_diagTube, htube]
  ext i j k
  simp [ofDiagTube_apply, Matrix.rectDiagMatrix_apply]

/-- When `0 < min m n`, an s-diagonal tensor vanishes identically if and only if its single leading
entry `diagTube S ⟨0, hmn⟩ 0` vanishes. -/
theorem IsSDiagonal.eq_zero_iff_leading_diagTube_eq_zero {m n p : ℕ} [NeZero p]
    {S : Tensor3 m n p} (hS : IsSDiagonal S) (hmn : 0 < min m n) :
    S = 0 ↔ diagTube S ⟨0, hmn⟩ 0 = 0 := by
  rw [hS.eq_zero_iff_diagTube_zero_eq_zero]
  refine ⟨fun h ↦ h ⟨0, hmn⟩, fun h0 i ↦ ?_⟩
  have hle : (⟨0, hmn⟩ : Fin (min m n)) ≤ i := Fin.mk_le_mk.mpr (Nat.zero_le _)
  exact le_antisymm
    ((hS.hasFirstSliceDecay.diagTube_zero_le hle).trans h0.le)
    (hS.hasFirstSliceDecay.diagTube_zero_nonneg i)

/-- For all positive dimensions `m`, `n`, and `p`, the s-diagonal tensors form a strict subset
`S(m, n, p) ⊊ F(m, n, p)` of the f-diagonal tensors. -/
theorem sDiagonalSet_ssubset_fDiagonalSubmodule (m n p : ℕ) [NeZero p]
    (hm : 0 < m) (hn : 0 < n) :
    sDiagonalSet m n p ⊂ (fDiagonalSubmodule m n p : Set (Tensor3 m n p)) := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun _ hS ↦ hS.isFDiagonal, ?_⟩
  intro heq
  let S : Tensor3 m n p :=
    ofDiagTube fun i k ↦ if (i : ℕ) = 0 ∧ (k : ℕ) = 0 then -1 else 0
  have hmem : S ∈ (fDiagonalSubmodule m n p : Set (Tensor3 m n p)) :=
    isFDiagonal_ofDiagTube _
  rw [← heq, mem_sDiagonalSet_iff] at hmem
  have hnonneg := hmem.hasFirstSliceDecay.diagTube_zero_nonneg ⟨0, Nat.lt_min.mpr ⟨hm, hn⟩⟩
  rw [diagTube_ofDiagTube] at hnonneg
  norm_num at hnonneg

/-! ### 3. Insufficiency counterexample (`3 × 3 × 3`) -/

/-- Explicit `3 × 3 × 3` f-diagonal tensor `S` with `S(0, 0, 0) = 12`, `S(1, 1, 0) = 8`,
`S(2, 2, 0) = 5`, `S(0, 0, 1) = 5`, `S(0, 0, 2) = 5`, and all other entries `0`, witnessing that
the four necessary conditions do not suffice for s-diagonality. -/
def insufficiencyWitness333 : Tensor3 3 3 3 :=
  ofDiagTube fun i k ↦
    match (i : ℕ), (k : ℕ) with
    | 0, 0 => 12
    | 1, 0 => 8
    | 2, 0 => 5
    | 0, 1 => 5
    | 0, 2 => 5
    | _, _ => 0

/-- Definitional expansion of `insufficiencyWitness333`. -/
theorem insufficiencyWitness333_def :
    insufficiencyWitness333 =
      ofDiagTube fun i k ↦
        match (i : ℕ), (k : ℕ) with
        | 0, 0 => 12
        | 1, 0 => 8
        | 2, 0 => 5
        | 0, 1 => 5
        | 0, 2 => 5
        | _, _ => 0 := rfl

/-- Diagonal-tube evaluation formula for `insufficiencyWitness333`. -/
theorem diagTube_insufficiencyWitness333 (i : Fin (min 3 3)) (k : Fin 3) :
    diagTube insufficiencyWitness333 i k =
      match (i : ℕ), (k : ℕ) with
      | 0, 0 => 12
      | 1, 0 => 8
      | 2, 0 => 5
      | 0, 1 => 5
      | 0, 2 => 5
      | _, _ => 0 :=
  diagTube_ofDiagTube _ i k

@[simp] theorem insufficiencyWitness333_000 : insufficiencyWitness333 0 0 0 = 12 := by
  simp [insufficiencyWitness333_def]

@[simp] theorem insufficiencyWitness333_110 : insufficiencyWitness333 1 1 0 = 8 := by
  simp [insufficiencyWitness333_def]

@[simp] theorem insufficiencyWitness333_220 : insufficiencyWitness333 2 2 0 = 5 := by
  simp [insufficiencyWitness333_def]

@[simp] theorem insufficiencyWitness333_001 : insufficiencyWitness333 0 0 1 = 5 := by
  simp [insufficiencyWitness333_def]

@[simp] theorem insufficiencyWitness333_002 : insufficiencyWitness333 0 0 2 = 5 := by
  simp [insufficiencyWitness333_def]

/-- `insufficiencyWitness333` is f-diagonal. -/
theorem isFDiagonal_insufficiencyWitness333 : IsFDiagonal insufficiencyWitness333 :=
  isFDiagonal_ofDiagTube _

private lemma sum_diagTube_insufficiencyWitness333_sq (i : Fin (min 3 3)) :
    ∑ k : Fin 3, (diagTube insufficiencyWitness333 i k) ^ 2 =
      match (i : ℕ) with
      | 0 => 194
      | 1 => 64
      | _ => 25 := by
  rw [Fin.sum_univ_three, diagTube_insufficiencyWitness333,
    diagTube_insufficiencyWitness333, diagTube_insufficiencyWitness333]
  rcases i with ⟨_ | _ | _ | n, hi⟩ <;> dsimp only <;> first | omega | norm_num

/-- `insufficiencyWitness333` satisfies the tubal 2-norm decay property (`194 ≥ 64 ≥ 25`). -/
theorem hasTubalTwoNormDecay_insufficiencyWitness333 :
    HasTubalTwoNormDecay insufficiencyWitness333 := by
  rw [hasTubalTwoNormDecay_def]
  intro i j hij
  dsimp only
  rw [sum_diagTube_insufficiencyWitness333_sq, sum_diagTube_insufficiencyWitness333_sq]
  change (i : ℕ) ≤ (j : ℕ) at hij
  rcases i with ⟨_ | _ | _ | ni, hi⟩ <;> rcases j with ⟨_ | _ | _ | nj, hj⟩ <;>
    dsimp only at hij ⊢ <;> first | omega | norm_num

/-- `insufficiencyWitness333` satisfies the first frontal slice decay property
(`12 ≥ 8 ≥ 5 ≥ 0`). -/
theorem hasFirstSliceDecay_insufficiencyWitness333 :
    HasFirstSliceDecay insufficiencyWitness333 := by
  rw [hasFirstSliceDecay_def]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [diagTube_insufficiencyWitness333]
    rcases i with ⟨_ | _ | _ | ni, hi⟩ <;> dsimp only <;> first | omega | norm_num
  · dsimp only
    rw [diagTube_insufficiencyWitness333, diagTube_insufficiencyWitness333]
    change (i : ℕ) ≤ (j : ℕ) at hij
    rcases i with ⟨_ | _ | _ | ni, hi⟩ <;> rcases j with ⟨_ | _ | _ | nj, hj⟩ <;>
      dsimp only at hij ⊢ <;> first | omega | norm_num

/-- `insufficiencyWitness333` satisfies the third mode symmetry property. -/
theorem hasThirdModeSymmetry_insufficiencyWitness333 :
    HasThirdModeSymmetry insufficiencyWitness333 := by
  rw [hasThirdModeSymmetry_def]
  intro i k hk₁ hk₂
  have hk_eq : k = 1 := by omega
  subst hk_eq
  rw [diagTube_insufficiencyWitness333, diagTube_insufficiencyWitness333]
  rcases i with ⟨_ | _ | _ | ni, hi⟩ <;> first | omega | rfl

/-- `insufficiencyWitness333` is block symmetric. -/
theorem isBlockSymmetric_insufficiencyWitness333 :
    IsBlockSymmetric insufficiencyWitness333 :=
  (isFDiagonal_insufficiencyWitness333.hasThirdModeSymmetry_iff_isBlockSymmetric).mp
    hasThirdModeSymmetry_insufficiencyWitness333

/-- `insufficiencyWitness333` satisfies the tubal leading entry maximum property. -/
theorem hasTubalLeadingMax_insufficiencyWitness333 :
    HasTubalLeadingMax insufficiencyWitness333 := by
  rw [hasTubalLeadingMax_def]
  intro i k
  rw [diagTube_insufficiencyWitness333, diagTube_insufficiencyWitness333]
  rcases i with ⟨_ | _ | _ | ni, hi⟩ <;> rcases k with ⟨_ | _ | _ | nk, hk⟩ <;>
    dsimp only <;> first | omega | norm_num

/-- `insufficiencyWitness333` is not fixed by the Kilmer–Martin mapping: its `k = 1` Fourier slice
has leading diagonal entries `12 + 5(\omega_3 + \omega_3^2) = 7` and `8`, violating the
nonincreasing singular-value order of `svdDiagSlice`. -/
theorem kilmerMartin_insufficiencyWitness333_ne_self :
    kilmerMartin insufficiencyWitness333 ≠ insufficiencyWitness333 := by
  intro h
  have hslice : dftSlice insufficiencyWitness333 1 = svdDiagSlice insufficiencyWitness333 1 := by
    rw [← dftSlice_kilmerMartin insufficiencyWitness333 1, h]
  have hdft00 : dftSlice insufficiencyWitness333 1 0 0 = (7 : ℂ) := by
    rw [dftSlice_apply, Fin.sum_univ_three]
    have h0 : ((0 : Fin 3) : ℕ) * ((1 : Fin 3) : ℕ) = 0 := rfl
    have h1 : ((1 : Fin 3) : ℕ) * ((1 : Fin 3) : ℕ) = 1 := rfl
    have h2 : ((2 : Fin 3) : ℕ) * ((1 : Fin 3) : ℕ) = 2 := rfl
    rw [h0, h1, h2, insufficiencyWitness333_000, insufficiencyWitness333_001,
      insufficiencyWitness333_002]
    calc
      omegaRoot 3 ^ 0 * ((12 : ℝ) : ℂ) + omegaRoot 3 ^ 1 * ((5 : ℝ) : ℂ) +
          omegaRoot 3 ^ 2 * ((5 : ℝ) : ℂ)
          = 12 + 5 * (omegaRoot 3 + omegaRoot 3 ^ 2) := by push_cast; ring
      _ = 12 + 5 * (-1 : ℂ) := by rw [omegaRoot_three_add_sq]
      _ = (7 : ℂ) := by norm_num
  have hdft11 : dftSlice insufficiencyWitness333 1 1 1 = (8 : ℂ) := by
    have h111 : insufficiencyWitness333 1 1 1 = 0 := by simp [insufficiencyWitness333_def]
    have h112 : insufficiencyWitness333 1 1 2 = 0 := by simp [insufficiencyWitness333_def]
    rw [dftSlice_apply, Fin.sum_univ_three, insufficiencyWitness333_110, h111, h112]
    have h0 : ((0 : Fin 3) : ℕ) * ((1 : Fin 3) : ℕ) = 0 := rfl
    rw [h0]
    push_cast
    ring
  have hsv0 : svdDiagEntry insufficiencyWitness333 ⟨0, by decide⟩ 1 = 7 := by
    apply Complex.ofReal_injective
    have h00 := congrFun (congrFun hslice 0) 0
    rw [hdft00, svdDiagSlice_apply, dite_eq_left rfl] at h00
    simpa using h00.symm
  have hsv1 : svdDiagEntry insufficiencyWitness333 ⟨1, by decide⟩ 1 = 8 := by
    apply Complex.ofReal_injective
    have h11 := congrFun (congrFun hslice 1) 1
    rw [hdft11, svdDiagSlice_apply, dite_eq_left rfl] at h11
    simpa using h11.symm
  have hanti :=
    svdDiagEntry_antitone insufficiencyWitness333 1
      (show (⟨0, by decide⟩ : Fin (min 3 3)) ≤ ⟨1, by decide⟩ by decide)
  linarith

/-- `insufficiencyWitness333` is not s-diagonal. -/
theorem not_isSDiagonal_insufficiencyWitness333 :
    ¬ IsSDiagonal insufficiencyWitness333 :=
  fun h ↦ kilmerMartin_insufficiencyWitness333_ne_self h.kilmerMartin_eq

/-- Combined insufficiency theorem: `insufficiencyWitness333` is f-diagonal and satisfies all four
necessary conditions, yet `kilmerMartin S ≠ S` and `¬ IsSDiagonal S`. -/
theorem insufficiency_of_four_necessary_conditions :
    IsFDiagonal insufficiencyWitness333 ∧
      HasTubalTwoNormDecay insufficiencyWitness333 ∧
      HasFirstSliceDecay insufficiencyWitness333 ∧
      HasThirdModeSymmetry insufficiencyWitness333 ∧
      HasTubalLeadingMax insufficiencyWitness333 ∧
      kilmerMartin insufficiencyWitness333 ≠ insufficiencyWitness333 ∧
      ¬ IsSDiagonal insufficiencyWitness333 :=
  ⟨isFDiagonal_insufficiencyWitness333,
    hasTubalTwoNormDecay_insufficiencyWitness333,
    hasFirstSliceDecay_insufficiencyWitness333,
    hasThirdModeSymmetry_insufficiencyWitness333,
    hasTubalLeadingMax_insufficiencyWitness333,
    kilmerMartin_insufficiencyWitness333_ne_self,
    not_isSDiagonal_insufficiencyWitness333⟩

/-- Existential formulation: there exists a `3 × 3 × 3` f-diagonal tensor satisfying all four
necessary conditions that is not fixed by `kilmerMartin` and is not s-diagonal. -/
theorem exists_not_isSDiagonal_of_necessary_conditions :
    ∃ S : Tensor3 3 3 3,
      IsFDiagonal S ∧
        HasTubalTwoNormDecay S ∧
        HasFirstSliceDecay S ∧
        HasThirdModeSymmetry S ∧
        HasTubalLeadingMax S ∧
        kilmerMartin S ≠ S ∧
        ¬ IsSDiagonal S :=
  ⟨insufficiencyWitness333, insufficiency_of_four_necessary_conditions⟩

end Papers.arxiv_2104_05329
