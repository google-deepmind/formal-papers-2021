module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahil Gopalkrishna Naik, Edwin Peter Lobo,
   Samrat Sen, Ramkrishna Patra, Mir Alimuddin, Tamal Guha, Some Sankar Bhattacharya, Manik
   Banik, "Composition of multipartite quantum systems: perspective from time-like paradigm",
   arXiv:2107.08675 (v2), https://arxiv.org/abs/2107.08675. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.MultipartiteSeparable

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Composite State-Effect Cones and the Pairwise Distinguishability Game $\mathcal{P}_D^{[n]}$

This module formalizes the composite quantum, separable, maximal-tensor, and intermediate
state-effect cones together with the symmetric prepare-and-measure pairwise distinguishability
game $\mathcal{P}_D^{[n]}$ under standard Lean axioms:

1. **Composite state and effect cones**: self-duality of quantum composition $\mathcal{Q}$,
   state/effect cone interchange between $SEP$ and $\overline{SEP}$, the strict inclusion
   hierarchy $(V_{AB}^{SEP})_+ \subsetneq (V_{AB}^{\mathcal{Q}})_+ = (V_{AB}^{\mathcal{Q}})_+^\star
   \subsetneq (V_{AB}^{SEP})_+^\star$ for nontrivial subsystems, and intermediate compositions
   $SEP + \delta_{NP}$ and $\overline{SEP} - \xi_{NP}$.
2. **Pairwise distinguishability game $\mathcal{P}_D^{[n]}$**: unordered distinct-pair questions
   of cardinality $\binom{|\alpha|}{2}$, prepare-and-measure strategies, the exact $1/2$ average
   success bound without communication, and equivalence between perfect winning and pairwise
   distinguishable state encodings.
3. **Quantum multi-qubit threshold**: exact operational and information dimension $2^k$ for
   $k$-qubit quantum composition and the sharp threshold $n \le 2^k$ for $\mathcal{P}_D^{[n]}$.

## Main declarations

- `quantum_stateCone_self_dual`, `quantumTheory_effectCone_eq_stateCone`,
  `sep_maxSep_cone_interchange`, `hermPsdCone_ssubset_maxSepProperCone`,
  `sepProperCone_ssubset_hermPsdCone`, `composite_cone_strict_hierarchy`.
- `intermediateSepCone`, `intermediateSepTheory`, `sepProperCone_le_intermediateSepCone`,
  `subset_intermediateSepCone`, `intermediateSepCone_le_hermPsdCone`,
  `intermediateSepCone_le_maxSepProperCone`, `intermediateMaxSepCone`, `intermediateMaxSepTheory`,
  `intermediateMaxSepCone_le_maxSepProperCone`, `sepProperCone_le_intermediateMaxSepCone`,
  `hermPsdCone_le_intermediateMaxSepCone`, `maxSepTheory_hasOperationalDim`.
- `PairwiseQuestion`, `card_pairwiseQuestion`, `PairwiseGameStrategy`,
  `PairwiseGameStrategy.IsWinning`, `CanWinPairwiseGame`, `CanWinPairwiseGameN`,
  `noCommunication_avg_success_eq_half`, `not_isWinning_of_noCommunication`,
  `prop1_canWinPairwiseGame_iff`,
  `prop1_canWinPairwiseGameN_iff_exists_pairwiseDistinguishable`,
  `prop1_canWinPairwiseGameN_iff_le_of_hasInformationDim`,
  `prop1_le_informationDim_of_canWinPairwiseGameN`.
- `nQubitQuantumTheory`, `nQubitQuantumTheory_hasOperationalDim`,
  `nQubitQuantumTheory_hasInformationDim`, `prop2_quantum_canWin_iff`,
  `prop2_quantum_cannot_win_gt_two_pow`.

## Source correspondence

- `Manuscript.tex` (`arXiv:2107.08675v2`):
  - Preliminaries and Fig. 1 (lines 174–212): composite cones, strict inclusions,
    $SEP + \delta_{NP}$, and $\overline{SEP} - \xi_{NP}$.
  - Pairwise distinguishability game $\mathcal{P}_D^{[n]}$ and Proposition 1 (``,
    lines 215–220; Supplemental lines 462–472): `PairwiseQuestion`, `PairwiseGameStrategy`,
    `noCommunication_avg_success_eq_half`, `prop1_canWinPairwiseGame_iff`.
  - Proposition 2 (``, lines 247–250): `prop2_quantum_canWin_iff`,
    `prop2_quantum_cannot_win_gt_two_pow`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08675

open Complex Matrix QuantumInformation
open scoped ComplexOrder InnerProductSpace Kronecker

/-! ### 1. Composite state-effect cones and strict inclusion hierarchy -/

/-- Self-duality of composite quantum state and effect cones:
$(V_{AB}^{\mathcal{Q}})_+ = (V_{AB}^{\mathcal{Q}})_+^\star$. -/
theorem quantum_stateCone_self_dual (m n : Type*) [Fintype m] [Fintype n] :
    ProperCone.innerDual
      (ProperCone.hermPsdCone (m × n) : Set (Matrix.HermFrobenius (m × n))) =
      ProperCone.hermPsdCone (m × n) := by
  classical
  exact ProperCone.innerDual_hermPsdCone (m × n)

/-- In composite quantum theory on `m × n`, the effect cone and state cone coincide. -/
theorem quantumTheory_effectCone_eq_stateCone (m n : Type*) [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] :
    (quantumTheory (m × n)).effectCone = (quantumTheory (m × n)).stateCone := by
  ext X
  simp [mem_quantumTheory_effectCone_iff, ← ProperCone.mem_hermPsdCone_iff]

/-- State and effect cones of $SEP$ (`sepTheory m n`) and $\overline{SEP}$ (`maxSepTheory m n`)
are interchanged under duality. -/
theorem sep_maxSep_cone_interchange (m n : Type*) [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] :
    (SetLike.coe (maxSepTheory m n).stateCone : Set (Matrix.HermFrobenius (m × n))) =
        ((sepTheory m n).effectCone : Set (Matrix.HermFrobenius (m × n))) ∧
      (SetLike.coe (maxSepTheory m n).effectCone : Set (Matrix.HermFrobenius (m × n))) =
        ((sepTheory m n).stateCone : Set (Matrix.HermFrobenius (m × n))) := by
  refine ⟨?_, ?_⟩ <;> ext X <;> simp

private def localizedSwapMatrix {m n : Type*} [DecidableEq m] [DecidableEq n]
    (i₀ i₁ : m) (j₀ j₁ : n) : Matrix (m × n) (m × n) ℂ :=
  Matrix.single (i₀, j₀) (i₀, j₀) 1 + Matrix.single (i₁, j₁) (i₁, j₁) 1 +
    Matrix.single (i₀, j₁) (i₁, j₀) 1 + Matrix.single (i₁, j₀) (i₀, j₁) 1

private lemma isHermitian_localizedSwapMatrix {m n : Type*} [DecidableEq m] [DecidableEq n]
    (i₀ i₁ : m) (j₀ j₁ : n) :
    (localizedSwapMatrix i₀ i₁ j₀ j₁).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [localizedSwapMatrix, Matrix.conjTranspose_add, Matrix.conjTranspose_single, star_one,
    Matrix.add_apply, Matrix.single_apply]
  ring

private def localizedSwapHerm {m n : Type*} [DecidableEq m] [DecidableEq n]
    (i₀ i₁ : m) (j₀ j₁ : n) : Matrix.HermFrobenius (m × n) :=
  Matrix.HermFrobenius.ofIsHermitian (localizedSwapMatrix i₀ i₁ j₀ j₁)
    (isHermitian_localizedSwapMatrix i₀ i₁ j₀ j₁)

private lemma single_mul_vecMulVec_kron_trace {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (a₁ a₂ : m) (b₁ b₂ : n) (x : m → ℂ) (y : n → ℂ) :
    ((Matrix.single (a₁, b₁) (a₂, b₂) (1 : ℂ)) *
        (Matrix.vecMulVec x (star x) ⊗ₖ Matrix.vecMulVec y (star y))).trace =
      x a₂ * y b₂ * star (x a₁) * star (y b₁) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply,
    Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (a₁, b₁)]
  · rw [Finset.sum_eq_single (a₂, b₂)]
    · rw [ite_eq_left_iff.mpr fun h => absurd ⟨rfl, rfl⟩ h]
      ring
    · intro p _ hp
      rw [ite_eq_right_iff]
      rintro ⟨_, h2⟩
      exact False.elim (hp h2.symm)
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  · intro p _ hp
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [ite_eq_right_iff]
    rintro ⟨h1, _⟩
    exact False.elim (hp h1.symm)
  · intro h
    exact False.elim (h (Finset.mem_univ _))

private lemma dotProduct_single_mulVec {p : Type*} [Fintype p] [DecidableEq p]
    (a b : p) (z : p → ℂ) :
    star z ⬝ᵥ (Matrix.single a b (1 : ℂ) *ᵥ z) = star (z a) * z b := by
  simp only [dotProduct, Matrix.mulVec, Matrix.single_apply, Pi.star_apply, ite_mul, one_mul,
    zero_mul, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · exact ite_eq_left_iff.mpr fun h => absurd ⟨rfl, rfl⟩ h
    · intro q _ hq
      rw [ite_eq_right_iff]
      rintro ⟨_, h2⟩
      exact False.elim (hq h2.symm)
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  · intro q _ hq
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [ite_eq_right_iff]
    rintro ⟨h1, _⟩
    exact False.elim (hq h1.symm)
  · intro h
    exact False.elim (h (Finset.mem_univ _))

private lemma localizedSwapHerm_mem_maxSepProperCone {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (i₀ i₁ : m) (j₀ j₁ : n) :
    localizedSwapHerm i₀ i₁ j₀ j₁ ∈ maxSepProperCone m n := by
  rw [mem_maxSepProperCone_iff_forall_vecMulVec]
  intro x y
  change 0 ≤ ((localizedSwapMatrix i₀ i₁ j₀ j₁ *
    (Matrix.vecMulVec x (star x) ⊗ₖ Matrix.vecMulVec y (star y))).trace).re
  simp only [localizedSwapMatrix, Matrix.add_mul, Matrix.trace_add,
    single_mul_vecMulVec_kron_trace]
  let u : ℂ := star (x i₀) * y j₀
  let v : ℂ := star (x i₁) * y j₁
  have hsq : x i₀ * y j₀ * star (x i₀) * star (y j₀) +
      x i₁ * y j₁ * star (x i₁) * star (y j₁) +
      x i₁ * y j₀ * star (x i₀) * star (y j₁) +
      x i₀ * y j₁ * star (x i₁) * star (y j₀) = (u + v) * star (u + v) := by
    simp only [u, v, star_add, star_mul', star_star]
    ring
  rw [hsq, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg (u + v)

private lemma localizedSwapHerm_not_mem_hermPsdCone {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {i₀ i₁ : m} {j₀ j₁ : n} (hi : i₀ ≠ i₁) (hj : j₀ ≠ j₁) :
    localizedSwapHerm i₀ i₁ j₀ j₁ ∉ ProperCone.hermPsdCone (m × n) := by
  rw [ProperCone.mem_hermPsdCone_iff]
  intro hpsd
  let z : m × n → ℂ := fun p =>
    if p = (i₀, j₁) then 1 else if p = (i₁, j₀) then -1 else 0
  have hz_nonneg : 0 ≤ (star z ⬝ᵥ (localizedSwapMatrix i₀ i₁ j₀ j₁ *ᵥ z)).re :=
    hpsd.re_dotProduct_nonneg z
  have hval : star z ⬝ᵥ (localizedSwapMatrix i₀ i₁ j₀ j₁ *ᵥ z) = -2 := by
    simp only [localizedSwapMatrix, Matrix.add_mulVec, dotProduct_add, dotProduct_single_mulVec]
    simp [z, hi, hi.symm, hj, hj.symm]
    norm_num
  rw [hval] at hz_nonneg
  norm_num at hz_nonneg

/-- Strict inclusion $(V_{AB}^{\mathcal{Q}})_+ \subsetneq (V_{AB}^{SEP})_+^\star$ whenever both
subsystems have at least two levels. -/
theorem hermPsdCone_ssubset_maxSepProperCone (m n : Type*) [Fintype m]
    [Fintype n] [Nontrivial m] [Nontrivial n] :
    (ProperCone.hermPsdCone (m × n) : Set (Matrix.HermFrobenius (m × n))) ⊂
      (maxSepProperCone m n : Set (Matrix.HermFrobenius (m × n))) := by
  classical
  obtain ⟨i₀, i₁, hi⟩ := exists_pair_ne m
  obtain ⟨j₀, j₁, hj⟩ := exists_pair_ne n
  refine ⟨hermPsdCone_le_maxSepProperCone m n, fun hsub => ?_⟩
  exact localizedSwapHerm_not_mem_hermPsdCone hi hj
    (hsub (localizedSwapHerm_mem_maxSepProperCone i₀ i₁ j₀ j₁))

/-- Strict inclusion $(V_{AB}^{SEP})_+ \subsetneq (V_{AB}^{\mathcal{Q}})_+$ whenever both
subsystems have at least two levels. -/
theorem sepProperCone_ssubset_hermPsdCone (m n : Type*) [Fintype m]
    [Fintype n] [Nontrivial m] [Nontrivial n] :
    (sepProperCone m n : Set (Matrix.HermFrobenius (m × n))) ⊂
      (ProperCone.hermPsdCone (m × n) : Set (Matrix.HermFrobenius (m × n))) := by
  classical
  refine ⟨sepProperCone_le_hermPsdCone m n, fun hsub => ?_⟩
  refine (hermPsdCone_ssubset_maxSepProperCone m n).2 fun Y hY => ?_
  rw [← ProperCone.innerDual_hermPsdCone (m × n), SetLike.mem_coe, ProperCone.mem_innerDual]
  exact fun X hX => mem_maxSepProperCone_iff.mp hY (hsub hX)

/-- Full strict composite cone hierarchy:
$(V_{AB}^{SEP})_+ \subsetneq (V_{AB}^{\mathcal{Q}})_+ = (V_{AB}^{\mathcal{Q}})_+^\star
  \subsetneq (V_{AB}^{SEP})_+^\star$ for nontrivial subsystems. -/
theorem composite_cone_strict_hierarchy (m n : Type*) [Fintype m]
    [Fintype n] [Nontrivial m] [Nontrivial n] :
    (sepProperCone m n : Set (Matrix.HermFrobenius (m × n))) ⊂
        (ProperCone.hermPsdCone (m × n) : Set (Matrix.HermFrobenius (m × n))) ∧
      ProperCone.innerDual
          (ProperCone.hermPsdCone (m × n) : Set (Matrix.HermFrobenius (m × n))) =
        ProperCone.hermPsdCone (m × n) ∧
      (ProperCone.hermPsdCone (m × n) : Set (Matrix.HermFrobenius (m × n))) ⊂
        (maxSepProperCone m n : Set (Matrix.HermFrobenius (m × n))) :=
  ⟨sepProperCone_ssubset_hermPsdCone m n,
   quantum_stateCone_self_dual m n,
   hermPsdCone_ssubset_maxSepProperCone m n⟩

/-- Intermediate composite state cone $SEP + \delta_{NP}$ obtained as the bipolar closure of
`sepProperCone m n ∪ δ`. -/
def intermediateSepCone (m n : Type*) [Fintype m] [Fintype n]
    (δ : Set (Matrix.HermFrobenius (m × n))) :
    ProperCone ℝ (Matrix.HermFrobenius (m × n)) :=
  ProperCone.innerDual
    (ProperCone.innerDual
      ((sepProperCone m n : Set (Matrix.HermFrobenius (m × n))) ∪ δ) :
      Set (Matrix.HermFrobenius (m × n)))

/-- Dual effect cone of `intermediateSepCone m n δ`: operators in `maxSepProperCone m n` pairing
nonnegatively with every element of `δ`. -/
theorem mem_innerDual_intermediateSepCone_iff {m n : Type*} [Fintype m] [Fintype n]
    {δ : Set (Matrix.HermFrobenius (m × n))} {E : Matrix.HermFrobenius (m × n)} :
    E ∈ ProperCone.innerDual
        (intermediateSepCone m n δ : Set (Matrix.HermFrobenius (m × n))) ↔
      E ∈ maxSepProperCone m n ∧ ∀ X ∈ δ, 0 ≤ ⟪X, E⟫_ℝ := by
  have hbipolar : ProperCone.innerDual
      (intermediateSepCone m n δ : Set (Matrix.HermFrobenius (m × n))) =
      ProperCone.innerDual ((sepProperCone m n : Set (Matrix.HermFrobenius (m × n))) ∪ δ) := by
    apply le_antisymm
    · refine ProperCone.innerDual_le_innerDual fun X hX => ?_
      rw [SetLike.mem_coe, intermediateSepCone, ProperCone.mem_innerDual]
      intro Y hY
      rw [real_inner_comm]
      exact hY hX
    · intro Y hY
      rw [ProperCone.mem_innerDual]
      intro X hX
      rw [SetLike.mem_coe, intermediateSepCone, ProperCone.mem_innerDual] at hX
      rw [real_inner_comm]
      exact hX hY
  rw [hbipolar, ProperCone.mem_innerDual]
  constructor
  · intro h
    refine ⟨mem_maxSepProperCone_iff.mpr fun X hX => h (Or.inl hX),
      fun X hX => h (Or.inr hX)⟩
  · rintro ⟨hsep, hδ⟩ X (hX | hX)
    · exact mem_maxSepProperCone_iff.mp hsep hX
    · exact hδ X hX

/-- Whenever `δ ⊆ maxSepProperCone m n`, `hermUnit (m × n)` lies in the dual cone of
`intermediateSepCone m n δ`. -/
theorem hermUnit_mem_innerDual_intermediateSepCone {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {δ : Set (Matrix.HermFrobenius (m × n))}
    (hδ : δ ⊆ (maxSepProperCone m n : Set (Matrix.HermFrobenius (m × n)))) :
    hermUnit (m × n) ∈ ProperCone.innerDual
      (intermediateSepCone m n δ : Set (Matrix.HermFrobenius (m × n))) := by
  rw [mem_innerDual_intermediateSepCone_iff]
  refine ⟨hermPsdCone_le_maxSepProperCone m n (hermUnit_mem_hermPsdCone (m × n)), fun X hX => ?_⟩
  have hunit_sep : hermUnit (m × n) ∈ sepProperCone m n := by
    rw [← hermKronecker_unit, mem_sepProperCone_iff]
    exact hermKronecker_mem_sepConvexCone (hermUnit_mem_hermPsdCone m) (hermUnit_mem_hermPsdCone n)
  rw [real_inner_comm]
  exact mem_maxSepProperCone_iff.mp (hδ hX) hunit_sep

/-- Intermediate bipartite state-effect space $SEP + \delta_{NP}$ for any subset
`δ ⊆ maxSepProperCone m n`. -/
def intermediateSepTheory (m n : Type*) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (δ : Set (Matrix.HermFrobenius (m × n)))
    (hδ : δ ⊆ (maxSepProperCone m n : Set (Matrix.HermFrobenius (m × n)))) :
    StateEffectSpace (Matrix.HermFrobenius (m × n)) :=
  StateEffectSpace.ofProperCone (intermediateSepCone m n δ) (hermUnit (m × n))
    (hermUnit_mem_innerDual_intermediateSepCone hδ)

/-- State cone of `intermediateSepTheory m n δ hδ`. -/
@[simp]
theorem intermediateSepTheory_stateCone (m n : Type*) [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (δ : Set (Matrix.HermFrobenius (m × n)))
    (hδ : δ ⊆ (maxSepProperCone m n : Set (Matrix.HermFrobenius (m × n)))) :
    (intermediateSepTheory m n δ hδ).stateCone = intermediateSepCone m n δ := by
  rw [intermediateSepTheory, StateEffectSpace.ofProperCone_stateCone]

/-- Unit effect of `intermediateSepTheory m n δ hδ`. -/
@[simp]
theorem intermediateSepTheory_unit (m n : Type*) [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (δ : Set (Matrix.HermFrobenius (m × n)))
    (hδ : δ ⊆ (maxSepProperCone m n : Set (Matrix.HermFrobenius (m × n)))) :
    (intermediateSepTheory m n δ hδ).unit = hermUnit (m × n) := by
  rw [intermediateSepTheory, StateEffectSpace.ofProperCone_unit]

/-- Membership in the effect cone of `intermediateSepTheory m n δ hδ`. -/
theorem mem_intermediateSepTheory_effectCone_iff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {δ : Set (Matrix.HermFrobenius (m × n))}
    (hδ : δ ⊆ (maxSepProperCone m n : Set (Matrix.HermFrobenius (m × n))))
    {E : Matrix.HermFrobenius (m × n)} :
    E ∈ (intermediateSepTheory m n δ hδ).effectCone ↔
      E ∈ maxSepProperCone m n ∧ ∀ X ∈ δ, 0 ≤ ⟪X, E⟫_ℝ := by
  rw [intermediateSepTheory, StateEffectSpace.mem_ofProperCone_effectCone_iff,
    mem_innerDual_intermediateSepCone_iff]

/-- The separable state cone is contained in every intermediate cone `intermediateSepCone m n δ`. -/
theorem sepProperCone_le_intermediateSepCone (m n : Type*) [Fintype m] [Fintype n]
    (δ : Set (Matrix.HermFrobenius (m × n))) :
    (sepProperCone m n : Set (Matrix.HermFrobenius (m × n))) ⊆ intermediateSepCone m n δ := by
  intro X hX
  rw [SetLike.mem_coe, intermediateSepCone, ProperCone.mem_innerDual]
  intro Y hY
  rw [SetLike.mem_coe, ProperCone.mem_innerDual] at hY
  rw [real_inner_comm]
  exact hY (Or.inl hX)

/-- The adjoined state set `δ` is contained in `intermediateSepCone m n δ`. -/
theorem subset_intermediateSepCone (m n : Type*) [Fintype m] [Fintype n]
    (δ : Set (Matrix.HermFrobenius (m × n))) :
    δ ⊆ intermediateSepCone m n δ := by
  intro X hX
  rw [SetLike.mem_coe, intermediateSepCone, ProperCone.mem_innerDual]
  intro Y hY
  rw [SetLike.mem_coe, ProperCone.mem_innerDual] at hY
  rw [real_inner_comm]
  exact hY (Or.inr hX)

/-- Whenever `δ` consists of quantum states (`δ ⊆ hermPsdCone (m × n)`), the intermediate cone
`intermediateSepCone m n δ` lies inside the composite quantum state cone. -/
theorem intermediateSepCone_le_hermPsdCone {m n : Type*} [Fintype m] [Fintype n]
    {δ : Set (Matrix.HermFrobenius (m × n))}
    (hδ : δ ⊆ (ProperCone.hermPsdCone (m × n) : Set (Matrix.HermFrobenius (m × n)))) :
    (intermediateSepCone m n δ : Set (Matrix.HermFrobenius (m × n))) ⊆
      ProperCone.hermPsdCone (m × n) := by
  intro X hX
  rw [SetLike.mem_coe, ← quantum_stateCone_self_dual m n, ProperCone.mem_innerDual]
  intro Y hY
  rw [SetLike.mem_coe, intermediateSepCone, ProperCone.mem_innerDual] at hX
  refine hX ?_
  rw [SetLike.mem_coe, ProperCone.mem_innerDual]
  intro Z hZ
  have hZ_psd : Z ∈ ProperCone.hermPsdCone (m × n) := by
    rcases hZ with hZ | hZ
    · exact sepProperCone_le_hermPsdCone m n hZ
    · exact hδ hZ
  have hY_dual : Y ∈ ProperCone.innerDual
      (ProperCone.hermPsdCone (m × n) : Set (Matrix.HermFrobenius (m × n))) := by
    rw [quantum_stateCone_self_dual m n]
    exact hY
  exact ProperCone.mem_innerDual.mp hY_dual hZ_psd

/-- Whenever `δ ⊆ maxSepProperCone m n`, the intermediate cone `intermediateSepCone m n δ` lies
inside `maxSepProperCone m n`. -/
theorem intermediateSepCone_le_maxSepProperCone {m n : Type*} [Fintype m] [Fintype n]
    {δ : Set (Matrix.HermFrobenius (m × n))}
    (hδ : δ ⊆ (maxSepProperCone m n : Set (Matrix.HermFrobenius (m × n)))) :
    (intermediateSepCone m n δ : Set (Matrix.HermFrobenius (m × n))) ⊆
      maxSepProperCone m n := by
  intro X hX
  rw [SetLike.mem_coe, mem_maxSepProperCone_iff]
  intro Y hY
  rw [SetLike.mem_coe, intermediateSepCone, ProperCone.mem_innerDual] at hX
  refine hX ?_
  rw [SetLike.mem_coe, ProperCone.mem_innerDual]
  intro Z hZ
  rcases hZ with hZ | hZ
  · have hY_max : Y ∈ maxSepProperCone m n :=
      hermPsdCone_le_maxSepProperCone m n (sepProperCone_le_hermPsdCone m n hY)
    exact mem_maxSepProperCone_iff.mp hY_max hZ
  · rw [real_inner_comm]
    exact mem_maxSepProperCone_iff.mp (hδ hZ) hY

/-- Intermediate composite state cone $\overline{SEP} - \xi_{NP}$ obtained as the inner dual of
`sepProperCone m n ∪ δ_eff`, excluding states that pair negatively with an additional effect set
`δ_eff`. -/
def intermediateMaxSepCone (m n : Type*) [Fintype m] [Fintype n]
    (δ_eff : Set (Matrix.HermFrobenius (m × n))) :
    ProperCone ℝ (Matrix.HermFrobenius (m × n)) :=
  ProperCone.innerDual
    ((sepProperCone m n : Set (Matrix.HermFrobenius (m × n))) ∪ δ_eff)

/-- Membership in `intermediateMaxSepCone m n δ_eff`: operators in `maxSepProperCone m n` pairing
nonnegatively with every additional effect in `δ_eff`. -/
theorem mem_intermediateMaxSepCone_iff {m n : Type*} [Fintype m] [Fintype n]
    {δ_eff : Set (Matrix.HermFrobenius (m × n))} {X : Matrix.HermFrobenius (m × n)} :
    X ∈ intermediateMaxSepCone m n δ_eff ↔
      X ∈ maxSepProperCone m n ∧ ∀ E ∈ δ_eff, 0 ≤ ⟪E, X⟫_ℝ := by
  rw [intermediateMaxSepCone, ProperCone.mem_innerDual]
  constructor
  · intro h
    refine ⟨mem_maxSepProperCone_iff.mpr fun Y hY => h (Or.inl hY), fun E hE => h (Or.inr hE)⟩
  · rintro ⟨hmax, hδ⟩ Y (hY | hY)
    · exact mem_maxSepProperCone_iff.mp hmax hY
    · exact hδ Y hY

/-- `hermUnit (m × n)` always lies in the dual cone of `intermediateMaxSepCone m n δ_eff`. -/
theorem hermUnit_mem_innerDual_intermediateMaxSepCone (m n : Type*) [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (δ_eff : Set (Matrix.HermFrobenius (m × n))) :
    hermUnit (m × n) ∈ ProperCone.innerDual
      (intermediateMaxSepCone m n δ_eff : Set (Matrix.HermFrobenius (m × n))) := by
  rw [ProperCone.mem_innerDual]
  intro X hX
  rw [SetLike.mem_coe, mem_intermediateMaxSepCone_iff] at hX
  have hunit_sep : hermUnit (m × n) ∈ sepProperCone m n := by
    rw [← hermKronecker_unit, mem_sepProperCone_iff]
    exact hermKronecker_mem_sepConvexCone (hermUnit_mem_hermPsdCone m) (hermUnit_mem_hermPsdCone n)
  rw [real_inner_comm]
  exact mem_maxSepProperCone_iff.mp hX.1 hunit_sep

/-- Intermediate bipartite state-effect space $\overline{SEP} - \xi_{NP}$ obtained by adjoining
additional effects `δ_eff` to the effect cone and restricting states to `intermediateMaxSepCone m n
δ_eff`. -/
def intermediateMaxSepTheory (m n : Type*) [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (δ_eff : Set (Matrix.HermFrobenius (m × n))) :
    StateEffectSpace (Matrix.HermFrobenius (m × n)) :=
  StateEffectSpace.ofProperCone (intermediateMaxSepCone m n δ_eff) (hermUnit (m × n))
    (hermUnit_mem_innerDual_intermediateMaxSepCone m n δ_eff)

/-- State cone of `intermediateMaxSepTheory m n δ_eff`. -/
@[simp]
theorem intermediateMaxSepTheory_stateCone (m n : Type*) [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (δ_eff : Set (Matrix.HermFrobenius (m × n))) :
    (intermediateMaxSepTheory m n δ_eff).stateCone = intermediateMaxSepCone m n δ_eff := by
  rw [intermediateMaxSepTheory, StateEffectSpace.ofProperCone_stateCone]

/-- Unit effect of `intermediateMaxSepTheory m n δ_eff`. -/
@[simp]
theorem intermediateMaxSepTheory_unit (m n : Type*) [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (δ_eff : Set (Matrix.HermFrobenius (m × n))) :
    (intermediateMaxSepTheory m n δ_eff).unit = hermUnit (m × n) := by
  rw [intermediateMaxSepTheory, StateEffectSpace.ofProperCone_unit]

/-- Membership in the effect cone of `intermediateMaxSepTheory m n δ_eff`. -/
theorem mem_intermediateMaxSepTheory_effectCone_iff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {δ_eff : Set (Matrix.HermFrobenius (m × n))}
    {E : Matrix.HermFrobenius (m × n)} :
    E ∈ (intermediateMaxSepTheory m n δ_eff).effectCone ↔
      E ∈ ProperCone.innerDual
        (intermediateMaxSepCone m n δ_eff : Set (Matrix.HermFrobenius (m × n))) := by
  rw [intermediateMaxSepTheory, StateEffectSpace.mem_ofProperCone_effectCone_iff]

/-- Every intermediate cone `intermediateMaxSepCone m n δ_eff` is contained in
`maxSepProperCone m n`. -/
theorem intermediateMaxSepCone_le_maxSepProperCone (m n : Type*) [Fintype m] [Fintype n]
    (δ_eff : Set (Matrix.HermFrobenius (m × n))) :
    (intermediateMaxSepCone m n δ_eff : Set (Matrix.HermFrobenius (m × n))) ⊆
      maxSepProperCone m n := by
  intro X hX
  exact (mem_intermediateMaxSepCone_iff.mp hX).1

/-- Whenever `δ_eff ⊆ maxSepProperCone m n`, the separable state cone lies inside
`intermediateMaxSepCone m n δ_eff`. -/
theorem sepProperCone_le_intermediateMaxSepCone {m n : Type*} [Fintype m] [Fintype n]
    {δ_eff : Set (Matrix.HermFrobenius (m × n))}
    (hδ : δ_eff ⊆ (maxSepProperCone m n : Set (Matrix.HermFrobenius (m × n)))) :
    (sepProperCone m n : Set (Matrix.HermFrobenius (m × n))) ⊆
      intermediateMaxSepCone m n δ_eff := by
  intro X hX
  rw [SetLike.mem_coe, mem_intermediateMaxSepCone_iff]
  refine ⟨hermPsdCone_le_maxSepProperCone m n (sepProperCone_le_hermPsdCone m n hX),
    fun E hE => ?_⟩
  rw [real_inner_comm]
  exact mem_maxSepProperCone_iff.mp (hδ hE) hX

/-- Whenever `δ_eff` consists of quantum effects (`δ_eff ⊆ hermPsdCone (m × n)`), the composite
quantum state cone lies inside `intermediateMaxSepCone m n δ_eff`. -/
theorem hermPsdCone_le_intermediateMaxSepCone {m n : Type*} [Fintype m] [Fintype n]
    {δ_eff : Set (Matrix.HermFrobenius (m × n))}
    (hδ : δ_eff ⊆ (ProperCone.hermPsdCone (m × n) : Set (Matrix.HermFrobenius (m × n)))) :
    (ProperCone.hermPsdCone (m × n) : Set (Matrix.HermFrobenius (m × n))) ⊆
      intermediateMaxSepCone m n δ_eff := by
  intro X hX
  rw [SetLike.mem_coe, mem_intermediateMaxSepCone_iff]
  refine ⟨hermPsdCone_le_maxSepProperCone m n hX, fun E hE => ?_⟩
  have hX_dual : X ∈ ProperCone.innerDual
      (ProperCone.hermPsdCone (m × n) : Set (Matrix.HermFrobenius (m × n))) := by
    rw [quantum_stateCone_self_dual m n]
    exact hX
  exact ProperCone.mem_innerDual.mp hX_dual (hδ hE)

private lemma inner_sep_le_inner_hermUnit_of_maxSep
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {Y ρ : Matrix.HermFrobenius (m × n)}
    (hY : Y ∈ sepProperCone m n) (hρ : ρ ∈ maxSepProperCone m n)
    (hρ_norm : ⟪hermUnit (m × n), ρ⟫_ℝ = 1) :
    ⟪Y, ρ⟫_ℝ ≤ ⟪hermUnit (m × n), Y⟫_ℝ := by
  have hdom : ⟪hermUnit (m × n), Y⟫_ℝ • hermUnit (m × n) - Y ∈ sepProperCone m n := by
    rw [mem_sepProperCone_iff, sepConvexCone_def] at hY
    let K_cone : ConvexCone ℝ (Matrix.HermFrobenius (m × n)) := {
      carrier := {Z | ⟪hermUnit (m × n), Z⟫_ℝ • hermUnit (m × n) - Z ∈ sepProperCone m n}
      smul_mem' := fun c hc Z hZ => by
        dsimp only [Set.mem_ofPred_eq] at hZ ⊢
        have heq : ⟪hermUnit (m × n), c • Z⟫_ℝ • hermUnit (m × n) - c • Z =
            c • (⟪hermUnit (m × n), Z⟫_ℝ • hermUnit (m × n) - Z) := by
          rw [inner_smul_right, mul_smul, smul_sub]
        rw [heq]
        exact (sepProperCone m n).smul_mem hZ hc.le
      add_mem' := fun Z₁ hZ₁ Z₂ hZ₂ => by
        dsimp only [Set.mem_ofPred_eq] at hZ₁ hZ₂ ⊢
        have heq : ⟪hermUnit (m × n), Z₁ + Z₂⟫_ℝ • hermUnit (m × n) - (Z₁ + Z₂) =
            (⟪hermUnit (m × n), Z₁⟫_ℝ • hermUnit (m × n) - Z₁) +
              (⟪hermUnit (m × n), Z₂⟫_ℝ • hermUnit (m × n) - Z₂) := by
          rw [inner_add_right, add_smul]
          abel
        rw [heq]
        exact (sepProperCone m n).add_mem hZ₁ hZ₂
    }
    refine ConvexCone.hull_min (C := K_cone) ?_ hY
    rintro _ ⟨A, hA, B, hB, rfl⟩
    change ⟪hermUnit (m × n), hermKronecker A B⟫_ℝ • hermUnit (m × n) - hermKronecker A B ∈
      sepProperCone m n
    have hb_nonneg : 0 ≤ ⟪hermUnit n, B⟫_ℝ :=
      ProperCone.inner_nonneg_of_mem_hermPsdCone (hermUnit_mem_hermPsdCone n) hB
    have hA_dom : ⟪hermUnit m, A⟫_ℝ • hermUnit m - A ∈ ProperCone.hermPsdCone m :=
      inner_hermUnit_smul_sub_mem_hermPsdCone hA
    have hB_dom : ⟪hermUnit n, B⟫_ℝ • hermUnit n - B ∈ ProperCone.hermPsdCone n :=
      inner_hermUnit_smul_sub_mem_hermPsdCone hB
    have hsplit : ⟪hermUnit (m × n), hermKronecker A B⟫_ℝ • hermUnit (m × n) -
          hermKronecker A B =
        hermKronecker (⟪hermUnit m, A⟫_ℝ • hermUnit m - A)
          (⟪hermUnit n, B⟫_ℝ • hermUnit n) +
          hermKronecker A (⟪hermUnit n, B⟫_ℝ • hermUnit n - B) := by
      apply Matrix.HermFrobenius.toMatrix_injective
      rw [← hermKronecker_unit, inner_hermKronecker]
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [map_sub, map_add, map_smul, toMatrix_hermKronecker, toMatrix_hermUnit,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
        Complex.real_smul]
      push_cast
      ring
    rw [hsplit]
    exact (sepProperCone m n).add_mem
      (mem_sepProperCone_iff.mpr (hermKronecker_mem_sepConvexCone hA_dom
        ((ProperCone.hermPsdCone n).smul_mem (hermUnit_mem_hermPsdCone n) hb_nonneg)))
      (mem_sepProperCone_iff.mpr (hermKronecker_mem_sepConvexCone hA hB_dom))
  have hpair : 0 ≤ ⟪⟪hermUnit (m × n), Y⟫_ℝ • hermUnit (m × n) - Y, ρ⟫_ℝ :=
    mem_maxSepProperCone_iff.mp hρ hdom
  rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hρ_norm, mul_one, sub_nonneg] at hpair
  exact hpair

/-- The operational dimension of $\overline{SEP}$ (`maxSepTheory m n`) equals
`Fintype.card m * Fintype.card n`. -/
theorem maxSepTheory_hasOperationalDim (m n : Type*) [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] :
    (maxSepTheory m n).HasOperationalDim (Fintype.card m * Fintype.card n) := by
  classical
  rw [StateEffectSpace.hasOperationalDim_iff]
  let e : Fin (Fintype.card m * Fintype.card n) ≃ m × n :=
    (finCongr (Fintype.card_prod m n).symm).trans (Fintype.equivFin (m × n)).symm
  let ω : Fin (Fintype.card m * Fintype.card n) → Matrix.HermFrobenius (m × n) := fun k =>
    hermKronecker (hermBasisProj (e k).1) (hermBasisProj (e k).2)
  refine ⟨⟨ω, ?_⟩, fun N ρ hρ => ?_⟩
  · rw [StateEffectSpace.isDistinguishable_iff]
    refine ⟨fun k => ?_, ω, ?_, fun k l => ?_⟩
    · rw [StateEffectSpace.isNormalizedState_iff, maxSepTheory_stateCone, maxSepTheory_unit]
      refine ⟨hermPsdCone_le_maxSepProperCone m n
        (hermKronecker_mem_hermPsdCone
          (hermBasisProj_mem_hermPsdCone _) (hermBasisProj_mem_hermPsdCone _)), ?_⟩
      rw [← hermKronecker_unit, inner_hermKronecker, inner_hermUnit_hermBasisProj,
        inner_hermUnit_hermBasisProj, mul_one]
    · refine (maxSepTheory m n).isMeasurement_of_mem_effectCone_sum_eq (fun k => ?_) ?_
      · rw [mem_maxSepTheory_effectCone_iff]
        exact mem_sepProperCone_iff.mpr (hermKronecker_mem_sepConvexCone
          (hermBasisProj_mem_hermPsdCone _) (hermBasisProj_mem_hermPsdCone _))
      · rw [maxSepTheory_unit, ← hermKronecker_unit, ← sum_hermBasisProj_eq_hermUnit m,
          ← sum_hermBasisProj_eq_hermUnit n]
        refine (e.sum_comp (fun p : m × n =>
          hermKronecker (hermBasisProj p.1) (hermBasisProj p.2))).trans ?_
        apply Matrix.HermFrobenius.toMatrix_injective
        rw [Fintype.sum_prod_type]
        simp only [map_sum, toMatrix_hermKronecker]
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, toMatrix_hermBasisProj,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
    · by_cases hkl : k = l
      · subst hkl
        simp only [ω, inner_hermKronecker, inner_hermBasisProj_self, ↓reduceIte, mul_one]
      · have hne : e k ≠ e l := e.injective.ne hkl
        rcases not_and_or.mp (mt Prod.ext_iff.mpr hne) with h1 | h2
        · simp only [ω, inner_hermKronecker, inner_hermBasisProj_self, hkl, h1, ↓reduceIte,
            zero_mul]
        · simp only [ω, inner_hermKronecker, inner_hermBasisProj_self, hkl, h2, ↓reduceIte,
            mul_zero]
  · rw [StateEffectSpace.isDistinguishable_iff] at hρ
    obtain ⟨hρ_norm, E, hE_meas, hE_inner⟩ := hρ
    rw [StateEffectSpace.isMeasurement_iff] at hE_meas
    have hle : ∀ k : Fin N, (1 : ℝ) ≤ ⟪E k, hermUnit (m × n)⟫_ℝ := by
      intro k
      have hk_norm := (StateEffectSpace.isNormalizedState_iff _ _).mp (hρ_norm k)
      rw [maxSepTheory_stateCone, maxSepTheory_unit] at hk_norm
      have hEk : E k ∈ sepProperCone m n :=
        (mem_maxSepTheory_effectCone_iff (m := m) (n := n)).mp
          ((StateEffectSpace.isEffect_iff _ _).mp (hE_meas.1 k)).1
      have hkk : ⟪E k, ρ k⟫_ℝ = 1 := by simpa using hE_inner k k
      have hbound : ⟪E k, ρ k⟫_ℝ ≤ ⟪hermUnit (m × n), E k⟫_ℝ :=
        inner_sep_le_inner_hermUnit_of_maxSep hEk hk_norm.1 hk_norm.2
      rw [hkk, real_inner_comm] at hbound
      exact hbound
    have hsum_le : (N : ℝ) ≤ Fintype.card m * Fintype.card n := by
      calc
        (N : ℝ) = ∑ _k : Fin N, (1 : ℝ) := by simp
        _ ≤ ∑ k : Fin N, ⟪E k, hermUnit (m × n)⟫_ℝ := Finset.sum_le_sum fun k _ => hle k
        _ = ⟪∑ k : Fin N, E k, hermUnit (m × n)⟫_ℝ := (sum_inner _ _ _).symm
        _ = ⟪hermUnit (m × n), hermUnit (m × n)⟫_ℝ := by rw [← maxSepTheory_unit m n, hE_meas.2]
        _ = Fintype.card m * Fintype.card n := by
          rw [inner_hermUnit_self]
          simp [Fintype.card_prod]
    exact_mod_cast hsum_le

/-! ### 2. Pairwise distinguishability game $\mathcal{P}_D^{[n]}$ -/

/-- An unordered distinct-pair question $\mathbb{Q}(\eta, \eta')$ ($\eta \neq \eta'$) asked to Bob
in the pairwise distinguishability game, modeled as a 2-element subset of the message alphabet
`α`. -/
abbrev PairwiseQuestion (α : Type*) : Type _ :=
  {q : Finset α // q.card = 2}

/-- Construct the symmetric question $\mathbb{Q}(\eta, \eta')$ from distinct messages
`η ≠ η'`. -/
def mkPairwiseQuestion {α : Type*} [DecidableEq α] {η η' : α} (hne : η ≠ η') :
    PairwiseQuestion α :=
  ⟨{η, η'}, Finset.card_pair hne⟩

/-- Symmetry of $\mathbb{Q}(\eta, \eta')$: Bob receives only the unordered pair $\{\eta, \eta'\}$
without knowing which message was given to Alice. -/
theorem mkPairwiseQuestion_comm {α : Type*} [DecidableEq α] {η η' : α} (hne : η ≠ η') :
    mkPairwiseQuestion hne = mkPairwiseQuestion hne.symm := by
  apply Subtype.ext
  exact Finset.pair_comm η η'

/-- The total number of distinct questions $\mathbb{Q}(\eta, \eta')$ in the pairwise
distinguishability game on a finite alphabet `α` is $\binom{|\alpha|}{2}$. -/
theorem card_pairwiseQuestion (α : Type*) [Fintype α] :
    Fintype.card (PairwiseQuestion α) = (Fintype.card α).choose 2 := by
  classical
  let e : PairwiseQuestion α ≃ ↑((Finset.univ : Finset α).powersetCard 2) := {
    toFun := fun q => ⟨q.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ q.1, q.2⟩⟩
    invFun := fun q => ⟨q.1, (Finset.mem_powersetCard.mp q.2).2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

/-- A prepare-and-measure strategy for Alice and Bob in the pairwise distinguishability game over
system `S` and message set `α`: Alice encodes each message `η : α` into a normalized state
`encode η`, and upon receiving question `q : PairwiseQuestion α`, Bob performs a physical
measurement `measure q : q.1 → V` whose outcomes are the two candidate messages in `q.1`. -/
structure PairwiseGameStrategy {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S : StateEffectSpace V) (α : Type*) where
  /-- Alice's state-encoding map $\mathcal{E} : \alpha \to \Omega$. -/
  encode : α → V
  /-- Every encoded state is a normalized state of `S`. -/
  encode_norm : ∀ η : α, S.IsNormalizedState (encode η)
  /-- Bob's question-dependent measurement $M_q = \{e_{q, \eta}\}_{\eta \in q}$. -/
  measure : ∀ q : PairwiseQuestion α, q.1 → V
  /-- Every question measurement is a valid measurement of `S`. -/
  measure_valid : ∀ q : PairwiseQuestion α, S.IsMeasurement (measure q)

/-- A strategy wins the pairwise distinguishability game perfectly if for every question `q` and
every valid message `η ∈ q` given to Alice, Bob identifies `η` with certainty (probability `1`). -/
def PairwiseGameStrategy.IsWinning {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {S : StateEffectSpace V} {α : Type*} (strat : PairwiseGameStrategy S α) : Prop :=
  ∀ (q : PairwiseQuestion α) (η : q.1), ⟪strat.measure q η, strat.encode η.1⟫_ℝ = 1

/-- Perfect winnability of the pairwise distinguishability game for message alphabet `α` using
system `S`. -/
def CanWinPairwiseGame {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S : StateEffectSpace V) (α : Type*) : Prop :=
  ∃ strat : PairwiseGameStrategy S α, strat.IsWinning

/-- Perfect winnability of the $n$-message game $\mathcal{P}_D^{[n]}$ using system `S`. -/
def CanWinPairwiseGameN {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S : StateEffectSpace V) (n : ℕ) : Prop :=
  CanWinPairwiseGame S (Fin n)

/-- No-communication bound: if Alice's state does not depend on her message
(`∀ η₁ η₂, strat.encode η₁ = strat.encode η₂`), then for every distinct pair question
`q = {η, η'}`, Bob's average success probability over a uniform choice between `η` and `η'` is
identically `1 / 2`. -/
theorem noCommunication_avg_success_eq_half {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {S : StateEffectSpace V} {α : Type*} [DecidableEq α]
    (strat : PairwiseGameStrategy S α)
    (hconst : ∀ η₁ η₂ : α, strat.encode η₁ = strat.encode η₂)
    {η η' : α} (hne : η ≠ η') :
    let q := mkPairwiseQuestion hne
    ((1 : ℝ) / 2) * ⟪strat.measure q ⟨η, by simp [q, mkPairwiseQuestion]⟩, strat.encode η⟫_ℝ +
      ((1 : ℝ) / 2) * ⟪strat.measure q ⟨η', by simp [q, mkPairwiseQuestion]⟩, strat.encode η'⟫_ℝ =
      1 / 2 := by
  intro q
  have hmeas := (S.isMeasurement_iff (strat.measure q)).mp (strat.measure_valid q)
  have hnorm := (S.isNormalizedState_iff (strat.encode η)).mp (strat.encode_norm η)
  rw [← hconst η η']
  have hsum : (∑ x : q.1, strat.measure q x) =
      strat.measure q ⟨η, by simp [q, mkPairwiseQuestion]⟩ +
        strat.measure q ⟨η', by simp [q, mkPairwiseQuestion]⟩ := by
    have hq_eq : q.1 = {η, η'} := rfl
    have hη : η ∈ q.1 := by simp [hq_eq]
    have hη' : η' ∈ q.1 := by simp [hq_eq]
    change ∑ x ∈ q.1.attach, strat.measure q x =
      strat.measure q ⟨η, hη⟩ + strat.measure q ⟨η', hη'⟩
    have hattach : q.1.attach = {⟨η, hη⟩, ⟨η', hη'⟩} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        true_iff]
      have hx' := hx
      rw [hq_eq] at hx'
      simpa using hx'
    rw [hattach, Finset.sum_pair (fun h => hne (Subtype.mk.inj h))]
  have h1 : ⟪strat.measure q ⟨η, by simp [q, mkPairwiseQuestion]⟩ +
      strat.measure q ⟨η', by simp [q, mkPairwiseQuestion]⟩, strat.encode η⟫_ℝ = 1 := by
    rw [← hsum, hmeas.2, hnorm.2]
  rw [inner_add_left] at h1
  linarith

/-- Without message-dependent state encoding, no strategy can win the pairwise distinguishability
game perfectly on an alphabet with at least two distinct messages. -/
theorem not_isWinning_of_noCommunication {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {S : StateEffectSpace V} {α : Type*} [Nontrivial α]
    (strat : PairwiseGameStrategy S α)
    (hconst : ∀ η₁ η₂ : α, strat.encode η₁ = strat.encode η₂) :
    ¬ strat.IsWinning := by
  classical
  intro hwin
  obtain ⟨η, η', hne⟩ := exists_pair_ne α
  have hhalf := noCommunication_avg_success_eq_half strat hconst hne
  dsimp only at hhalf
  have h1 := hwin (mkPairwiseQuestion hne) ⟨η, by simp [mkPairwiseQuestion]⟩
  have h2 := hwin (mkPairwiseQuestion hne) ⟨η', by simp [mkPairwiseQuestion]⟩
  linarith

/-- Perfect winning of the pairwise distinguishability game on alphabet `α` using system `S` holds
if and only if there exists a family of normalized states `ω : α → V` in `S` that is pairwise
perfectly distinguishable. -/
theorem prop1_canWinPairwiseGame_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S : StateEffectSpace V) (α : Type*) :
    CanWinPairwiseGame S α ↔ ∃ ω : α → V, S.IsPairwiseDistinguishable ω := by
  classical
  constructor
  · rintro ⟨strat, hwin⟩
    refine ⟨strat.encode, (S.isPairwiseDistinguishable_iff strat.encode).mpr
      ⟨strat.encode_norm, fun η η' hne => ?_⟩⟩
    let q := mkPairwiseQuestion hne
    have hq_eq : q.1 = {η, η'} := rfl
    have hη : η ∈ q.1 := by simp [hq_eq]
    have hη' : η' ∈ q.1 := by simp [hq_eq]
    have hmeas := (S.isMeasurement_iff (strat.measure q)).mp (strat.measure_valid q)
    have hsum : strat.measure q ⟨η, hη⟩ + strat.measure q ⟨η', hη'⟩ = S.unit := by
      have hqsum : (∑ x : q.1, strat.measure q x) =
          strat.measure q ⟨η, hη⟩ + strat.measure q ⟨η', hη'⟩ := by
        change ∑ x ∈ q.1.attach, strat.measure q x = _
        have hattach : q.1.attach = {⟨η, hη⟩, ⟨η', hη'⟩} := by
          ext ⟨x, hx⟩
          simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton,
            Subtype.mk.injEq, true_iff]
          have hx' := hx
          rw [hq_eq] at hx'
          simpa using hx'
        rw [hattach, Finset.sum_pair (fun h => hne (Subtype.mk.inj h))]
      rw [← hqsum, hmeas.2]
    have h00 : ⟪strat.measure q ⟨η, hη⟩, strat.encode η⟫_ℝ = 1 := hwin q ⟨η, hη⟩
    have h11 : ⟪strat.measure q ⟨η', hη'⟩, strat.encode η'⟫_ℝ = 1 := hwin q ⟨η', hη'⟩
    have h01 : ⟪strat.measure q ⟨η, hη⟩, strat.encode η'⟫_ℝ = 0 := by
      have hu := ((S.isNormalizedState_iff _).mp (strat.encode_norm η')).2
      rw [← hsum, inner_add_left, h11] at hu
      linarith
    exact ⟨strat.measure q ⟨η, hη⟩, hmeas.1 ⟨η, hη⟩, h00, h01⟩
  · rintro ⟨ω, hω⟩
    obtain ⟨hnorm, hpair⟩ := (S.isPairwiseDistinguishable_iff ω).mp hω
    have hq_pair : ∀ q : PairwiseQuestion α, ∃ a b : α, a ≠ b ∧ q.1 = {a, b} :=
      fun q => Finset.card_eq_two.mp q.2
    choose qA qB hq_ne hq_eq using hq_pair
    choose qe hqe_eff hqe1 hqe0 using fun q => hpair (hq_ne q)
    let measure : ∀ q : PairwiseQuestion α, q.1 → V := fun q x =>
      if x.1 = qA q then qe q else S.unit - qe q
    have hmeasure_valid : ∀ q : PairwiseQuestion α, S.IsMeasurement (measure q) := fun q => by
      rw [S.isMeasurement_iff]
      refine ⟨fun x => ?_, ?_⟩
      · dsimp only [measure]
        split_ifs
        · exact hqe_eff q
        · exact (S.isEffect_unit_sub_iff (qe q)).mpr (hqe_eff q)
      · have ha : qA q ∈ q.1 := by rw [hq_eq q]; simp
        have hb : qB q ∈ q.1 := by rw [hq_eq q]; simp
        change ∑ x ∈ q.1.attach, measure q x = S.unit
        have hattach : q.1.attach = {⟨qA q, ha⟩, ⟨qB q, hb⟩} := by
          ext ⟨x, hx⟩
          simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton,
            Subtype.mk.injEq, true_iff]
          have hx' := hx
          rw [hq_eq q] at hx'
          simpa using hx'
        rw [hattach, Finset.sum_pair (fun h => (hq_ne q) (Subtype.mk.inj h))]
        dsimp only [measure]
        rw [ite_eq_left_iff.mpr fun h => absurd rfl h,
          ite_eq_right_iff.mpr fun h => absurd h.symm (hq_ne q), add_sub_cancel]
    refine ⟨⟨ω, hnorm, measure, hmeasure_valid⟩, fun q ⟨x, hx⟩ => ?_⟩
    dsimp only [measure]
    have hx_mem : x = qA q ∨ x = qB q := by
      have hx' := hx
      rw [hq_eq q] at hx'
      simpa using hx'
    rcases hx_mem with hxa | hxb
    · rw [ite_eq_left_iff.mpr fun h => absurd hxa h, hxa]
      exact hqe1 q
    · rw [ite_eq_right_iff.mpr fun h => absurd (hxb.symm.trans h) (hq_ne q).symm, hxb,
        inner_sub_left, ((S.isNormalizedState_iff _).mp (hnorm (qB q))).2, hqe0 q, sub_zero]

/-- Perfect winnability of the $n$-message game $\mathcal{P}_D^{[n]}$ using system `S` holds
if and only if `S` admits an $n$-element pairwise perfectly distinguishable state family. -/
theorem prop1_canWinPairwiseGameN_iff_exists_pairwiseDistinguishable
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S : StateEffectSpace V) (n : ℕ) :
    CanWinPairwiseGameN S n ↔ ∃ ω : Fin n → V, S.IsPairwiseDistinguishable ω :=
  prop1_canWinPairwiseGame_iff S (Fin n)

/-- When `S.HasInformationDim d`, the $n$-message pairwise distinguishability game
$\mathcal{P}_D^{[n]}$ can be won perfectly if and only if $n \le d$. -/
theorem prop1_canWinPairwiseGameN_iff_le_of_hasInformationDim
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {S : StateEffectSpace V} {d : ℕ} (hd : S.HasInformationDim d) (n : ℕ) :
    CanWinPairwiseGameN S n ↔ n ≤ d := by
  rw [prop1_canWinPairwiseGameN_iff_exists_pairwiseDistinguishable]
  rw [S.hasInformationDim_iff] at hd
  constructor
  · rintro ⟨ω, hω⟩
    exact hd.2 n ω hω
  · intro hle
    obtain ⟨ω₀, hω₀⟩ := hd.1
    exact ⟨fun i => ω₀ (Fin.castLE hle i), hω₀.comp_injective (Fin.castLE_injective hle)⟩

/-- If system `S` wins $\mathcal{P}_D^{[n]}$ perfectly and has finite information dimension
(bounded pairwise-distinguishable family sizes), then $n \le \mathcal{I}(S)$. -/
theorem prop1_le_informationDim_of_canWinPairwiseGameN
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {S : StateEffectSpace V} {n : ℕ}
    (hwin : CanWinPairwiseGameN S n)
    (hbdd : BddAbove {k : ℕ | ∃ ω : Fin k → V, S.IsPairwiseDistinguishable ω}) :
    n ≤ S.informationDim := by
  rw [StateEffectSpace.informationDim_def]
  exact le_csSup hbdd ((prop1_canWinPairwiseGameN_iff_exists_pairwiseDistinguishable S n).mp hwin)

/-! ### 3. Quantum multi-qubit communication threshold -/

/-- The composite quantum state-effect space of `k` qubits $(\mathbb{C}^2)^{\otimes k}$, modeled on
`Matrix.HermFrobenius (Fin k → Fin 2)`. -/
def nQubitQuantumTheory (k : ℕ) :
    StateEffectSpace (Matrix.HermFrobenius (Fin k → Fin 2)) :=
  quantumTheory (Fin k → Fin 2)

/-- Operational dimension of `k` qubits in quantum composition equals $2^k$. -/
theorem nQubitQuantumTheory_hasOperationalDim (k : ℕ) :
    (nQubitQuantumTheory k).HasOperationalDim (2 ^ k) := by
  have hcard : Fintype.card (Fin k → Fin 2) = 2 ^ k := by simp
  simpa [nQubitQuantumTheory, hcard] using quantumTheory_hasOperationalDim (Fin k → Fin 2)

/-- Information dimension of `k` qubits in quantum composition equals $2^k$. -/
theorem nQubitQuantumTheory_hasInformationDim (k : ℕ) :
    (nQubitQuantumTheory k).HasInformationDim (2 ^ k) := by
  have hcard : Fintype.card (Fin k → Fin 2) = 2 ^ k := by simp
  simpa [nQubitQuantumTheory, hcard] using quantumTheory_hasInformationDim (Fin k → Fin 2)

/-- Exact threshold for winning $\mathcal{P}_D^{[n]}$ with `k` qubits under quantum composition:
`CanWinPairwiseGameN (nQubitQuantumTheory k) n ↔ n ≤ 2 ^ k`. -/
theorem prop2_quantum_canWin_iff (k n : ℕ) :
    CanWinPairwiseGameN (nQubitQuantumTheory k) n ↔ n ≤ 2 ^ k :=
  prop1_canWinPairwiseGameN_iff_le_of_hasInformationDim (nQubitQuantumTheory_hasInformationDim k) n

/-- For $n > 2^k$, the $n$-message pairwise distinguishability game $\mathcal{P}_D^{[n]}$ cannot
be won perfectly with `k` qubits communicated under quantum composition. -/
theorem prop2_quantum_cannot_win_gt_two_pow {k n : ℕ} (hn : 2 ^ k < n) :
    ¬ CanWinPairwiseGameN (nQubitQuantumTheory k) n := by
  rw [prop2_quantum_canWin_iff]
  omega

end Papers.arxiv_2107_08675
