module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daryus Chandra, Marcello Caleffi, Angela
   Sara Cacciapuoti, "The Entanglement-Assisted Communication Capacity over Quantum
   Trajectories", arXiv:2110.08078 (v2), https://arxiv.org/abs/2110.08078. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08078.PauliSuperdense
public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import TauCeti.Probability.ProbabilityMassFunction.Finite

import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Entanglement-Assisted Capacity of Single Pauli and Depolarizing Channels

This module formalizes Section III.C of `arXiv:2110.08078v2` under standard Lean axioms:

1. **Symmetric classical capacity reduction (Definition 3, Eqs. 10–12)**:
   `infoCapacity_eq_logb_card_add_sum_of_symmetric`, proving that for any discrete memoryless
   channel with row-invariant conditional entropy whose uniform input yields a uniform output,
   `PMF.uniformFintype` achieves `InformationTheory.infoCapacity` and reduces it to
   $\log_2 |Y| + \sum_{y \in Y} W(y \mid x_0) \log_2 W(y \mid x_0)$.
2. **General Pauli superdense coding capacity (Eq. 19)**:
   `pauliEAClassicalCapacity`, `pauliSuperdenseDiscreteChannel`,
   `infoCapacity_pauliSuperdenseDiscreteChannel`, and `PMF.uniformFintype (Fin 4)` optimality.
3. **Bit-marginal channels and depolarizing benchmark (Eqs. 13–18, Fig. 4(b), Remark 2)**:
   bit-marginal binary symmetric channels (`pauliBit0DiscreteChannel`, `pauliBit1DiscreteChannel`),
   single-qubit depolarizing channel (`depolarizingProb`, `depolarizingChannel`), symbol-based
   vs. bit-based vs. unassisted capacities (`depolarizingSymbolEACapacity`,
   `depolarizingBitEACapacity`, `depolarizingUnassistedCapacity`), strict inter-bit correlation
   gap `depolarizingBitEACapacity_lt_depolarizingSymbolEACapacity`, and the fully-depolarizing
   vanishing point `p = 3 / 4`.

## Main declarations

- `Papers.arxiv_2110_08078.infoCapacity_eq_logb_card_add_sum_of_symmetric`.
- `Papers.arxiv_2110_08078.pauliEAClassicalCapacity`,
  `Papers.arxiv_2110_08078.pauliSuperdenseDiscreteChannel`,
  `Papers.arxiv_2110_08078.infoCapacity_pauliSuperdenseDiscreteChannel`,
  `Papers.arxiv_2110_08078.pauliBit0DiscreteChannel`,
  `Papers.arxiv_2110_08078.pauliBit1DiscreteChannel`.
- `Papers.arxiv_2110_08078.depolarizingProb`,
  `Papers.arxiv_2110_08078.depolarizingChannel`,
  `Papers.arxiv_2110_08078.depolarizingSymbolEACapacity`,
  `Papers.arxiv_2110_08078.depolarizingBitEACapacity`,
  `Papers.arxiv_2110_08078.depolarizingUnassistedCapacity`,
  `Papers.arxiv_2110_08078.depolarizingBitEACapacity_lt_depolarizingSymbolEACapacity`,
  `Papers.arxiv_2110_08078.depolarizingChannel_three_fourths`.

## Source correspondence

In `main.tex` (Section III.C, lines 200–289):
- Definition 3, Eqs. (10)–(12): `InformationTheory.isGreatest_range_channelMutualInfo`,
  `infoCapacity_eq_logb_card_add_sum_of_symmetric`.
- Eq. (19) (``): `pauliEAClassicalCapacity`,
  `pauliSuperdenseDiscreteChannel`, `infoCapacity_pauliSuperdenseDiscreteChannel`.
- Eqs. (13)–(16), Fig. 4(a): `depolarizingProb`, `depolarizingChannel`,
  `extendedPauliChannel_depolarizingProb_bellDensity_zero`,
  `pauliSuperdenseTransition_depolarizingProb`, `depolarizingSymbolEACapacity`.
- Eq. (17), Fig. 4(b): `pauliBit0DiscreteChannel`, `pauliBit1DiscreteChannel`,
  `depolarizingBitEACapacity`, `depolarizingBitEACapacity_eq_sum_bit_infoCapacity`.
- Eq. (18): `depolarizingUnassistedCapacity`, `depolarizingBitEACapacity_eq_two_mul_unassisted`,
  `depolarizingUnassistedCapacity_eq_infoCapacity_bsc`.
- Remark 2: `depolarizingBitEACapacity_le_depolarizingSymbolEACapacity`,
  `depolarizingBitEACapacity_lt_depolarizingSymbolEACapacity`.
- Fully-depolarizing point $p = 0.75$ (lines 281–282):
  `depolarizingSymbolEACapacity_three_fourths`, `depolarizingBitEACapacity_three_fourths`,
  `depolarizingUnassistedCapacity_three_fourths`, `depolarizingChannel_three_fourths`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2110_08078

section SymmetricChannelReduction

private lemma log_two_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)

private lemma log_four_div_log_two : Real.log (4 : ℝ) / Real.log (2 : ℝ) = 2 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, Real.log_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ log_two_pos.ne']

/-- Upper bound for any discrete channel with constant conditional output entropy:
$I(\mu, W) \le \log_2 |Y| - H_{\mathbb{R}}(W(x_0)) / \log 2$. -/
theorem channelMutualInfo_le_of_const_entropy {X Y : Type*} [Fintype X] [Fintype Y]
    (W : InformationTheory.DiscreteChannel X Y) (x₀ : X)
    (hconst : ∀ x : X, InformationTheory.pmfShannonEntropyReal (W x) =
      InformationTheory.pmfShannonEntropyReal (W x₀)) (μ : PMF X) :
    InformationTheory.channelMutualInfo μ W ≤
      Real.logb 2 (Fintype.card Y) -
        InformationTheory.pmfShannonEntropyReal (W x₀) / Real.log 2 := by
  rw [InformationTheory.channelMutualInfo_def]
  have hcond : (∑ x : X, (μ x).toReal * InformationTheory.pmfShannonEntropyReal (W x)) =
      InformationTheory.pmfShannonEntropyReal (W x₀) := by
    simp_rw [hconst, ← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul]
  have hout := InformationTheory.pmfShannonEntropyReal_le_log_card
    (InformationTheory.channelOutputPMF μ W)
  rw [hcond, sub_div, Real.logb]
  have hdiv : InformationTheory.pmfShannonEntropyReal (InformationTheory.channelOutputPMF μ W) /
      Real.log 2 ≤ Real.log (Fintype.card Y) / Real.log 2 :=
    div_le_div_of_nonneg_right hout log_two_pos.le
  linarith

/-- Symmetric single-letter channel capacity formula: if a discrete channel `W` has constant
conditional output entropy across inputs and `PMF.uniformFintype X` induces `PMF.uniformFintype Y`
on the output, then `PMF.uniformFintype X` achieves `infoCapacity W` and
$C(W) = \log_2 |Y| + \sum_{y \in Y} W(y \mid x_0) \log_2 W(y \mid x_0)$. -/
theorem infoCapacity_eq_logb_card_add_sum_of_symmetric {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] (W : InformationTheory.DiscreteChannel X Y) (x₀ : X)
    (hconst : ∀ x : X, InformationTheory.pmfShannonEntropyReal (W x) =
      InformationTheory.pmfShannonEntropyReal (W x₀))
    (hunif : InformationTheory.channelOutputPMF (PMF.uniformFintype X) W =
      PMF.uniformFintype Y) :
    InformationTheory.infoCapacity W =
        Real.logb 2 (Fintype.card Y) + ∑ y : Y, (W x₀ y).toReal * Real.logb 2 (W x₀ y).toReal ∧
      PMF.uniformFintype X ∈ InformationTheory.optimalInputSet W := by
  have hunif_mi : InformationTheory.channelMutualInfo (PMF.uniformFintype X) W =
      Real.logb 2 (Fintype.card Y) + ∑ y : Y, (W x₀ y).toReal * Real.logb 2 (W x₀ y).toReal := by
    rw [InformationTheory.channelMutualInfo_def]
    have hcond : (∑ x : X, (PMF.uniformFintype X x).toReal *
        InformationTheory.pmfShannonEntropyReal (W x)) =
        InformationTheory.pmfShannonEntropyReal (W x₀) := by
      simp_rw [hconst, ← Finset.sum_mul, (PMF.uniformFintype X).sum_toReal_eq_one, one_mul]
    have hent_out : InformationTheory.pmfShannonEntropyReal
        (InformationTheory.channelOutputPMF (PMF.uniformFintype X) W) =
        Real.log (Fintype.card Y) := by
      rw [hunif]
      exact (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Y)).mpr
        rfl
    rw [hcond, hent_out, sub_div, ← Real.logb]
    have hsum : InformationTheory.pmfShannonEntropyReal (W x₀) / Real.log 2 =
        -(∑ y : Y, (W x₀ y).toReal * Real.logb 2 (W x₀ y).toReal) := by
      rw [InformationTheory.pmfShannonEntropyReal_def, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [Real.logb, Real.negMulLog_def]; ring
    linarith
  have hsum_neg : -(InformationTheory.pmfShannonEntropyReal (W x₀) / Real.log 2) =
      ∑ y : Y, (W x₀ y).toReal * Real.logb 2 (W x₀ y).toReal := by
    rw [InformationTheory.pmfShannonEntropyReal_def, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [Real.logb, Real.negMulLog_def]; ring
  have hcap : InformationTheory.infoCapacity W =
      Real.logb 2 (Fintype.card Y) + ∑ y : Y, (W x₀ y).toReal * Real.logb 2 (W x₀ y).toReal := by
    refine le_antisymm ?_ ?_
    · rw [InformationTheory.infoCapacity_def]
      refine csSup_le ⟨_, ⟨PMF.uniformFintype X, rfl⟩⟩ fun _ ⟨μ, hμ⟩ ↦ ?_
      have hle := channelMutualInfo_le_of_const_entropy W x₀ hconst μ
      linarith [hμ, hsum_neg]
    · rw [← hunif_mi]
      exact InformationTheory.channelMutualInfo_le_infoCapacity (PMF.uniformFintype X) W
  refine ⟨hcap, ?_⟩
  rw [InformationTheory.mem_optimalInputSet_iff, hunif_mi, hcap]

end SymmetricChannelReduction

section PauliEACapacity

/-- Closed-form entanglement-assisted classical communication capacity
$C_E(p) = 2 + p_0 \log_2 p_0 + p_1 \log_2 p_1 + p_2 \log_2 p_2 + p_3 \log_2 p_3$. -/
def pauliEAClassicalCapacity (p : Fin 4 → ℝ) : ℝ :=
  2 + (p 0 * Real.logb 2 (p 0) + p 1 * Real.logb 2 (p 1) +
    p 2 * Real.logb 2 (p 2) + p 3 * Real.logb 2 (p 3))

/-- Definitional unfolding of `pauliEAClassicalCapacity`. -/
lemma pauliEAClassicalCapacity_def (p : Fin 4 → ℝ) :
    pauliEAClassicalCapacity p =
      2 + (p 0 * Real.logb 2 (p 0) + p 1 * Real.logb 2 (p 1) +
        p 2 * Real.logb 2 (p 2) + p 3 * Real.logb 2 (p 3)) := by rfl

/-- Summation representation $C_E(p) = 2 + \sum_{i=0}^3 p_i \log_2 p_i$. -/
theorem pauliEAClassicalCapacity_eq_sum (p : Fin 4 → ℝ) :
    pauliEAClassicalCapacity p = 2 + ∑ i : Fin 4, p i * Real.logb 2 (p i) := by
  rw [pauliEAClassicalCapacity_def, Fin.sum_univ_four]

/-- Representation of `pauliEAClassicalCapacity p` in terms of `Real.negMulLog`. -/
theorem pauliEAClassicalCapacity_eq_sub_sum_negMulLog (p : Fin 4 → ℝ) :
    pauliEAClassicalCapacity p = 2 - (∑ i : Fin 4, Real.negMulLog (p i)) / Real.log 2 := by
  rw [pauliEAClassicalCapacity_eq_sum, Finset.sum_div]
  have hsum : (∑ i : Fin 4, p i * Real.logb 2 (p i)) =
      -(∑ i : Fin 4, Real.negMulLog (p i) / Real.log 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Real.logb, Real.negMulLog_def]; ring
  linarith

/-- Quaternary discrete memoryless channel `DiscreteChannel (Fin 4) (Fin 4)` induced by quantum
superdense coding over a Pauli channel with probability distribution `p`. -/
def pauliSuperdenseDiscreteChannel (p : Fin 4 → ℝ) (hp : IsPauliProb p) :
    InformationTheory.DiscreteChannel (Fin 4) (Fin 4) :=
  fun x ↦ PMF.ofFintype
    (fun y : Fin 4 ↦ ENNReal.ofReal (pauliSuperdenseTransition p x y)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ pauliSuperdenseTransition_nonneg hp x y,
        sum_pauliSuperdenseTransition_right, hp.sum_eq_one, ENNReal.ofReal_one])

/-- Definitional unfolding of `pauliSuperdenseDiscreteChannel`. -/
lemma pauliSuperdenseDiscreteChannel_def (p : Fin 4 → ℝ) (hp : IsPauliProb p) :
    pauliSuperdenseDiscreteChannel p hp = fun x ↦ PMF.ofFintype
      (fun y : Fin 4 ↦ ENNReal.ofReal (pauliSuperdenseTransition p x y)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ pauliSuperdenseTransition_nonneg hp x y,
          sum_pauliSuperdenseTransition_right, hp.sum_eq_one, ENNReal.ofReal_one]) := by rfl

/-- Pointwise evaluation of `pauliSuperdenseDiscreteChannel p hp x y`. -/
@[simp, grind =] theorem pauliSuperdenseDiscreteChannel_apply (p : Fin 4 → ℝ) (hp : IsPauliProb p)
    (x y : Fin 4) : pauliSuperdenseDiscreteChannel p hp x y =
      ENNReal.ofReal (pauliSuperdenseTransition p x y) := by rfl

/-- Real-valued pointwise transition probability of `pauliSuperdenseDiscreteChannel p hp`. -/
theorem toReal_pauliSuperdenseDiscreteChannel_apply (p : Fin 4 → ℝ)
    (hp : IsPauliProb p) (x y : Fin 4) :
    (pauliSuperdenseDiscreteChannel p hp x y).toReal = pauliSuperdenseTransition p x y := by
  rw [pauliSuperdenseDiscreteChannel_apply,
    ENNReal.toReal_ofReal (pauliSuperdenseTransition_nonneg hp x y)]

/-- Every input symbol $x \in \mathrm{Fin}\,4$ of `pauliSuperdenseDiscreteChannel p hp` has the
same conditional output Shannon entropy $\sum_{i=0}^3 -p_i \log p_i$. -/
theorem pmfShannonEntropyReal_pauliSuperdenseDiscreteChannel_apply (p : Fin 4 → ℝ)
    (hp : IsPauliProb p) (x : Fin 4) :
    InformationTheory.pmfShannonEntropyReal (pauliSuperdenseDiscreteChannel p hp x) =
      ∑ i : Fin 4, Real.negMulLog (p i) := by
  rw [InformationTheory.pmfShannonEntropyReal_def]
  simp_rw [toReal_pauliSuperdenseDiscreteChannel_apply]
  exact sum_pauliSuperdenseTransition_comp Real.negMulLog p x

/-- Uniform input `PMF.uniformFintype (Fin 4)` produces uniform output across
`pauliSuperdenseDiscreteChannel p hp`. -/
@[simp, grind =]
theorem channelOutputPMF_uniformFintype_pauliSuperdenseDiscreteChannel (p : Fin 4 → ℝ)
    (hp : IsPauliProb p) : InformationTheory.channelOutputPMF (PMF.uniformFintype (Fin 4))
        (pauliSuperdenseDiscreteChannel p hp) = PMF.uniformFintype (Fin 4) := by
  ext y
  apply (ENNReal.toReal_eq_toReal_iff'
    ((InformationTheory.channelOutputPMF _ _).apply_ne_top y)
    ((PMF.uniformFintype (Fin 4)).apply_ne_top y)).mp
  rw [InformationTheory.toReal_channelOutputPMF_apply]
  simp_rw [toReal_pauliSuperdenseDiscreteChannel_apply, PMF.uniformFintype_apply,
    Fintype.card_fin, ← Finset.mul_sum, sum_pauliSuperdenseTransition_left, hp.sum_eq_one, mul_one]

/-- The Shannon channel capacity `InformationTheory.infoCapacity` of `pauliSuperdenseDiscreteChannel
p hp` equals `pauliEAClassicalCapacity p`. -/
@[simp, grind =]
theorem infoCapacity_pauliSuperdenseDiscreteChannel (p : Fin 4 → ℝ) (hp : IsPauliProb p) :
    InformationTheory.infoCapacity (pauliSuperdenseDiscreteChannel p hp) =
      pauliEAClassicalCapacity p := by
  have ⟨hcap, _⟩ := infoCapacity_eq_logb_card_add_sum_of_symmetric
    (pauliSuperdenseDiscreteChannel p hp) (0 : Fin 4)
    (fun x ↦ by
      rw [pmfShannonEntropyReal_pauliSuperdenseDiscreteChannel_apply,
        pmfShannonEntropyReal_pauliSuperdenseDiscreteChannel_apply])
    (channelOutputPMF_uniformFintype_pauliSuperdenseDiscreteChannel p hp)
  rw [hcap, Fintype.card_fin, Nat.cast_ofNat, Real.logb, log_four_div_log_two,
    pauliEAClassicalCapacity_eq_sum]
  congr 1
  simp_rw [toReal_pauliSuperdenseDiscreteChannel_apply]
  exact sum_pauliSuperdenseTransition_comp (fun t ↦ t * Real.logb 2 t) p 0

/-- `PMF.uniformFintype (Fin 4)` is a capacity-achieving input distribution for
`pauliSuperdenseDiscreteChannel p hp`. -/
theorem uniformFintype_mem_optimalInputSet_pauliSuperdenseDiscreteChannel (p : Fin 4 → ℝ)
    (hp : IsPauliProb p) : PMF.uniformFintype (Fin 4) ∈
      InformationTheory.optimalInputSet (pauliSuperdenseDiscreteChannel p hp) :=
  (infoCapacity_eq_logb_card_add_sum_of_symmetric (pauliSuperdenseDiscreteChannel p hp) (0 : Fin 4)
    (fun x ↦ by
      rw [pmfShannonEntropyReal_pauliSuperdenseDiscreteChannel_apply,
        pmfShannonEntropyReal_pauliSuperdenseDiscreteChannel_apply])
    (channelOutputPMF_uniformFintype_pauliSuperdenseDiscreteChannel p hp)).2

/-- Under `IsPauliProb p`, `pauliEAClassicalCapacity p` is nonnegative ($0 \le C_E(p)$). -/
theorem IsPauliProb.pauliEAClassicalCapacity_nonneg {p : Fin 4 → ℝ} (hp : IsPauliProb p) :
    0 ≤ pauliEAClassicalCapacity p := by
  rw [← infoCapacity_pauliSuperdenseDiscreteChannel p hp]
  exact InformationTheory.infoCapacity_nonneg _

/-- Under `IsPauliProb p`, `pauliEAClassicalCapacity p` is at most $2$ bits ($C_E(p) \le 2$). -/
theorem IsPauliProb.pauliEAClassicalCapacity_le_two {p : Fin 4 → ℝ} (hp : IsPauliProb p) :
    pauliEAClassicalCapacity p ≤ 2 := by
  rw [← infoCapacity_pauliSuperdenseDiscreteChannel p hp]
  refine (InformationTheory.infoCapacity_le_logb_card_left _).trans_eq ?_
  rw [Fintype.card_fin, Nat.cast_ofNat, Real.logb, log_four_div_log_two]

end PauliEACapacity

section BitMarginalChannels

private lemma pauli_bit0_sum_nonneg {p : Fin 4 → ℝ} (hp : IsPauliProb p) (b₀ b₁ y₀ : Bool) :
    0 ≤ ∑ y₁ : Bool, pauliSuperdenseTransition p (bellOfBits b₀ b₁) (bellOfBits y₀ y₁) :=
  Finset.sum_nonneg fun _ _ ↦ pauliSuperdenseTransition_nonneg hp _ _

private lemma pauli_bit0_sum_eq_one {p : Fin 4 → ℝ} (hp : IsPauliProb p) (b₀ b₁ : Bool) :
    (∑ y₀ : Bool,
      ∑ y₁ : Bool, pauliSuperdenseTransition p (bellOfBits b₀ b₁) (bellOfBits y₀ y₁)) = 1 := by
  simp_rw [sum_pauliSuperdenseTransition_bellOfBits_fst, Fintype.sum_bool]
  cases b₀ <;> simp <;> linarith [hp.sum_four]

private lemma pauli_bit1_sum_nonneg {p : Fin 4 → ℝ} (hp : IsPauliProb p) (b₀ b₁ y₁ : Bool) :
    0 ≤ ∑ y₀ : Bool, pauliSuperdenseTransition p (bellOfBits b₀ b₁) (bellOfBits y₀ y₁) :=
  Finset.sum_nonneg fun _ _ ↦ pauliSuperdenseTransition_nonneg hp _ _

private lemma pauli_bit1_sum_eq_one {p : Fin 4 → ℝ} (hp : IsPauliProb p) (b₀ b₁ : Bool) :
    (∑ y₁ : Bool,
      ∑ y₀ : Bool, pauliSuperdenseTransition p (bellOfBits b₀ b₁) (bellOfBits y₀ y₁)) = 1 := by
  simp_rw [sum_pauliSuperdenseTransition_bellOfBits_snd, Fintype.sum_bool]
  cases b₁ <;> simp <;> linarith [hp.sum_four]

/-- Marginal binary discrete channel on the first superdense bit $b_0 \in \mathrm{Bool}$ with the
second bit fixed at `b₁`. -/
def pauliBit0DiscreteChannel (p : Fin 4 → ℝ) (hp : IsPauliProb p) (b₁ : Bool) :
    InformationTheory.DiscreteChannel Bool Bool :=
  fun b₀ ↦ PMF.ofFintype
    (fun y₀ : Bool ↦ ENNReal.ofReal
      (∑ y₁ : Bool, pauliSuperdenseTransition p (bellOfBits b₀ b₁) (bellOfBits y₀ y₁)))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun y₀ _ ↦ pauli_bit0_sum_nonneg hp b₀ b₁ y₀,
        pauli_bit0_sum_eq_one hp b₀ b₁, ENNReal.ofReal_one])

/-- Marginal binary discrete channel on the second superdense bit $b_1 \in \mathrm{Bool}$ with the
first bit fixed at `b₀`. -/
def pauliBit1DiscreteChannel (p : Fin 4 → ℝ) (hp : IsPauliProb p) (b₀ : Bool) :
    InformationTheory.DiscreteChannel Bool Bool :=
  fun b₁ ↦ PMF.ofFintype
    (fun y₁ : Bool ↦ ENNReal.ofReal
      (∑ y₀ : Bool, pauliSuperdenseTransition p (bellOfBits b₀ b₁) (bellOfBits y₀ y₁)))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun y₁ _ ↦ pauli_bit1_sum_nonneg hp b₀ b₁ y₁,
        pauli_bit1_sum_eq_one hp b₀ b₁, ENNReal.ofReal_one])

/-- For every Pauli distribution `p`, `pauliBit0DiscreteChannel p hp b₁` equals the binary
symmetric channel $\mathrm{BSC}(p_2 + p_3)$. -/
theorem pauliBit0DiscreteChannel_eq_binarySymmetricChannel (p : Fin 4 → ℝ) (hp : IsPauliProb p)
    (b₁ : Bool) :
    pauliBit0DiscreteChannel p hp b₁ =
      InformationTheory.binarySymmetricChannel (p 2 + p 3)
        (add_nonneg (hp.nonneg 2) (hp.nonneg 3))
        (by linarith [hp.sum_four, hp.nonneg 0, hp.nonneg 1]) := by
  funext b₀; ext y₀
  change ENNReal.ofReal (∑ y₁ : Bool,
    pauliSuperdenseTransition p (bellOfBits b₀ b₁) (bellOfBits y₀ y₁)) = _
  rw [sum_pauliSuperdenseTransition_bellOfBits_fst, InformationTheory.binarySymmetricChannel_apply]
  have h01 : p 0 + p 1 = 1 - (p 2 + p 3) := by linarith [hp.sum_four]
  rw [h01]

/-- For every Pauli distribution `p`, `pauliBit1DiscreteChannel p hp b₀` equals the binary
symmetric channel $\mathrm{BSC}(p_1 + p_2)$. -/
theorem pauliBit1DiscreteChannel_eq_binarySymmetricChannel (p : Fin 4 → ℝ) (hp : IsPauliProb p)
    (b₀ : Bool) :
    pauliBit1DiscreteChannel p hp b₀ =
      InformationTheory.binarySymmetricChannel (p 1 + p 2)
        (add_nonneg (hp.nonneg 1) (hp.nonneg 2))
        (by linarith [hp.sum_four, hp.nonneg 0, hp.nonneg 3]) := by
  funext b₁; ext y₁
  change ENNReal.ofReal (∑ y₀ : Bool,
    pauliSuperdenseTransition p (bellOfBits b₀ b₁) (bellOfBits y₀ y₁)) = _
  rw [sum_pauliSuperdenseTransition_bellOfBits_snd, InformationTheory.binarySymmetricChannel_apply]
  have h03 : p 0 + p 3 = 1 - (p 1 + p 2) := by linarith [hp.sum_four]
  rw [h03]

end BitMarginalChannels

section DepolarizingSingleChannel

/-- Four-component Pauli probability vector $(1 - p, p / 3, p / 3, p / 3)$ of a single-qubit
depolarizing channel. -/
def depolarizingProb (p : ℝ) : Fin 4 → ℝ := ![1 - p, p / 3, p / 3, p / 3]

/-- Definitional unfolding of `depolarizingProb`. -/
lemma depolarizingProb_def (p : ℝ) : depolarizingProb p = ![1 - p, p / 3, p / 3, p / 3] := by rfl

/-- `depolarizingProb p 0 = 1 - p`. -/
@[simp, grind =] theorem depolarizingProb_zero (p : ℝ) : depolarizingProb p 0 = 1 - p := by rfl

/-- `depolarizingProb p 1 = p / 3`. -/
@[simp, grind =] theorem depolarizingProb_one (p : ℝ) : depolarizingProb p 1 = p / 3 := by rfl

/-- `depolarizingProb p 2 = p / 3`. -/
@[simp, grind =] theorem depolarizingProb_two (p : ℝ) : depolarizingProb p 2 = p / 3 := by rfl

/-- `depolarizingProb p 3 = p / 3`. -/
@[simp, grind =] theorem depolarizingProb_three (p : ℝ) : depolarizingProb p 3 = p / 3 := by rfl

/-- Pointwise evaluation of `depolarizingProb p i` as `if i = 0 then 1 - p else p / 3`. -/
theorem depolarizingProb_apply (p : ℝ) (i : Fin 4) :
    depolarizingProb p i = if i = 0 then 1 - p else p / 3 := by fin_cases i <;> rfl

/-- For $p \in [0, 1]$, `depolarizingProb p` satisfies `IsPauliProb`. -/
theorem isPauliProb_depolarizingProb {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsPauliProb (depolarizingProb p) := by
  rw [isPauliProb_iff]
  refine ⟨fun i ↦ by fin_cases i <;> simp <;> linarith, ?_⟩
  rw [Fin.sum_univ_four]; simp; ring

/-- Single-qubit quantum depolarizing channel
$\mathcal{N}_p(\rho) = (1 - p)\rho + \frac{p}{3}(X\rho X + Y\rho Y + Z\rho Z)$. -/
def depolarizingChannel (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliChannel (depolarizingProb p) ρ

/-- Definitional unfolding of `depolarizingChannel`. -/
lemma depolarizingChannel_def (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    depolarizingChannel p ρ = pauliChannel (depolarizingProb p) ρ := by rfl

/-- Explicit expansion of `depolarizingChannel p ρ`. -/
theorem depolarizingChannel_eq (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    depolarizingChannel p ρ =
      ((1 - p : ℝ) : ℂ) • ρ + ((p / 3 : ℝ) : ℂ) •
        (pauliMatrix 1 * ρ * pauliMatrix 1 + pauliMatrix 2 * ρ * pauliMatrix 2 +
          pauliMatrix 3 * ρ * pauliMatrix 3) := by
  rw [depolarizingChannel_def, pauliChannel_eq_four_sum]; simp [smul_add, add_assoc]

/-- Action of the extended single-qubit depolarizing channel on `bellDensity 0`. -/
theorem extendedPauliChannel_depolarizingProb_bellDensity_zero (p : ℝ) :
    extendedPauliChannel (depolarizingProb p) (bellDensity 0) =
      ((1 - p : ℝ) : ℂ) • bellDensity 0 + ((p / 3 : ℝ) : ℂ) • bellDensity 1 +
        ((p / 3 : ℝ) : ℂ) • bellDensity 3 + ((p / 3 : ℝ) : ℂ) • bellDensity 2 := by
  rw [extendedPauliChannel_bellDensity_zero]
  simp only [depolarizingProb_zero, depolarizingProb_one, depolarizingProb_two,
    depolarizingProb_three]
  abel

/-- Quaternary transition probabilities of superdense coding over the single-qubit depolarizing
channel: $P(y \mid x) = 1 - p$ for $y = x$ and $p / 3$ for $y \ne x$. -/
theorem pauliSuperdenseTransition_depolarizingProb (p : ℝ) (x y : Fin 4) :
    pauliSuperdenseTransition (depolarizingProb p) x y = if y = x then 1 - p else p / 3 := by
  rw [pauliSuperdenseTransition_apply, depolarizingProb_apply]
  simp only [bellPauliSource_eq_zero_iff]

/-- Symbol-based entanglement-assisted classical communication capacity
$C_{E, s}(p) = 2 + (1 - p)\log_2(1 - p) + p \log_2(p / 3)$. -/
def depolarizingSymbolEACapacity (p : ℝ) : ℝ :=
  2 + (1 - p) * Real.logb 2 (1 - p) + p * Real.logb 2 (p / 3)

/-- Definitional unfolding of `depolarizingSymbolEACapacity`. -/
lemma depolarizingSymbolEACapacity_def (p : ℝ) :
    depolarizingSymbolEACapacity p =
      2 + (1 - p) * Real.logb 2 (1 - p) + p * Real.logb 2 (p / 3) := by rfl

/-- Specializing `pauliEAClassicalCapacity` to `depolarizingProb p` yields
`depolarizingSymbolEACapacity p`. -/
@[simp, grind =] theorem pauliEAClassicalCapacity_depolarizingProb (p : ℝ) :
    pauliEAClassicalCapacity (depolarizingProb p) = depolarizingSymbolEACapacity p := by
  rw [pauliEAClassicalCapacity_def, depolarizingSymbolEACapacity_def]
  simp only [depolarizingProb_zero, depolarizingProb_one, depolarizingProb_two,
    depolarizingProb_three]
  ring

/-- Bit-based entanglement-assisted classical communication capacity
$C_{E, b}(p) = 2 + \left(2 - \frac{4p}{3}\right)\log_2\!\left(1 - \frac{2p}{3}\right) +
\frac{4p}{3}\log_2\!\left(\frac{2p}{3}\right)$. -/
def depolarizingBitEACapacity (p : ℝ) : ℝ :=
  2 + (2 - 4 * p / 3) * Real.logb 2 (1 - 2 * p / 3) + (4 * p / 3) * Real.logb 2 (2 * p / 3)

/-- Definitional unfolding of `depolarizingBitEACapacity`. -/
lemma depolarizingBitEACapacity_def (p : ℝ) :
    depolarizingBitEACapacity p =
      2 + (2 - 4 * p / 3) * Real.logb 2 (1 - 2 * p / 3) +
        (4 * p / 3) * Real.logb 2 (2 * p / 3) := by rfl

/-- Unassisted classical communication capacity
$C(p) = 1 + \left(1 - \frac{2p}{3}\right)\log_2\!\left(1 - \frac{2p}{3}\right) +
\frac{2p}{3}\log_2\!\left(\frac{2p}{3}\right)$. -/
def depolarizingUnassistedCapacity (p : ℝ) : ℝ :=
  1 + (1 - 2 * p / 3) * Real.logb 2 (1 - 2 * p / 3) + (2 * p / 3) * Real.logb 2 (2 * p / 3)

/-- Definitional unfolding of `depolarizingUnassistedCapacity`. -/
lemma depolarizingUnassistedCapacity_def (p : ℝ) :
    depolarizingUnassistedCapacity p =
      1 + (1 - 2 * p / 3) * Real.logb 2 (1 - 2 * p / 3) +
        (2 * p / 3) * Real.logb 2 (2 * p / 3) := by rfl

/-- $C_{E, b}(p) = 2 C(p)$. -/
theorem depolarizingBitEACapacity_eq_two_mul_unassisted (p : ℝ) :
    depolarizingBitEACapacity p = 2 * depolarizingUnassistedCapacity p := by
  rw [depolarizingBitEACapacity_def, depolarizingUnassistedCapacity_def]; ring

/-- $C(p) = C_{E, b}(p) / 2$. -/
theorem depolarizingUnassistedCapacity_eq_half_bit (p : ℝ) :
    depolarizingUnassistedCapacity p = depolarizingBitEACapacity p / 2 := by
  rw [depolarizingBitEACapacity_eq_two_mul_unassisted]; ring

/-- For $p \in [0, 1]$, `depolarizingUnassistedCapacity p` equals the Shannon capacity of a binary
symmetric channel with crossover probability $2p / 3$. -/
theorem depolarizingUnassistedCapacity_eq_infoCapacity_bsc {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    depolarizingUnassistedCapacity p = InformationTheory.infoCapacity
        (InformationTheory.binarySymmetricChannel (2 * p / 3) (by linarith) (by linarith)) := by
  rw [InformationTheory.infoCapacity_binarySymmetricChannel, Real.qaryEntropyBase_eq_logb,
    depolarizingUnassistedCapacity_def]
  norm_num; ring

/-- For $p \in [0, 1]$, `depolarizingBitEACapacity p` equals the sum of the Shannon capacities of
the two bit-marginal channels `pauliBit0DiscreteChannel` and `pauliBit1DiscreteChannel`. -/
theorem depolarizingBitEACapacity_eq_sum_bit_infoCapacity {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (b₀ b₁ : Bool) :
    depolarizingBitEACapacity p =
      InformationTheory.infoCapacity
          (pauliBit0DiscreteChannel (depolarizingProb p) (isPauliProb_depolarizingProb hp0 hp1)
            b₁) +
        InformationTheory.infoCapacity
          (pauliBit1DiscreteChannel (depolarizingProb p) (isPauliProb_depolarizingProb hp0 hp1)
            b₀) := by
  have hp := isPauliProb_depolarizingProb hp0 hp1
  rw [pauliBit0DiscreteChannel_eq_binarySymmetricChannel,
    pauliBit1DiscreteChannel_eq_binarySymmetricChannel]
  have h12 : depolarizingProb p 1 + depolarizingProb p 2 = 2 * p / 3 := by
    simp only [depolarizingProb_one, depolarizingProb_two]; ring
  have h23 : depolarizingProb p 2 + depolarizingProb p 3 = 2 * p / 3 := by
    simp only [depolarizingProb_two, depolarizingProb_three]; ring
  have hb0 : InformationTheory.infoCapacity (InformationTheory.binarySymmetricChannel
      (depolarizingProb p 2 + depolarizingProb p 3)
      (add_nonneg (hp.nonneg 2) (hp.nonneg 3))
      (by linarith [hp.sum_four, hp.nonneg 0, hp.nonneg 1])) =
      depolarizingUnassistedCapacity p := by
    rw [InformationTheory.infoCapacity_binarySymmetricChannel, h23,
      ← InformationTheory.infoCapacity_binarySymmetricChannel (2 * p / 3)
        (by linarith) (by linarith),
      ← depolarizingUnassistedCapacity_eq_infoCapacity_bsc hp0 hp1]
  have hb1 : InformationTheory.infoCapacity (InformationTheory.binarySymmetricChannel
      (depolarizingProb p 1 + depolarizingProb p 2)
      (add_nonneg (hp.nonneg 1) (hp.nonneg 2))
      (by linarith [hp.sum_four, hp.nonneg 0, hp.nonneg 3])) =
      depolarizingUnassistedCapacity p := by
    rw [InformationTheory.infoCapacity_binarySymmetricChannel, h12,
      ← InformationTheory.infoCapacity_binarySymmetricChannel (2 * p / 3)
        (by linarith) (by linarith),
      ← depolarizingUnassistedCapacity_eq_infoCapacity_bsc hp0 hp1]
  rw [hb0, hb1, depolarizingBitEACapacity_eq_two_mul_unassisted]; ring

private lemma depolarizing_kl_decomposition {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (depolarizingSymbolEACapacity p - depolarizingBitEACapacity p) * Real.log 2 =
      ((1 - p) * Real.log (1 - p) - (1 - p) * Real.log ((1 - 2 * p / 3) ^ 2) -
          ((1 - p) - (1 - 2 * p / 3) ^ 2)) + 2 * ((p / 3) * Real.log (p / 3) -
          (p / 3) * Real.log ((1 - 2 * p / 3) * (2 * p / 3)) -
          (p / 3 - (1 - 2 * p / 3) * (2 * p / 3))) +
        ((p / 3) * Real.log (p / 3) - (p / 3) * Real.log ((2 * p / 3) ^ 2) -
          (p / 3 - (2 * p / 3) ^ 2)) := by
  have ⟨h1, h2⟩ : 0 < 1 - 2 * p / 3 ∧ 0 < 2 * p / 3 := ⟨by linarith, by linarith⟩
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := log_two_pos.ne'
  rw [depolarizingSymbolEACapacity_def, depolarizingBitEACapacity_def,
    Real.log_pow, Real.log_pow, Real.log_mul h1.ne' h2.ne']
  simp only [Real.logb, Nat.cast_ofNat]
  generalize Real.log (1 - p) = L0, Real.log (p / 3) = L1,
    Real.log (1 - 2 * p / 3) = L2, Real.log (2 * p / 3) = L3
  field_simp [hlog2]; ring

/-- Inter-bit correlation inequality: for all $p \in [0, 1]$,
$C_{E, b}(p) \le C_{E, s}(p)$. -/
theorem depolarizingBitEACapacity_le_depolarizingSymbolEACapacity {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : depolarizingBitEACapacity p ≤ depolarizingSymbolEACapacity p := by
  rcases hp0.eq_or_lt with rfl | hp0_pos
  · simp [depolarizingBitEACapacity_def, depolarizingSymbolEACapacity_def]
  have ⟨h1, h2⟩ : 0 < 1 - 2 * p / 3 ∧ 0 < 2 * p / 3 := ⟨by linarith, by linarith⟩
  have hk0 := Real.sub_le_mul_log_sub_mul_log (a := 1 - p) (b := (1 - 2 * p / 3) ^ 2)
    (by linarith) (by positivity) (fun h ↦ False.elim ((pow_pos h1 2).ne' h))
  have hk1 := Real.sub_le_mul_log_sub_mul_log (a := p / 3)
    (b := (1 - 2 * p / 3) * (2 * p / 3))
    (by linarith) (by positivity) (fun h ↦ False.elim ((mul_pos h1 h2).ne' h))
  have hk3 := Real.sub_le_mul_log_sub_mul_log (a := p / 3) (b := (2 * p / 3) ^ 2)
    (by linarith) (by positivity) (fun h ↦ False.elim ((pow_pos h2 2).ne' h))
  have hprod : 0 ≤ (depolarizingSymbolEACapacity p - depolarizingBitEACapacity p) *
      Real.log 2 := by
    rw [depolarizing_kl_decomposition hp0_pos hp1]; linarith
  have hsub : 0 ≤ depolarizingSymbolEACapacity p - depolarizingBitEACapacity p :=
    nonneg_of_mul_nonneg_left hprod log_two_pos
  linarith

/-- For all $p \in [0, 1]$, $2 C(p) \le C_{E, s}(p)$. -/
theorem two_mul_depolarizingUnassistedCapacity_le_depolarizingSymbolEACapacity {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    2 * depolarizingUnassistedCapacity p ≤ depolarizingSymbolEACapacity p := by
  rw [← depolarizingBitEACapacity_eq_two_mul_unassisted]
  exact depolarizingBitEACapacity_le_depolarizingSymbolEACapacity hp0 hp1

/-- Strict inter-bit correlation inequality: for every $p \in (0, 1]$ with $p \ne 3 / 4$,
$C_{E, b}(p) < C_{E, s}(p)$. -/
theorem depolarizingBitEACapacity_lt_depolarizingSymbolEACapacity {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) (hp34 : p ≠ 3 / 4) :
    depolarizingBitEACapacity p < depolarizingSymbolEACapacity p := by
  have ⟨h1, h2⟩ : 0 < 1 - 2 * p / 3 ∧ 0 < 2 * p / 3 := ⟨by linarith, by linarith⟩
  have hk0 := Real.sub_le_mul_log_sub_mul_log (a := 1 - p) (b := (1 - 2 * p / 3) ^ 2)
    (by linarith) (by positivity) (fun h ↦ False.elim ((pow_pos h1 2).ne' h))
  have hk1 := Real.sub_le_mul_log_sub_mul_log (a := p / 3)
    (b := (1 - 2 * p / 3) * (2 * p / 3))
    (by linarith) (by positivity) (fun h ↦ False.elim ((mul_pos h1 h2).ne' h))
  have hk3 := TauCeti.sq_sqrt_sub_sqrt_le_mul_log_sub_mul_log_sub
    (a := (2 * p / 3) ^ 2) (u := p / 3) (pow_pos h2 2) (by linarith)
  have hk3' : (Real.sqrt (p / 3) - Real.sqrt ((2 * p / 3) ^ 2)) ^ 2 ≤
      (p / 3) * Real.log (p / 3) - (p / 3) * Real.log ((2 * p / 3) ^ 2) -
        (p / 3 - (2 * p / 3) ^ 2) := by
    have hmul : (2 * p / 3) ^ 2 * Real.log ((2 * p / 3) ^ 2) +
        (p / 3 - (2 * p / 3) ^ 2) * (Real.log ((2 * p / 3) ^ 2) + 1) =
        (p / 3) * Real.log ((2 * p / 3) ^ 2) + (p / 3 - (2 * p / 3) ^ 2) := by ring
    linarith
  have hne : Real.sqrt (p / 3) - Real.sqrt ((2 * p / 3) ^ 2) ≠ 0 := by
    intro h; have hsq := congrArg (fun x : ℝ ↦ x ^ 2) (sub_eq_zero.mp h)
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity)] at hsq
    have hp_eq : p * (4 * p - 3) = 0 := by linarith
    rcases mul_eq_zero.mp hp_eq with rfl | h34
    · exact hp0.ne' rfl
    · exact hp34 (by linarith)
  have hpos_sq : 0 < (Real.sqrt (p / 3) - Real.sqrt ((2 * p / 3) ^ 2)) ^ 2 :=
    sq_pos_of_ne_zero hne
  have hprod : 0 < (depolarizingSymbolEACapacity p - depolarizingBitEACapacity p) *
      Real.log 2 := by
    rw [depolarizing_kl_decomposition hp0 hp1]; linarith
  have hsub : 0 < depolarizingSymbolEACapacity p - depolarizingBitEACapacity p :=
    pos_of_mul_pos_left hprod log_two_pos.le
  linarith

private lemma logb_two_one_fourth : Real.logb 2 (1 / 4 : ℝ) = -2 := by
  rw [Real.logb, show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num, Real.log_inv,
    Real.log_pow, Nat.cast_ofNat]
  field_simp [log_two_pos.ne']

private lemma logb_two_one_half : Real.logb 2 (1 / 2 : ℝ) = -1 := by
  rw [Real.logb, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv,
    neg_div_self log_two_pos.ne']

/-- At the fully-depolarizing point $p = 3 / 4$, $C_{E, s}(3 / 4) = 0$. -/
@[simp, grind =] theorem depolarizingSymbolEACapacity_three_fourths :
    depolarizingSymbolEACapacity (3 / 4) = 0 := by
  rw [depolarizingSymbolEACapacity_def, show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num,
    show (3 / 4 : ℝ) / 3 = 1 / 4 by norm_num, logb_two_one_fourth]
  norm_num

/-- At the fully-depolarizing point $p = 3 / 4$, $C_{E, b}(3 / 4) = 0$. -/
@[simp, grind =] theorem depolarizingBitEACapacity_three_fourths :
    depolarizingBitEACapacity (3 / 4) = 0 := by
  rw [depolarizingBitEACapacity_def, show (1 : ℝ) - 2 * (3 / 4) / 3 = 1 / 2 by norm_num,
    show (2 : ℝ) * (3 / 4) / 3 = 1 / 2 by norm_num, logb_two_one_half]
  norm_num

/-- At the fully-depolarizing point $p = 3 / 4$, $C(3 / 4) = 0$. -/
@[simp, grind =] theorem depolarizingUnassistedCapacity_three_fourths :
    depolarizingUnassistedCapacity (3 / 4) = 0 := by
  rw [depolarizingUnassistedCapacity_eq_half_bit, depolarizingBitEACapacity_three_fourths,
    zero_div]

/-- At $p = 3 / 4$, `depolarizingChannel (3 / 4) ρ` equals $\frac{1}{2}\,\mathrm{tr}(\rho)\,I_2$. -/
theorem depolarizingChannel_three_fourths_eq_trace_smul (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    depolarizingChannel (3 / 4) ρ = ((1 / 2 : ℂ) * ρ.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hprob : ∀ i : Fin 4, (depolarizingProb (3 / 4) i : ℂ) = (1 / 4 : ℂ) := fun i ↦ by
    fin_cases i <;> simp <;> norm_num
  rw [depolarizingChannel_def, pauliChannel_def]
  simp_rw [hprob, ← Finset.smul_sum, sum_pauliMatrix_mul_mul, smul_smul]; congr 1; ring

/-- At $p = 3 / 4$, `depolarizingChannel (3 / 4) ρ` maps every unit-trace matrix $\rho$ to
$\frac{1}{2} I_2$. -/
theorem depolarizingChannel_three_fourths {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.trace = 1) :
    depolarizingChannel (3 / 4) ρ = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [depolarizingChannel_three_fourths_eq_trace_smul, hρ, mul_one]

end DepolarizingSingleChannel

end Papers.arxiv_2110_08078
end
