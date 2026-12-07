module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill Ivanov, Rüdiger Urbanke, "On the
   efficiency of polar-like decoding for symmetric codes", arXiv:2104.06084 (v4),
   https://arxiv.org/abs/2104.06084. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Converse
public import Papers.arxiv_2104_06084.Derivatives

import PaperLib.InformationTheory.Entropy.Conditional
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# List-Decoding Efficiency Bound for Symmetric Codes

This module formalizes binary memoryless symmetric (BMS) channels, Arıkan's single-step channel
transformations $W^{(-)}$ and $W^{(+)}$, equality between uniform-input mutual information and
information capacity for BMS channels, Fano's list-decoding converse inequality, and the
non-asymptotic and asymptotic exponential list-size lower bounds for successive-cancellation list
decoding when all partial-derivative codes have rate strictly above $I(W^{(-)})$.

## Main declarations

* `IsBMSChannel`, `isBMSChannel_def`, `isBMSChannel_iff`,
  `isBMSChannel_binarySymmetricChannel`.
* `arikanMinus`, `arikanMinus_def`, `arikanMinus_apply`, `arikanPlus`, `arikanPlus_def`,
  `arikanPlus_apply`, `IsBMSChannel.arikanMinus`, `IsBMSChannel.arikanPlus`.
* `symChannelMutualInfo`, `symChannelMutualInfo_def`,
  `symChannelMutualInfo_eq_infoCapacity_of_isBMS`.
* `codeRate`, `codeRate_def`, `codeRate_nonneg`, `codeRate_le_one`.
* `ListDecoder`, `avgListError`, `avgListError_def`, `avgListError_nonneg`,
  `avgListError_le_one`, `coordAvgListError`, `coordAvgListError_def`,
  `coordAvgListError_nonneg`, `coordAvgListError_le_one`, `coordAvgListError_fin_eq`.
* `fano_list_decoding_converse`, `ListDecoder.fano_converse`,
  `fano_list_decoding_converse_coord`.
* `prop_expl_nonasymptotic`, `prop_expl`, `exists_nondegenerate_listDecoder`,
  `exists_prop_expl_witness`.

## Source correspondence

* `background.tex` (Section II-D: BMS channels and Arıkan channel
  transformations $W^{(-)}$ and $W^{(+)}$; Section II-E, Proposition 1 ``:
  non-asymptotic and asymptotic $L = 2^{\Omega(n)}$ list-size lower bounds).

## Formalization notes

In `background.tex` (``), the proof writes the
exponent in the intermediate list-size bound with the parent block length $n = 2^m$ rather than
the half-length $2^{m-1}$ of $\mathcal{C}^{(\mathbf{e}_i)}$. The non-asymptotic theorem
`prop_expl_nonasymptotic` proves the sharp half-length bound with factor $2^{m-1}$, which still
implies the asymptotic $L = 2^{\Omega(n)}$ lower bound `prop_expl`.
-/

@[expose] public section

noncomputable section

open Finset Submodule
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2104_06084

/-! ### 1. BMS channels, Arıkan channel transforms, and symmetric capacity -/

section BMSAndArikan

private lemma sum_zmod_two {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    (∑ x : ZMod 2, f x) = f 0 + f 1 := by
  have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [hu, Finset.sum_pair (by decide)]

/-- A binary-input discrete channel `W : ZMod 2 → PMF Y` is a binary memoryless symmetric (BMS)
channel if there exists an output involution `σ : Equiv.Perm Y` (`σ ∘ σ = id`) such that
`W 1 (σ y) = W 0 y` for every `y : Y`. -/
def IsBMSChannel {Y : Type*} (W : InformationTheory.DiscreteChannel (ZMod 2) Y) : Prop :=
  ∃ σ : Equiv.Perm Y, σ ∘ σ = id ∧ ∀ y : Y, W 1 (σ y) = W 0 y

/-- Definitional unfolding of `IsBMSChannel`. -/
theorem isBMSChannel_def {Y : Type*} (W : InformationTheory.DiscreteChannel (ZMod 2) Y) :
    IsBMSChannel W = (∃ σ : Equiv.Perm Y, σ ∘ σ = id ∧ ∀ y : Y, W 1 (σ y) = W 0 y) :=
  rfl

/-- Equivalence characterization of `IsBMSChannel`. -/
@[simp, grind =]
theorem isBMSChannel_iff {Y : Type*} {W : InformationTheory.DiscreteChannel (ZMod 2) Y} :
    IsBMSChannel W ↔ ∃ σ : Equiv.Perm Y, σ ∘ σ = id ∧ ∀ y : Y, W 1 (σ y) = W 0 y :=
  Iff.rfl

private lemma isBMSChannel_apply_zero_inv {Y : Type*}
    {W : InformationTheory.DiscreteChannel (ZMod 2) Y} {σ : Equiv.Perm Y}
    (hσσ : σ ∘ σ = id) (hWσ : ∀ y : Y, W 1 (σ y) = W 0 y) (y : Y) :
    W 0 (σ y) = W 1 y := by
  have hinv : σ (σ y) = y := congrFun hσσ y
  calc
    W 0 (σ y) = W 1 (σ (σ y)) := (hWσ (σ y)).symm
    _ = W 1 y := by rw [hinv]

private lemma isBMSChannel_apply_add_one {Y : Type*}
    {W : InformationTheory.DiscreteChannel (ZMod 2) Y} {σ : Equiv.Perm Y}
    (hσσ : σ ∘ σ = id) (hWσ : ∀ y : Y, W 1 (σ y) = W 0 y) (x : ZMod 2) (y : Y) :
    W (x + 1) (σ y) = W x y := by
  fin_cases x
  · have h01 : (0 : ZMod 2) + 1 = 1 := by decide
    change W ((0 : ZMod 2) + 1) (σ y) = W 0 y
    rw [h01, hWσ y]
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    change W ((1 : ZMod 2) + 1) (σ y) = W 1 y
    rw [h11, isBMSChannel_apply_zero_inv hσσ hWσ y]

/-- Precomposing `InformationTheory.binarySymmetricChannel ε hε0 hε1` with `decide (· = 1)`
yields a BMS channel on `ZMod 2`. -/
theorem isBMSChannel_binarySymmetricChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsBMSChannel (fun x : ZMod 2 ↦
      InformationTheory.binarySymmetricChannel ε hε0 hε1 (decide (x = 1))) := by
  let σ : Equiv.Perm Bool :=
    { toFun := Bool.not
      invFun := Bool.not
      left_inv := Bool.not_not
      right_inv := Bool.not_not }
  refine ⟨σ, funext Bool.not_not, fun y ↦ ?_⟩
  cases y <;> simp [σ, InformationTheory.binarySymmetricChannel_apply]

/-- Arıkan's minus channel transformation $W^{(-)} : \mathbb{F}_2 \to \mathrm{PMF}(Y \times Y)$,
sending `u₀` to the joint distribution of `(y₀, y₁)` obtained from independent uses of `W` at
`u₀ + u₁` and `u₁` for a uniform bit `u₁`. -/
def arikanMinus {Y : Type*} (W : InformationTheory.DiscreteChannel (ZMod 2) Y) :
    InformationTheory.DiscreteChannel (ZMod 2) (Y × Y) :=
  fun u₀ ↦ (PMF.uniformFintype (ZMod 2)).bind fun u₁ ↦
    (W (u₀ + u₁)).bind fun y₀ ↦ (W u₁).map fun y₁ ↦ (y₀, y₁)

/-- Definitional unfolding of `arikanMinus`. -/
theorem arikanMinus_def {Y : Type*} (W : InformationTheory.DiscreteChannel (ZMod 2) Y) :
    arikanMinus W = fun u₀ ↦ (PMF.uniformFintype (ZMod 2)).bind fun u₁ ↦
      (W (u₀ + u₁)).bind fun y₀ ↦ (W u₁).map fun y₁ ↦ (y₀, y₁) :=
  rfl

/-- Pointwise transition probability formula for `arikanMinus W`. -/
@[simp, grind =]
theorem arikanMinus_apply {Y : Type*} (W : InformationTheory.DiscreteChannel (ZMod 2) Y)
    (u₀ : ZMod 2) (y₀ y₁ : Y) :
    arikanMinus W u₀ (y₀, y₁) =
      (1 / 2 : ℝ≥0∞) * ∑ u₁ : ZMod 2, W (u₀ + u₁) y₀ * W u₁ y₁ := by
  classical
  have hinner : ∀ (u₁ : ZMod 2) (y₀' : Y),
      ((W u₁).map fun y₁' ↦ (y₀', y₁')) (y₀, y₁) = if y₀' = y₀ then W u₁ y₁ else 0 := by
    intro u₁ y₀'
    rw [PMF.map_apply]
    by_cases hy : y₀' = y₀
    · subst hy
      rw [tsum_eq_single y₁]
      · simp
      · intro y₁' hy₁'
        simp [Ne.symm hy₁']
    · rw [tsum_eq_zero_iff.mpr]
      · simp [hy]
      · intro y₁'
        simp [Ne.symm hy]
  have hmid : ∀ u₁ : ZMod 2,
      ((W (u₀ + u₁)).bind fun y₀' ↦ (W u₁).map fun y₁' ↦ (y₀', y₁')) (y₀, y₁) =
        W (u₀ + u₁) y₀ * W u₁ y₁ := by
    intro u₁
    rw [PMF.bind_apply]
    simp_rw [hinner u₁]
    rw [tsum_eq_single y₀]
    · simp
    · intro y₀' hy₀'
      simp [hy₀']
  rw [arikanMinus_def, PMF.bind_apply]
  simp_rw [hmid]
  rw [tsum_fintype]
  have hunif : ∀ u₁ : ZMod 2, PMF.uniformFintype (ZMod 2) u₁ = (1 / 2 : ℝ≥0∞) := by
    intro u₁
    rw [PMF.uniformFintype_apply, ZMod.card, Nat.cast_ofNat, one_div]
  simp_rw [hunif, ← Finset.mul_sum]

/-- Arıkan's plus channel transformation $W^{(+)} : \mathbb{F}_2 \to
\mathrm{PMF}((Y \times Y) \times \mathbb{F}_2)$, sending `u₁` to the joint distribution of
`((y₀, y₁), u₀)` obtained from independent uses of `W` at `u₀ + u₁` and `u₁` for a uniform bit
`u₀`. -/
def arikanPlus {Y : Type*} (W : InformationTheory.DiscreteChannel (ZMod 2) Y) :
    InformationTheory.DiscreteChannel (ZMod 2) ((Y × Y) × ZMod 2) :=
  fun u₁ ↦ (PMF.uniformFintype (ZMod 2)).bind fun u₀ ↦
    (W (u₀ + u₁)).bind fun y₀ ↦ (W u₁).map fun y₁ ↦ ((y₀, y₁), u₀)

/-- Definitional unfolding of `arikanPlus`. -/
theorem arikanPlus_def {Y : Type*} (W : InformationTheory.DiscreteChannel (ZMod 2) Y) :
    arikanPlus W = fun u₁ ↦ (PMF.uniformFintype (ZMod 2)).bind fun u₀ ↦
      (W (u₀ + u₁)).bind fun y₀ ↦ (W u₁).map fun y₁ ↦ ((y₀, y₁), u₀) :=
  rfl

/-- Pointwise transition probability formula for `arikanPlus W`. -/
@[simp, grind =]
theorem arikanPlus_apply {Y : Type*} (W : InformationTheory.DiscreteChannel (ZMod 2) Y)
    (u₁ : ZMod 2) (y₀ y₁ : Y) (u₀ : ZMod 2) :
    arikanPlus W u₁ ((y₀, y₁), u₀) = (1 / 2 : ℝ≥0∞) * (W (u₀ + u₁) y₀ * W u₁ y₁) := by
  classical
  have hinner : ∀ (u₀' : ZMod 2) (y₀' : Y),
      ((W u₁).map fun y₁' ↦ ((y₀', y₁'), u₀')) ((y₀, y₁), u₀) =
        if y₀' = y₀ ∧ u₀' = u₀ then W u₁ y₁ else 0 := by
    intro u₀' y₀'
    rw [PMF.map_apply]
    by_cases hcond : y₀' = y₀ ∧ u₀' = u₀
    · rcases hcond with ⟨rfl, rfl⟩
      rw [tsum_eq_single y₁]
      · simp
      · intro y₁' hy₁'
        simp [Ne.symm hy₁']
    · rw [tsum_eq_zero_iff.mpr]
      · simp [hcond]
      · intro y₁'
        have hne : ((y₀, y₁), u₀) ≠ ((y₀', y₁'), u₀') := by
          intro h
          apply hcond
          rcases Prod.ext_iff.mp h with ⟨hp, hu⟩
          rcases Prod.ext_iff.mp hp with ⟨hy0, _⟩
          exact ⟨hy0.symm, hu.symm⟩
        simp [hne]
  have hmid : ∀ u₀' : ZMod 2,
      ((W (u₀' + u₁)).bind fun y₀' ↦ (W u₁).map fun y₁' ↦ ((y₀', y₁'), u₀')) ((y₀, y₁), u₀) =
        if u₀' = u₀ then W (u₀ + u₁) y₀ * W u₁ y₁ else 0 := by
    intro u₀'
    rw [PMF.bind_apply]
    simp_rw [hinner u₀']
    by_cases hu : u₀' = u₀
    · subst hu
      rw [tsum_eq_single y₀]
      · simp
      · intro y₀' hy₀'
        simp [hy₀']
    · rw [tsum_eq_zero_iff.mpr]
      · simp [hu]
      · intro y₀'
        simp [hu]
  rw [arikanPlus_def, PMF.bind_apply]
  simp_rw [hmid]
  rw [tsum_eq_single u₀]
  · simp [PMF.uniformFintype_apply, ZMod.card, one_div]
  · intro u₀' hu₀'
    simp [hu₀']

/-- Arıkan's minus channel transform preserves the BMS property. -/
theorem IsBMSChannel.arikanMinus {Y : Type*} {W : InformationTheory.DiscreteChannel (ZMod 2) Y}
    (hW : IsBMSChannel W) :
    IsBMSChannel (Papers.arxiv_2104_06084.arikanMinus W) := by
  obtain ⟨σ, hσσ, hWσ⟩ := hW
  refine ⟨Equiv.prodCongr σ (Equiv.refl Y), ?_, ?_⟩
  · funext ⟨y₀, y₁⟩
    exact Prod.ext (congrFun hσσ y₀) rfl
  · rintro ⟨y₀, y₁⟩
    change Papers.arxiv_2104_06084.arikanMinus W 1 (σ y₀, y₁) =
      Papers.arxiv_2104_06084.arikanMinus W 0 (y₀, y₁)
    rw [arikanMinus_apply, arikanMinus_apply, sum_zmod_two, sum_zmod_two]
    have h0 : (0 : ZMod 2) + 0 = 0 := by decide
    have h1 : (0 : ZMod 2) + 1 = 1 := by decide
    have h10 : (1 : ZMod 2) + 0 = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h0, h1, h10, h11, hWσ y₀, isBMSChannel_apply_zero_inv hσσ hWσ y₀]

/-- Arıkan's plus channel transform preserves the BMS property. -/
theorem IsBMSChannel.arikanPlus {Y : Type*} {W : InformationTheory.DiscreteChannel (ZMod 2) Y}
    (hW : IsBMSChannel W) :
    IsBMSChannel (Papers.arxiv_2104_06084.arikanPlus W) := by
  obtain ⟨σ, hσσ, hWσ⟩ := hW
  let σ' : Equiv.Perm ((Y × Y) × ZMod 2) :=
    Equiv.prodCongr (Equiv.prodCongr (Equiv.refl Y) σ) (Equiv.addRight (1 : ZMod 2))
  refine ⟨σ', ?_, ?_⟩
  · funext ⟨⟨y₀, y₁⟩, u₀⟩
    refine Prod.ext (Prod.ext rfl (congrFun hσσ y₁)) ?_
    change (u₀ + 1) + 1 = u₀
    rw [add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero]
  · rintro ⟨⟨y₀, y₁⟩, u₀⟩
    change Papers.arxiv_2104_06084.arikanPlus W 1 ((y₀, σ y₁), u₀ + 1) =
      Papers.arxiv_2104_06084.arikanPlus W 0 ((y₀, y₁), u₀)
    rw [arikanPlus_apply, arikanPlus_apply, add_assoc, show (1 : ZMod 2) + 1 = 0 by decide,
      add_zero, hWσ y₁]

/-- Symmetric mutual information $I(W) = I(\mathrm{unif}(\mathbb{F}_2), W)$ of a binary-input
channel `W : DiscreteChannel (ZMod 2) Y` under uniform input distribution. -/
def symChannelMutualInfo {Y : Type*} [Fintype Y]
    (W : InformationTheory.DiscreteChannel (ZMod 2) Y) : ℝ :=
  InformationTheory.channelMutualInfo (PMF.uniformFintype (ZMod 2)) W

/-- Definitional unfolding of `symChannelMutualInfo`. -/
theorem symChannelMutualInfo_def {Y : Type*} [Fintype Y]
    (W : InformationTheory.DiscreteChannel (ZMod 2) Y) :
    symChannelMutualInfo W = InformationTheory.channelMutualInfo (PMF.uniformFintype (ZMod 2)) W :=
  rfl

/-- For every BMS channel `W`, the uniform binary input achieves channel capacity:
`symChannelMutualInfo W = InformationTheory.infoCapacity W`. -/
theorem symChannelMutualInfo_eq_infoCapacity_of_isBMS {Y : Type*} [Fintype Y]
    {W : InformationTheory.DiscreteChannel (ZMod 2) Y} (hW : IsBMSChannel W) :
    symChannelMutualInfo W = InformationTheory.infoCapacity W := by
  obtain ⟨σ, hσσ, hWσ⟩ := hW
  refine le_antisymm (InformationTheory.channelMutualInfo_le_infoCapacity _ W) ?_
  rw [InformationTheory.infoCapacity_def]
  refine csSup_le ⟨_, ⟨PMF.uniformFintype (ZMod 2), rfl⟩⟩ ?_
  rintro _ ⟨p, rfl⟩
  let flip : Equiv.Perm (ZMod 2) := Equiv.addRight (1 : ZMod 2)
  let pFlip : PMF (ZMod 2) := p.map flip
  have hpFlip_apply : ∀ x : ZMod 2, pFlip (x + 1) = p x := by
    intro x
    rw [PMF.map_apply, tsum_eq_single x]
    · simp [flip]
    · intro z hz
      have hne : x + 1 ≠ flip z := fun heq ↦ hz (add_right_cancel heq).symm
      simp [hne]
  have hout_sym : ∀ y : Y,
      InformationTheory.channelOutputPMF pFlip W (σ y) =
        InformationTheory.channelOutputPMF p W y := by
    intro y
    rw [InformationTheory.channelOutputPMF_apply_fintype,
      InformationTheory.channelOutputPMF_apply_fintype, ← Equiv.sum_comp flip]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change pFlip (x + 1) * W (x + 1) (σ y) = p x * W x y
    rw [hpFlip_apply x, isBMSChannel_apply_add_one hσσ hWσ x y]
  have hout_ent :
      InformationTheory.pmfShannonEntropyReal (InformationTheory.channelOutputPMF pFlip W) =
        InformationTheory.pmfShannonEntropyReal (InformationTheory.channelOutputPMF p W) := by
    rw [InformationTheory.pmfShannonEntropyReal_def,
      InformationTheory.pmfShannonEntropyReal_def, ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    change Real.negMulLog (InformationTheory.channelOutputPMF pFlip W (σ y)).toReal = _
    rw [hout_sym y]
  have hcond_sym : ∀ x : ZMod 2,
      InformationTheory.pmfShannonEntropyReal (W (x + 1)) =
        InformationTheory.pmfShannonEntropyReal (W x) := by
    intro x
    rw [InformationTheory.pmfShannonEntropyReal_def,
      InformationTheory.pmfShannonEntropyReal_def, ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    change Real.negMulLog (W (x + 1) (σ y)).toReal = _
    rw [isBMSChannel_apply_add_one hσσ hWσ x y]
  have hcond_sum :
      (∑ x : ZMod 2, (pFlip x).toReal * InformationTheory.pmfShannonEntropyReal (W x)) =
        ∑ x : ZMod 2, (p x).toReal * InformationTheory.pmfShannonEntropyReal (W x) := by
    rw [← Equiv.sum_comp flip]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change (pFlip (x + 1)).toReal * InformationTheory.pmfShannonEntropyReal (W (x + 1)) = _
    rw [hpFlip_apply x, hcond_sym x]
  have hmi_eq : InformationTheory.channelMutualInfo pFlip W =
      InformationTheory.channelMutualInfo p W := by
    rw [InformationTheory.channelMutualInfo_def, InformationTheory.channelMutualInfo_def,
      hout_ent, hcond_sum]
  have hhalf : (2⁻¹ : ℝ≥0) + (2⁻¹ : ℝ≥0) = 1 := by ext; norm_num
  have hmix_unif : p.mix hhalf pFlip = PMF.uniformFintype (ZMod 2) := by
    ext x
    have h2inv : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by norm_num
    rw [PMF.mix_apply, PMF.uniformFintype_apply, ZMod.card, Nat.cast_ofNat, h2inv, ← mul_add]
    have hsum1 : p 0 + p 1 = 1 := by
      have hts := p.tsum_coe
      rwa [tsum_fintype, sum_zmod_two] at hts
    have hx_sum : p x + p (x + 1) = 1 := by
      fin_cases x
      · change p 0 + p (0 + 1) = 1
        rw [show (0 : ZMod 2) + 1 = 1 by decide]
        exact hsum1
      · change p 1 + p (1 + 1) = 1
        rw [show (1 : ZMod 2) + 1 = 0 by decide, add_comm]
        exact hsum1
    have hpFx : pFlip x = p (x + 1) := by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simpa [add_assoc, h11] using hpFlip_apply (x + 1)
    rw [hpFx, hx_sum, mul_one]
  have hconc := InformationTheory.add_mul_channelMutualInfo_le_mix hhalf p pFlip W
  rw [hmix_unif, hmi_eq, ← symChannelMutualInfo_def, NNReal.coe_inv, NNReal.coe_ofNat] at hconc
  linarith

end BMSAndArikan

/-! ### 2. Code rate, list decoders, and Fano's list-decoding converse -/

section ListDecodingFano

/-- Rate $R(\mathcal{C}) = \dim \mathcal{C} / |\iota|$ of a binary linear code `C` on coordinate
type `ι`. -/
def codeRate {ι : Type*} [Fintype ι] (C : TauCeti.LinearCode (ZMod 2) ι) : ℝ :=
  (Module.finrank (ZMod 2) C : ℝ) / (Fintype.card ι : ℝ)

/-- Definitional unfolding of `codeRate`. -/
theorem codeRate_def {ι : Type*} [Fintype ι] (C : TauCeti.LinearCode (ZMod 2) ι) :
    codeRate C = (Module.finrank (ZMod 2) C : ℝ) / (Fintype.card ι : ℝ) :=
  rfl

/-- Every binary linear code has nonnegative code rate. -/
theorem codeRate_nonneg {ι : Type*} [Fintype ι] (C : TauCeti.LinearCode (ZMod 2) ι) :
    0 ≤ codeRate C := by
  rw [codeRate_def]
  positivity

/-- Every binary linear code has code rate at most `1`. -/
theorem codeRate_le_one {ι : Type*} [Fintype ι] (C : TauCeti.LinearCode (ZMod 2) ι) :
    codeRate C ≤ 1 := by
  rw [codeRate_def]
  have hle : Module.finrank (ZMod 2) C ≤ Fintype.card ι := by
    calc
      Module.finrank (ZMod 2) C ≤ Module.finrank (ZMod 2) (ι → ZMod 2) := Submodule.finrank_le C
      _ = Fintype.card ι := Module.finrank_fintype_fun_eq_card (ZMod 2)
  exact div_le_one_of_le₀ (by exact_mod_cast hle) (Nat.cast_nonneg _)

/-- A deterministic list decoder mapping each length-`N` channel output word over `Y` to a finite
candidate subset of `Fin M` of cardinality at most `listSize`. -/
@[ext]
structure ListDecoder (Y : Type*) (N M : ℕ) where
  /-- Candidate message subset returned for each received length-`N` output word. -/
  decode : (Fin N → Y) → Finset (Fin M)
  /-- Maximum allowed candidate list size. -/
  listSize : ℕ
  /-- Every received word maps to a candidate list of size at most `listSize`. -/
  card_le : ∀ y : Fin N → Y, (decode y).card ≤ listSize

/-- Uniform-message average list-decoding error probability for encoder
`enc : Fin M → (Fin N → X)` and list decoder `dec : (Fin N → Y) → Finset (Fin M)` over `N`
independent uses of `W`. -/
def avgListError {X Y : Type*} [Fintype Y] {N M : ℕ}
    (W : InformationTheory.DiscreteChannel X Y)
    (enc : Fin M → (Fin N → X)) (dec : (Fin N → Y) → Finset (Fin M)) : ℝ :=
  (M : ℝ)⁻¹ * ∑ m : Fin M, ∑ y : Fin N → Y,
    if m ∈ dec y then 0 else (InformationTheory.dmcExtend N W (enc m) y).toReal

/-- Definitional unfolding of `avgListError`. -/
theorem avgListError_def {X Y : Type*} [Fintype Y] {N M : ℕ}
    (W : InformationTheory.DiscreteChannel X Y)
    (enc : Fin M → (Fin N → X)) (dec : (Fin N → Y) → Finset (Fin M)) :
    avgListError W enc dec = (M : ℝ)⁻¹ * ∑ m : Fin M, ∑ y : Fin N → Y,
      if m ∈ dec y then 0 else (InformationTheory.dmcExtend N W (enc m) y).toReal :=
  rfl

/-- Average list-decoding error probability is nonnegative. -/
theorem avgListError_nonneg {X Y : Type*} [Fintype Y] {N M : ℕ}
    (W : InformationTheory.DiscreteChannel X Y)
    (enc : Fin M → (Fin N → X)) (dec : (Fin N → Y) → Finset (Fin M)) :
    0 ≤ avgListError W enc dec := by
  rw [avgListError_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M)) ?_
  refine Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun y _ ↦ ?_
  split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

/-- Average list-decoding error probability is at most `1`. -/
theorem avgListError_le_one {X Y : Type*} [Fintype Y] {N M : ℕ}
    (W : InformationTheory.DiscreteChannel X Y)
    (enc : Fin M → (Fin N → X)) (dec : (Fin N → Y) → Finset (Fin M)) :
    avgListError W enc dec ≤ 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [avgListError_def]
  · rw [avgListError_def]
    have hinner : ∀ m : Fin M,
        (∑ y : Fin N → Y,
          if m ∈ dec y then (0 : ℝ) else (InformationTheory.dmcExtend N W (enc m) y).toReal) ≤
          1 := by
      intro m
      calc
        (∑ y : Fin N → Y,
            if m ∈ dec y then (0 : ℝ) else (InformationTheory.dmcExtend N W (enc m) y).toReal)
            ≤ ∑ y : Fin N → Y, (InformationTheory.dmcExtend N W (enc m) y).toReal := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
        _ = 1 := (InformationTheory.dmcExtend N W (enc m)).sum_toReal_eq_one
    have hsum : (∑ m : Fin M, ∑ y : Fin N → Y,
        if m ∈ dec y then (0 : ℝ) else (InformationTheory.dmcExtend N W (enc m) y).toReal) ≤
        (M : ℝ) := by
      calc
        (∑ m : Fin M, ∑ y : Fin N → Y,
            if m ∈ dec y then (0 : ℝ) else (InformationTheory.dmcExtend N W (enc m) y).toReal)
            ≤ ∑ _m : Fin M, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ hinner m
        _ = (M : ℝ) := by simp
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    calc
      (M : ℝ)⁻¹ * (∑ m : Fin M, ∑ y : Fin N → Y,
          if m ∈ dec y then 0 else (InformationTheory.dmcExtend N W (enc m) y).toReal)
          ≤ (M : ℝ)⁻¹ * (M : ℝ) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hMpos.le)
      _ = 1 := inv_mul_cancel₀ hMpos.ne'

/-- Coordinate-indexed average list-decoding error probability for an arbitrary finite coordinate
type `ι` in place of `Fin N`. -/
def coordAvgListError {ι X Y : Type*} [Fintype ι] {M : ℕ}
    (W : InformationTheory.DiscreteChannel X Y)
    (enc : Fin M → (ι → X)) (dec : (ι → Y) → Finset (Fin M)) : ℝ :=
  (M : ℝ)⁻¹ * ∑ m : Fin M, ∑' y : ι → Y,
    if m ∈ dec y then 0 else ∏ x : ι, (W (enc m x) (y x)).toReal

/-- Definitional unfolding of `coordAvgListError`. -/
theorem coordAvgListError_def {ι X Y : Type*} [Fintype ι] {M : ℕ}
    (W : InformationTheory.DiscreteChannel X Y)
    (enc : Fin M → (ι → X)) (dec : (ι → Y) → Finset (Fin M)) :
    coordAvgListError W enc dec = (M : ℝ)⁻¹ * ∑ m : Fin M, ∑' y : ι → Y,
      if m ∈ dec y then 0 else ∏ x : ι, (W (enc m x) (y x)).toReal :=
  rfl

/-- Coordinate-indexed average list-decoding error probability is nonnegative. -/
theorem coordAvgListError_nonneg {ι X Y : Type*} [Fintype ι] {M : ℕ}
    (W : InformationTheory.DiscreteChannel X Y)
    (enc : Fin M → (ι → X)) (dec : (ι → Y) → Finset (Fin M)) :
    0 ≤ coordAvgListError W enc dec := by
  classical
  rw [coordAvgListError_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M)) ?_
  refine Finset.sum_nonneg fun m _ ↦ ?_
  refine tsum_nonneg fun y ↦ ?_
  split_ifs
  · exact le_rfl
  · exact Finset.prod_nonneg fun x _ ↦ ENNReal.toReal_nonneg

/-- On `Fin N`, `coordAvgListError` agrees identically with `avgListError`. -/
@[simp, grind =]
theorem coordAvgListError_fin_eq {X Y : Type*} [Fintype Y] {N M : ℕ}
    (W : InformationTheory.DiscreteChannel X Y)
    (enc : Fin M → (Fin N → X)) (dec : (Fin N → Y) → Finset (Fin M)) :
    coordAvgListError W enc dec = avgListError W enc dec := by
  rw [coordAvgListError_def, avgListError_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [tsum_fintype]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs
  · rfl
  · rw [InformationTheory.dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]

private lemma coordAvgListError_eq_avgListError_equiv {ι X Y : Type*} [Fintype ι] [Fintype Y]
    {N M : ℕ} (e : ι ≃ Fin N) (W : InformationTheory.DiscreteChannel X Y)
    (enc : Fin M → (ι → X)) (dec : (ι → Y) → Finset (Fin M)) :
    coordAvgListError W enc dec =
      avgListError W (fun m k ↦ enc m (e.symm k)) (fun y ↦ dec (fun x ↦ y (e x))) := by
  classical
  let E : (Fin N → Y) ≃ (ι → Y) :=
    { toFun := fun y x ↦ y (e x)
      invFun := fun y k ↦ y (e.symm k)
      left_inv := fun y ↦ funext fun k ↦ by simp
      right_inv := fun y ↦ funext fun x ↦ by simp }
  rw [coordAvgListError_def, avgListError_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [tsum_fintype]
  symm
  rw [← Equiv.sum_comp E]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hpi : (InformationTheory.dmcExtend N W (fun k ↦ enc m (e.symm k)) y).toReal =
      ∏ x : ι, (W (enc m x) (E y x)).toReal := by
    rw [InformationTheory.dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]
    simpa [E] using e.symm.prod_comp (fun x ↦ (W (enc m x) (y (e x))).toReal)
  rw [hpi]
  rfl

/-- Coordinate-indexed average list-decoding error probability is at most `1`. -/
theorem coordAvgListError_le_one {ι X Y : Type*} [Fintype ι] [Finite Y] {M : ℕ}
    (W : InformationTheory.DiscreteChannel X Y)
    (enc : Fin M → (ι → X)) (dec : (ι → Y) → Finset (Fin M)) :
    coordAvgListError W enc dec ≤ 1 := by
  let _ : Fintype Y := Fintype.ofFinite Y
  have hcongr := coordAvgListError_eq_avgListError_equiv (Fintype.equivFin ι) W enc dec
  rw [hcongr]
  exact avgListError_le_one W _ _

/-- **Fano's list-decoding converse inequality**: for any channel `W : DiscreteChannel X Y` on a
finite input alphabet `X` and finite output alphabet `Y`, any `L ≥ 1`, `M ≥ 2`, blocklength
`N`, encoder `enc : Fin M → (Fin N → X)`, and list decoder `dec : (Fin N → Y) → Finset (Fin M)`
with list sizes `∀ y, (dec y).card ≤ L`,
`(1 - avgListError W enc dec) * log₂ M ≤`
`N * infoCapacity W + (1 - avgListError W enc dec) * log₂ L + 2`.
-/
theorem fano_list_decoding_converse {X Y : Type*} [Fintype X] [Fintype Y]
    {L M N : ℕ} (hL1 : 1 ≤ L) (hM2 : 2 ≤ M)
    (W : InformationTheory.DiscreteChannel X Y)
    (enc : Fin M → (Fin N → X)) (dec : (Fin N → Y) → Finset (Fin M))
    (hdec : ∀ y : Fin N → Y, (dec y).card ≤ L) :
    (1 - avgListError W enc dec) * Real.logb 2 M ≤
      (N : ℝ) * InformationTheory.infoCapacity W +
        (1 - avgListError W enc dec) * Real.logb 2 L + 2 := by
  classical
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp (by omega)
  let _ : MeasurableSpace (Fin M) := ⊤
  let _ : MeasurableSpace (Fin N → Y) := ⊤
  let _ : MeasurableSpace (Option (Fin L)) := ⊤
  have _ : DiscreteMeasurableSpace (Fin M) := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace (Fin N → Y) := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace (Option (Fin L)) := ⟨fun _ ↦ trivial⟩
  let u : PMF (Fin M) := PMF.uniformFintype (Fin M)
  let V : InformationTheory.DiscreteChannel (Fin M) (Fin N → Y) :=
    InformationTheory.dmcExtend N W ∘ enc
  let q : PMF (Fin M × (Fin N → Y)) := InformationTheory.channelJointPMF u V
  let P : MeasureTheory.Measure (Fin M × (Fin N → Y)) := q.toMeasure
  let encodeIdx : (Fin N → Y) → Fin M → Option (Fin L) := fun y m ↦
    if hm : m ∈ dec y then
      some (Fin.castLE (hdec y)
        (Fin.cast (Fintype.card_coe (dec y)) (Fintype.equivFin (dec y) ⟨m, hm⟩)))
    else none
  let decodeIdx : (Fin N → Y) → Option (Fin L) → Fin M := fun y o ↦
    match o with
    | none => ⟨0, by omega⟩
    | some k =>
      if hk : k.1 < (dec y).card then
        ((Fintype.equivFin (dec y)).symm (Fin.cast (Fintype.card_coe (dec y)).symm ⟨k.1, hk⟩)).1
      else ⟨0, by omega⟩
  have hdecode_encode : ∀ (y : Fin N → Y) (m : Fin M), m ∈ dec y →
      decodeIdx y (encodeIdx y m) = m := by
    intro y m hm
    have henc : encodeIdx y m = some (Fin.castLE (hdec y)
        (Fin.cast (Fintype.card_coe (dec y)) (Fintype.equivFin (dec y) ⟨m, hm⟩))) := by
      dsimp [encodeIdx]
      split_ifs
      rfl
    rw [henc]
    dsimp [decodeIdx]
    split_ifs with hk
    · rw [Equiv.symm_apply_apply]
    · exfalso
      apply hk
      rw [← Fintype.card_coe (dec y)]
      exact (Fintype.equivFin (dec y) ⟨m, hm⟩).isLt
  have hencode_none_iff : ∀ (y : Fin N → Y) (m : Fin M),
      encodeIdx y m = none ↔ m ∉ dec y := by
    intro y m
    dsimp [encodeIdx]
    split_ifs with hm <;> simp [hm]
  let U : Fin M × (Fin N → Y) → Fin M := Prod.fst
  let Yrv : Fin M × (Fin N → Y) → (Fin N → Y) := Prod.snd
  let J : Fin M × (Fin N → Y) → Option (Fin L) := fun ω ↦ encodeIdx ω.2 ω.1
  have hU_meas : Measurable U := measurable_fst
  have hY_meas : Measurable Yrv := measurable_snd
  have hJ_meas : Measurable J := Measurable.of_discrete
  have hmap_fst : P.map U = u.toMeasure := by
    dsimp [P, q, U]
    rw [PMF.toMeasure_map Prod.fst _ measurable_fst, InformationTheory.map_fst_channelJointPMF]
  have hent_U : InformationTheory.shannonEntropyRVReal U P = Real.log M := by
    rw [InformationTheory.shannonEntropyRVReal_def, hmap_fst,
      InformationTheory.shannonEntropyReal_toMeasure,
      (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff u).mpr rfl, Fintype.card_fin]
  have hmi_eq : (InformationTheory.mutualInfoRV U Yrv P).toReal =
      Real.log 2 * InformationTheory.channelMutualInfo u V := by
    have hid : P.map (fun ω : Fin M × (Fin N → Y) ↦ (ω.1, ω.2)) = P := MeasureTheory.Measure.map_id
    rw [InformationTheory.mutualInfoRV_def, hid]
    have hbr := InformationTheory.toReal_mutualInfo_channelJointPMF u V
    dsimp [P, q]
    linarith [(div_eq_iff hlog2.ne').mp hbr]
  have hmi_le : (InformationTheory.mutualInfoRV U Yrv P).toReal ≤
      Real.log 2 * ((N : ℝ) * InformationTheory.infoCapacity W) := by
    rw [hmi_eq]
    dsimp [V]
    rw [InformationTheory.channelMutualInfo_comp_left]
    exact mul_le_mul_of_nonneg_left
      (InformationTheory.channelMutualInfo_dmcExtend_le_mul_infoCapacity N W (u.map enc))
      hlog2.le
  have herr_eq : P.real {ω : Fin M × (Fin N → Y) | ω.1 ∉ dec ω.2} = avgListError W enc dec := by
    let S : Finset (Fin M × (Fin N → Y)) := Finset.univ.filter fun ω ↦ ω.1 ∉ dec ω.2
    have hS : ({ω : Fin M × (Fin N → Y) | ω.1 ∉ dec ω.2} : Set (Fin M × (Fin N → Y))) =
        (S : Set (Fin M × (Fin N → Y))) := by
      ext ω
      simp [S]
    rw [hS, MeasureTheory.Measure.real, ← MeasureTheory.sum_measure_singleton,
      ENNReal.toReal_sum fun _ _ ↦ MeasureTheory.measure_ne_top P _, Finset.sum_filter]
    have hsing : ∀ ω : Fin M × (Fin N → Y),
        (P {ω}).toReal =
          (M : ℝ)⁻¹ * (InformationTheory.dmcExtend N W (enc ω.1) ω.2).toReal := fun ⟨m, y⟩ ↦ by
      dsimp [P, q, u, V]
      rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
        InformationTheory.channelJointPMF_apply, PMF.uniformFintype_apply, Fintype.card_fin,
        ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      rfl
    simp_rw [hsing, Fintype.sum_prod_type, avgListError_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> simp
  have hnone_eq : P.real {ω : Fin M × (Fin N → Y) | (none : Option (Fin L)) ≠ J ω} =
      1 - avgListError W enc dec := by
    have hset : ({ω : Fin M × (Fin N → Y) | (none : Option (Fin L)) ≠ J ω} :
        Set (Fin M × (Fin N → Y))) = ({ω : Fin M × (Fin N → Y) | ω.1 ∉ dec ω.2})ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      change (none : Option (Fin L)) ≠ encodeIdx ω.2 ω.1 ↔ ¬ω.1 ∉ dec ω.2
      rw [ne_comm, ne_eq, hencode_none_iff, not_not]
    rw [hset, MeasureTheory.measureReal_compl MeasurableSet.of_discrete,
      MeasureTheory.probReal_univ, herr_eq]
  have hdec_le : P.real {ω : Fin M × (Fin N → Y) | decodeIdx (Yrv ω) (J ω) ≠ U ω} ≤
      avgListError W enc dec := by
    rw [← herr_eq]
    refine MeasureTheory.measureReal_mono ?_ (MeasureTheory.measure_ne_top P _)
    intro ω hω hm_in
    exact hω (hdecode_encode ω.2 ω.1 hm_in)
  have hfano_J := InformationTheory.condEntropyRVReal_sub_log_two_le_mul_error (P := P)
    (by rw [Fintype.card_option, Fintype.card_fin]; omega :
      2 ≤ Fintype.card (Option (Fin L)))
    hJ_meas.aemeasurable hY_meas.aemeasurable
    (measurable_const : Measurable fun _ : Fin N → Y ↦ (none : Option (Fin L)))
  rw [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
    hnone_eq] at hfano_J
  have hfano_U := InformationTheory.condEntropyRVReal_sub_log_two_le_mul_error (P := P)
    (by rw [Fintype.card_fin]; omega : 2 ≤ Fintype.card (Fin M))
    hU_meas.aemeasurable (hJ_meas.prodMk hY_meas).aemeasurable
    (Measurable.of_discrete : Measurable fun z : Option (Fin L) × (Fin N → Y) ↦ decodeIdx z.2 z.1)
  rw [Fintype.card_fin] at hfano_U
  have hM_ge2 : (2 : ℝ) ≤ M := by exact_mod_cast hM2
  have hlog_mono : Real.log ((M : ℝ) - 1) ≤ Real.log M :=
    Real.log_le_log (by linarith) (by linarith)
  have herr_sub_log :
      P.real {ω : Fin M × (Fin N → Y) | decodeIdx (Yrv ω) (J ω) ≠ U ω} *
          Real.log ((M : ℝ) - 1) ≤
        avgListError W enc dec * Real.log M := by
    calc
      P.real {ω : Fin M × (Fin N → Y) | decodeIdx (Yrv ω) (J ω) ≠ U ω} *
            Real.log ((M : ℝ) - 1)
          ≤ avgListError W enc dec * Real.log ((M : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right hdec_le (Real.log_nonneg (by linarith))
      _ ≤ avgListError W enc dec * Real.log M :=
        mul_le_mul_of_nonneg_left hlog_mono (avgListError_nonneg W enc dec)
  have hchain_swap :
      InformationTheory.condEntropyRVReal (fun ω ↦ (U ω, J ω)) Yrv P =
        InformationTheory.condEntropyRVReal (fun ω ↦ (J ω, U ω)) Yrv P := by
    change InformationTheory.condEntropyRVReal
        (MeasurableEquiv.prodComm ∘ fun ω ↦ (J ω, U ω)) Yrv P = _
    exact InformationTheory.condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm
      (hJ_meas.prodMk hU_meas).aemeasurable hY_meas.aemeasurable
  have hchain1 := InformationTheory.condEntropyRVReal_prod_left
    hJ_meas.aemeasurable hU_meas.aemeasurable hY_meas.aemeasurable (P := P)
  have hchain2 := InformationTheory.condEntropyRVReal_prod_left
    hU_meas.aemeasurable hJ_meas.aemeasurable hY_meas.aemeasurable (P := P)
  have hcond_nn : 0 ≤ InformationTheory.condEntropyRVReal J (fun ω ↦ (U ω, Yrv ω)) P :=
    InformationTheory.condEntropyRVReal_nonneg _ _ P
  have hcond_le :
      InformationTheory.condEntropyRVReal U Yrv P ≤
        InformationTheory.condEntropyRVReal J Yrv P +
          InformationTheory.condEntropyRVReal U (fun ω ↦ (J ω, Yrv ω)) P := by
    linarith
  have hmi_cond := InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal
    (P := P) hU_meas.aemeasurable hY_meas.aemeasurable
  rw [hent_U] at hmi_cond
  have hmain : (1 - avgListError W enc dec) * Real.log M ≤
      Real.log 2 * ((N : ℝ) * InformationTheory.infoCapacity W) +
        (1 - avgListError W enc dec) * Real.log L + 2 * Real.log 2 := by
    linarith
  rw [Real.logb, Real.logb, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hlog2, add_mul,
    add_mul, div_mul_cancel₀ _ hlog2.ne']
  linarith

/-- `ListDecoder` wrapper for `fano_list_decoding_converse`. -/
theorem ListDecoder.fano_converse {X Y : Type*} [Fintype X] [Fintype Y]
    {L M N : ℕ} (hL1 : 1 ≤ L) (hM2 : 2 ≤ M)
    (W : InformationTheory.DiscreteChannel X Y) (enc : Fin M → (Fin N → X))
    (dec : ListDecoder Y N M) (hL : dec.listSize ≤ L) :
    (1 - avgListError W enc dec.decode) * Real.logb 2 M ≤
      (N : ℝ) * InformationTheory.infoCapacity W +
        (1 - avgListError W enc dec.decode) * Real.logb 2 L + 2 :=
  fano_list_decoding_converse hL1 hM2 W enc dec.decode fun y ↦ (dec.card_le y).trans hL

/-- Coordinate-indexed version of `fano_list_decoding_converse` over an arbitrary finite
coordinate type `ι`. -/
theorem fano_list_decoding_converse_coord {ι X Y : Type*} [Fintype ι] [Fintype X]
    [Fintype Y] {L M : ℕ} (hL1 : 1 ≤ L) (hM2 : 2 ≤ M)
    (W : InformationTheory.DiscreteChannel X Y)
    (enc : Fin M → (ι → X)) (dec : (ι → Y) → Finset (Fin M))
    (hdec : ∀ y : ι → Y, (dec y).card ≤ L) :
    (1 - coordAvgListError W enc dec) * Real.logb 2 M ≤
      (Fintype.card ι : ℝ) * InformationTheory.infoCapacity W +
        (1 - coordAvgListError W enc dec) * Real.logb 2 L + 2 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hcongr := coordAvgListError_eq_avgListError_equiv e W enc dec
  rw [hcongr]
  exact fano_list_decoding_converse hL1 hM2 W _ _ fun y ↦ hdec _

end ListDecodingFano

/-! ### 3. Exponential list-size lower bound for partial-derivative decoding -/

section ExponentialLowerBound

/-- **Non-asymptotic list-decoding efficiency bound**: when a linear code `C` of length `2^m`
(`i : Fin m` forces `1 ≤ m`) is transmitted over a BMS channel `W` and a list decoder on
`HyperplaneCoord i` attempts to recover `partialDerivCode i C` across `arikanMinus W` with list
size at most `L ≥ 1` and average list error `pe < 1`, the list size satisfies
`(2 ^ (m - 1)) * ((1 - pe) * codeRate (partialDerivCode i C) - I(W^{(-)})) - 2 ≤ (1 - pe) * log₂ L`.
-/
theorem prop_expl_nonasymptotic {m : ℕ} {Y : Type*} [Fintype Y]
    (W : InformationTheory.DiscreteChannel (ZMod 2) Y) (hBMS : IsBMSChannel W)
    (C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2)) (i : Fin m)
    (L : ℕ) (hL1 : 1 ≤ L)
    (enc : Fin (Nat.card (partialDerivCode i C)) → (HyperplaneCoord i → ZMod 2))
    (dec : (HyperplaneCoord i → Y × Y) →
      Finset (Fin (Nat.card (partialDerivCode i C))))
    (hdec : ∀ y : HyperplaneCoord i → Y × Y, (dec y).card ≤ L)
    (hpe : coordAvgListError (arikanMinus W) enc dec < 1) :
    (2 ^ (m - 1) : ℝ) * ((1 - coordAvgListError (arikanMinus W) enc dec) *
        codeRate (partialDerivCode i C) - symChannelMutualInfo (arikanMinus W)) - 2 ≤
      (1 - coordAvgListError (arikanMinus W) enc dec) * Real.logb 2 L := by
  let pe := coordAvgListError (arikanMinus W) enc dec
  let k := Module.finrank (ZMod 2) (partialDerivCode i C)
  let M := Nat.card (partialDerivCode i C)
  have hM_eq : M = 2 ^ k := by
    dsimp [M, k]
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · have hrate0 : codeRate (partialDerivCode i C) = 0 := by
      rw [codeRate_def]
      change (k : ℝ) / (Fintype.card (HyperplaneCoord i) : ℝ) = 0
      rw [hk0, Nat.cast_zero, zero_div]
    have hmi_nn : 0 ≤ symChannelMutualInfo (arikanMinus W) :=
      InformationTheory.channelMutualInfo_nonneg _ _
    have hrhs_nn : 0 ≤ (1 - pe) * Real.logb 2 L := by
      refine mul_nonneg (sub_nonneg.mpr hpe.le) ?_
      exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hL1)
    have hlhs_le : (2 ^ (m - 1) : ℝ) * ((1 - pe) * codeRate (partialDerivCode i C) -
        symChannelMutualInfo (arikanMinus W)) - 2 ≤ -2 := by
      rw [hrate0, mul_zero, zero_sub]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (m - 1)]
    linarith
  · have hM2 : 2 ≤ M := by
      rw [hM_eq]
      calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hkpos
    have hfano := fano_list_decoding_converse_coord hL1 hM2 (arikanMinus W) enc dec hdec
    have hcard_hyp : Fintype.card (HyperplaneCoord i) = 2 ^ (m - 1) := card_hyperplaneCoord i
    have hcap_eq : InformationTheory.infoCapacity (arikanMinus W) =
        symChannelMutualInfo (arikanMinus W) :=
      (symChannelMutualInfo_eq_infoCapacity_of_isBMS hBMS.arikanMinus).symm
    have hlogM : Real.logb 2 (M : ℝ) = (k : ℝ) := by
      rw [hM_eq, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
        mul_one]
    have hrate_eq : (k : ℝ) = (2 ^ (m - 1) : ℝ) * codeRate (partialDerivCode i C) := by
      rw [codeRate_def, hcard_hyp, Nat.cast_pow, Nat.cast_ofNat]
      have hpow_ne : ((2 : ℝ) ^ (m - 1)) ≠ 0 := (pow_pos (by norm_num) (m - 1)).ne'
      change (k : ℝ) = (2 : ℝ) ^ (m - 1) * ((k : ℝ) / (2 : ℝ) ^ (m - 1))
      rw [mul_div_cancel₀ _ hpow_ne]
    change (1 - pe) * Real.logb 2 (M : ℝ) ≤
      (Fintype.card (HyperplaneCoord i) : ℝ) * InformationTheory.infoCapacity (arikanMinus W) +
        (1 - pe) * Real.logb 2 L + 2 at hfano
    rw [hcard_hyp, Nat.cast_pow, Nat.cast_ofNat, hcap_eq, hlogM, hrate_eq] at hfano
    change (2 ^ (m - 1) : ℝ) * ((1 - pe) * codeRate (partialDerivCode i C) -
        symChannelMutualInfo (arikanMinus W)) - 2 ≤
      (1 - pe) * Real.logb 2 L
    linarith

/-- **Asymptotic exponential list-size lower bound**: for any BMS channel `W`, rate threshold `R₀`
and error threshold `ε` satisfying `I(W^{(-)}) < R₀` and `I(W^{(-)}) < (1 - ε) * R₀` (note that
any list decoder achieving error `≤ ε` necessarily has `0 ≤ ε`), and any sequence of binary linear
codes `C m` of length `2^m` whose partial-derivative codes all have rate at least `R₀` for
`m ≥ m₀`, every list decoder for `partialDerivCode i (C m)` over `arikanMinus W` (under any
codebook enumeration `e`) achieving average error at most `ε` requires list size
`L ≥ 2 ^ (c * 2^m)` for some constant `c > 0` and all sufficiently large `m`. -/
theorem prop_expl {Y : Type*} [Fintype Y]
    (W : InformationTheory.DiscreteChannel (ZMod 2) Y) (hBMS : IsBMSChannel W)
    (R₀ : ℝ) (hR₀ : symChannelMutualInfo (arikanMinus W) < R₀)
    (ε : ℝ) (hε : symChannelMutualInfo (arikanMinus W) < (1 - ε) * R₀)
    (C : ∀ m : ℕ, TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2))
    (m₀ : ℕ) (hm₀ : 1 ≤ m₀)
    (hRate : ∀ m ≥ m₀, ∀ i : Fin m, R₀ ≤ codeRate (partialDerivCode i (C m))) :
    ∃ c > 0, ∃ M₀ : ℕ, ∀ m ≥ M₀, ∀ i : Fin m,
      ∀ (e : partialDerivCode i (C m) ≃ Fin (Nat.card (partialDerivCode i (C m)))),
      ∀ (L : ℕ), 1 ≤ L →
      ∀ (dec : (HyperplaneCoord i → Y × Y) →
        Finset (Fin (Nat.card (partialDerivCode i (C m))))),
        (∀ y : HyperplaneCoord i → Y × Y, (dec y).card ≤ L) →
        coordAvgListError (arikanMinus W) (fun idx y ↦ (e.symm idx).1 y) dec ≤ ε →
          (2 : ℝ) ^ (c * (2 ^ m : ℝ)) ≤ (L : ℝ) := by
  let Iminus := symChannelMutualInfo (arikanMinus W)
  let δ := (1 - ε) * R₀ - Iminus
  have hδ : 0 < δ := sub_pos.mpr hε
  have hIminus_nn : 0 ≤ Iminus := InformationTheory.channelMutualInfo_nonneg _ _
  have hR₀_pos : 0 < R₀ := lt_of_le_of_lt hIminus_nn hR₀
  have hε_lt1 : ε < 1 := by
    have h1mε_pos : 0 < 1 - ε := by
      have hmul : 0 < (1 - ε) * R₀ := lt_of_le_of_lt hIminus_nn hε
      exact pos_of_mul_pos_left hmul hR₀_pos.le
    linarith
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (4 / δ)
  refine ⟨δ / 4, by positivity, max m₀ (k₀ + 1), ?_⟩
  intro m hm i e L hL1 dec hdec herr
  have hm_ge_m₀ : m ≥ m₀ := le_trans (le_max_left m₀ (k₀ + 1)) hm
  have hm_ge_k : m ≥ k₀ + 1 := le_trans (le_max_right m₀ (k₀ + 1)) hm
  have hm1 : 1 ≤ m := le_trans hm₀ hm_ge_m₀
  let enc : Fin (Nat.card (partialDerivCode i (C m))) → (HyperplaneCoord i → ZMod 2) :=
    fun idx y ↦ (e.symm idx).1 y
  let pe := coordAvgListError (arikanMinus W) enc dec
  have hpe_nn : 0 ≤ pe := coordAvgListError_nonneg (arikanMinus W) enc dec
  have hpe_le : pe ≤ ε := herr
  have hpe_lt1 : pe < 1 := lt_of_le_of_lt hpe_le hε_lt1
  have hnonasym := prop_expl_nonasymptotic W hBMS (C m) i L hL1 enc dec hdec hpe_lt1
  have hrate_ge : R₀ ≤ codeRate (partialDerivCode i (C m)) := hRate m hm_ge_m₀ i
  have h1mpe_ge : 1 - ε ≤ 1 - pe := by linarith
  have hmul_ge : (1 - ε) * R₀ ≤ (1 - pe) * codeRate (partialDerivCode i (C m)) :=
    mul_le_mul h1mpe_ge hrate_ge hR₀_pos.le (sub_nonneg.mpr hpe_lt1.le)
  have hdiff_ge : δ ≤ (1 - pe) * codeRate (partialDerivCode i (C m)) - Iminus := by
    dsimp [δ]
    linarith
  have hpow_ge_nat : k₀ + 1 ≤ 2 ^ (m - 1) := by
    have hk_le : k₀ ≤ m - 1 := by omega
    calc
      k₀ + 1 ≤ (m - 1) + 1 := Nat.add_le_add_right hk_le 1
      _ ≤ 2 ^ (m - 1) := Nat.lt_pow_self (by norm_num : 1 < 2)
  have hpow_ge_real : 4 / δ ≤ (2 ^ (m - 1) : ℝ) := by
    have hk_real : 4 / δ ≤ (k₀ : ℝ) := hk₀
    have hk1_real : ((k₀ + 1 : ℕ) : ℝ) ≤ (2 ^ (m - 1) : ℝ) := by exact_mod_cast hpow_ge_nat
    push_cast at hk1_real
    linarith
  have htwo_le : 2 ≤ (2 ^ (m - 1) : ℝ) * (δ / 2) := by
    have hmul := mul_le_mul_of_nonneg_right hpow_ge_real (by positivity : 0 ≤ δ / 2)
    have hfour : (4 / δ) * (δ / 2) = 2 := by
      field_simp [hδ.ne']
      norm_num
    linarith
  have hpow_m : (2 ^ m : ℝ) = 2 * (2 ^ (m - 1) : ℝ) := by
    have hm_sub : m = (m - 1) + 1 := (Nat.sub_add_cancel hm1).symm
    conv_lhs => rw [hm_sub, pow_succ']
  have hlow1 : (δ / 4) * (2 ^ m : ℝ) ≤ (2 ^ (m - 1) : ℝ) * δ - 2 := by
    rw [hpow_m]
    linarith
  have hlow2 : (2 ^ (m - 1) : ℝ) * δ - 2 ≤
      (2 ^ (m - 1) : ℝ) * ((1 - pe) * codeRate (partialDerivCode i (C m)) - Iminus) - 2 := by
    have hmul := mul_le_mul_of_nonneg_left hdiff_ge (by positivity : 0 ≤ (2 ^ (m - 1) : ℝ))
    linarith
  have hlogL_ge : (1 - pe) * Real.logb 2 L ≤ Real.logb 2 L := by
    have hlogL_nn : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) (by exact_mod_cast hL1)
    have h1mpe_le1 : 1 - pe ≤ 1 := by linarith
    calc
      (1 - pe) * Real.logb 2 L ≤ 1 * Real.logb 2 L :=
        mul_le_mul_of_nonneg_right h1mpe_le1 hlogL_nn
      _ = Real.logb 2 L := one_mul _
  have hlogb_bound : (δ / 4) * (2 ^ m : ℝ) ≤ Real.logb 2 L := by
    change (2 ^ (m - 1) : ℝ) * ((1 - pe) * codeRate (partialDerivCode i (C m)) - Iminus) - 2 ≤
      (1 - pe) * Real.logb 2 L at hnonasym
    linarith
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hexp_bound : Real.log 2 * ((δ / 4) * (2 ^ m : ℝ)) ≤ Real.log (L : ℝ) := by
    rw [Real.logb, le_div_iff₀ hlog2] at hlogb_bound
    linarith
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2)]
  calc
    Real.exp ((δ / 4 * (2 ^ m : ℝ)) * Real.log 2)
        = Real.exp (Real.log 2 * (δ / 4 * (2 ^ m : ℝ))) := by ring_nf
    _ ≤ Real.exp (Real.log (L : ℝ)) := Real.exp_le_exp.mpr hexp_bound
    _ = (L : ℝ) := Real.exp_log hL_pos

end ExponentialLowerBound

/-! ### 4. Non-degenerate intended-domain witnesses -/

section Witnesses

/-- Concrete non-degenerate `ListDecoder` witness with blocklength `2`, `4` messages,
strictly interior list size `2 < 4`, and strictly interior average error `< 1`. -/
theorem exists_nondegenerate_listDecoder :
    ∃ (dec : ListDecoder Bool 2 4),
      dec.listSize = 2 ∧
        (∀ y : Fin 2 → Bool, (dec.decode y).card = 2) ∧
        avgListError (fun x : ZMod 2 ↦
            InformationTheory.binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num)
              (decide (x = 1)))
          (fun m _ ↦ if (m : ℕ) < 2 then 0 else 1) dec.decode < 1 := by
  let S : Finset (Fin 4) := {0, 1}
  let dec : ListDecoder Bool 2 4 :=
    { decode := fun _ ↦ S
      listSize := 2
      card_le := fun _ ↦ by decide }
  refine ⟨dec, rfl, fun _ ↦ by change ({0, 1} : Finset (Fin 4)).card = 2; decide, ?_⟩
  rw [avgListError_def]
  let W : InformationTheory.DiscreteChannel (ZMod 2) Bool := fun x ↦
    InformationTheory.binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num) (decide (x = 1))
  let enc : Fin 4 → (Fin 2 → ZMod 2) := fun m _ ↦ if (m : ℕ) < 2 then 0 else 1
  have hterm : ∀ m : Fin 4,
      (∑ y : Fin 2 → Bool,
        if m ∈ dec.decode y then (0 : ℝ) else (InformationTheory.dmcExtend 2 W (enc m) y).toReal) =
        if (m : ℕ) < 2 then 0 else 1 := by
    intro m
    by_cases hm : m ∈ S
    · have hm2 : (m : ℕ) < 2 := by fin_cases m <;> simp_all [S]
      simp only [dec, hm, ↓reduceIte, Finset.sum_const_zero, hm2]
    · have hm2 : ¬(m : ℕ) < 2 := by fin_cases m <;> simp_all [S]
      simp only [dec, hm, ↓reduceIte, hm2]
      exact (InformationTheory.dmcExtend 2 W (enc m)).sum_toReal_eq_one
  rw [Fin.sum_univ_four, hterm 0, hterm 1, hterm 2, hterm 3]
  norm_num

/-- Non-degenerate intended-domain witness for `prop_expl`: the binary symmetric channel
$\mathrm{BSC}(1/4)$ satisfies $0 < I(W^{(-)}) < 1/2$, and the even-weight parity-check codes
$\mathcal{C}_m \subsetneq \mathbb{F}_2^{\mathbb{F}_2^m}$ satisfy $\bot < \mathcal{C}_m < \top$
and $\bot < \mathcal{C}_m^{(\mathbf{e}_i)} < \top$ with $1/2 \le R(\mathcal{C}_m^{(\mathbf{e}_i)}) <
1$
for every $m \ge 2$ and $i \in \mathrm{Fin}\, m$, forcing $L = 2^{\Omega(2^m)}$ at error threshold
$\varepsilon = 1/8$. -/
theorem exists_prop_expl_witness :
    ∃ (W : InformationTheory.DiscreteChannel (ZMod 2) Bool)
      (C : ∀ m : ℕ, TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2)),
      IsBMSChannel W ∧
      0 < symChannelMutualInfo (arikanMinus W) ∧
      symChannelMutualInfo (arikanMinus W) < 1 / 2 ∧
      symChannelMutualInfo (arikanMinus W) < (1 - (1 / 8 : ℝ)) * (1 / 2) ∧
      (∀ m ≥ 2, C m ≠ ⊥ ∧ C m ≠ ⊤) ∧
      (∀ m ≥ 2, ∀ i : Fin m,
        partialDerivCode i (C m) ≠ ⊥ ∧
        partialDerivCode i (C m) ≠ ⊤ ∧
        (1 / 2 : ℝ) ≤ codeRate (partialDerivCode i (C m)) ∧
        codeRate (partialDerivCode i (C m)) < 1) ∧
      (∃ c > 0, ∃ M₀ : ℕ, ∀ m ≥ M₀, ∀ i : Fin m,
        ∀ (e : partialDerivCode i (C m) ≃ Fin (Nat.card (partialDerivCode i (C m)))),
        ∀ (L : ℕ), 1 ≤ L →
        ∀ (dec : (HyperplaneCoord i → Bool × Bool) →
          Finset (Fin (Nat.card (partialDerivCode i (C m))))),
          (∀ y : HyperplaneCoord i → Bool × Bool, (dec y).card ≤ L) →
          coordAvgListError (arikanMinus W) (fun idx y ↦ (e.symm idx).1 y) dec ≤ 1 / 8 →
            (2 : ℝ) ^ (c * (2 ^ m : ℝ)) ≤ (L : ℝ)) := by
  let h0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  let h1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
  let W : InformationTheory.DiscreteChannel (ZMod 2) Bool :=
    fun x ↦ InformationTheory.binarySymmetricChannel (1 / 4) h0 h1 (decide (x = 1))
  let paritySum (m : ℕ) : ((Fin m → ZMod 2) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun f ↦ ∑ x : Fin m → ZMod 2, f x
      map_add' := fun f g ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun a f ↦ by simp [Finset.mul_sum] }
  let C : ∀ m : ℕ, TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2) :=
    fun m ↦ LinearMap.ker (paritySum m)
  have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a ↦ by
    fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl
  have hBMS : IsBMSChannel W := isBMSChannel_binarySymmetricChannel (1 / 4) h0 h1
  have htoReal_W : ∀ (x : ZMod 2) (y : Bool),
      (W x y).toReal = if y = decide (x = 1) then (3 / 4 : ℝ) else (1 / 4 : ℝ) := by
    intro x y
    change (InformationTheory.binarySymmetricChannel (1 / 4) h0 h1 (decide (x = 1)) y).toReal = _
    rw [InformationTheory.toReal_binarySymmetricChannel_apply]
    norm_num
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hout_eq :
      InformationTheory.pmfShannonEntropyReal
        (InformationTheory.channelOutputPMF (PMF.uniformFintype (ZMod 2)) (arikanMinus W)) =
        2 * Real.log 2 := by
    let unif := PMF.uniformFintype (ZMod 2)
    have hunif_toReal : ∀ u : ZMod 2, (unif u).toReal = 1 / 2 := fun u ↦ by
      simp [unif, PMF.uniformFintype_apply]
    have hvals : ∀ (u₀ : ZMod 2) (y₀ y₁ : Bool),
        (arikanMinus W u₀ (y₀, y₁)).toReal =
          if (y₀ != y₁) = decide (u₀ = 1) then (5 / 16 : ℝ) else (3 / 16 : ℝ) := by
      intro u₀ y₀ y₁
      rw [arikanMinus_apply, sum_zmod_two, ENNReal.toReal_mul, ENNReal.toReal_add
        (ENNReal.mul_ne_top ((W _).apply_ne_top _) ((W _).apply_ne_top _))
        (ENNReal.mul_ne_top ((W _).apply_ne_top _) ((W _).apply_ne_top _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul]
      have hhalf_r : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
      rw [hhalf_r]
      rcases hz2 u₀ with rfl | rfl
      · have h00 : (0 : ZMod 2) + 0 = 0 := by decide
        have h01 : (0 : ZMod 2) + 1 = 1 := by decide
        rw [h00, h01, htoReal_W, htoReal_W, htoReal_W, htoReal_W]
        cases y₀ <;> cases y₁ <;> norm_num
      · have h10 : (1 : ZMod 2) + 0 = 1 := by decide
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        rw [h10, h11, htoReal_W, htoReal_W, htoReal_W, htoReal_W]
        cases y₀ <;> cases y₁ <;> norm_num
    have hout_toReal : ∀ y : Bool × Bool,
        (InformationTheory.channelOutputPMF unif (arikanMinus W) y).toReal = 1 / 4 := by
      rintro ⟨y₀, y₁⟩
      rw [InformationTheory.toReal_channelOutputPMF_apply, sum_zmod_two, hunif_toReal 0,
        hunif_toReal 1, hvals 0 y₀ y₁, hvals 1 y₀ y₁]
      cases y₀ <;> cases y₁ <;> norm_num
    dsimp only [unif] at hout_toReal
    rw [InformationTheory.pmfShannonEntropyReal_def, Fintype.sum_prod_type]
    simp_rw [hout_toReal, Fintype.sum_bool]
    have h4 : Real.negMulLog (1 / 4 : ℝ) = (1 / 2 : ℝ) * Real.log 2 := by
      have hsq : (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) := by norm_num
      have hhalf : Real.negMulLog (1 / 2 : ℝ) = (1 / 2 : ℝ) * Real.log 2 := by
        rw [Real.negMulLog_def]; dsimp only; rw [one_div, Real.log_inv]; ring
      rw [hsq, Real.negMulLog_mul, hhalf]; ring
    rw [h4]; ring
  have h0_ent : InformationTheory.pmfShannonEntropyReal (arikanMinus W 0) =
      Real.log 2 + Real.binEntropy (3 / 8 : ℝ) := by
    have hvals : ∀ y₀ y₁ : Bool,
        (arikanMinus W 0 (y₀, y₁)).toReal =
          if y₀ = y₁ then (5 / 16 : ℝ) else (3 / 16 : ℝ) := by
      intro y₀ y₁
      rw [arikanMinus_apply, sum_zmod_two, ENNReal.toReal_mul, ENNReal.toReal_add
        (ENNReal.mul_ne_top ((W _).apply_ne_top _) ((W _).apply_ne_top _))
        (ENNReal.mul_ne_top ((W _).apply_ne_top _) ((W _).apply_ne_top _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul]
      have h00 : (0 : ZMod 2) + 0 = 0 := by decide
      have h01 : (0 : ZMod 2) + 1 = 1 := by decide
      rw [h00, h01, htoReal_W, htoReal_W, htoReal_W, htoReal_W]
      have hhalf_r : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
      rw [hhalf_r]
      cases y₀ <;> cases y₁ <;> norm_num
    rw [InformationTheory.pmfShannonEntropyReal_def, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool, hvals]
    simp only [ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true]
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have h5 : (5 / 16 : ℝ) = (5 / 8 : ℝ) * (1 / 2 : ℝ) := by norm_num
    have h3 : (3 / 16 : ℝ) = (3 / 8 : ℝ) * (1 / 2 : ℝ) := by norm_num
    have hhalf : Real.negMulLog (1 / 2 : ℝ) = (1 / 2 : ℝ) * Real.log 2 := by
      rw [Real.negMulLog_def]; dsimp only; rw [one_div, Real.log_inv]; ring
    rw [h5, h3, Real.negMulLog_mul, Real.negMulLog_mul, hhalf]
    norm_num; ring
  have h1_ent : InformationTheory.pmfShannonEntropyReal (arikanMinus W 1) =
      InformationTheory.pmfShannonEntropyReal (arikanMinus W 0) := by
    obtain ⟨σ, _, hWσ⟩ := hBMS.arikanMinus
    rw [InformationTheory.pmfShannonEntropyReal_def,
      InformationTheory.pmfShannonEntropyReal_def, ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hWσ y]
  have hMI_eq : symChannelMutualInfo (arikanMinus W) =
      1 - Real.binEntropy (3 / 8 : ℝ) / Real.log 2 := by
    rw [symChannelMutualInfo_def, InformationTheory.channelMutualInfo_def, hout_eq, sum_zmod_two,
      h1_ent, h0_ent]
    have hunif_toReal : ∀ x : ZMod 2, (PMF.uniformFintype (ZMod 2) x).toReal = 1 / 2 := by
      intro x
      rw [PMF.uniformFintype_apply, ZMod.card, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      norm_num
    rw [hunif_toReal 0, hunif_toReal 1]
    have hnum : 2 * Real.log 2 -
        ((1 / 2 : ℝ) * (Real.log 2 + Real.binEntropy (3 / 8 : ℝ)) +
          (1 / 2 : ℝ) * (Real.log 2 + Real.binEntropy (3 / 8 : ℝ))) =
        Real.log 2 - Real.binEntropy (3 / 8 : ℝ) := by ring
    rw [hnum, sub_div, div_self hlog2.ne']
  have hbin_lt_log2 : Real.binEntropy (3 / 8 : ℝ) < Real.log 2 := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def]
    have h43 : Real.log (4 / 3 : ℝ) < 1 / 3 := by
      linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
        (by norm_num : (4 / 3 : ℝ) ≠ 1)]
    have h45 : Real.log (4 / 5 : ℝ) < -(1 / 5) := by
      linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 5)
        (by norm_num : (4 / 5 : ℝ) ≠ 1)]
    have hsplit3 : Real.log (3 / 8 : ℝ) = Real.log (1 / 2 : ℝ) - Real.log (4 / 3 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; ring_nf
    have hsplit5 : Real.log (1 - (3 / 8 : ℝ)) = Real.log (1 / 2 : ℝ) - Real.log (4 / 5 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; ring_nf
    have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [hsplit3, hsplit5, hlog_half]
    linarith
  have hbin_gt_half_log2 : (11 / 16 : ℝ) * Real.log 2 < Real.binEntropy (3 / 8 : ℝ) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def]
    have h83 : Real.log 2 < Real.log (8 / 3 : ℝ) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    have h85 : Real.log 2 < 2 * Real.log (8 / 5 : ℝ) := by
      rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 8 / 5) 2]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    have h38 : -Real.log (3 / 8 : ℝ) = Real.log (8 / 3 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    have h58 : -Real.log (1 - (3 / 8 : ℝ)) = Real.log (8 / 5 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    linarith [show -(3 / 8 : ℝ) * Real.log (3 / 8) + -(1 - 3 / 8 : ℝ) * Real.log (1 - 3 / 8) =
        (3 / 8 : ℝ) * (-Real.log (3 / 8)) + (5 / 8 : ℝ) * (-Real.log (1 - 3 / 8)) by ring]
  have hMI_pos : 0 < symChannelMutualInfo (arikanMinus W) := by
    rw [hMI_eq, sub_pos, div_lt_one hlog2]; exact hbin_lt_log2
  have hMI_lt : symChannelMutualInfo (arikanMinus W) < 5 / 16 := by
    rw [hMI_eq, sub_lt_iff_lt_add]
    have hdiv : (11 / 16 : ℝ) < Real.binEntropy (3 / 8 : ℝ) / Real.log 2 := by
      rw [lt_div_iff₀ hlog2]; exact hbin_gt_half_log2
    linarith
  have hMI_lt_half : symChannelMutualInfo (arikanMinus W) < 1 / 2 := by linarith
  have hε : symChannelMutualInfo (arikanMinus W) < (1 - (1 / 8 : ℝ)) * (1 / 2) := by linarith
  have hC_proper : ∀ m ≥ 2, C m ≠ ⊥ ∧ C m ≠ ⊤ := by
    intro m hm
    refine ⟨?_, ?_⟩
    · intro hbot
      have hmem : (fun _ : Fin m → ZMod 2 ↦ (1 : ZMod 2)) ∈ C m := by
        change paritySum m (fun _ ↦ 1) = 0
        simp only [paritySum, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_const,
          Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, nsmul_eq_mul, mul_one]
        have hdvd : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
        exact (ZMod.natCast_eq_zero_iff (2 ^ m) 2).mpr hdvd
      rw [hbot, Submodule.mem_bot] at hmem
      exact one_ne_zero (congrFun hmem 0)
    · intro htop
      have hmem : Pi.single (0 : Fin m → ZMod 2) (1 : ZMod 2) ∈ C m := by
        rw [htop]; exact Submodule.mem_top
      change paritySum m (Pi.single 0 1) = 0 at hmem
      simp only [paritySum, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_pi_single',
        Finset.mem_univ, ↓reduceIte] at hmem
      exact one_ne_zero hmem
  have hderiv_props : ∀ m ≥ 2, ∀ i : Fin m,
      partialDerivCode i (C m) ≠ ⊥ ∧
      partialDerivCode i (C m) ≠ ⊤ ∧
      (1 / 2 : ℝ) ≤ codeRate (partialDerivCode i (C m)) ∧
      codeRate (partialDerivCode i (C m)) < 1 := by
    intro m hm i
    let hypSum : (HyperplaneCoord i → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun g ↦ ∑ y : HyperplaneCoord i, g y
        map_add' := fun g₁ g₂ ↦ by simp [Finset.sum_add_distrib]
        map_smul' := fun a g ↦ by simp [Finset.mul_sum] }
    let ei : Fin m → ZMod 2 := Pi.single i 1
    have hbij_split : ∀ f : (Fin m → ZMod 2) → ZMod 2,
        paritySum m f = hypSum (partialDerivRestrict i f) := fun f ↦ by
      let S₀ : Finset (Fin m → ZMod 2) := Finset.univ.filter fun x ↦ x i = 0
      let S₁ : Finset (Fin m → ZMod 2) := Finset.univ.filter fun x ↦ x i ≠ 0
      have hpart : S₀ ∪ S₁ = Finset.univ := by
        ext x; simp [S₀, S₁, em]
      have hdisj : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun x h0 h1 ↦
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h0).2
      have h2_add : ∀ z : Fin m → ZMod 2, z + ei + ei = z := fun z ↦ by
        ext j; by_cases hji : j = i
        · subst hji; simp only [ei, Pi.add_apply, Pi.single_eq_same, add_assoc]
          rcases hz2 (z j) with hz0 | hz0 <;> (rw [hz0]; decide)
        · simp [ei, Pi.single_eq_of_ne hji]
      have hS₁ : (∑ x ∈ S₁, f x) = ∑ x ∈ S₀, f (x + ei) := by
        refine Finset.sum_bij (fun x _ ↦ x + ei) ?_ ?_ ?_ ?_
        · intro x hx
          have hxi : x i ≠ 0 := (Finset.mem_filter.mp hx).2
          have hxi1 : x i = 1 := (hz2 (x i)).resolve_left hxi
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [ei, Pi.add_apply, Pi.single_eq_same, hxi1]; decide
        · intro x _ y _ heq
          have h := congrArg (· + ei) heq
          rwa [h2_add, h2_add] at h
        · intro x hx
          have hxi0 : x i = 0 := (Finset.mem_filter.mp hx).2
          refine ⟨x + ei, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, h2_add x⟩
          simp [ei, hxi0]
        · intro x _
          rw [h2_add x]
      have hS₀_hyp : (∑ x ∈ S₀, (f (x + ei) + f x)) =
          ∑ y : HyperplaneCoord i, partialDerivRestrict i f y := by
        refine Finset.sum_bij' (fun x hx ↦ (⟨x, (Finset.mem_filter.mp hx).2⟩ : HyperplaneCoord i))
          (fun y _ ↦ (y : {x : Fin m → ZMod 2 // x i = 0}).1) ?_ ?_ ?_ ?_ ?_
        · intro x _; exact Finset.mem_univ _
        · intro y _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩
        · intro _ _; rfl
        · intro y _; exact Subtype.ext rfl
        · intro x _; change f (x + ei) + f x = partialDeriv i f x
          rw [partialDeriv_apply_zmod_two, add_comm]
      change ∑ x : Fin m → ZMod 2, f x = ∑ y : HyperplaneCoord i, partialDerivRestrict i f y
      rw [← hpart, Finset.sum_union hdisj, hS₁, add_comm, ← Finset.sum_add_distrib, hS₀_hyp]
    have hker_eq : partialDerivCode i (C m) = LinearMap.ker hypSum := by
      apply le_antisymm
      · rintro _ ⟨f, hfC, rfl⟩
        change hypSum (partialDerivRestrict i f) = 0
        rw [← hbij_split f]; exact hfC
      · intro g hg
        rw [mem_partialDerivCode_iff]
        let f : (Fin m → ZMod 2) → ZMod 2 := fun x ↦
          if x i = 1 then g ⟨Function.update x i 0, by simp⟩ else 0
        have hf_deriv : partialDerivRestrict i f = g := by
          ext y
          rw [partialDerivRestrict_apply, partialDeriv_apply_zmod_two]
          let y' : {z : Fin m → ZMod 2 // z i = 0} := y
          change f (y'.1 + ei) + f y'.1 = g y'
          have hy0 : y'.1 i = 0 := y'.2
          have hshift : (y'.1 + ei) i = 1 := by
            rw [Pi.add_apply]; dsimp [ei]; rw [Pi.single_eq_same, hy0, zero_add]
          have hupd : Function.update (y'.1 + ei) i 0 = y'.1 := by
            ext j; by_cases hji : j = i
            · subst hji; simp [hy0]
            · simp [ei, Function.update_of_ne hji, Pi.single_eq_of_ne hji]
          have hf0 : f y'.1 = 0 := by
            dsimp [f]; split_ifs with h
            · exfalso; exact absurd (hy0.symm.trans h) (by decide)
            · rfl
          have hf1 : f (y'.1 + ei) = g y' := by
            dsimp [f]; split_ifs with h
            · exact congrArg g (Subtype.ext hupd)
            · exact False.elim (h hshift)
          rw [hf1, hf0, add_zero]
        have hfC : f ∈ C m := by
          change paritySum m f = 0
          rw [hbij_split f, hf_deriv]
          exact hg
        exact ⟨f, hfC, hf_deriv⟩
    have hsurj : Function.Surjective hypSum := by
      classical
      intro z
      let pt : HyperplaneCoord i := ⟨0, rfl⟩
      refine ⟨fun y ↦ if y = pt then z else 0, ?_⟩
      change ∑ y : HyperplaneCoord i, (if y = pt then z else 0) = z
      simp
    have hdim_add : Module.finrank (ZMod 2) (partialDerivCode i (C m)) + 1 = 2 ^ (m - 1) := by
      rw [hker_eq]
      have hrk := LinearMap.finrank_range_add_finrank_ker hypSum
      have hrange : LinearMap.range hypSum = ⊤ := LinearMap.range_eq_top.mpr hsurj
      rw [hrange, finrank_top, Module.finrank_self,
        Module.finrank_fintype_fun_eq_card (ZMod 2), card_hyperplaneCoord] at hrk
      omega
    have hpow2 : 2 ≤ 2 ^ (m - 1) := by
      have : 1 ≤ m - 1 := by omega
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) this
    have hne_bot : partialDerivCode i (C m) ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hdim_add
      omega
    have hne_top : partialDerivCode i (C m) ≠ ⊤ := by
      intro htop
      have htop_dim : Module.finrank (ZMod 2) (partialDerivCode i (C m)) = 2 ^ (m - 1) := by
        rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card (ZMod 2), card_hyperplaneCoord]
      omega
    have hrate_ge : (1 / 2 : ℝ) ≤ codeRate (partialDerivCode i (C m)) := by
      rw [codeRate_def, card_hyperplaneCoord]
      have hdim_r : (Module.finrank (ZMod 2) (partialDerivCode i (C m)) : ℝ) =
          (2 : ℝ) ^ (m - 1) - 1 := by
        have h1 : (Module.finrank (ZMod 2) (partialDerivCode i (C m)) : ℝ) + 1 =
            ((2 ^ (m - 1) : ℕ) : ℝ) := by exact_mod_cast hdim_add
        push_cast at h1; linarith
      have hpow2_r : (2 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by exact_mod_cast hpow2
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := by positivity
      rw [hdim_r, Nat.cast_pow, Nat.cast_ofNat, le_div_iff₀ hpos]
      linarith
    have hrate_lt : codeRate (partialDerivCode i (C m)) < 1 := by
      rw [codeRate_def, card_hyperplaneCoord]
      have hdim_lt : (Module.finrank (ZMod 2) (partialDerivCode i (C m)) : ℝ) <
          (2 : ℝ) ^ (m - 1) := by
        have : Module.finrank (ZMod 2) (partialDerivCode i (C m)) < 2 ^ (m - 1) := by omega
        exact_mod_cast this
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := by positivity
      rw [Nat.cast_pow, Nat.cast_ofNat, div_lt_one hpos]
      exact hdim_lt
    exact ⟨hne_bot, hne_top, hrate_ge, hrate_lt⟩
  have hrate_all : ∀ m ≥ 2, ∀ i : Fin m, (1 / 2 : ℝ) ≤ codeRate (partialDerivCode i (C m)) :=
    fun m hm i ↦ (hderiv_props m hm i).2.2.1
  exact ⟨W, C, hBMS, hMI_pos, hMI_lt_half, hε, hC_proper, hderiv_props,
    prop_expl W hBMS (1 / 2) hMI_lt_half (1 / 8) hε C 2 (by omega) hrate_all⟩

end Witnesses

end Papers.arxiv_2104_06084

end
