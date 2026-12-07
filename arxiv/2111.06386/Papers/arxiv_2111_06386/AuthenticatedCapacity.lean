module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Graves, Allison Beemer, Jorg Kliewer,
   Oliver Kosut, Paul L. Yu, "Keyless Authentication for AWGN Channels", arXiv:2111.06386,
   https://arxiv.org/abs/2111.06386, DOI: https://doi.org/10.1109/tit.2022.3205886. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2111_06386.AwgnPairwiseBound
public import Papers.arxiv_2111_06386.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.LiminfLimsup
import Papers.arxiv_2111_06386.AddNoiseAsymptotic
import Papers.arxiv_2111_06386.AwgnAchievability
import Papers.arxiv_2111_06386.AwgnConverse
import Papers.arxiv_2111_06386.DecimationAsymptotic
import Papers.arxiv_2111_06386.DecimationDetector
import Papers.arxiv_2111_06386.OverlayCodes
import TauCeti.MeasureTheory.Measure.Real

/-!
# Authenticated Capacity of the AWGN Channel (`thm:cap`)

Formalizes the targeted-vs-untargeted false authentication bounds (`main.tex:468-478`), the
impersonation-attack reduction (`remark:iwonderifthiswill work`, `remark:alwayson`), the zero-rate
and positive-noise (`0 < ρAdv`) achievability proofs via Shannon AWGN coding
(`awgn_shannon_achievability_uniform_noise`), overlay code embedding
(`exists_overlayCode_eventually`, `overlayCode_embed`), and repaired Code Modification 2
(`decimationModification_asymptotic_exists`), the AWGN weak converse (`awgn_shannon_converse`),
the noiseless-adversary (`ρAdv = 0`) converse, and the authenticated capacity theorem (`thm:cap`)
from Graves, Beemer, Kliewer, Kosut, and Yu, *"Keyless Authentication for AWGN Channels"*,
`arXiv:2111.06386`.

## Main declarations

- `Papers.arxiv_2111_06386.adversaryFalseAuthEventProb_eq_sum`,
  `Papers.arxiv_2111_06386.targetedFalseAuthProb_le_falseAuthProb`: sum decomposition and
  comparison between targeted and untargeted false authentication (`main.tex:468-478`).
- `Papers.arxiv_2111_06386.impersonation_eq_adversaryFalseAuthEventProb`,
  `Papers.arxiv_2111_06386.impersonation_le_falseAuthProb`: impersonation attacks against a
  designated non-transmitting symbol (`remark:iwonderifthiswill work`).
- `Papers.arxiv_2111_06386.isAchievableAuthRate_zero`,
  `Papers.arxiv_2111_06386.isAchievableAuthRate_le_awgnChannelCapacity`,
  `Papers.arxiv_2111_06386.isAchievableAuthRate_of_lt_awgnChannelCapacity`: achievability and
  converse bounds for authenticated rates.
- `Papers.arxiv_2111_06386.falseAuthProb_ge_one_sub_codeErrorProb_of_rhoAdv_zero`,
  `Papers.arxiv_2111_06386.not_isAchievableAuthRate_of_pos_of_rhoAdv_zero`: zero-capacity
  converse when the adversary observes a noiseless copy (`ρAdv = 0`).
- `Papers.arxiv_2111_06386.authenticatedCapacity_eq`,
  `Papers.arxiv_2111_06386.authenticatedCapacity_eq_log`: characterization of the authenticated
  capacity `c(ρ, ρDec, ρAdv)` (`thm:cap`).

## Source correspondence

In `main.tex`:
- Section `sec:opparam`, Remark after `def:pa` (lines 468–478):
  `adversaryFalseAuthEventProb_eq_sum`, `targetedFalseAuthProb_le_falseAuthProb`.
- Section `sec:model`, Remark `remark:iwonderifthiswill work` (lines 479–504) and Section
  `sec:results`, Remark `remark:alwayson` (lines 749–754):
  `impersonation_eq_adversaryFalseAuthEventProb`, `impersonation_le_falseAuthProb`.
- Section `sec:results`, Theorem `thm:cap` (lines 1018–1020) and Appendix `app:cap`
  (lines 2507–2569): `isAchievableAuthRate_of_lt_awgnChannelCapacity`,
  `falseAuthProb_ge_one_sub_codeErrorProb_of_rhoAdv_zero`, `authenticatedCapacity_eq`,
  `authenticatedCapacity_eq_log`.

## Formalization Notes

None in `thm:cap` itself; the positive-noise achievability proof supplies the repaired
`cor:2ndcode` rate hypothesis `0 < r0 ≤ r_{H_n}` and schedule verification `log n = o(n ρ_{Δ,n}²)`
from `DecimationAsymptotic`. See `Papers/arxiv_2111_06386/README.md`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Real Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2111_06386

/-! ### 1. Basic bounds on operational probabilities and impersonation attacks -/

/-- Nonnegativity of `adversaryFalseAuthEventProb`. -/
theorem adversaryFalseAuthEventProb_nonneg {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : StochasticCode M n) (ρDec ρAdv : ℝ) (Z : (Fin n → ℝ) × M → (Fin n → ℝ)) (a : M) :
    0 ≤ adversaryFalseAuthEventProb H ρDec ρAdv Z a := by
  rw [adversaryFalseAuthEventProb_def H ρDec ρAdv Z a]
  exact measureReal_nonneg

/-- Upper bound `≤ 1` on `adversaryFalseAuthEventProb`. -/
theorem adversaryFalseAuthEventProb_le_one {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : StochasticCode M n) (ρDec ρAdv : ℝ) (Z : (Fin n → ℝ) × M → (Fin n → ℝ)) (a : M) :
    adversaryFalseAuthEventProb H ρDec ρAdv Z a ≤ 1 := by
  rw [adversaryFalseAuthEventProb_def H ρDec ρAdv Z a]
  exact measureReal_le_one

/-- Nonnegativity of `adversarySuccessProb`. -/
theorem adversarySuccessProb_nonneg {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : StochasticCode M n) (ρDec ρAdv : ℝ)
    (Z : (Fin n → ℝ) × M → (Fin n → ℝ)) (a b : M) :
    0 ≤ adversarySuccessProb H ρDec ρAdv Z a b := by
  rw [adversarySuccessProb_def H ρDec ρAdv Z a b]
  exact measureReal_nonneg

/-- Upper bound `≤ 1` on `adversarySuccessProb`. -/
theorem adversarySuccessProb_le_one {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : StochasticCode M n) (ρDec ρAdv : ℝ)
    (Z : (Fin n → ℝ) × M → (Fin n → ℝ)) (a b : M) :
    adversarySuccessProb H ρDec ρAdv Z a b ≤ 1 := by
  rw [adversarySuccessProb_def H ρDec ρAdv Z a b]
  exact measureReal_le_one

/-- Nonnegativity of `falseAuthProb`. -/
theorem falseAuthProb_nonneg {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : StochasticCode M n) (ρDec ρAdv : ℝ) :
    0 ≤ falseAuthProb H ρDec ρAdv := by
  rw [falseAuthProb_def]
  exact Real.sSup_nonneg fun q hq ↦ by
    rcases hq with ⟨Z, a, _, rfl⟩
    exact adversaryFalseAuthEventProb_nonneg H ρDec ρAdv Z a

/-- Upper bound `≤ 1` on `falseAuthProb`. -/
theorem falseAuthProb_le_one {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : StochasticCode M n) (ρDec ρAdv : ℝ) :
    falseAuthProb H ρDec ρAdv ≤ 1 := by
  rw [falseAuthProb_def]
  exact Real.sSup_le (fun q hq ↦ by
    rcases hq with ⟨Z, a, _, rfl⟩
    exact adversaryFalseAuthEventProb_le_one H ρDec ρAdv Z a) zero_le_one

/-- Nonnegativity of `targetedFalseAuthProb`. -/
theorem targetedFalseAuthProb_nonneg {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : StochasticCode M n) (ρDec ρAdv : ℝ) :
    0 ≤ targetedFalseAuthProb H ρDec ρAdv := by
  rw [targetedFalseAuthProb_def]
  exact Real.sSup_nonneg fun q hq ↦ by
    rcases hq with ⟨Z, a, b, _, _, rfl⟩
    exact adversarySuccessProb_nonneg H ρDec ρAdv Z a b

/-- Upper bound `≤ 1` on `targetedFalseAuthProb`. -/
theorem targetedFalseAuthProb_le_one {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : StochasticCode M n) (ρDec ρAdv : ℝ) :
    targetedFalseAuthProb H ρDec ρAdv ≤ 1 := by
  rw [targetedFalseAuthProb_def]
  exact Real.sSup_le (fun q hq ↦ by
    rcases hq with ⟨Z, a, b, _, _, rfl⟩
    exact adversarySuccessProb_le_one H ρDec ρAdv Z a b) zero_le_one

/-- Any measurable attack on message `m0` is bounded above by `falseAuthProb` (covers both
substitution attacks and always-on impersonation protection as in `remark:alwayson`). -/
theorem adversaryFalseAuthEventProb_le_falseAuthProb {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : StochasticCode M n) (ρDec ρAdv : ℝ)
    {Z : (Fin n → ℝ) × M → (Fin n → ℝ)} (hZ : Measurable Z) (m0 : M) :
    adversaryFalseAuthEventProb H ρDec ρAdv Z m0 ≤ falseAuthProb H ρDec ρAdv := by
  rw [falseAuthProb_def]
  refine le_csSup ⟨1, fun q hq ↦ by
    rcases hq with ⟨Z', a', _, rfl⟩
    exact adversaryFalseAuthEventProb_le_one H ρDec ρAdv Z' a'⟩ ?_
  exact ⟨Z, m0, hZ, rfl⟩

/-- Decomposition of the untargeted false-authentication probability as the sum of targeted
false-authentication probabilities over all `b ≠ a` (`main.tex:470-476`). -/
theorem adversaryFalseAuthEventProb_eq_sum {M : Type*} [MeasurableSpace M]
    [MeasurableSingletonClass M] [Fintype M] [DecidableEq M] {n : ℕ}
    (H : StochasticCode M n) (ρDec ρAdv : ℝ)
    {Z : (Fin n → ℝ) × M → (Fin n → ℝ)} (hZ : Measurable Z) (a : M) :
    adversaryFalseAuthEventProb H ρDec ρAdv Z a =
      ∑ b ∈ Finset.univ.erase a, adversarySuccessProb H ρDec ρAdv Z a b := by
  let g : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ :=
    fun p ↦ p.1 + p.2.2 + Z (p.1 + p.2.1, a)
  have hg : Measurable g :=
    (measurable_fst.add measurable_snd.snd).add
      (hZ.comp ((measurable_fst.add measurable_snd.fst).prodMk measurable_const))
  let S (b : M) : Set ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) :=
    {p | H.decoder (g p) = Sum.inl b}
  have hS_meas : ∀ b : M, MeasurableSet (S b) := fun b ↦
    (H.measurable_decoder.comp hg) (measurableSet_singleton_inl_full b)
  have hdisj : ((Finset.univ.erase a : Finset M) : Set M).PairwiseDisjoint S := by
    intro b₁ _ b₂ _ hne
    refine Set.disjoint_left.mpr fun p h1 h2 ↦ ?_
    dsimp only [S] at h1 h2
    exact hne (Sum.inl.inj (h1.symm.trans h2))
  have hunion :
      {p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) |
        H.decoder (g p) ∉ ({Sum.inl a, Sum.inr ()} : Set (M ⊕ Unit))} =
      ⋃ b ∈ Finset.univ.erase a, S b := by
    ext p
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, not_or, mem_iUnion,
      Finset.mem_erase, S]
    constructor
    · rintro ⟨hna, hnb⟩
      cases hd : H.decoder (g p) with
      | inl m =>
          refine ⟨m, ⟨fun hm ↦ hna (by subst hm; exact hd), Finset.mem_univ m⟩, rfl⟩
      | inr u =>
          cases u
          exact (hnb hd).elim
    · rintro ⟨b, ⟨hba, _⟩, hdb⟩
      rw [hdb]
      exact ⟨fun h ↦ hba (Sum.inl.inj h), by simp⟩
  rw [adversaryFalseAuthEventProb_def]
  change (channelNoiseJoint H ρDec ρAdv a).real
      {p | H.decoder (g p) ∉ ({Sum.inl a, Sum.inr ()} : Set (M ⊕ Unit))} = _
  rw [hunion, measureReal_biUnion_finset hdisj (fun b _ ↦ hS_meas b)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [adversarySuccessProb_def]

/-- Small maximum probability of false authentication implies small maximum probability of targeted
false authentication: `α*_H ≤ α_H` (`main.tex:468-478`). -/
theorem targetedFalseAuthProb_le_falseAuthProb {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : StochasticCode M n) (ρDec ρAdv : ℝ) :
    targetedFalseAuthProb H ρDec ρAdv ≤ falseAuthProb H ρDec ρAdv := by
  rw [targetedFalseAuthProb_def]
  refine Real.sSup_le (fun q hq ↦ ?_) (falseAuthProb_nonneg H ρDec ρAdv)
  rcases hq with ⟨Z, a, b, hZ, hab, rfl⟩
  have hsub :
      {p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) |
        H.decoder (p.1 + p.2.2 + Z (p.1 + p.2.1, a)) = Sum.inl b} ⊆
      {p | H.decoder (p.1 + p.2.2 + Z (p.1 + p.2.1, a)) ∉
        ({Sum.inl a, Sum.inr ()} : Set (M ⊕ Unit))} := by
    intro p hp hmem
    simp only [mem_ofPred_eq] at hp
    simp only [mem_insert_iff, mem_singleton_iff, hp] at hmem
    rcases hmem with h1 | h2
    · exact hab (Sum.inl.inj h1).symm
    · cases h2
  have h1 :
      adversarySuccessProb H ρDec ρAdv Z a b ≤ adversaryFalseAuthEventProb H ρDec ρAdv Z a := by
    rw [adversarySuccessProb_def, adversaryFalseAuthEventProb_def]
    exact measureReal_mono hsub (measure_ne_top _ _)
  exact h1.trans (adversaryFalseAuthEventProb_le_falseAuthProb H ρDec ρAdv hZ a)

/-- Nonnegativity of `codeErrorProb`. -/
theorem codeErrorProb_nonneg {M : Type*} [MeasurableSpace M] [Fintype M] {n : ℕ}
    (H : StochasticCode M n) (ρDec : ℝ) :
    0 ≤ codeErrorProb H ρDec := by
  rw [codeErrorProb_def H ρDec]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg _)

/-- Upper bound `≤ 1` on `codeErrorProb`. -/
theorem codeErrorProb_le_one {M : Type*} [MeasurableSpace M] [Fintype M] {n : ℕ}
    (H : StochasticCode M n) (ρDec : ℝ) :
    codeErrorProb H ρDec ≤ 1 := by
  rw [codeErrorProb_def]
  by_cases hM : Fintype.card M = 0
  · simp [hM]
  · refine (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM))).mpr ?_
    calc ∑ m : M, ((H.encoder m) ∗ iidGaussian n ρDec).real
          {y : Fin n → ℝ | H.decoder y ≠ Sum.inl m}
        ≤ ∑ _m : M, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ measureReal_le_one
      _ = (Fintype.card M : ℝ) := by simp

/-- For a designated non-transmitting symbol `m0` with `H.encoder m0 = Measure.dirac 0`, the
impersonation attack false-authentication probability equals `adversaryFalseAuthEventProb`
(`remark:iwonderifthiswill work`, `main.tex:489-498`). -/
theorem impersonation_eq_adversaryFalseAuthEventProb {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : StochasticCode M n) (ρDec ρAdv : ℝ)
    (Z : (Fin n → ℝ) × M → (Fin n → ℝ)) (m0 : M) (hm0 : H.encoder m0 = Measure.dirac 0) :
    ((iidGaussian n ρAdv).prod (iidGaussian n ρDec)).real
        {q : (Fin n → ℝ) × (Fin n → ℝ) |
          H.decoder (q.2 + Z (q.1, m0)) ∉ ({Sum.inl m0, Sum.inr ()} : Set (M ⊕ Unit))} =
      adversaryFalseAuthEventProb H ρDec ρAdv Z m0 := by
  rw [adversaryFalseAuthEventProb_def, channelNoiseJoint_def, hm0]
  let ν : Measure ((Fin n → ℝ) × (Fin n → ℝ)) :=
    (iidGaussian n ρAdv).prod (iidGaussian n ρDec)
  let E : Set ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) :=
    {p | H.decoder (p.1 + p.2.2 + Z (p.1 + p.2.1, m0)) ∉
      ({Sum.inl m0, Sum.inr ()} : Set (M ⊕ Unit))}
  have hemb :
      MeasurableEmbedding (Prod.mk (0 : Fin n → ℝ) :
        (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) :=
    MeasurableEmbedding.prodMk_left (0 : Fin n → ℝ) MeasurableEmbedding.id
  have hprod : (Measure.dirac (0 : Fin n → ℝ)).prod ν = ν.map (Prod.mk (0 : Fin n → ℝ)) := by
    refine Measure.prod_eq fun s t hs ht ↦ ?_
    rw [hemb.map_apply, Measure.dirac_apply' _ hs]
    by_cases h0 : (0 : Fin n → ℝ) ∈ s
    · have hpre : Prod.mk (0 : Fin n → ℝ) ⁻¹' (s ×ˢ t) = t := by ext q; simp [h0]
      rw [hpre, Set.indicator_of_mem h0, Pi.one_apply, one_mul]
    · have hpre : Prod.mk (0 : Fin n → ℝ) ⁻¹' (s ×ˢ t) = ∅ := by ext q; simp [h0]
      rw [hpre, Set.indicator_of_notMem h0, zero_mul, measure_empty]
  have hpre : Prod.mk (0 : Fin n → ℝ) ⁻¹' E =
      {q : (Fin n → ℝ) × (Fin n → ℝ) |
        H.decoder (q.2 + Z (q.1, m0)) ∉ ({Sum.inl m0, Sum.inr ()} : Set (M ⊕ Unit))} := by
    ext q; simp [E]
  have hmap_real : (ν.map (Prod.mk (0 : Fin n → ℝ))).real E =
      ν.real (Prod.mk (0 : Fin n → ℝ) ⁻¹' E) := by
    simp only [Measure.real, hemb.map_apply]
  change ν.real {q : (Fin n → ℝ) × (Fin n → ℝ) |
    H.decoder (q.2 + Z (q.1, m0)) ∉ ({Sum.inl m0, Sum.inr ()} : Set (M ⊕ Unit))} =
    ((Measure.dirac 0).prod ν).real E
  rw [hprod, hmap_real, hpre]

/-- When a designated symbol `m0` encodes the zero vector (`H.encoder m0 = Measure.dirac 0`),
the supremum impersonation false-authentication probability is bounded above by `falseAuthProb`
(`remark:iwonderifthiswill work`, `main.tex:491-497`). -/
theorem impersonation_le_falseAuthProb {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : StochasticCode M n) (ρDec ρAdv : ℝ)
    (m0 : M) (hm0 : H.encoder m0 = Measure.dirac 0) :
    sSup {q : ℝ | ∃ (Z : (Fin n → ℝ) × M → (Fin n → ℝ)), Measurable Z ∧
      q = ((iidGaussian n ρAdv).prod (iidGaussian n ρDec)).real
        {p : (Fin n → ℝ) × (Fin n → ℝ) |
          H.decoder (p.2 + Z (p.1, m0)) ∉ ({Sum.inl m0, Sum.inr ()} : Set (M ⊕ Unit))}} ≤
      falseAuthProb H ρDec ρAdv := by
  refine Real.sSup_le (fun q hq ↦ ?_) (falseAuthProb_nonneg H ρDec ρAdv)
  rcases hq with ⟨Z, hZ, rfl⟩
  rw [impersonation_eq_adversaryFalseAuthEventProb H ρDec ρAdv Z m0 hm0]
  exact adversaryFalseAuthEventProb_le_falseAuthProb H ρDec ρAdv hZ m0

/-! ### 2. Trivial zero-rate achievability, monotonicity, and general AWGN converse -/

/-- Rate `0` is always achievable for any nonnegative power constraint `ρ ≥ 0` via a single-message
trivial code. -/
theorem isAchievableAuthRate_zero {ρ : ℝ} (hρ : 0 ≤ ρ) (ρDec ρAdv : ℝ) :
    IsAchievableAuthRate ρ ρDec ρAdv 0 := by
  rw [isAchievableAuthRate_def]
  let M : ℕ → Type := fun _ ↦ Unit
  let H : ∀ n, StochasticCode (M n) n := fun n ↦
    { encoder := fun _ ↦ Measure.dirac 0
      isProbabilityMeasure_encoder := fun _ ↦ inferInstance
      decoder := fun _ ↦ Sum.inl ()
      measurable_decoder := measurable_const }
  have hcw : ∀ (n : ℕ) (m : M n), codewordPower (H n) m = 0 := fun n m ↦ by
    simp [codewordPower_def, H]
  have hpow0 : ∀ n : ℕ, codePower (H n) = 0 := fun n ↦ by
    rw [codePower_of_nonempty]
    simp [hcw n]
  have hrate0 : ∀ n : ℕ, codeRate (H n) = 0 := fun n ↦ by
    rw [codeRate_def]; simp [M]
  have herr0 : ∀ n : ℕ, codeErrorProb (H n) ρDec = 0 := fun n ↦ by
    rw [codeErrorProb_def]
    have hm : ∀ m : M n,
        ((H n).encoder m ∗ iidGaussian n ρDec).real
          {y : Fin n → ℝ | (H n).decoder y ≠ Sum.inl m} = 0 := fun m ↦ by
      cases m; simp [H]
    simp [hm]
  have hauth0 : ∀ n : ℕ, falseAuthProb (H n) ρDec ρAdv = 0 := fun n ↦ by
    rw [falseAuthProb_def]
    have hsub : ∀ q ∈ {q : ℝ | ∃ (Z : (Fin n → ℝ) × M n → (Fin n → ℝ)) (a : M n),
        Measurable Z ∧ q = adversaryFalseAuthEventProb (H n) ρDec ρAdv Z a}, q = 0 := by
      rintro q ⟨Z, a, _, rfl⟩
      rw [adversaryFalseAuthEventProb_def]
      have hemp : {p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) |
          (H n).decoder (p.1 + p.2.2 + Z (p.1 + p.2.1, a)) ∉
            ({Sum.inl a, Sum.inr ()} : Set (M n ⊕ Unit))} = ∅ := by
        ext p; cases a; simp [H]
      rw [hemp, measureReal_empty]
    have heq : {q : ℝ | ∃ (Z : (Fin n → ℝ) × M n → (Fin n → ℝ)) (a : M n),
        Measurable Z ∧ q = adversaryFalseAuthEventProb (H n) ρDec ρAdv Z a} = {0} := by
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨fun _ ↦ 0, (), measurable_const, ?_⟩, hsub⟩
      rw [adversaryFalseAuthEventProb_def]
      have hemp : {p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) |
          (H n).decoder (p.1 + p.2.2 + 0) ∉
            ({Sum.inl (), Sum.inr ()} : Set (M n ⊕ Unit))} = ∅ := by
        ext p; simp [H]
      rw [hemp, measureReal_empty]
    rw [heq, csSup_singleton]
  refine ⟨M, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, H, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [hpow0]; exact isBoundedUnder_const
  · exact Eventually.of_forall fun n m i ↦ by
      dsimp [H]; exact integrable_dirac (by simp)
  · simp_rw [hpow0]; simpa [limsup_const] using hρ
  · simp_rw [hrate0]; simp [liminf_const]
  · simp_rw [herr0]; simp [limsup_const]
  · simp_rw [hauth0]; simp [limsup_const]

/-- Downward monotonicity of `IsAchievableAuthRate` in the target rate `r`. -/
theorem isAchievableAuthRate_mono {ρ ρDec ρAdv r₁ r₂ : ℝ} (h : r₁ ≤ r₂)
    (hr₂ : IsAchievableAuthRate ρ ρDec ρAdv r₂) :
    IsAchievableAuthRate ρ ρDec ρAdv r₁ := by
  rw [isAchievableAuthRate_def] at hr₂ ⊢
  rcases hr₂ with ⟨M, h1, h2, h3, h4, h5, H, hbdd, hint, hpow, hrate, herr, hauth⟩
  exact ⟨M, h1, h2, h3, h4, h5, H, hbdd, hint, hpow, h.trans hrate, herr, hauth⟩

/-- **Authenticated AWGN Converse** (`thm:cap`, `main.tex:2553-2557`): every achievable
authenticated rate is bounded above by the non-adversarial Shannon AWGN capacity. -/
theorem isAchievableAuthRate_le_awgnChannelCapacity {ρ ρDec ρAdv r : ℝ}
    (hρ : 0 ≤ ρ) (hρDec : 0 < ρDec) (hr : IsAchievableAuthRate ρ ρDec ρAdv r) :
    r ≤ awgnChannelCapacity ρ ρDec := by
  rw [isAchievableAuthRate_def] at hr
  rcases hr with ⟨M, _, _, _, _, _, H, hbdd, hint, hpow, hrate, herr, _⟩
  exact hrate.trans (awgn_shannon_converse hρ hρDec H hint hpow hbdd herr)

/-! ### 3. Achievability for `0 < ρAdv` (`thm:cap`, `main.tex:2507-2557`) -/

private structure BaseCodePkg (n : ℕ) where
  M : Type
  instMS : MeasurableSpace M
  instMSC : MeasurableSingletonClass M
  instFin : Fintype M
  instDec : DecidableEq M
  instNE : Nonempty M
  H : DeterministicCode M n
  f : M → Fin n → ℝ

private structure DecCodePkg (n : ℕ) where
  M : Type
  instMS : MeasurableSpace M
  instMSC : MeasurableSingletonClass M
  instFin : Fintype M
  instDec : DecidableEq M
  instNE : Nonempty M
  J : StochasticCode M n

private lemma tendsto_octRoot_atTop :
    Tendsto (fun n : ℕ ↦ Real.sqrt (Real.sqrt (Real.sqrt ((n : ℝ) + 16)))) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  refine ⟨Nat.ceil (max B 0 ^ 8), fun n hn ↦ ?_⟩
  have hB_nn : 0 ≤ max B 0 := le_max_right B 0
  have hn_cast : max B 0 ^ 8 ≤ (n : ℝ) + 16 := by
    have h1 : max B 0 ^ 8 ≤ (Nat.ceil (max B 0 ^ 8) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (max B 0 ^ 8) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hsq4 : max B 0 ^ 4 ≤ Real.sqrt ((n : ℝ) + 16) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by
      calc (max B 0 ^ 4) ^ 2 = max B 0 ^ 8 := by ring
        _ ≤ (n : ℝ) + 16 := hn_cast)
  have hsq2 : max B 0 ^ 2 ≤ Real.sqrt (Real.sqrt ((n : ℝ) + 16)) :=
    (Real.le_sqrt (by positivity) (Real.sqrt_nonneg _)).mpr (by
      calc (max B 0 ^ 2) ^ 2 = max B 0 ^ 4 := by ring
        _ ≤ Real.sqrt ((n : ℝ) + 16) := hsq4)
  have hsq1 : max B 0 ≤ Real.sqrt (Real.sqrt (Real.sqrt ((n : ℝ) + 16))) :=
    (Real.le_sqrt hB_nn (Real.sqrt_nonneg _)).mpr (by
      calc (max B 0) ^ 2 = max B 0 ^ 2 := rfl
        _ ≤ Real.sqrt (Real.sqrt ((n : ℝ) + 16)) := hsq2)
  exact (le_max_left B 0).trans hsq1

private lemma tendsto_fourthRoot_pure_atTop :
    Tendsto (fun n : ℕ ↦ Real.sqrt (Real.sqrt (n : ℝ))) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  refine ⟨Nat.ceil (max B 0 ^ 4), fun n hn ↦ ?_⟩
  have hB_nn : 0 ≤ max B 0 := le_max_right B 0
  have hn_cast : max B 0 ^ 4 ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have hsq2 : max B 0 ^ 2 ≤ Real.sqrt (n : ℝ) :=
    (Real.le_sqrt (by positivity) (Nat.cast_nonneg n)).mpr (by
      calc (max B 0 ^ 2) ^ 2 = max B 0 ^ 4 := by ring
        _ ≤ (n : ℝ) := hn_cast)
  have hsq1 : max B 0 ≤ Real.sqrt (Real.sqrt (n : ℝ)) :=
    (Real.le_sqrt hB_nn (Real.sqrt_nonneg _)).mpr (by
      calc (max B 0) ^ 2 = max B 0 ^ 2 := rfl
        _ ≤ Real.sqrt (n : ℝ) := hsq2)
  exact (le_max_left B 0).trans hsq1

private lemma tendsto_log_div_n_zero :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have h1 :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using h1

private lemma continuousAt_awgnChannelCapacity_snd {a σSq : ℝ} (ha : 0 ≤ a) (hσ : 0 < σSq) :
    ContinuousAt (fun s ↦ awgnChannelCapacity a s) σSq := by
  have heq : (fun s ↦ awgnChannelCapacity a s) =
      fun s ↦ (1 / 2 : ℝ) * Real.log (1 + a / s) :=
    funext fun s ↦ awgnChannelCapacity_def a s
  rw [heq]
  have hpos : 1 + a / σSq ≠ 0 := by linarith [div_nonneg ha hσ.le]
  have hlin : ContinuousAt (fun s : ℝ ↦ 1 + a / s) σSq :=
    continuousAt_const.add (continuousAt_const.div continuousAt_id hσ.ne')
  exact continuousAt_const.mul (ContinuousAt.comp (f := fun s : ℝ ↦ 1 + a / s)
    (g := Real.log) (Real.continuousAt_log hpos) hlin)

private def capOctRoot (n : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt (Real.sqrt ((n : ℝ) + 16)))

private def capRhoDelta (n : ℕ) : ℝ :=
  1 / (capOctRoot n) ^ 2

private def capDelta (n : ℕ) : ℝ :=
  1 / (capOctRoot n) ^ 3

private lemma schedule_rhoDelta_log_tendsto :
    (∀ n, 1 < capOctRoot n) ∧ (∀ n, 0 < capRhoDelta n) ∧ (∀ n, capRhoDelta n ≤ 1) ∧
    (∀ n, 0 < capDelta n) ∧ (∀ n, capDelta n < 1) ∧
    Tendsto capRhoDelta atTop (𝓝 0) ∧
    Tendsto (fun n ↦ capDelta n / capRhoDelta n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / ((n : ℝ) * (capRhoDelta n) ^ 2)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (capDelta n) ^ 2) atTop atTop ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (capRhoDelta n) ^ 2) atTop atTop := by
  have hu_gt_one : ∀ n : ℕ, 1 < capOctRoot n := fun n ↦ by
    dsimp only [capOctRoot]
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h1 : (1 : ℝ) < Real.sqrt ((n : ℝ) + 16) :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num; linarith)
    have h2 : (1 : ℝ) < Real.sqrt (Real.sqrt ((n : ℝ) + 16)) :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num; linarith)
    exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num; linarith)
  have hu_pos : ∀ n : ℕ, 0 < capOctRoot n := fun n ↦ zero_lt_one.trans (hu_gt_one n)
  have hu_sq : ∀ n : ℕ, (capOctRoot n) ^ 2 = Real.sqrt (Real.sqrt ((n : ℝ) + 16)) := fun n ↦
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu_four : ∀ n : ℕ, (capOctRoot n) ^ 4 = Real.sqrt ((n : ℝ) + 16) := fun n ↦ by
    rw [show (capOctRoot n) ^ 4 = ((capOctRoot n) ^ 2) ^ 2 by ring, hu_sq]
    exact Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu_eight : ∀ n : ℕ, (capOctRoot n) ^ 8 = (n : ℝ) + 16 := fun n ↦ by
    rw [show (capOctRoot n) ^ 8 = ((capOctRoot n) ^ 4) ^ 2 by ring, hu_four]
    exact Real.sq_sqrt (by positivity)
  have hρDelta_pos : ∀ n : ℕ, 0 < capRhoDelta n := fun n ↦ by
    dsimp only [capRhoDelta]; exact div_pos zero_lt_one (sq_pos_of_pos (hu_pos n))
  have hρDelta_le1 : ∀ n : ℕ, capRhoDelta n ≤ 1 := fun n ↦ by
    dsimp only [capRhoDelta]
    have hsq : 1 ≤ (capOctRoot n) ^ 2 := by nlinarith [hu_gt_one n]
    exact div_le_one_of_le₀ hsq (sq_nonneg _)
  have hδ_pos : ∀ n : ℕ, 0 < capDelta n := fun n ↦ by
    dsimp only [capDelta]; exact div_pos zero_lt_one (pow_pos (hu_pos n) 3)
  have hδ_lt_one : ∀ n : ℕ, capDelta n < 1 := fun n ↦ by
    dsimp only [capDelta]
    have hpow : 1 < (capOctRoot n) ^ 3 := one_lt_pow₀ (hu_gt_one n) (by norm_num)
    exact (div_lt_one (by positivity)).mpr hpow
  have hu_sq_atTop : Tendsto (fun n : ℕ ↦ (capOctRoot n) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_octRoot_atTop
  have hu_four_atTop : Tendsto (fun n : ℕ ↦ (capOctRoot n) ^ 4) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp tendsto_octRoot_atTop
  have hρDelta_lim : Tendsto capRhoDelta atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hu_sq_atTop
  have hδ_ratio : Tendsto (fun n ↦ capDelta n / capRhoDelta n) atTop (𝓝 0) := by
    have heq : (fun n ↦ capDelta n / capRhoDelta n) = fun n ↦ (1 : ℝ) / capOctRoot n := by
      ext n; dsimp only [capDelta, capRhoDelta]
      field_simp [(hu_pos n).ne']
    rw [heq]
    exact tendsto_const_nhds.div_atTop tendsto_octRoot_atTop
  have hρDelta_log :
      Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / ((n : ℝ) * (capRhoDelta n) ^ 2)) atTop (𝓝 0) := by
    have hlim_rhs : Tendsto (fun n : ℕ ↦ 4 * Real.sqrt 2 / Real.sqrt (Real.sqrt (n : ℝ)))
        atTop (𝓝 0) :=
      (tendsto_const_nhds (x := 4 * Real.sqrt 2)).div_atTop tendsto_fourthRoot_pure_atTop
    refine squeeze_zero' ?_ ?_ hlim_rhs
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact div_nonneg (Real.log_nonneg h1n) (mul_nonneg (by positivity) (sq_nonneg _))
    · filter_upwards [eventually_ge_atTop 16] with n hn16
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have h16n : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
      have hrt4_pos : 0 < Real.sqrt (Real.sqrt (n : ℝ)) :=
        Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos)
      have hrt2_eq : (Real.sqrt (Real.sqrt (n : ℝ))) ^ 2 = Real.sqrt (n : ℝ) :=
        Real.sq_sqrt (Real.sqrt_nonneg _)
      have hrt4_eq : (Real.sqrt (Real.sqrt (n : ℝ))) ^ 4 = (n : ℝ) := by
        calc (Real.sqrt (Real.sqrt (n : ℝ))) ^ 4
            = ((Real.sqrt (Real.sqrt (n : ℝ))) ^ 2) ^ 2 := by ring
          _ = (Real.sqrt (n : ℝ)) ^ 2 := by rw [hrt2_eq]
          _ = (n : ℝ) := Real.sq_sqrt hn_pos.le
      have hlog_eq : Real.log (n : ℝ) = 4 * Real.log (Real.sqrt (Real.sqrt (n : ℝ))) := by
        conv_lhs => rw [← hrt4_eq]
        rw [Real.log_pow, Nat.cast_ofNat]
      have hlog_le : Real.log (n : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (n : ℝ)) := by
        rw [hlog_eq]; linarith [Real.log_le_sub_one_of_pos hrt4_pos]
      have hden_eq : (n : ℝ) * (capRhoDelta n) ^ 2 = (n : ℝ) / Real.sqrt ((n : ℝ) + 16) := by
        dsimp only [capRhoDelta]
        rw [div_pow, one_pow, show ((capOctRoot n) ^ 2) ^ 2 = (capOctRoot n) ^ 4 by ring, hu_four]
        ring
      have hsqrt_le : Real.sqrt ((n : ℝ) + 16) ≤ Real.sqrt 2 * Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by linarith)
      have hden_ge : Real.sqrt (n : ℝ) / Real.sqrt 2 ≤ (n : ℝ) * (capRhoDelta n) ^ 2 := by
        rw [hden_eq,
          div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by positivity))]
        calc Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + 16)
            ≤ Real.sqrt (n : ℝ) * (Real.sqrt 2 * Real.sqrt (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
          _ = (n : ℝ) * Real.sqrt 2 := by
              rw [mul_left_comm, Real.mul_self_sqrt hn_pos.le]; ring
      have hdiv1 : Real.log (n : ℝ) / ((n : ℝ) * (capRhoDelta n) ^ 2) ≤
          (4 * Real.sqrt (Real.sqrt (n : ℝ))) / (Real.sqrt (n : ℝ) / Real.sqrt 2) :=
        div_le_div₀ (by positivity) hlog_le (by positivity) hden_ge
      refine hdiv1.trans_eq ?_
      calc (4 * Real.sqrt (Real.sqrt (n : ℝ))) / (Real.sqrt (n : ℝ) / Real.sqrt 2)
          = (4 * Real.sqrt (Real.sqrt (n : ℝ))) /
              ((Real.sqrt (Real.sqrt (n : ℝ))) ^ 2 / Real.sqrt 2) := by rw [hrt2_eq]
        _ = 4 * Real.sqrt 2 / Real.sqrt (Real.sqrt (n : ℝ)) := by
              field_simp [hrt4_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  have hn_delta_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) * (capDelta n) ^ 2) atTop atTop := by
    have hrhs : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (capOctRoot n) ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) hu_sq_atTop
    refine tendsto_atTop_mono' atTop ?_ hrhs
    filter_upwards [eventually_ge_atTop 16] with n hn16
    have h16n : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have hfrac : (1 / 2 : ℝ) ≤ (n : ℝ) / ((n : ℝ) + 16) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have heq : (n : ℝ) * (capDelta n) ^ 2 = ((n : ℝ) / ((n : ℝ) + 16)) * (capOctRoot n) ^ 2 := by
      dsimp only [capDelta]
      rw [div_pow, one_pow,
        show ((capOctRoot n) ^ 3) ^ 2 = (capOctRoot n) ^ 6 by ring, ← hu_eight n]
      field_simp [(hu_pos n).ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)
  have hn_rho_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) * (capRhoDelta n) ^ 2) atTop atTop := by
    have hrhs : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (capOctRoot n) ^ 4) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) hu_four_atTop
    refine tendsto_atTop_mono' atTop ?_ hrhs
    filter_upwards [eventually_ge_atTop 16] with n hn16
    have h16n : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have hfrac : (1 / 2 : ℝ) ≤ (n : ℝ) / ((n : ℝ) + 16) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have heq :
        (n : ℝ) * (capRhoDelta n) ^ 2 = ((n : ℝ) / ((n : ℝ) + 16)) * (capOctRoot n) ^ 4 := by
      dsimp only [capRhoDelta]
      rw [div_pow, one_pow,
        show ((capOctRoot n) ^ 2) ^ 2 = (capOctRoot n) ^ 4 by ring, ← hu_eight n]
      field_simp [(hu_pos n).ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right hfrac (by positivity)
  exact ⟨hu_gt_one, hρDelta_pos, hρDelta_le1, hδ_pos, hδ_lt_one,
    hρDelta_lim, hδ_ratio, hρDelta_log, hn_delta_atTop, hn_rho_atTop⟩

private lemma exists_base_code_seq {a ρDec bHi rMid : ℝ} {L : ℕ} {ρDelta : ℕ → ℝ}
    (ha_pos : 0 < a) (hρDec : 0 < ρDec) (hb_lt : ρDec < bHi)
    (hrMid_pos : 0 < rMid) (hb_cap : rMid < awgnChannelCapacity a bHi)
    (hrOv_lt : rMid + 1 / 2 < (3 / 4 : ℝ) * Real.log ((L + 1 : ℕ) : ℝ) -
      (3 / 4 : ℝ) - Real.binEntropy (3 / 4))
    (hρDelta_pos : ∀ n, 0 < ρDelta n) (hρDelta_lim : Tendsto ρDelta atTop (𝓝 0)) :
    let K := uniformOverlayLevels L
    let γ : ℝ := 3 / 4
    let rOv : ℝ := rMid + 1 / 2
    ∃ (C_awgn c_awgn : ℝ) (pkg : ∀ n, BaseCodePkg n),
      0 < C_awgn ∧ 0 < c_awgn ∧
      (∀ᶠ n : ℕ in atTop,
        let p := pkg n
        let : MeasurableSpace p.M := p.instMS
        let : MeasurableSingletonClass p.M := p.instMSC
        let : Fintype p.M := p.instFin
        let : DecidableEq p.M := p.instDec
        let : Nonempty p.M := p.instNE
        IsOverlayCode (codeRate p.H.toStochasticCode) K γ p.f ∧
        codePower p.H.toStochasticCode ≤ a ∧
        rMid ≤ codeRate p.H.toStochasticCode ∧
        codeRate p.H.toStochasticCode ≤ rOv ∧
        codeErrorProb p.H.toStochasticCode (ρDec + ρDelta n) ≤
          C_awgn * Real.exp (-c_awgn * (n : ℝ))) := by
  classical
  intro K γ rOv
  obtain ⟨N_awgn, C_awgn, c_awgn, hN_awgn, hC_awgn_pos, hc_awgn_pos, hawgn⟩ :=
    awgn_shannon_achievability_uniform_noise ha_pos hρDec hb_lt.le hrMid_pos hb_cap
  have hγ1 : (1 / 2 : ℝ) < γ := by norm_num
  have hγ2 : γ < 1 := by norm_num
  have hrOv_pos : 0 < rOv := by positivity
  have hK_ico : ∀ k ∈ K, k ∈ Set.Ico (0 : ℝ) 1 := uniformOverlayLevels_subset_Ico L
  have h1_notK : (1 : ℝ) ∉ K := fun h1 ↦ lt_irrefl (1 : ℝ) (hK_ico 1 h1).2
  have hKt_card : (overlayExtendedLevels K).card = L + 1 := by
    rw [overlayExtendedLevels_def, Finset.card_insert_of_notMem h1_notK, card_uniformOverlayLevels]
  have hrOv_lt' :
      rOv < γ * Real.log ((overlayExtendedLevels K).card : ℝ) - γ - Real.binEntropy γ := by
    rw [hKt_card]; exact hrOv_lt
  obtain ⟨N_ov, hov⟩ := exists_overlayCode_eventually hγ1 hγ2 hK_ico hrOv_pos hrOv_lt'
  have hev_bHi : ∀ᶠ n : ℕ in atTop, ρDec + ρDelta n ≤ bHi := by
    have hlim : Tendsto (fun n : ℕ ↦ ρDec + ρDelta n) atTop (𝓝 ρDec) := by
      simpa using tendsto_const_nhds.add hρDelta_lim
    exact (hlim.eventually (Iio_mem_nhds hb_lt)).mono fun _ h ↦ h.le
  have hev_log4 : ∀ᶠ n : ℕ in atTop, Real.log 4 / (n : ℝ) < 1 / 2 :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hev_ready : ∀ᶠ n : ℕ in atTop,
      ∃ p : BaseCodePkg n,
        let : MeasurableSpace p.M := p.instMS
        let : MeasurableSingletonClass p.M := p.instMSC
        let : Fintype p.M := p.instFin
        let : DecidableEq p.M := p.instDec
        let : Nonempty p.M := p.instNE
        IsOverlayCode (codeRate p.H.toStochasticCode) K γ p.f ∧
        codePower p.H.toStochasticCode ≤ a ∧
        rMid ≤ codeRate p.H.toStochasticCode ∧
        codeRate p.H.toStochasticCode ≤ rOv ∧
        codeErrorProb p.H.toStochasticCode (ρDec + ρDelta n) ≤
          C_awgn * Real.exp (-c_awgn * (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop N_awgn, eventually_ge_atTop N_ov, hev_bHi, hev_log4] with
      n hn_awgn hn_ov hb_n hlog4_n
    obtain ⟨M, instMS, instMSC, instFin, instDec, instNE, H, hr_lo, hr_hi, hpow_a, herr_b⟩ :=
      hawgn n (ρDec + ρDelta n) hn_awgn (by linarith [hρDelta_pos n]) hb_n
    obtain ⟨M_ov, instFin_ov, instDec_ov, f_ov, hf_ov⟩ := hov n hn_ov
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast lt_of_lt_of_le hN_awgn hn_awgn
    have hrate_pos : 0 < codeRate H.toStochasticCode := hrMid_pos.trans_le hr_lo
    have hrate_lt_ov : codeRate H.toStochasticCode < rOv := by
      dsimp only [rOv]; linarith
    have hcard_le : Fintype.card M ≤ Fintype.card M_ov := by
      have hlog_le : Real.log (Fintype.card M : ℝ) ≤ Real.log (Fintype.card M_ov : ℝ) := by
        have h1 : Real.log (Fintype.card M : ℝ) / (n : ℝ) ≤ rOv := by
          rw [← codeRate_def]; exact hrate_lt_ov.le
        have h2 : rOv ≤ Real.log (Fintype.card M_ov : ℝ) / (n : ℝ) := hf_ov.rate_ge
        exact (div_le_div_iff_of_pos_right hn_pos).mp (h1.trans h2)
      have hM_pos : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hMov_pos : (0 : ℝ) < (Fintype.card M_ov : ℝ) := by
        by_contra h0
        have h1 : (Fintype.card M_ov : ℝ) ≤ 1 := by linarith [not_lt.mp h0]
        have hlog_le : Real.log (Fintype.card M_ov : ℝ) ≤ 0 :=
          Real.log_nonpos (Nat.cast_nonneg _) h1
        have hrate_le : Real.log (Fintype.card M_ov : ℝ) / (n : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hlog_le hn_pos.le
        linarith [hf_ov.rate_ge, hrOv_pos]
      exact_mod_cast (Real.log_le_log_iff hM_pos hMov_pos).mp hlog_le
    obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard_le
    let f : M → Fin n → ℝ := fun m ↦ f_ov (ι m)
    have hf : IsOverlayCode (codeRate H.toStochasticCode) K γ f := by
      rw [codeRate_def]
      exact overlayCode_embed ι hf_ov (by rw [← codeRate_def]; exact hrate_pos)
    exact ⟨⟨M, instMS, instMSC, instFin, instDec, instNE, H, f⟩, hf, hpow_a, hr_lo,
      hrate_lt_ov.le, herr_b⟩
  obtain ⟨N_base, hN_base⟩ := eventually_atTop.mp hev_ready
  have hbase_all : ∀ n : ℕ, ∃ p : BaseCodePkg n,
      N_base ≤ n →
        let : MeasurableSpace p.M := p.instMS
        let : MeasurableSingletonClass p.M := p.instMSC
        let : Fintype p.M := p.instFin
        let : DecidableEq p.M := p.instDec
        let : Nonempty p.M := p.instNE
        IsOverlayCode (codeRate p.H.toStochasticCode) K γ p.f ∧
        codePower p.H.toStochasticCode ≤ a ∧
        rMid ≤ codeRate p.H.toStochasticCode ∧
        codeRate p.H.toStochasticCode ≤ rOv ∧
        codeErrorProb p.H.toStochasticCode (ρDec + ρDelta n) ≤
          C_awgn * Real.exp (-c_awgn * (n : ℝ)) := by
    intro n
    by_cases hn : N_base ≤ n
    · obtain ⟨p, hprop⟩ := hN_base n hn
      exact ⟨p, fun _ ↦ hprop⟩
    · refine ⟨⟨Unit, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        ⟨fun _ _ ↦ 0, fun _ ↦ (), measurable_const⟩, fun _ _ ↦ 0⟩, fun hbad ↦ absurd hbad hn⟩
  refine ⟨C_awgn, c_awgn, fun n ↦ (hbase_all n).choose, hC_awgn_pos, hc_awgn_pos, ?_⟩
  filter_upwards [eventually_ge_atTop N_base] with n hn
  exact (hbase_all n).choose_spec hn

private lemma exists_dec_code_seq {a ρDec ρAdv rMid C_awgn c_awgn : ℝ} {L : ℕ}
    {ρDelta δ : ℕ → ℝ} (hρDec : 0 < ρDec) (hρAdv : 0 < ρAdv) (hL1 : 1 ≤ L)
    (hrMid_pos : 0 < rMid)
    (hρDelta_pos : ∀ n, 0 < ρDelta n) (hρDelta_lim : Tendsto ρDelta atTop (𝓝 0))
    (hρDelta_log :
      Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / ((n : ℝ) * (ρDelta n) ^ 2)) atTop (𝓝 0))
    (hδ_pos : ∀ n, 0 < δ n) (hδ_lt_one : ∀ n, δ n < 1)
    (hδ_ratio : Tendsto (fun n ↦ δ n / ρDelta n) atTop (𝓝 0))
    (pkg : ∀ n, BaseCodePkg n)
    (hbase_ev : ∀ᶠ n : ℕ in atTop,
      let p := pkg n
      let : MeasurableSpace p.M := p.instMS
      let : MeasurableSingletonClass p.M := p.instMSC
      let : Fintype p.M := p.instFin
      let : DecidableEq p.M := p.instDec
      let : Nonempty p.M := p.instNE
      IsOverlayCode (codeRate p.H.toStochasticCode) (uniformOverlayLevels L) (3 / 4) p.f ∧
      codePower p.H.toStochasticCode ≤ a ∧
      rMid ≤ codeRate p.H.toStochasticCode ∧
      codeRate p.H.toStochasticCode ≤ rMid + 1 / 2 ∧
      codeErrorProb p.H.toStochasticCode (ρDec + ρDelta n) ≤
        C_awgn * Real.exp (-c_awgn * (n : ℝ))) :
    let rOv : ℝ := rMid + 1 / 2
    ∃ (C₀ C₁ C₂ c₂ c₄ : ℝ) (dec_pkg : ∀ n, DecCodePkg n),
      0 < C₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < c₂ ∧ 0 < c₄ ∧
      (∀ n,
        let d := dec_pkg n
        let : MeasurableSpace d.M := d.instMS
        let : Fintype d.M := d.instFin
        codeRate d.J ≤ rOv) ∧
      (∀ᶠ n : ℕ in atTop,
        let d := dec_pkg n
        let : MeasurableSpace d.M := d.instMS
        let : MeasurableSingletonClass d.M := d.instMSC
        let : Fintype d.M := d.instFin
        let : DecidableEq d.M := d.instDec
        let : Nonempty d.M := d.instNE
        (∀ m i, Integrable (fun y : Fin n → ℝ ↦ (y i) ^ 2) (d.J.encoder m)) ∧
        rMid - C₀ * ((ρDelta n) ^ 2 + Real.log (n : ℝ) / (n : ℝ)) ≤ codeRate d.J ∧
        codePower d.J ≤ a + C₁ * Real.sqrt (ρDelta n) ∧
        codeErrorProb d.J ρDec ≤
          C_awgn * Real.exp (-c_awgn * (n : ℝ)) + C₂ * Real.exp (-c₂ * (n : ℝ) * (δ n) ^ 2) ∧
        falseAuthProb d.J ρDec ρAdv ≤ Real.exp (-c₄ * (n : ℝ) * (ρDelta n) ^ 2)) := by
  classical
  intro rOv
  let γ : ℝ := 3 / 4
  let K := uniformOverlayLevels L
  have hγ1 : (1 / 2 : ℝ) < γ := by norm_num
  have hγ2 : γ < 1 := by norm_num
  have hrMid_le_rOv : rMid ≤ rOv := by dsimp only [rOv]; linarith
  let : ∀ n, MeasurableSpace (pkg n).M := fun n ↦ (pkg n).instMS
  let : ∀ n, MeasurableSingletonClass (pkg n).M := fun n ↦ (pkg n).instMSC
  let : ∀ n, Fintype (pkg n).M := fun n ↦ (pkg n).instFin
  let : ∀ n, DecidableEq (pkg n).M := fun n ↦ (pkg n).instDec
  let : ∀ n, Nonempty (pkg n).M := fun n ↦ (pkg n).instNE
  obtain ⟨C₀, C₁, C₂, c₂, c₄, hC₀_pos, hC₁_pos, hC₂_pos, hc₂_pos, hc₄_pos, hdec⟩ :=
    decimationModification_asymptotic_exists hρDec hρAdv hγ1 hγ2 hL1 hrMid_pos
      hrMid_le_rOv hρDelta_pos hρDelta_lim hρDelta_log hδ_pos hδ_lt_one hδ_ratio
      (fun n ↦ (pkg n).H) (fun n ↦ (pkg n).f)
      (hbase_ev.mono fun _ h ↦ h.1) (hbase_ev.mono fun _ h ↦ h.2.1)
      (hbase_ev.mono fun _ h ↦ h.2.2.1) (hbase_ev.mono fun _ h ↦ h.2.2.2.1)
  have hdec_ready : ∀ᶠ n : ℕ in atTop,
      ∃ d : DecCodePkg n,
        let : MeasurableSpace d.M := d.instMS
        let : MeasurableSingletonClass d.M := d.instMSC
        let : Fintype d.M := d.instFin
        let : DecidableEq d.M := d.instDec
        let : Nonempty d.M := d.instNE
        codeRate d.J ≤ rOv ∧
        (∀ m i, Integrable (fun y : Fin n → ℝ ↦ (y i) ^ 2) (d.J.encoder m)) ∧
        rMid - C₀ * ((ρDelta n) ^ 2 + Real.log (n : ℝ) / (n : ℝ)) ≤ codeRate d.J ∧
        codePower d.J ≤ a + C₁ * Real.sqrt (ρDelta n) ∧
        codeErrorProb d.J ρDec ≤
          C_awgn * Real.exp (-c_awgn * (n : ℝ)) + C₂ * Real.exp (-c₂ * (n : ℝ) * (δ n) ^ 2) ∧
        falseAuthProb d.J ρDec ρAdv ≤ Real.exp (-c₄ * (n : ℝ) * (ρDelta n) ^ 2) := by
    filter_upwards [eventually_ge_atTop 1, hbase_ev, hdec] with n hn1 hb_n hd_n
    obtain ⟨t, MDagger, hMD_ne, _, hrate_J, hpow_J, herr_J, hauth_J⟩ := hd_n
    let J := decimateCodeFull (pkg n).H ρDec (ρDelta n) (δ n) K (pkg n).f t MDagger
    have _ : Nonempty MDagger := hMD_ne.to_subtype
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hMD_pos : (0 : ℝ) < (MDagger.card : ℝ) := Nat.cast_pos.mpr hMD_ne.card_pos
    have hM_pos : (0 : ℝ) < (Fintype.card (pkg n).M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcard_le : (MDagger.card : ℝ) ≤ (Fintype.card (pkg n).M : ℝ) := by
      exact_mod_cast Finset.card_le_univ MDagger
    have hrate_J_le : codeRate J ≤ rOv := by
      have h1 : codeRate J ≤ codeRate (pkg n).H.toStochasticCode := by
        dsimp only [J]
        rw [decimateCodeFull_rate, codeRate_def]
        exact div_le_div_of_nonneg_right ((Real.log_le_log hMD_pos hcard_le)) hn_nonneg
      exact h1.trans hb_n.2.2.2.1
    refine ⟨⟨MDagger, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, J⟩,
      hrate_J_le, ?_, ?_, ?_, ?_, hauth_J⟩
    · intro m i
      dsimp only [J]; rw [decimateCodeFull_encoder]
      exact integrable_sq_addNoiseEncoder (pkg n).H (ρDelta n) (pkg n).f t m.1 i
    · have h1 := sub_le_sub_right hb_n.2.2.1
        (C₀ * ((ρDelta n) ^ 2 + Real.log (n : ℝ) / (n : ℝ)))
      exact h1.trans hrate_J
    · exact hpow_J.trans (add_le_add hb_n.2.1 le_rfl)
    · exact herr_J.trans (add_le_add hb_n.2.2.2.2 le_rfl)
  obtain ⟨N_final, hN_final⟩ := eventually_atTop.mp hdec_ready
  have hrOv_nn : 0 ≤ rOv := by dsimp only [rOv]; positivity
  have hdec_all : ∀ n : ℕ, ∃ d : DecCodePkg n,
      let : MeasurableSpace d.M := d.instMS
      let : MeasurableSingletonClass d.M := d.instMSC
      let : Fintype d.M := d.instFin
      let : DecidableEq d.M := d.instDec
      let : Nonempty d.M := d.instNE
      codeRate d.J ≤ rOv ∧
      (N_final ≤ n →
        (∀ m i, Integrable (fun y : Fin n → ℝ ↦ (y i) ^ 2) (d.J.encoder m)) ∧
        rMid - C₀ * ((ρDelta n) ^ 2 + Real.log (n : ℝ) / (n : ℝ)) ≤ codeRate d.J ∧
        codePower d.J ≤ a + C₁ * Real.sqrt (ρDelta n) ∧
        codeErrorProb d.J ρDec ≤
          C_awgn * Real.exp (-c_awgn * (n : ℝ)) + C₂ * Real.exp (-c₂ * (n : ℝ) * (δ n) ^ 2) ∧
        falseAuthProb d.J ρDec ρAdv ≤ Real.exp (-c₄ * (n : ℝ) * (ρDelta n) ^ 2)) := by
    intro n
    by_cases hn : N_final ≤ n
    · obtain ⟨d, hr_le, hprop⟩ := hN_final n hn
      exact ⟨d, hr_le, fun _ ↦ hprop⟩
    · let J₀ : StochasticCode Unit n :=
        { encoder := fun _ ↦ Measure.dirac 0
          isProbabilityMeasure_encoder := fun _ ↦ inferInstance
          decoder := fun _ ↦ Sum.inl ()
          measurable_decoder := measurable_const }
      have hr0_le : codeRate J₀ ≤ rOv := by
        rw [codeRate_def]
        simp only [Fintype.card_unique, Nat.cast_one, Real.log_one, zero_div]
        exact hrOv_nn
      exact ⟨⟨Unit, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        J₀⟩, hr0_le, fun hbad ↦ absurd hbad hn⟩
  refine ⟨C₀, C₁, C₂, c₂, c₄, fun n ↦ (hdec_all n).choose,
    hC₀_pos, hC₁_pos, hC₂_pos, hc₂_pos, hc₄_pos,
    fun n ↦ (hdec_all n).choose_spec.1, ?_⟩
  filter_upwards [eventually_ge_atTop N_final] with n hn
  exact (hdec_all n).choose_spec.2 hn

/-- Every positive rate strictly below the AWGN Shannon capacity is an achievable authenticated
rate when `0 < ρAdv` (`thm:cap`, `main.tex:2510-2557`). -/
theorem isAchievableAuthRate_of_lt_awgnChannelCapacity {ρ ρDec ρAdv r : ℝ}
    (hρ : 0 ≤ ρ) (hρDec : 0 < ρDec) (hρAdv : 0 < ρAdv)
    (hr0 : 0 < r) (hr : r < awgnChannelCapacity ρ ρDec) :
    IsAchievableAuthRate ρ ρDec ρAdv r := by
  classical
  have hρ_pos : 0 < ρ := by
    by_contra hle; push Not at hle
    have h0 : ρ = 0 := le_antisymm hle hρ
    rw [h0, awgnChannelCapacity_def, zero_div, add_zero, Real.log_one, mul_zero] at hr
    linarith
  let rMid : ℝ := (r + awgnChannelCapacity ρ ρDec) / 2
  have hrMid_gt : r < rMid := by dsimp only [rMid]; linarith
  have hrMid_pos : 0 < rMid := hr0.trans hrMid_gt
  have hrMid_lt : rMid < awgnChannelCapacity ρ ρDec := by dsimp only [rMid]; linarith
  obtain ⟨d₁, hd₁_pos, hd₁⟩ := Metric.eventually_nhds_iff.mp
    ((continuousAt_awgnChannelCapacity hρ hρDec).eventually (Ioi_mem_nhds hrMid_lt))
  let a : ℝ := max (ρ / 2) (ρ - d₁ / 2)
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have ha_lt_ρ : a < ρ := max_lt (by linarith) (by linarith)
  have ha_cap : rMid < awgnChannelCapacity a ρDec := by
    apply hd₁
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ha_lt_ρ), neg_sub]
    linarith [show ρ - d₁ / 2 ≤ a from le_max_right _ _]
  obtain ⟨d₂, hd₂_pos, hd₂⟩ := Metric.eventually_nhds_iff.mp
    ((continuousAt_awgnChannelCapacity_snd ha_pos.le hρDec).eventually (Ioi_mem_nhds ha_cap))
  let bHi : ℝ := ρDec + d₂ / 2
  have hb_lt : ρDec < bHi := by dsimp only [bHi]; linarith
  have hb_cap : rMid < awgnChannelCapacity a bHi := by
    apply hd₂
    rw [Real.dist_eq, show bHi - ρDec = d₂ / 2 by dsimp only [bHi]; ring,
      abs_of_pos (half_pos hd₂_pos)]
    linarith
  let rOv : ℝ := rMid + 1 / 2
  let γ : ℝ := 3 / 4
  let L : ℕ :=
    max 1 (Nat.ceil (Real.exp ((4 / 3 : ℝ) * (rOv + 3 / 4 + Real.binEntropy γ + 1))))
  have hL1 : 1 ≤ L := le_max_left _ _
  have hrOv_lt :
      rOv < γ * Real.log ((L + 1 : ℕ) : ℝ) - γ - Real.binEntropy γ := by
    have hexp_le : Real.exp ((4 / 3 : ℝ) * (rOv + 3 / 4 + Real.binEntropy γ + 1)) ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hexp_lt :
        Real.exp ((4 / 3 : ℝ) * (rOv + 3 / 4 + Real.binEntropy γ + 1)) < ((L + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hlog := Real.log_lt_log (Real.exp_pos _) hexp_lt
    rw [Real.log_exp] at hlog
    dsimp only [γ] at hlog ⊢; linarith
  obtain ⟨_, hρDelta_pos, hρDelta_le1, hδ_pos, hδ_lt_one, hρDelta_lim,
    hδ_ratio, hρDelta_log, hn_delta_atTop, hn_rho_atTop⟩ := schedule_rhoDelta_log_tendsto
  obtain ⟨C_awgn, c_awgn, base_pkg, hC_awgn_pos, hc_awgn_pos, hbase_ev⟩ :=
    exists_base_code_seq ha_pos hρDec hb_lt hrMid_pos hb_cap hrOv_lt hρDelta_pos hρDelta_lim
  obtain ⟨C₀, C₁, C₂, c₂, c₄, dec_pkg, _, hC₁_pos, _, hc₂_pos, hc₄_pos, hrate_le_rOv, hfin_ev⟩ :=
    exists_dec_code_seq hρDec hρAdv hL1 hrMid_pos hρDelta_pos hρDelta_lim
      hρDelta_log hδ_pos hδ_lt_one hδ_ratio base_pkg hbase_ev
  let : ∀ n, MeasurableSpace (dec_pkg n).M := fun n ↦ (dec_pkg n).instMS
  let : ∀ n, MeasurableSingletonClass (dec_pkg n).M := fun n ↦ (dec_pkg n).instMSC
  let : ∀ n, Fintype (dec_pkg n).M := fun n ↦ (dec_pkg n).instFin
  let : ∀ n, DecidableEq (dec_pkg n).M := fun n ↦ (dec_pkg n).instDec
  let : ∀ n, Nonempty (dec_pkg n).M := fun n ↦ (dec_pkg n).instNE
  let J_fin : ∀ n, StochasticCode (dec_pkg n).M n := fun n ↦ (dec_pkg n).J
  have hpow_nn : ∀ n : ℕ, 0 ≤ codePower (J_fin n) := fun n ↦ by
    obtain ⟨m₀⟩ := ‹∀ n, Nonempty (dec_pkg n).M› n
    have hcw : 0 ≤ codewordPower (J_fin n) m₀ := by
      rw [codewordPower_def]
      exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (Nat.cast_nonneg n)
    exact hcw.trans (codewordPower_le_codePower (J_fin n) m₀)
  have hpow_bdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ codePower (J_fin n)) := by
    refine ⟨a + C₁, (hfin_ev.mono fun n h ↦ ?_)⟩
    have hsqrt1 : Real.sqrt (capRhoDelta n) ≤ 1 := Real.sqrt_le_one.mpr (hρDelta_le1 n)
    have hmul : C₁ * Real.sqrt (capRhoDelta n) ≤ C₁ := mul_le_of_le_one_right hC₁_pos.le hsqrt1
    calc codePower (J_fin n) ≤ a + C₁ * Real.sqrt (capRhoDelta n) := h.2.2.1
      _ ≤ a + C₁ := add_le_add_right hmul a
  have hpow_rhs_lim :
      Tendsto (fun n : ℕ ↦ a + C₁ * Real.sqrt (capRhoDelta n)) atTop (𝓝 a) := by
    have hsqrt_lim : Tendsto (fun n : ℕ ↦ Real.sqrt (capRhoDelta n)) atTop (𝓝 0) := by
      simpa using hρDelta_lim.sqrt
    simpa using tendsto_const_nhds.add (hsqrt_lim.const_mul C₁)
  have hpow_limsup : Filter.limsup (fun n ↦ codePower (J_fin n)) atTop ≤ ρ := by
    have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ codePower (J_fin n)) :=
      isBoundedUnder_of ⟨0, hpow_nn⟩
    have hle := limsup_le_limsup (hfin_ev.mono fun _ h ↦ h.2.2.1)
      hbdd_ge.isCoboundedUnder_le hpow_rhs_lim.isBoundedUnder_le
    rw [hpow_rhs_lim.limsup_eq] at hle
    exact hle.trans ha_lt_ρ.le
  have hrate_liminf : r ≤ Filter.liminf (fun n ↦ codeRate (J_fin n)) atTop := by
    have hrate_lhs_lim :
        Tendsto (fun n : ℕ ↦ rMid - C₀ * ((capRhoDelta n) ^ 2 + Real.log (n : ℝ) / (n : ℝ)))
          atTop (𝓝 rMid) := by
      have hsq : Tendsto (fun n : ℕ ↦ (capRhoDelta n) ^ 2) atTop (𝓝 0) := by
        simpa using hρDelta_lim.pow 2
      have hloss :
          Tendsto (fun n : ℕ ↦ C₀ * ((capRhoDelta n) ^ 2 + Real.log (n : ℝ) / (n : ℝ)))
            atTop (𝓝 0) := by
        simpa using (hsq.add tendsto_log_div_n_zero).const_mul C₀
      simpa using tendsto_const_nhds.sub hloss
    have hev_lhs : ∀ᶠ n : ℕ in atTop,
        r ≤ rMid - C₀ * ((capRhoDelta n) ^ 2 + Real.log (n : ℝ) / (n : ℝ)) :=
      (hrate_lhs_lim.eventually (Ioi_mem_nhds hrMid_gt)).mono fun _ h ↦ h.le
    have hev_r : ∀ᶠ n : ℕ in atTop, r ≤ codeRate (J_fin n) :=
      (hev_lhs.and hfin_ev).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2.2.1
    have hrate_bdd_le : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ codeRate (J_fin n)) :=
      isBoundedUnder_of ⟨rOv, hrate_le_rOv⟩
    exact le_liminf_of_le hrate_bdd_le.isCoboundedUnder_ge hev_r
  have herr_exp1 : Tendsto (fun n : ℕ ↦ C_awgn * Real.exp (-c_awgn * (n : ℝ))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ -c_awgn * (n : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_awgn_pos) tendsto_natCast_atTop_atTop
    simpa using (Real.tendsto_exp_atBot.comp hmul).const_mul C_awgn
  have herr_exp2 :
      Tendsto (fun n : ℕ ↦ C₂ * Real.exp (-c₂ * (n : ℝ) * (capDelta n) ^ 2)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ -c₂ * (n : ℝ) * (capDelta n) ^ 2) atTop atBot := by
      have h1 := Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc₂_pos) hn_delta_atTop
      simpa [mul_assoc] using h1
    simpa using (Real.tendsto_exp_atBot.comp hmul).const_mul C₂
  have herr_lim : Tendsto (fun n ↦ codeErrorProb (J_fin n) ρDec) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ codeErrorProb_nonneg (J_fin n) ρDec)
      (hfin_ev.mono fun _ h ↦ h.2.2.2.1) ?_
    simpa using herr_exp1.add herr_exp2
  have hauth_lim : Tendsto (fun n ↦ falseAuthProb (J_fin n) ρDec ρAdv) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ -c₄ * (n : ℝ) * (capRhoDelta n) ^ 2) atTop atBot := by
      have h1 := Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc₄_pos) hn_rho_atTop
      simpa [mul_assoc] using h1
    have hrhs : Tendsto (fun n : ℕ ↦ Real.exp (-c₄ * (n : ℝ) * (capRhoDelta n) ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hmul
    exact squeeze_zero' (Eventually.of_forall fun n ↦ falseAuthProb_nonneg (J_fin n) ρDec ρAdv)
      (hfin_ev.mono fun _ h ↦ h.2.2.2.2) hrhs
  rw [isAchievableAuthRate_def]
  exact ⟨fun n ↦ (dec_pkg n).M, fun n ↦ (dec_pkg n).instMS, fun n ↦ (dec_pkg n).instMSC,
    fun n ↦ (dec_pkg n).instFin, fun n ↦ (dec_pkg n).instDec, fun n ↦ (dec_pkg n).instNE,
    J_fin, hpow_bdd, hfin_ev.mono fun _ h ↦ h.1, hpow_limsup, hrate_liminf,
    herr_lim.limsup_eq, hauth_lim.limsup_eq⟩

/-! ### 4. Noiseless adversary (`ρAdv = 0`) converse (`main.tex:2560-2568`) -/

private lemma iidGaussian_zero (n : ℕ) :
    iidGaussian n 0 = Measure.dirac (0 : Fin n → ℝ) := by
  rw [iidGaussian_def, Real.toNNReal_zero]
  simp_rw [gaussianReal_zero_var]
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  by_cases h0 : (0 : Fin n → ℝ) ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem h0, Pi.one_apply]
    have hs0 : ∀ i : Fin n, (0 : ℝ) ∈ s i := fun i ↦ h0 i (Set.mem_univ i)
    simp [Measure.dirac_apply' _ (hs _), hs0]
  · rw [Set.indicator_of_notMem h0]
    simp only [Set.mem_pi, Set.mem_univ, forall_const, not_forall] at h0
    obtain ⟨i, hi⟩ := h0
    refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
    have hi' : (0 : ℝ) ∉ s i := hi
    rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_notMem hi']

/-- When the adversary observes the codeword without noise (`ρAdv = 0`) and `2 ≤ |M|`, there
exists a deterministic affine injection `Z(v, a) = x₀ - v` producing `x₀ + G_Dec` for some
forged message `b ≠ a`, giving `falseAuthProb H ρDec 0 ≥ 1 - codeErrorProb H ρDec`
(`main.tex:2560-2564`). -/
theorem falseAuthProb_ge_one_sub_codeErrorProb_of_rhoAdv_zero {M : Type*} [MeasurableSpace M]
    [MeasurableSingletonClass M] [Fintype M] {n : ℕ}
    (hcard : 2 ≤ Fintype.card M) (H : StochasticCode M n) (ρDec : ℝ) :
    1 - codeErrorProb H ρDec ≤ falseAuthProb H ρDec 0 := by
  classical
  have hiid0 : iidGaussian n 0 = Measure.dirac (0 : Fin n → ℝ) := iidGaussian_zero n
  have hM_pos : (0 : ℝ) < (Fintype.card M : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card M)
  let S_dec (m : M) : Set (Fin n → ℝ) := {y : Fin n → ℝ | H.decoder y = Sum.inl m}
  have hS_dec_meas (m : M) : MeasurableSet (S_dec m) :=
    H.measurable_decoder (measurableSet_singleton_inl_full m)
  let p : M → ℝ := fun m ↦ ((H.encoder m) ∗ iidGaussian n ρDec).real (S_dec m)
  have hcompl_eq (m : M) :
      ((H.encoder m) ∗ iidGaussian n ρDec).real {y : Fin n → ℝ | H.decoder y ≠ Sum.inl m} =
        1 - p m := by
    have heq : {y : Fin n → ℝ | H.decoder y ≠ Sum.inl m} = (S_dec m)ᶜ := by
      ext y; simp [S_dec]
    rw [heq, Measure.real, measure_compl (hS_dec_meas m) (measure_ne_top _ _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]
    rfl
  have havg_eq : 1 - codeErrorProb H ρDec = (∑ m : M, p m) / (Fintype.card M : ℝ) := by
    rw [codeErrorProb_def]
    simp_rw [hcompl_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, sub_div, div_self hM_pos.ne']
    ring
  have hex_b : ∃ b : M, 1 - codeErrorProb H ρDec ≤ p b := by
    by_contra! hlt
    have hne : (Finset.univ : Finset M).Nonempty := by
      rw [← Finset.card_pos, Finset.card_univ]; omega
    have hsum_lt : ∑ m : M, p m < ∑ _m : M, (1 - codeErrorProb H ρDec) :=
      Finset.sum_lt_sum_of_nonempty hne fun m _ ↦ hlt m
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_lt
    have hmul_eq : (Fintype.card M : ℝ) * (1 - codeErrorProb H ρDec) = ∑ m : M, p m := by
      rw [havg_eq]; field_simp [hM_pos.ne']
    linarith
  obtain ⟨b, hb⟩ := hex_b
  let E_b : Set ((Fin n → ℝ) × (Fin n → ℝ)) := {q | q.1 + q.2 ∈ S_dec b}
  have hE_b_meas : MeasurableSet E_b := (hS_dec_meas b).preimage measurable_add
  have hpb_int : p b =
      ∫ x : Fin n → ℝ, (iidGaussian n ρDec).real {g : Fin n → ℝ | H.decoder (x + g) = Sum.inl b}
        ∂(H.encoder b) := by
    dsimp only [p]
    rw [Measure.conv, map_measureReal_apply measurable_add (hS_dec_meas b)]
    change ((H.encoder b).prod (iidGaussian n ρDec)).real E_b = _
    rw [← integral_indicator_one hE_b_meas]
    change ∫ q, E_b.indicator (fun _ ↦ (1 : ℝ)) q
        ∂((H.encoder b).prod (iidGaussian n ρDec)) = _
    rw [integral_prod _ ((integrable_const (1 : ℝ)).indicator hE_b_meas)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have hslice : {g : Fin n → ℝ | H.decoder (x + g) = Sum.inl b} = Prod.mk x ⁻¹' E_b := rfl
    have hslice_meas : MeasurableSet (Prod.mk x ⁻¹' E_b) :=
      hE_b_meas.preimage ((measurable_const (a := x)).prodMk measurable_id)
    rw [hslice, ← integral_indicator_one hslice_meas]
    rfl
  let f_dec : (Fin n → ℝ) → ℝ :=
    fun x ↦ (iidGaussian n ρDec).real {g : Fin n → ℝ | H.decoder (x + g) = Sum.inl b}
  have hf_dec_meas : Measurable f_dec := by
    have heq : f_dec = fun x ↦ ∫ g : Fin n → ℝ, E_b.indicator (fun _ ↦ (1 : ℝ)) (x, g)
        ∂(iidGaussian n ρDec) := by
      ext x
      have hslice : {g : Fin n → ℝ | H.decoder (x + g) = Sum.inl b} = Prod.mk x ⁻¹' E_b := rfl
      have hslice_meas : MeasurableSet (Prod.mk x ⁻¹' E_b) :=
        hE_b_meas.preimage ((measurable_const (a := x)).prodMk measurable_id)
      dsimp only [f_dec]; rw [hslice, ← integral_indicator_one hslice_meas]; rfl
    rw [heq]
    have hsm : StronglyMeasurable fun (p : (Fin n → ℝ) × (Fin n → ℝ)) ↦
        E_b.indicator (fun _ ↦ (1 : ℝ)) p :=
      (measurable_const.indicator hE_b_meas).stronglyMeasurable
    exact hsm.integral_prod_right'.measurable
  have hf_dec_int : Integrable f_dec (H.encoder b) :=
    (integrable_const (1 : ℝ)).mono' hf_dec_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hex_x0 : ∃ x₀ : Fin n → ℝ,
      1 - codeErrorProb H ρDec ≤
        (iidGaussian n ρDec).real {g : Fin n → ℝ | H.decoder (x₀ + g) = Sum.inl b} := by
    by_contra! hlt
    let diff : (Fin n → ℝ) → ℝ := fun x ↦ (1 - codeErrorProb H ρDec) - f_dec x
    have hdiff_int : Integrable diff (H.encoder b) := (integrable_const _).sub hf_dec_int
    have hdiff_nn : ∀ x, 0 ≤ diff x := fun x ↦ sub_nonneg.mpr (hlt x).le
    have hdiff_ne : ∫ x, diff x ∂(H.encoder b) ≠ 0 := by
      intro hzero
      obtain ⟨x_any, hx_any⟩ :=
        ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hdiff_nn) hdiff_int).mp hzero).exists
      dsimp only [Pi.zero_apply, diff] at hx_any
      linarith [hlt x_any]
    have hdiff_pos : 0 < ∫ x, diff x ∂(H.encoder b) :=
      lt_of_le_of_ne (integral_nonneg hdiff_nn) (Ne.symm hdiff_ne)
    rw [integral_sub (integrable_const _) hf_dec_int, integral_const, probReal_univ,
      smul_eq_mul, one_mul] at hdiff_pos
    change 0 < (1 - codeErrorProb H ρDec) - ∫ x, f_dec x ∂(H.encoder b) at hdiff_pos
    linarith [hb, hpb_int]
  obtain ⟨x₀, hx₀⟩ := hex_x0
  have ha_ne : ∃ a : M, a ≠ b := by
    have hcard_er : 0 < (Finset.univ.erase b).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ]; omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hcard_er
    exact ⟨a, (Finset.mem_erase.mp ha).1⟩
  obtain ⟨a, hab⟩ := ha_ne
  let Z : (Fin n → ℝ) × M → (Fin n → ℝ) := fun q ↦ x₀ - q.1
  have hZ : Measurable Z := measurable_const.sub measurable_fst
  have hsub :
      (Set.univ : Set (Fin n → ℝ)) ×ˢ
          (({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)) ×ˢ
            {g : Fin n → ℝ | H.decoder (x₀ + g) = Sum.inl b}) ⊆
        {p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) |
          H.decoder (p.1 + p.2.2 + Z (p.1 + p.2.1, a)) ∉
            ({Sum.inl a, Sum.inr ()} : Set (M ⊕ Unit))} := by
    rintro ⟨x, gAdv, gDec⟩ ⟨_, hgAdv, hgDec⟩
    dsimp only at hgAdv
    rw [Set.mem_singleton_iff] at hgAdv
    simp only [mem_ofPred_eq] at hgDec ⊢
    have heq : x + gDec + Z (x + gAdv, a) = x₀ + gDec := by
      dsimp only [Z]; rw [hgAdv]; abel
    rw [heq, hgDec]
    simp [hab.symm]
  have hprod_eq :
      ((iidGaussian n ρDec).real {g : Fin n → ℝ | H.decoder (x₀ + g) = Sum.inl b}) =
        (channelNoiseJoint H ρDec 0 a).real
          ((Set.univ : Set (Fin n → ℝ)) ×ˢ
            (({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)) ×ˢ
              {g : Fin n → ℝ | H.decoder (x₀ + g) = Sum.inl b})) := by
    rw [channelNoiseJoint_def, hiid0]
    simp only [Measure.real, Measure.prod_prod, measure_univ, one_mul]
    rw [Measure.dirac_apply_of_mem (Set.mem_singleton (0 : Fin n → ℝ)), one_mul]
  have hevent_le : (iidGaussian n ρDec).real {g : Fin n → ℝ | H.decoder (x₀ + g) = Sum.inl b} ≤
      adversaryFalseAuthEventProb H ρDec 0 Z a := by
    rw [hprod_eq, adversaryFalseAuthEventProb_def]
    exact measureReal_mono hsub (measure_ne_top _ _)
  exact (hx₀.trans hevent_le).trans (adversaryFalseAuthEventProb_le_falseAuthProb H ρDec 0 hZ a)

/-- When `ρAdv = 0`, no positive rate is achievable (`main.tex:2565-2568`). -/
theorem not_isAchievableAuthRate_of_pos_of_rhoAdv_zero {ρ ρDec r : ℝ}
    (hr : 0 < r) : ¬ IsAchievableAuthRate ρ ρDec 0 r := by
  intro hr_ach
  rw [isAchievableAuthRate_def] at hr_ach
  rcases hr_ach with ⟨M, _, _, _, _, _, H, _, _, _, hrate, herr, hauth⟩
  have hrate_bdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ codeRate (H n)) :=
    isBoundedUnder_of ⟨0, fun n ↦ by
      rw [codeRate_def]
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos))
        (Nat.cast_nonneg n)⟩
  have hev_rate : ∀ᶠ n : ℕ in atTop, 0 < codeRate (H n) :=
    eventually_lt_of_lt_liminf (hr.trans_le hrate) hrate_bdd_ge
  have hev_card : ∀ᶠ n : ℕ in atTop, 2 ≤ Fintype.card (M n) := by
    filter_upwards [hev_rate] with n hn
    by_contra hlt; push Not at hlt
    have hcard1 : Fintype.card (M n) = 1 := by
      have hpos := Fintype.card_pos (α := M n); omega
    rw [codeRate_def, hcard1, Nat.cast_one, Real.log_one, zero_div] at hn
    exact lt_irrefl 0 hn
  have herr_bdd_le : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ codeErrorProb (H n) ρDec) :=
    isBoundedUnder_of ⟨1, fun n ↦ codeErrorProb_le_one (H n) ρDec⟩
  have herr_bdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ codeErrorProb (H n) ρDec) :=
    isBoundedUnder_of ⟨0, fun n ↦ codeErrorProb_nonneg (H n) ρDec⟩
  have herr_lim : Tendsto (fun n ↦ codeErrorProb (H n) ρDec) atTop (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le
      (le_liminf_of_le herr_bdd_le.isCoboundedUnder_ge
        (Eventually.of_forall fun n ↦ codeErrorProb_nonneg (H n) ρDec))
      herr.le herr_bdd_le herr_bdd_ge
  have hauth_bdd_le : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ falseAuthProb (H n) ρDec 0) :=
    isBoundedUnder_of ⟨1, fun n ↦ falseAuthProb_le_one (H n) ρDec 0⟩
  have hauth_bdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ falseAuthProb (H n) ρDec 0) :=
    isBoundedUnder_of ⟨0, fun n ↦ falseAuthProb_nonneg (H n) ρDec 0⟩
  have hauth_lim : Tendsto (fun n ↦ falseAuthProb (H n) ρDec 0) atTop (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le
      (le_liminf_of_le hauth_bdd_le.isCoboundedUnder_ge
        (Eventually.of_forall fun n ↦ falseAuthProb_nonneg (H n) ρDec 0))
      hauth.le hauth_bdd_le hauth_bdd_ge
  have hev_comb : ∀ᶠ n : ℕ in atTop,
      codeErrorProb (H n) ρDec < 1 / 3 ∧ falseAuthProb (H n) ρDec 0 < 1 / 3 :=
    (herr_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))).and
      (hauth_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)))
  obtain ⟨n, hn_card, hen, han⟩ := (hev_card.and hev_comb).exists
  have hmain := falseAuthProb_ge_one_sub_codeErrorProb_of_rhoAdv_zero hn_card (H n) ρDec
  linarith

/-! ### 5. Authenticated capacity theorem (`thm:cap`, `main.tex:1018-1020`) -/

/-- **Authenticated Capacity of the AWGN Channel (`thm:cap`, `main.tex:1018-1020`)**:
For any power constraint `ρ ≥ 0`, decoder noise variance `ρDec > 0`, and adversary noise variance
`ρAdv ≥ 0`, the authenticated capacity equals the non-adversarial Shannon AWGN capacity when
`ρAdv > 0`, and `0` when `ρAdv = 0`. -/
theorem authenticatedCapacity_eq {ρ ρDec ρAdv : ℝ}
    (hρ : 0 ≤ ρ) (hρDec : 0 < ρDec) (hρAdv : 0 ≤ ρAdv) :
    authenticatedCapacity ρ ρDec ρAdv =
      if 0 < ρAdv then awgnChannelCapacity ρ ρDec else 0 := by
  rw [authenticatedCapacity_def]
  have hne : ({r : ℝ | IsAchievableAuthRate ρ ρDec ρAdv r}).Nonempty :=
    ⟨0, isAchievableAuthRate_zero hρ ρDec ρAdv⟩
  split_ifs with hpos
  · refine le_antisymm ?_ ?_
    · refine Real.sSup_le (fun r hr ↦ ?_) (awgnChannelCapacity_nonneg hρ hρDec)
      exact isAchievableAuthRate_le_awgnChannelCapacity hρ hρDec hr
    · have hbdd : BddAbove {r : ℝ | IsAchievableAuthRate ρ ρDec ρAdv r} :=
        ⟨awgnChannelCapacity ρ ρDec, fun r hr ↦
          isAchievableAuthRate_le_awgnChannelCapacity hρ hρDec hr⟩
      by_cases hC0 : awgnChannelCapacity ρ ρDec ≤ 0
      · exact hC0.trans (le_csSup hbdd (isAchievableAuthRate_zero hρ ρDec ρAdv))
      · push Not at hC0
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        by_cases hεC : awgnChannelCapacity ρ ρDec ≤ ε
        · have h0_le : 0 ≤ sSup {r : ℝ | IsAchievableAuthRate ρ ρDec ρAdv r} :=
            le_csSup hbdd (isAchievableAuthRate_zero hρ ρDec ρAdv)
          linarith
        · push Not at hεC
          let r : ℝ := awgnChannelCapacity ρ ρDec - ε / 2
          have hr_pos : 0 < r := by dsimp only [r]; linarith
          have hr_lt : r < awgnChannelCapacity ρ ρDec := by dsimp only [r]; linarith
          have hr_le : r ≤ sSup {r : ℝ | IsAchievableAuthRate ρ ρDec ρAdv r} :=
            le_csSup hbdd
              (isAchievableAuthRate_of_lt_awgnChannelCapacity hρ hρDec hpos hr_pos hr_lt)
          dsimp only [r] at hr_le; linarith
  · have hρAdv0 : ρAdv = 0 := le_antisymm (not_lt.mp hpos) hρAdv
    subst hρAdv0
    refine le_antisymm ?_ (le_csSup ⟨0, fun r hr ↦ ?_⟩ (isAchievableAuthRate_zero hρ ρDec 0))
    · refine Real.sSup_le (fun r hr ↦ ?_) le_rfl
      by_contra! hr_pos
      exact not_isAchievableAuthRate_of_pos_of_rhoAdv_zero hr_pos hr
    · by_contra! hr_pos
      exact not_isAchievableAuthRate_of_pos_of_rhoAdv_zero hr_pos hr

/-- Expanded logarithmic form of `authenticatedCapacity_eq` matching the display equation in
`thm:cap` (`main.tex:1019`). -/
theorem authenticatedCapacity_eq_log {ρ ρDec ρAdv : ℝ}
    (hρ : 0 ≤ ρ) (hρDec : 0 < ρDec) (hρAdv : 0 ≤ ρAdv) :
    authenticatedCapacity ρ ρDec ρAdv =
      if 0 < ρAdv then (1 / 2 : ℝ) * Real.log (1 + ρ / ρDec) else 0 := by
  rw [authenticatedCapacity_eq hρ hρDec hρAdv, awgnChannelCapacity_def]

end Papers.arxiv_2111_06386

end
