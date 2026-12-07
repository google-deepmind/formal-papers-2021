module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onur Günlü, Ueli Maurer, João Ribeiro,
   "Effects of Quantization on the Multiple-Round Secret-Key Capacity", arXiv:2105.01350 (v3),
   https://arxiv.org/abs/2105.01350. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01350.Protocol

/-!
# Multi-Round Interactive Protocol Markov Monotonicity

This module proves the round-by-round interactive Markov monotonicity inequality
`I(K_A; K_B | F^{2ℓ}, Z_q^n) ≤ n · I(X_q; Y_q | Z_q)` for any `ℓ`-round interactive secret-key
(SK) agreement protocol on the quantized satellite source (`arXiv:2105.01350v3`, Section III),
proved under standard Lean axioms.

## Main declarations

- `SKProtocol.condMutualInfoRVReal_outputKey_le`: Multi-round interactive Markov bound in nats
  `I(K_A; K_B | F^{2ℓ}, Z_q^n) ≤ n · I(X_q; Y_q | Z_q)`.
- `SKProtocol.condMutualInfoBits_outputKey_le`: Multi-round interactive Markov bound in bits.

## Source correspondence

- `arXiv:2105.01350v3`, Section III (``, lines 403–406, Maurer 1993
  interactive SK converse step).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2105_01350

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

public section

private lemma shannonEntropyRVReal_equiv_discrete {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Fintype β] [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (e : α ≃ β) {U : Ω → α} {μ : Measure Ω} (hU : AEMeasurable U μ) :
    shannonEntropyRVReal (fun ω ↦ e (U ω)) μ = shannonEntropyRVReal U μ :=
  shannonEntropyRVReal_comp_equiv ⟨e, Measurable.of_discrete, Measurable.of_discrete⟩ hU

private lemma condMutualInfoRVReal_comm_discrete {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    [Fintype Z] [MeasurableSpace Z] [DiscreteMeasurableSpace Z]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hU : AEMeasurable U μ) (hV : AEMeasurable V μ) (hW : AEMeasurable W μ) :
    condMutualInfoRVReal U V W μ = condMutualInfoRVReal V U W μ := by
  rw [condMutualInfoRVReal_eq_joint hU hV hW, condMutualInfoRVReal_eq_joint hV hU hW]
  let e : (X × Y) × Z ≃ (Y × X) × Z :=
    ⟨fun p ↦ ((p.1.2, p.1.1), p.2), fun p ↦ ((p.1.2, p.1.1), p.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hswap := shannonEntropyRVReal_equiv_discrete e ((hU.prodMk hV).prodMk hW)
  simp only [e, Equiv.coe_fn_mk] at hswap
  linarith

private lemma condMutualInfoRVReal_cond_equiv {Ω X Y Z Z' : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    [Fintype Z] [MeasurableSpace Z] [DiscreteMeasurableSpace Z]
    [Fintype Z'] [MeasurableSpace Z'] [DiscreteMeasurableSpace Z']
    (e : Z ≃ Z') {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hU : AEMeasurable U μ) (hV : AEMeasurable V μ) (hW : AEMeasurable W μ) :
    condMutualInfoRVReal U V (fun ω ↦ e (W ω)) μ = condMutualInfoRVReal U V W μ := by
  have heW : AEMeasurable (fun ω ↦ e (W ω)) μ :=
    (Measurable.of_discrete (f := e)).comp_aemeasurable hW
  rw [condMutualInfoRVReal_eq_joint hU hV heW, condMutualInfoRVReal_eq_joint hU hV hW]
  have h1 := shannonEntropyRVReal_equiv_discrete (Equiv.prodCongr (Equiv.refl X) e) (hU.prodMk hW)
  have h2 := shannonEntropyRVReal_equiv_discrete (Equiv.prodCongr (Equiv.refl Y) e) (hV.prodMk hW)
  have h3 := shannonEntropyRVReal_equiv_discrete (Equiv.prodCongr (Equiv.refl (X × Y)) e)
    ((hU.prodMk hV).prodMk hW)
  have h4 := shannonEntropyRVReal_equiv_discrete e hW
  simp only [Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map] at h1 h2 h3
  linarith

private lemma condMutualInfoRVReal_markov_split {Ω X Y W M : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    [Fintype W] [MeasurableSpace W] [DiscreteMeasurableSpace W]
    [Fintype M] [MeasurableSpace M] [DiscreteMeasurableSpace M]
    {u : Ω → X} {v : Ω → Y} {w : Ω → W} {m : Ω → M} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) (hw : AEMeasurable w μ)
    (hm : AEMeasurable m μ)
    (hmarkov : condMutualInfoRVReal m v (fun ω ↦ (u ω, w ω)) μ = 0) :
    condMutualInfoRVReal m v w μ + condMutualInfoRVReal u v (fun ω ↦ (w ω, m ω)) μ =
      condMutualInfoRVReal u v w μ := by
  have h1 := condMutualInfoRVReal_eq_joint hm hv (hu.prodMk hw)
  have h2 := condMutualInfoRVReal_eq_joint hm hv hw
  have h3 := condMutualInfoRVReal_eq_joint hu hv (hw.prodMk hm)
  have h4 := condMutualInfoRVReal_eq_joint hu hv hw
  rw [hmarkov] at h1
  let eMYW : (M × Y) × W ≃ Y × (W × M) :=
    ⟨fun p ↦ (p.1.2, (p.2, p.1.1)), fun p ↦ ((p.2.2, p.1), p.2.1), fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eMXW : M × (X × W) ≃ X × (W × M) :=
    ⟨fun p ↦ (p.2.1, (p.2.2, p.1)), fun p ↦ (p.2.2, (p.1, p.2.1)), fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e4 : (M × Y) × (X × W) ≃ (X × Y) × (W × M) :=
    ⟨fun p ↦ ((p.2.1, p.1.2), (p.2.2, p.1.1)), fun p ↦ ((p.2.2, p.1.2), (p.1.1, p.2.1)),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eYXW : Y × (X × W) ≃ (X × Y) × W :=
    ⟨fun p ↦ ((p.2.1, p.1), p.2.2), fun p ↦ (p.1.2, (p.1.1, p.2)), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have eqMW := shannonEntropyRVReal_equiv_discrete (Equiv.prodComm M W) (hm.prodMk hw)
  have eqMYW := shannonEntropyRVReal_equiv_discrete eMYW ((hm.prodMk hv).prodMk hw)
  have eqMXW := shannonEntropyRVReal_equiv_discrete eMXW (hm.prodMk (hu.prodMk hw))
  have eq4 := shannonEntropyRVReal_equiv_discrete e4 ((hm.prodMk hv).prodMk (hu.prodMk hw))
  have eqYXW := shannonEntropyRVReal_equiv_discrete eYXW (hv.prodMk (hu.prodMk hw))
  simp only [Equiv.prodComm_apply, Prod.swap, eMYW, eMXW, e4, eYXW, Equiv.coe_fn_mk]
    at eqMW eqMYW eqMXW eq4 eqYXW
  linarith

private lemma condMutualInfoRVReal_add_cond_le {Ω X Y W M : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    [Fintype W] [MeasurableSpace W] [DiscreteMeasurableSpace W]
    [Fintype M] [MeasurableSpace M] [DiscreteMeasurableSpace M]
    {u : Ω → X} {v : Ω → Y} {w : Ω → W} {m : Ω → M} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) (hw : AEMeasurable w μ)
    (hm : AEMeasurable m μ)
    (hmarkov : condMutualInfoRVReal m v (fun ω ↦ (u ω, w ω)) μ = 0) :
    condMutualInfoRVReal u v (fun ω ↦ (w ω, m ω)) μ ≤ condMutualInfoRVReal u v w μ := by
  linarith [condMutualInfoRVReal_markov_split hu hv hw hm hmarkov,
    condMutualInfoRVReal_nonneg hm hv hw]

private lemma condMutualInfoRVReal_le_of_markov {Ω X Y W M : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    [Fintype W] [MeasurableSpace W] [DiscreteMeasurableSpace W]
    [Fintype M] [MeasurableSpace M] [DiscreteMeasurableSpace M]
    {u : Ω → X} {v : Ω → Y} {w : Ω → W} {m : Ω → M} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) (hw : AEMeasurable w μ)
    (hm : AEMeasurable m μ)
    (hmarkov : condMutualInfoRVReal m v (fun ω ↦ (u ω, w ω)) μ = 0) :
    condMutualInfoRVReal m v w μ ≤ condMutualInfoRVReal u v w μ := by
  linarith [condMutualInfoRVReal_markov_split hu hv hw hm hmarkov,
    condMutualInfoRVReal_nonneg hu hv (hw.prodMk hm)]

private lemma snoc_eq_iff {m : ℕ} {α : Type*} (g : Fin m → α) (a : α) (h : Fin (m + 1) → α) :
    Fin.snoc (α := fun _ ↦ α) g a = h ↔ g = Fin.init h ∧ a = h (Fin.last m) := by
  refine ⟨fun heq ↦ ?_, fun ⟨hg, ha⟩ ↦ ?_⟩
  · subst heq; simp
  · subst hg ha; exact Fin.snoc_init_self h

private def aliceConsistent {n ℓ : ℕ} (P : SKProtocol n ℓ) :
    (k : ℕ) → k ≤ ℓ → (Fin n → Bool) → P.RandA → (Fin (2 * k) → P.Msg) → Prop
  | 0, _, _, _, _ => True
  | k + 1, hk, x, rA, f =>
    aliceConsistent P k (Nat.le_of_succ_le hk) x rA (Fin.init (Fin.init f)) ∧
      P.aliceSend ⟨k, hk⟩ x rA (Fin.init (Fin.init f)) = (Fin.init f) (Fin.last (2 * k))

private def bobConsistent {n ℓ : ℕ} (P : SKProtocol n ℓ) :
    (k : ℕ) → k ≤ ℓ → (Fin n → Bool) → P.RandB → (Fin (2 * k) → P.Msg) → Prop
  | 0, _, _, _, _ => True
  | k + 1, hk, y, rB, f =>
    bobConsistent P k (Nat.le_of_succ_le hk) y rB (Fin.init (Fin.init f)) ∧
      P.bobSend ⟨k, hk⟩ y rB (Fin.init f) = f (Fin.last (2 * k + 1))

private lemma measurableSet_aliceConsistent {n ℓ : ℕ} (P : SKProtocol n ℓ) :
    ∀ (k : ℕ) (hk : k ≤ ℓ) (x : Fin n → Bool) (f : Fin (2 * k) → P.Msg),
      MeasurableSet {rA : P.RandA | aliceConsistent P k hk x rA f}
  | 0, _, _, _ => MeasurableSet.univ
  | k + 1, hk, x, f =>
    (measurableSet_aliceConsistent P k (Nat.le_of_succ_le hk) x (Fin.init (Fin.init f))).inter
      (P.aliceSend_measurable ⟨k, hk⟩ x (Fin.init (Fin.init f)) (measurableSet_singleton _))

private lemma measurableSet_bobConsistent {n ℓ : ℕ} (P : SKProtocol n ℓ) :
    ∀ (k : ℕ) (hk : k ≤ ℓ) (y : Fin n → Bool) (f : Fin (2 * k) → P.Msg),
      MeasurableSet {rB : P.RandB | bobConsistent P k hk y rB f}
  | 0, _, _, _ => MeasurableSet.univ
  | k + 1, hk, y, f =>
    (measurableSet_bobConsistent P k (Nat.le_of_succ_le hk) y (Fin.init (Fin.init f))).inter
      (P.bobSend_measurable ⟨k, hk⟩ y (Fin.init f) (measurableSet_singleton _))

private lemma transcriptRound_eq_iff {n ℓ : ℕ} (P : SKProtocol n ℓ) :
    ∀ (k : ℕ) (hk : k ≤ ℓ) (x y : Fin n → Bool) (rA : P.RandA) (rB : P.RandB)
      (f : Fin (2 * k) → P.Msg),
      P.transcriptRound k hk x y rA rB = f ↔
        aliceConsistent P k hk x rA f ∧ bobConsistent P k hk y rB f
  | 0, _, _, _, _, _, f =>
    ⟨fun _ ↦ ⟨trivial, trivial⟩, fun _ ↦ funext fun j ↦ j.elim0⟩
  | k + 1, hk, x, y, rA, rB, f => by
    rw [P.transcriptRound_succ_eq_snoc k hk x y rA rB, snoc_eq_iff]
    have hhalf : P.transcriptHalf k hk x y rA rB = Fin.init f ↔
        (aliceConsistent P k (Nat.le_of_succ_le hk) x rA (Fin.init (Fin.init f)) ∧
          bobConsistent P k (Nat.le_of_succ_le hk) y rB (Fin.init (Fin.init f))) ∧
        P.aliceSend ⟨k, hk⟩ x rA (Fin.init (Fin.init f)) = (Fin.init f) (Fin.last (2 * k)) := by
      rw [P.transcriptHalf_eq_snoc k hk x y rA rB, snoc_eq_iff]
      refine ⟨fun ⟨hp, hm⟩ ↦ ?_, fun ⟨hrec, hm⟩ ↦ ?_⟩
      · rw [hp] at hm
        exact ⟨(transcriptRound_eq_iff P k (Nat.le_of_lt hk) x y rA rB
          (Fin.init (Fin.init f))).mp hp, hm⟩
      · have hp := (transcriptRound_eq_iff P k (Nat.le_of_lt hk) x y rA rB
          (Fin.init (Fin.init f))).mpr hrec
        rw [hp]; exact ⟨rfl, hm⟩
    refine ⟨fun ⟨hh, hb⟩ ↦ ?_, fun ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩ ↦ ?_⟩
    · rw [hh] at hb; obtain ⟨⟨ha1, hb1⟩, ha2⟩ := hhalf.mp hh; exact ⟨⟨ha1, ha2⟩, ⟨hb1, hb⟩⟩
    · have hh := hhalf.mpr ⟨⟨ha1, hb1⟩, ha2⟩; rw [hh]; exact ⟨rfl, hb2⟩

private lemma transcriptHalf_eq_iff {n ℓ : ℕ} (P : SKProtocol n ℓ) (k : ℕ) (hk : k < ℓ)
    (x y : Fin n → Bool) (rA : P.RandA) (rB : P.RandB) (fHalf : Fin (2 * k + 1) → P.Msg) :
    P.transcriptHalf k hk x y rA rB = fHalf ↔
      (aliceConsistent P k (Nat.le_of_lt hk) x rA (Fin.init fHalf) ∧
        P.aliceSend ⟨k, hk⟩ x rA (Fin.init fHalf) = fHalf (Fin.last (2 * k))) ∧
      bobConsistent P k (Nat.le_of_lt hk) y rB (Fin.init fHalf) := by
  rw [P.transcriptHalf_eq_snoc k hk x y rA rB, snoc_eq_iff]
  refine ⟨fun ⟨hp, hm⟩ ↦ ?_, fun ⟨⟨ha, hm⟩, hb⟩ ↦ ?_⟩
  · rw [hp] at hm
    obtain ⟨ha, hb⟩ :=
      (transcriptRound_eq_iff P k (Nat.le_of_lt hk) x y rA rB (Fin.init fHalf)).mp hp
    exact ⟨⟨ha, hm⟩, hb⟩
  · have hp :=
      (transcriptRound_eq_iff P k (Nat.le_of_lt hk) x y rA rB (Fin.init fHalf)).mpr ⟨ha, hb⟩
    rw [hp]; exact ⟨rfl, hm⟩

private lemma measureReal_alice_fiber {n ℓ : ℕ} (P : SKProtocol n ℓ) (w Q : ℝ)
    (x z : Fin n → Bool) {SA : Set P.RandA} (hSA : MeasurableSet SA)
    {SB : (Fin n → Bool) → Set P.RandB} (hSB : ∀ y, MeasurableSet (SB y)) :
    (protocolMeasure w Q P).real
        {ω : ProtocolSpace P | sourceXq ω.1 = x ∧ sourceZq ω.1 = z ∧
          ω.2.1 ∈ SA ∧ ω.2.2 ∈ SB (sourceYq ω.1)} =
      P.μA.real SA * ∑ y : Fin n → Bool,
        (satelliteBlockMeasure n w Q).real
          {s | sourceXq s = x ∧ sourceYq s = y ∧ sourceZq s = z} * P.μB.real (SB y) := by
  let slice : (Fin n → Bool) → Set (ProtocolSpace P) := fun y ↦
    {s | sourceXq s = x ∧ sourceYq s = y ∧ sourceZq s = z} ×ˢ (SA ×ˢ SB y)
  have hunion : {ω : ProtocolSpace P | sourceXq ω.1 = x ∧ sourceZq ω.1 = z ∧
        ω.2.1 ∈ SA ∧ ω.2.2 ∈ SB (sourceYq ω.1)} =
      ⋃ y ∈ (Finset.univ : Finset (Fin n → Bool)), slice y := by
    ext ⟨s, rA, rB⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, slice, Set.mem_prod]
    exact ⟨fun ⟨hx, hz, hrA, hrB⟩ ↦ ⟨sourceYq s, Finset.mem_univ _, ⟨hx, rfl, hz⟩, hrA, hrB⟩,
      fun ⟨y, _, ⟨hx, hy, hz⟩, hrA, hrB⟩ ↦ ⟨hx, hz, hrA, hy.symm ▸ hrB⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n → Bool))) slice :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.2.1.symm.trans h2.1.2.1)
  have hmeas_slice : ∀ y ∈ (Finset.univ : Finset (Fin n → Bool)), MeasurableSet (slice y) :=
    fun y _ ↦ ((measurable_sourceXq (measurableSet_singleton x)).inter
      ((measurable_sourceYq (measurableSet_singleton y)).inter
        (measurable_sourceZq (measurableSet_singleton z)))).prod (hSA.prod (hSB y))
  rw [hunion, measureReal_biUnion_finset hdisj hmeas_slice, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [protocolMeasure_def, Measure.real, Measure.prod_prod, Measure.prod_prod,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ← Measure.real, ← Measure.real, ← Measure.real]; ring

private lemma measureReal_bob_fiber {n ℓ : ℕ} (P : SKProtocol n ℓ) (w Q : ℝ)
    (y z : Fin n → Bool) {SA : (Fin n → Bool) → Set P.RandA} (hSA : ∀ x, MeasurableSet (SA x))
    {SB : Set P.RandB} (hSB : MeasurableSet SB) :
    (protocolMeasure w Q P).real
        {ω : ProtocolSpace P | sourceYq ω.1 = y ∧ sourceZq ω.1 = z ∧
          ω.2.1 ∈ SA (sourceXq ω.1) ∧ ω.2.2 ∈ SB} =
      P.μB.real SB * ∑ x : Fin n → Bool,
        (satelliteBlockMeasure n w Q).real
          {s | sourceXq s = x ∧ sourceYq s = y ∧ sourceZq s = z} * P.μA.real (SA x) := by
  let slice : (Fin n → Bool) → Set (ProtocolSpace P) := fun x ↦
    {s | sourceXq s = x ∧ sourceYq s = y ∧ sourceZq s = z} ×ˢ (SA x ×ˢ SB)
  have hunion : {ω : ProtocolSpace P | sourceYq ω.1 = y ∧ sourceZq ω.1 = z ∧
        ω.2.1 ∈ SA (sourceXq ω.1) ∧ ω.2.2 ∈ SB} =
      ⋃ x ∈ (Finset.univ : Finset (Fin n → Bool)), slice x := by
    ext ⟨s, rA, rB⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, slice, Set.mem_prod]
    exact ⟨fun ⟨hy, hz, hrA, hrB⟩ ↦ ⟨sourceXq s, Finset.mem_univ _, ⟨rfl, hy, hz⟩, hrA, hrB⟩,
      fun ⟨x, _, ⟨hx, hy, hz⟩, hrA, hrB⟩ ↦ ⟨hy, hz, hx.symm ▸ hrA, hrB⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n → Bool))) slice :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.1.symm.trans h2.1.1)
  have hmeas_slice : ∀ x ∈ (Finset.univ : Finset (Fin n → Bool)), MeasurableSet (slice x) :=
    fun x _ ↦ ((measurable_sourceXq (measurableSet_singleton x)).inter
      ((measurable_sourceYq (measurableSet_singleton y)).inter
        (measurable_sourceZq (measurableSet_singleton z)))).prod ((hSA x).prod hSB)
  rw [hunion, measureReal_biUnion_finset hdisj hmeas_slice, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [protocolMeasure_def, Measure.real, Measure.prod_prod, Measure.prod_prod,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ← Measure.real, ← Measure.real, ← Measure.real]; ring

private lemma measurable_fst_sourceXq {n ℓ : ℕ} (P : SKProtocol n ℓ) :
    Measurable (fun ω : ProtocolSpace P ↦ sourceXq ω.1) :=
  measurable_sourceXq.comp measurable_fst

private lemma measurable_fst_sourceYq {n ℓ : ℕ} (P : SKProtocol n ℓ) :
    Measurable (fun ω : ProtocolSpace P ↦ sourceYq ω.1) :=
  measurable_sourceYq.comp measurable_fst

private lemma measurable_fst_sourceZq {n ℓ : ℕ} (P : SKProtocol n ℓ) :
    Measurable (fun ω : ProtocolSpace P ↦ sourceZq ω.1) :=
  measurable_sourceZq.comp measurable_fst

private lemma condMutualInfoRVReal_alice_zero {n ℓ : ℕ} (P : SKProtocol n ℓ) (w Q : ℝ)
    {F U V : Type*} [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    [Fintype U] [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {T : ProtocolSpace P → F} (hT : Measurable T)
    {CA : (Fin n → Bool) → F → Set P.RandA} (hCA : ∀ x f, MeasurableSet (CA x f))
    {CB : (Fin n → Bool) → F → Set P.RandB} (hCB : ∀ y f, MeasurableSet (CB y f))
    (hrect : ∀ (ω : ProtocolSpace P) (f : F),
      T ω = f ↔ ω.2.1 ∈ CA (sourceXq ω.1) f ∧ ω.2.2 ∈ CB (sourceYq ω.1) f)
    (gA : (Fin n → Bool) → P.RandA → F → U) (hgA : ∀ x f, Measurable (fun rA ↦ gA x rA f))
    (gB : (Fin n → Bool) → P.RandB → F → V) (hgB : ∀ y f, Measurable (fun rB ↦ gB y rB f))
    {UA : ProtocolSpace P → U} (hUA_meas : Measurable UA)
    (hUA : ∀ ω, UA ω = gA (sourceXq ω.1) ω.2.1 (T ω))
    {VB : ProtocolSpace P → V} (hVB_meas : Measurable VB)
    (hVB : ∀ ω, VB ω = gB (sourceYq ω.1) ω.2.2 (T ω)) :
    condMutualInfoRVReal UA VB
      (fun ω ↦ (sourceXq ω.1, (T ω, sourceZq ω.1))) (protocolMeasure w Q P) = 0 := by
  have hW := (measurable_fst_sourceXq P).prodMk (hT.prodMk (measurable_fst_sourceZq P))
  rw [condMutualInfoRVReal_eq_zero_iff hUA_meas.aemeasurable hVB_meas.aemeasurable
    hW.aemeasurable]
  rintro u v ⟨x, f, z⟩
  let Wset : Set (ProtocolSpace P) :=
    (fun ω : ProtocolSpace P ↦ (sourceXq ω.1, (T ω, sourceZq ω.1))) ⁻¹' {(x, (f, z))}
  have hev (PA : U → Prop) (PB : V → Prop) :
      {ω : ProtocolSpace P | PA (UA ω) ∧ PB (VB ω) ∧ ω ∈ Wset} =
        {ω | sourceXq ω.1 = x ∧ sourceZq ω.1 = z ∧
          ω.2.1 ∈ (CA x f ∩ (fun rA ↦ gA x rA f) ⁻¹' {u' | PA u'}) ∧
          ω.2.2 ∈ (CB (sourceYq ω.1) f ∩
            (fun rB ↦ gB (sourceYq ω.1) rB f) ⁻¹' {v' | PB v'})} := by
    ext ω
    simp only [Wset, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
      Prod.mk.injEq, Set.mem_inter_iff]
    refine ⟨fun ⟨hpA, hpB, hx, hf, hz⟩ ↦ ?_, fun ⟨hx, hz, ⟨ha, hpA⟩, ⟨hb, hpB⟩⟩ ↦ ?_⟩
    · obtain ⟨ha, hb⟩ := (hrect ω f).mp hf
      rw [hUA ω, hx, hf] at hpA; rw [hVB ω, hf] at hpB
      exact ⟨hx, hz, ⟨hx ▸ ha, hpA⟩, ⟨hb, hpB⟩⟩
    · have hf : T ω = f := (hrect ω f).mpr ⟨hx.symm ▸ ha, hb⟩
      have hpA' : PA (UA ω) := by rw [hUA ω, hx, hf]; exact hpA
      have hpB' : PB (VB ω) := by rw [hVB ω, hf]; exact hpB
      exact ⟨hpA', hpB', hx, hf, hz⟩
  have hmA (PA : U → Prop) : MeasurableSet (CA x f ∩ (fun rA ↦ gA x rA f) ⁻¹' {u' | PA u'}) :=
    (hCA x f).inter (hgA x f MeasurableSet.of_discrete)
  have hmB (PB : V → Prop) (y : Fin n → Bool) :
      MeasurableSet (CB y f ∩ (fun rB ↦ gB y rB f) ⁻¹' {v' | PB v'}) :=
    (hCB y f).inter (hgB y f MeasurableSet.of_discrete)
  have e1 : UA ⁻¹' {u} ∩ (VB ⁻¹' {v} ∩ Wset) = {ω | (UA ω = u) ∧ (VB ω = v) ∧ ω ∈ Wset} := rfl
  have e2 : Wset = {ω | True ∧ True ∧ ω ∈ Wset} := by ext ω; simp
  have e3 : UA ⁻¹' {u} ∩ Wset = {ω | (UA ω = u) ∧ True ∧ ω ∈ Wset} := by ext ω; simp
  have e4 : VB ⁻¹' {v} ∩ Wset = {ω | True ∧ (VB ω = v) ∧ ω ∈ Wset} := by ext ω; simp
  change (protocolMeasure w Q P).real (UA ⁻¹' {u} ∩ (VB ⁻¹' {v} ∩ Wset)) *
      (protocolMeasure w Q P).real Wset =
    (protocolMeasure w Q P).real (UA ⁻¹' {u} ∩ Wset) *
      (protocolMeasure w Q P).real (VB ⁻¹' {v} ∩ Wset)
  rw [e1, e3, e4]
  conv_lhs => arg 2; rw [e2]
  rw [hev (· = u) (· = v), hev (fun _ ↦ True) (fun _ ↦ True),
    hev (· = u) (fun _ ↦ True), hev (fun _ ↦ True) (· = v),
    measureReal_alice_fiber P w Q x z (hmA _) (hmB _),
    measureReal_alice_fiber P w Q x z (hmA _) (hmB _),
    measureReal_alice_fiber P w Q x z (hmA _) (hmB _),
    measureReal_alice_fiber P w Q x z (hmA _) (hmB _)]
  ring

private lemma condMutualInfoRVReal_bob_zero {n ℓ : ℕ} (P : SKProtocol n ℓ) (w Q : ℝ)
    {F U V : Type*} [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    [Fintype U] [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {T : ProtocolSpace P → F} (hT : Measurable T)
    {CA : (Fin n → Bool) → F → Set P.RandA} (hCA : ∀ x f, MeasurableSet (CA x f))
    {CB : (Fin n → Bool) → F → Set P.RandB} (hCB : ∀ y f, MeasurableSet (CB y f))
    (hrect : ∀ (ω : ProtocolSpace P) (f : F),
      T ω = f ↔ ω.2.1 ∈ CA (sourceXq ω.1) f ∧ ω.2.2 ∈ CB (sourceYq ω.1) f)
    (gA : (Fin n → Bool) → P.RandA → F → U) (hgA : ∀ x f, Measurable (fun rA ↦ gA x rA f))
    (gB : (Fin n → Bool) → P.RandB → F → V) (hgB : ∀ y f, Measurable (fun rB ↦ gB y rB f))
    {UA : ProtocolSpace P → U} (hUA_meas : Measurable UA)
    (hUA : ∀ ω, UA ω = gA (sourceXq ω.1) ω.2.1 (T ω))
    {VB : ProtocolSpace P → V} (hVB_meas : Measurable VB)
    (hVB : ∀ ω, VB ω = gB (sourceYq ω.1) ω.2.2 (T ω)) :
    condMutualInfoRVReal VB UA
      (fun ω ↦ (sourceYq ω.1, (T ω, sourceZq ω.1))) (protocolMeasure w Q P) = 0 := by
  have hW := (measurable_fst_sourceYq P).prodMk (hT.prodMk (measurable_fst_sourceZq P))
  rw [condMutualInfoRVReal_eq_zero_iff hVB_meas.aemeasurable hUA_meas.aemeasurable
    hW.aemeasurable]
  rintro v u ⟨y, f, z⟩
  let Wset : Set (ProtocolSpace P) :=
    (fun ω : ProtocolSpace P ↦ (sourceYq ω.1, (T ω, sourceZq ω.1))) ⁻¹' {(y, (f, z))}
  have hev (PB : V → Prop) (PA : U → Prop) :
      {ω : ProtocolSpace P | PB (VB ω) ∧ PA (UA ω) ∧ ω ∈ Wset} =
        {ω | sourceYq ω.1 = y ∧ sourceZq ω.1 = z ∧
          ω.2.1 ∈ (CA (sourceXq ω.1) f ∩
            (fun rA ↦ gA (sourceXq ω.1) rA f) ⁻¹' {u' | PA u'}) ∧
          ω.2.2 ∈ (CB y f ∩ (fun rB ↦ gB y rB f) ⁻¹' {v' | PB v'})} := by
    ext ω
    simp only [Wset, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
      Prod.mk.injEq, Set.mem_inter_iff]
    refine ⟨fun ⟨hpB, hpA, hy, hf, hz⟩ ↦ ?_, fun ⟨hy, hz, ⟨ha, hpA⟩, ⟨hb, hpB⟩⟩ ↦ ?_⟩
    · obtain ⟨ha, hb⟩ := (hrect ω f).mp hf
      rw [hVB ω, hy, hf] at hpB; rw [hUA ω, hf] at hpA
      exact ⟨hy, hz, ⟨ha, hpA⟩, ⟨hy ▸ hb, hpB⟩⟩
    · have hf : T ω = f := (hrect ω f).mpr ⟨ha, hy.symm ▸ hb⟩
      have hpB' : PB (VB ω) := by rw [hVB ω, hy, hf]; exact hpB
      have hpA' : PA (UA ω) := by rw [hUA ω, hf]; exact hpA
      exact ⟨hpB', hpA', hy, hf, hz⟩
  have hmA (PA : U → Prop) (x : Fin n → Bool) :
      MeasurableSet (CA x f ∩ (fun rA ↦ gA x rA f) ⁻¹' {u' | PA u'}) :=
    (hCA x f).inter (hgA x f MeasurableSet.of_discrete)
  have hmB (PB : V → Prop) : MeasurableSet (CB y f ∩ (fun rB ↦ gB y rB f) ⁻¹' {v' | PB v'}) :=
    (hCB y f).inter (hgB y f MeasurableSet.of_discrete)
  have e1 : VB ⁻¹' {v} ∩ (UA ⁻¹' {u} ∩ Wset) = {ω | (VB ω = v) ∧ (UA ω = u) ∧ ω ∈ Wset} := rfl
  have e2 : Wset = {ω | True ∧ True ∧ ω ∈ Wset} := by ext ω; simp
  have e3 : VB ⁻¹' {v} ∩ Wset = {ω | (VB ω = v) ∧ True ∧ ω ∈ Wset} := by ext ω; simp
  have e4 : UA ⁻¹' {u} ∩ Wset = {ω | True ∧ (UA ω = u) ∧ ω ∈ Wset} := by ext ω; simp
  change (protocolMeasure w Q P).real (VB ⁻¹' {v} ∩ (UA ⁻¹' {u} ∩ Wset)) *
      (protocolMeasure w Q P).real Wset =
    (protocolMeasure w Q P).real (VB ⁻¹' {v} ∩ Wset) *
      (protocolMeasure w Q P).real (UA ⁻¹' {u} ∩ Wset)
  rw [e1, e3, e4]
  conv_lhs => arg 2; rw [e2]
  rw [hev (· = v) (· = u), hev (fun _ ↦ True) (fun _ ↦ True),
    hev (· = v) (fun _ ↦ True), hev (fun _ ↦ True) (· = u),
    measureReal_bob_fiber P w Q y z (hmA _) (hmB _),
    measureReal_bob_fiber P w Q y z (hmA _) (hmB _),
    measureReal_bob_fiber P w Q y z (hmA _) (hmB _),
    measureReal_bob_fiber P w Q y z (hmA _) (hmB _)]
  ring

private lemma measurable_of_discrete_pair {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Countable α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [DiscreteMeasurableSpace γ]
    (f : α → β → γ) (hf : ∀ a, Measurable (f a))
    {u : Ω → α} (hu : Measurable u) {v : Ω → β} (hv : Measurable v) :
    Measurable (fun ω ↦ f (u ω) (v ω)) := by
  intro s _
  have hpre : (fun ω ↦ f (u ω) (v ω)) ⁻¹' s = ⋃ a : α, (u ⁻¹' {a}) ∩ (v ⁻¹' (f a ⁻¹' s)) := by
    ext ω; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun a ↦
    (hu (measurableSet_singleton a)).inter (hv ((hf a) MeasurableSet.of_discrete))

private def snocCondEquiv {m n : ℕ} {M : Type*} :
    ((Fin m → M) × (Fin n → Bool)) × M ≃ (Fin (m + 1) → M) × (Fin n → Bool) where
  toFun p := (Fin.snoc (α := fun _ ↦ M) p.1.1 p.2, p.1.2)
  invFun q := ((Fin.init q.1, q.2), q.1 (Fin.last m))
  left_inv p := by rcases p with ⟨⟨_, _⟩, _⟩; simp only [Fin.init_snoc, Fin.snoc_last]
  right_inv q := by rcases q with ⟨_, _⟩; simp only [Fin.snoc_init_self]

@[simp]
private lemma snocCondEquiv_apply {m n : ℕ} {M : Type*}
    (f : Fin m → M) (z : Fin n → Bool) (msg : M) :
    snocCondEquiv ((f, z), msg) = (Fin.snoc (α := fun _ ↦ M) f msg, z) :=
  rfl

private lemma condMutualInfoRVReal_transcriptRound_le {n ℓ : ℕ} (P : SKProtocol n ℓ) (w Q : ℝ) :
    ∀ (k : ℕ) (hk : k ≤ ℓ),
      condMutualInfoRVReal (fun ω : ProtocolSpace P ↦ sourceXq ω.1) (fun ω ↦ sourceYq ω.1)
          (fun ω ↦ (P.transcriptRoundRV k hk ω, sourceZq ω.1)) (protocolMeasure w Q P) ≤
        condMutualInfoRVReal (fun ω : ProtocolSpace P ↦ sourceXq ω.1) (fun ω ↦ sourceYq ω.1)
          (fun ω ↦ (P.transcriptRoundRV 0 (Nat.zero_le ℓ) ω, sourceZq ω.1))
          (protocolMeasure w Q P)
  | 0, _ => le_rfl
  | k + 1, hk => by
    set μ := protocolMeasure w Q P
    have hk_le : k ≤ ℓ := Nat.le_of_succ_le hk
    have hX := measurable_fst_sourceXq P
    have hY := measurable_fst_sourceYq P
    have hZ := measurable_fst_sourceZq P
    have hTk := P.measurable_transcriptRoundRV k hk_le
    have hThalf := P.measurable_transcriptHalfRV k hk
    let mA : ProtocolSpace P → P.Msg :=
      fun ω ↦ P.aliceSend ⟨k, hk⟩ (sourceXq ω.1) ω.2.1 (P.transcriptRoundRV k hk_le ω)
    have hmA : Measurable mA :=
      measurable_of_discrete_pair
        (fun p : (Fin n → Bool) × (Fin (2 * k) → P.Msg) ↦ fun rA ↦ P.aliceSend ⟨k, hk⟩ p.1 rA p.2)
        (fun p ↦ P.aliceSend_measurable ⟨k, hk⟩ p.1 p.2) (hX.prodMk hTk)
        (measurable_fst.comp measurable_snd)
    have hzeroA : condMutualInfoRVReal mA (fun ω ↦ sourceYq ω.1)
        (fun ω ↦ (sourceXq ω.1, (P.transcriptRoundRV k hk_le ω, sourceZq ω.1))) μ = 0 :=
      condMutualInfoRVReal_alice_zero P w Q hTk
        (fun x f ↦ measurableSet_aliceConsistent P k hk_le x f)
        (fun y f ↦ measurableSet_bobConsistent P k hk_le y f)
        (fun ω f ↦ by
          rw [P.transcriptRoundRV_apply]; exact transcriptRound_eq_iff P k hk_le _ _ _ _ f)
        (fun x rA f ↦ P.aliceSend ⟨k, hk⟩ x rA f) (fun x f ↦ P.aliceSend_measurable ⟨k, hk⟩ x f)
        (fun y _ _ ↦ y) (fun _ _ ↦ measurable_const) hmA (fun _ ↦ rfl) hY (fun _ ↦ rfl)
    have hstepA : condMutualInfoRVReal (fun ω : ProtocolSpace P ↦ sourceXq ω.1)
          (fun ω ↦ sourceYq ω.1) (fun ω ↦ (P.transcriptHalfRV k hk ω, sourceZq ω.1)) μ ≤
        condMutualInfoRVReal (fun ω : ProtocolSpace P ↦ sourceXq ω.1)
          (fun ω ↦ sourceYq ω.1) (fun ω ↦ (P.transcriptRoundRV k hk_le ω, sourceZq ω.1)) μ := by
      have heqHalf : (fun ω : ProtocolSpace P ↦ (P.transcriptHalfRV k hk ω, sourceZq ω.1)) =
          fun ω ↦ snocCondEquiv ((P.transcriptRoundRV k hk_le ω, sourceZq ω.1), mA ω) := by
        funext ω
        simp only [snocCondEquiv_apply, mA, P.transcriptHalfRV_apply, P.transcriptHalf_eq_snoc,
          P.transcriptRoundRV_apply]
      rw [heqHalf, condMutualInfoRVReal_cond_equiv snocCondEquiv hX.aemeasurable hY.aemeasurable
        ((hTk.prodMk hZ).prodMk hmA).aemeasurable]
      exact condMutualInfoRVReal_add_cond_le hX.aemeasurable hY.aemeasurable
        (hTk.prodMk hZ).aemeasurable hmA.aemeasurable hzeroA
    let mB : ProtocolSpace P → P.Msg :=
      fun ω ↦ P.bobSend ⟨k, hk⟩ (sourceYq ω.1) ω.2.2 (P.transcriptHalfRV k hk ω)
    have hmB : Measurable mB :=
      measurable_of_discrete_pair
        (fun p : (Fin n → Bool) × (Fin (2 * k + 1) → P.Msg) ↦
          fun rB ↦ P.bobSend ⟨k, hk⟩ p.1 rB p.2)
        (fun p ↦ P.bobSend_measurable ⟨k, hk⟩ p.1 p.2) (hY.prodMk hThalf)
        (measurable_snd.comp measurable_snd)
    have hzeroB : condMutualInfoRVReal mB (fun ω ↦ sourceXq ω.1)
        (fun ω ↦ (sourceYq ω.1, (P.transcriptHalfRV k hk ω, sourceZq ω.1))) μ = 0 :=
      condMutualInfoRVReal_bob_zero P w Q hThalf
        (fun x fH ↦ (measurableSet_aliceConsistent P k hk_le x (Fin.init fH)).inter
          (P.aliceSend_measurable ⟨k, hk⟩ x (Fin.init fH)
            (measurableSet_singleton (fH (Fin.last (2 * k))))))
        (fun y fH ↦ measurableSet_bobConsistent P k hk_le y (Fin.init fH))
        (fun ω fH ↦ by
          rw [P.transcriptHalfRV_apply]; exact transcriptHalf_eq_iff P k hk _ _ _ _ fH)
        (fun x _ _ ↦ x) (fun _ _ ↦ measurable_const)
        (fun y rB fH ↦ P.bobSend ⟨k, hk⟩ y rB fH) (fun y fH ↦ P.bobSend_measurable ⟨k, hk⟩ y fH)
        hX (fun _ ↦ rfl) hmB (fun _ ↦ rfl)
    have hstepB : condMutualInfoRVReal (fun ω : ProtocolSpace P ↦ sourceXq ω.1)
          (fun ω ↦ sourceYq ω.1) (fun ω ↦ (P.transcriptRoundRV (k + 1) hk ω, sourceZq ω.1)) μ ≤
        condMutualInfoRVReal (fun ω : ProtocolSpace P ↦ sourceXq ω.1)
          (fun ω ↦ sourceYq ω.1) (fun ω ↦ (P.transcriptHalfRV k hk ω, sourceZq ω.1)) μ := by
      have hTs := P.measurable_transcriptRoundRV (k + 1) hk
      rw [condMutualInfoRVReal_comm_discrete hX.aemeasurable hY.aemeasurable
          (hTs.prodMk hZ).aemeasurable,
        condMutualInfoRVReal_comm_discrete hX.aemeasurable hY.aemeasurable
          (hThalf.prodMk hZ).aemeasurable]
      have heqSucc :
          (fun ω : ProtocolSpace P ↦ (P.transcriptRoundRV (k + 1) hk ω, sourceZq ω.1)) =
            fun ω ↦ snocCondEquiv ((P.transcriptHalfRV k hk ω, sourceZq ω.1), mB ω) := by
        funext ω
        simp only [snocCondEquiv_apply, mB, P.transcriptRoundRV_apply,
          P.transcriptRound_succ_eq_snoc, P.transcriptHalfRV_apply]
      rw [heqSucc, condMutualInfoRVReal_cond_equiv snocCondEquiv hY.aemeasurable hX.aemeasurable
        ((hThalf.prodMk hZ).prodMk hmB).aemeasurable]
      exact condMutualInfoRVReal_add_cond_le hY.aemeasurable hX.aemeasurable
        (hThalf.prodMk hZ).aemeasurable hmB.aemeasurable hzeroB
    exact hstepB.trans (hstepA.trans (condMutualInfoRVReal_transcriptRound_le P w Q k hk_le))

private lemma condMutualInfoRVReal_transcriptZero_eq {n ℓ : ℕ} (P : SKProtocol n ℓ) (w Q : ℝ) :
    condMutualInfoRVReal (fun ω : ProtocolSpace P ↦ sourceXq ω.1) (fun ω ↦ sourceYq ω.1)
        (fun ω ↦ (P.transcriptRoundRV 0 (Nat.zero_le ℓ) ω, sourceZq ω.1))
        (protocolMeasure w Q P) =
      condMutualInfoRVReal (sourceXq (n := n)) (sourceYq (n := n)) (sourceZq (n := n))
        (satelliteBlockMeasure n w Q) := by
  let e0 : (Fin n → Bool) ≃ (Fin 0 → P.Msg) × (Fin n → Bool) :=
    ⟨fun z ↦ (fun j ↦ j.elim0, z), fun p ↦ p.2, fun _ ↦ rfl,
      fun ⟨_, _⟩ ↦ Prod.ext (funext fun j ↦ j.elim0) rfl⟩
  have hX := measurable_fst_sourceXq P
  have hY := measurable_fst_sourceYq P
  have hZ := measurable_fst_sourceZq P
  have heq0 :
      (fun ω : ProtocolSpace P ↦ (P.transcriptRoundRV 0 (Nat.zero_le ℓ) ω, sourceZq ω.1)) =
        fun ω ↦ e0 (sourceZq ω.1) := by
    funext ω; rw [P.transcriptRoundRV_apply, P.transcriptRound_zero]; rfl
  rw [heq0, condMutualInfoRVReal_cond_equiv e0 hX.aemeasurable hY.aemeasurable hZ.aemeasurable,
    condMutualInfoRVReal_eq_joint hX.aemeasurable hY.aemeasurable hZ.aemeasurable,
    condMutualInfoRVReal_eq_joint measurable_sourceXq.aemeasurable
      measurable_sourceYq.aemeasurable measurable_sourceZq.aemeasurable]
  have hfst_ent {α : Type} [Fintype α] [MeasurableSpace α] (g : (Fin n → Bool × ℝ × ℝ × ℝ) → α)
      (hg : Measurable g) :
      shannonEntropyRVReal (fun ω : ProtocolSpace P ↦ g ω.1) (protocolMeasure w Q P) =
        shannonEntropyRVReal g (satelliteBlockMeasure n w Q) := by
    rw [protocolMeasure_def, shannonEntropyRVReal_def, shannonEntropyRVReal_def,
      show (fun ω : ProtocolSpace P ↦ g ω.1) = g ∘ Prod.fst from rfl,
      ← Measure.map_map hg measurable_fst,
      show ((satelliteBlockMeasure n w Q).prod (P.μA.prod P.μB)).map Prod.fst =
        satelliteBlockMeasure n w Q from Measure.fst_prod]
  have h1 := hfst_ent (fun s ↦ (sourceXq s, sourceZq s))
    (measurable_sourceXq.prodMk measurable_sourceZq)
  have h2 := hfst_ent (fun s ↦ (sourceYq s, sourceZq s))
    (measurable_sourceYq.prodMk measurable_sourceZq)
  have h3 := hfst_ent (fun s ↦ ((sourceXq s, sourceYq s), sourceZq s))
    ((measurable_sourceXq.prodMk measurable_sourceYq).prodMk measurable_sourceZq)
  have h4 := hfst_ent sourceZq measurable_sourceZq
  linarith

/-- **Multi-round interactive Markov bound in nats**: for any `ℓ`-round SK agreement protocol `P`,
`I(K_A; K_B | F^{2ℓ}, Z_q^n) ≤ n · I(X_q; Y_q | Z_q)`. -/
theorem SKProtocol.condMutualInfoRVReal_outputKey_le {n ℓ : ℕ} (P : SKProtocol n ℓ) (w Q : ℝ) :
    condMutualInfoRVReal P.outputKeyA P.outputKeyB (fun ω ↦ (P.transcript ω, sourceZq ω.1))
        (protocolMeasure w Q P) ≤
      (n : ℝ) * condMutualInfoRVReal singleXq singleYq singleZq (satelliteSingleMeasure w Q) := by
  set μ := protocolMeasure w Q P
  have hX := measurable_fst_sourceXq P
  have hY := measurable_fst_sourceYq P
  have hW := P.measurable_transcript.prodMk (measurable_fst_sourceZq P)
  have hKA := P.measurable_outputKeyA
  have hKB := P.measurable_outputKeyB
  have hzeroKA : condMutualInfoRVReal P.outputKeyA P.outputKeyB
      (fun ω ↦ (sourceXq ω.1, (P.transcript ω, sourceZq ω.1))) μ = 0 :=
    condMutualInfoRVReal_alice_zero P w Q P.measurable_transcript
      (fun x f ↦ measurableSet_aliceConsistent P ℓ le_rfl x f)
      (fun y f ↦ measurableSet_bobConsistent P ℓ le_rfl y f)
      (fun ω f ↦ by
        rw [P.transcript_eq_transcriptRoundRV, P.transcriptRoundRV_apply]
        exact transcriptRound_eq_iff P ℓ le_rfl _ _ _ _ f)
      P.keyA (fun x f ↦ P.keyA_measurable x f) P.keyB (fun y f ↦ P.keyB_measurable y f)
      hKA P.outputKeyA_apply hKB P.outputKeyB_apply
  have hle1 : condMutualInfoRVReal P.outputKeyA P.outputKeyB
        (fun ω ↦ (P.transcript ω, sourceZq ω.1)) μ ≤
      condMutualInfoRVReal (fun ω ↦ sourceXq ω.1) P.outputKeyB
        (fun ω ↦ (P.transcript ω, sourceZq ω.1)) μ :=
    condMutualInfoRVReal_le_of_markov hX.aemeasurable hKB.aemeasurable hW.aemeasurable
      hKA.aemeasurable hzeroKA
  have hzeroKB : condMutualInfoRVReal P.outputKeyB (fun ω ↦ sourceXq ω.1)
      (fun ω ↦ (sourceYq ω.1, (P.transcript ω, sourceZq ω.1))) μ = 0 :=
    condMutualInfoRVReal_bob_zero P w Q P.measurable_transcript
      (fun x f ↦ measurableSet_aliceConsistent P ℓ le_rfl x f)
      (fun y f ↦ measurableSet_bobConsistent P ℓ le_rfl y f)
      (fun ω f ↦ by
        rw [P.transcript_eq_transcriptRoundRV, P.transcriptRoundRV_apply]
        exact transcriptRound_eq_iff P ℓ le_rfl _ _ _ _ f)
      (fun x _ _ ↦ x) (fun _ _ ↦ measurable_const) P.keyB (fun y f ↦ P.keyB_measurable y f)
      hX (fun _ ↦ rfl) hKB P.outputKeyB_apply
  have hle2 : condMutualInfoRVReal (fun ω ↦ sourceXq ω.1) P.outputKeyB
        (fun ω ↦ (P.transcript ω, sourceZq ω.1)) μ ≤
      condMutualInfoRVReal (fun ω ↦ sourceXq ω.1) (fun ω ↦ sourceYq ω.1)
        (fun ω ↦ (P.transcript ω, sourceZq ω.1)) μ := by
    rw [condMutualInfoRVReal_comm_discrete hX.aemeasurable hKB.aemeasurable hW.aemeasurable,
      condMutualInfoRVReal_comm_discrete hX.aemeasurable hY.aemeasurable hW.aemeasurable]
    exact condMutualInfoRVReal_le_of_markov hY.aemeasurable hX.aemeasurable hW.aemeasurable
      hKB.aemeasurable hzeroKB
  have hle3 : condMutualInfoRVReal (fun ω ↦ sourceXq ω.1) (fun ω ↦ sourceYq ω.1)
        (fun ω ↦ (P.transcript ω, sourceZq ω.1)) μ ≤
      (n : ℝ) * condMutualInfoRVReal singleXq singleYq singleZq (satelliteSingleMeasure w Q) := by
    rw [P.transcript_eq_transcriptRoundRV, ← condMutualInfoRVReal_source_eq_mul n w Q,
      ← condMutualInfoRVReal_transcriptZero_eq P w Q]
    exact condMutualInfoRVReal_transcriptRound_le P w Q ℓ le_rfl
  exact hle1.trans (hle2.trans hle3)

/-- **Multi-round interactive Markov bound in bits**: for any `ℓ`-round SK agreement protocol `P`,
`I(K_A; K_B | F^{2ℓ}, Z_q^n) ≤ n · I(X_q; Y_q | Z_q)` in bits. -/
theorem SKProtocol.condMutualInfoBits_outputKey_le {n ℓ : ℕ} (P : SKProtocol n ℓ) (w Q : ℝ) :
    condMutualInfoBits P.outputKeyA P.outputKeyB (fun ω ↦ (P.transcript ω, sourceZq ω.1))
        (protocolMeasure w Q P) ≤
      (n : ℝ) * condMutualInfoBits singleXq singleYq singleZq (satelliteSingleMeasure w Q) := by
  rw [condMutualInfoBits_def, condMutualInfoBits_def, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (P.condMutualInfoRVReal_outputKey_le w Q)
    (Real.log_nonneg (by norm_num))

end

end Papers.arxiv_2105_01350
