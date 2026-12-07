module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debarnab Mitra, Lev Tauz, Lara Dolecek,
   "Overcoming Data Availability Attacks in Blockchain Systems: Short Code-Length LDPC Code
   Design for Coded Merkle Tree", arXiv:2108.13332 (v3), https://arxiv.org/abs/2108.13332, DOI:
   https://doi.org/10.1109/TCOMM.2022.3194138. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_13332.CMT
public import Papers.arxiv_2108_13332.WeakAdversary
public import TauCeti.InformationTheory.Coding.Systematic.Basic

import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# CMT Column Alignment and Systematic Generator Matrices

Formalization of Section III-A (Algorithm 2 and Remark 3) of Mitra–Tauz–Dolecek
(`arXiv:2108.13332v3`) under standard Lean axioms:
1. **Column alignment trace**: `alignProbeStep`, `alignProbeList`, `alignOuterCounterPrefix`,
   `alignOuterCounterTrace`, proving `alignOuterCounter_reaches_layerLen_top` at the top layer
   and `alignOuterCounter_outOfBounds_of_three_le_layers` for $l \ge 3$ when the counter is not
   reset per layer.
2. **Per-layer alignment permutation**: `alignLayerPos`, `alignLayerPerm`, and the exact prefix
   correspondence `alignLayerPerm_prefix_correspondence` and
   `alignLayerPerm_greedyOrderPerm_prefix`.
3. **Systematic generator existence**: `systematic_generator_exists_of_parityCheck` and
   `alignedLayer_systematic_generator_exists` (Remark 3).

## Main declarations

- `Papers.arxiv_2108_13332.alignOuterCounterTrace`,
  `alignOuterCounter_reaches_layerLen_top`, `alignOuterCounter_outOfBounds_of_three_le_layers`,
  `cmtFig2_alignOuterCounter_outOfBounds`.
- `Papers.arxiv_2108_13332.alignLayerPos`, `alignLayerPerm`,
  `alignLayerPerm_prefix_correspondence`, `alignLayerPerm_greedyOrderPerm_prefix`.
- `Papers.arxiv_2108_13332.systematic_generator_exists_of_parityCheck`,
  `alignedLayer_systematic_generator_exists`.

## Source correspondence

- `ms.tex`:
  - Section III-A, Algorithm 2:
    `alignOuterCounterTrace`, `alignLayerPerm`, `alignLayerPerm_prefix_correspondence`,
    `alignLayerPerm_greedyOrderPerm_prefix`.
  - Section III-A, Remark 3:
    `systematic_generator_exists_of_parityCheck`, `alignedLayer_systematic_generator_exists`.

See `Papers/arxiv_2108_13332/README.md#formalization-notes` for details on Algorithm 2
per-layer counter reset and Remark 3 systematicity conventions.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2108_13332

open InformationTheory

/-! ### 4. CMT Column Alignment and Systematic Generators -/

section Alignment

/-- Single-probe step of the CMT column alignment loop. -/
def alignProbeStep (P : CMTLayout) (j : Fin P.layers)
    (state : (Fin (P.layerLen j) → Option ℕ) × ℕ) (x : Fin (P.layerLen j)) :
    (Fin (P.layerLen j) → Option ℕ) × ℕ :=
  match state.1 x with
  | none => (Function.update state.1 x (some state.2), state.2 + 1)
  | some _ => state

/-- Sequence of Merkle-proof probes `(merkleDataPos j i, merkleParityPos j i)` for `0 ≤ i < k`. -/
def alignProbeList (P : CMTLayout) (j : Fin P.layers) (k : ℕ) : List (Fin (P.layerLen j)) :=
  ((List.finRange P.nBase).take k).flatMap fun i ↦ [P.merkleDataPos j i, P.merkleParityPos j i]

/-- Prefix trace of the column-alignment probe loop on layer `j` after `m` probes starting from
`initCounter`. -/
def alignOuterCounterPrefix (P : CMTLayout) (j : Fin P.layers) (initCounter m : ℕ) :
    (Fin (P.layerLen j) → Option ℕ) × ℕ :=
  ((alignProbeList P j P.nBase).take m).foldl (alignProbeStep P j) (fun _ ↦ none, initCounter)

/-- Full outer-counter trace of the column-alignment probe loop on layer `j` starting from
`initCounter`. -/
def alignOuterCounterTrace (P : CMTLayout) (j : Fin P.layers) (initCounter : ℕ) :
    (Fin (P.layerLen j) → Option ℕ) × ℕ :=
  (alignProbeList P j P.nBase).foldl (alignProbeStep P j) (fun _ ↦ none, initCounter)

private lemma list_take_succ_eq {α : Type*} :
    ∀ (l : List α) (m : ℕ) (hm : m < l.length), l.take (m + 1) = l.take m ++ [l[m]]
  | [], _, hm => by simp at hm
  | _ :: _, 0, _ => rfl
  | a :: l, m + 1, hm => by
    simp only [List.take_succ_cons, List.cons_append, List.getElem_cons_succ]
    congr 1; exact list_take_succ_eq l m (Nat.lt_of_succ_lt_succ hm)

private lemma alignProbeList_toFinset (P : CMTLayout) (j : Fin P.layers) {k : ℕ}
    (hk : k ≤ P.nBase) : (alignProbeList P j k).toFinset =
      P.merkleLayerImage j (Finset.univ.filter fun i : Fin P.nBase ↦ i.1 < k) := by
  ext x; simp only [alignProbeList, List.mem_toFinset, List.mem_flatMap, List.mem_take_iff_getElem,
    List.length_finRange, List.getElem_finRange, List.mem_cons, List.not_mem_nil, or_false,
    CMTLayout.mem_merkleLayerImage, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, hx⟩ ↦ ⟨⟨t, lt_of_lt_of_le ht (min_le_right k P.nBase)⟩,
      lt_of_lt_of_le ht (min_le_left k P.nBase), hx⟩,
    fun ⟨i, hi, hx⟩ ↦ ⟨i, ⟨i.1, lt_min hi (lt_of_lt_of_le hi hk), by ext; rfl⟩, hx⟩⟩

private lemma alignProbeList_nBase_toFinset (P : CMTLayout) (j : Fin P.layers) :
    (alignProbeList P j P.nBase).toFinset = Finset.univ := by
  rw [alignProbeList_toFinset P j le_rfl]
  have hfilt : (Finset.univ.filter fun i : Fin P.nBase ↦ i.1 < P.nBase) = Finset.univ := by
    ext i; simp
  rw [hfilt]; ext x
  simp only [CMTLayout.mem_merkleLayerImage, Finset.mem_univ, true_and, iff_true]
  have hlen_le : P.layerLen j ≤ P.nBase := by
    rw [P.nBase_eq_baseFactor_mul_layerLen j]
    exact Nat.le_mul_of_pos_left _ (P.baseFactor_pos j)
  by_cases hlt : x.1 < P.dataLen j
  · exact ⟨⟨x.1, lt_of_lt_of_le x.2 hlen_le⟩,
      Or.inl (Fin.ext (by simp [Nat.mod_eq_of_lt hlt]))⟩
  · have hr_lt : x.1 - P.dataLen j < P.parityLen j := by
      have hsum := P.dataLen_add_parityLen j; have hx := x.2; omega
    have hr_base : x.1 - P.dataLen j < P.nBase := by
      have hp := P.parityLen_lt_layerLen j; omega
    refine ⟨⟨x.1 - P.dataLen j, hr_base⟩, Or.inr (Fin.ext ?_)⟩
    simp only [CMTLayout.coe_merkleParityPos, Nat.mod_eq_of_lt hr_lt]; omega

private structure ProbeInv (N initCounter : ℕ) (m : Fin N → Option ℕ) (c : ℕ) : Prop where
  le_c : initCounter ≤ c
  bounds : ∀ x c', m x = some c' → initCounter ≤ c' ∧ c' < c
  card_eq : (Finset.univ.filter fun x ↦ (m x).isSome).card = c - initCounter
  surj : ∀ c', initCounter ≤ c' → c' < c → ∃ x, m x = some c'
  inj : ∀ x y c', m x = some c' → m y = some c' → x = y

private lemma probeInv_init (N c : ℕ) : ProbeInv N c (fun _ ↦ none) c :=
  { le_c := le_rfl, bounds := fun _ _ h ↦ (by cases h), card_eq := by simp
    surj := fun _ hc1 hc2 ↦ (by omega), inj := fun _ _ _ h _ ↦ (by cases h) }

private lemma alignProbeStep_preserves (P : CMTLayout) (j : Fin P.layers) (initCounter : ℕ)
    (state : (Fin (P.layerLen j) → Option ℕ) × ℕ)
    (hinv : ProbeInv (P.layerLen j) initCounter state.1 state.2) (x : Fin (P.layerLen j)) :
    ProbeInv (P.layerLen j) initCounter
      (alignProbeStep P j state x).1 (alignProbeStep P j state x).2 ∧
      (∀ z, ((alignProbeStep P j state x).1 z).isSome ↔ (state.1 z).isSome ∨ z = x) ∧
      (∀ z, (state.1 z).isSome → (alignProbeStep P j state x).1 z = state.1 z) ∧
      (alignProbeStep P j state x).2 ≤ state.2 + 1 := by
  cases hmx : state.1 x with
  | some _ =>
    rw [show alignProbeStep P j state x = state by simp [alignProbeStep, hmx]]
    exact ⟨hinv, fun z ↦ ⟨Or.inl, fun h ↦ h.elim id fun hzx ↦ by rw [hzx, hmx]; rfl⟩,
      fun _ _ ↦ rfl, Nat.le_succ _⟩
  | none =>
    rw [show alignProbeStep P j state x =
      (Function.update state.1 x (some state.2), state.2 + 1) by simp [alignProbeStep, hmx]]
    refine ⟨⟨Nat.le_succ_of_le hinv.le_c, ?_, ?_, ?_, ?_⟩, ?_, ?_, le_rfl⟩
    · intro y c' hy; dsimp only at hy
      by_cases hyx : y = x
      · subst hyx; simp only [Function.update_self, Option.some.injEq] at hy; subst hy
        exact ⟨hinv.le_c, Nat.lt_succ_self _⟩
      · rw [Function.update_of_ne hyx] at hy
        exact ⟨(hinv.bounds y c' hy).1, Nat.lt_succ_of_lt (hinv.bounds y c' hy).2⟩
    · have hfilt : (Finset.univ.filter fun z ↦
          (Function.update state.1 x (some state.2) z).isSome) =
          insert x (Finset.univ.filter fun z ↦ (state.1 z).isSome) := by
        ext z; by_cases hzx : z = x <;> simp [hzx]
      have hx_not : x ∉ Finset.univ.filter (fun z ↦ (state.1 z).isSome) := by simp [hmx]
      rw [hfilt, Finset.card_insert_of_notMem hx_not, hinv.card_eq]; have hle := hinv.le_c; omega
    · intro c' hc1 hc2
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hc2) with hlt | rfl
      · obtain ⟨y, hy⟩ := hinv.surj c' hc1 hlt
        exact ⟨y, by dsimp only; rw [Function.update_of_ne
          (fun heq ↦ by rw [heq, hmx] at hy; cases hy), hy]⟩
      · exact ⟨x, by simp⟩
    · intro y z c' hy hz; dsimp only at hy hz
      by_cases hyx : y = x <;> by_cases hzx : z = x
      · rw [hyx, hzx]
      · subst hyx; simp only [Function.update_self, Option.some.injEq] at hy
        rw [Function.update_of_ne hzx] at hz; have hlt := (hinv.bounds z c' hz).2; omega
      · subst hzx; simp only [Function.update_self, Option.some.injEq] at hz
        rw [Function.update_of_ne hyx] at hy; have hlt := (hinv.bounds y c' hy).2; omega
      · rw [Function.update_of_ne hyx] at hy; rw [Function.update_of_ne hzx] at hz
        exact hinv.inj y z c' hy hz
    · intro z; by_cases hzx : z = x <;> simp [hzx]
    · intro z hz; exact Function.update_of_ne (fun heq ↦ by rw [heq, hmx] at hz; simp at hz) _ _

private lemma foldl_alignProbeStep_inv (P : CMTLayout) (j : Fin P.layers) (initCounter : ℕ)
    (l : List (Fin (P.layerLen j))) (state : (Fin (P.layerLen j) → Option ℕ) × ℕ)
    (hinv : ProbeInv (P.layerLen j) initCounter state.1 state.2) :
    let res := l.foldl (alignProbeStep P j) state
    ProbeInv (P.layerLen j) initCounter res.1 res.2 ∧
      (∀ z, (res.1 z).isSome ↔ (state.1 z).isSome ∨ z ∈ l) ∧
      (∀ z, (state.1 z).isSome → res.1 z = state.1 z) := by
  induction l generalizing state with
  | nil => simp [hinv]
  | cons x xs ih =>
    have h1 := alignProbeStep_preserves P j initCounter state hinv x
    have h2 := ih (alignProbeStep P j state x) h1.1
    refine ⟨h2.1, fun z ↦ ?_, fun z hz ↦ ?_⟩
    · rw [List.foldl_cons, h2.2.1, h1.2.1, List.mem_cons]; tauto
    · rw [List.foldl_cons, h2.2.2 z ((h1.2.1 z).mpr (Or.inl hz)), h1.2.2.1 z hz]

private lemma alignOuterCounterTrace_dom_and_counter (P : CMTLayout) (j : Fin P.layers)
    (initCounter : ℕ) : let res := alignOuterCounterTrace P j initCounter
    ProbeInv (P.layerLen j) initCounter res.1 res.2 ∧
      (∀ x, (res.1 x).isSome) ∧ res.2 = initCounter + P.layerLen j := by
  have hres := foldl_alignProbeStep_inv P j initCounter (alignProbeList P j P.nBase)
    (fun _ ↦ none, initCounter) (probeInv_init (P.layerLen j) initCounter)
  have hsome : ∀ x, ((alignOuterCounterTrace P j initCounter).1 x).isSome := fun x ↦ by
    rw [alignOuterCounterTrace, hres.2.1 x]
    right; rw [← List.mem_toFinset, alignProbeList_nBase_toFinset]; exact Finset.mem_univ x
  have hdom : Finset.univ.filter
      (fun z ↦ ((alignOuterCounterTrace P j initCounter).1 z).isSome) = Finset.univ := by
    ext z; simp [hsome z]
  have hcard := hres.1.card_eq
  change (Finset.univ.filter fun z ↦ ((alignOuterCounterTrace P j initCounter).1 z).isSome).card =
    (alignOuterCounterTrace P j initCounter).2 - initCounter at hcard
  rw [hdom, Finset.card_univ, Fintype.card_fin] at hcard
  have hle : initCounter ≤ (alignOuterCounterTrace P j initCounter).2 := hres.1.le_c
  exact ⟨hres.1, hsome, by omega⟩

/-- On the top layer `P.topLayer`, running `alignOuterCounterTrace` from `0` increments the counter
by `P.layerLen P.topLayer`. -/
theorem alignOuterCounter_reaches_layerLen_top (P : CMTLayout) :
    (alignOuterCounterTrace P P.topLayer 0).2 = P.layerLen P.topLayer := by
  simpa using (alignOuterCounterTrace_dom_and_counter P P.topLayer 0).2.2

/-- Whenever `3 ≤ P.layers`, continuing the outer `counter` from `L₁` (`P.topLayer`) into `L₂`
(`⟨1, _⟩`) without resetting exceeds `P.layerLen ⟨1, _⟩` by `P.layerLen P.topLayer ≥ 2`, leaves
`P.layerLen P.topLayer ≥ 2` columns unassigned when `counter = P.layerLen ⟨1, _⟩`, and assigns
out-of-bounds indices `≥ P.layerLen ⟨1, _⟩` to `P.layerLen P.topLayer` columns. -/
theorem alignOuterCounter_outOfBounds_of_three_le_layers (P : CMTLayout) (h3 : 3 ≤ P.layers) :
    let j₁ : Fin P.layers := ⟨1, by omega⟩
    let c₁ := (alignOuterCounterTrace P P.topLayer 0).2
    let final := alignOuterCounterTrace P j₁ c₁
    P.layerLen j₁ < final.2 ∧ final.2 = P.layerLen P.topLayer + P.layerLen j₁ ∧
      (Finset.univ.filter fun x ↦ ∃ c, final.1 x = some c ∧ P.layerLen j₁ ≤ c).card =
        P.layerLen P.topLayer ∧ 2 ≤ P.layerLen P.topLayer ∧
      ∃ m ≤ (alignProbeList P j₁ P.nBase).length,
        let pref := alignOuterCounterPrefix P j₁ c₁ m
        pref.2 = P.layerLen j₁ ∧
          (Finset.univ.filter fun x ↦ (pref.1 x).isNone).card = P.layerLen P.topLayer := by
  intro j₁ c₁ final
  have hc₁ : c₁ = P.layerLen P.topLayer := alignOuterCounter_reaches_layerLen_top P
  have hdom := alignOuterCounterTrace_dom_and_counter P j₁ c₁
  have hfinal_c : final.2 = P.layerLen P.topLayer + P.layerLen j₁ := hc₁ ▸ hdom.2.2
  have htop_ge2 : 2 ≤ P.layerLen P.topLayer := P.two_le_layerLen P.topLayer
  have htop_le_j₁ : P.layerLen P.topLayer ≤ P.layerLen j₁ := by
    rw [P.layerLen_top, CMTLayout.layerLen_def]
    exact Nat.le_mul_of_pos_right _ (pow_pos P.step_pos _)
  have hoob_card : (Finset.univ.filter fun x ↦
      ∃ c, final.1 x = some c ∧ P.layerLen j₁ ≤ c).card = P.layerLen P.topLayer := by
    let T := (Finset.range final.2).filter (fun c ↦ P.layerLen j₁ ≤ c)
    have hcard_bij : (Finset.univ.filter fun x ↦
        ∃ c, final.1 x = some c ∧ P.layerLen j₁ ≤ c).card = T.card := by
      refine Finset.card_bij
        (fun x _ ↦ match final.1 x with | some c => c | none => 0) ?_ ?_ ?_
      · intro x hx; obtain ⟨c, hxc, hc⟩ := (Finset.mem_filter.mp hx).2
        simp only [hxc, T, Finset.mem_filter, Finset.mem_range]
        exact ⟨(hdom.1.bounds x c hxc).2, hc⟩
      · intro x hx y hy hxy
        obtain ⟨cx, hcx, _⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨cy, hcy, _⟩ := (Finset.mem_filter.mp hy).2
        simp only [hcx, hcy] at hxy; exact hdom.1.inj x y cx hcx (hxy ▸ hcy)
      · intro c hc; dsimp only [T] at hc; rw [Finset.mem_filter, Finset.mem_range] at hc
        obtain ⟨x, hx⟩ := hdom.1.surj c (hc₁.symm ▸ htop_le_j₁.trans hc.2) hc.1
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, c, hx, hc.2⟩,
          show (match final.1 x with | some c => c | none => 0) = c by rw [hx]⟩
    have hT : T = Finset.Ico (P.layerLen j₁) final.2 := by ext c; simp [T, Finset.mem_Ico, and_comm]
    rw [hcard_bij, hT, Nat.card_Ico, hfinal_c]; omega
  let L := alignProbeList P j₁ P.nBase
  have hivt : ∃ m ≤ L.length, (alignOuterCounterPrefix P j₁ c₁ m).2 = P.layerLen j₁ := by
    have hstep_le : ∀ m < L.length, (alignOuterCounterPrefix P j₁ c₁ (m + 1)).2 ≤
        (alignOuterCounterPrefix P j₁ c₁ m).2 + 1 := fun m hm ↦ by
      rw [alignOuterCounterPrefix, list_take_succ_eq L m hm, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      have hm_inv := foldl_alignProbeStep_inv P j₁ c₁ (L.take m) (fun _ ↦ none, c₁)
        (probeInv_init (P.layerLen j₁) c₁)
      exact (alignProbeStep_preserves P j₁ c₁ _ hm_inv.1 _).2.2.2
    have hmono : ∀ m, (alignOuterCounterPrefix P j₁ c₁ m).2 ≤ P.layerLen j₁ ∨
        ∃ k ≤ m, (alignOuterCounterPrefix P j₁ c₁ k).2 = P.layerLen j₁ := fun m ↦ by
      induction m with
      | zero => left; simp only [alignOuterCounterPrefix, List.take_zero, List.foldl_nil, hc₁]
                exact htop_le_j₁
      | succ m ih =>
        rcases ih with hm_le | ⟨k, hk, heq⟩
        · by_cases hm : m < L.length
          · have h1 := hstep_le m hm
            rcases Nat.lt_or_eq_of_le hm_le with hltm | heqm
            · by_cases h2 : (alignOuterCounterPrefix P j₁ c₁ (m + 1)).2 = P.layerLen j₁
              · right; exact ⟨m + 1, le_rfl, h2⟩
              · left; omega
            · right; exact ⟨m, Nat.le_succ m, heqm⟩
          · have htake : L.take (m + 1) = L.take m := by
              rw [List.take_of_length_le (Nat.le_of_not_lt hm), List.take_of_length_le (by omega)]
            left; dsimp only [L] at htake; rw [alignOuterCounterPrefix, htake]; exact hm_le
        · right; exact ⟨k, Nat.le_succ_of_le hk, heq⟩
    rcases hmono L.length with hle_end | ⟨m, hm, heq⟩
    · have hend : (alignOuterCounterPrefix P j₁ c₁ L.length).2 = final.2 := by
        simp [alignOuterCounterPrefix, final, alignOuterCounterTrace, L]
      omega
    · exact ⟨m, hm, heq⟩
  obtain ⟨m, hm, hm_eq⟩ := hivt
  have hpref_inv := foldl_alignProbeStep_inv P j₁ c₁ (L.take m) (fun _ ↦ none, c₁)
    (probeInv_init (P.layerLen j₁) c₁)
  have hnone : (Finset.univ.filter fun x ↦ ((alignOuterCounterPrefix P j₁ c₁ m).1 x).isNone).card =
      P.layerLen P.topLayer := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (P.layerLen j₁))))
      (fun x ↦ ((alignOuterCounterPrefix P j₁ c₁ m).1 x).isSome)
    have hcard_some :
        (Finset.univ.filter fun x ↦ ((alignOuterCounterPrefix P j₁ c₁ m).1 x).isSome).card =
          P.layerLen j₁ - P.layerLen P.topLayer := by
      have hc := hpref_inv.1.card_eq
      change (Finset.univ.filter fun x ↦
        ((alignOuterCounterPrefix P j₁ c₁ m).1 x).isSome).card =
        (alignOuterCounterPrefix P j₁ c₁ m).2 - c₁ at hc
      rw [hc, hm_eq, hc₁]
    have hfilt_none :
        (Finset.univ.filter fun x ↦ ¬ ((alignOuterCounterPrefix P j₁ c₁ m).1 x).isSome) =
          Finset.univ.filter fun x ↦ ((alignOuterCounterPrefix P j₁ c₁ m).1 x).isNone := by
      ext x; simp [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none]
    rw [Finset.card_univ, Fintype.card_fin, hfilt_none, hcard_some] at hsplit; omega
  exact ⟨by omega, hfinal_c, hoob_card, htop_ge2, m, hm, hm_eq, hnone⟩

private noncomputable def alignLayerPosFun (P : CMTLayout) (j : Fin P.layers)
    (x : Fin (P.layerLen j)) : Fin (P.layerLen j) :=
  let hdom := alignOuterCounterTrace_dom_and_counter P j 0
  let hs := hdom.2.1 x
  ⟨((alignOuterCounterTrace P j 0).1 x).get hs, by
    have hb := hdom.1.bounds x _ (Option.some_get hs).symm
    linarith [hb.2, hdom.2.2]⟩

/-- The canonical first-visit position permutation on layer `j` produced by the column-alignment
probe loop with per-layer counter reset (`initCounter = 0`). -/
noncomputable def alignLayerPos (P : CMTLayout) (j : Fin P.layers) :
    Equiv.Perm (Fin (P.layerLen j)) :=
  have hinj : Function.Injective (alignLayerPosFun P j) := fun x y hxy ↦ by
    have hx := Option.some_get ((alignOuterCounterTrace_dom_and_counter P j 0).2.1 x)
    have hy := Option.some_get ((alignOuterCounterTrace_dom_and_counter P j 0).2.1 y)
    have hval : ((alignOuterCounterTrace P j 0).1 x).get _ =
        ((alignOuterCounterTrace P j 0).1 y).get _ := congrArg Fin.val hxy
    exact (alignOuterCounterTrace_dom_and_counter P j 0).1.inj x y _ hx.symm (hval ▸ hy.symm)
  Equiv.ofBijective (alignLayerPosFun P j)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)

private lemma alignOuterCounterTrace_apply_alignLayerPos (P : CMTLayout) (j : Fin P.layers)
    (x : Fin (P.layerLen j)) :
    (alignOuterCounterTrace P j 0).1 x = some (alignLayerPos P j x).1 := by
  change (alignOuterCounterTrace P j 0).1 x = some (alignLayerPosFun P j x).1
  exact (Option.some_get _).symm

/-- Corrected per-layer-reset column alignment permutation for layer `j` of a CMT given ordered
variable-node permutation `Sord`. -/
noncomputable def alignLayerPerm (P : CMTLayout) (j : Fin P.layers)
    (Sord : Equiv.Perm (Fin (P.layerLen j))) : Equiv.Perm (Fin (P.layerLen j)) :=
  (alignLayerPos P j).trans Sord

/-- Definitional expansion of `alignLayerPerm`. -/
theorem alignLayerPerm_def (P : CMTLayout) (j : Fin P.layers)
    (Sord : Equiv.Perm (Fin (P.layerLen j))) :
    alignLayerPerm P j Sord = (alignLayerPos P j).trans Sord := by rfl

/-- Column alignment preserves the Tanner graph up to canonical graph isomorphism. -/
noncomputable def alignLayerPerm_tannerGraphIso {ρ F : Type*} [Zero F] (P : CMTLayout)
    (j : Fin P.layers) (H_j : Matrix ρ (Fin (P.layerLen j)) F)
    (Sord : Equiv.Perm (Fin (P.layerLen j))) :
    tannerGraph (H_j.submatrix id (alignLayerPerm P j Sord)) ≃g
      tannerGraph H_j := tannerGraphSubmatrixIso H_j (alignLayerPerm P j Sord)

/-- Column alignment preserves matrix rank over any field. -/
theorem alignLayerPerm_rank_eq {ρ F : Type*} [Field F] (P : CMTLayout) (j : Fin P.layers)
    (H_j : Matrix ρ (Fin (P.layerLen j)) F) (Sord : Equiv.Perm (Fin (P.layerLen j))) :
    (H_j.submatrix id (alignLayerPerm P j Sord)).rank = H_j.rank :=
  Matrix.rank_submatrix H_j (Equiv.refl ρ) (alignLayerPerm P j Sord)

/-- Column alignment preserves minimum stopping-set weight. -/
theorem alignLayerPerm_minStoppingSetWeight_eq {ρ F : Type*} [Zero F] [DecidableEq F]
    (P : CMTLayout) (j : Fin P.layers) (H_j : Matrix ρ (Fin (P.layerLen j)) F)
    (Sord : Equiv.Perm (Fin (P.layerLen j))) :
    minStoppingSetWeight (H_j.submatrix id (alignLayerPerm P j Sord)) =
      minStoppingSetWeight H_j :=
  minStoppingSetWeight_submatrix H_j (alignLayerPerm P j Sord)

/-- Column alignment maps the touched stopping-set fraction to `H_j`. -/
theorem alignLayerPerm_touchedFraction_eq {ρ F : Type*} [Zero F] [DecidableEq F]
    (P : CMTLayout) (j : Fin P.layers) (H_j : Matrix ρ (Fin (P.layerLen j)) F)
    (Sord : Equiv.Perm (Fin (P.layerLen j))) (κ : ℕ) (S : Finset (Fin (P.layerLen j))) :
    touchedFraction (H_j.submatrix id (alignLayerPerm P j Sord)) κ S =
      touchedFraction H_j κ (S.map (alignLayerPerm P j Sord).toEmbedding) :=
  touchedFraction_submatrix H_j (alignLayerPerm P j Sord) κ S

private lemma foldl_alignProbeStep_eq_some_of_some (P : CMTLayout) (j : Fin P.layers)
    (x : Fin (P.layerLen j)) (c : ℕ) :
    ∀ (zs : List (Fin (P.layerLen j))) (st : (Fin (P.layerLen j) → Option ℕ) × ℕ),
      st.1 x = some c → (zs.foldl (alignProbeStep P j) st).1 x = some c
  | [], _, hx => hx
  | z :: zs, st, hx => by
    rw [List.foldl_cons]
    refine foldl_alignProbeStep_eq_some_of_some P j x c zs _ ?_
    cases hz : st.1 z with
    | some _ => simpa [alignProbeStep, hz] using hx
    | none =>
      have hxz : x ≠ z := fun h ↦ by rw [h, hz] at hx; cases hx
      simpa [alignProbeStep, hz, Function.update_of_ne hxz] using hx

private lemma foldl_alignProbeStep_ge_of_none (P : CMTLayout) (j : Fin P.layers)
    (x : Fin (P.layerLen j)) (c : ℕ) :
    ∀ (ls : List (Fin (P.layerLen j))) (st : (Fin (P.layerLen j) → Option ℕ) × ℕ),
      st.1 x = none → (ls.foldl (alignProbeStep P j) st).1 x = some c → st.2 ≤ c
  | [], st, hnone, hres => by simp [hnone] at hres
  | y :: ys, st, hnone, hres => by
    rw [List.foldl_cons] at hres
    cases hy : st.1 y with
    | some _ =>
      exact foldl_alignProbeStep_ge_of_none P j x c ys st hnone
        ((show alignProbeStep P j st y = st by simp [alignProbeStep, hy]) ▸ hres)
    | none =>
      rw [show alignProbeStep P j st y = (Function.update st.1 y (some st.2), st.2 + 1) by
        simp [alignProbeStep, hy]] at hres
      by_cases hxy : x = y
      · subst hxy
        have heqc := foldl_alignProbeStep_eq_some_of_some P j x st.2 ys
          (Function.update st.1 x (some st.2), st.2 + 1) (Function.update_self _ _ _)
        rw [hres] at heqc; cases heqc; exact le_rfl
      · exact Nat.le_of_succ_le (foldl_alignProbeStep_ge_of_none P j x c ys _
          (by dsimp only; rw [Function.update_of_ne hxy]; exact hnone) hres)

/-- Prefix correspondence for per-layer column alignment: for any `k ≤ P.nBase`, the layer-`j`
Merkle proofs of base-layer symbols `0 .. k - 1` map under `alignLayerPerm P j Sord` onto the
initial segment of `Sord` of length `|(P.merkleLayerImage j (Finset.univ.filter (·.1 < k)))|`. -/
theorem alignLayerPerm_prefix_correspondence (P : CMTLayout) (j : Fin P.layers)
    (Sord : Equiv.Perm (Fin (P.layerLen j))) {k : ℕ} (hk : k ≤ P.nBase) :
    let B := Finset.univ.filter (fun i : Fin P.nBase ↦ i.1 < k)
    let M := P.merkleLayerImage j B
    M.image (alignLayerPerm P j Sord) =
      (Finset.univ.filter (fun c : Fin (P.layerLen j) ↦ c.1 < M.card)).image Sord := by
  intro B M
  let l₁ := alignProbeList P j k
  let l₂ := ((List.finRange P.nBase).drop k).flatMap
    fun i ↦ [P.merkleDataPos j i, P.merkleParityPos j i]
  have hsplit_list : alignProbeList P j P.nBase = l₁ ++ l₂ := by
    rw [alignProbeList, List.take_of_length_le (by simp), ← List.take_append_drop k
      (List.finRange P.nBase), List.flatMap_append]
    rfl
  have h1 := foldl_alignProbeStep_inv P j 0 l₁ (fun _ ↦ none, 0) (probeInv_init (P.layerLen j) 0)
  have h2 := foldl_alignProbeStep_inv P j 0 l₂ (l₁.foldl (alignProbeStep P j) (fun _ ↦ none, 0))
    h1.1
  have hm₁_card : (l₁.foldl (alignProbeStep P j) (fun _ ↦ none, 0)).2 = M.card := by
    have hdom₁ : Finset.univ.filter
        (fun z ↦ ((l₁.foldl (alignProbeStep P j) (fun _ ↦ none, 0)).1 z).isSome) = M := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1.2.1 z,
        Option.isSome_none, Bool.false_eq_true, false_or, ← List.mem_toFinset]
      rw [alignProbeList_toFinset P j hk]
    have hc := h1.1.card_eq; rw [hdom₁, Nat.sub_zero] at hc; exact hc.symm
  have hpos_lt : ∀ x : Fin (P.layerLen j), (alignLayerPos P j x).1 < M.card ↔ x ∈ M := by
    intro x
    have hl₁_mem : x ∈ l₁ ↔ x ∈ M := by
      rw [← List.mem_toFinset]; exact (alignProbeList_toFinset P j hk) ▸ Iff.rfl
    have hx_full := alignOuterCounterTrace_apply_alignLayerPos P j x
    have hfold : (alignOuterCounterTrace P j 0).1 = (l₂.foldl (alignProbeStep P j)
        (l₁.foldl (alignProbeStep P j) (fun _ ↦ none, 0))).1 := by
      simp [alignOuterCounterTrace, hsplit_list, List.foldl_append]
    constructor
    · intro hlt; by_contra hxM
      have hx₁_none : (l₁.foldl (alignProbeStep P j) (fun _ ↦ none, 0)).1 x = none := by
        by_contra hne
        have hsome := Option.isSome_iff_ne_none.mpr hne; rw [h1.2.1 x] at hsome
        rcases hsome with h0 | hl₁; · simp at h0
        · exact hxM (hl₁_mem.mp hl₁)
      have h_ge : M.card ≤ (alignLayerPos P j x).1 := hm₁_card ▸
        foldl_alignProbeStep_ge_of_none P j x _ l₂ _ hx₁_none (hfold ▸ hx_full)
      omega
    · intro hxM
      have hx₁_some : ((l₁.foldl (alignProbeStep P j) (fun _ ↦ none, 0)).1 x).isSome := by
        rw [h1.2.1 x]; exact Or.inr (hl₁_mem.mpr hxM)
      cases hx₁ : (l₁.foldl (alignProbeStep P j) (fun _ ↦ none, 0)).1 x with
      | none => simp [hx₁] at hx₁_some
      | some c₁ =>
        have hkeep := h2.2.2 x hx₁_some
        rw [← hfold, hx_full, hx₁, Option.some.injEq] at hkeep; subst hkeep
        exact hm₁_card ▸ (h1.1.bounds x _ hx₁).2
  have himg : M.image (alignLayerPos P j) =
      Finset.univ.filter (fun c : Fin (P.layerLen j) ↦ c.1 < M.card) := by
    ext c; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨x, hxM, hxc⟩ ↦ hxc ▸ (hpos_lt x).mpr hxM, fun hc ↦
      ⟨(alignLayerPos P j).symm c, (hpos_lt _).mp (by simpa using hc),
        (alignLayerPos P j).apply_symm_apply c⟩⟩
  rw [alignLayerPerm_def, Equiv.coe_trans, ← Finset.image_image, himg]

/-- Combining per-layer column alignment with `greedyOrderPerm` at any layer `j`. -/
theorem alignLayerPerm_greedyOrderPerm_prefix {ρ F : Type*} [Zero F]
    [Fintype ρ] [DecidableEq ρ] (P : CMTLayout) (j : Fin P.layers)
    (H_j : Matrix ρ (Fin (P.layerLen j)) F) (gMin gMax : ℕ) {k : ℕ} (hk : k ≤ P.nBase) :
    let B := Finset.univ.filter (fun i : Fin P.nBase ↦ i.1 < k)
    let M := P.merkleLayerImage j B
    M.image (alignLayerPerm P j (greedyOrderPerm H_j gMin gMax)) =
      greedySet H_j gMin gMax M.card := by
  intro B M
  rw [alignLayerPerm_prefix_correspondence P j (greedyOrderPerm H_j gMin gMax) hk]
  exact greedyOrderPerm_image_lt H_j gMin gMax M.card (by simpa using Finset.card_le_univ M)

section SystematicGenerator

/-- Existence of an information set and systematic generator matrix for `H.checkedBy`. -/
theorem systematic_generator_exists_of_parityCheck {ρ F : Type*} [Field F]
    {n : ℕ} (H : Matrix ρ (Fin n) F) :
    ∃ (s : Finset (Fin n)) (G : Matrix s (Fin n) F),
      TauCeti.IsInformationSet H.checkedBy (s : Set (Fin n)) ∧ s.card = n - H.rank ∧
        G.submatrix id (Subtype.val : s → Fin n) = 1 ∧ G.generatedBy = H.checkedBy ∧
        H * Gᵀ = 0 := by
  classical
  obtain ⟨s, hs_fin, hs_info⟩ := TauCeti.exists_isInformationSet H.checkedBy
  let s_finset : Finset (Fin n) := hs_fin.toFinset
  have hcoe : (s_finset : Set (Fin n)) = s := hs_fin.coe_toFinset
  have hs_info' : TauCeti.IsInformationSet H.checkedBy (s_finset : Set (Fin n)) := hcoe ▸ hs_info
  refine ⟨s_finset, hs_info'.generatorMatrix, hs_info', ?_, ?_, ?_, ?_⟩
  · have hncard := hs_info'.ncard_eq_finrank
    rw [Set.ncard_coe_finset, Matrix.finrank_checkedBy, Fintype.card_fin] at hncard
    exact hncard
  · convert hs_info'.generatorMatrix_submatrix
  · exact hs_info'.generatedBy_generatorMatrix
  · rw [← Matrix.generatedBy_le_checkedBy_iff, hs_info'.generatedBy_generatorMatrix]

/-- Full-row-rank specialization: the systematic generator has `n - Fintype.card ρ` rows. -/
theorem systematic_generator_exists_of_fullRowRank {ρ F : Type*} [Field F] [Fintype ρ]
    {n : ℕ} (H : Matrix ρ (Fin n) F) (hli : LinearIndependent F H.row) :
    ∃ (s : Finset (Fin n)) (G : Matrix s (Fin n) F),
      TauCeti.IsInformationSet H.checkedBy (s : Set (Fin n)) ∧ s.card = n - Fintype.card ρ ∧
        G.submatrix id (Subtype.val : s → Fin n) = 1 ∧ G.generatedBy = H.checkedBy ∧
        H * Gᵀ = 0 := by
  obtain ⟨s, G, hinfo, hcard, hsub, hgen, hmul⟩ :=
    systematic_generator_exists_of_parityCheck H
  rw [hli.rank_matrix] at hcard; exact ⟨s, G, hinfo, hcard, hsub, hgen, hmul⟩

/-- Systematic generator matrix existence for an aligned CMT layer parity-check matrix
`H_aligned = H_j.submatrix id (alignLayerPerm P j Sord)` of full row rank `P.parityLen j`. -/
theorem alignedLayer_systematic_generator_exists {F : Type*} [Field F]
    (P : CMTLayout) (j : Fin P.layers)
    (H_j : Matrix (Fin (P.parityLen j)) (Fin (P.layerLen j)) F)
    (Sord : Equiv.Perm (Fin (P.layerLen j))) (hli : LinearIndependent F H_j.row) :
    let H_aligned := H_j.submatrix id (alignLayerPerm P j Sord)
    ∃ (s : Finset (Fin (P.layerLen j))) (G : Matrix s (Fin (P.layerLen j)) F),
      TauCeti.IsInformationSet H_aligned.checkedBy (s : Set (Fin (P.layerLen j))) ∧
        s.card = P.dataLen j ∧
        G.submatrix id (Subtype.val : s → Fin (P.layerLen j)) = 1 ∧
        G.generatedBy = H_aligned.checkedBy ∧ H_aligned * Gᵀ = 0 := by
  intro H_aligned
  obtain ⟨s, G, hinfo, hcard, hsub, hgen, hmul⟩ :=
    systematic_generator_exists_of_parityCheck H_aligned
  have hrank : H_aligned.rank = P.parityLen j := by
    rw [alignLayerPerm_rank_eq P j H_j Sord, hli.rank_matrix, Fintype.card_fin]
  have hdata : P.layerLen j - H_aligned.rank = P.dataLen j := by
    rw [hrank, ← P.dataLen_add_parityLen j]; omega
  exact ⟨s, G, hinfo, hcard.trans hdata, hsub, hgen, hmul⟩

end SystematicGenerator

end Alignment

/-! ### 5. Concrete Counterexample on `cmtFig2` -/

section Witnesses

/-- Concrete outer-counter overflow witness on the `(16, 1/2, 4, 3)` CMT `cmtFig2`:
`alignOuterCounterTrace` enters `L₂` at `4 = n₁` and exits at `12 > 8 = n₂`. -/
theorem cmtFig2_alignOuterCounter_outOfBounds :
    let j₁ : Fin cmtFig2.layers := ⟨1, by decide⟩
    let c₁ := (alignOuterCounterTrace cmtFig2 cmtFig2.topLayer 0).2
    (alignOuterCounterTrace cmtFig2 j₁ c₁).2 = 12 ∧
      cmtFig2.layerLen j₁ < (alignOuterCounterTrace cmtFig2 j₁ c₁).2 := by
  have h := alignOuterCounter_outOfBounds_of_three_le_layers cmtFig2 (by decide)
  have htop : cmtFig2.layerLen cmtFig2.topLayer = 4 := rfl
  have hj1 : cmtFig2.layerLen ⟨1, by decide⟩ = 8 := rfl
  exact ⟨by simpa [htop, hj1] using h.2.1, h.1⟩

end Witnesses

end Papers.arxiv_2108_13332
