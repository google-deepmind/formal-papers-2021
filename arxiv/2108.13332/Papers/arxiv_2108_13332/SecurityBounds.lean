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

public import PaperLib.InformationTheory.Coding.CoveringRate
public import PaperLib.InformationTheory.Coding.TannerGraph
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2108_13332.CMT
public import Papers.arxiv_2108_13332.LayerAlignment
public import Papers.arxiv_2108_13332.LPSampling
public import Papers.arxiv_2108_13332.WeakAdversary

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Reconstruction Fraction, Coupon-Collector Bounds, and Weak-Layer Bounds

This module proves the coding-theoretic, combinatorial, and layerwise probability prerequisites
used in Section V of Mitra–Tauz–Dolecek (`arXiv:2108.13332v3`) under standard Lean axioms:

1. **Reconstruction fraction $\eta_{\mathrm{rec}}$ and peeling recovery**: defines `recBaseCount`
   and `etaRec`, proves `etaRec_eq_sup'`, positivity and unit bounds under
   `Fintype.card (ρ j) < P.layerLen j`, and complete multi-layer peeling recovery
   (`peelFix_eq_empty_of_recBaseCount_le` and its contrapositive).
2. **Coupon-collector tail bound and binary-entropy exponent bound**: proves union and
   order-statistic bounds (`prob_card_image_le_uniform`, `prob_card_image_le_iidSamplePMF` via
   `ithLargest`) on the probability that $N$ i.i.d. base-layer draws cover at most $k$ distinct
   symbols, together with `choose_mul_rpow_le_two_rpow`.
3. **Weak-adversary single-light-node failure bound across all layers**: defines
   `weakLayerFailureProb` and proves `weakLayerFailureProb_le` (with equality at the base layer),
   plus `greedyLayerSamples` alignment lemmas.

## Main declarations

- `Papers.arxiv_2108_13332.recBaseCount`, `Papers.arxiv_2108_13332.etaRec`,
  `Papers.arxiv_2108_13332.etaRec_eq_sup'`,
  `Papers.arxiv_2108_13332.peelFix_eq_empty_of_recBaseCount_le`.
- `Papers.arxiv_2108_13332.ithLargest`, `Papers.arxiv_2108_13332.prob_card_image_le_uniform`,
  `Papers.arxiv_2108_13332.prob_card_image_le_iidSamplePMF`,
  `Papers.arxiv_2108_13332.choose_mul_rpow_le_two_rpow`.
- `Papers.arxiv_2108_13332.weakLayerFailureProb`,
  `Papers.arxiv_2108_13332.weakLayerFailureProb_le`,
  `Papers.arxiv_2108_13332.greedyLayerSamples`.

## Source correspondence

- `ms.tex`:
  - Section V, $\eta_{\mathrm{rec}}$: `recBaseCount`, `etaRec`,
    `etaRec_eq_sup'`, `peelFix_eq_empty_of_recBaseCount_le`.
  - Section V, Appendix proof of Lemma 4: `weakLayerFailureProb`, `weakLayerFailureProb_le`,
    `greedyLayerSamples`.
  - Section V, Appendix proof of Lemma 5: `ithLargest`, `prob_card_image_le_iidSamplePMF`,
    `choose_mul_rpow_le_two_rpow`.
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2108_13332

open InformationTheory

/-! ### 1. Reconstruction Fraction and Multi-Layer Peeling Recovery -/

section ReconstructionFraction

/-- Minimum number of distinct base-layer symbols `(n_j - ω^{(j)}_min + 1) * K_j` maximized across
all CMT layers `j`, guaranteeing complete peeling decoding at every layer. -/
noncomputable def recBaseCount (P : CMTLayout) {ρ : Fin P.layers → Type*} {F : Type*}
    [Zero F] [DecidableEq F]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F) : ℕ :=
  (Finset.univ : Finset (Fin P.layers)).sup' ⟨P.topLayer, Finset.mem_univ _⟩
    fun j ↦ (P.layerLen j - minStoppingSetWeight (H j) + 1) * P.baseFactor j

/-- Definitional expansion of `recBaseCount`. -/
theorem recBaseCount_def (P : CMTLayout) {ρ : Fin P.layers → Type*} {F : Type*}
    [Zero F] [DecidableEq F]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F) :
    recBaseCount P H =
      (Finset.univ : Finset (Fin P.layers)).sup' ⟨P.topLayer, Finset.mem_univ _⟩
        fun j ↦ (P.layerLen j - minStoppingSetWeight (H j) + 1) * P.baseFactor j := rfl

/-- Reconstruction fraction `η_rec = recBaseCount P H / n_l` across all CMT layers. -/
noncomputable def etaRec (P : CMTLayout) {ρ : Fin P.layers → Type*} {F : Type*}
    [Zero F] [DecidableEq F]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F) : ℝ :=
  (recBaseCount P H : ℝ) / (P.nBase : ℝ)

/-- Definitional expansion of `etaRec`. -/
theorem etaRec_def (P : CMTLayout) {ρ : Fin P.layers → Type*} {F : Type*}
    [Zero F] [DecidableEq F]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F) :
    etaRec P H = (recBaseCount P H : ℝ) / (P.nBase : ℝ) := rfl

/-- When each layer matrix `H j` over a field has strictly fewer check rows than columns, its
minimum stopping set weight lies in `[1, P.layerLen j]`. -/
theorem one_le_minStoppingSetWeight_of_card_lt (P : CMTLayout) {ρ : Fin P.layers → Type*}
    {F : Type*} [Field F] [DecidableEq F] [∀ j, Fintype (ρ j)]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (hρ : ∀ j : Fin P.layers, Fintype.card (ρ j) < P.layerLen j) (j : Fin P.layers) :
    1 ≤ minStoppingSetWeight (H j) ∧
      minStoppingSetWeight (H j) ≤ P.layerLen j := by
  obtain ⟨S, hS⟩ := exists_isStoppingSet_of_card_lt (H j)
    (by simpa [Fintype.card_fin] using hρ j)
  exact ⟨one_le_minStoppingSetWeight_of_exists (H j) ⟨S, hS⟩,
    (minStoppingSetWeight_le_card hS).trans (by simpa using Finset.card_le_univ S)⟩

/-- Under `Fintype.card (ρ j) < P.layerLen j`, `1 ≤ recBaseCount P H ≤ P.nBase`. -/
theorem one_le_recBaseCount_and_le_nBase (P : CMTLayout) {ρ : Fin P.layers → Type*}
    {F : Type*} [Field F] [DecidableEq F] [∀ j, Fintype (ρ j)]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (hρ : ∀ j : Fin P.layers, Fintype.card (ρ j) < P.layerLen j) :
    1 ≤ recBaseCount P H ∧ recBaseCount P H ≤ P.nBase := by
  refine ⟨?_, Finset.sup'_le _ _ fun j _ ↦ ?_⟩
  · exact (Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos _)
      (P.baseFactor_pos P.topLayer))).trans (Finset.le_sup'
      (fun j ↦ (P.layerLen j - minStoppingSetWeight (H j) + 1) * P.baseFactor j)
      (Finset.mem_univ P.topLayer))
  · obtain ⟨h1, _⟩ := one_le_minStoppingSetWeight_of_card_lt P H hρ j
    have hsub : P.layerLen j - minStoppingSetWeight (H j) + 1 ≤ P.layerLen j := by omega
    exact (Nat.mul_le_mul_right _ hsub).trans_eq
      (by rw [Nat.mul_comm, ← P.nBase_eq_baseFactor_mul_layerLen j])

/-- Under `Fintype.card (ρ j) < P.layerLen j`, `0 < etaRec P H ≤ 1`. -/
theorem etaRec_pos_and_le_one (P : CMTLayout) {ρ : Fin P.layers → Type*}
    {F : Type*} [Field F] [DecidableEq F] [∀ j, Fintype (ρ j)]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (hρ : ∀ j : Fin P.layers, Fintype.card (ρ j) < P.layerLen j) :
    0 < etaRec P H ∧ etaRec P H ≤ 1 := by
  have hbounds := one_le_recBaseCount_and_le_nBase P H hρ
  have hn : (0 : ℝ) < (P.nBase : ℝ) := by exact_mod_cast P.nBase_pos
  rw [etaRec_def]
  exact ⟨div_pos (by exact_mod_cast hbounds.1) hn,
    (div_le_one hn).mpr (by exact_mod_cast hbounds.2)⟩

/-- Exact relation `(recBaseCount P H : ℝ) = etaRec P H * (P.nBase : ℝ)`. -/
theorem recBaseCount_cast_eq_etaRec_mul (P : CMTLayout) {ρ : Fin P.layers → Type*}
    {F : Type*} [Zero F] [DecidableEq F]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F) :
    (recBaseCount P H : ℝ) = etaRec P H * (P.nBase : ℝ) := by
  rw [etaRec_def, div_mul_cancel₀ _ (by exact_mod_cast P.nBase_pos.ne')]

private lemma exists_mem_eq_sup'_nat {α : Type*} (S : Finset α) (h : S.Nonempty) (f : α → ℕ) :
    ∃ a ∈ S, S.sup' h f = f a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty h)
  | @insert a S ha ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨b, hb, hbeq⟩ := ih hS; rw [Finset.sup'_insert hS]
      rcases le_total (f a) (S.sup' hS f) with hle | hle
      · exact ⟨b, Finset.mem_insert_of_mem hb, (sup_eq_right.mpr hle).trans hbeq⟩
      · exact ⟨a, Finset.mem_insert_self a S, sup_eq_left.mpr hle⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hS; subst hS
      exact ⟨a, Finset.mem_insert_self a ∅, by simp⟩

/-- Layerwise ratio characterization of `etaRec`:
`η_rec = max_j ((n_j - ω^{(j)}_min + 1) / n_j)`. -/
theorem etaRec_eq_sup' (P : CMTLayout) {ρ : Fin P.layers → Type*} {F : Type*}
    [Zero F] [DecidableEq F]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F) :
    etaRec P H =
      (Finset.univ : Finset (Fin P.layers)).sup' ⟨P.topLayer, Finset.mem_univ _⟩
        fun j ↦ ((P.layerLen j - minStoppingSetWeight (H j) + 1 : ℕ) : ℝ) /
          (P.layerLen j : ℝ) := by
  have hn : (0 : ℝ) < (P.nBase : ℝ) := by exact_mod_cast P.nBase_pos
  have hterm : ∀ j : Fin P.layers,
      (((P.layerLen j - minStoppingSetWeight (H j) + 1) * P.baseFactor j : ℕ) : ℝ) /
        (P.nBase : ℝ) =
        ((P.layerLen j - minStoppingSetWeight (H j) + 1 : ℕ) : ℝ) /
          (P.layerLen j : ℝ) := fun j ↦ by
    have hk : (P.baseFactor j : ℝ) ≠ 0 := by exact_mod_cast (P.baseFactor_pos j).ne'
    have hj : (P.layerLen j : ℝ) ≠ 0 := by exact_mod_cast (P.layerLen_pos j).ne'
    have hnb : (P.nBase : ℝ) = (P.baseFactor j : ℝ) * (P.layerLen j : ℝ) := by
      exact_mod_cast P.nBase_eq_baseFactor_mul_layerLen j
    rw [Nat.cast_mul, hnb]; field_simp [hk, hj]
  rw [etaRec_def, recBaseCount_def]
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun j _ ↦ ?_)
  · obtain ⟨j₀, hj₀, hsup⟩ := exists_mem_eq_sup'_nat Finset.univ ⟨P.topLayer, Finset.mem_univ _⟩
      (fun j ↦ (P.layerLen j - minStoppingSetWeight (H j) + 1) * P.baseFactor j)
    rw [hsup, hterm j₀]
    exact Finset.le_sup' (fun j ↦
      ((P.layerLen j - minStoppingSetWeight (H j) + 1 : ℕ) : ℝ) / (P.layerLen j : ℝ)) hj₀
  · rw [← hterm j]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.le_sup' (fun j' ↦
      (P.layerLen j' - minStoppingSetWeight (H j') + 1) * P.baseFactor j')
      (Finset.mem_univ j))) hn.le

/-- Symbols of layer `j` inspected when a light node samples base-layer symbol `i`: the Merkle
proof `P.merkleProofAt j i` for intermediate layers `j.1 + 1 < P.layers`, and `{i}` itself at the
base layer `j.1 + 1 = P.layers`. -/
def layerCheckedAt (P : CMTLayout) (j : Fin P.layers) (i : Fin P.nBase) :
    Finset (Fin (P.layerLen j)) :=
  if hj : j.1 + 1 < P.layers then
    P.merkleProofAt j i
  else
    {⟨i.1, (P.layerLen_of_succ_eq (Nat.le_antisymm j.2 (Nat.not_lt.mp hj))).symm ▸ i.2⟩}

/-- Definitional expansion of `layerCheckedAt`. -/
theorem layerCheckedAt_def (P : CMTLayout) (j : Fin P.layers) (i : Fin P.nBase) :
    layerCheckedAt P j i =
      if hj : j.1 + 1 < P.layers then
        P.merkleProofAt j i
      else
        {⟨i.1, (P.layerLen_of_succ_eq (Nat.le_antisymm j.2 (Nat.not_lt.mp hj))).symm ▸ i.2⟩} :=
  rfl

/-- At an intermediate layer `j.1 + 1 < P.layers`, `layerCheckedAt` is `P.merkleProofAt`. -/
theorem layerCheckedAt_lt (P : CMTLayout) {j : Fin P.layers} (hj : j.1 + 1 < P.layers)
    (i : Fin P.nBase) : layerCheckedAt P j i = P.merkleProofAt j i := by
  dsimp [layerCheckedAt]; split_ifs; rfl

/-- At the base layer `j.1 + 1 = P.layers`, `layerCheckedAt` is the singleton `{i}`. -/
theorem layerCheckedAt_last (P : CMTLayout) {j : Fin P.layers} (hj : j.1 + 1 = P.layers)
    (i : Fin P.nBase) :
    layerCheckedAt P j i = {⟨i.1, (P.layerLen_of_succ_eq hj).symm ▸ i.2⟩} := by
  dsimp [layerCheckedAt]; split_ifs
  · omega
  · rfl

/-- `layerCheckedAt P j i` consists precisely of the symbols `v` with `A^{(j)}_{v i} = 1`. -/
theorem mem_layerCheckedAt_iff_layerSampleMatrix_eq_one (P : CMTLayout) (j : Fin P.layers)
    (i : Fin P.nBase) (v : Fin (P.layerLen j)) :
    v ∈ layerCheckedAt P j i ↔ P.layerSampleMatrix j v i = 1 := by
  by_cases hj : j.1 + 1 < P.layers
  · rw [layerCheckedAt_lt P hj i, P.mem_merkleProofAt, P.layerSampleMatrix_apply_lt hj]
    split_ifs with h <;> simp [h]
  · have hj_eq : j.1 + 1 = P.layers := by omega
    rw [layerCheckedAt_last P hj_eq i, Finset.mem_singleton, P.layerSampleMatrix_apply_last hj_eq]
    refine ⟨fun h ↦ by subst h; simp, fun h1 ↦ ?_⟩
    by_cases hveq : v.1 = i.1
    · exact Fin.ext hveq
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hveq h)] at h1; norm_num at h1

/-- Disjointness of `layerCheckedAt P j i` from `ψ` is equivalent to `¬ layerHitByBase P j ψ i`. -/
theorem disjoint_layerCheckedAt_iff_not_layerHitByBase (P : CMTLayout) (j : Fin P.layers)
    (ψ : Finset (Fin (P.layerLen j))) (i : Fin P.nBase) :
    Disjoint (layerCheckedAt P j i) ψ ↔ ¬ layerHitByBase P j ψ i := by
  rw [Finset.disjoint_left, layerHitByBase_iff]
  exact ⟨fun hdisj ⟨v, hvψ, hmat⟩ ↦
      hdisj ((mem_layerCheckedAt_iff_layerSampleMatrix_eq_one P j i v).mpr hmat) hvψ,
    fun hno v hv hψ ↦
      hno ⟨v, hψ, (mem_layerCheckedAt_iff_layerSampleMatrix_eq_one P j i v).mp hv⟩⟩

/-- Set of symbols in layer `j` collected by light nodes requesting base-layer subset `B`. -/
def layerCollected (P : CMTLayout) (j : Fin P.layers) (B : Finset (Fin P.nBase)) :
    Finset (Fin (P.layerLen j)) :=
  B.biUnion (layerCheckedAt P j)

/-- Definitional expansion of `layerCollected`. -/
theorem layerCollected_def (P : CMTLayout) (j : Fin P.layers) (B : Finset (Fin P.nBase)) :
    layerCollected P j B = B.biUnion (layerCheckedAt P j) := rfl

/-- At an intermediate layer `j.1 + 1 < P.layers`, `layerCollected` equals `P.merkleLayerImage`. -/
theorem layerCollected_lt (P : CMTLayout) {j : Fin P.layers} (hj : j.1 + 1 < P.layers)
    (B : Finset (Fin P.nBase)) : layerCollected P j B = P.merkleLayerImage j B := by
  rw [layerCollected_def, P.merkleLayerImage_def]
  exact Finset.biUnion_congr rfl fun i _ ↦ layerCheckedAt_lt P hj i

/-- At the base layer `j.1 + 1 = P.layers`, `layerCollected` has the same cardinality as `B`. -/
theorem card_layerCollected_last (P : CMTLayout) {j : Fin P.layers} (hj : j.1 + 1 = P.layers)
    (B : Finset (Fin P.nBase)) : (layerCollected P j B).card = B.card := by
  let emb : Fin P.nBase ↪ Fin (P.layerLen j) :=
    ⟨fun i ↦ ⟨i.1, (P.layerLen_of_succ_eq hj).symm ▸ i.2⟩,
      fun i₁ i₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have heq : layerCollected P j B = B.map emb := by
    ext v; simp only [layerCollected_def, Finset.mem_biUnion, layerCheckedAt_last P hj,
      Finset.mem_singleton, Finset.mem_map]
    exact ⟨fun ⟨i, hi, hv⟩ ↦ ⟨i, hi, hv.symm⟩, fun ⟨i, hi, hv⟩ ↦ ⟨i, hi, hv.symm⟩⟩
  rw [heq, Finset.card_map]

/-- ACeD coverage bound for `layerCollected` across every layer `j : Fin P.layers`. -/
theorem aced_coverage_layerCollected (P : CMTLayout) (j : Fin P.layers)
    (B : Finset (Fin P.nBase)) :
    B.card * P.layerLen j ≤ P.nBase * (layerCollected P j B).card := by
  by_cases hj : j.1 + 1 < P.layers
  · rw [layerCollected_lt P hj B]; exact P.aced_merkle_coverage_layer j B
  · have hj_eq : j.1 + 1 = P.layers := by omega
    rw [card_layerCollected_last P hj_eq B, P.layerLen_of_succ_eq hj_eq, Nat.mul_comm]

/-- Union distributivity of `layerCollected`. -/
theorem layerCollected_biUnion {α : Type*} (P : CMTLayout) (j : Fin P.layers)
    (S : Finset α) (f : α → Finset (Fin P.nBase)) :
    layerCollected P j (S.biUnion f) = S.biUnion (fun a ↦ layerCollected P j (f a)) := by
  ext v; simp only [layerCollected_def, Finset.mem_biUnion]
  exact ⟨fun ⟨i, ⟨a, ha, hi⟩, hv⟩ ↦ ⟨a, ha, i, hi, hv⟩,
    fun ⟨a, ha, i, hi, hv⟩ ↦ ⟨i, ⟨a, ha, hi⟩, hv⟩⟩

private lemma peelFix_eq_empty_of_cov (P : CMTLayout) {ρ : Fin P.layers → Type*} {F : Type*}
    [Zero F] [DecidableEq F] (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (hex : ∀ j : Fin P.layers, ∃ S : Finset (Fin (P.layerLen j)), IsStoppingSet (H j) S)
    (B : Finset (Fin P.nBase)) (hB : recBaseCount P H ≤ B.card) (j : Fin P.layers)
    (I : Finset (Fin (P.layerLen j))) (hcov : B.card * P.layerLen j ≤ P.nBase * I.card) :
    peelFix (H j) (Finset.univ \ I) = ∅ := by
  have hj_le : (P.layerLen j - minStoppingSetWeight (H j) + 1) * P.baseFactor j ≤
      B.card :=
    (Finset.le_sup' (fun j' ↦ (P.layerLen j' - minStoppingSetWeight (H j') + 1) *
      P.baseFactor j') (Finset.mem_univ j)).trans hB
  have hnb : P.nBase = P.baseFactor j * P.layerLen j := P.nBase_eq_baseFactor_mul_layerLen j
  have hmul : (P.layerLen j - minStoppingSetWeight (H j) + 1) *
      (P.baseFactor j * P.layerLen j) ≤ I.card * (P.baseFactor j * P.layerLen j) :=
    calc (P.layerLen j - minStoppingSetWeight (H j) + 1) * (P.baseFactor j * P.layerLen j)
      _ = ((P.layerLen j - minStoppingSetWeight (H j) + 1) * P.baseFactor j) *
            P.layerLen j := by ring
      _ ≤ B.card * P.layerLen j := Nat.mul_le_mul_right _ hj_le
      _ ≤ P.nBase * I.card := hcov
      _ = I.card * (P.baseFactor j * P.layerLen j) := by rw [hnb]; ring
  have hcard_ge := Nat.le_of_mul_le_mul_right hmul
    (Nat.mul_pos (P.baseFactor_pos j) (P.layerLen_pos j))
  have hω_pos := one_le_minStoppingSetWeight_of_exists (H j) (hex j)
  have hsdiff : (Finset.univ \ I).card = P.layerLen j - I.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  exact peelFix_eq_empty_of_card_lt_minStoppingSetWeight (H j) (by rw [hsdiff]; omega)

/-- Multi-layer peeling recovery from `P.merkleLayerImage`: if `recBaseCount P H ≤ B.card` and
each layer admits a stopping set, then
`peelFix (H j) (Finset.univ \ P.merkleLayerImage j B) = ∅` at every layer `j`. -/
theorem peelFix_eq_empty_of_recBaseCount_le (P : CMTLayout) {ρ : Fin P.layers → Type*}
    {F : Type*} [Zero F] [DecidableEq F]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (hex : ∀ j : Fin P.layers, ∃ S : Finset (Fin (P.layerLen j)), IsStoppingSet (H j) S)
    (B : Finset (Fin P.nBase)) (hB : recBaseCount P H ≤ B.card) (j : Fin P.layers) :
    peelFix (H j) (Finset.univ \ P.merkleLayerImage j B) = ∅ :=
  peelFix_eq_empty_of_cov P H hex B hB j _ (P.aced_merkle_coverage_layer j B)

/-- Fractional version of `peelFix_eq_empty_of_recBaseCount_le`: if `etaRec P H ≤ |B| / n_l`,
then peeling succeeds at every layer. -/
theorem peelFix_eq_empty_of_etaRec_le (P : CMTLayout) {ρ : Fin P.layers → Type*}
    {F : Type*} [Zero F] [DecidableEq F]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (hex : ∀ j : Fin P.layers, ∃ S : Finset (Fin (P.layerLen j)), IsStoppingSet (H j) S)
    (B : Finset (Fin P.nBase)) (hη : etaRec P H ≤ (B.card : ℝ) / (P.nBase : ℝ))
    (j : Fin P.layers) :
    peelFix (H j) (Finset.univ \ P.merkleLayerImage j B) = ∅ := by
  have hn : (0 : ℝ) < (P.nBase : ℝ) := by exact_mod_cast P.nBase_pos
  have hB : recBaseCount P H ≤ B.card := by
    rw [etaRec_def, div_le_div_iff_of_pos_right hn] at hη; exact_mod_cast hη
  exact peelFix_eq_empty_of_recBaseCount_le P H hex B hB j

/-- Converse peeling bound: if honest full nodes fail to peel-decode some layer `j` from
`P.merkleLayerImage j B`, then `B.card < recBaseCount P H`. -/
theorem card_lt_recBaseCount_of_peelFix_ne_empty (P : CMTLayout) {ρ : Fin P.layers → Type*}
    {F : Type*} [Zero F] [DecidableEq F]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (hex : ∀ j : Fin P.layers, ∃ S : Finset (Fin (P.layerLen j)), IsStoppingSet (H j) S)
    (B : Finset (Fin P.nBase))
    (hfail : ∃ j : Fin P.layers,
      peelFix (H j) (Finset.univ \ P.merkleLayerImage j B) ≠ ∅) :
    B.card < recBaseCount P H := by
  by_contra! hge; obtain ⟨j, hj⟩ := hfail
  exact hj (peelFix_eq_empty_of_recBaseCount_le P H hex B hge j)

/-- Multi-layer peeling recovery for `layerCollected`: if `recBaseCount P H ≤ B.card`, then
`peelFix (H j) (Finset.univ \ layerCollected P j B) = ∅` at every layer `j`. -/
theorem peelFix_eq_empty_of_recBaseCount_le_layerCollected (P : CMTLayout)
    {ρ : Fin P.layers → Type*} {F : Type*} [Zero F] [DecidableEq F]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (hex : ∀ j : Fin P.layers, ∃ S : Finset (Fin (P.layerLen j)), IsStoppingSet (H j) S)
    (B : Finset (Fin P.nBase)) (hB : recBaseCount P H ≤ B.card) (j : Fin P.layers) :
    peelFix (H j) (Finset.univ \ layerCollected P j B) = ∅ :=
  peelFix_eq_empty_of_cov P H hex B hB j _ (aced_coverage_layerCollected P j B)

end ReconstructionFraction

/-! ### 2. Coupon-Collector Tail Bound and Binary-Entropy Exponent Bound -/

section CouponCollectorAndEntropy

/-- Equivalence between recursive `iidPMF q N` and `PMF.pi (fun _ : Fin N ↦ q)`. -/
theorem iidPMF_eq_pi {α : Type*} (q : PMF α) (N : ℕ) :
    iidPMF q N = PMF.pi (fun _ : Fin N ↦ q) := by
  ext w; rw [iidPMF_apply, PMF.pi_apply]

/-- Monotonicity of `toReal` outer-measure probability under subset inclusion on a `PMF`. -/
theorem toReal_toOuterMeasure_mono {α : Type*} (μ : PMF α) {E₁ E₂ : Set α}
    (h : E₁ ⊆ E₂) : (μ.toOuterMeasure E₁).toReal ≤ (μ.toOuterMeasure E₂).toReal := by
  have huniv : μ.toOuterMeasure Set.univ = 1 := by
    rw [PMF.toOuterMeasure_apply]; simp [μ.tsum_coe]
  have htop : μ.toOuterMeasure E₂ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (((μ.toOuterMeasure).mono (Set.subset_univ E₂)).trans_eq huniv)
  exact ENNReal.toReal_mono htop ((μ.toOuterMeasure).mono h)

private lemma toReal_toOuterMeasure_biUnion_le {α β : Type*} [Finite α] (μ : PMF α)
    (S : Finset β) (A : β → Set α) :
    (μ.toOuterMeasure (⋃ b ∈ S, A b)).toReal ≤ ∑ b ∈ S, (μ.toOuterMeasure (A b)).toReal := by
  let _ : Fintype α := Fintype.ofFinite α
  have hpt : ∀ x : α, (⋃ b ∈ S, A b).indicator μ x ≤ ∑ b ∈ S, (A b).indicator μ x := fun x ↦ by
    by_cases hx : x ∈ ⋃ b ∈ S, A b
    · rw [Set.indicator_of_mem hx]; obtain ⟨b₀, hb₀, hxb₀⟩ := Set.mem_iUnion₂.mp hx
      exact (Set.indicator_of_mem hxb₀ μ).symm.trans_le
        (Finset.single_le_sum (f := fun b ↦ (A b).indicator μ x) (fun _ _ ↦ zero_le) hb₀)
    · rw [Set.indicator_of_notMem hx]; exact zero_le
  have henn : μ.toOuterMeasure (⋃ b ∈ S, A b) ≤ ∑ b ∈ S, μ.toOuterMeasure (A b) := by
    rw [PMF.toOuterMeasure_apply_fintype]
    exact (Finset.sum_le_sum fun x _ ↦ hpt x).trans_eq (Finset.sum_comm.trans
      (Finset.sum_congr rfl fun b _ ↦ (PMF.toOuterMeasure_apply_fintype _ _).symm))
  have hne : ∀ b ∈ S, μ.toOuterMeasure (A b) ≠ ⊤ := fun b _ ↦ by
    rw [PMF.toOuterMeasure_apply_fintype]
    exact ENNReal.sum_ne_top.mpr fun x _ ↦
      ne_top_of_le_ne_top (μ.apply_ne_top x) (Set.indicator_apply_le fun _ ↦ le_rfl)
  exact (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hne) henn).trans_eq (ENNReal.toReal_sum hne)

/-- Exact product probability that `N` i.i.d. draws from `p` all land in a fixed subset `T`. -/
theorem toReal_pi_forall_mem {n : ℕ} (p : PMF (Fin n)) (N : ℕ) (T : Finset (Fin n)) :
    ((PMF.pi (fun _ : Fin N ↦ p)).toOuterMeasure
      {w : Fin N → Fin n | ∀ t : Fin N, w t ∈ T}).toReal =
      (∑ i ∈ T, (p i).toReal) ^ N := by
  let E : Set (Fin N → Fin n) := {w : Fin N → Fin n | ∀ t : Fin N, w t ∈ T}
  let f : Fin n → ℝ := fun i ↦ if i ∈ T then (p i).toReal else 0
  calc
    ((PMF.pi (fun _ : Fin N ↦ p)).toOuterMeasure E).toReal
        = (∑ w : Fin N → Fin n, E.indicator (PMF.pi (fun _ : Fin N ↦ p)) w).toReal := by
          rw [PMF.toOuterMeasure_apply_fintype]
    _ = ∑ w : Fin N → Fin n, (E.indicator (PMF.pi (fun _ : Fin N ↦ p)) w).toReal :=
          ENNReal.toReal_sum fun w _ ↦
            (Set.indicator_eq_zero_or_self (s := E) (f := PMF.pi (fun _ ↦ p)) w).elim
              (fun h0 ↦ by simp [h0]) fun h1 ↦ h1 ▸ (PMF.pi (fun _ ↦ p)).apply_ne_top w
    _ = ∑ w : Fin N → Fin n, ∏ t : Fin N, f (w t) :=
          Finset.sum_congr rfl fun w _ ↦ by
            by_cases hw : ∀ t : Fin N, w t ∈ T
            · rw [Set.indicator_of_mem hw, PMF.pi_apply, ENNReal.toReal_prod]
              refine Finset.prod_congr rfl fun t _ ↦ ?_
              dsimp [f]; exact (ite_eq_left_iff.mpr fun h ↦ False.elim (h (hw t))).symm
            · rw [Set.indicator_of_notMem hw, ENNReal.toReal_zero]
              push Not at hw; rcases hw with ⟨t₀, ht₀⟩
              exact (Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp [f, ht₀])).symm
    _ = (∑ i ∈ T, (p i).toReal) ^ N := by
          rw [← Fintype.prod_sum fun _ i ↦ f i, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]; simp [f]

/-- Union bound over `k`-element subsets for the probability that `N` i.i.d. draws from `p` cover
at most `k` distinct elements of `Fin n`. -/
theorem toReal_pi_card_image_le {n N k : ℕ} (p : PMF (Fin n)) (hk : k ≤ n) :
    ((PMF.pi (fun _ : Fin N ↦ p)).toOuterMeasure
      {w : Fin N → Fin n | (Finset.univ.image w).card ≤ k}).toReal ≤
      ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (∑ i ∈ T, (p i).toReal) ^ N := by
  have hsub : {w : Fin N → Fin n | (Finset.univ.image w).card ≤ k} ⊆
      ⋃ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        {w : Fin N → Fin n | ∀ t : Fin N, w t ∈ T} := by
    intro w hw
    obtain ⟨T, hsubT, -, hcardT⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ (Finset.univ.image w)) hw (by simpa using hk)
    exact Set.mem_iUnion₂.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hcardT⟩,
      fun t ↦ hsubT (Finset.mem_image_of_mem w (Finset.mem_univ t))⟩
  exact (toReal_toOuterMeasure_mono _ hsub).trans ((toReal_toOuterMeasure_biUnion_le _ _ _).trans_eq
    (Finset.sum_congr rfl fun T _ ↦ toReal_pi_forall_mem p N T))

/-- Uniform distinct-symbol tail bound: for `N` i.i.d. uniform draws from `Fin n` (`0 < n`), the
probability of hitting at most `k` distinct symbols (`k ≤ n`) is at most `C(n, k) * (k / n) ^ N`. -/
theorem prob_card_image_le_uniform {n N k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    let hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
    ((PMF.pi fun _ : Fin N ↦ uniformFinsetPMF Finset.univ hne).toOuterMeasure
      {w : Fin N → Fin n | (Finset.univ.image w).card ≤ k}).toReal ≤
      (n.choose k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ N := by
  intro hne
  let q := uniformFinsetPMF (Finset.univ : Finset (Fin n)) hne
  refine (toReal_pi_card_image_le q hk).trans_eq ?_
  have hterm : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (∑ i ∈ T, (q i).toReal) ^ N = ((k : ℝ) / (n : ℝ)) ^ N := fun T hT ↦ by
    have hq : ∀ i : Fin n, (q i).toReal = 1 / (n : ℝ) := fun i ↦ by
      simp [q, uniformFinsetPMF_apply]
    rw [Finset.sum_congr rfl (fun i _ ↦ hq i),
      Finset.sum_const, (Finset.mem_powersetCard.mp hT).2, nsmul_eq_mul, mul_one_div]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The `r`-th largest entry `x_{[r]}` (0-indexed) of `x : Fin n → ℝ`, sorted non-increasingly via
`Tuple.sort (fun i ↦ -x i)`. -/
noncomputable def ithLargest {n : ℕ} (x : Fin n → ℝ) (r : Fin n) : ℝ :=
  x (Tuple.sort (fun i ↦ -x i) r)

/-- Definitional expansion of `ithLargest`. -/
theorem ithLargest_def {n : ℕ} (x : Fin n → ℝ) (r : Fin n) :
    ithLargest x r = x (Tuple.sort (fun i ↦ -x i) r) := rfl

/-- `ithLargest x` is antitone (non-increasing) in `r : Fin n`. -/
theorem ithLargest_antitone {n : ℕ} (x : Fin n → ℝ) : Antitone (ithLargest x) := by
  intro r₁ r₂ hr
  have hmono := Tuple.monotone_sort (fun i ↦ -x i) hr
  dsimp only [Function.comp_def] at hmono
  exact neg_le_neg_iff.mp hmono

/-- Summing all `n` entries of `ithLargest x` equals `∑ i : Fin n, x i`. -/
theorem sum_ithLargest_eq {n : ℕ} (x : Fin n → ℝ) :
    ∑ r : Fin n, ithLargest x r = ∑ i : Fin n, x i :=
  Equiv.sum_comp (Tuple.sort (fun i ↦ -x i)) x

/-- Any `k`-element subset sum `∑ i ∈ T, x i` is bounded above by the sum of the `k` largest
entries `∑ r : Fin n with r.1 < k, ithLargest x r`. -/
theorem sum_le_sum_ithLargest {n k : ℕ} (x : Fin n → ℝ) {T : Finset (Fin n)} (hT : T.card = k) :
    ∑ i ∈ T, x i ≤ ∑ r : Fin n with r.1 < k, ithLargest x r := by
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i ↦ -x i)
  let S : Finset (Fin n) := T.map σ.symm.toEmbedding
  let K : Finset (Fin n) := Finset.univ.filter (fun r : Fin n ↦ r.1 < k)
  have hScard : S.card = k := by rw [Finset.card_map, hT]
  have hkn : k ≤ n := hT ▸ (by simpa using Finset.card_le_univ T)
  have hKcard : K.card = k := by
    rw [← Finset.card_range k]
    refine Finset.card_bij (fun r _ ↦ r.1)
      (fun r hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
      (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ?_
    have hm' : m < k := Finset.mem_range.mp hm
    exact ⟨⟨m, lt_of_lt_of_le hm' hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
  have hsumS : ∑ i ∈ T, x i = ∑ r ∈ S, ithLargest x r := by
    rw [Finset.sum_map]; exact Finset.sum_congr rfl fun i _ ↦ by simp [ithLargest_def, σ]
  have hsplitS : ∑ r ∈ S, ithLargest x r =
      ∑ r ∈ S \ K, ithLargest x r + ∑ r ∈ S ∩ K, ithLargest x r := by
    rw [show S \ K = S \ (S ∩ K) by ext r; simp]
    exact (Finset.sum_sdiff Finset.inter_subset_left).symm
  have hsplitK : ∑ r ∈ K, ithLargest x r =
      ∑ r ∈ K \ S, ithLargest x r + ∑ r ∈ K ∩ S, ithLargest x r := by
    rw [show K \ S = K \ (K ∩ S) by ext r; simp]
    exact (Finset.sum_sdiff Finset.inter_subset_left).symm
  have hcard_diff : (S \ K).card = (K \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter S K
    have h2 := Finset.card_sdiff_add_card_inter K S
    rw [Finset.inter_comm K S] at h2; omega
  have hdiff_le : ∑ r ∈ S \ K, ithLargest x r ≤ ∑ r ∈ K \ S, ithLargest x r := by
    by_cases hne : (S \ K).Nonempty
    · obtain ⟨v₀, hv₀⟩ := hne
      have hk_le_v₀ : k ≤ v₀.1 := by
        have hnot : ¬ v₀.1 < k := fun hlt ↦
          (Finset.mem_sdiff.mp hv₀).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        omega
      let m : Fin n := ⟨k, lt_of_le_of_lt hk_le_v₀ v₀.2⟩
      have hanti := ithLargest_antitone x
      calc
        ∑ r ∈ S \ K, ithLargest x r
            ≤ ∑ _r ∈ S \ K, ithLargest x m := Finset.sum_le_sum fun r hr ↦ hanti (by
              have hnot : ¬ r.1 < k := fun hlt ↦
                (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
              change k ≤ r.1; omega)
        _ = ((S \ K).card : ℝ) * ithLargest x m := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((K \ S).card : ℝ) * ithLargest x m := by rw [hcard_diff]
        _ = ∑ _r ∈ K \ S, ithLargest x m := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ r ∈ K \ S, ithLargest x r := Finset.sum_le_sum fun r hr ↦ hanti (by
              have hlt : r.1 < k := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).2
              change r.1 ≤ k; omega)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hK_empty : K \ S = ∅ := by
        rw [← Finset.card_eq_zero, ← hcard_diff, hne, Finset.card_empty]
      simp [hne, hK_empty]
  rw [hsumS, hsplitS, hsplitK, Finset.inter_comm K S]; linarith

/-- For `1 ≤ k ≤ n` and any base sampling distribution `x`, the sum of the `k` largest entries
lies strictly in `(0, 1]`. -/
theorem sum_ithLargest_pos_and_le_one {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {x : Fin n → ℝ} (hx : IsBaseSamplingDist x) :
    0 < (∑ r : Fin n with r.1 < k, ithLargest x r) ∧
      (∑ r : Fin n with r.1 < k, ithLargest x r) ≤ 1 := by
  have hnonneg : ∀ r : Fin n, 0 ≤ ithLargest x r := fun r ↦ hx.nonneg _
  refine ⟨?_, (Finset.sum_le_univ_sum_of_nonneg hnonneg).trans_eq
    ((sum_ithLargest_eq x).trans hx.sum_eq_one)⟩
  let r₀ : Fin n := ⟨0, lt_of_lt_of_le hk1 hkn⟩
  have h0_le : ithLargest x r₀ ≤ ∑ r : Fin n with r.1 < k, ithLargest x r :=
    Finset.single_le_sum (fun r _ ↦ hnonneg r) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩)
  by_contra! hnonpos
  have hzero0 : ithLargest x r₀ = 0 := le_antisymm (h0_le.trans hnonpos) (hnonneg _)
  have hsum0 : ∑ r : Fin n, ithLargest x r = 0 := Finset.sum_eq_zero fun r _ ↦
    le_antisymm ((ithLargest_antitone x (show r₀ ≤ r from Nat.zero_le r.1)).trans_eq hzero0)
      (hnonneg r)
  rw [sum_ithLargest_eq x, hx.sum_eq_one] at hsum0; norm_num at hsum0

/-- Distinct-symbol tail bound under `iidSamplePMF x hx N`: the probability of hitting at most `k`
distinct symbols (`k ≤ n`) is at most `C(n, k) * (∑_{r < k} x_{[r]}) ^ N`. -/
theorem prob_card_image_le_iidSamplePMF {n N k : ℕ} (hk : k ≤ n)
    (x : Fin n → ℝ) (hx : IsBaseSamplingDist x) :
    ((iidSamplePMF x hx N).toOuterMeasure
      {w : Fin N → Fin n | (Finset.univ.image w).card ≤ k}).toReal ≤
      (n.choose k : ℝ) * (∑ r : Fin n with r.1 < k, ithLargest x r) ^ N := by
  rw [iidSamplePMF_def]
  refine (toReal_pi_card_image_le (baseSamplePMF x hx) hk).trans ?_
  have hterm : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (∑ i ∈ T, (baseSamplePMF x hx i).toReal) ^ N ≤
        (∑ r : Fin n with r.1 < k, ithLargest x r) ^ N := fun T hT ↦ by
    rw [Finset.sum_congr rfl fun i _ ↦ toReal_baseSamplePMF_apply x hx i]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ hx.nonneg i)
      (sum_le_sum_ithLargest x (Finset.mem_powersetCard.mp hT).2) N
  exact (Finset.sum_le_sum hterm).trans_eq (by
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul])

/-- Binary-entropy exponent bound: for `1 ≤ n`, `k ≤ n`, and `0 ≤ r` (with `1 ≤ N` when `r = 0`),
`C(n, k) * r ^ N ≤ 2 ^ (n * H_2(k / n) - N * log_2(1 / r))`. -/
theorem choose_mul_rpow_le_two_rpow {n k N : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n)
    {r : ℝ} (hr0 : 0 ≤ r) (hrN : r = 0 → 1 ≤ N) :
    (n.choose k : ℝ) * r ^ N ≤
      (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((k : ℝ) / (n : ℝ)) -
        (N : ℝ) * Real.logb 2 (1 / r)) := by
  rcases hr0.eq_or_lt with rfl | hr_pos
  · rw [zero_pow (Nat.ne_of_gt (hrN rfl)), mul_zero]
    exact (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
  · have hsphere := TauCeti.hammingSphereVolume_le_rpow_qaryEntropyBase (q := 2) (by decide) hn hkn
    have hvol : (TauCeti.hammingSphereVolume 2 n k : ℝ) = (n.choose k : ℝ) := by
      rw [TauCeti.hammingSphereVolume_def]; simp
    rw [hvol] at hsphere
    have hpow_eq : r ^ N = (2 : ℝ) ^ (-((N : ℝ) * Real.logb 2 (1 / r))) := by
      rw [one_div, Real.logb_inv, mul_neg, neg_neg, mul_comm (N : ℝ),
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hr_pos,
        Real.rpow_natCast]
    calc
      (n.choose k : ℝ) * r ^ N
          ≤ (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((k : ℝ) / (n : ℝ))) * r ^ N :=
            mul_le_mul_of_nonneg_right hsphere (pow_nonneg hr_pos.le N)
      _ = (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((k : ℝ) / (n : ℝ))) *
            (2 : ℝ) ^ (-((N : ℝ) * Real.logb 2 (1 / r))) := by rw [hpow_eq]
      _ = (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((k : ℝ) / (n : ℝ)) -
            (N : ℝ) * Real.logb 2 (1 / r)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_eq_add_neg]

end CouponCollectorAndEntropy

/-! ### 3. Weak-Adversary Failure Bound Across All CMT Layers -/

section WeakLayerFailure

/-- Joint distribution of a uniformly hidden weight-`ω` stopping set at layer `j` and `sRand`
i.i.d. uniform base-layer sample indices. -/
noncomputable def weakLayerJointPMF (P : CMTLayout) (j : Fin P.layers)
    {ρ : Type*} {F : Type*} [Zero F] [DecidableEq F]
    (H_j : Matrix ρ (Fin (P.layerLen j)) F) (sRand ω : ℕ)
    (hSS : (stoppingSetsOfWeight H_j ω).Nonempty) :
    PMF (Finset (Fin (P.layerLen j)) × (Fin sRand → Fin P.nBase)) :=
  prodPMF (uniformFinsetPMF (stoppingSetsOfWeight H_j ω) hSS)
    (iidPMF (uniformFinsetPMF Finset.univ
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, P.nBase_pos⟩⟩)) sRand)

/-- Definitional expansion of `weakLayerJointPMF`. -/
theorem weakLayerJointPMF_def (P : CMTLayout) (j : Fin P.layers)
    {ρ : Type*} {F : Type*} [Zero F] [DecidableEq F]
    (H_j : Matrix ρ (Fin (P.layerLen j)) F) (sRand ω : ℕ)
    (hSS : (stoppingSetsOfWeight H_j ω).Nonempty) :
    weakLayerJointPMF P j H_j sRand ω hSS =
      prodPMF (uniformFinsetPMF (stoppingSetsOfWeight H_j ω) hSS)
        (iidPMF (uniformFinsetPMF Finset.univ
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, P.nBase_pos⟩⟩)) sRand) := rfl

/-- Single-light-node failure probability at layer `j` under the overall greedy strategy with
deterministic layer-`j` sample set `S_g` and `sRand` random base-layer samples against a uniformly
hidden weight-`ω` stopping set of `H_j`. -/
noncomputable def weakLayerFailureProb (P : CMTLayout) (j : Fin P.layers)
    {ρ : Type*} {F : Type*} [Zero F] [DecidableEq F]
    (H_j : Matrix ρ (Fin (P.layerLen j)) F) (S_g : Finset (Fin (P.layerLen j)))
    (sRand ω : ℕ) (hSS : (stoppingSetsOfWeight H_j ω).Nonempty) : ℝ :=
  ((weakLayerJointPMF P j H_j sRand ω hSS).toOuterMeasure
    {p | Disjoint S_g p.1 ∧ ∀ t : Fin sRand, Disjoint (layerCheckedAt P j (p.2 t)) p.1}).toReal

/-- Definitional expansion of `weakLayerFailureProb`. -/
theorem weakLayerFailureProb_def (P : CMTLayout) (j : Fin P.layers)
    {ρ : Type*} {F : Type*} [Zero F] [DecidableEq F]
    (H_j : Matrix ρ (Fin (P.layerLen j)) F) (S_g : Finset (Fin (P.layerLen j)))
    (sRand ω : ℕ) (hSS : (stoppingSetsOfWeight H_j ω).Nonempty) :
    weakLayerFailureProb P j H_j S_g sRand ω hSS =
      ((weakLayerJointPMF P j H_j sRand ω hSS).toOuterMeasure
        {p | Disjoint S_g p.1 ∧
          ∀ t : Fin sRand, Disjoint (layerCheckedAt P j (p.2 t)) p.1}).toReal := rfl

/-- Nonnegativity of `weakLayerFailureProb`. -/
theorem weakLayerFailureProb_nonneg (P : CMTLayout) (j : Fin P.layers)
    {ρ : Type*} {F : Type*} [Zero F] [DecidableEq F]
    (H_j : Matrix ρ (Fin (P.layerLen j)) F) (S_g : Finset (Fin (P.layerLen j)))
    (sRand ω : ℕ) (hSS : (stoppingSetsOfWeight H_j ω).Nonempty) :
    0 ≤ weakLayerFailureProb P j H_j S_g sRand ω hSS :=
  ENNReal.toReal_nonneg

/-- Base-layer indices `i` whose layer-`j` checked symbols `layerCheckedAt P j i` miss `ψ`. -/
noncomputable def missedBaseSet (P : CMTLayout) (j : Fin P.layers)
    (ψ : Finset (Fin (P.layerLen j))) : Finset (Fin P.nBase) := by
  classical
  exact Finset.univ.filter (fun i : Fin P.nBase ↦ Disjoint (layerCheckedAt P j i) ψ)

/-- Definitional expansion of `missedBaseSet`. -/
theorem missedBaseSet_def (P : CMTLayout) (j : Fin P.layers)
    (ψ : Finset (Fin (P.layerLen j))) :
    missedBaseSet P j ψ = by
      classical
      exact Finset.univ.filter (fun i : Fin P.nBase ↦ Disjoint (layerCheckedAt P j i) ψ) := rfl

/-- Exact finite-sum formula for `weakLayerFailureProb` across all layers `j`. -/
theorem weakLayerFailureProb_eq (P : CMTLayout) (j : Fin P.layers)
    {ρ : Type*} {F : Type*} [Zero F] [DecidableEq F]
    (H_j : Matrix ρ (Fin (P.layerLen j)) F) (S_g : Finset (Fin (P.layerLen j)))
    (sRand ω : ℕ) (hSS : (stoppingSetsOfWeight H_j ω).Nonempty) :
    weakLayerFailureProb P j H_j S_g sRand ω hSS =
      (((stoppingSetsOfWeight H_j ω).card : ℝ)⁻¹) *
        ∑ ψ ∈ (stoppingSetsOfWeight H_j ω).filter (Disjoint S_g),
          (((missedBaseSet P j ψ).card : ℝ) / (P.nBase : ℝ)) ^ sRand := by
  classical
  let q := uniformFinsetPMF (Finset.univ : Finset (Fin P.nBase))
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, P.nBase_pos⟩⟩)
  rw [weakLayerFailureProb_def, weakLayerJointPMF, toOuterMeasure_prodPMF_apply, tsum_fintype]
  have hterm : ∀ ψ : Finset (Fin (P.layerLen j)),
      uniformFinsetPMF (stoppingSetsOfWeight H_j ω) hSS ψ *
        (iidPMF q sRand).toOuterMeasure
          {w : Fin sRand → Fin P.nBase |
            (ψ, w) ∈ {p | Disjoint S_g p.1 ∧
              ∀ t : Fin sRand, Disjoint (layerCheckedAt P j (p.2 t)) p.1}} =
        if ψ ∈ stoppingSetsOfWeight H_j ω ∧ Disjoint S_g ψ then
          ((stoppingSetsOfWeight H_j ω).card : ℝ≥0∞)⁻¹ *
            (((missedBaseSet P j ψ).card : ℝ≥0∞) / (P.nBase : ℝ≥0∞)) ^ sRand
        else 0 := fun ψ ↦ by
    by_cases hψ : ψ ∈ stoppingSetsOfWeight H_j ω
    · by_cases hdisj : Disjoint S_g ψ
      · have hset : {w : Fin sRand → Fin P.nBase |
            (ψ, w) ∈ {p | Disjoint S_g p.1 ∧
              ∀ t : Fin sRand, Disjoint (layerCheckedAt P j (p.2 t)) p.1}} =
            {w : Fin sRand → Fin P.nBase |
              ∀ t : Fin sRand, w t ∉ (Finset.univ \ missedBaseSet P j ψ)} := by
          ext w
          simp only [Set.mem_ofPred_eq, hdisj, true_and, Finset.mem_sdiff, Finset.mem_univ,
            missedBaseSet_def, Finset.mem_filter]
          exact forall_congr' fun t ↦ by simp
        have hconj : ψ ∈ stoppingSetsOfWeight H_j ω ∧ Disjoint S_g ψ := ⟨hψ, hdisj⟩
        rw [hset, toOuterMeasure_iidPMF_forall_notMem]
        simp only [hψ, hconj, ↓reduceIte, uniformFinsetPMF_apply]
        congr 2; rw [toOuterMeasure_uniformFinsetPMF_apply]
        have heq : @Finset.filter _
            (· ∈ {x : Fin P.nBase | x ∉ Finset.univ \ missedBaseSet P j ψ})
            (Classical.decPred _) Finset.univ = missedBaseSet P j ψ := by ext x; simp
        rw [heq, Finset.card_univ, Fintype.card_fin]
      · have hset : {w : Fin sRand → Fin P.nBase |
            (ψ, w) ∈ {p | Disjoint S_g p.1 ∧
              ∀ t : Fin sRand, Disjoint (layerCheckedAt P j (p.2 t)) p.1}} = ∅ := by
          ext w; simp [hdisj]
        rw [hset, PMF.toOuterMeasure_apply, Set.indicator_empty, tsum_zero, mul_zero]
        exact (ite_eq_right_iff.mpr fun h ↦ False.elim (hdisj h.2)).symm
    · rw [uniformFinsetPMF_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hψ h), zero_mul]
      exact (ite_eq_right_iff.mpr fun h ↦ False.elim (hψ h.1)).symm
  rw [Finset.sum_congr rfl fun ψ _ ↦ hterm ψ, ← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun ψ : Finset (Fin (P.layerLen j)) ↦
      ψ ∈ stoppingSetsOfWeight H_j ω ∧ Disjoint S_g ψ) =
      (stoppingSetsOfWeight H_j ω).filter (Disjoint S_g) := by ext ψ; simp
  have hne : ∀ ψ ∈ (stoppingSetsOfWeight H_j ω).filter (Disjoint S_g),
      (((missedBaseSet P j ψ).card : ℝ≥0∞) / (P.nBase : ℝ≥0∞)) ^ sRand ≠ ⊤ := fun ψ _ ↦
    ENNReal.pow_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
      (by exact_mod_cast P.nBase_pos.ne'))
  rw [hfilt, ← Finset.mul_sum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum hne]
  refine congrArg _ (Finset.sum_congr rfl fun ψ _ ↦ ?_)
  rw [ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

private lemma card_disjoint_div_one_sub_touchedFraction {ρ ι F : Type*} [Zero F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] (H : Matrix ρ ι F) (κ : ℕ) (S : Finset ι)
    (hSS : (stoppingSetsOfWeight H κ).Nonempty) :
    (((stoppingSetsOfWeight H κ).card : ℝ)⁻¹) *
      (((stoppingSetsOfWeight H κ).filter (Disjoint S)).card : ℝ) =
      1 - touchedFraction H κ S := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := stoppingSetsOfWeight H κ)
    (fun ψ ↦ Disjoint S ψ)
  have hcard_pos : (0 : ℝ) < ((stoppingSetsOfWeight H κ).card : ℝ) := by
    exact_mod_cast hSS.card_pos
  have hreal : (((stoppingSetsOfWeight H κ).filter (Disjoint S)).card : ℝ) +
      (((stoppingSetsOfWeight H κ).filter (fun ψ ↦ ¬ Disjoint S ψ)).card : ℝ) =
      ((stoppingSetsOfWeight H κ).card : ℝ) := by exact_mod_cast hsplit
  rw [touchedFraction_def, inv_mul_eq_div]; field_simp [hcard_pos.ne']; linarith

/-- Base-layer exact equality for `weakLayerFailureProb`: at `j.1 + 1 = P.layers`,
`weakLayerFailureProb P j H_j S_g sRand ω hSS` equals
`(1 - touchedFraction H_j ω S_g) * (1 - ω / n_j)^sRand`. -/
theorem weakLayerFailureProb_last_eq (P : CMTLayout) {j : Fin P.layers}
    (hj : j.1 + 1 = P.layers) {ρ : Type*} {F : Type*} [Zero F] [DecidableEq F]
    (H_j : Matrix ρ (Fin (P.layerLen j)) F) (S_g : Finset (Fin (P.layerLen j)))
    (sRand ω : ℕ) (hSS : (stoppingSetsOfWeight H_j ω).Nonempty) :
    weakLayerFailureProb P j H_j S_g sRand ω hSS =
      (1 - touchedFraction H_j ω S_g) * (1 - (ω : ℝ) / (P.layerLen j : ℝ)) ^ sRand := by
  classical
  have hlen : P.layerLen j = P.nBase := P.layerLen_of_succ_eq hj
  have hn_pos : (0 : ℝ) < (P.layerLen j : ℝ) := by exact_mod_cast P.layerLen_pos j
  rw [weakLayerFailureProb_eq]
  have hterm : ∀ ψ ∈ (stoppingSetsOfWeight H_j ω).filter (Disjoint S_g),
      (((missedBaseSet P j ψ).card : ℝ) / (P.nBase : ℝ)) ^ sRand =
        (1 - (ω : ℝ) / (P.layerLen j : ℝ)) ^ sRand := fun ψ hψ ↦ by
    have hcardψ : ψ.card = ω := card_eq_of_mem_stoppingSetsOfWeight (Finset.mem_filter.mp hψ).1
    have hω_le : ω ≤ P.layerLen j := hcardψ ▸ (by simpa using Finset.card_le_univ ψ)
    let e : Fin P.nBase ≃ Fin (P.layerLen j) := (Fin.castOrderIso hlen.symm).toEquiv
    have hbij : (missedBaseSet P j ψ).card = (Finset.univ \ ψ).card := by
      refine Finset.card_bij (fun i _ ↦ e i) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
      · intro i hi
        have hdisj : Disjoint (layerCheckedAt P j i) ψ := (Finset.mem_filter.mp hi).2
        rw [layerCheckedAt_last P hj i, Finset.disjoint_singleton_left] at hdisj
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hdisj⟩
      · intro v hv
        refine ⟨e.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply v⟩
        rw [layerCheckedAt_last P hj (e.symm v), Finset.disjoint_singleton_left]
        simpa [e] using (Finset.mem_sdiff.mp hv).2
    rw [hbij, Finset.card_sdiff_of_subset (Finset.subset_univ ψ), Finset.card_univ,
      Fintype.card_fin, hcardψ, ← hlen, Nat.cast_sub hω_le]
    congr 1; field_simp [hn_pos.ne']
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    card_disjoint_div_one_sub_touchedFraction H_j ω S_g hSS]

/-- Weak-adversary single-light-node failure upper bound across ALL CMT layers `j : Fin P.layers`:
`weakLayerFailureProb P j H_j S_g sRand ω hSS` is at most
`(1 - touchedFraction H_j ω S_g) * (1 - ω / n_j)^sRand`. -/
theorem weakLayerFailureProb_le (P : CMTLayout) (j : Fin P.layers)
    {ρ : Type*} {F : Type*} [Zero F] [DecidableEq F]
    (H_j : Matrix ρ (Fin (P.layerLen j)) F) (S_g : Finset (Fin (P.layerLen j)))
    (sRand ω : ℕ) (hSS : (stoppingSetsOfWeight H_j ω).Nonempty) :
    weakLayerFailureProb P j H_j S_g sRand ω hSS ≤
      (1 - touchedFraction H_j ω S_g) * (1 - (ω : ℝ) / (P.layerLen j : ℝ)) ^ sRand := by
  classical
  by_cases hj : j.1 + 1 < P.layers
  · have hn_pos : (0 : ℝ) < (P.layerLen j : ℝ) := by exact_mod_cast P.layerLen_pos j
    have hnb_pos : (0 : ℝ) < (P.nBase : ℝ) := by exact_mod_cast P.nBase_pos
    rw [weakLayerFailureProb_eq]
    have hterm : ∀ ψ ∈ (stoppingSetsOfWeight H_j ω).filter (Disjoint S_g),
        (((missedBaseSet P j ψ).card : ℝ) / (P.nBase : ℝ)) ^ sRand ≤
          (1 - (ω : ℝ) / (P.layerLen j : ℝ)) ^ sRand := fun ψ hψ ↦ by
      have hcardψ : ψ.card = ω := card_eq_of_mem_stoppingSetsOfWeight (Finset.mem_filter.mp hψ).1
      have hω_le : ω ≤ P.layerLen j := hcardψ ▸ (by simpa using Finset.card_le_univ ψ)
      have himg_sub : P.merkleLayerImage j (missedBaseSet P j ψ) ⊆ Finset.univ \ ψ := by
        intro v hv; obtain ⟨i, hi, hv_mem⟩ := Finset.mem_biUnion.mp hv
        have hdisj : Disjoint (layerCheckedAt P j i) ψ := (Finset.mem_filter.mp hi).2
        rw [layerCheckedAt_lt P hj i, Finset.disjoint_left] at hdisj
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hdisj hv_mem⟩
      have himg_card : (P.merkleLayerImage j (missedBaseSet P j ψ)).card ≤ P.layerLen j - ω :=
        (Finset.card_le_card himg_sub).trans_eq (by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ ψ), Finset.card_univ,
            Fintype.card_fin, hcardψ])
      have hcov : (missedBaseSet P j ψ).card * P.layerLen j ≤ P.nBase * (P.layerLen j - ω) :=
        (P.aced_merkle_coverage_layer j (missedBaseSet P j ψ)).trans
          (Nat.mul_le_mul_left P.nBase himg_card)
      have hfrac : ((missedBaseSet P j ψ).card : ℝ) / (P.nBase : ℝ) ≤
          1 - (ω : ℝ) / (P.layerLen j : ℝ) := by
        rw [div_le_iff₀ hnb_pos]
        have hcov_r : ((missedBaseSet P j ψ).card : ℝ) * (P.layerLen j : ℝ) ≤
            (P.nBase : ℝ) * ((P.layerLen j : ℝ) - (ω : ℝ)) := by
          have := (Nat.cast_le (α := ℝ)).mpr hcov
          push_cast [Nat.cast_sub hω_le] at this; exact this
        exact ((le_div_iff₀ hn_pos).mpr hcov_r).trans_eq (by field_simp [hn_pos.ne'])
      exact pow_le_pow_left₀ (by positivity) hfrac sRand
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
        card_disjoint_div_one_sub_touchedFraction H_j ω S_g hSS])
  · exact (weakLayerFailureProb_last_eq P (by omega) H_j S_g sRand ω hSS).le

/-- Deterministic layer-`j` greedy samples `S^{(sDet, j)}_{greedy}` collected when light nodes
request the first `sDet` base-layer coded symbols. -/
def greedyLayerSamples (P : CMTLayout) (sDet : ℕ) (j : Fin P.layers) :
    Finset (Fin (P.layerLen j)) :=
  layerCollected P j (Finset.univ.filter fun i : Fin P.nBase ↦ i.1 < sDet)

/-- Definitional expansion of `greedyLayerSamples`. -/
theorem greedyLayerSamples_def (P : CMTLayout) (sDet : ℕ) (j : Fin P.layers) :
    greedyLayerSamples P sDet j =
      layerCollected P j (Finset.univ.filter fun i : Fin P.nBase ↦ i.1 < sDet) := rfl

/-- At an intermediate layer `j.1 + 1 < P.layers`, `greedyLayerSamples` equals
`P.merkleLayerImage j (Finset.univ.filter fun i : Fin P.nBase ↦ i.1 < sDet)`. -/
theorem greedyLayerSamples_lt (P : CMTLayout) {j : Fin P.layers} (hj : j.1 + 1 < P.layers)
    (sDet : ℕ) :
    greedyLayerSamples P sDet j =
      P.merkleLayerImage j (Finset.univ.filter fun i : Fin P.nBase ↦ i.1 < sDet) :=
  layerCollected_lt P hj _

/-- At the base layer `j.1 + 1 = P.layers`, `greedyLayerSamples` consists of the first `sDet`
base-layer indices. -/
theorem greedyLayerSamples_last (P : CMTLayout) {j : Fin P.layers} (hj : j.1 + 1 = P.layers)
    (sDet : ℕ) :
    greedyLayerSamples P sDet j = Finset.univ.filter (fun v : Fin (P.layerLen j) ↦ v.1 < sDet) := by
  ext v
  simp only [greedyLayerSamples_def, layerCollected_def, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_univ, true_and, layerCheckedAt_last P hj, Finset.mem_singleton]
  exact ⟨fun ⟨i, hi, hvi⟩ ↦ hvi ▸ hi,
    fun hv ↦ ⟨⟨v.1, (P.layerLen_of_succ_eq hj) ▸ v.2⟩, hv, by ext; rfl⟩⟩

/-- Under column alignment `alignLayerPerm P j (greedyOrderPerm H_j gMin gMax)`, intermediate-layer
`greedyLayerSamples` coincide with `greedySet` of the same cardinality. -/
theorem greedyLayerSamples_align_lt {ρ F : Type*} [Zero F] [Fintype ρ] [DecidableEq ρ]
    (P : CMTLayout) {j : Fin P.layers} (hj : j.1 + 1 < P.layers)
    (H_j : Matrix ρ (Fin (P.layerLen j)) F) (gMin gMax sDet : ℕ) (hs : sDet ≤ P.nBase) :
    (greedyLayerSamples P sDet j).image (alignLayerPerm P j (greedyOrderPerm H_j gMin gMax)) =
      greedySet H_j gMin gMax (greedyLayerSamples P sDet j).card := by
  rw [greedyLayerSamples_lt P hj sDet]
  exact alignLayerPerm_greedyOrderPerm_prefix P j H_j gMin gMax hs

/-- Under base-layer greedy ordering `greedyOrderPerm H_last gMin gMax`, base-layer
`greedyLayerSamples` coincide with `greedySet` of size `sDet`. -/
theorem greedyLayerSamples_align_last {ρ F : Type*} [Zero F] [Fintype ρ] [DecidableEq ρ]
    (P : CMTLayout) {j : Fin P.layers} (hj : j.1 + 1 = P.layers)
    (H_j : Matrix ρ (Fin (P.layerLen j)) F) (gMin gMax sDet : ℕ) (hs : sDet ≤ P.nBase) :
    (greedyLayerSamples P sDet j).image (greedyOrderPerm H_j gMin gMax) =
      greedySet H_j gMin gMax sDet := by
  rw [greedyLayerSamples_last P hj sDet]
  exact greedyOrderPerm_image_lt H_j gMin gMax sDet (P.layerLen_of_succ_eq hj ▸ hs)

end WeakLayerFailure

end Papers.arxiv_2108_13332
