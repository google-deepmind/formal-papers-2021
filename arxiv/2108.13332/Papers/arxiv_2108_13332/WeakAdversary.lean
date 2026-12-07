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

public import PaperLib.InformationTheory.Coding.TannerGraph
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sym
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Weak-Adversary Greedy Sampling for LDPC Codes

Formalization of Section III (up to Remark 2; excluding Section III-B EC-PEG) of Mitra–Tauz–Dolecek
(`arXiv:2108.13332v3`) under standard Lean axioms:
1. **Distributions**: `stoppingSetsOfWeight`, `IsTannerCycleEdgeSet`, `cyclesOfLength`,
   `vnTouchesCycle`, `vnStoppingSetDist` ($ss^\kappa_i$), `vnCycleDist` ($\zeta^g_v$),
   `touchedFraction` ($\tau(S, \kappa)$).
2. **Weak-adversary lower bound**: `weakFailureProb`, `weakFailureProb_eq_prod_prob`, `tauMax`,
   `weakFailureProb_ge_one_sub_tauMax`, `exists_optimal_subset_weakFailureProb_eq`.
3. **Greedy sampling & overall strategy**: `purgeVNs`, `greedySetOrder`, `greedySet`,
   `greedyOrderPerm`, `overallGreedyFailureProb`, `overallGreedyFailureProb_eq`,
   `overallGreedyFailureProb_le`, `remark2_omegaMin_claim_counterexample`.

## Main declarations

- `Papers.arxiv_2108_13332.stoppingSetsOfWeight`, `IsTannerCycleEdgeSet`, `cyclesOfLength`,
  `vnTouchesCycle`, `vnStoppingSetDist`, `vnCycleDist`, `touchedFraction`.
- `Papers.arxiv_2108_13332.weakFailureProb`, `weakFailureProb_eq_prod_prob`, `tauMax`,
  `weakFailureProb_ge_one_sub_tauMax`, `exists_optimal_subset_weakFailureProb_eq`.
- `Papers.arxiv_2108_13332.purgeVNs`, `greedySetOrder`, `greedySet`, `greedyOrderPerm`,
  `weakFailureProb_greedySet_eq`, `overallGreedyFailureProb`, `overallGreedyFailureProb_eq`,
  `overallGreedyFailureProb_le`, `remark2_omegaMin_claim_counterexample`.

## Source correspondence

- `ms.tex`:
  - Section III, Definition 1:
    `stoppingSetsOfWeight`, `cyclesOfLength`, `vnStoppingSetDist`, `vnCycleDist`,
    `touchedFraction`.
  - Section III, Lemma 1: `weakFailureProb`, `weakFailureProb_eq_prod_prob`,
    `tauMax`, `weakFailureProb_ge_one_sub_tauMax`, `exists_optimal_subset_weakFailureProb_eq`.
  - Section III, Algorithm 1: `purgeVNs`, `greedySetOrder`, `greedySet`,
    `greedyOrderPerm`, `weakFailureProb_greedySet_eq`.
  - Section III, Remark 2: `overallGreedyFailureProb`,
    `overallGreedyFailureProb_eq`, `overallGreedyFailureProb_le`.

See `Papers/arxiv_2108_13332/README.md#formalization-notes` for details on Remark 2.
-/

public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2108_13332

open InformationTheory

/-! ### 1. Stopping Sets, Tanner-Graph Cycles, and VN Distributions -/

section Distributions

variable {ρ ι F : Type*}

/-- The finset of all stopping sets of `H` of cardinality `κ`. -/
noncomputable def stoppingSetsOfWeight [Zero F] [DecidableEq F] [Fintype ι]
    (H : Matrix ρ ι F) (κ : ℕ) : Finset (Finset ι) :=
  @Finset.filter _ (IsStoppingSet H) (Classical.decPred _) (Finset.univ.powersetCard κ)

/-- Definitional expansion of `stoppingSetsOfWeight`. -/
theorem stoppingSetsOfWeight_def [Zero F] [DecidableEq F] [Fintype ι]
    (H : Matrix ρ ι F) (κ : ℕ) : stoppingSetsOfWeight H κ = @Finset.filter _
      (IsStoppingSet H) (Classical.decPred _) (Finset.univ.powersetCard κ) := by rfl

/-- Membership characterization for `stoppingSetsOfWeight`. -/
@[simp, grind =] theorem mem_stoppingSetsOfWeight_iff [Zero F] [DecidableEq F] [Fintype ι]
    (H : Matrix ρ ι F) (κ : ℕ) (ψ : Finset ι) :
    ψ ∈ stoppingSetsOfWeight H κ ↔ IsStoppingSet H ψ ∧ ψ.card = κ := by
  classical
  rw [stoppingSetsOfWeight_def, Finset.mem_filter, Finset.mem_powersetCard, and_comm]
  simp [Finset.subset_univ]

/-- Any member of `stoppingSetsOfWeight H κ` is a stopping set of `H`. -/
theorem isStoppingSet_of_mem_stoppingSetsOfWeight [Zero F] [DecidableEq F] [Fintype ι]
    {H : Matrix ρ ι F} {κ : ℕ} {ψ : Finset ι} (hψ : ψ ∈ stoppingSetsOfWeight H κ) :
    IsStoppingSet H ψ := ((mem_stoppingSetsOfWeight_iff H κ ψ).mp hψ).1

/-- Any member of `stoppingSetsOfWeight H κ` has cardinality `κ`. -/
theorem card_eq_of_mem_stoppingSetsOfWeight [Zero F] [DecidableEq F] [Fintype ι]
    {H : Matrix ρ ι F} {κ : ℕ} {ψ : Finset ι} (hψ : ψ ∈ stoppingSetsOfWeight H κ) :
    ψ.card = κ := ((mem_stoppingSetsOfWeight_iff H κ ψ).mp hψ).2

/-- Nonemptiness of `stoppingSetsOfWeight H κ` yields `0 < κ`, `κ ≤ |ι|`, and `Nonempty ι`. -/
theorem nonempty_props_of_stoppingSetsOfWeight [Zero F] [DecidableEq F] [Fintype ι]
    {H : Matrix ρ ι F} {κ : ℕ} (hSS : (stoppingSetsOfWeight H κ).Nonempty) :
    0 < κ ∧ κ ≤ Fintype.card ι ∧ Nonempty ι := by
  obtain ⟨ψ, hψ⟩ := hSS
  obtain ⟨hstop, hcard⟩ := (mem_stoppingSetsOfWeight_iff H κ ψ).mp hψ
  obtain ⟨v, _⟩ := hstop.nonempty
  exact ⟨hcard ▸ Finset.card_pos.mpr hstop.nonempty, hcard ▸ Finset.card_le_univ ψ, ⟨v⟩⟩

/-- Predicate characterizing `E` as the edge finset of a `g`-cycle in `tannerGraph H`. -/
def IsTannerCycleEdgeSet [Zero F] [DecidableEq ρ] [DecidableEq ι]
    (H : Matrix ρ ι F) (g : ℕ) (E : Finset (Sym2 (ι ⊕ ρ))) : Prop :=
  ∃ (a : ι ⊕ ρ) (w : (tannerGraph H).Walk a a),
    w.IsCycle ∧ w.length = g ∧ w.edges.toFinset = E

/-- Definitional expansion of `IsTannerCycleEdgeSet`. -/
theorem isTannerCycleEdgeSet_def [Zero F] [DecidableEq ρ] [DecidableEq ι]
    (H : Matrix ρ ι F) (g : ℕ) (E : Finset (Sym2 (ι ⊕ ρ))) : IsTannerCycleEdgeSet H g E =
      (∃ (a : ι ⊕ ρ) (w : (tannerGraph H).Walk a a),
        w.IsCycle ∧ w.length = g ∧ w.edges.toFinset = E) := by rfl

/-- The finset of unordered `g`-cycles (as edge sets) in the Tanner graph of `H`. -/
noncomputable def cyclesOfLength [Zero F] [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι]
    (H : Matrix ρ ι F) (g : ℕ) : Finset (Finset (Sym2 (ι ⊕ ρ))) :=
  @Finset.filter _ (IsTannerCycleEdgeSet H g) (Classical.decPred _)
    ((Finset.univ : Finset (Sym2 (ι ⊕ ρ))).powersetCard g)

/-- Definitional expansion of `cyclesOfLength`. -/
theorem cyclesOfLength_def [Zero F] [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι]
    (H : Matrix ρ ι F) (g : ℕ) : cyclesOfLength H g = @Finset.filter _
      (IsTannerCycleEdgeSet H g) (Classical.decPred _)
      ((Finset.univ : Finset (Sym2 (ι ⊕ ρ))).powersetCard g) := by rfl

/-- Membership characterization for `cyclesOfLength`. -/
@[simp, grind =] theorem mem_cyclesOfLength_iff [Zero F] [Fintype ρ] [DecidableEq ρ] [Fintype ι]
    [DecidableEq ι] (H : Matrix ρ ι F) (g : ℕ) (E : Finset (Sym2 (ι ⊕ ρ))) :
    E ∈ cyclesOfLength H g ↔ IsTannerCycleEdgeSet H g E := by
  classical
  rw [cyclesOfLength_def, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨Finset.subset_univ E, ?_⟩, h⟩⟩
  rcases h with ⟨a, w, hw, hlen, rfl⟩
  rw [List.toFinset_card_of_nodup hw.edges_nodup, SimpleGraph.Walk.length_edges, hlen]

/-- A variable node `v` touches edge set `E` when `.inl v` is an endpoint of some edge in `E`. -/
def vnTouchesCycle (v : ι) (E : Finset (Sym2 (ι ⊕ ρ))) : Prop := ∃ e ∈ E, (.inl v : ι ⊕ ρ) ∈ e

/-- Definitional expansion of `vnTouchesCycle`. -/
theorem vnTouchesCycle_def (v : ι) (E : Finset (Sym2 (ι ⊕ ρ))) :
    vnTouchesCycle v E = (∃ e ∈ E, (.inl v : ι ⊕ ρ) ∈ e) := by rfl

/-- A variable node `v` touches the edge finset of a cycle `w` iff `.inl v` lies in `w.support`. -/
theorem vnTouchesCycle_iff_mem_support [Zero F] [DecidableEq ρ] [DecidableEq ι]
    {H : Matrix ρ ι F} {a : ι ⊕ ρ} {w : (tannerGraph H).Walk a a}
    (hw : w.IsCycle) (v : ι) : vnTouchesCycle v w.edges.toFinset ↔ Sum.inl v ∈ w.support := by
  rw [vnTouchesCycle_def, SimpleGraph.Walk.mem_support_iff_exists_mem_edges_of_not_nil hw.not_nil]
  exact exists_congr fun e ↦ by rw [List.mem_toFinset]

private lemma card_filter_div_le_one {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] : ((s.filter p).card : ℝ) / (s.card : ℝ) ≤ 1 := by
  by_cases h0 : (s.card : ℝ) = 0
  · simp [h0]
  · rw [div_le_one (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0))]
    exact_mod_cast Finset.card_filter_le s p

/-- The fraction $ss^\kappa_i$ of weight-`κ` stopping sets of `H` containing variable node `i`. -/
noncomputable def vnStoppingSetDist [Zero F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    (H : Matrix ρ ι F) (κ : ℕ) (i : ι) : ℝ :=
  (((stoppingSetsOfWeight H κ).filter (fun ψ ↦ i ∈ ψ)).card : ℝ) /
    ((stoppingSetsOfWeight H κ).card : ℝ)

/-- Definitional expansion of `vnStoppingSetDist`. -/
theorem vnStoppingSetDist_def [Zero F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    (H : Matrix ρ ι F) (κ : ℕ) (i : ι) : vnStoppingSetDist H κ i =
      (((stoppingSetsOfWeight H κ).filter (fun ψ ↦ i ∈ ψ)).card : ℝ) /
        ((stoppingSetsOfWeight H κ).card : ℝ) := by rfl

/-- Nonnegativity of `vnStoppingSetDist`. -/
theorem vnStoppingSetDist_nonneg [Zero F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    (H : Matrix ρ ι F) (κ : ℕ) (i : ι) : 0 ≤ vnStoppingSetDist H κ i := by
  rw [vnStoppingSetDist_def]; positivity

/-- Upper bound `vnStoppingSetDist H κ i ≤ 1`. -/
theorem vnStoppingSetDist_le_one [Zero F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    (H : Matrix ρ ι F) (κ : ℕ) (i : ι) : vnStoppingSetDist H κ i ≤ 1 := card_filter_div_le_one _ _

/-- The fraction $\zeta^g_v$ of `g`-cycles of `H` touched by variable node `v`. -/
noncomputable def vnCycleDist [Zero F] [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι]
    (H : Matrix ρ ι F) (g : ℕ) (v : ι) : ℝ :=
  ((@Finset.filter _ (vnTouchesCycle v) (Classical.decPred _) (cyclesOfLength H g)).card : ℝ) /
    ((cyclesOfLength H g).card : ℝ)

/-- Definitional expansion of `vnCycleDist`. -/
theorem vnCycleDist_def [Zero F] [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι]
    (H : Matrix ρ ι F) (g : ℕ) (v : ι) : vnCycleDist H g v =
      ((@Finset.filter _ (vnTouchesCycle v) (Classical.decPred _)
        (cyclesOfLength H g)).card : ℝ) / ((cyclesOfLength H g).card : ℝ) := by rfl

/-- Nonnegativity of `vnCycleDist`. -/
theorem vnCycleDist_nonneg [Zero F] [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι]
    (H : Matrix ρ ι F) (g : ℕ) (v : ι) : 0 ≤ vnCycleDist H g v := by
  rw [vnCycleDist_def]; positivity

/-- Upper bound `vnCycleDist H g v ≤ 1`. -/
theorem vnCycleDist_le_one [Zero F] [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι]
    (H : Matrix ρ ι F) (g : ℕ) (v : ι) : vnCycleDist H g v ≤ 1 :=
  @card_filter_div_le_one _ (cyclesOfLength H g) (vnTouchesCycle v) (Classical.decPred _)

/-- The fraction $\tau(S, \kappa)$ of weight-`κ` stopping sets of `H` touched by `S`. -/
noncomputable def touchedFraction [Zero F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    (H : Matrix ρ ι F) (κ : ℕ) (S : Finset ι) : ℝ :=
  (((stoppingSetsOfWeight H κ).filter (fun ψ ↦ ¬ Disjoint S ψ)).card : ℝ) /
    ((stoppingSetsOfWeight H κ).card : ℝ)

/-- Definitional expansion of `touchedFraction`. -/
theorem touchedFraction_def [Zero F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    (H : Matrix ρ ι F) (κ : ℕ) (S : Finset ι) : touchedFraction H κ S =
      (((stoppingSetsOfWeight H κ).filter (fun ψ ↦ ¬ Disjoint S ψ)).card : ℝ) /
        ((stoppingSetsOfWeight H κ).card : ℝ) := by rfl

/-- Nonnegativity of `touchedFraction`. -/
theorem touchedFraction_nonneg [Zero F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    (H : Matrix ρ ι F) (κ : ℕ) (S : Finset ι) : 0 ≤ touchedFraction H κ S := by
  rw [touchedFraction_def]; positivity

/-- Upper bound `touchedFraction H κ S ≤ 1`. -/
theorem touchedFraction_le_one [Zero F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    (H : Matrix ρ ι F) (κ : ℕ) (S : Finset ι) : touchedFraction H κ S ≤ 1 :=
  card_filter_div_le_one _ _

/-- The empty subset touches zero stopping sets. -/
@[simp] theorem touchedFraction_empty [Zero F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    (H : Matrix ρ ι F) (κ : ℕ) : touchedFraction H κ ∅ = 0 := by simp [touchedFraction_def]

/-- Selecting all variable nodes touches every weight-`κ` stopping set when nonempty. -/
theorem touchedFraction_univ [Zero F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    {H : Matrix ρ ι F} {κ : ℕ} (hSS : (stoppingSetsOfWeight H κ).Nonempty) :
    touchedFraction H κ Finset.univ = 1 := by
  rw [touchedFraction_def]
  have hfilt : (stoppingSetsOfWeight H κ).filter (fun ψ ↦ ¬ Disjoint Finset.univ ψ) =
      stoppingSetsOfWeight H κ := by
    ext ψ; simp only [Finset.mem_filter, Finset.disjoint_left, Finset.mem_univ, true_implies,
      not_forall, Classical.not_not, and_iff_left_iff_imp]
    exact fun hψ ↦ (isStoppingSet_of_mem_stoppingSetsOfWeight hψ).nonempty
  rw [hfilt, div_self (by exact_mod_cast hSS.card_pos.ne')]

/-- Monotonicity of `touchedFraction` under subset inclusion. -/
theorem touchedFraction_mono [Zero F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    (H : Matrix ρ ι F) (κ : ℕ) {S T : Finset ι} (hST : S ⊆ T) :
    touchedFraction H κ S ≤ touchedFraction H κ T := by
  rw [touchedFraction_def, touchedFraction_def]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun ψ hψ ↦ ?_))
    (Nat.cast_nonneg _)
  simp only [Finset.mem_filter] at hψ ⊢; exact ⟨hψ.1, fun hd ↦ hψ.2 (hd.mono_left hST)⟩

/-- The singleton touched fraction agrees with the VN stopping-set distribution. -/
theorem vnStoppingSetDist_eq_touchedFraction_singleton [Zero F] [DecidableEq F] [Fintype ι]
    [DecidableEq ι] (H : Matrix ρ ι F) (κ : ℕ) (i : ι) :
    vnStoppingSetDist H κ i = touchedFraction H κ {i} := by
  rw [vnStoppingSetDist_def, touchedFraction_def]
  have hfilt : (stoppingSetsOfWeight H κ).filter (fun ψ ↦ i ∈ ψ) =
      (stoppingSetsOfWeight H κ).filter (fun ψ ↦ ¬ Disjoint {i} ψ) := by
    ext ψ; simp [Finset.disjoint_singleton_left]
  rw [hfilt]

private lemma card_stoppingSets_filter_submatrix [Zero F] [DecidableEq F] [Fintype ι]
    {ι' : Type*} [Fintype ι'] (H : Matrix ρ ι F) (e : ι' ≃ ι) (κ : ℕ)
    (P' : Finset ι' → Prop) (P : Finset ι → Prop)
    (hP : ∀ ψ : Finset ι', P' ψ ↔ P (ψ.map e.toEmbedding)) :
    (@Finset.filter _ P' (Classical.decPred _)
        (stoppingSetsOfWeight (H.submatrix id e) κ)).card =
      (@Finset.filter _ P (Classical.decPred _) (stoppingSetsOfWeight H κ)).card := by
  classical
  refine Finset.card_bij (fun ψ _ ↦ ψ.map e.toEmbedding) ?_ ?_ ?_
  · intro ψ hψ; rw [Finset.mem_filter] at hψ ⊢
    obtain ⟨hstop, hcard⟩ := (mem_stoppingSetsOfWeight_iff _ _ _).mp hψ.1
    exact ⟨(mem_stoppingSetsOfWeight_iff _ _ _).mpr
      ⟨(isStoppingSet_submatrix_map_iff H e ψ).mp hstop, by simpa using hcard⟩,
      (hP ψ).mp hψ.2⟩
  · intro a _ b _ hab; ext x; simpa using congrArg (e x ∈ ·) hab
  · intro ψ hψ; rw [Finset.mem_filter] at hψ
    obtain ⟨hstop, hcard⟩ := (mem_stoppingSetsOfWeight_iff _ _ _).mp hψ.1
    have hback : (ψ.map e.symm.toEmbedding).map e.toEmbedding = ψ := by ext x; simp
    refine ⟨ψ.map e.symm.toEmbedding, Finset.mem_filter.mpr
      ⟨(mem_stoppingSetsOfWeight_iff _ _ _).mpr ⟨(isStoppingSet_submatrix_map_iff H e _).mpr
        (by simpa [Finset.map_map] using hstop), by simpa using hcard⟩,
        (hP _).mpr (hback.symm ▸ hψ.2)⟩, hback⟩

/-- Column permutation invariance of `touchedFraction`. -/
theorem touchedFraction_submatrix [Zero F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (H : Matrix ρ ι F) (e : ι' ≃ ι) (κ : ℕ)
    (S : Finset ι') :
    touchedFraction (H.submatrix id e) κ S = touchedFraction H κ (S.map e.toEmbedding) := by
  classical
  rw [touchedFraction_def, touchedFraction_def]
  have hc1 := card_stoppingSets_filter_submatrix H e κ (fun ψ ↦ ¬ Disjoint S ψ)
    (fun ψ ↦ ¬ Disjoint (S.map e.toEmbedding) ψ) (fun ψ ↦ by simp [Finset.disjoint_map])
  have hc2 := card_stoppingSets_filter_submatrix H e κ (fun _ ↦ True) (fun _ ↦ True)
    (fun _ ↦ Iff.rfl)
  simp only [Finset.filter_true] at hc2
  convert congrArg₂ (fun a b : ℕ ↦ (a : ℝ) / (b : ℝ)) hc1 hc2

end Distributions

/-! ### 2. Uniform/Product PMFs and Weak-Adversary Lower Bound -/

section WeakLowerBound

/-- Uniform `PMF` over a nonempty finite set `s : Finset α`. -/
noncomputable def uniformFinsetPMF {α : Type*} [DecidableEq α] (s : Finset α) (hs : s.Nonempty) :
    PMF α :=
  PMF.ofFinset (fun a ↦ if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) s
    (by
      have hne : (s.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
      calc ∑ a ∈ s, (if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0)
            = ∑ _a ∈ s, (s.card : ℝ≥0∞)⁻¹ :=
              Finset.sum_congr rfl fun a ha ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h ha)
        _ = (s.card : ℝ≥0∞) * (s.card : ℝ≥0∞)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = 1 := ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top _))
    (fun a ha ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (ha h))

/-- Pointwise mass of `uniformFinsetPMF`. -/
@[simp, grind =] theorem uniformFinsetPMF_apply {α : Type*} [DecidableEq α] (s : Finset α)
    (hs : s.Nonempty) (a : α) :
    uniformFinsetPMF s hs a = if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 := by rfl

/-- Outer measure of a set under `uniformFinsetPMF`. -/
theorem toOuterMeasure_uniformFinsetPMF_apply {α : Type*} [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) (t : Set α) : (uniformFinsetPMF s hs).toOuterMeasure t =
      ((@Finset.filter _ (· ∈ t) (Classical.decPred _) s).card : ℝ≥0∞) / (s.card : ℝ≥0∞) := by
  classical
  rw [uniformFinsetPMF, PMF.toOuterMeasure_ofFinset_apply,
    tsum_eq_sum (s := s) fun x hx ↦ by simp [hx]]
  calc ∑ x ∈ s, t.indicator (fun a ↦ if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) x
        = ∑ x ∈ s, if x ∈ t then (s.card : ℝ≥0∞)⁻¹ else 0 :=
          Finset.sum_congr rfl fun x hx ↦ by by_cases hxt : x ∈ t <;> simp [Set.indicator, hxt, hx]
    _ = ∑ _x ∈ s.filter (· ∈ t), (s.card : ℝ≥0∞)⁻¹ := by rw [← Finset.sum_filter]
    _ = ((s.filter (· ∈ t)).card : ℝ≥0∞) / (s.card : ℝ≥0∞) := by
      rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Product of two probability mass functions. -/
noncomputable def prodPMF {α β : Type*} (μ : PMF α) (ν : PMF β) : PMF (α × β) :=
  μ.bind fun a ↦ ν.map fun b ↦ (a, b)

/-- Pointwise mass of `prodPMF`. -/
@[simp, grind =] theorem prodPMF_apply {α β : Type*} (μ : PMF α) (ν : PMF β) (p : α × β) :
    prodPMF μ ν p = μ p.1 * ν p.2 := by
  classical
  rw [prodPMF, PMF.bind_apply]
  have hinner : ∀ a : α, (ν.map fun b ↦ (a, b)) p = if a = p.1 then ν p.2 else 0 := fun a ↦ by
    rw [PMF.map_apply]
    by_cases ha : a = p.1
    · subst ha; rw [tsum_eq_single p.2]
      · simp
      · intro b hb; split_ifs with heq
        · exact False.elim (hb (congrArg Prod.snd heq).symm)
        · rfl
    · rw [show (if a = p.1 then ν p.2 else 0) = 0 by simp [ha], tsum_eq_zero_iff]
      intro b; split_ifs with heq
      · exact False.elim (ha (congrArg Prod.fst heq).symm)
      · rfl
  simp_rw [hinner]; rw [tsum_eq_single p.1]; · simp
  · intro a ha; simp [ha]

/-- Outer measure of an event under `prodPMF`. -/
theorem toOuterMeasure_prodPMF_apply {α β : Type*} (μ : PMF α) (ν : PMF β) (S : Set (α × β)) :
    (prodPMF μ ν).toOuterMeasure S = ∑' a, μ a * ν.toOuterMeasure {b | (a, b) ∈ S} := by
  rw [prodPMF, PMF.toOuterMeasure_bind_apply]
  exact tsum_congr fun a ↦ by rw [PMF.toOuterMeasure_map_apply]; rfl

/-- `k`-fold i.i.d. product `PMF` over `Fin k → α` from a single distribution `q : PMF α`. -/
noncomputable def iidPMF {α : Type*} (q : PMF α) : (k : ℕ) → PMF (Fin k → α)
  | 0 => PMF.pure Fin.elim0
  | k + 1 => q.bind fun x₀ ↦ (iidPMF q k).map (Fin.cons x₀)

/-- Pointwise mass of `iidPMF`. -/
theorem iidPMF_apply {α : Type*} (q : PMF α) :
    ∀ (k : ℕ) (w : Fin k → α), iidPMF q k w = ∏ i : Fin k, q (w i)
  | 0, w => by have hw : w = Fin.elim0 := Subsingleton.elim w Fin.elim0; subst hw; simp [iidPMF]
  | k + 1, w => by
    classical
    rw [iidPMF, PMF.bind_apply]
    have hmap : ∀ x₀ : α, ((iidPMF q k).map (Fin.cons x₀)) w =
        if x₀ = w 0 then iidPMF q k (fun i ↦ w i.succ) else 0 := fun x₀ ↦ by
      rw [PMF.map_apply]
      by_cases hx : x₀ = w 0
      · subst hx; rw [tsum_eq_single (fun i ↦ w i.succ)]
        · simp only [↓reduceIte]
          have hweq : w = Fin.cons (w 0) (fun i ↦ w i.succ) := funext fun i ↦ by
            cases i using Fin.cases with | zero => rfl | succ j => rfl
          split_ifs
          · rfl
        · intro y hy; split_ifs with heq
          · exact False.elim (hy (funext fun i ↦ by simpa using congrFun heq i.succ).symm)
          · rfl
      · rw [show (if x₀ = w 0 then iidPMF q k (fun i ↦ w i.succ) else 0) = 0 by simp [hx],
          tsum_eq_zero_iff]
        intro y; split_ifs with heq
        · have h0 : x₀ = w 0 := by simpa using (congrFun heq 0).symm
          exact False.elim (hx h0)
        · rfl
    simp_rw [hmap]; rw [tsum_eq_single (w 0)]
    · simp [iidPMF_apply q k, Fin.prod_univ_succ]
    · intro x₀ hx₀; simp [hx₀]

/-- Independence factorization for avoiding a set `ψ : Finset α` across `k` i.i.d. draws. -/
theorem toOuterMeasure_iidPMF_forall_notMem {α : Type*} (q : PMF α) (ψ : Finset α) :
    ∀ k : ℕ, (iidPMF q k).toOuterMeasure {w : Fin k → α | ∀ t : Fin k, w t ∉ ψ} =
      (q.toOuterMeasure {x : α | x ∉ ψ}) ^ k
  | 0 => by
    rw [iidPMF, PMF.toOuterMeasure_pure_apply]
    simp
  | k + 1 => by
    classical
    rw [iidPMF, PMF.toOuterMeasure_bind_apply]
    have hstep : ∀ x₀ : α, ((iidPMF q k).map (Fin.cons x₀)).toOuterMeasure
        {w : Fin (k + 1) → α | ∀ t : Fin (k + 1), w t ∉ ψ} =
        if x₀ ∉ ψ then (iidPMF q k).toOuterMeasure {y : Fin k → α | ∀ t : Fin k, y t ∉ ψ}
        else 0 := fun x₀ ↦ by
      rw [PMF.toOuterMeasure_map_apply]
      by_cases hx : x₀ ∈ ψ
      · have hpre : (Fin.cons x₀ ⁻¹' {w : Fin (k + 1) → α | ∀ t, w t ∉ ψ}) = ∅ := by
          ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h ↦ h 0 (by simpa using hx)
        simp [hx, hpre]
      · have hpre : (Fin.cons x₀ ⁻¹' {w : Fin (k + 1) → α | ∀ t, w t ∉ ψ}) =
            {y : Fin k → α | ∀ t : Fin k, y t ∉ ψ} := by
          ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
          refine ⟨fun h t ↦ by simpa using h t.succ, fun h t ↦ ?_⟩
          cases t using Fin.cases with | zero => simpa using hx | succ j => simpa using h j
        simp [hx, hpre]
    have hind : ∀ x₀ : α, q x₀ * ((iidPMF q k).map (Fin.cons x₀)).toOuterMeasure
        {w : Fin (k + 1) → α | ∀ t : Fin (k + 1), w t ∉ ψ} =
        ({x : α | x ∉ ψ}.indicator q x₀) *
          (iidPMF q k).toOuterMeasure {y : Fin k → α | ∀ t : Fin k, y t ∉ ψ} := fun x₀ ↦ by
      rw [hstep]; by_cases hx : x₀ ∈ ψ <;> simp [Set.indicator, hx]
    simp_rw [hind, ENNReal.tsum_mul_right, ← PMF.toOuterMeasure_apply,
      toOuterMeasure_iidPMF_forall_notMem q ψ k, pow_succ']

section FailureProb

variable {ρ ι F : Type*} [Zero F] [DecidableEq F] [Fintype ι] [DecidableEq ι]

private lemma card_disjoint_div_eq_one_sub_touchedFraction (H : Matrix ρ ι F) (κ : ℕ)
    (S : Finset ι) (hSS : (stoppingSetsOfWeight H κ).Nonempty) :
    (((stoppingSetsOfWeight H κ).filter (Disjoint S)).card : ℝ) /
      ((stoppingSetsOfWeight H κ).card : ℝ) = 1 - touchedFraction H κ S := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := stoppingSetsOfWeight H κ)
    (fun ψ ↦ Disjoint S ψ)
  have hcard_pos : (0 : ℝ) < ((stoppingSetsOfWeight H κ).card : ℝ) := by exact_mod_cast hSS.card_pos
  have hreal : (((stoppingSetsOfWeight H κ).filter (Disjoint S)).card : ℝ) +
      (((stoppingSetsOfWeight H κ).filter (fun ψ ↦ ¬ Disjoint S ψ)).card : ℝ) =
      ((stoppingSetsOfWeight H κ).card : ℝ) := by exact_mod_cast hsplit
  rw [touchedFraction_def]; field_simp [hcard_pos.ne']; linarith

/-- Weak-adversary light-node failure probability for `μ : PMF (Finset ι)` against a uniformly
hidden weight-`κ` stopping set. -/
noncomputable def weakFailureProb (H : Matrix ρ ι F) (κ : ℕ) (μ : PMF (Finset ι)) : ℝ :=
  ∑ S : Finset ι, (μ S).toReal * (1 - touchedFraction H κ S)

/-- Definitional expansion of `weakFailureProb`. -/
theorem weakFailureProb_def (H : Matrix ρ ι F) (κ : ℕ) (μ : PMF (Finset ι)) :
    weakFailureProb H κ μ = ∑ S : Finset ι, (μ S).toReal * (1 - touchedFraction H κ S) := by rfl

/-- Deterministic sampling of `S` fails with probability `1 - touchedFraction H κ S`. -/
@[simp, grind =] theorem weakFailureProb_pure (H : Matrix ρ ι F) (κ : ℕ) (S : Finset ι) :
    weakFailureProb H κ (PMF.pure S) = 1 - touchedFraction H κ S := by
  rw [weakFailureProb_def, Finset.sum_eq_single S]
  · simp
  · intro T _ hT; simp [PMF.pure_apply_of_ne S T hT]
  · intro hS; exact False.elim (hS (Finset.mem_univ S))

/-- Probabilistic equivalence: `weakFailureProb H κ μ` equals the disjointness probability under
`prodPMF μ (uniformFinsetPMF (stoppingSetsOfWeight H κ) hSS)`. -/
theorem weakFailureProb_eq_prod_prob (H : Matrix ρ ι F) (κ : ℕ) (μ : PMF (Finset ι))
    (hSS : (stoppingSetsOfWeight H κ).Nonempty) : weakFailureProb H κ μ =
      ((prodPMF μ (uniformFinsetPMF (stoppingSetsOfWeight H κ) hSS)).toOuterMeasure
        {p : Finset ι × Finset ι | Disjoint p.1 p.2}).toReal := by
  rw [toOuterMeasure_prodPMF_apply, tsum_fintype, ENNReal.toReal_sum]
  · rw [weakFailureProb_def]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [toOuterMeasure_uniformFinsetPMF_apply]
    have heq_f : (@Finset.filter _ (· ∈ {ψ : Finset ι | Disjoint S ψ}) (Classical.decPred _)
        (stoppingSetsOfWeight H κ)).card = ((stoppingSetsOfWeight H κ).filter (Disjoint S)).card :=
      by congr 1; ext ψ; simp
    have hset : {b : Finset ι | (S, b) ∈ {p : Finset ι × Finset ι | Disjoint p.1 p.2}} =
        {ψ : Finset ι | Disjoint S ψ} := rfl
    symm
    rw [hset, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, heq_f, card_disjoint_div_eq_one_sub_touchedFraction H κ S hSS]
  · intro S _
    refine ENNReal.mul_ne_top (μ.apply_ne_top S) ?_
    rw [toOuterMeasure_uniformFinsetPMF_apply]
    exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by exact_mod_cast hSS.card_pos.ne')

/-- Maximum touched stopping-set fraction over `s`-element subsets (`0` when `s > |ι|`). -/
noncomputable def tauMax (H : Matrix ρ ι F) (κ s : ℕ) : ℝ :=
  if hs : s ≤ Fintype.card ι then
    ((Finset.univ.powersetCard s).image (touchedFraction H κ)).max' (by
      obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
        (by simpa using hs)
      exact ⟨touchedFraction H κ S, Finset.mem_image.mpr ⟨S, by simp [hS], rfl⟩⟩)
  else 0

/-- Definitional expansion of `tauMax`. -/
theorem tauMax_def (H : Matrix ρ ι F) (κ s : ℕ) : tauMax H κ s =
    if hs : s ≤ Fintype.card ι then
      ((Finset.univ.powersetCard s).image (touchedFraction H κ)).max' (by
        obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
          (by simpa using hs)
        exact ⟨touchedFraction H κ S, Finset.mem_image.mpr ⟨S, by simp [hS], rfl⟩⟩)
    else 0 := by rfl

/-- Nonnegativity of `tauMax`. -/
theorem tauMax_nonneg (H : Matrix ρ ι F) (κ s : ℕ) : 0 ≤ tauMax H κ s := by
  rw [tauMax_def]; split_ifs with hs
  · obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
      (by simpa using hs)
    exact (touchedFraction_nonneg H κ S).trans
      (Finset.le_max' _ _ (Finset.mem_image.mpr ⟨S, by simp [hS], rfl⟩))
  · exact le_rfl

/-- Upper bound `tauMax H κ s ≤ 1`. -/
theorem tauMax_le_one (H : Matrix ρ ι F) (κ s : ℕ) : tauMax H κ s ≤ 1 := by
  rw [tauMax_def]; split_ifs
  · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hy; exact touchedFraction_le_one H κ S
  · norm_num

/-- Any subset of cardinality `s` has touched fraction at most `tauMax H κ s`. -/
theorem touchedFraction_le_tauMax_of_card_eq (H : Matrix ρ ι F) (κ : ℕ) {S : Finset ι}
    {s : ℕ} (hS : S.card = s) : touchedFraction H κ S ≤ tauMax H κ s := by
  have hs : s ≤ Fintype.card ι := hS ▸ Finset.card_le_univ S
  rw [tauMax_def]; split_ifs
  exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨S, by simp [hS], rfl⟩)

/-- Any subset of cardinality at most `s` (`s ≤ Fintype.card ι`) has touched fraction at most
`tauMax H κ s`. -/
theorem touchedFraction_le_tauMax_of_card_le (H : Matrix ρ ι F) (κ : ℕ) {S : Finset ι}
    {s : ℕ} (hSs : S.card ≤ s) (hs : s ≤ Fintype.card ι) :
    touchedFraction H κ S ≤ tauMax H κ s := by
  obtain ⟨T, hST, -, hT⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hSs
    (by simpa using hs)
  exact (touchedFraction_mono H κ hST).trans (touchedFraction_le_tauMax_of_card_eq H κ hT)

/-- Minimax lower bound for any `μ : PMF (Finset ι)` supported on subsets of cardinality `≤ s`. -/
theorem weakFailureProb_ge_one_sub_tauMax (H : Matrix ρ ι F) (κ s : ℕ)
    (μ : PMF (Finset ι)) (hμ : ∀ S ∈ μ.support, S.card ≤ s) (hs : s ≤ Fintype.card ι) :
    1 - tauMax H κ s ≤ weakFailureProb H κ μ := by
  rw [weakFailureProb_def]
  have hsum : ∑ S : Finset ι, (μ S).toReal * (1 - tauMax H κ s) ≤
      ∑ S : Finset ι, (μ S).toReal * (1 - touchedFraction H κ S) := by
    refine Finset.sum_le_sum fun S _ ↦ ?_
    by_cases hS : S ∈ μ.support
    · exact mul_le_mul_of_nonneg_left
        (by linarith [touchedFraction_le_tauMax_of_card_le H κ (hμ S hS) hs]) ENNReal.toReal_nonneg
    · have h0 : μ S = 0 := (μ.apply_eq_zero_iff S).mpr hS; simp [h0]
  have hleft : ∑ S : Finset ι, (μ S).toReal * (1 - tauMax H κ s) = 1 - tauMax H κ s := by
    rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  exact hleft ▸ hsum

/-- Joint product-PMF formulation of the weak-adversary lower bound. -/
theorem prod_weakFailureProb_ge_one_sub_tauMax (H : Matrix ρ ι F) (κ s : ℕ)
    (μ : PMF (Finset ι)) (hSS : (stoppingSetsOfWeight H κ).Nonempty)
    (hμ : ∀ S ∈ μ.support, S.card ≤ s) (hs : s ≤ Fintype.card ι) :
    1 - tauMax H κ s ≤ ((prodPMF μ (uniformFinsetPMF (stoppingSetsOfWeight H κ) hSS)).toOuterMeasure
      {p : Finset ι × Finset ι | Disjoint p.1 p.2}).toReal := by
  rw [← weakFailureProb_eq_prod_prob H κ μ hSS]
  exact weakFailureProb_ge_one_sub_tauMax H κ s μ hμ hs

/-- Attainment of the lower bound: there exists `Sopt : Finset ι` of cardinality `s` maximizing
`touchedFraction H κ` and attaining `weakFailureProb H κ (PMF.pure Sopt) = 1 - tauMax H κ s`. -/
theorem exists_optimal_subset_weakFailureProb_eq (H : Matrix ρ ι F) (κ s : ℕ)
    (hs : s ≤ Fintype.card ι) : ∃ Sopt : Finset ι, Sopt.card = s ∧
      (∀ S : Finset ι, S.card = s → touchedFraction H κ S ≤ touchedFraction H κ Sopt) ∧
      touchedFraction H κ Sopt = tauMax H κ s ∧
      weakFailureProb H κ (PMF.pure Sopt) = 1 - tauMax H κ s := by
  have hne : (Finset.univ.powersetCard s : Finset (Finset ι)).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hs)
  obtain ⟨Sopt, hSopt_mem, hSopt_max⟩ :=
    Finset.exists_max_image (Finset.univ.powersetCard s) (touchedFraction H κ) hne
  have hcard : Sopt.card = s := (Finset.mem_powersetCard.mp hSopt_mem).2
  have htau : touchedFraction H κ Sopt = tauMax H κ s := by
    refine le_antisymm (touchedFraction_le_tauMax_of_card_eq H κ hcard) ?_
    rw [tauMax_def]; split_ifs
    refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    obtain ⟨S, hS_mem, rfl⟩ := Finset.mem_image.mp hy; exact hSopt_max S hS_mem
  refine ⟨Sopt, hcard, fun S hS ↦
      hSopt_max S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩),
    htau, by rw [weakFailureProb_pure, htau]⟩

end FailureProb

end WeakLowerBound

/-! ### 3. Greedy Sampling Algorithm and Overall Greedy Strategy -/

section GreedySampling

variable {ρ ι F : Type*}

/-- Purges variable nodes in `S` from `H` by zeroing their columns. -/
def purgeVNs [Zero F] [DecidableEq ι] (H : Matrix ρ ι F) (S : Finset ι) : Matrix ρ ι F :=
  Matrix.of fun c v ↦ if v ∈ S then 0 else H c v

/-- Definitional expansion of `purgeVNs`. -/
theorem purgeVNs_def [Zero F] [DecidableEq ι] (H : Matrix ρ ι F) (S : Finset ι) :
    purgeVNs H S = Matrix.of fun c v ↦ if v ∈ S then 0 else H c v := by rfl

/-- Entrywise evaluation of `purgeVNs`. -/
@[simp, grind =] theorem purgeVNs_apply [Zero F] [DecidableEq ι] (H : Matrix ρ ι F)
    (S : Finset ι) (c : ρ) (v : ι) : purgeVNs H S c v = if v ∈ S then 0 else H c v := by rfl

/-- Zeroing of columns in `S` under `purgeVNs`. -/
theorem purgeVNs_apply_mem [Zero F] [DecidableEq ι] (H : Matrix ρ ι F) {S : Finset ι}
    (c : ρ) {v : ι} (hv : v ∈ S) : purgeVNs H S c v = 0 := by simp [hv]

/-- Preservation of columns outside `S` under `purgeVNs`. -/
theorem purgeVNs_apply_notMem [Zero F] [DecidableEq ι] (H : Matrix ρ ι F) {S : Finset ι}
    (c : ρ) {v : ι} (hv : v ∉ S) : purgeVNs H S c v = H c v := by simp [hv]

/-- Adjacency in `tannerGraph (purgeVNs H S)` removes all incident edges of `S`. -/
theorem tannerGraph_purgeVNs_adj_iff [Zero F] [DecidableEq ι] (H : Matrix ρ ι F)
    (S : Finset ι) (a b : ι ⊕ ρ) : (tannerGraph (purgeVNs H S)).Adj a b ↔
      (tannerGraph H).Adj a b ∧ (∀ v ∈ S, a ≠ .inl v ∧ b ≠ .inl v) := by
  rcases a with v₁ | c₁ <;> rcases b with v₂ | c₂ <;> simp
  · by_cases hv : v₁ ∈ S <;> simp [hv]
  · by_cases hv : v₂ ∈ S <;> simp [hv]

/-- Any purged variable node `v ∈ S` has no incident edges in
`tannerGraph (purgeVNs H S)`. -/
theorem not_tannerGraph_purgeVNs_adj_of_mem [Zero F] [DecidableEq ι] (H : Matrix ρ ι F)
    {S : Finset ι} {v : ι} (hv : v ∈ S) (b : ι ⊕ ρ) :
    ¬ (tannerGraph (purgeVNs H S)).Adj (.inl v) b := by
  rw [tannerGraph_purgeVNs_adj_iff]; rintro ⟨_, h⟩; exact (h v hv).1 rfl

/-- No cycle in `tannerGraph (purgeVNs H S)` is touched by a purged node `v ∈ S`. -/
theorem not_vnTouchesCycle_of_mem_cyclesOfLength_purgeVNs [Zero F] [Fintype ρ] [DecidableEq ρ]
    [Fintype ι] [DecidableEq ι] (H : Matrix ρ ι F) (S : Finset ι) (g : ℕ)
    {E : Finset (Sym2 (ι ⊕ ρ))} (hE : E ∈ cyclesOfLength (purgeVNs H S) g)
    {v : ι} (hv : v ∈ S) : ¬ vnTouchesCycle v E := by
  intro htouch
  obtain ⟨a, w, hw, -, rfl⟩ := (mem_cyclesOfLength_iff (purgeVNs H S) g E).mp hE
  rw [vnTouchesCycle_iff_mem_support hw] at htouch
  obtain ⟨e, he_mem, hve⟩ :=
    (SimpleGraph.Walk.mem_support_iff_exists_mem_edges_of_not_nil hw.not_nil).mp htouch
  have hadj : e ∈ (tannerGraph (purgeVNs H S)).edgeSet := w.edges_subset_edgeSet he_mem
  induction e with
  | h x y =>
    simp only [Sym2.mem_iff] at hve
    rcases hve with rfl | rfl
    · exact not_tannerGraph_purgeVNs_adj_of_mem H hv y hadj
    · exact not_tannerGraph_purgeVNs_adj_of_mem H hv x (hadj.symm)

section GreedyAlgo

variable [Zero F] [Fintype ρ] [DecidableEq ρ]

private noncomputable def cycleTouchCount {n : ℕ} (H : Matrix ρ (Fin n) F)
    (picked : List (Fin n)) (g : ℕ) (v : Fin n) : ℕ :=
  (@Finset.filter _ (vnTouchesCycle v) (Classical.decPred _)
    (cyclesOfLength (purgeVNs H picked.toFinset) g)).card

private noncomputable def pickMaxCycleVN {n : ℕ} (H : Matrix ρ (Fin n) F)
    (picked : List (Fin n)) (g : ℕ) (x₀ : Fin n) (xs : List (Fin n)) : Fin n :=
  xs.foldl (fun best x ↦ if cycleTouchCount H picked g best < cycleTouchCount H picked g x
    then x else best) x₀

private theorem pickMaxCycleVN_mem {n : ℕ} (H : Matrix ρ (Fin n) F)
    (picked : List (Fin n)) (g : ℕ) (x₀ : Fin n) (xs : List (Fin n)) :
    pickMaxCycleVN H picked g x₀ xs ∈ x₀ :: xs := by
  unfold pickMaxCycleVN; induction xs generalizing x₀ with
  | nil => simp
  | cons x xs ih =>
    dsimp [List.foldl]; split_ifs
    · exact List.mem_cons_of_mem _ (ih x)
    · rcases List.mem_cons.mp (ih x₀) with heq | hx
      · rw [heq]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)

private theorem le_cycleTouchCount_pickMaxCycleVN {n : ℕ} (H : Matrix ρ (Fin n) F)
    (picked : List (Fin n)) (g : ℕ) (x₀ : Fin n) (xs : List (Fin n)) :
    ∀ u ∈ x₀ :: xs, cycleTouchCount H picked g u ≤
      cycleTouchCount H picked g (pickMaxCycleVN H picked g x₀ xs) := by
  unfold pickMaxCycleVN; induction xs generalizing x₀ with
  | nil => intro u hu; simp only [List.mem_singleton] at hu; subst hu; simp
  | cons x xs ih =>
    intro u hu; dsimp [List.foldl]
    let next := if cycleTouchCount H picked g x₀ < cycleTouchCount H picked g x then x else x₀
    have hstep₀ : cycleTouchCount H picked g x₀ ≤ cycleTouchCount H picked g next := by
      dsimp [next]; split_ifs with h <;> [exact Nat.le_of_lt h; exact le_rfl]
    have hstepx : cycleTouchCount H picked g x ≤ cycleTouchCount H picked g next := by
      dsimp [next]; split_ifs with h <;> [exact le_rfl; exact Nat.le_of_not_lt h]
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact hstep₀.trans (ih next next List.mem_cons_self)
    · rcases List.mem_cons.mp hu' with rfl | hu''
      · exact hstepx.trans (ih next next List.mem_cons_self)
      · exact ih next u (List.mem_cons_of_mem _ hu'')

private theorem rem_filter_finRange_ne_nil {n : ℕ} (picked : List (Fin n))
    (hcard : picked.length < n) : (List.finRange n).filter (fun v ↦ decide (v ∉ picked)) ≠ [] := by
  intro hemp
  have hmem : ∀ v : Fin n, v ∈ picked := fun v ↦ by
    by_contra hv
    have h1 : v ∈ (List.finRange n).filter (fun v ↦ decide (v ∉ picked)) :=
      List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩
    rw [hemp] at h1; simp at h1
  have huniv : picked.toFinset = Finset.univ := by ext v; simp [hmem v]
  have hle : (Finset.univ : Finset (Fin n)).card ≤ picked.length :=
    huniv ▸ List.toFinset_card_le picked
  simp at hle; omega

private noncomputable def nextGreedyVN {n : ℕ} (H : Matrix ρ (Fin n) F)
    (picked : List (Fin n)) (g : ℕ) (hcard : picked.length < n) : Fin n :=
  match hrem : (List.finRange n).filter (fun v ↦ decide (v ∉ picked)) with
  | [] => False.elim (rem_filter_finRange_ne_nil picked hcard hrem)
  | x₀ :: xs => pickMaxCycleVN H picked g x₀ xs

private theorem nextGreedyVN_notMem {n : ℕ} (H : Matrix ρ (Fin n) F)
    (picked : List (Fin n)) (g : ℕ) (hcard : picked.length < n) :
    nextGreedyVN H picked g hcard ∉ picked := by
  unfold nextGreedyVN; split
  · rename_i hrem; exact False.elim (rem_filter_finRange_ne_nil picked hcard hrem)
  · rename_i x₀ xs hrem
    have hmem : pickMaxCycleVN H picked g x₀ xs ∈
        (List.finRange n).filter (fun v ↦ decide (v ∉ picked)) :=
      hrem ▸ pickMaxCycleVN_mem H picked g x₀ xs
    exact of_decide_eq_true (List.mem_filter.mp hmem).2

private theorem nextGreedyVN_max {n : ℕ} (H : Matrix ρ (Fin n) F)
    (picked : List (Fin n)) (g : ℕ) (hcard : picked.length < n)
    {u : Fin n} (hu : u ∉ picked) : cycleTouchCount H picked g u ≤
      cycleTouchCount H picked g (nextGreedyVN H picked g hcard) := by
  unfold nextGreedyVN; split
  · rename_i hrem; exact False.elim (rem_filter_finRange_ne_nil picked hcard hrem)
  · rename_i x₀ xs hrem
    exact le_cycleTouchCount_pickMaxCycleVN H picked g x₀ xs u
      (hrem ▸ List.mem_filter.mpr ⟨List.mem_finRange u, decide_eq_true hu⟩)

private noncomputable def greedySetLoop {n : ℕ} (H : Matrix ρ (Fin n) F)
    (gMax s : ℕ) (picked : List (Fin n)) (g : ℕ) : List (Fin n) :=
  if hcond : picked.length < min s n ∧ g < gMax then
    if _ : (cyclesOfLength (purgeVNs H picked.toFinset) g).Nonempty then
      let v := nextGreedyVN H picked g (lt_of_lt_of_le hcond.1 (min_le_right s n))
      greedySetLoop H gMax s (picked ++ [v]) g
    else greedySetLoop H gMax s picked (g + 2)
  else picked ++
      ((List.finRange n).filter (fun v ↦ decide (v ∉ picked))).take (min s n - picked.length)
termination_by (min s n - picked.length) + (gMax - g)
decreasing_by
  · simp only [List.length_append, List.length_singleton]; omega
  · omega

/-- Ordered list of variable nodes produced by the cycle-greedy sampling algorithm starting from
girth `gMin` up to cycle length bound `gMax` for sample count `s` (capped at `n`). -/
noncomputable def greedySetOrder {n : ℕ} (H : Matrix ρ (Fin n) F) (gMin gMax s : ℕ) :
    List (Fin n) := greedySetLoop H gMax s [] gMin

/-- The finset of variable nodes selected by the cycle-greedy sampling algorithm. -/
noncomputable def greedySet {n : ℕ} (H : Matrix ρ (Fin n) F) (gMin gMax s : ℕ) :
    Finset (Fin n) := (greedySetOrder H gMin gMax s).toFinset

/-- Definitional expansion of `greedySet`. -/
theorem greedySet_def {n : ℕ} (H : Matrix ρ (Fin n) F) (gMin gMax s : ℕ) :
    greedySet H gMin gMax s = (greedySetOrder H gMin gMax s).toFinset := by rfl

private lemma nodup_append_singleton_of_notMem {α : Type*} {l : List α} {v : α}
    (hl : l.Nodup) (hv : v ∉ l) : (l ++ [v]).Nodup :=
  List.nodup_append.mpr ⟨hl, List.nodup_singleton v, fun a ha b hb heq ↦ by
    subst heq; rw [List.mem_singleton] at hb; subst hb; exact hv ha⟩

private theorem greedySetLoop_nodup_and_length {n : ℕ} (H : Matrix ρ (Fin n) F)
    (gMax s : ℕ) (picked : List (Fin n)) (g : ℕ)
    (hnodup : picked.Nodup) (hlen : picked.length ≤ min s n) :
    (greedySetLoop H gMax s picked g).Nodup ∧
      (greedySetLoop H gMax s picked g).length = min s n := by
  classical
  rw [greedySetLoop.eq_1]; split_ifs with hcond hne
  · let v := nextGreedyVN H picked g (lt_of_lt_of_le hcond.1 (min_le_right s n))
    exact greedySetLoop_nodup_and_length H gMax s (picked ++ [v]) g
      (nodup_append_singleton_of_notMem hnodup (nextGreedyVN_notMem H picked g _))
      (by simp only [List.length_append, List.length_singleton]; omega)
  · exact greedySetLoop_nodup_and_length H gMax s picked (g + 2) hnodup hlen
  · let rem := (List.finRange n).filter (fun v ↦ decide (v ∉ picked))
    have hrem_nodup : rem.Nodup := (List.nodup_finRange n).filter _
    have hdisj : ∀ a ∈ picked, ∀ b ∈ rem.take (min s n - picked.length), a ≠ b :=
      fun a ha b hb heq ↦
        of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hb)).2 (heq ▸ ha)
    have hrem_toFinset : rem.toFinset = Finset.univ \ picked.toFinset := by ext x; simp [rem]
    have hrem_len : rem.length = n - picked.toFinset.card := by
      rw [← List.toFinset_card_of_nodup hrem_nodup, hrem_toFinset,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hcard_le : picked.toFinset.card ≤ picked.length := List.toFinset_card_le picked
    have htake_len : (rem.take (min s n - picked.length)).length = min s n - picked.length := by
      rw [List.length_take]; exact Nat.min_eq_left (by omega)
    refine ⟨List.nodup_append.mpr ⟨hnodup, hrem_nodup.take, hdisj⟩, ?_⟩
    rw [List.length_append, htake_len]; omega
termination_by (min s n - picked.length) + (gMax - g)
decreasing_by
  · simp only [List.length_append, List.length_singleton]; omega
  · omega

/-- The greedy ordering `greedySetOrder H gMin gMax s` has no duplicate variable nodes. -/
theorem greedySetOrder_nodup {n : ℕ} (H : Matrix ρ (Fin n) F) (gMin gMax s : ℕ) :
    (greedySetOrder H gMin gMax s).Nodup :=
  (greedySetLoop_nodup_and_length H gMax s [] gMin List.nodup_nil (Nat.zero_le _)).1

/-- The greedy ordering `greedySetOrder H gMin gMax s` has length `min s n`. -/
theorem greedySetOrder_length {n : ℕ} (H : Matrix ρ (Fin n) F) (gMin gMax s : ℕ) :
    (greedySetOrder H gMin gMax s).length = min s n :=
  (greedySetLoop_nodup_and_length H gMax s [] gMin List.nodup_nil (Nat.zero_le _)).2

/-- The greedy sample set `greedySet H gMin gMax s` has cardinality `min s n`. -/
theorem card_greedySet_eq {n : ℕ} (H : Matrix ρ (Fin n) F) (gMin gMax s : ℕ) :
    (greedySet H gMin gMax s).card = min s n := by
  rw [greedySet_def, List.toFinset_card_of_nodup (greedySetOrder_nodup H gMin gMax s),
    greedySetOrder_length]

private theorem greedySetLoop_prefix_take {n : ℕ} (H : Matrix ρ (Fin n) F) (gMax m : ℕ)
    (picked : List (Fin n)) (g : ℕ) (hnodup : picked.Nodup) (hlen : picked.length ≤ min m n) :
    (greedySetLoop H gMax m picked g).take picked.length = picked := by
  rw [greedySetLoop.eq_1]; split_ifs with hcond hne
  · let hlt : picked.length < n := lt_of_lt_of_le hcond.1 (min_le_right m n)
    let v := nextGreedyVN H picked g hlt
    have ih := greedySetLoop_prefix_take H gMax m (picked ++ [v]) g
      (nodup_append_singleton_of_notMem hnodup (nextGreedyVN_notMem H picked g hlt))
      (by simp only [List.length_append, List.length_singleton]; omega)
    calc (greedySetLoop H gMax m (picked ++ [v]) g).take picked.length
          = ((greedySetLoop H gMax m (picked ++ [v]) g).take (picked ++ [v]).length).take
              picked.length := by rw [List.take_take, Nat.min_eq_left (by simp)]
      _ = (picked ++ [v]).take picked.length := by rw [ih]
      _ = picked := List.take_left
  · exact greedySetLoop_prefix_take H gMax m picked (g + 2) hnodup hlen
  · exact List.take_left
termination_by (min m n - picked.length) + (gMax - g)
decreasing_by
  · simp only [List.length_append, List.length_singleton]; omega
  · omega

private theorem greedySetLoop_take_eq {n : ℕ} (H : Matrix ρ (Fin n) F) (gMax s : ℕ)
    (hs : s ≤ n) (picked : List (Fin n)) (g : ℕ)
    (hnodup : picked.Nodup) (hlen : picked.length ≤ s) :
    (greedySetLoop H gMax n picked g).take s = greedySetLoop H gMax s picked g := by
  have hsmin : min s n = s := min_eq_left hs
  have hnmin : min n n = n := min_self n
  by_cases hlt_s : picked.length < s
  · have hlt_n : picked.length < n := lt_of_lt_of_le hlt_s hs
    rw [greedySetLoop.eq_1 (s := n), greedySetLoop.eq_1 (s := s)]
    simp only [hsmin, hnmin]
    by_cases hg : g < gMax
    · simp only [hlt_s, hlt_n, hg, and_self, ↓reduceDIte]
      split_ifs with hne
      · exact greedySetLoop_take_eq H gMax s hs (picked ++ [nextGreedyVN H picked g _]) g
          (nodup_append_singleton_of_notMem hnodup (nextGreedyVN_notMem H picked g _))
          (by simp only [List.length_append, List.length_singleton]; omega)
      · exact greedySetLoop_take_eq H gMax s hs picked (g + 2) hnodup hlen
    · simp only [hg, and_false, ↓reduceDIte]
      rw [List.take_append, List.take_of_length_le hlen, List.take_take,
        Nat.min_eq_left (Nat.sub_le_sub_right hs picked.length)]
  · have hlen_eq : picked.length = s := Nat.le_antisymm hlen (Nat.le_of_not_lt hlt_s)
    rw [greedySetLoop.eq_1 (s := s)]
    simp only [hsmin, hlen_eq, lt_self_iff_false, false_and, ↓reduceDIte, Nat.sub_self,
      List.take_zero, List.append_nil]
    have hsub : picked.length ≤ min n n := by omega
    simpa [← hlen_eq] using greedySetLoop_prefix_take H gMax n picked g hnodup hsub
termination_by (n - picked.length) + (gMax - g)
decreasing_by
  · simp only [List.length_append, List.length_singleton]; omega
  · omega

/-- Prefix consistency of greedy ordering: for `s ≤ n`, the first `s` elements of
`greedySetOrder H gMin gMax n` equal `greedySetOrder H gMin gMax s`. -/
theorem greedySetOrder_take_eq {n : ℕ} (H : Matrix ρ (Fin n) F) (gMin gMax s : ℕ)
    (hs : s ≤ n) : (greedySetOrder H gMin gMax n).take s = greedySetOrder H gMin gMax s :=
  greedySetLoop_take_eq H gMax s hs [] gMin List.nodup_nil (Nat.zero_le s)

/-- The greedy permutation `Equiv.Perm (Fin n)` enumerating all `n` variable nodes in the order
produced by `greedySetOrder H gMin gMax n`. -/
noncomputable def greedyOrderPerm {n : ℕ} (H : Matrix ρ (Fin n) F) (gMin gMax : ℕ) :
    Equiv.Perm (Fin n) :=
  let L := greedySetOrder H gMin gMax n
  have hlen : L.length = n := by simpa using greedySetOrder_length H gMin gMax n
  have hinj : Function.Injective (fun i : Fin n ↦ L[i.1]'(hlen.symm ▸ i.2)) := fun i j hij ↦
    Fin.ext ((List.Nodup.getElem_inj_iff (greedySetOrder_nodup H gMin gMax n)).mp hij)
  Equiv.ofBijective (fun i : Fin n ↦ L[i.1]'(hlen.symm ▸ i.2))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)

/-- Image of the initial prefix `{c : Fin n | c.1 < s}` under `greedyOrderPerm` equals
`greedySet H gMin gMax s` for `s ≤ n`. -/
theorem greedyOrderPerm_image_lt {n : ℕ} (H : Matrix ρ (Fin n) F) (gMin gMax s : ℕ)
    (hs : s ≤ n) :
    (Finset.univ.filter (fun c : Fin n ↦ c.1 < s)).image (greedyOrderPerm H gMin gMax) =
      greedySet H gMin gMax s := by
  let L := greedySetOrder H gMin gMax n
  have hlen : L.length = n := by simpa using greedySetOrder_length H gMin gMax n
  rw [greedySet_def, ← greedySetOrder_take_eq H gMin gMax s hs]
  ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_toFinset, List.mem_take_iff_getElem]
  constructor
  · rintro ⟨c, hc, rfl⟩; refine ⟨c.1, lt_min hc (hlen.symm ▸ c.2), rfl⟩
  · rintro ⟨i, hi, rfl⟩
    have hi_s : i < s := lt_of_lt_of_le hi (min_le_left s L.length)
    exact ⟨⟨i, lt_of_lt_of_le hi_s hs⟩, hi_s, rfl⟩

/-- Failure probability of deterministic greedy sampling. -/
theorem weakFailureProb_greedySet_eq [DecidableEq F] {n : ℕ} (H : Matrix ρ (Fin n) F)
    (κ gMin gMax s : ℕ) : weakFailureProb H κ (PMF.pure (greedySet H gMin gMax s)) =
      1 - touchedFraction H κ (greedySet H gMin gMax s) :=
  weakFailureProb_pure H κ (greedySet H gMin gMax s)

end GreedyAlgo

section OverallGreedy

variable [Zero F] [DecidableEq F] [Fintype ι] [DecidableEq ι]

/-- Joint distribution of a uniformly hidden weight-`κ` stopping set `ψ` and `sRand` i.i.d.
uniform variable-node samples. -/
noncomputable def overallGreedyJointPMF (H : Matrix ρ ι F) (κ sRand : ℕ)
    (hSS : (stoppingSetsOfWeight H κ).Nonempty) : PMF (Finset ι × (Fin sRand → ι)) :=
  prodPMF (uniformFinsetPMF (stoppingSetsOfWeight H κ) hSS)
    (iidPMF (uniformFinsetPMF Finset.univ
      (Finset.univ_nonempty_iff.mpr (nonempty_props_of_stoppingSetsOfWeight hSS).2.2)) sRand)

/-- Failure probability of the overall greedy strategy combining deterministic `S_g` with `sRand`
i.i.d. uniform samples against a uniformly hidden weight-`κ` stopping set. -/
noncomputable def overallGreedyFailureProb (H : Matrix ρ ι F) (κ : ℕ) (S_g : Finset ι)
    (sRand : ℕ) (hSS : (stoppingSetsOfWeight H κ).Nonempty) : ℝ :=
  ((overallGreedyJointPMF H κ sRand hSS).toOuterMeasure
    {p : Finset ι × (Fin sRand → ι) | Disjoint S_g p.1 ∧ ∀ t : Fin sRand, p.2 t ∉ p.1}).toReal

/-- Definitional expansion of `overallGreedyFailureProb`. -/
theorem overallGreedyFailureProb_def (H : Matrix ρ ι F) (κ : ℕ) (S_g : Finset ι)
    (sRand : ℕ) (hSS : (stoppingSetsOfWeight H κ).Nonempty) :
    overallGreedyFailureProb H κ S_g sRand hSS =
      ((overallGreedyJointPMF H κ sRand hSS).toOuterMeasure
        {p : Finset ι × (Fin sRand → ι) |
          Disjoint S_g p.1 ∧ ∀ t : Fin sRand, p.2 t ∉ p.1}).toReal := by rfl

/-- Exact failure probability formula for the overall greedy sampling strategy when hiding a
weight-`κ` stopping set. -/
theorem overallGreedyFailureProb_eq (H : Matrix ρ ι F) (κ : ℕ) (S_g : Finset ι)
    (sRand : ℕ) (hSS : (stoppingSetsOfWeight H κ).Nonempty) :
    overallGreedyFailureProb H κ S_g sRand hSS =
      (1 - touchedFraction H κ S_g) * (1 - (κ : ℝ) / (Fintype.card ι : ℝ)) ^ sRand := by
  have hprops := nonempty_props_of_stoppingSetsOfWeight hSS
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr hprops.2.2
  let q := uniformFinsetPMF (Finset.univ : Finset ι) (Finset.univ_nonempty_iff.mpr hprops.2.2)
  rw [overallGreedyFailureProb_def, overallGreedyJointPMF, toOuterMeasure_prodPMF_apply,
    tsum_fintype]
  have hterm : ∀ ψ : Finset ι,
      uniformFinsetPMF (stoppingSetsOfWeight H κ) hSS ψ * (iidPMF q sRand).toOuterMeasure
        {w : Fin sRand → ι | (ψ, w) ∈ {p | Disjoint S_g p.1 ∧ ∀ t : Fin sRand, p.2 t ∉ p.1}} =
        if ψ ∈ stoppingSetsOfWeight H κ ∧ Disjoint S_g ψ then
          ((stoppingSetsOfWeight H κ).card : ℝ≥0∞)⁻¹ *
            (((Fintype.card ι - κ : ℕ) : ℝ≥0∞) / (Fintype.card ι : ℝ≥0∞)) ^ sRand
        else 0 := fun ψ ↦ by
    by_cases hψ : ψ ∈ stoppingSetsOfWeight H κ
    · have hcardψ : ψ.card = κ := card_eq_of_mem_stoppingSetsOfWeight hψ
      by_cases hdisj : Disjoint S_g ψ
      · have hset : {w : Fin sRand → ι |
            (ψ, w) ∈ {p : Finset ι × (Fin sRand → ι) |
              Disjoint S_g p.1 ∧ ∀ t : Fin sRand, p.2 t ∉ p.1}} =
            {w : Fin sRand → ι | ∀ t : Fin sRand, w t ∉ ψ} := by ext w; simp [hdisj]
        have hconj : ψ ∈ stoppingSetsOfWeight H κ ∧ Disjoint S_g ψ := ⟨hψ, hdisj⟩
        rw [hset, toOuterMeasure_iidPMF_forall_notMem]
        simp only [hψ, hconj, ↓reduceIte, uniformFinsetPMF_apply]
        congr 2; rw [toOuterMeasure_uniformFinsetPMF_apply]
        have heq : @Finset.filter _ (· ∈ {x : ι | x ∉ ψ}) (Classical.decPred _) Finset.univ =
            Finset.univ \ ψ := by ext x; simp
        rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcardψ]
      · have hset : {w : Fin sRand → ι |
            (ψ, w) ∈ {p : Finset ι × (Fin sRand → ι) |
              Disjoint S_g p.1 ∧ ∀ t : Fin sRand, p.2 t ∉ p.1}} = ∅ := by ext w; simp [hdisj]
        rw [hset, PMF.toOuterMeasure_apply, Set.indicator_empty, tsum_zero, mul_zero]
        exact (ite_eq_right_iff.mpr fun h ↦ False.elim (hdisj h.2)).symm
    · rw [uniformFinsetPMF_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hψ h), zero_mul]
      exact (ite_eq_right_iff.mpr fun h ↦ False.elim (hψ h.1)).symm
  rw [Finset.sum_congr rfl fun ψ _ ↦ hterm ψ]
  have hsum_enn : ∑ ψ : Finset ι, (if ψ ∈ stoppingSetsOfWeight H κ ∧ Disjoint S_g ψ then
        ((stoppingSetsOfWeight H κ).card : ℝ≥0∞)⁻¹ *
          (((Fintype.card ι - κ : ℕ) : ℝ≥0∞) / (Fintype.card ι : ℝ≥0∞)) ^ sRand else 0) =
      ((((stoppingSetsOfWeight H κ).filter (Disjoint S_g)).card : ℝ≥0∞) /
        ((stoppingSetsOfWeight H κ).card : ℝ≥0∞)) *
        (((Fintype.card ι - κ : ℕ) : ℝ≥0∞) / (Fintype.card ι : ℝ≥0∞)) ^ sRand := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun ψ : Finset ι ↦
        ψ ∈ stoppingSetsOfWeight H κ ∧ Disjoint S_g ψ) =
        (stoppingSetsOfWeight H κ).filter (Disjoint S_g) := by ext ψ; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← div_eq_mul_inv]
  rw [hsum_enn, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    card_disjoint_div_eq_one_sub_touchedFraction H κ S_g hSS]
  have hbase : ((Fintype.card ι - κ : ℕ) : ℝ) / (Fintype.card ι : ℝ) =
      1 - (κ : ℝ) / (Fintype.card ι : ℝ) := by
    rw [Nat.cast_sub hprops.2.1]; field_simp [hn_pos.ne']
  rw [hbase]

/-- Base-layer specialization of `overallGreedyFailureProb_eq` for `S_g = greedySet`. -/
theorem overallGreedyFailureProb_greedySet_eq [Fintype ρ] [DecidableEq ρ] {n : ℕ}
    (H : Matrix ρ (Fin n) F) (κ gMin gMax sGreedy sRand : ℕ)
    (hSS : (stoppingSetsOfWeight H κ).Nonempty) :
    overallGreedyFailureProb H κ (greedySet H gMin gMax sGreedy) sRand hSS =
      (1 - touchedFraction H κ (greedySet H gMin gMax sGreedy)) *
        (1 - (κ : ℝ) / (n : ℝ)) ^ sRand := by
  simpa [Fintype.card_fin] using
    overallGreedyFailureProb_eq H κ (greedySet H gMin gMax sGreedy) sRand hSS

/-- Upper bound with minimum stopping-set weight `minStoppingSetWeight H`. -/
theorem overallGreedyFailureProb_le (H : Matrix ρ ι F) (κ : ℕ) (S_g : Finset ι)
    (sRand : ℕ) (hSS : (stoppingSetsOfWeight H κ).Nonempty) :
    overallGreedyFailureProb H κ S_g sRand hSS ≤
      (1 - touchedFraction H κ S_g) *
        (1 - (minStoppingSetWeight H : ℝ) / (Fintype.card ι : ℝ)) ^ sRand := by
  rw [overallGreedyFailureProb_eq]
  have ⟨ψ, hψ⟩ := hSS
  obtain ⟨hstop, hcard⟩ := (mem_stoppingSetsOfWeight_iff H κ ψ).mp hψ
  have hmin : minStoppingSetWeight H ≤ κ :=
    hcard ▸ minStoppingSetWeight_le_card hstop
  have hprops := nonempty_props_of_stoppingSetsOfWeight hSS
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr hprops.2.2
  have hbase_nonneg : 0 ≤ 1 - (κ : ℝ) / (Fintype.card ι : ℝ) := by
    rw [sub_nonneg, div_le_one hn_pos]; exact_mod_cast hprops.2.1
  have hbase_le : 1 - (κ : ℝ) / (Fintype.card ι : ℝ) ≤
      1 - (minStoppingSetWeight H : ℝ) / (Fintype.card ι : ℝ) :=
    sub_le_sub_left (div_le_div_of_nonneg_right (by exact_mod_cast hmin) hn_pos.le) 1
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase_nonneg hbase_le sRand)
    (by linarith [touchedFraction_le_one H κ S_g])

end OverallGreedy

end GreedySampling

/-! ### 5. Concrete Benchmark Witnesses and Counterexample -/

section Witnesses

/-- `{0, 1, 2, 3}` is a weight-4 stopping set of `witnessMatrix4x8`. -/
theorem witnessMatrix4x8_quad_isStoppingSet :
    IsStoppingSet witnessMatrix4x8 {0, 1, 2, 3} := by
  have hpair23 : IsStoppingSet witnessMatrix4x8 {2, 3} := by
    rw [isStoppingSet_iff_forall_ne_one]
    exact ⟨⟨2, by simp⟩, fun c ↦ by fin_cases c <;> decide⟩
  have hunion : ({0, 1} : Finset (Fin 8)) ∪ {2, 3} = {0, 1, 2, 3} := by decide
  rw [← hunion]; exact witnessMatrix4x8_pair_isStoppingSet.union hpair23

/-- `{4, 5, 6, 7}` is a weight-4 stopping set of `witnessMatrix4x8` disjoint from
`{0, 1, 2, 3}`. -/
theorem witnessMatrix4x8_hiQuad_isStoppingSet :
    IsStoppingSet witnessMatrix4x8 {4, 5, 6, 7} := by
  rw [isStoppingSet_iff_forall_ne_one]
  exact ⟨⟨4, by simp⟩, fun c ↦ by fin_cases c <;> decide⟩

/-- Explicit counterexample showing that replacing `κ` with `minStoppingSetWeight H` in the
overall greedy failure formula fails to hold with equality when `κ > minStoppingSetWeight H`
(`witnessMatrix4x8`, `n = 8`, `ω_min = 2`, `κ = 4`, `S_g = {0}`, `sRand = 1`). -/
theorem remark2_omegaMin_claim_counterexample :
    let H := witnessMatrix4x8
    let S_g : Finset (Fin 8) := {0}
    have hSS : (stoppingSetsOfWeight H 4).Nonempty :=
      ⟨{0, 1, 2, 3}, (mem_stoppingSetsOfWeight_iff H 4 _).mpr
        ⟨witnessMatrix4x8_quad_isStoppingSet, by decide⟩⟩
    overallGreedyFailureProb H 4 S_g 1 hSS <
      (1 - touchedFraction H 4 S_g) *
        (1 - (minStoppingSetWeight H : ℝ) / (8 : ℝ)) ^ 1 := by
  intro H S_g hSS
  rw [overallGreedyFailureProb_eq, Fintype.card_fin]
  have hhi : ({4, 5, 6, 7} : Finset (Fin 8)) ∈
      (stoppingSetsOfWeight H 4).filter (fun ψ ↦ Disjoint S_g ψ) := by
    rw [Finset.mem_filter, mem_stoppingSetsOfWeight_iff]
    exact ⟨⟨witnessMatrix4x8_hiQuad_isStoppingSet, by decide⟩, by decide⟩
  have hdisj_pos : 0 < ((stoppingSetsOfWeight H 4).filter (fun ψ ↦ Disjoint S_g ψ)).card :=
    Finset.card_pos.mpr ⟨_, hhi⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := stoppingSetsOfWeight H 4)
    (fun ψ ↦ Disjoint S_g ψ)
  have hSS_pos : (0 : ℝ) < ((stoppingSetsOfWeight H 4).card : ℝ) := by exact_mod_cast hSS.card_pos
  have htau_lt : touchedFraction H 4 S_g < 1 := by
    rw [touchedFraction_def, div_lt_one hSS_pos]
    exact_mod_cast (by omega :
      ((stoppingSetsOfWeight H 4).filter (fun ψ ↦ ¬ Disjoint S_g ψ)).card <
        (stoppingSetsOfWeight H 4).card)
  have h1tau_pos : 0 < 1 - touchedFraction H 4 S_g := by linarith
  have hω : minStoppingSetWeight H = 2 := witnessMatrix4x8_minStoppingSetWeight
  rw [hω]; norm_num; linarith

end Witnesses

end Papers.arxiv_2108_13332
