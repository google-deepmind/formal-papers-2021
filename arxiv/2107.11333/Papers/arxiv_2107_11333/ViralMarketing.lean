module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojie Tang, "Robust Adaptive Submodular
   Maximization", arXiv:2107.11333 (v4), https://arxiv.org/abs/2107.11333. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11333.Defs
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Adaptive Viral Marketing under the Independent Cascade Model

This module formalizes Adaptive Viral Marketing from Sections 4.4.3 (`eq:11`, `pro:3`),
5.4 (`pro:13`), and Appendix A.4 of Shaojie Tang, "Robust Adaptive Submodular Maximization"
(`arXiv:2107.11333v4`):

* **Independent Cascade (IC) network model**: ternary edge observations `EdgeObs` (`{0, 1, ?}`),
  Bernoulli live-edge prior `liveEdgePrior`, live-edge step `liveStep`, reachability sets
  `icReachStar` and `icReachPlus`, cascade state map `icNodeState`, and prior
  `viralMarketingPrior`.
* **Both viral marketing utilities**:
  * `viralMarketingUtility`: standard IC reachability utility equal to `(icReachStar Z L S).card`
    on `icNodeState Z L`, matching the prose definition and Appendix A.4 proof.
  * `viralMarketingLiteralUtility`: literal equation `(11)` utility equal to
    `(icReachPlus Z L S).card + S.card` on `icNodeState Z L`.
* **Structural properties (Propositions 3 and 13)**: nonnegativity, minimal dependency, worst-case
  monotonicity, worst-case submodularity (`pro:3`), adaptive submodularity, and the combined
  four-condition theorems (`pro:13`) for both utilities.
* **Non-degenerate 3-node benchmark witness**: `exists_nondegenerate_viralMarketing_witness`.

## Standard axioms

All definitions and theorems in this module rely only on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

open scoped BigOperators NNReal ENNReal

namespace Papers.arxiv_2107_11333

open AdaptiveSubmodular

section IndependentCascadeModel

/-! ### Independent Cascade edge observations, priors, and reachability -/

/-- Ternary observation alphabet `{0, 1, ?}` for an edge seen from a selected seed node. -/
inductive EdgeObs : Type
  | blocked : EdgeObs
  | live : EdgeObs
  | unobserved : EdgeObs
  deriving DecidableEq, Repr

/-- Finiteness instance for `EdgeObs`. -/
instance instFintypeEdgeObs : Fintype EdgeObs where
  elems := {.blocked, .live, .unobserved}
  complete x := by cases x <;> simp

private lemma bernoulliBoolPMF_sum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∑ b : Bool, ENNReal.ofReal (if b then q else 1 - q) = 1 := by
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1), add_sub_cancel, ENNReal.ofReal_one]

/-- Bernoulli distribution on `Bool` with mass `q` on `true` and `1 - q` on `false`. -/
noncomputable def bernoulliBoolPMF (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ ENNReal.ofReal (if b then q else 1 - q)) (bernoulliBoolPMF_sum hq0 hq1)

/-- Definitional formula for `bernoulliBoolPMF`. -/
theorem bernoulliBoolPMF_def (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bernoulliBoolPMF q hq0 hq1 =
      PMF.ofFintype (fun b ↦ ENNReal.ofReal (if b then q else 1 - q))
        (by
          rw [Fintype.sum_bool]
          simp only [↓reduceIte, Bool.false_eq_true]
          rw [← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1), add_sub_cancel,
            ENNReal.ofReal_one]) := by
  unfold bernoulliBoolPMF; rfl

/-- Evaluation of `bernoulliBoolPMF` at `true`. -/
@[simp] theorem bernoulliBoolPMF_apply_true (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bernoulliBoolPMF q hq0 hq1 true = ENNReal.ofReal q := by
  rw [bernoulliBoolPMF_def]; simp

/-- Evaluation of `bernoulliBoolPMF` at `false`. -/
@[simp] theorem bernoulliBoolPMF_apply_false (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bernoulliBoolPMF q hq0 hq1 false = ENNReal.ofReal (1 - q) := by
  rw [bernoulliBoolPMF_def]; simp

/-- Real probability of `true` under `bernoulliBoolPMF q`. -/
theorem toReal_bernoulliBoolPMF_true (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (bernoulliBoolPMF q hq0 hq1 true).toReal = q := by
  rw [bernoulliBoolPMF_apply_true, ENNReal.toReal_ofReal hq0]

/-- Real probability of `false` under `bernoulliBoolPMF q`. -/
theorem toReal_bernoulliBoolPMF_false (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (bernoulliBoolPMF q hq0 hq1 false).toReal = 1 - q := by
  rw [bernoulliBoolPMF_apply_false, ENNReal.toReal_ofReal (sub_nonneg.mpr hq1)]

/-- Support characterization for `true` under `bernoulliBoolPMF q`. -/
theorem mem_support_bernoulliBoolPMF_true_iff {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} :
    true ∈ (bernoulliBoolPMF q hq0 hq1).support ↔ 0 < q := by
  rw [PMF.mem_support_iff, bernoulliBoolPMF_apply_true, ne_eq, ENNReal.ofReal_eq_zero, not_le]

/-- Support characterization for `false` under `bernoulliBoolPMF q`. -/
theorem mem_support_bernoulliBoolPMF_false_iff {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} :
    false ∈ (bernoulliBoolPMF q hq0 hq1).support ↔ q < 1 := by
  rw [PMF.mem_support_iff, bernoulliBoolPMF_apply_false, ne_eq, ENNReal.ofReal_eq_zero, not_le,
    sub_pos]

/-- Independent product prior over live-edge worlds `L : ↥Z → Bool`. -/
noncomputable def liveEdgePrior {E : Type*} (Z : Finset (E × E)) (edgeProb : ↥Z → ℝ)
    (h0 : ∀ e, 0 ≤ edgeProb e) (h1 : ∀ e, edgeProb e ≤ 1) : PMF (↥Z → Bool) :=
  ProbabilityTheory.prodPMF (fun e ↦ bernoulliBoolPMF (edgeProb e) (h0 e) (h1 e))

/-- Definitional formula for `liveEdgePrior`. -/
theorem liveEdgePrior_def {E : Type*} (Z : Finset (E × E)) (edgeProb : ↥Z → ℝ)
    (h0 : ∀ e, 0 ≤ edgeProb e) (h1 : ∀ e, edgeProb e ≤ 1) :
    liveEdgePrior Z edgeProb h0 h1 =
      ProbabilityTheory.prodPMF (fun e ↦ bernoulliBoolPMF (edgeProb e) (h0 e) (h1 e)) := by
  unfold liveEdgePrior; rfl

/-- Product evaluation formula for `liveEdgePrior`. -/
@[simp] theorem liveEdgePrior_apply {E : Type*} (Z : Finset (E × E)) (edgeProb : ↥Z → ℝ)
    (h0 : ∀ e, 0 ≤ edgeProb e) (h1 : ∀ e, edgeProb e ≤ 1) (L : ↥Z → Bool) :
    liveEdgePrior Z edgeProb h0 h1 L =
      ∏ e : ↥Z, bernoulliBoolPMF (edgeProb e) (h0 e) (h1 e) (L e) := by
  rw [liveEdgePrior_def, ProbabilityTheory.prodPMF_apply]

/-- Real-valued product evaluation formula for `liveEdgePrior`. -/
theorem toReal_liveEdgePrior_apply {E : Type*} (Z : Finset (E × E)) (edgeProb : ↥Z → ℝ)
    (h0 : ∀ e, 0 ≤ edgeProb e) (h1 : ∀ e, edgeProb e ≤ 1) (L : ↥Z → Bool) :
    (liveEdgePrior Z edgeProb h0 h1 L).toReal =
      ∏ e : ↥Z, (bernoulliBoolPMF (edgeProb e) (h0 e) (h1 e) (L e)).toReal := by
  rw [liveEdgePrior_def, ProbabilityTheory.toReal_prodPMF_apply]

/-- Support characterization for `liveEdgePrior`. -/
theorem mem_support_liveEdgePrior_iff {E : Type*} {Z : Finset (E × E)} {edgeProb : ↥Z → ℝ}
    {h0 : ∀ e, 0 ≤ edgeProb e} {h1 : ∀ e, edgeProb e ≤ 1} {L : ↥Z → Bool} :
    L ∈ (liveEdgePrior Z edgeProb h0 h1).support ↔
      ∀ e : ↥Z, L e ∈ (bernoulliBoolPMF (edgeProb e) (h0 e) (h1 e)).support := by
  simp only [PMF.mem_support_iff, liveEdgePrior_apply, ne_eq, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, not_exists]

/-- Single directed live-edge step from `u` to `v` in live-edge world `L`. -/
def liveStep {E : Type*} (Z : Finset (E × E)) (L : ↥Z → Bool) (u v : E) : Prop :=
  ∃ h : (u, v) ∈ Z, L ⟨(u, v), h⟩ = true

/-- Definitional formula for `liveStep`. -/
theorem liveStep_def {E : Type*} (Z : Finset (E × E)) (L : ↥Z → Bool) :
    liveStep Z L = fun u v ↦ ∃ h : (u, v) ∈ Z, L ⟨(u, v), h⟩ = true := by
  unfold liveStep; rfl

/-- Characterization of `liveStep Z L u v`. -/
@[simp] theorem liveStep_iff {E : Type*} {Z : Finset (E × E)} {L : ↥Z → Bool} {u v : E} :
    liveStep Z L u v ↔ ∃ h : (u, v) ∈ Z, L ⟨(u, v), h⟩ = true := by
  unfold liveStep; exact Iff.rfl

private lemma liveStep_mono {E : Type*} {Z : Finset (E × E)} {L₁ L₂ : ↥Z → Bool}
    (hL : ∀ e : ↥Z, L₁ e = true → L₂ e = true) {u v : E} (hstep : liveStep Z L₁ u v) :
    liveStep Z L₂ u v := by
  obtain ⟨hmem, htrue⟩ := liveStep_iff.mp hstep
  exact liveStep_iff.mpr ⟨hmem, hL ⟨(u, v), hmem⟩ htrue⟩

/-- Nodes reachable from `S` via zero or more live-edge steps in world `L`. -/
noncomputable def icReachStar {E : Type*} [Fintype E] (Z : Finset (E × E)) (L : ↥Z → Bool)
    (S : Finset E) : Finset E := by
  classical exact Finset.univ.filter (fun v ↦ ∃ u ∈ S, Relation.ReflTransGen (liveStep Z L) u v)

/-- Definitional formula for `icReachStar`. -/
theorem icReachStar_def {E : Type*} [Fintype E] (Z : Finset (E × E)) (L : ↥Z → Bool)
    (S : Finset E) :
    icReachStar Z L S =
      @Finset.filter E (fun v ↦ ∃ u ∈ S, Relation.ReflTransGen (liveStep Z L) u v)
        (Classical.decPred _) Finset.univ := by
  unfold icReachStar; classical convert rfl

/-- Membership characterization for `icReachStar`. -/
@[simp] theorem mem_icReachStar_iff {E : Type*} [Fintype E] {Z : Finset (E × E)} {L : ↥Z → Bool}
    {S : Finset E} {v : E} :
    v ∈ icReachStar Z L S ↔ ∃ u ∈ S, Relation.ReflTransGen (liveStep Z L) u v := by
  unfold icReachStar; classical simp

/-- `icReachStar` is monotone in the seed set `S`. -/
theorem icReachStar_mono {E : Type*} [Fintype E] (Z : Finset (E × E)) (L : ↥Z → Bool) :
    Monotone (icReachStar Z L) := fun _ _ hST _ hv ↦ by
  obtain ⟨u, hu, hreach⟩ := mem_icReachStar_iff.mp hv
  exact mem_icReachStar_iff.mpr ⟨u, hST hu, hreach⟩

/-- `icReachStar` distributes over `Finset.insert`. -/
theorem icReachStar_insert {E : Type*} [Fintype E] [DecidableEq E] (Z : Finset (E × E))
    (L : ↥Z → Bool) (e : E) (S : Finset E) :
    icReachStar Z L (insert e S) = icReachStar Z L {e} ∪ icReachStar Z L S := by
  ext v
  simp only [mem_icReachStar_iff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨u, hu, hr⟩ ↦ hu.elim (fun h ↦ Or.inl ⟨u, h, hr⟩) (fun h ↦ Or.inr ⟨u, h, hr⟩),
    fun h ↦ h.elim (fun ⟨u, h, hr⟩ ↦ ⟨u, Or.inl h, hr⟩) (fun ⟨u, h, hr⟩ ↦ ⟨u, Or.inr h, hr⟩)⟩

private lemma icReachStar_world_mono {E : Type*} [Fintype E] {Z : Finset (E × E)}
    {L₁ L₂ : ↥Z → Bool} (hL : ∀ e : ↥Z, L₁ e = true → L₂ e = true) (S : Finset E) :
    icReachStar Z L₁ S ⊆ icReachStar Z L₂ S := fun _ hv ↦ by
  obtain ⟨u, hu, hreach⟩ := mem_icReachStar_iff.mp hv
  exact mem_icReachStar_iff.mpr
    ⟨u, hu, Relation.ReflTransGen.mono (fun _ _ ↦ liveStep_mono hL) _ _ hreach⟩

private lemma icReachStar_closed {E : Type*} [Fintype E] {Z : Finset (E × E)} {L : ↥Z → Bool}
    {S : Finset E} {x y : E} (hx : x ∈ icReachStar Z L S) (hxy : liveStep Z L x y) :
    y ∈ icReachStar Z L S := by
  obtain ⟨u, hu, hreach⟩ := mem_icReachStar_iff.mp hx
  exact mem_icReachStar_iff.mpr ⟨u, hu, Relation.ReflTransGen.tail hreach hxy⟩

/-- Nodes reachable from `S` via one or more live-edge steps in world `L`. -/
noncomputable def icReachPlus {E : Type*} [Fintype E] (Z : Finset (E × E)) (L : ↥Z → Bool)
    (S : Finset E) : Finset E := by
  classical exact Finset.univ.filter (fun v ↦ ∃ u ∈ S, Relation.TransGen (liveStep Z L) u v)

/-- Definitional formula for `icReachPlus`. -/
theorem icReachPlus_def {E : Type*} [Fintype E] (Z : Finset (E × E)) (L : ↥Z → Bool)
    (S : Finset E) :
    icReachPlus Z L S =
      @Finset.filter E (fun v ↦ ∃ u ∈ S, Relation.TransGen (liveStep Z L) u v)
        (Classical.decPred _) Finset.univ := by
  unfold icReachPlus; classical convert rfl

/-- Membership characterization for `icReachPlus`. -/
@[simp] theorem mem_icReachPlus_iff {E : Type*} [Fintype E] {Z : Finset (E × E)} {L : ↥Z → Bool}
    {S : Finset E} {v : E} :
    v ∈ icReachPlus Z L S ↔ ∃ u ∈ S, Relation.TransGen (liveStep Z L) u v := by
  unfold icReachPlus; classical simp

/-- `icReachPlus` is monotone in the seed set `S`. -/
theorem icReachPlus_mono {E : Type*} [Fintype E] (Z : Finset (E × E)) (L : ↥Z → Bool) :
    Monotone (icReachPlus Z L) := fun _ _ hST _ hv ↦ by
  obtain ⟨u, hu, hreach⟩ := mem_icReachPlus_iff.mp hv
  exact mem_icReachPlus_iff.mpr ⟨u, hST hu, hreach⟩

/-- `icReachPlus` distributes over `Finset.insert`. -/
theorem icReachPlus_insert {E : Type*} [Fintype E] [DecidableEq E] (Z : Finset (E × E))
    (L : ↥Z → Bool) (e : E) (S : Finset E) :
    icReachPlus Z L (insert e S) = icReachPlus Z L {e} ∪ icReachPlus Z L S := by
  ext v
  simp only [mem_icReachPlus_iff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨u, hu, hr⟩ ↦ hu.elim (fun h ↦ Or.inl ⟨u, h, hr⟩) (fun h ↦ Or.inr ⟨u, h, hr⟩),
    fun h ↦ h.elim (fun ⟨u, h, hr⟩ ↦ ⟨u, Or.inl h, hr⟩) (fun ⟨u, h, hr⟩ ↦ ⟨u, Or.inr h, hr⟩)⟩

private lemma icReachPlus_world_mono {E : Type*} [Fintype E] {Z : Finset (E × E)}
    {L₁ L₂ : ↥Z → Bool} (hL : ∀ e : ↥Z, L₁ e = true → L₂ e = true) (S : Finset E) :
    icReachPlus Z L₁ S ⊆ icReachPlus Z L₂ S := fun _ hv ↦ by
  obtain ⟨u, hu, hreach⟩ := mem_icReachPlus_iff.mp hv
  exact mem_icReachPlus_iff.mpr
    ⟨u, hu, Relation.TransGen.mono (fun _ _ ↦ liveStep_mono hL) _ _ hreach⟩

private lemma icReachPlus_of_icReachStar_of_liveStep {E : Type*} [Fintype E] {Z : Finset (E × E)}
    {L : ↥Z → Bool} {S : Finset E} {x y : E} (hx : x ∈ icReachStar Z L S)
    (hxy : liveStep Z L x y) : y ∈ icReachPlus Z L S := by
  obtain ⟨u, hu, hreach⟩ := mem_icReachStar_iff.mp hx
  exact mem_icReachPlus_iff.mpr ⟨u, hu, Relation.TransGen.tail' hreach hxy⟩

/-- Node state `φ(u)` under full cascade from seed `u` in live-edge world `L`. -/
noncomputable def icNodeState {E : Type*} [Fintype E] (Z : Finset (E × E)) (L : ↥Z → Bool)
    (u : E) (e : ↥Z) : EdgeObs := by
  classical exact if e.1.1 ∈ icReachStar Z L {u} then (if L e then .live else .blocked)
    else .unobserved

/-- Definitional formula for `icNodeState`. -/
theorem icNodeState_def {E : Type*} [Fintype E] (Z : Finset (E × E)) (L : ↥Z → Bool) :
    icNodeState Z L = fun u e ↦
      @ite EdgeObs (e.1.1 ∈ icReachStar Z L {u}) (Classical.propDecidable _)
        (if L e then .live else .blocked) .unobserved := by
  unfold icNodeState; classical convert rfl

/-- Evaluation formula for `icNodeState`. -/
@[simp] theorem icNodeState_apply {E : Type*} [Fintype E] (Z : Finset (E × E)) (L : ↥Z → Bool)
    (u : E) (e : ↥Z) :
    icNodeState Z L u e =
      @ite EdgeObs (e.1.1 ∈ icReachStar Z L {u}) (Classical.propDecidable _)
        (if L e then .live else .blocked) .unobserved := by
  unfold icNodeState; classical convert rfl

/-- Evaluation of `icNodeState` on an observed edge. -/
theorem icNodeState_apply_of_mem {E : Type*} [Fintype E] (Z : Finset (E × E)) (L : ↥Z → Bool)
    {u : E} {e : ↥Z} (hmem : e.1.1 ∈ icReachStar Z L {u}) :
    icNodeState Z L u e = if L e then .live else .blocked := by
  classical rw [icNodeState_apply]; split_ifs <;> rfl

/-- Evaluation of `icNodeState` on an unobserved edge. -/
theorem icNodeState_apply_of_notMem {E : Type*} [Fintype E] (Z : Finset (E × E)) (L : ↥Z → Bool)
    {u : E} {e : ↥Z} (hmem : e.1.1 ∉ icReachStar Z L {u}) :
    icNodeState Z L u e = .unobserved := by
  classical rw [icNodeState_apply]; split_ifs; rfl

/-- Induced viral marketing prior distribution on `E → (↥Z → EdgeObs)`. -/
noncomputable def viralMarketingPrior {E : Type*} [Fintype E] (Z : Finset (E × E))
    (edgeProb : ↥Z → ℝ) (h0 : ∀ e, 0 ≤ edgeProb e) (h1 : ∀ e, edgeProb e ≤ 1) :
    PMF (E → (↥Z → EdgeObs)) :=
  (liveEdgePrior Z edgeProb h0 h1).map (icNodeState Z)

/-- Definitional formula for `viralMarketingPrior`. -/
theorem viralMarketingPrior_def {E : Type*} [Fintype E] (Z : Finset (E × E)) (edgeProb : ↥Z → ℝ)
    (h0 : ∀ e, 0 ≤ edgeProb e) (h1 : ∀ e, edgeProb e ≤ 1) :
    viralMarketingPrior Z edgeProb h0 h1 =
      (liveEdgePrior Z edgeProb h0 h1).map (icNodeState Z) := by
  unfold viralMarketingPrior; rfl

/-- Support characterization for `viralMarketingPrior`. -/
theorem mem_viralMarketingPrior_support_iff {E : Type*} [Fintype E] {Z : Finset (E × E)}
    {edgeProb : ↥Z → ℝ} {h0 : ∀ e, 0 ≤ edgeProb e} {h1 : ∀ e, edgeProb e ≤ 1}
    {φ : E → (↥Z → EdgeObs)} :
    φ ∈ (viralMarketingPrior Z edgeProb h0 h1).support ↔
      ∃ L ∈ (liveEdgePrior Z edgeProb h0 h1).support, icNodeState Z L = φ := by
  rw [viralMarketingPrior_def, PMF.support_map, Set.mem_image]

private lemma probConsistent_viralMarketingPrior_pos_iff {E : Type*} [Fintype E] [DecidableEq E]
    {Z : Finset (E × E)} {edgeProb : ↥Z → ℝ} {h0 : ∀ e, 0 ≤ edgeProb e}
    {h1 : ∀ e, edgeProb e ≤ 1} {ψ : PartialRealization E (↥Z → EdgeObs)} :
    0 < probConsistent (viralMarketingPrior Z edgeProb h0 h1) ψ ↔
      ∃ L ∈ (liveEdgePrior Z edgeProb h0 h1).support, ψ.ConsistentWith (icNodeState Z L) := by
  rw [probConsistent_pos_iff]
  exact ⟨fun ⟨_, hφ, hc⟩ ↦ let ⟨L, hL, h⟩ := mem_viralMarketingPrior_support_iff.mp hφ
      ⟨L, hL, h ▸ hc⟩,
    fun ⟨L, hL, hc⟩ ↦ ⟨icNodeState Z L, mem_viralMarketingPrior_support_iff.mpr ⟨L, hL, rfl⟩, hc⟩⟩

end IndependentCascadeModel

section ViralMarketingUtilities

/-! ### Standard and literal viral marketing utility functions -/

private lemma isWorstCaseMonotone_of_pointwise_of_minDep {E O : Type*} [Fintype E] [Fintype O]
    [DecidableEq E] {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hpw_mono : IsPointwiseMonotone f p) (hmd : IsMinimalDependent f p) :
    IsWorstCaseMonotone f p := by
  rw [isWorstCaseMonotone_iff]
  intro ψ hψ e he
  obtain ⟨o, ho, hwc⟩ := exists_mem_condOutcomes_worstCaseMarginal_eq f e hψ
  obtain ⟨φ', hφ', hcons', hφ'e⟩ := mem_condOutcomes_iff.mp ho
  have hext : (ψ.extend e o).ConsistentWith φ' :=
    (PartialRealization.extend_consistentWith_iff he).mpr ⟨hcons', hφ'e⟩
  have hcu_ext : condUtility f p (insert e ψ.dom) (ψ.extend e o) = f (insert e ψ.dom) φ' := by
    simpa only [PartialRealization.dom_extend] using hmd.condUtility_eq hφ' hext
  rw [hwc, hcu_ext, hmd.condUtility_eq hφ' hcons', sub_nonneg]
  exact hpw_mono φ' hφ' (Finset.subset_insert e ψ.dom)

/-- Standard IC reachability utility matching `FINAL.tex:492` prose and Appendix A.4. -/
noncomputable def viralMarketingUtility {E : Type*} [Fintype E] [DecidableEq E]
    (Z : Finset (E × E)) (S : Finset E) (φ : E → (↥Z → EdgeObs)) : ℝ := by
  classical exact ((Finset.univ.filter (fun v : E ↦
    v ∈ S ∨ ∃ u ∈ S, ∃ w : E, ∃ h : (w, v) ∈ Z, φ u ⟨(w, v), h⟩ = .live)).card : ℝ)

/-- Definitional formula for `viralMarketingUtility`. -/
theorem viralMarketingUtility_def {E : Type*} [Fintype E] [DecidableEq E] (Z : Finset (E × E)) :
    (viralMarketingUtility Z : Finset E → (E → (↥Z → EdgeObs)) → ℝ) = fun S φ ↦
      ((@Finset.filter E (fun v : E ↦
        v ∈ S ∨ ∃ u ∈ S, ∃ w : E, ∃ h : (w, v) ∈ Z, φ u ⟨(w, v), h⟩ = .live)
          (Classical.decPred _) Finset.univ).card : ℝ) := by
  unfold viralMarketingUtility; classical convert rfl

/-- Evaluation formula for `viralMarketingUtility`. -/
@[simp] theorem viralMarketingUtility_apply {E : Type*} [Fintype E] [DecidableEq E]
    (Z : Finset (E × E)) (S : Finset E) (φ : E → (↥Z → EdgeObs)) :
    viralMarketingUtility Z S φ =
      ((@Finset.filter E (fun v : E ↦
        v ∈ S ∨ ∃ u ∈ S, ∃ w : E, ∃ h : (w, v) ∈ Z, φ u ⟨(w, v), h⟩ = .live)
          (Classical.decPred _) Finset.univ).card : ℝ) := by
  unfold viralMarketingUtility; classical convert rfl

/-- Nonnegativity of `viralMarketingUtility`. -/
theorem viralMarketingUtility_nonneg {E : Type*} [Fintype E] [DecidableEq E]
    (Z : Finset (E × E)) (S : Finset E) (φ : E → (↥Z → EdgeObs)) :
    0 ≤ viralMarketingUtility Z S φ := by
  rw [viralMarketingUtility_apply]; exact Nat.cast_nonneg _

/-- Pointwise monotonicity of `viralMarketingUtility` under any prior `p`. -/
theorem viralMarketingUtility_pointwiseMonotone {E : Type*} [Fintype E] [DecidableEq E]
    (Z : Finset (E × E)) (p : PMF (E → (↥Z → EdgeObs))) :
    IsPointwiseMonotone (viralMarketingUtility Z) p := by
  intro φ _ S T hST; classical
  dsimp only; rw [viralMarketingUtility_apply, viralMarketingUtility_apply, Nat.cast_le]
  refine Finset.card_le_card fun v hv ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact hv.elim (fun h ↦ Or.inl (hST h)) fun ⟨u, hu, w, h, hl⟩ ↦ Or.inr ⟨u, hST hu, w, h, hl⟩

/-- Minimal dependency of `viralMarketingUtility` under any prior `p`. -/
theorem isMinimalDependent_viralMarketingUtility {E : Type*} [Fintype E] [DecidableEq E]
    (Z : Finset (E × E)) (p : PMF (E → (↥Z → EdgeObs))) :
    IsMinimalDependent (viralMarketingUtility Z) p := by
  rw [isMinimalDependent_iff_eq_on_support]; intro S φ₁ φ₂ _ _ heq; classical
  rw [viralMarketingUtility_apply, viralMarketingUtility_apply]
  refine congrArg Nat.cast (congrArg Finset.card ?_)
  ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine or_congr Iff.rfl (exists_congr fun u ↦ and_congr_right fun hu ↦ ?_)
  simp only [heq u hu]

/-- Worst-case monotonicity of `viralMarketingUtility` under any prior `p`. -/
theorem isWorstCaseMonotone_viralMarketingUtility {E : Type*} [Fintype E] [DecidableEq E]
    (Z : Finset (E × E)) (p : PMF (E → (↥Z → EdgeObs))) :
    IsWorstCaseMonotone (viralMarketingUtility Z) p :=
  isWorstCaseMonotone_of_pointwise_of_minDep
    (viralMarketingUtility_pointwiseMonotone Z p) (isMinimalDependent_viralMarketingUtility Z p)

/-- On any live-edge realization `icNodeState Z L`, `viralMarketingUtility Z S` equals
`((icReachStar Z L S).card : ℝ)`. -/
theorem viralMarketingUtility_icNodeState {E : Type*} [Fintype E] [DecidableEq E]
    (Z : Finset (E × E)) (S : Finset E) (L : ↥Z → Bool) :
    viralMarketingUtility Z S (icNodeState Z L) = ((icReachStar Z L S).card : ℝ) := by
  classical rw [viralMarketingUtility_apply]
  refine congrArg Nat.cast (congrArg Finset.card ?_); ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_icReachStar_iff]
  have hstep : ∀ (u w : E) (h : (w, v) ∈ Z),
      icNodeState Z L u ⟨(w, v), h⟩ = .live ↔
        Relation.ReflTransGen (liveStep Z L) u w ∧ liveStep Z L w v := by
    intro u w h; rw [icNodeState_apply]
    simp only [mem_icReachStar_iff, Finset.mem_singleton, exists_eq_left, liveStep_iff]
    by_cases hr : Relation.ReflTransGen (liveStep Z L) u w <;>
      cases hL : L ⟨(w, v), h⟩ <;> simp [hr, h, hL]
  constructor
  · rintro (hvS | ⟨u, huS, w, h, hl⟩)
    · exact ⟨v, hvS, Relation.ReflTransGen.refl⟩
    · obtain ⟨huw, hwv⟩ := (hstep u w h).mp hl
      exact ⟨u, huS, Relation.ReflTransGen.tail huw hwv⟩
  · rintro ⟨u, huS, huv⟩
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp huv with rfl | ht
    · exact Or.inl huS
    · obtain ⟨w, huw, hwv⟩ := Relation.TransGen.tail'_iff.mp ht
      obtain ⟨hmem, _⟩ := liveStep_iff.mp hwv
      exact Or.inr ⟨u, huS, w, hmem, (hstep u w hmem).mpr ⟨huw, hwv⟩⟩

/-- Literal display equation `(11)` utility (`FINAL.tex:495`). -/
noncomputable def viralMarketingLiteralUtility {E : Type*} [Fintype E] [DecidableEq E]
    (Z : Finset (E × E)) (S : Finset E) (φ : E → (↥Z → EdgeObs)) : ℝ := by
  classical exact ((Finset.univ.filter (fun v : E ↦
    ∃ u ∈ S, ∃ w : E, ∃ h : (w, v) ∈ Z, φ u ⟨(w, v), h⟩ = .live)).card + S.card : ℝ)

/-- Definitional formula for `viralMarketingLiteralUtility`. -/
theorem viralMarketingLiteralUtility_def {E : Type*} [Fintype E] [DecidableEq E]
    (Z : Finset (E × E)) :
    (viralMarketingLiteralUtility Z : Finset E → (E → (↥Z → EdgeObs)) → ℝ) = fun S φ ↦
      ((@Finset.filter E (fun v : E ↦
        ∃ u ∈ S, ∃ w : E, ∃ h : (w, v) ∈ Z, φ u ⟨(w, v), h⟩ = .live)
          (Classical.decPred _) Finset.univ).card + S.card : ℝ) := by
  unfold viralMarketingLiteralUtility; classical convert rfl

/-- Evaluation formula for `viralMarketingLiteralUtility`. -/
@[simp] theorem viralMarketingLiteralUtility_apply {E : Type*} [Fintype E] [DecidableEq E]
    (Z : Finset (E × E)) (S : Finset E) (φ : E → (↥Z → EdgeObs)) :
    viralMarketingLiteralUtility Z S φ =
      ((@Finset.filter E (fun v : E ↦
        ∃ u ∈ S, ∃ w : E, ∃ h : (w, v) ∈ Z, φ u ⟨(w, v), h⟩ = .live)
          (Classical.decPred _) Finset.univ).card + S.card : ℝ) := by
  unfold viralMarketingLiteralUtility; classical convert rfl

/-- Nonnegativity of `viralMarketingLiteralUtility`. -/
theorem viralMarketingLiteralUtility_nonneg {E : Type*} [Fintype E] [DecidableEq E]
    (Z : Finset (E × E)) (S : Finset E) (φ : E → (↥Z → EdgeObs)) :
    0 ≤ viralMarketingLiteralUtility Z S φ := by
  rw [viralMarketingLiteralUtility_apply]; positivity

/-- Pointwise monotonicity of `viralMarketingLiteralUtility` under any prior `p`. -/
theorem viralMarketingLiteralUtility_pointwiseMonotone {E : Type*} [Fintype E] [DecidableEq E]
    (Z : Finset (E × E)) (p : PMF (E → (↥Z → EdgeObs))) :
    IsPointwiseMonotone (viralMarketingLiteralUtility Z) p := by
  intro φ _ S T hST; classical
  dsimp only; rw [viralMarketingLiteralUtility_apply, viralMarketingLiteralUtility_apply]
  refine add_le_add (Nat.cast_le.mpr (Finset.card_le_card fun v hv ↦ ?_))
    (Nat.cast_le.mpr (Finset.card_le_card hST))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  obtain ⟨u, hu, w, h, hl⟩ := hv; exact ⟨u, hST hu, w, h, hl⟩

/-- Minimal dependency of `viralMarketingLiteralUtility` under any prior `p`. -/
theorem isMinimalDependent_viralMarketingLiteralUtility {E : Type*} [Fintype E] [DecidableEq E]
    (Z : Finset (E × E)) (p : PMF (E → (↥Z → EdgeObs))) :
    IsMinimalDependent (viralMarketingLiteralUtility Z) p := by
  rw [isMinimalDependent_iff_eq_on_support]; intro S φ₁ φ₂ _ _ heq; classical
  rw [viralMarketingLiteralUtility_apply, viralMarketingLiteralUtility_apply]
  refine congrArg (· + (S.card : ℝ)) (congrArg Nat.cast (congrArg Finset.card ?_))
  ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact exists_congr fun u ↦ and_congr_right fun hu ↦ by simp only [heq u hu]

/-- Worst-case monotonicity of `viralMarketingLiteralUtility` under any prior `p`. -/
theorem isWorstCaseMonotone_viralMarketingLiteralUtility {E : Type*} [Fintype E] [DecidableEq E]
    (Z : Finset (E × E)) (p : PMF (E → (↥Z → EdgeObs))) :
    IsWorstCaseMonotone (viralMarketingLiteralUtility Z) p :=
  isWorstCaseMonotone_of_pointwise_of_minDep
    (viralMarketingLiteralUtility_pointwiseMonotone Z p)
    (isMinimalDependent_viralMarketingLiteralUtility Z p)

/-- On any live-edge realization `icNodeState Z L`, `viralMarketingLiteralUtility Z S` equals
`((icReachPlus Z L S).card + S.card : ℝ)`. -/
theorem viralMarketingLiteralUtility_icNodeState {E : Type*} [Fintype E] [DecidableEq E]
    (Z : Finset (E × E)) (S : Finset E) (L : ↥Z → Bool) :
    viralMarketingLiteralUtility Z S (icNodeState Z L) =
      ((icReachPlus Z L S).card + S.card : ℝ) := by
  classical rw [viralMarketingLiteralUtility_apply]
  refine congrArg (· + (S.card : ℝ)) (congrArg Nat.cast (congrArg Finset.card ?_))
  ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_icReachPlus_iff]
  constructor
  · rintro ⟨u, huS, w, h, hl⟩
    rw [icNodeState_apply] at hl
    simp only [mem_icReachStar_iff, Finset.mem_singleton, exists_eq_left] at hl
    by_cases hr : Relation.ReflTransGen (liveStep Z L) u w <;>
      cases hL : L ⟨(w, v), h⟩ <;> simp [hr, hL] at hl
    exact ⟨u, huS, Relation.TransGen.tail' hr (liveStep_iff.mpr ⟨h, hL⟩)⟩
  · rintro ⟨u, huS, ht⟩
    obtain ⟨w, huw, hwv⟩ := Relation.TransGen.tail'_iff.mp ht
    obtain ⟨hmem, htrue⟩ := liveStep_iff.mp hwv
    refine ⟨u, huS, w, hmem, ?_⟩
    rw [icNodeState_apply]
    simp only [mem_icReachStar_iff, Finset.mem_singleton, exists_eq_left, huw, htrue, ↓reduceIte]

end ViralMarketingUtilities

section StructuralInvarianceAndConditioning

/-! ### Partial-realization invariance, obstacle-avoiding paths, and product conditioning -/

private lemma liveStep_of_consistent {E : Type*} [Fintype E] {Z : Finset (E × E)}
    {ψ : PartialRealization E (↥Z → EdgeObs)} {L₁ L₂ : ↥Z → Bool}
    (h₁ : ψ.ConsistentWith (icNodeState Z L₁)) (h₂ : ψ.ConsistentWith (icNodeState Z L₂))
    {u : E} (hu : u ∈ ψ.dom) {w y : E} (huw₁ : Relation.ReflTransGen (liveStep Z L₁) u w)
    (huw₂ : Relation.ReflTransGen (liveStep Z L₂) u w) (hwy : liveStep Z L₁ w y) :
    liveStep Z L₂ w y := by
  obtain ⟨hmem, htrue⟩ := liveStep_iff.mp hwy
  let ed : ↥Z := ⟨(w, y), hmem⟩
  have heq : icNodeState Z L₁ u ed = icNodeState Z L₂ u ed :=
    congrFun ((h₁ ⟨u, hu⟩).symm.trans (h₂ ⟨u, hu⟩)) ed
  have hw₁ : ed.1.1 ∈ icReachStar Z L₁ {u} :=
    mem_icReachStar_iff.mpr ⟨u, Finset.mem_singleton_self u, huw₁⟩
  have hw₂ : ed.1.1 ∈ icReachStar Z L₂ {u} :=
    mem_icReachStar_iff.mpr ⟨u, Finset.mem_singleton_self u, huw₂⟩
  rw [icNodeState_apply_of_mem Z L₁ hw₁, icNodeState_apply_of_mem Z L₂ hw₂, htrue] at heq
  simp only [↓reduceIte] at heq
  cases hL₂ : L₂ ed
  · simp [hL₂] at heq
  · exact liveStep_iff.mpr ⟨hmem, hL₂⟩

private lemma reflTransGen_liveStep_of_consistent {E : Type*} [Fintype E] {Z : Finset (E × E)}
    {ψ : PartialRealization E (↥Z → EdgeObs)} {L₁ L₂ : ↥Z → Bool}
    (h₁ : ψ.ConsistentWith (icNodeState Z L₁)) (h₂ : ψ.ConsistentWith (icNodeState Z L₂))
    {u : E} (hu : u ∈ ψ.dom) {v : E}
    (hreach : Relation.ReflTransGen (liveStep Z L₁) u v) :
    Relation.ReflTransGen (liveStep Z L₂) u v := by
  induction hreach with
  | refl => exact Relation.ReflTransGen.refl
  | @tail w y hw hwy ih =>
    exact Relation.ReflTransGen.tail ih (liveStep_of_consistent h₁ h₂ hu hw ih hwy)

private lemma icReachStar_eq_of_consistent {E : Type*} [Fintype E] {Z : Finset (E × E)}
    {ψ : PartialRealization E (↥Z → EdgeObs)} {L₁ L₂ : ↥Z → Bool}
    (h₁ : ψ.ConsistentWith (icNodeState Z L₁)) (h₂ : ψ.ConsistentWith (icNodeState Z L₂)) :
    icReachStar Z L₁ ψ.dom = icReachStar Z L₂ ψ.dom := by
  ext v; simp only [mem_icReachStar_iff]
  exact ⟨fun ⟨u, hu, hr⟩ ↦ ⟨u, hu, reflTransGen_liveStep_of_consistent h₁ h₂ hu hr⟩,
    fun ⟨u, hu, hr⟩ ↦ ⟨u, hu, reflTransGen_liveStep_of_consistent h₂ h₁ hu hr⟩⟩

private lemma icReachPlus_eq_of_consistent {E : Type*} [Fintype E] {Z : Finset (E × E)}
    {ψ : PartialRealization E (↥Z → EdgeObs)} {L₁ L₂ : ↥Z → Bool}
    (h₁ : ψ.ConsistentWith (icNodeState Z L₁)) (h₂ : ψ.ConsistentWith (icNodeState Z L₂)) :
    icReachPlus Z L₁ ψ.dom = icReachPlus Z L₂ ψ.dom := by
  ext v; simp only [mem_icReachPlus_iff]
  refine ⟨fun ⟨u, hu, ht⟩ ↦ ?_, fun ⟨u, hu, ht⟩ ↦ ?_⟩
  · obtain ⟨w, huw, hwy⟩ := Relation.TransGen.tail'_iff.mp ht
    have huw₂ := reflTransGen_liveStep_of_consistent h₁ h₂ hu huw
    exact ⟨u, hu, Relation.TransGen.tail' huw₂ (liveStep_of_consistent h₁ h₂ hu huw huw₂ hwy)⟩
  · obtain ⟨w, huw, hwy⟩ := Relation.TransGen.tail'_iff.mp ht
    have huw₁ := reflTransGen_liveStep_of_consistent h₂ h₁ hu huw
    exact ⟨u, hu, Relation.TransGen.tail' huw₁ (liveStep_of_consistent h₂ h₁ hu huw huw₁ hwy)⟩

private lemma consistentWith_icNodeState_iff {E : Type*} [Fintype E] {Z : Finset (E × E)}
    {ψ : PartialRealization E (↥Z → EdgeObs)} {L₀ L : ↥Z → Bool}
    (hL₀ : ψ.ConsistentWith (icNodeState Z L₀)) :
    ψ.ConsistentWith (icNodeState Z L) ↔
      ∀ ed : ↥Z, ed.1.1 ∈ icReachStar Z L₀ ψ.dom → L ed = L₀ ed := by
  constructor
  · intro hL ed hed
    obtain ⟨u, hu, huw₀⟩ := mem_icReachStar_iff.mp hed
    have huw := reflTransGen_liveStep_of_consistent hL₀ hL hu huw₀
    have heq : icNodeState Z L u ed = icNodeState Z L₀ u ed :=
      congrFun ((hL ⟨u, hu⟩).symm.trans (hL₀ ⟨u, hu⟩)) ed
    have hedL : ed.1.1 ∈ icReachStar Z L {u} :=
      mem_icReachStar_iff.mpr ⟨u, Finset.mem_singleton_self u, huw⟩
    have hedL₀ : ed.1.1 ∈ icReachStar Z L₀ {u} :=
      mem_icReachStar_iff.mpr ⟨u, Finset.mem_singleton_self u, huw₀⟩
    rw [icNodeState_apply_of_mem Z L hedL, icNodeState_apply_of_mem Z L₀ hedL₀] at heq
    cases h1 : L ed <;> cases h2 : L₀ ed <;> simp_all
  · intro hagree
    have hreach : ∀ {u : E} (hu : u ∈ ψ.dom) {v : E},
        Relation.ReflTransGen (liveStep Z L) u v ↔ Relation.ReflTransGen (liveStep Z L₀) u v := by
      intro u hu v
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · induction h with
        | refl => exact Relation.ReflTransGen.refl
        | @tail w y _ hwy ih =>
          obtain ⟨hmem, htrue⟩ := liveStep_iff.mp hwy
          have hw : w ∈ icReachStar Z L₀ ψ.dom := mem_icReachStar_iff.mpr ⟨u, hu, ih⟩
          exact Relation.ReflTransGen.tail ih
            (liveStep_iff.mpr ⟨hmem, (hagree ⟨(w, y), hmem⟩ hw).symm.trans htrue⟩)
      · induction h with
        | refl => exact Relation.ReflTransGen.refl
        | @tail w y hw₀ hwy ih =>
          obtain ⟨hmem, htrue⟩ := liveStep_iff.mp hwy
          have hw : w ∈ icReachStar Z L₀ ψ.dom := mem_icReachStar_iff.mpr ⟨u, hu, hw₀⟩
          exact Relation.ReflTransGen.tail ih
            (liveStep_iff.mpr ⟨hmem, (hagree ⟨(w, y), hmem⟩ hw).trans htrue⟩)
    intro ⟨u, hu⟩; rw [hL₀ ⟨u, hu⟩]; ext ed
    have heq_mem : ed.1.1 ∈ icReachStar Z L {u} ↔ ed.1.1 ∈ icReachStar Z L₀ {u} := by
      simp only [mem_icReachStar_iff, Finset.mem_singleton, exists_eq_left]; exact hreach hu
    by_cases hed : ed.1.1 ∈ icReachStar Z L₀ {u}
    · have hed_dom : ed.1.1 ∈ icReachStar Z L₀ ψ.dom :=
        icReachStar_mono Z L₀ (Finset.singleton_subset_iff.mpr hu) hed
      rw [icNodeState_apply_of_mem Z L (heq_mem.mpr hed), icNodeState_apply_of_mem Z L₀ hed,
        hagree ed hed_dom]
    · rw [icNodeState_apply_of_notMem Z L (fun h ↦ hed (heq_mem.mp h)),
        icNodeState_apply_of_notMem Z L₀ hed]

private lemma reflTransGen_of_closed_of_agree {E : Type*} {Z : Finset (E × E)}
    {L' L : ↥Z → Bool} {A' : Finset E} (hA' : ∀ x y, x ∈ A' → liveStep Z L' x y → y ∈ A')
    (hagree : ∀ ed : ↥Z, ed.1.1 ∉ A' → L' ed = L ed)
    {x v : E} (hreach : Relation.ReflTransGen (liveStep Z L') x v) (hv : v ∉ A') :
    Relation.ReflTransGen (liveStep Z L) x v := by
  induction hreach with
  | refl => exact Relation.ReflTransGen.refl
  | @tail w y _ hwy ih =>
    have hw : w ∉ A' := fun hwA ↦ hv (hA' w y hwA hwy)
    obtain ⟨hmem, htrue⟩ := liveStep_iff.mp hwy
    exact Relation.ReflTransGen.tail (ih hw)
      (liveStep_iff.mpr ⟨hmem, (hagree ⟨(w, y), hmem⟩ hw).symm.trans htrue⟩)

private lemma icReachStar_sdiff_subset_of_agree {E : Type*} [Fintype E] [DecidableEq E]
    {Z : Finset (E × E)} {ψ ψ' : PartialRealization E (↥Z → EdgeObs)} (hle : ψ ≤ ψ')
    {L' L : ↥Z → Bool} (hL' : ψ'.ConsistentWith (icNodeState Z L'))
    (hL : ψ.ConsistentWith (icNodeState Z L))
    (hagree : ∀ ed : ↥Z, ed.1.1 ∉ icReachStar Z L' ψ'.dom → L' ed = L ed) (e : E) :
    icReachStar Z L' (insert e ψ'.dom) \ icReachStar Z L' ψ'.dom ⊆
      icReachStar Z L (insert e ψ.dom) \ icReachStar Z L ψ.dom := by
  intro v hv; obtain ⟨hv_ins', hv_not'⟩ := Finset.mem_sdiff.mp hv
  have hsub_dom : icReachStar Z L ψ.dom ⊆ icReachStar Z L' ψ'.dom := by
    rw [icReachStar_eq_of_consistent hL (hL'.of_le hle)]
    exact icReachStar_mono Z L' (PartialRealization.dom_mono hle)
  have hv_not : v ∉ icReachStar Z L ψ.dom := fun h ↦ hv_not' (hsub_dom h)
  rw [icReachStar_insert] at hv_ins'
  obtain ⟨u, hu, hreach'⟩ := mem_icReachStar_iff.mp
    ((Finset.mem_union.mp hv_ins').resolve_right hv_not')
  rw [Finset.mem_singleton] at hu; subst hu
  have hreach := reflTransGen_of_closed_of_agree
    (fun _ _ ha hab ↦ icReachStar_closed ha hab) hagree hreach' hv_not'
  exact Finset.mem_sdiff.mpr ⟨(icReachStar_insert Z L u ψ.dom).symm ▸
    Finset.mem_union_left _ (mem_icReachStar_iff.mpr ⟨u, Finset.mem_singleton_self u, hreach⟩),
    hv_not⟩

private lemma icReachPlus_sdiff_subset_of_agree {E : Type*} [Fintype E] [DecidableEq E]
    {Z : Finset (E × E)} {ψ ψ' : PartialRealization E (↥Z → EdgeObs)} (hle : ψ ≤ ψ')
    {L' L : ↥Z → Bool} (hL' : ψ'.ConsistentWith (icNodeState Z L'))
    (hL : ψ.ConsistentWith (icNodeState Z L))
    (hagree : ∀ ed : ↥Z, ed.1.1 ∉ icReachStar Z L' ψ'.dom → L' ed = L ed) (e : E) :
    icReachPlus Z L' (insert e ψ'.dom) \ icReachPlus Z L' ψ'.dom ⊆
      icReachPlus Z L (insert e ψ.dom) \ icReachPlus Z L ψ.dom := by
  intro v hv; obtain ⟨hv_ins', hv_not'⟩ := Finset.mem_sdiff.mp hv
  have hsub_dom : icReachPlus Z L ψ.dom ⊆ icReachPlus Z L' ψ'.dom := by
    rw [icReachPlus_eq_of_consistent hL (hL'.of_le hle)]
    exact icReachPlus_mono Z L' (PartialRealization.dom_mono hle)
  have hv_not : v ∉ icReachPlus Z L ψ.dom := fun h ↦ hv_not' (hsub_dom h)
  rw [icReachPlus_insert] at hv_ins'
  obtain ⟨u, hu, ht'⟩ := mem_icReachPlus_iff.mp
    ((Finset.mem_union.mp hv_ins').resolve_right hv_not')
  rw [Finset.mem_singleton] at hu; subst hu
  obtain ⟨w, huw', hwv'⟩ := Relation.TransGen.tail'_iff.mp ht'
  have hw : w ∉ icReachStar Z L' ψ'.dom :=
    fun hwA ↦ hv_not' (icReachPlus_of_icReachStar_of_liveStep hwA hwv')
  have huw := reflTransGen_of_closed_of_agree
    (fun _ _ ha hab ↦ icReachStar_closed ha hab) hagree huw' hw
  obtain ⟨hmem, htrue⟩ := liveStep_iff.mp hwv'
  have hwv : liveStep Z L w v :=
    liveStep_iff.mpr ⟨hmem, (hagree ⟨(w, v), hmem⟩ hw).symm.trans htrue⟩
  exact Finset.mem_sdiff.mpr ⟨(icReachPlus_insert Z L u ψ.dom).symm ▸
    Finset.mem_union_left _ (mem_icReachPlus_iff.mpr ⟨u, Finset.mem_singleton_self u,
      Relation.TransGen.tail' huw hwv⟩), hv_not⟩

private def patchWorld {I O : Type*} [DecidableEq I] (L₀ : I → O) (A : Finset I)
    (L : I → O) (i : I) : O :=
  if i ∈ A then L₀ i else L i

private lemma sum_prodPMF_filter_patch {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O]
    [DecidableEq O] (P : I → PMF O) (A : Finset I) (L₀ : I → O) (F : (I → O) → ℝ) :
    (∑ L : I → O,
      if ∀ x ∈ A, L x = L₀ x then (ProbabilityTheory.prodPMF P L).toReal * F L else 0) =
      (∏ x ∈ A, (P x (L₀ x)).toReal) *
        ∑ L : I → O, (ProbabilityTheory.prodPMF P L).toReal * F (patchWorld L₀ A L) := by
  induction A using Finset.induction_on generalizing F with
  | empty =>
    have hpatch : ∀ L : I → O, patchWorld L₀ ∅ L = L := fun L ↦ by ext i; simp [patchWorld]
    simp only [Finset.notMem_empty, false_implies, implies_true, ↓reduceIte, Finset.prod_empty,
      one_mul, hpatch]
  | @insert a A ha ih =>
    have hrew : ∀ L : I → O,
        (if ∀ x ∈ insert a A, L x = L₀ x then
          (ProbabilityTheory.prodPMF P L).toReal * F L else 0) =
          if ∀ x ∈ A, L x = L₀ x then
            (ProbabilityTheory.prodPMF P L).toReal * (if L a = L₀ a then F L else 0)
          else 0 := fun L ↦ by
      simp only [Finset.mem_insert, forall_eq_or_imp]
      by_cases hA : ∀ x ∈ A, L x = L₀ x <;> by_cases haL : L a = L₀ a <;> simp [hA, haL]
    simp_rw [hrew]; rw [ih (fun L ↦ if L a = L₀ a then F L else 0)]
    have hpa : ∀ L : I → O, patchWorld L₀ A L a = L a := fun L ↦ by simp [patchWorld, ha]
    simp_rw [hpa]
    let Θ : I → Type _ := fun _ ↦ O
    let fP : ∀ i : I, Θ i → ℝ := fun i ↦ (P i).toProbDist
    have hterm : ∀ (b : O) (Lo : ProbabilityTheory.OtherTypes Θ a),
        (ProbabilityTheory.prodPMF P (ProbabilityTheory.extendProfile a b Lo)).toReal =
          (P a b).toReal * ProbabilityTheory.otherTypeDist fP a Lo := fun b Lo ↦ by
      rw [← PMF.toProbDist_apply, ProbabilityTheory.toProbDist_prodPMF,
        ProbabilityTheory.prodTypeDist_extendProfile]; rfl
    have hpins : ∀ (b : O) (Lo : ProbabilityTheory.OtherTypes Θ a),
        patchWorld L₀ (insert a A) (ProbabilityTheory.extendProfile a b Lo) =
          patchWorld L₀ A (ProbabilityTheory.extendProfile a (L₀ a) Lo) := fun b Lo ↦ by
      ext i; by_cases hi : i = a
      · subst hi; simp [patchWorld, ha, ProbabilityTheory.extendProfile_self]
      · simp [patchWorld, hi]
    have hlhs :
        (∑ L : I → O, (ProbabilityTheory.prodPMF P L).toReal *
          (if L a = L₀ a then F (patchWorld L₀ A L) else 0)) =
          (P a (L₀ a)).toReal * ∑ Lo : ProbabilityTheory.OtherTypes Θ a,
            ProbabilityTheory.otherTypeDist fP a Lo *
              F (patchWorld L₀ A (ProbabilityTheory.extendProfile a (L₀ a) Lo)) := by
      rw [ProbabilityTheory.sum_typeProfile_eq_sum_otherTypes (Θ := Θ) a,
        Finset.sum_eq_single (L₀ a)]
      · simp only [ProbabilityTheory.extendProfile_self, ↓reduceIte, hterm, mul_assoc,
          ← Finset.mul_sum]
      · intro b _ hb; exact Finset.sum_eq_zero fun Lo _ ↦ by
          simp [ProbabilityTheory.extendProfile_self, hb]
      · simp
    have hrhs :
        (∑ L : I → O, (ProbabilityTheory.prodPMF P L).toReal *
          F (patchWorld L₀ (insert a A) L)) =
          ∑ Lo : ProbabilityTheory.OtherTypes Θ a,
            ProbabilityTheory.otherTypeDist fP a Lo *
              F (patchWorld L₀ A (ProbabilityTheory.extendProfile a (L₀ a) Lo)) := by
      rw [ProbabilityTheory.sum_typeProfile_eq_sum_otherTypes (Θ := Θ) a]
      simp_rw [hterm, hpins, mul_assoc]
      have hconst : ∀ b : O,
          (∑ Lo : ProbabilityTheory.OtherTypes Θ a, (P a b).toReal *
            (ProbabilityTheory.otherTypeDist fP a Lo *
              F (patchWorld L₀ A (ProbabilityTheory.extendProfile a (L₀ a) Lo)))) =
            (P a b).toReal * ∑ Lo : ProbabilityTheory.OtherTypes Θ a,
              ProbabilityTheory.otherTypeDist fP a Lo *
                F (patchWorld L₀ A (ProbabilityTheory.extendProfile a (L₀ a) Lo)) :=
        fun _ ↦ (Finset.mul_sum _ _ _).symm
      simp_rw [hconst, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    rw [hlhs, hrhs, Finset.prod_insert ha]; ring

private lemma sum_viralMarketingPrior {E : Type*} [Fintype E] [DecidableEq E]
    (Z : Finset (E × E)) (edgeProb : ↥Z → ℝ) (h0 : ∀ e, 0 ≤ edgeProb e)
    (h1 : ∀ e, edgeProb e ≤ 1) (G : (E → (↥Z → EdgeObs)) → ℝ) :
    (∑ φ : E → (↥Z → EdgeObs), (viralMarketingPrior Z edgeProb h0 h1 φ).toReal * G φ) =
      ∑ L : ↥Z → Bool, (liveEdgePrior Z edgeProb h0 h1 L).toReal * G (icNodeState Z L) := by
  classical
  have hmap : ∀ φ : E → (↥Z → EdgeObs),
      (viralMarketingPrior Z edgeProb h0 h1 φ).toReal =
        ∑ L : ↥Z → Bool, if φ = icNodeState Z L then
          (liveEdgePrior Z edgeProb h0 h1 L).toReal else 0 := fun φ ↦ by
    rw [viralMarketingPrior_def, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun L _ ↦ by
        split_ifs
        · exact (liveEdgePrior Z edgeProb h0 h1).apply_ne_top L
        · exact ENNReal.zero_ne_top)]
    exact Finset.sum_congr rfl fun L _ ↦ by split_ifs <;> simp
  simp_rw [hmap, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  have hterm : ∀ φ : E → (↥Z → EdgeObs),
      (if φ = icNodeState Z L then (liveEdgePrior Z edgeProb h0 h1 L).toReal else 0) * G φ =
        if φ = icNodeState Z L then
          (liveEdgePrior Z edgeProb h0 h1 L).toReal * G (icNodeState Z L) else 0 := fun φ ↦ by
    by_cases hφ : φ = icNodeState Z L
    · subst hφ; simp
    · simp [hφ]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma condMarginal_viralMarketing_eq_sum_patch {E : Type*} [Fintype E] [DecidableEq E]
    {Z : Finset (E × E)} {edgeProb : ↥Z → ℝ} {h0 : ∀ e, 0 ≤ edgeProb e}
    {h1 : ∀ e, edgeProb e ≤ 1} (f : Finset E → (E → (↥Z → EdgeObs)) → ℝ) (e : E)
    {ψ : PartialRealization E (↥Z → EdgeObs)}
    (hψ : 0 < probConsistent (viralMarketingPrior Z edgeProb h0 h1) ψ)
    {L₀ : ↥Z → Bool} (hL₀ : ψ.ConsistentWith (icNodeState Z L₀)) :
    let obsEdges := Finset.univ.filter fun ed : ↥Z ↦ ed.1.1 ∈ icReachStar Z L₀ ψ.dom
    condMarginal f (viralMarketingPrior Z edgeProb h0 h1) e ψ =
      ∑ L : ↥Z → Bool, (liveEdgePrior Z edgeProb h0 h1 L).toReal *
        (f (insert e ψ.dom) (icNodeState Z (patchWorld L₀ obsEdges L)) -
          f ψ.dom (icNodeState Z (patchWorld L₀ obsEdges L))) := by
  classical intro obsEdges
  let P := fun ed : ↥Z ↦ bernoulliBoolPMF (edgeProb ed) (h0 ed) (h1 ed)
  let c : ℝ := ∏ ed ∈ obsEdges, (P ed (L₀ ed)).toReal
  have hcons_iff : ∀ L : ↥Z → Bool,
      ψ.ConsistentWith (icNodeState Z L) ↔ ∀ ed ∈ obsEdges, L ed = L₀ ed := fun L ↦ by
    simpa [obsEdges] using consistentWith_icNodeState_iff hL₀
  have hprob : probConsistent (viralMarketingPrior Z edgeProb h0 h1) ψ = c := by
    rw [probConsistent_def]
    have hsum := sum_viralMarketingPrior Z edgeProb h0 h1
      (fun φ ↦ if ψ.ConsistentWith φ then (1 : ℝ) else 0)
    simp only [mul_ite, mul_one, mul_zero] at hsum; rw [hsum]
    simp_rw [hcons_iff]
    have hpatch := sum_prodPMF_filter_patch P obsEdges L₀ (fun _ ↦ (1 : ℝ))
    simp only [mul_one] at hpatch
    change (∑ L : ↥Z → Bool,
      if ∀ ed ∈ obsEdges, L ed = L₀ ed then (ProbabilityTheory.prodPMF P L).toReal else 0) = c
    rw [hpatch, PMF.sum_toReal_eq_one, mul_one]
  have hmul :
      probConsistent (viralMarketingPrior Z edgeProb h0 h1) ψ *
          condMarginal f (viralMarketingPrior Z edgeProb h0 h1) e ψ =
        c * ∑ L : ↥Z → Bool, (liveEdgePrior Z edgeProb h0 h1 L).toReal *
          (f (insert e ψ.dom) (icNodeState Z (patchWorld L₀ obsEdges L)) -
            f ψ.dom (icNodeState Z (patchWorld L₀ obsEdges L))) := by
    rw [probConsistent_mul_condMarginal]
    have hsum := sum_viralMarketingPrior Z edgeProb h0 h1 (fun φ ↦
      if ψ.ConsistentWith φ then f (insert e ψ.dom) φ - f ψ.dom φ else 0)
    have hsimp :
        (∑ φ : E → (↥Z → EdgeObs),
          if ψ.ConsistentWith φ then
            (viralMarketingPrior Z edgeProb h0 h1 φ).toReal * (f (insert e ψ.dom) φ - f ψ.dom φ)
          else 0) =
          ∑ φ : E → (↥Z → EdgeObs), (viralMarketingPrior Z edgeProb h0 h1 φ).toReal *
            (if ψ.ConsistentWith φ then f (insert e ψ.dom) φ - f ψ.dom φ else 0) :=
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [hsimp, hsum]
    have hsimp2 :
        (∑ L : ↥Z → Bool, (liveEdgePrior Z edgeProb h0 h1 L).toReal *
          (if ψ.ConsistentWith (icNodeState Z L) then
            f (insert e ψ.dom) (icNodeState Z L) - f ψ.dom (icNodeState Z L) else 0)) =
          ∑ L : ↥Z → Bool, if ∀ ed ∈ obsEdges, L ed = L₀ ed then
            (liveEdgePrior Z edgeProb h0 h1 L).toReal *
              (f (insert e ψ.dom) (icNodeState Z L) - f ψ.dom (icNodeState Z L)) else 0 :=
      Finset.sum_congr rfl fun L _ ↦ by simp only [hcons_iff L]; split_ifs <;> simp
    rw [hsimp2]
    simpa [liveEdgePrior_def, c] using sum_prodPMF_filter_patch P obsEdges L₀
      (fun L ↦ f (insert e ψ.dom) (icNodeState Z L) - f ψ.dom (icNodeState Z L))
  rw [hprob] at hmul hψ; exact mul_left_cancel₀ hψ.ne' hmul

private noncomputable def worstCaseWorld {E : Type*} [Fintype E] (Z : Finset (E × E))
    (edgeProb : ↥Z → ℝ) (L₀ : ↥Z → Bool) (ψ : PartialRealization E (↥Z → EdgeObs))
    (ed : ↥Z) : Bool := by
  classical exact if ed.1.1 ∈ icReachStar Z L₀ ψ.dom then L₀ ed
    else if edgeProb ed = 1 then true else false

private lemma worstCaseWorld_mem_support {E : Type*} [Fintype E] {Z : Finset (E × E)}
    {edgeProb : ↥Z → ℝ} {h0 : ∀ e, 0 ≤ edgeProb e} {h1 : ∀ e, edgeProb e ≤ 1}
    {L₀ : ↥Z → Bool} (hL₀ : L₀ ∈ (liveEdgePrior Z edgeProb h0 h1).support)
    (ψ : PartialRealization E (↥Z → EdgeObs)) :
    worstCaseWorld Z edgeProb L₀ ψ ∈ (liveEdgePrior Z edgeProb h0 h1).support := by
  rw [mem_support_liveEdgePrior_iff]; intro ed; dsimp only [worstCaseWorld]
  split_ifs with hobs hprob1
  · exact (mem_support_liveEdgePrior_iff.mp hL₀) ed
  · exact mem_support_bernoulliBoolPMF_true_iff.mpr (by rw [hprob1]; exact zero_lt_one)
  · exact mem_support_bernoulliBoolPMF_false_iff.mpr (lt_of_le_of_ne (h1 ed) hprob1)

private lemma worstCaseWorld_consistentWith {E : Type*} [Fintype E] {Z : Finset (E × E)}
    (edgeProb : ↥Z → ℝ) {L₀ : ↥Z → Bool} {ψ : PartialRealization E (↥Z → EdgeObs)}
    (hL₀ : ψ.ConsistentWith (icNodeState Z L₀)) :
    ψ.ConsistentWith (icNodeState Z (worstCaseWorld Z edgeProb L₀ ψ)) :=
  (consistentWith_icNodeState_iff hL₀).mpr fun ed hed ↦ by simp [worstCaseWorld, hed]

private lemma worstCaseWorld_le_of_consistent {E : Type*} [Fintype E] {Z : Finset (E × E)}
    {edgeProb : ↥Z → ℝ} {h0 : ∀ e, 0 ≤ edgeProb e} {h1 : ∀ e, edgeProb e ≤ 1}
    {L₀ L : ↥Z → Bool} {ψ : PartialRealization E (↥Z → EdgeObs)}
    (hL₀ : ψ.ConsistentWith (icNodeState Z L₀))
    (hL_supp : L ∈ (liveEdgePrior Z edgeProb h0 h1).support)
    (hL_cons : ψ.ConsistentWith (icNodeState Z L)) :
    ∀ ed : ↥Z, worstCaseWorld Z edgeProb L₀ ψ ed = true → L ed = true := by
  intro ed hed; dsimp only [worstCaseWorld] at hed
  split_ifs at hed with hobs hprob1
  · exact ((consistentWith_icNodeState_iff hL₀).mp hL_cons ed hobs).trans hed
  · have hmem := (mem_support_liveEdgePrior_iff.mp hL_supp) ed
    cases hLed : L ed
    · rw [hLed] at hmem
      exact absurd (mem_support_bernoulliBoolPMF_false_iff.mp hmem) (by linarith [hprob1])
    · rfl

private lemma worstCaseMarginal_eq_worstCaseWorld {E : Type*} [Fintype E] [DecidableEq E]
    {Z : Finset (E × E)} {edgeProb : ↥Z → ℝ} {h0 : ∀ e, 0 ≤ edgeProb e}
    {h1 : ∀ e, edgeProb e ≤ 1} (f : Finset E → (E → (↥Z → EdgeObs)) → ℝ)
    (hmd : IsMinimalDependent f (viralMarketingPrior Z edgeProb h0 h1))
    (hmono : ∀ ⦃L₁ L₂ : ↥Z → Bool⦄ ⦃ψ : PartialRealization E (↥Z → EdgeObs)⦄ ⦃e : E⦄,
      ψ.ConsistentWith (icNodeState Z L₁) → ψ.ConsistentWith (icNodeState Z L₂) →
        (∀ ed : ↥Z, L₁ ed = true → L₂ ed = true) →
        f (insert e ψ.dom) (icNodeState Z L₁) - f ψ.dom (icNodeState Z L₁) ≤
          f (insert e ψ.dom) (icNodeState Z L₂) - f ψ.dom (icNodeState Z L₂))
    {ψ : PartialRealization E (↥Z → EdgeObs)}
    (hψ : 0 < probConsistent (viralMarketingPrior Z edgeProb h0 h1) ψ) {e : E} (he : e ∉ ψ.dom)
    {L₀ : ↥Z → Bool} (hL₀_supp : L₀ ∈ (liveEdgePrior Z edgeProb h0 h1).support)
    (hL₀_cons : ψ.ConsistentWith (icNodeState Z L₀)) :
    worstCaseMarginal f (viralMarketingPrior Z edgeProb h0 h1) e ψ =
      f (insert e ψ.dom) (icNodeState Z (worstCaseWorld Z edgeProb L₀ ψ)) -
        f ψ.dom (icNodeState Z (worstCaseWorld Z edgeProb L₀ ψ)) := by
  let p := viralMarketingPrior Z edgeProb h0 h1
  let Lwc := worstCaseWorld Z edgeProb L₀ ψ
  have hLwc_supp : Lwc ∈ (liveEdgePrior Z edgeProb h0 h1).support :=
    worstCaseWorld_mem_support hL₀_supp ψ
  have hLwc_cons : ψ.ConsistentWith (icNodeState Z Lwc) :=
    worstCaseWorld_consistentWith edgeProb hL₀_cons
  have hp_wc : icNodeState Z Lwc ∈ p.support :=
    mem_viralMarketingPrior_support_iff.mpr ⟨Lwc, hLwc_supp, rfl⟩
  refine le_antisymm ?_ ?_
  · let owc := icNodeState Z Lwc e
    have howc : owc ∈ condOutcomes p e ψ :=
      mem_condOutcomes_iff.mpr ⟨icNodeState Z Lwc, hp_wc, hLwc_cons, rfl⟩
    have hext : (ψ.extend e owc).ConsistentWith (icNodeState Z Lwc) :=
      (PartialRealization.extend_consistentWith_iff he).mpr ⟨hLwc_cons, rfl⟩
    have hle := worstCaseMarginal_le_of_mem_condOutcomes f howc
    have hcu_ext : condUtility f p (insert e ψ.dom) (ψ.extend e owc) =
        f (insert e ψ.dom) (icNodeState Z Lwc) := by
      simpa only [PartialRealization.dom_extend] using hmd.condUtility_eq hp_wc hext
    rwa [hcu_ext, hmd.condUtility_eq hp_wc hLwc_cons] at hle
  · obtain ⟨o, ho, hwc⟩ := exists_mem_condOutcomes_worstCaseMarginal_eq f e hψ
    obtain ⟨L, hL_supp, hL_ext⟩ := probConsistent_viralMarketingPrior_pos_iff.mp
      ((mem_condOutcomes_iff_probConsistent_extend_pos he).mp ho)
    have hL_cons : ψ.ConsistentWith (icNodeState Z L) :=
      ((PartialRealization.extend_consistentWith_iff he).mp hL_ext).1
    have hp_L : icNodeState Z L ∈ p.support :=
      mem_viralMarketingPrior_support_iff.mpr ⟨L, hL_supp, rfl⟩
    have hcu_ext : condUtility f p (insert e ψ.dom) (ψ.extend e o) =
        f (insert e ψ.dom) (icNodeState Z L) := by
      simpa only [PartialRealization.dom_extend] using hmd.condUtility_eq hp_L hL_ext
    rw [hwc, hcu_ext, hmd.condUtility_eq hp_L hL_cons]
    exact hmono hLwc_cons hL_cons (worstCaseWorld_le_of_consistent hL₀_cons hL_supp hL_cons)

end StructuralInvarianceAndConditioning

section PropositionThreeAndThirteen

/-! ### Propositions 3 and 13 for `viralMarketingUtility` and `viralMarketingLiteralUtility` -/

private lemma viralMarketingUtility_margin_mono {E : Type*} [Fintype E] [DecidableEq E]
    {Z : Finset (E × E)} {L₁ L₂ : ↥Z → Bool} {ψ : PartialRealization E (↥Z → EdgeObs)} {e : E}
    (h₁ : ψ.ConsistentWith (icNodeState Z L₁)) (h₂ : ψ.ConsistentWith (icNodeState Z L₂))
    (hL : ∀ ed : ↥Z, L₁ ed = true → L₂ ed = true) :
    viralMarketingUtility Z (insert e ψ.dom) (icNodeState Z L₁) -
        viralMarketingUtility Z ψ.dom (icNodeState Z L₁) ≤
      viralMarketingUtility Z (insert e ψ.dom) (icNodeState Z L₂) -
        viralMarketingUtility Z ψ.dom (icNodeState Z L₂) := by
  rw [viralMarketingUtility_icNodeState, viralMarketingUtility_icNodeState,
    viralMarketingUtility_icNodeState, viralMarketingUtility_icNodeState,
    icReachStar_eq_of_consistent h₁ h₂]
  exact sub_le_sub_right
    (Nat.cast_le.mpr (Finset.card_le_card (icReachStar_world_mono hL (insert e ψ.dom)))) _

private lemma viralMarketingLiteralUtility_margin_mono {E : Type*} [Fintype E] [DecidableEq E]
    {Z : Finset (E × E)} {L₁ L₂ : ↥Z → Bool} {ψ : PartialRealization E (↥Z → EdgeObs)} {e : E}
    (h₁ : ψ.ConsistentWith (icNodeState Z L₁)) (h₂ : ψ.ConsistentWith (icNodeState Z L₂))
    (hL : ∀ ed : ↥Z, L₁ ed = true → L₂ ed = true) :
    viralMarketingLiteralUtility Z (insert e ψ.dom) (icNodeState Z L₁) -
        viralMarketingLiteralUtility Z ψ.dom (icNodeState Z L₁) ≤
      viralMarketingLiteralUtility Z (insert e ψ.dom) (icNodeState Z L₂) -
        viralMarketingLiteralUtility Z ψ.dom (icNodeState Z L₂) := by
  rw [viralMarketingLiteralUtility_icNodeState, viralMarketingLiteralUtility_icNodeState,
    viralMarketingLiteralUtility_icNodeState, viralMarketingLiteralUtility_icNodeState,
    icReachPlus_eq_of_consistent h₁ h₂]
  have hle : ((icReachPlus Z L₁ (insert e ψ.dom)).card : ℝ) ≤
      (icReachPlus Z L₂ (insert e ψ.dom)).card :=
    Nat.cast_le.mpr (Finset.card_le_card (icReachPlus_world_mono hL (insert e ψ.dom)))
  linarith

private lemma viralMarketingUtility_margin_of_sdiff {E : Type*} [Fintype E] [DecidableEq E]
    (Z : Finset (E × E)) (L : ↥Z → Bool) (S : Finset E) (e : E) :
    viralMarketingUtility Z (insert e S) (icNodeState Z L) -
        viralMarketingUtility Z S (icNodeState Z L) =
      ((icReachStar Z L (insert e S) \ icReachStar Z L S).card : ℝ) := by
  rw [viralMarketingUtility_icNodeState, viralMarketingUtility_icNodeState]
  have hreal : ((icReachStar Z L (insert e S) \ icReachStar Z L S).card : ℝ) +
      ((icReachStar Z L S).card : ℝ) = ((icReachStar Z L (insert e S)).card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card
      (icReachStar_mono Z L (Finset.subset_insert e S))
  linarith

private lemma viralMarketingLiteralUtility_margin_of_sdiff {E : Type*} [Fintype E] [DecidableEq E]
    (Z : Finset (E × E)) (L : ↥Z → Bool) {S : Finset E} {e : E} (he : e ∉ S) :
    viralMarketingLiteralUtility Z (insert e S) (icNodeState Z L) -
        viralMarketingLiteralUtility Z S (icNodeState Z L) =
      ((icReachPlus Z L (insert e S) \ icReachPlus Z L S).card : ℝ) + 1 := by
  rw [viralMarketingLiteralUtility_icNodeState, viralMarketingLiteralUtility_icNodeState]
  have hreal : ((icReachPlus Z L (insert e S) \ icReachPlus Z L S).card : ℝ) +
      ((icReachPlus Z L S).card : ℝ) = ((icReachPlus Z L (insert e S)).card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card
      (icReachPlus_mono Z L (Finset.subset_insert e S))
  have hcard : ((insert e S).card : ℝ) = (S.card : ℝ) + 1 := by
    exact_mod_cast Finset.card_insert_of_notMem he
  linarith

private lemma worstCaseWorld_agree_of_le {E : Type*} [Fintype E] {Z : Finset (E × E)}
    (edgeProb : ↥Z → ℝ) {ψ ψ' : PartialRealization E (↥Z → EdgeObs)} (hle : ψ ≤ ψ')
    (L₀ : ↥Z → Bool) :
    ∀ ed : ↥Z, ed.1.1 ∉ icReachStar Z L₀ ψ'.dom →
      worstCaseWorld Z edgeProb L₀ ψ' ed = worstCaseWorld Z edgeProb L₀ ψ ed := by
  intro ed hed
  have hedψ : ed.1.1 ∉ icReachStar Z L₀ ψ.dom :=
    fun h ↦ hed (icReachStar_mono Z L₀ (PartialRealization.dom_mono hle) h)
  simp [worstCaseWorld, hed, hedψ]

private lemma patchWorld_agree_of_subset {I O : Type*} [DecidableEq I]
    {A A' : Finset I} (hsub : A ⊆ A') (L₀ L : I → O) :
    ∀ ed : I, ed ∉ A' → patchWorld L₀ A' L ed = patchWorld L₀ A L ed := by
  intro ed hed
  have hedA : ed ∉ A := fun h ↦ hed (hsub h)
  simp [patchWorld, hed, hedA]

/-- **Proposition 3 (`pro:3`)** for `viralMarketingUtility`: worst-case submodularity under
`viralMarketingPrior`. -/
theorem isWorstCaseSubmodular_viralMarketingUtility {E : Type*} [Fintype E] [DecidableEq E]
    (Z : Finset (E × E)) (edgeProb : ↥Z → ℝ) (h0 : ∀ e, 0 ≤ edgeProb e)
    (h1 : ∀ e, edgeProb e ≤ 1) :
    IsWorstCaseSubmodular (viralMarketingUtility Z) (viralMarketingPrior Z edgeProb h0 h1) := by
  rw [isWorstCaseSubmodular_iff]; intro ψ ψ' hle hψ' e he'
  have hψ := hψ'.trans_le (probConsistent_anti _ hle)
  have he : e ∉ ψ.dom := fun h ↦ he' (PartialRealization.dom_mono hle h)
  obtain ⟨L₀, hL₀_supp, hL₀_cons'⟩ := probConsistent_viralMarketingPrior_pos_iff.mp hψ'
  have hL₀_cons : ψ.ConsistentWith (icNodeState Z L₀) := hL₀_cons'.of_le hle
  rw [worstCaseMarginal_eq_worstCaseWorld _ (isMinimalDependent_viralMarketingUtility Z _)
      (fun _ _ _ _ h₁ h₂ hL ↦ viralMarketingUtility_margin_mono h₁ h₂ hL)
      hψ' he' hL₀_supp hL₀_cons',
    worstCaseMarginal_eq_worstCaseWorld _ (isMinimalDependent_viralMarketingUtility Z _)
      (fun _ _ _ _ h₁ h₂ hL ↦ viralMarketingUtility_margin_mono h₁ h₂ hL)
      hψ he hL₀_supp hL₀_cons,
    viralMarketingUtility_margin_of_sdiff, viralMarketingUtility_margin_of_sdiff]
  have hwc'_cons := worstCaseWorld_consistentWith edgeProb hL₀_cons'
  have hwc_cons := worstCaseWorld_consistentWith edgeProb hL₀_cons
  have hagree : ∀ ed : ↥Z, ed.1.1 ∉ icReachStar Z (worstCaseWorld Z edgeProb L₀ ψ') ψ'.dom →
      worstCaseWorld Z edgeProb L₀ ψ' ed = worstCaseWorld Z edgeProb L₀ ψ ed := fun ed hed ↦
    worstCaseWorld_agree_of_le edgeProb hle L₀ ed
      ((icReachStar_eq_of_consistent hwc'_cons hL₀_cons') ▸ hed)
  exact Nat.cast_le.mpr (Finset.card_le_card
    (icReachStar_sdiff_subset_of_agree hle hwc'_cons hwc_cons hagree e))

/-- **Proposition 3 (`pro:3`)** for `viralMarketingLiteralUtility`: worst-case submodularity under
`viralMarketingPrior`. -/
theorem isWorstCaseSubmodular_viralMarketingLiteralUtility {E : Type*} [Fintype E] [DecidableEq E]
    (Z : Finset (E × E)) (edgeProb : ↥Z → ℝ) (h0 : ∀ e, 0 ≤ edgeProb e)
    (h1 : ∀ e, edgeProb e ≤ 1) :
    IsWorstCaseSubmodular (viralMarketingLiteralUtility Z)
      (viralMarketingPrior Z edgeProb h0 h1) := by
  rw [isWorstCaseSubmodular_iff]; intro ψ ψ' hle hψ' e he'
  have hψ := hψ'.trans_le (probConsistent_anti _ hle)
  have he : e ∉ ψ.dom := fun h ↦ he' (PartialRealization.dom_mono hle h)
  obtain ⟨L₀, hL₀_supp, hL₀_cons'⟩ := probConsistent_viralMarketingPrior_pos_iff.mp hψ'
  have hL₀_cons : ψ.ConsistentWith (icNodeState Z L₀) := hL₀_cons'.of_le hle
  rw [worstCaseMarginal_eq_worstCaseWorld _ (isMinimalDependent_viralMarketingLiteralUtility Z _)
      (fun _ _ _ _ h₁ h₂ hL ↦ viralMarketingLiteralUtility_margin_mono h₁ h₂ hL)
      hψ' he' hL₀_supp hL₀_cons',
    worstCaseMarginal_eq_worstCaseWorld _ (isMinimalDependent_viralMarketingLiteralUtility Z _)
      (fun _ _ _ _ h₁ h₂ hL ↦ viralMarketingLiteralUtility_margin_mono h₁ h₂ hL)
      hψ he hL₀_supp hL₀_cons,
    viralMarketingLiteralUtility_margin_of_sdiff Z _ he',
    viralMarketingLiteralUtility_margin_of_sdiff Z _ he]
  have hwc'_cons := worstCaseWorld_consistentWith edgeProb hL₀_cons'
  have hwc_cons := worstCaseWorld_consistentWith edgeProb hL₀_cons
  have hagree : ∀ ed : ↥Z, ed.1.1 ∉ icReachStar Z (worstCaseWorld Z edgeProb L₀ ψ') ψ'.dom →
      worstCaseWorld Z edgeProb L₀ ψ' ed = worstCaseWorld Z edgeProb L₀ ψ ed := fun ed hed ↦
    worstCaseWorld_agree_of_le edgeProb hle L₀ ed
      ((icReachStar_eq_of_consistent hwc'_cons hL₀_cons') ▸ hed)
  exact add_le_add (Nat.cast_le.mpr (Finset.card_le_card
    (icReachPlus_sdiff_subset_of_agree hle hwc'_cons hwc_cons hagree e))) le_rfl

/-- Adaptive submodularity of `viralMarketingUtility` under `viralMarketingPrior`. -/
theorem isAdaptiveSubmodular_viralMarketingUtility {E : Type*} [Fintype E] [DecidableEq E]
    (Z : Finset (E × E)) (edgeProb : ↥Z → ℝ) (h0 : ∀ e, 0 ≤ edgeProb e)
    (h1 : ∀ e, edgeProb e ≤ 1) :
    IsAdaptiveSubmodular (viralMarketingUtility Z) (viralMarketingPrior Z edgeProb h0 h1) := by
  rw [isAdaptiveSubmodular_iff]; intro ψ ψ' hle hψ' e _
  have hψ := hψ'.trans_le (probConsistent_anti _ hle)
  obtain ⟨L₀, _, hL₀_cons'⟩ := probConsistent_viralMarketingPrior_pos_iff.mp hψ'
  have hL₀_cons : ψ.ConsistentWith (icNodeState Z L₀) := hL₀_cons'.of_le hle
  rw [condMarginal_viralMarketing_eq_sum_patch (viralMarketingUtility Z) e hψ' hL₀_cons',
    condMarginal_viralMarketing_eq_sum_patch (viralMarketingUtility Z) e hψ hL₀_cons]
  refine Finset.sum_le_sum fun L _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [viralMarketingUtility_margin_of_sdiff, viralMarketingUtility_margin_of_sdiff]
  let A' := Finset.univ.filter fun ed : ↥Z ↦ ed.1.1 ∈ icReachStar Z L₀ ψ'.dom
  let A := Finset.univ.filter fun ed : ↥Z ↦ ed.1.1 ∈ icReachStar Z L₀ ψ.dom
  have hL'_cons : ψ'.ConsistentWith (icNodeState Z (patchWorld L₀ A' L)) :=
    (consistentWith_icNodeState_iff hL₀_cons').mpr fun ed hed ↦ by simp [patchWorld, A', hed]
  have hL_cons : ψ.ConsistentWith (icNodeState Z (patchWorld L₀ A L)) :=
    (consistentWith_icNodeState_iff hL₀_cons).mpr fun ed hed ↦ by simp [patchWorld, A, hed]
  have hsub : A ⊆ A' := fun ed hed ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    icReachStar_mono Z L₀ (PartialRealization.dom_mono hle) (Finset.mem_filter.mp hed).2⟩
  have hagree : ∀ ed : ↥Z, ed.1.1 ∉ icReachStar Z (patchWorld L₀ A' L) ψ'.dom →
      patchWorld L₀ A' L ed = patchWorld L₀ A L ed := fun ed hed ↦ by
    rw [icReachStar_eq_of_consistent hL'_cons hL₀_cons'] at hed
    exact patchWorld_agree_of_subset hsub L₀ L ed (by simp [A', hed])
  exact Nat.cast_le.mpr (Finset.card_le_card
    (icReachStar_sdiff_subset_of_agree hle hL'_cons hL_cons hagree e))

/-- Adaptive submodularity of `viralMarketingLiteralUtility` under `viralMarketingPrior`. -/
theorem isAdaptiveSubmodular_viralMarketingLiteralUtility {E : Type*} [Fintype E] [DecidableEq E]
    (Z : Finset (E × E)) (edgeProb : ↥Z → ℝ) (h0 : ∀ e, 0 ≤ edgeProb e)
    (h1 : ∀ e, edgeProb e ≤ 1) :
    IsAdaptiveSubmodular (viralMarketingLiteralUtility Z)
      (viralMarketingPrior Z edgeProb h0 h1) := by
  rw [isAdaptiveSubmodular_iff]; intro ψ ψ' hle hψ' e he'
  have hψ := hψ'.trans_le (probConsistent_anti _ hle)
  have he : e ∉ ψ.dom := fun h ↦ he' (PartialRealization.dom_mono hle h)
  obtain ⟨L₀, _, hL₀_cons'⟩ := probConsistent_viralMarketingPrior_pos_iff.mp hψ'
  have hL₀_cons : ψ.ConsistentWith (icNodeState Z L₀) := hL₀_cons'.of_le hle
  rw [condMarginal_viralMarketing_eq_sum_patch (viralMarketingLiteralUtility Z) e hψ' hL₀_cons',
    condMarginal_viralMarketing_eq_sum_patch (viralMarketingLiteralUtility Z) e hψ hL₀_cons]
  refine Finset.sum_le_sum fun L _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [viralMarketingLiteralUtility_margin_of_sdiff Z _ he',
    viralMarketingLiteralUtility_margin_of_sdiff Z _ he]
  let A' := Finset.univ.filter fun ed : ↥Z ↦ ed.1.1 ∈ icReachStar Z L₀ ψ'.dom
  let A := Finset.univ.filter fun ed : ↥Z ↦ ed.1.1 ∈ icReachStar Z L₀ ψ.dom
  have hL'_cons : ψ'.ConsistentWith (icNodeState Z (patchWorld L₀ A' L)) :=
    (consistentWith_icNodeState_iff hL₀_cons').mpr fun ed hed ↦ by simp [patchWorld, A', hed]
  have hL_cons : ψ.ConsistentWith (icNodeState Z (patchWorld L₀ A L)) :=
    (consistentWith_icNodeState_iff hL₀_cons).mpr fun ed hed ↦ by simp [patchWorld, A, hed]
  have hsub : A ⊆ A' := fun ed hed ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    icReachStar_mono Z L₀ (PartialRealization.dom_mono hle) (Finset.mem_filter.mp hed).2⟩
  have hagree : ∀ ed : ↥Z, ed.1.1 ∉ icReachStar Z (patchWorld L₀ A' L) ψ'.dom →
      patchWorld L₀ A' L ed = patchWorld L₀ A L ed := fun ed hed ↦ by
    rw [icReachStar_eq_of_consistent hL'_cons hL₀_cons'] at hed
    exact patchWorld_agree_of_subset hsub L₀ L ed (by simp [A', hed])
  exact add_le_add (Nat.cast_le.mpr (Finset.card_le_card
    (icReachPlus_sdiff_subset_of_agree hle hL'_cons hL_cons hagree e))) le_rfl

/-- **Section 5.4 Proposition (`pro:13`)** for `viralMarketingUtility`. -/
theorem viralMarketingUtility_robust_conditions {E : Type*} [Fintype E] [DecidableEq E]
    (Z : Finset (E × E)) (edgeProb : ↥Z → ℝ) (h0 : ∀ e, 0 ≤ edgeProb e)
    (h1 : ∀ e, edgeProb e ≤ 1) :
    IsWorstCaseMonotone (viralMarketingUtility Z) (viralMarketingPrior Z edgeProb h0 h1) ∧
      IsWorstCaseSubmodular (viralMarketingUtility Z) (viralMarketingPrior Z edgeProb h0 h1) ∧
      IsAdaptiveSubmodular (viralMarketingUtility Z) (viralMarketingPrior Z edgeProb h0 h1) ∧
      IsMinimalDependent (viralMarketingUtility Z) (viralMarketingPrior Z edgeProb h0 h1) :=
  ⟨isWorstCaseMonotone_viralMarketingUtility Z _,
    isWorstCaseSubmodular_viralMarketingUtility Z edgeProb h0 h1,
    isAdaptiveSubmodular_viralMarketingUtility Z edgeProb h0 h1,
    isMinimalDependent_viralMarketingUtility Z _⟩

/-- **Section 5.4 Proposition (`pro:13`)** for `viralMarketingLiteralUtility`. -/
theorem viralMarketingLiteralUtility_robust_conditions {E : Type*} [Fintype E] [DecidableEq E]
    (Z : Finset (E × E)) (edgeProb : ↥Z → ℝ) (h0 : ∀ e, 0 ≤ edgeProb e)
    (h1 : ∀ e, edgeProb e ≤ 1) :
    IsWorstCaseMonotone (viralMarketingLiteralUtility Z)
        (viralMarketingPrior Z edgeProb h0 h1) ∧
      IsWorstCaseSubmodular (viralMarketingLiteralUtility Z)
        (viralMarketingPrior Z edgeProb h0 h1) ∧
      IsAdaptiveSubmodular (viralMarketingLiteralUtility Z)
        (viralMarketingPrior Z edgeProb h0 h1) ∧
      IsMinimalDependent (viralMarketingLiteralUtility Z)
        (viralMarketingPrior Z edgeProb h0 h1) :=
  ⟨isWorstCaseMonotone_viralMarketingLiteralUtility Z _,
    isWorstCaseSubmodular_viralMarketingLiteralUtility Z edgeProb h0 h1,
    isAdaptiveSubmodular_viralMarketingLiteralUtility Z edgeProb h0 h1,
    isMinimalDependent_viralMarketingLiteralUtility Z _⟩

end PropositionThreeAndThirteen

section BenchmarkWitness

/-! ### Non-degenerate 3-node Independent Cascade benchmark witness -/

private def chainEdges3 : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 2)}

private noncomputable def halfProb (_ : ↥chainEdges3) : ℝ := 1 / 2

private lemma halfProb_nonneg (e : ↥chainEdges3) : 0 ≤ halfProb e := by
  dsimp [halfProb]; norm_num

private lemma halfProb_le_one (e : ↥chainEdges3) : halfProb e ≤ 1 := by
  dsimp [halfProb]; norm_num

private lemma e01_mem : ((0 : Fin 3), (1 : Fin 3)) ∈ chainEdges3 := by decide
private lemma e12_mem : ((1 : Fin 3), (2 : Fin 3)) ∈ chainEdges3 := by decide
private def e01 : ↥chainEdges3 := ⟨(0, 1), e01_mem⟩
private def e12 : ↥chainEdges3 := ⟨(1, 2), e12_mem⟩
private lemma e01_ne_e12 : e01 ≠ e12 := by decide

private lemma chainEdges3_edge_cases (ed : ↥chainEdges3) : ed = e01 ∨ ed = e12 := by
  rcases ed with ⟨p, hp⟩
  have hmem : p = (0, 1) ∨ p = (1, 2) := by simpa [chainEdges3] using hp
  rcases hmem with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private def chainWorld (b0 b1 : Bool) (ed : ↥chainEdges3) : Bool :=
  if ed = e01 then b0 else b1

private lemma sum_chainEdges3_worlds (g : (↥chainEdges3 → Bool) → ℝ) :
    ∑ L : ↥chainEdges3 → Bool, g L = ∑ b0 : Bool, ∑ b1 : Bool, g (chainWorld b0 b1) := by
  let eqv : (Bool × Bool) ≃ (↥chainEdges3 → Bool) :=
    { toFun := fun ⟨b0, b1⟩ ↦ chainWorld b0 b1
      invFun := fun L ↦ (L e01, L e12)
      left_inv := fun ⟨b0, b1⟩ ↦ by simp [chainWorld, e01_ne_e12.symm]
      right_inv := fun L ↦ by
        ext ed; rcases chainEdges3_edge_cases ed with rfl | rfl <;>
          simp [chainWorld, e01_ne_e12.symm] }
  rw [← eqv.sum_comp, Fintype.sum_prod_type]; rfl

private lemma chainWorld_liveStep_iff (b0 b1 : Bool) (u v : Fin 3) :
    liveStep chainEdges3 (chainWorld b0 b1) u v ↔
      (u = 0 ∧ v = 1 ∧ b0 = true) ∨ (u = 1 ∧ v = 2 ∧ b1 = true) := by
  rw [liveStep_iff]
  constructor
  · rintro ⟨hmem, htrue⟩
    have hmem' : (u, v) = (0, 1) ∨ (u, v) = (1, 2) := by simpa [chainEdges3] using hmem
    rcases hmem' with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
      have he : (⟨(0, 1), hmem⟩ : ↥chainEdges3) = e01 := rfl
      exact Or.inl ⟨rfl, rfl, by simpa [chainWorld, he] using htrue⟩
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
      have he : (⟨(1, 2), hmem⟩ : ↥chainEdges3) = e12 := rfl
      exact Or.inr ⟨rfl, rfl, by simpa [chainWorld, he, e01_ne_e12.symm] using htrue⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · have he : (⟨(0, 1), e01_mem⟩ : ↥chainEdges3) = e01 := rfl
      exact ⟨e01_mem, by simp [chainWorld, he]⟩
    · have he : (⟨(1, 2), e12_mem⟩ : ↥chainEdges3) = e12 := rfl
      exact ⟨e12_mem, by simp [chainWorld, he, e01_ne_e12.symm]⟩

private lemma card_icReachStar_chain3_zero (b0 b1 : Bool) :
    (icReachStar chainEdges3 (chainWorld b0 b1) {0}).card =
      if b0 then (if b1 then 3 else 2) else 1 := by
  have hreach_eq : ∀ v : Fin 3,
      Relation.ReflTransGen (liveStep chainEdges3 (chainWorld b0 b1)) 0 v ↔
        v = 0 ∨ (v = 1 ∧ b0 = true) ∨ (v = 2 ∧ b0 = true ∧ b1 = true) := by
    intro v; constructor
    · intro h
      induction h with
      | refl => exact Or.inl rfl
      | @tail w y _ hwy ih =>
        rcases (chainWorld_liveStep_iff b0 b1 w y).mp hwy with
          ⟨rfl, rfl, hb0⟩ | ⟨rfl, rfl, hb1⟩
        · exact Or.inr (Or.inl ⟨rfl, hb0⟩)
        · rcases ih with h | ⟨_, hb0⟩ | ⟨h, _, _⟩
          · cases h
          · exact Or.inr (Or.inr ⟨rfl, hb0, hb1⟩)
          · cases h
    · rintro (rfl | ⟨rfl, hb0⟩ | ⟨rfl, hb0, hb1⟩)
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single
          ((chainWorld_liveStep_iff b0 b1 0 1).mpr (Or.inl ⟨rfl, rfl, hb0⟩))
      · exact Relation.ReflTransGen.tail
          (Relation.ReflTransGen.single
            ((chainWorld_liveStep_iff b0 b1 0 1).mpr (Or.inl ⟨rfl, rfl, hb0⟩)))
          ((chainWorld_liveStep_iff b0 b1 1 2).mpr (Or.inr ⟨rfl, rfl, hb1⟩))
  cases b0 <;> cases b1
  · have hs : icReachStar chainEdges3 (chainWorld false false) {0} = {0} := by
      ext v; simp [hreach_eq v]
    rw [hs]; decide
  · have hs : icReachStar chainEdges3 (chainWorld false true) {0} = {0} := by
      ext v; simp [hreach_eq v]
    rw [hs]; decide
  · have hs : icReachStar chainEdges3 (chainWorld true false) {0} = {0, 1} := by
      ext v; simp [hreach_eq v]
    rw [hs]; decide
  · have hs : icReachStar chainEdges3 (chainWorld true true) {0} = {0, 1, 2} := by
      ext v; simp [hreach_eq v]
    rw [hs]; decide

private lemma card_icReachPlus_chain3_zero (b0 b1 : Bool) :
    (icReachPlus chainEdges3 (chainWorld b0 b1) {0}).card =
      if b0 then (if b1 then 2 else 1) else 0 := by
  have h0not : ¬ Relation.TransGen (liveStep chainEdges3 (chainWorld b0 b1)) 0 0 := by
    intro h; obtain ⟨w, _, hw0⟩ := Relation.TransGen.tail'_iff.mp h
    rcases (chainWorld_liveStep_iff b0 b1 w 0).mp hw0 with ⟨_, h0, _⟩ | ⟨_, h0, _⟩ <;> cases h0
  have hins : icReachStar chainEdges3 (chainWorld b0 b1) {0} =
      insert 0 (icReachPlus chainEdges3 (chainWorld b0 b1) {0}) := by
    ext v; simp only [mem_icReachStar_iff, mem_icReachPlus_iff, Finset.mem_singleton,
      exists_eq_left, Finset.mem_insert]
    exact Relation.reflTransGen_iff_eq_or_transGen
  have h0_not : (0 : Fin 3) ∉ icReachPlus chainEdges3 (chainWorld b0 b1) {0} := by
    simpa [mem_icReachPlus_iff] using h0not
  have hcard : (icReachStar chainEdges3 (chainWorld b0 b1) {0}).card =
      (icReachPlus chainEdges3 (chainWorld b0 b1) {0}).card + 1 := by
    rw [hins, Finset.card_insert_of_notMem h0_not]
  have hstar := card_icReachStar_chain3_zero b0 b1
  cases b0 <;> cases b1 <;> simp only [↓reduceIte, Bool.false_eq_true] at hstar ⊢ <;> omega

private lemma halfProb_world_toReal (b0 b1 : Bool) :
    (liveEdgePrior chainEdges3 halfProb halfProb_nonneg halfProb_le_one
      (chainWorld b0 b1)).toReal = 1 / 4 := by
  rw [toReal_liveEdgePrior_apply]
  have huniv : (Finset.univ : Finset ↥chainEdges3) = {e01, e12} := by
    ext ed; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact chainEdges3_edge_cases ed
  rw [huniv, Finset.prod_pair e01_ne_e12]
  cases b0 <;> cases b1 <;> simp [chainWorld, halfProb, e01_ne_e12.symm] <;> norm_num

/-- **Concrete 3-node Independent Cascade benchmark witness**: on the 3-node chain `0 → 1 → 2`
with edge probabilities `1 / 2`, the live-edge prior has full support, both
`viralMarketingUtility` and `viralMarketingLiteralUtility` satisfy all four robust adaptive
submodular maximization conditions, and node `0` attains worst-case marginal `1` and average-case
marginal `7 / 4` at `⊥`. -/
theorem exists_nondegenerate_viralMarketing_witness :
    ∃ (Z : Finset (Fin 3 × Fin 3)) (edgeProb : ↥Z → ℝ)
      (h0 : ∀ e, 0 ≤ edgeProb e) (h1 : ∀ e, edgeProb e ≤ 1),
      (∀ L : ↥Z → Bool, 0 < (liveEdgePrior Z edgeProb h0 h1 L).toReal) ∧
      condMarginal (viralMarketingUtility Z)
        (viralMarketingPrior Z edgeProb h0 h1) 0 ⊥ = 7 / 4 ∧
      worstCaseMarginal (viralMarketingUtility Z)
        (viralMarketingPrior Z edgeProb h0 h1) 0 ⊥ = 1 ∧
      condMarginal (viralMarketingLiteralUtility Z)
        (viralMarketingPrior Z edgeProb h0 h1) 0 ⊥ = 7 / 4 ∧
      worstCaseMarginal (viralMarketingLiteralUtility Z)
        (viralMarketingPrior Z edgeProb h0 h1) 0 ⊥ = 1 ∧
      (IsWorstCaseMonotone (viralMarketingUtility Z) (viralMarketingPrior Z edgeProb h0 h1) ∧
        IsWorstCaseSubmodular (viralMarketingUtility Z) (viralMarketingPrior Z edgeProb h0 h1) ∧
        IsAdaptiveSubmodular (viralMarketingUtility Z) (viralMarketingPrior Z edgeProb h0 h1) ∧
        IsMinimalDependent (viralMarketingUtility Z) (viralMarketingPrior Z edgeProb h0 h1)) ∧
      (IsWorstCaseMonotone (viralMarketingLiteralUtility Z)
          (viralMarketingPrior Z edgeProb h0 h1) ∧
        IsWorstCaseSubmodular (viralMarketingLiteralUtility Z)
          (viralMarketingPrior Z edgeProb h0 h1) ∧
        IsAdaptiveSubmodular (viralMarketingLiteralUtility Z)
          (viralMarketingPrior Z edgeProb h0 h1) ∧
        IsMinimalDependent (viralMarketingLiteralUtility Z)
          (viralMarketingPrior Z edgeProb h0 h1)) := by
  have hpos : 0 < probConsistent (viralMarketingPrior chainEdges3 halfProb
      halfProb_nonneg halfProb_le_one) ⊥ := by simp
  have hL₀_supp : chainWorld false false ∈
      (liveEdgePrior chainEdges3 halfProb halfProb_nonneg halfProb_le_one).support := by
    rw [mem_support_liveEdgePrior_iff]; intro ed
    have heq : chainWorld false false ed = false := by simp [chainWorld]
    rw [heq]; exact mem_support_bernoulliBoolPMF_false_iff.mpr (by dsimp [halfProb]; norm_num)
  have hL₀_cons : (⊥ : PartialRealization (Fin 3) (↥chainEdges3 → EdgeObs)).ConsistentWith
      (icNodeState chainEdges3 (chainWorld false false)) :=
    PartialRealization.bot_consistentWith _
  have hstar_empty : ∀ L : ↥chainEdges3 → Bool, icReachStar chainEdges3 L ∅ = ∅ :=
    fun L ↦ by ext v; simp
  have hplus_empty : ∀ L : ↥chainEdges3 → Bool, icReachPlus chainEdges3 L ∅ = ∅ :=
    fun L ↦ by ext v; simp
  have hpatch : ∀ L : ↥chainEdges3 → Bool,
      patchWorld (chainWorld false false)
        (Finset.univ.filter fun ed : ↥chainEdges3 ↦
          ed.1.1 ∈ icReachStar chainEdges3 (chainWorld false false)
            (⊥ : PartialRealization (Fin 3) (↥chainEdges3 → EdgeObs)).dom) L = L := by
    intro L; ext ed; simp [patchWorld, hstar_empty]
  have hwc : worstCaseWorld chainEdges3 halfProb (chainWorld false false)
      (⊥ : PartialRealization (Fin 3) (↥chainEdges3 → EdgeObs)) = chainWorld false false := by
    ext ed; simp [worstCaseWorld, hstar_empty, chainWorld, halfProb]
  refine ⟨chainEdges3, halfProb, halfProb_nonneg, halfProb_le_one, ?_, ?_, ?_, ?_, ?_,
    viralMarketingUtility_robust_conditions chainEdges3 halfProb halfProb_nonneg halfProb_le_one,
    viralMarketingLiteralUtility_robust_conditions chainEdges3 halfProb halfProb_nonneg
      halfProb_le_one⟩
  · intro L; rw [toReal_liveEdgePrior_apply]
    refine Finset.prod_pos fun ed _ ↦ ?_
    cases L ed with
    | false => simp [halfProb]; norm_num
    | true => simp [halfProb]
  · rw [condMarginal_viralMarketing_eq_sum_patch
      (viralMarketingUtility chainEdges3) 0 hpos hL₀_cons]
    simp_rw [hpatch, PartialRealization.dom_bot, Finset.insert_empty,
      viralMarketingUtility_icNodeState, hstar_empty, Finset.card_empty, Nat.cast_zero, sub_zero,
      sum_chainEdges3_worlds, halfProb_world_toReal, card_icReachStar_chain3_zero]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]; norm_num
  · rw [worstCaseMarginal_eq_worstCaseWorld _ (isMinimalDependent_viralMarketingUtility _ _)
      (fun _ _ _ _ h₁ h₂ hL ↦ viralMarketingUtility_margin_mono h₁ h₂ hL)
      hpos (Finset.notMem_empty 0) hL₀_supp hL₀_cons, hwc, PartialRealization.dom_bot,
      Finset.insert_empty, viralMarketingUtility_icNodeState, viralMarketingUtility_icNodeState,
      hstar_empty, Finset.card_empty, Nat.cast_zero, sub_zero, card_icReachStar_chain3_zero]
    norm_num
  · rw [condMarginal_viralMarketing_eq_sum_patch
      (viralMarketingLiteralUtility chainEdges3) 0 hpos hL₀_cons]
    simp_rw [hpatch, PartialRealization.dom_bot, Finset.insert_empty,
      viralMarketingLiteralUtility_icNodeState, hplus_empty, Finset.card_empty, Nat.cast_zero,
      add_zero, sub_zero, Finset.card_singleton, Nat.cast_one, sum_chainEdges3_worlds,
      halfProb_world_toReal, card_icReachPlus_chain3_zero]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]; norm_num
  · rw [worstCaseMarginal_eq_worstCaseWorld _
      (isMinimalDependent_viralMarketingLiteralUtility _ _)
      (fun _ _ _ _ h₁ h₂ hL ↦ viralMarketingLiteralUtility_margin_mono h₁ h₂ hL)
      hpos (Finset.notMem_empty 0) hL₀_supp hL₀_cons, hwc, PartialRealization.dom_bot,
      Finset.insert_empty, viralMarketingLiteralUtility_icNodeState,
      viralMarketingLiteralUtility_icNodeState, hplus_empty, Finset.card_empty, Nat.cast_zero,
      add_zero, sub_zero, Finset.card_singleton, Nat.cast_one, card_icReachPlus_chain3_zero]
    norm_num

end BenchmarkWitness

end Papers.arxiv_2107_11333
