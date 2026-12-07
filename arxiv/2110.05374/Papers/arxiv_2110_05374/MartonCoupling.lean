module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui-Ray Zhang, "When Janson meets
   McDiarmid: Bounded difference inequalities under graph-dependence", arXiv:2110.05374,
   https://arxiv.org/abs/2110.05374, DOI: https://doi.org/10.1016/j.spl.2021.109272. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2110_05374.Defs
public import Papers.arxiv_2110_05374.ExposureMartingale

import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Conditional Independence, Marton-Type Coupling, and Martingale-Difference Bounds on Forests

Formalizes non-parent suffix conditional independence on forests, the
Marton-type recursive coupling `(C1)`--`(C4)` with marginal laws `(A1)`--`(A2)`, and the bounded
martingale-difference step estimate on Standard Borel spaces in
`main1.tex` (`arXiv:2110.05374v2`, Section 3), proved under
standard Lean axioms. Errata: None.
-/

public section

namespace Papers.arxiv_2110_05374

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Topological Reindexing Helpers and Non-Parent Conditional Independence -/

section ForestConditionalIndependence

variable {V Ω₀ : Type*} [Fintype V] {α : V → Type*}

/-- Coordinates of `X` reindexed along the canonical topological ordering `forestOrder G c`. -/
noncomputable def forestReindexedVec (G : SimpleGraph V) (c : V → ℝ) (X : ∀ v, Ω₀ → α v)
    (j : Fin (Fintype.card V)) (ω : Ω₀) : α (forestOrder G c j) := X (forestOrder G c j) ω
theorem forestReindexedVec_def (G : SimpleGraph V) (c : V → ℝ) (X : ∀ v, Ω₀ → α v) :
    forestReindexedVec G c X = fun j ω ↦ X (forestOrder G c j) ω := by rfl
@[simp, grind =] theorem forestReindexedVec_apply (G : SimpleGraph V) (c : V → ℝ)
    (X : ∀ v, Ω₀ → α v) (j : Fin (Fintype.card V)) (ω : Ω₀) :
    forestReindexedVec G c X j ω = X (forestOrder G c j) ω := by rfl

/-- Pullback of an observable `f : (∀ v, α v) → ℝ` along `forestOrder G c`. -/
noncomputable def forestReindexedObs (G : SimpleGraph V) (c : V → ℝ) (f : (∀ v, α v) → ℝ)
    (y : ∀ j : Fin (Fintype.card V), α (forestOrder G c j)) : ℝ :=
  f (Equiv.piCongrLeft α (forestOrder G c) y)
theorem forestReindexedObs_def (G : SimpleGraph V) (c : V → ℝ) (f : (∀ v, α v) → ℝ) :
    forestReindexedObs G c f = fun y ↦ f (Equiv.piCongrLeft α (forestOrder G c) y) := by rfl
@[simp, grind =] theorem forestReindexedObs_apply (G : SimpleGraph V) (c : V → ℝ)
    (f : (∀ v, α v) → ℝ) (y : ∀ j : Fin (Fintype.card V), α (forestOrder G c j)) :
    forestReindexedObs G c f y = f (Equiv.piCongrLeft α (forestOrder G c) y) := by rfl
theorem forestReindexedObs_vecY (G : SimpleGraph V) (c : V → ℝ) (f : (∀ v, α v) → ℝ)
    (X : ∀ v, Ω₀ → α v) (ω : Ω₀) :
    forestReindexedObs G c f (vecY (forestReindexedVec G c X) ω) = f (fun v ↦ X v ω) := by
  rw [forestReindexedObs_apply]; congr 1; ext v; obtain ⟨j, rfl⟩ := (forestOrder G c).surjective v
  simp

/-- Extends a strict-prefix vector `x_lt` with coordinate `a` at `i` along `forestOrder G c`. -/
noncomputable abbrev forestJoinPrefix (G : SimpleGraph V) (c : V → ℝ) (i : Fin (Fintype.card V))
    (x_lt : ∀ j : strictPrefixFinset i, α (forestOrder G c j.1)) (a : α (forestOrder G c i)) :
    ∀ j : prefixFinset i, α (forestOrder G c j.1) :=
  joinStrictPrefix (β := fun j ↦ α (forestOrder G c j)) i x_lt a

/-- Restriction from `prefixFinset i` to `nonFringePrefixFinset G hG c i`. -/
noncomputable def projPrefixToNonFringe (G : SimpleGraph V) (hG : G.IsAcyclic) (c : V → ℝ)
    (i : Fin (Fintype.card V)) (x_le : ∀ j : prefixFinset i, α (forestOrder G c j.1)) :
    ∀ j : nonFringePrefixFinset G hG c i, α (forestOrder G c j.1) :=
  restrictSubVec (β := fun j ↦ α (forestOrder G c j))
    (fun _ hj ↦ mem_prefixFinset_iff.mpr ((mem_nonFringePrefixFinset_iff G hG c).mp hj).1.le) x_le

/-- Changing coordinate `i` leaves the projection to `nonFringePrefixFinset G hG c i` unchanged. -/
theorem projPrefixToNonFringe_joinStrictPrefix_eq (G : SimpleGraph V) (hG : G.IsAcyclic)
    (c : V → ℝ) (i : Fin (Fintype.card V))
    (x_lt : ∀ j : strictPrefixFinset i, α (forestOrder G c j.1)) (a b : α (forestOrder G c i)) :
    projPrefixToNonFringe G hG c i (forestJoinPrefix (α := α) G c i x_lt a) =
      projPrefixToNonFringe G hG c i (forestJoinPrefix (α := α) G c i x_lt b) := by
  funext j; simp [projPrefixToNonFringe, ((mem_nonFringePrefixFinset_iff G hG c).mp j.2).1]

private lemma measurable_of_eq {γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ]
    {f g : γ → δ} (hg : Measurable g) (h : ∀ x, f x = g x) : Measurable f := funext h ▸ hg

variable [MeasurableSpace Ω₀] [∀ v, MeasurableSpace (α v)]

/-- Measurability of the projection `projPrefixToNonFringe G hG c i`. -/
theorem measurable_projPrefixToNonFringe (G : SimpleGraph V) (hG : G.IsAcyclic) (c : V → ℝ)
    (i : Fin (Fintype.card V)) : Measurable (projPrefixToNonFringe (α := α) G hG c i) :=
  measurable_restrictSubVec (β := fun j ↦ α (forestOrder G c j))
    (fun _ hj ↦ mem_prefixFinset_iff.mpr ((mem_nonFringePrefixFinset_iff G hG c).mp hj).1.le)

/-- Independence of the fringe subtree variables from the joint non-fringe prefix and non-parent
suffix variables in a forest strong dependency graph. -/
theorem indepFun_fringeSubtree_nonFringe_nonParent {G : SimpleGraph V} (hG : G.IsAcyclic)
    (c : V → ℝ) {X : ∀ v, Ω₀ → α v} {μ : Measure Ω₀} (hdep : IsStrongDependencyGraph G X μ)
    (i : Fin (Fintype.card V)) :
    IndepFun (fun ω ↦ subVec (fringeSubtreeIdx G hG c i) (vecY (forestReindexedVec G c X) ω))
      (fun ω ↦ (subVec (nonFringePrefixFinset G hG c i) (vecY (forestReindexedVec G c X) ω),
        subVec (nonParentSuffixFinset G hG c i) (vecY (forestReindexedVec G c X) ω))) μ := by
  let e := forestOrder G c
  have hdisj : Disjoint (fringeSubtreeIdx G hG c i)
      (nonFringePrefixFinset G hG c i ∪ nonParentSuffixFinset G hG c i) :=
    Finset.disjoint_union_right.mpr ⟨disjoint_fringeSubtreeIdx_nonFringePrefixFinset hG c i,
      disjoint_fringeSubtreeIdx_nonParentSuffixFinset hG c i⟩
  have hind := ((isStrongDependencyGraph_reindex hdep e).indepFun_finset hdisj fun _ ha _ hb ↦
    not_adj_of_mem_fringeSubtreeIdx_of_mem_nonFringe_union_nonParent hG c ha hb).comp measurable_id
      ((measurable_restrictSubVec (β := fun j ↦ α (e j)) Finset.subset_union_left).prodMk
        (measurable_restrictSubVec (β := fun j ↦ α (e j)) Finset.subset_union_right))
  rw [show (fun ω ↦ subVec (fringeSubtreeIdx G hG c i) (vecY (forestReindexedVec G c X) ω)) =
      id ∘ fun ω (a : fringeSubtreeIdx G hG c i) ↦ X (e a.1) ω from funext fun ω ↦
        funext fun j ↦ by simp [e],
    show (fun ω ↦ (subVec (nonFringePrefixFinset G hG c i) (vecY (forestReindexedVec G c X) ω),
        subVec (nonParentSuffixFinset G hG c i) (vecY (forestReindexedVec G c X) ω))) =
      (fun a ↦ (restrictSubVec (β := fun j ↦ α (e j)) Finset.subset_union_left a,
        restrictSubVec (β := fun j ↦ α (e j)) Finset.subset_union_right a)) ∘
        fun ω (b : ↑(nonFringePrefixFinset G hG c i ∪ nonParentSuffixFinset G hG c i)) ↦ X (e b.1) ω
      from funext fun ω ↦ Prod.ext (funext fun j ↦ by simp [e]) (funext fun j ↦ by simp [e])]
  exact hind

variable [∀ v, StandardBorelSpace (α v)]

/-- Regular conditional distribution kernel of the non-parent suffix `X_{S_i}` given `X_T` under
`forestOrder G c`. -/
noncomputable def nonParentCondKernel (G : SimpleGraph V) (hG : G.IsAcyclic) (c : V → ℝ)
    (X : ∀ v, Ω₀ → α v) (μ : Measure Ω₀) [IsProbabilityMeasure μ] (i : Fin (Fintype.card V))
    (T : Finset (Fin (Fintype.card V))) : Kernel (∀ j : T, α (forestOrder G c j.1))
      (∀ j : nonParentSuffixFinset G hG c i, α (forestOrder G c j.1)) :=
  have _ := nonempty_pi_of_isProbabilityMeasure μ (forestReindexedVec G c X)
    (nonParentSuffixFinset G hG c i)
  condDistrib (fun ω ↦ subVec (nonParentSuffixFinset G hG c i) (vecY (forestReindexedVec G c X) ω))
    (fun ω ↦ subVec T (vecY (forestReindexedVec G c X) ω)) μ
theorem nonParentCondKernel_def (G : SimpleGraph V) (hG : G.IsAcyclic) (c : V → ℝ)
    (X : ∀ v, Ω₀ → α v) (μ : Measure Ω₀) [IsProbabilityMeasure μ] (i : Fin (Fintype.card V))
    (T : Finset (Fin (Fintype.card V)))
    [Nonempty (∀ j : nonParentSuffixFinset G hG c i, α (forestOrder G c j.1))] :
    nonParentCondKernel G hG c X μ i T =
      condDistrib (fun ω ↦ subVec (nonParentSuffixFinset G hG c i)
          (vecY (forestReindexedVec G c X) ω))
        (fun ω ↦ subVec T (vecY (forestReindexedVec G c X) ω)) μ := by rfl

/-- `nonParentCondKernel` is a Markov kernel. -/
instance isMarkovKernel_nonParentCondKernel (G : SimpleGraph V) (hG : G.IsAcyclic) (c : V → ℝ)
    (X : ∀ v, Ω₀ → α v) (μ : Measure Ω₀) [IsProbabilityMeasure μ] (i : Fin (Fintype.card V))
    (T : Finset (Fin (Fintype.card V))) : IsMarkovKernel (nonParentCondKernel G hG c X μ i T) := by
  unfold nonParentCondKernel; infer_instance

private lemma ae_eval_of_preimage_ne_zero {γ : Type*} [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {Z : Ω₀ → γ} (hZ : Measurable Z) {μ : Measure Ω₀}
    {P : γ → Prop} (hae : ∀ᵐ x ∂(μ.map Z), P x) {x : γ} (hx : μ {ω | Z ω = x} ≠ 0) : P x := by
  have hmx : μ.map Z {x} ≠ 0 := by rwa [Measure.map_apply hZ (measurableSet_singleton x)]
  by_contra hnp
  exact hmx (measure_mono_null (fun y hy ↦ (Set.mem_singleton_iff.mp hy) ▸ hnp) (ae_iff.mp hae))

private lemma condDistrib_singleton_eq_cond_of_ne_zero {γ δ : Type*} [MeasurableSpace γ]
    [MeasurableSpace δ] [MeasurableSingletonClass γ] [MeasurableSingletonClass δ]
    [StandardBorelSpace δ] [Nonempty δ] {X : Ω₀ → γ} {Z : Ω₀ → δ} (hX : Measurable X)
    (hZ : Measurable Z) {μ : Measure Ω₀} [IsProbabilityMeasure μ] {x : γ}
    (hx : μ {ω | X ω = x} ≠ 0) (z : δ) :
    condDistrib Z X μ x {z} = μ[{ω | Z ω = z} | {ω | X ω = x}] := by
  have hmx : μ.map X {x} ≠ 0 := by rwa [Measure.map_apply hX (measurableSet_singleton x)]
  rw [condDistrib_apply_of_ne_zero hX hZ x hmx {z},
    Measure.map_apply hX (measurableSet_singleton x),
    Measure.map_apply (hX.prodMk hZ) ((measurableSet_singleton x).prod (measurableSet_singleton z)),
    ProbabilityTheory.cond_apply (show MeasurableSet {ω | X ω = x} from
      hX (measurableSet_singleton x))]; rfl

/-- Kernel form of non-parent suffix conditional independence: conditioning `X_{S_i}` on `X_{≤ i}`
agrees `μ`-almost everywhere with conditioning on the non-fringe prefix `X_{W_i}`. -/
theorem condDistrib_nonParentSuffix_ae_eq {G : SimpleGraph V} (hG : G.IsAcyclic) (c : V → ℝ)
    {X : ∀ v, Ω₀ → α v} {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    (hdep : IsStrongDependencyGraph G X μ) (i : Fin (Fintype.card V)) :
    nonParentCondKernel G hG c X μ i (prefixFinset i) =ᵐ[
        μ.map (fun ω ↦ subVec (prefixFinset i) (vecY (forestReindexedVec G c X) ω))]
      (nonParentCondKernel G hG c X μ i (nonFringePrefixFinset G hG c i)).comap
        (projPrefixToNonFringe G hG c i) (measurable_projPrefixToNonFringe G hG c i) := by
  let Y := forestReindexedVec G c X; let βG := fun j ↦ α (forestOrder G c j)
  have _ := nonempty_pi_of_isProbabilityMeasure μ Y (nonParentSuffixFinset G hG c i)
  let T := fringeSubtreeIdx G hG c i; let W := nonFringePrefixFinset G hG c i
  let S := nonParentSuffixFinset G hG c i; let P := prefixFinset i
  let XT := fun ω ↦ subVec T (vecY Y ω); let XW := fun ω ↦ subVec W (vecY Y ω)
  let XS := fun ω ↦ subVec S (vecY Y ω); let XP := fun ω ↦ subVec P (vecY Y ω)
  have hY : ∀ j, Measurable (Y j) := fun j ↦ hdep.measurable (forestOrder G c j)
  have hXT : Measurable XT := (measurable_subVec _).comp (measurable_vecY hY)
  have hXW : Measurable XW := (measurable_subVec _).comp (measurable_vecY hY)
  have hXS : Measurable XS := (measurable_subVec _).comp (measurable_vecY hY)
  have hXP : Measurable XP := (measurable_subVec _).comp (measurable_vecY hY)
  have hind := indepFun_fringeSubtree_nonFringe_nonParent hG c hdep i
  let κW := nonParentCondKernel G hG c X μ i W
  rw [nonParentCondKernel_def]
  refine condDistrib_ae_eq_of_measure_eq_compProd hXP.aemeasurable hXS.aemeasurable ?_
  have hmemW : ∀ (j : P), j.1 ∉ T → j.1 ∈ W := fun j hj ↦ (Finset.mem_union.mp
    (Eq.mp (congrArg (j.1 ∈ ·) (fringeSubtreeIdx_union_nonFringePrefixFinset hG c i).symm)
      j.2)).resolve_left hj
  let mergeTW : (∀ j : T, βG j.1) → (∀ j : W, βG j.1) → ∀ j : P, βG j.1 := fun xT xW j ↦
    if hj : j.1 ∈ T then xT ⟨j.1, hj⟩ else xW ⟨j.1, hmemW j hj⟩
  have h_merge_m : Measurable fun p : (∀ j : T, βG j.1) × (∀ j : W, βG j.1) ↦ mergeTW p.1 p.2 := by
    refine Measurable.of_eval fun j ↦ ?_; by_cases hj : j.1 ∈ T
    · exact measurable_of_eq ((measurable_pi_apply (⟨j.1, hj⟩ : T)).comp measurable_fst)
        fun _ ↦ by simp [mergeTW, hj]
    · exact measurable_of_eq ((measurable_pi_apply (⟨j.1, hmemW j hj⟩ : W)).comp measurable_snd)
        fun _ ↦ by simp [mergeTW, hj]
  have h_merge_comp : ∀ ω, mergeTW (XT ω) (XW ω) = XP ω := fun ω ↦ by
    funext j; by_cases hj : j.1 ∈ T <;> simp [mergeTW, hj, XT, XW, XP]
  have h_proj_merge : ∀ xT xW, projPrefixToNonFringe G hG c i (mergeTW xT xW) = xW := fun xT xW ↦ by
    funext j; have hnotT : j.1 ∉ T := ((mem_nonFringePrefixFinset_iff G hG c).mp j.2).2
    simp [projPrefixToNonFringe, mergeTW, hnotT]
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.map_apply (hXP.prodMk hXS) (hA.prod hB), Measure.compProd_apply_prod hA hB]
  let Φ := fun p : (∀ j : T, βG j.1) × ((∀ j : W, βG j.1) × (∀ j : S, βG j.1)) ↦
    (mergeTW p.1 p.2.1, p.2.2)
  have hΦ : Measurable Φ :=
    (h_merge_m.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd)
  have hL : μ ((fun ω ↦ (XP ω, XS ω)) ⁻¹' (A ×ˢ B)) =
      ((μ.map XT).prod ((μ.map XW) ⊗ₘ κW)) (Φ ⁻¹' (A ×ˢ B)) := by
    rw [show κW = condDistrib XS XW μ from nonParentCondKernel_def G hG c X μ i W,
      compProd_map_condDistrib hXW.aemeasurable hXS.aemeasurable,
      ← (indepFun_iff_map_prod_eq_prod_map_map hXT.aemeasurable (hXW.prodMk hXS).aemeasurable).mp
        hind, Measure.map_apply (hXT.prodMk (hXW.prodMk hXS)) (hΦ (hA.prod hB))]
    congr 1; ext ω; simp [Φ, h_merge_comp ω]
  rw [hL, Measure.prod_apply (hΦ (hA.prod hB))]
  let gA := A.indicator fun y : ∀ j : P, βG j.1 ↦ κW (projPrefixToNonFringe G hG c i y) B
  have hgA : Measurable gA :=
    ((Kernel.measurable_coe κW hB).comp (measurable_projPrefixToNonFringe G hG c i)).indicator hA
  have hinner : ∀ xT, ((μ.map XW) ⊗ₘ κW) (Prod.mk xT ⁻¹' (Φ ⁻¹' (A ×ˢ B))) =
      ∫⁻ xW, gA (mergeTW xT xW) ∂(μ.map XW) := fun xT ↦ by
    have hAxT : MeasurableSet ((fun xW ↦ mergeTW xT xW) ⁻¹' A) :=
      (h_merge_m.comp (measurable_const.prodMk measurable_id)) hA
    rw [show Prod.mk xT ⁻¹' (Φ ⁻¹' (A ×ˢ B)) = ((fun xW ↦ mergeTW xT xW) ⁻¹' A) ×ˢ B from
        by ext ⟨xW, xS⟩; simp [Φ], Measure.compProd_apply_prod hAxT hB, ← lintegral_indicator hAxT]
    refine lintegral_congr fun xW ↦ ?_
    by_cases hx : mergeTW xT xW ∈ A <;> simp [gA, hx, h_proj_merge xT xW]
  simp_rw [hinner]
  let Fg := fun p : (∀ j : T, βG j.1) × (∀ j : W, βG j.1) ↦ gA (mergeTW p.1 p.2)
  have hgm : Measurable Fg := hgA.comp h_merge_m
  rw [show (∫⁻ xT, ∫⁻ xW, gA (mergeTW xT xW) ∂(μ.map XW) ∂(μ.map XT)) =
      ∫⁻ p, Fg p ∂((μ.map XT).prod (μ.map XW)) from
      (lintegral_prod (μ := μ.map XT) (ν := μ.map XW) Fg hgm.aemeasurable).symm,
    ((indepFun_iff_map_prod_eq_prod_map_map hXT.aemeasurable hXW.aemeasurable).mp
      (hind.comp measurable_id measurable_fst)).symm, lintegral_map hgm (hXT.prodMk hXW),
    show (fun ω ↦ Fg (XT ω, XW ω)) = fun ω ↦ gA (XP ω) from
      funext fun ω ↦ by dsimp [Fg]; rw [h_merge_comp ω],
    ← lintegral_map hgA hXP, lintegral_indicator hA]; rfl

/-- Elementary discrete conditional-probability form of non-parent suffix independence when both
prefix point masses are positive. -/
theorem condProb_nonParentSuffix_eq {G : SimpleGraph V} (hG : G.IsAcyclic) (c : V → ℝ)
    {X : ∀ v, Ω₀ → α v} {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    (hdep : IsStrongDependencyGraph G X μ) (i : Fin (Fintype.card V))
    (x_lt : ∀ j : strictPrefixFinset i, α (forestOrder G c j.1)) (a b : α (forestOrder G c i))
    (ha : μ {ω | subVec (prefixFinset i) (vecY (forestReindexedVec G c X) ω) =
      forestJoinPrefix G c i x_lt a} ≠ 0)
    (hb : μ {ω | subVec (prefixFinset i) (vecY (forestReindexedVec G c X) ω) =
      forestJoinPrefix G c i x_lt b} ≠ 0)
    (ω_S : ∀ j : nonParentSuffixFinset G hG c i, α (forestOrder G c j.1)) :
    μ[{ω | subVec (nonParentSuffixFinset G hG c i) (vecY (forestReindexedVec G c X) ω) = ω_S} |
        {ω | subVec (prefixFinset i) (vecY (forestReindexedVec G c X) ω) =
          forestJoinPrefix G c i x_lt a}] =
      μ[{ω | subVec (nonParentSuffixFinset G hG c i) (vecY (forestReindexedVec G c X) ω) = ω_S} |
        {ω | subVec (prefixFinset i) (vecY (forestReindexedVec G c X) ω) =
          forestJoinPrefix G c i x_lt b}] := by
  let Y := forestReindexedVec G c X
  have _ := nonempty_pi_of_isProbabilityMeasure μ Y (nonParentSuffixFinset G hG c i)
  have hY : ∀ j, Measurable (Y j) := fun j ↦ hdep.measurable (forestOrder G c j)
  let XP := fun ω ↦ subVec (prefixFinset i) (vecY Y ω)
  let XS := fun ω ↦ subVec (nonParentSuffixFinset G hG c i) (vecY Y ω)
  have hXP : Measurable XP := (measurable_subVec _).comp (measurable_vecY hY)
  have hXS : Measurable XS := (measurable_subVec _).comp (measurable_vecY hY)
  have hae := condDistrib_nonParentSuffix_ae_eq hG c hdep i
  rw [← condDistrib_singleton_eq_cond_of_ne_zero hXP hXS ha ω_S,
    ← condDistrib_singleton_eq_cond_of_ne_zero hXP hXS hb ω_S,
    ← nonParentCondKernel_def G hG c X μ i (prefixFinset i),
    ae_eval_of_preimage_ne_zero hXP hae ha, ae_eval_of_preimage_ne_zero hXP hae hb,
    Kernel.comap_apply, Kernel.comap_apply, projPrefixToNonFringe_joinStrictPrefix_eq]

end ForestConditionalIndependence

/-! ### 2. Marton-Type Coupling `(C1)`--`(C4)` and Martingale-Difference Estimate -/

section MartonCouplingAndDiff

variable {V Ω₀ : Type*} [Fintype V] {α : V → Type*}

/-- Step cost `(forestParentIdx G hG c i).elim (c (e i)) (fun p ↦ c (e i) + c (e p))` bounding
the martingale difference at index `i`. -/
noncomputable def stepCost (G : SimpleGraph V) (hG : G.IsAcyclic) (c : V → ℝ)
    (i : Fin (Fintype.card V)) : ℝ :=
  (forestParentIdx G hG c i).elim (c (forestOrder G c i))
    (fun p ↦ c (forestOrder G c i) + c (forestOrder G c p))
theorem stepCost_def (G : SimpleGraph V) (hG : G.IsAcyclic) (c : V → ℝ)
    (i : Fin (Fintype.card V)) : stepCost G hG c i =
    (forestParentIdx G hG c i).elim (c (forestOrder G c i))
      (fun p ↦ c (forestOrder G c i) + c (forestOrder G c p)) := by rfl

/-- Nonnegativity of `stepCost G hG c i` when `c` is nonnegative. -/
theorem stepCost_nonneg {G : SimpleGraph V} (hG : G.IsAcyclic) {c : V → ℝ}
    (hc : ∀ v, 0 ≤ c v) (i : Fin (Fintype.card V)) : 0 ≤ stepCost G hG c i := by
  rw [stepCost_def]; cases forestParentIdx G hG c i with
  | none => exact hc _
  | some p => exact add_nonneg (hc _) (hc _)

private abbrev suffixToErase {n : ℕ} {β : Fin n → Type*} (i p : Fin n) :
    (∀ j : suffixFinset i, β j.1) → ∀ j : (suffixFinset i).erase p, β j.1 :=
  restrictSubVec (Finset.erase_subset p (suffixFinset i))
private def assembleErase {n : ℕ} {β : Fin n → Type*} (i p : Fin n)
    (ω_S : ∀ j : (suffixFinset i).erase p, β j.1) (ω_p : β p) : ∀ j : suffixFinset i, β j.1 :=
  fun j ↦ if hj : j.1 = p then hj.symm ▸ ω_p else ω_S ⟨j.1, Finset.mem_erase.mpr ⟨hj, j.2⟩⟩
private noncomputable abbrev suffixToNonParent (G : SimpleGraph V) (hG : G.IsAcyclic) (c : V → ℝ)
    (i : Fin (Fintype.card V)) : (∀ j : suffixFinset i, α (forestOrder G c j.1)) →
      ∀ j : nonParentSuffixFinset G hG c i, α (forestOrder G c j.1) :=
  restrictSubVec (β := fun j ↦ α (forestOrder G c j))
    (fun _ hj ↦ mem_suffixFinset_iff.mpr ((mem_nonParentSuffixFinset_iff G hG c).mp hj).1)

variable [MeasurableSpace Ω₀] [∀ v, MeasurableSpace (α v)]

private lemma measurable_assembleErase {n : ℕ} {β : Fin n → Type*} [∀ j, MeasurableSpace (β j)]
    (i p : Fin n) : Measurable (fun q : (∀ k : (suffixFinset i).erase p, β k.1) × β p ↦
      assembleErase i p q.1 q.2) := by
  refine Measurable.of_eval fun ⟨j, hjmem⟩ ↦ ?_; by_cases hj : j = p
  · subst hj; exact measurable_of_eq measurable_snd fun _ ↦ by simp [assembleErase]
  · exact measurable_of_eq ((measurable_pi_apply (⟨j, Finset.mem_erase.mpr ⟨hj, hjmem⟩⟩ :
      (suffixFinset i).erase p)).comp measurable_fst) fun _ ↦ by simp [assembleErase, hj]

private lemma measurable_martonMap_none (G : SimpleGraph V) (c : V → ℝ) (i : Fin (Fintype.card V))
    (x_lt : ∀ j : strictPrefixFinset i, α (forestOrder G c j.1)) (a b : α (forestOrder G c i)) :
    Measurable (fun ω_gt : ∀ j : suffixFinset i, α (forestOrder G c j.1) ↦
      (mergePrefixSuffix (β := fun j ↦ α (forestOrder G c j)) i
          (forestJoinPrefix (α := α) G c i x_lt a) ω_gt,
        mergePrefixSuffix (β := fun j ↦ α (forestOrder G c j)) i
          (forestJoinPrefix (α := α) G c i x_lt b) ω_gt)) :=
  (measurable_mergePrefixSuffix_right (β := fun j ↦ α (forestOrder G c j)) i _).prodMk
    (measurable_mergePrefixSuffix_right (β := fun j ↦ α (forestOrder G c j)) i _)

private lemma measurable_martonMap_some (G : SimpleGraph V) (c : V → ℝ)
    (i p : Fin (Fintype.card V)) (x_lt : ∀ j : strictPrefixFinset i, α (forestOrder G c j.1))
    (a b : α (forestOrder G c i)) :
    Measurable (fun q : (∀ j : suffixFinset i, α (forestOrder G c j.1)) × α (forestOrder G c p) ↦
      (mergePrefixSuffix (β := fun j ↦ α (forestOrder G c j)) i
          (forestJoinPrefix (α := α) G c i x_lt a) q.1,
        mergePrefixSuffix (β := fun j ↦ α (forestOrder G c j)) i
          (forestJoinPrefix (α := α) G c i x_lt b)
          (assembleErase (β := fun j ↦ α (forestOrder G c j)) i p
            (suffixToErase (β := fun j ↦ α (forestOrder G c j)) i p q.1) q.2))) :=
  let βG := fun j ↦ α (forestOrder G c j)
  ((measurable_mergePrefixSuffix_right (β := βG) i _).comp measurable_fst).prodMk
    ((measurable_mergePrefixSuffix_right (β := βG) i _).comp ((measurable_assembleErase i p).comp
      (((measurable_restrictSubVec (β := βG) _).comp measurable_fst).prodMk measurable_snd)))

variable [∀ v, StandardBorelSpace (α v)]

/-- Marton-type recursive coupling measure `(Y^(i), Z^(i))` on `(∀ j, α (e j)) × (∀ j, α (e j))`
associated with coordinate `i`, strict prefix `x_lt`, and endpoint values `a, b : α (e i)`. -/
noncomputable def martonCouplingMeasure (G : SimpleGraph V) (hG : G.IsAcyclic) (c : V → ℝ)
    (X : ∀ v, Ω₀ → α v) (μ : Measure Ω₀) [IsProbabilityMeasure μ] (i : Fin (Fintype.card V))
    (x_lt : ∀ j : strictPrefixFinset i, α (forestOrder G c j.1)) (a b : α (forestOrder G c i)) :
    Measure ((∀ j : Fin (Fintype.card V), α (forestOrder G c j)) ×
      (∀ j : Fin (Fintype.card V), α (forestOrder G c j))) :=
  let Y := forestReindexedVec G c X; let βG := fun j ↦ α (forestOrder G c j)
  let x_a := forestJoinPrefix G c i x_lt a; let x_b := forestJoinPrefix G c i x_lt b
  let ν_a := suffixCondKernel Y μ i x_a
  match forestParentIdx G hG c i with
  | none => ν_a.map fun ω_gt ↦ (mergePrefixSuffix i x_a ω_gt, mergePrefixSuffix i x_b ω_gt)
  | some p =>
    let _ : Nonempty (βG p) := nonempty_coord_of_isProbabilityMeasure μ Y p
    let κ_p := condDistrib (Y p) (fun ω ↦ (subVec (prefixFinset i) (vecY Y ω),
      subVec ((suffixFinset i).erase p) (vecY Y ω))) μ
    let κ_step := κ_p.comap (fun ω_gt : ∀ j : suffixFinset i, βG j.1 ↦
      (x_b, suffixToErase (β := βG) i p ω_gt))
      (measurable_const.prodMk (measurable_restrictSubVec (β := βG) _))
    (ν_a ⊗ₘ κ_step).map fun q ↦ (mergePrefixSuffix i x_a q.1,
      mergePrefixSuffix i x_b (assembleErase (β := βG) i p (suffixToErase (β := βG) i p q.1) q.2))

/-- The Marton coupling measure is a probability measure for every `i`, `x_lt`, `a`, `b`. -/
instance isProbabilityMeasure_martonCouplingMeasure (G : SimpleGraph V) (hG : G.IsAcyclic)
    (c : V → ℝ) (X : ∀ v, Ω₀ → α v) (μ : Measure Ω₀) [IsProbabilityMeasure μ]
    (i : Fin (Fintype.card V)) (x_lt : ∀ j : strictPrefixFinset i, α (forestOrder G c j.1))
    (a b : α (forestOrder G c i)) :
    IsProbabilityMeasure (martonCouplingMeasure G hG c X μ i x_lt a b) := by
  unfold martonCouplingMeasure; cases forestParentIdx G hG c i with
  | none => exact (Measure.isProbabilityMeasure_map_iff
      (measurable_martonMap_none G c i x_lt a b).aemeasurable).mpr inferInstance
  | some p =>
    have _ := nonempty_coord_of_isProbabilityMeasure μ (forestReindexedVec G c X) p
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_martonMap_some G c i p x_lt a b).aemeasurable).mpr inferInstance

private lemma ae_martonCouplingMeasure (G : SimpleGraph V) (hG : G.IsAcyclic) (c : V → ℝ)
    (X : ∀ v, Ω₀ → α v) (μ : Measure Ω₀) [IsProbabilityMeasure μ] (i : Fin (Fintype.card V))
    (x_lt : ∀ j : strictPrefixFinset i, α (forestOrder G c j.1)) (a b : α (forestOrder G c i))
    {P : (∀ j, α (forestOrder G c j)) × (∀ j, α (forestOrder G c j)) → Prop}
    (hP : MeasurableSet {q | P q})
    (h : ∀ (ω₁ ω₂ : ∀ j : suffixFinset i, α (forestOrder G c j.1)),
      (∀ j : suffixFinset i, forestParentIdx G hG c i ≠ some j.1 → ω₁ j = ω₂ j) →
      P (mergePrefixSuffix i (forestJoinPrefix G c i x_lt a) ω₁,
        mergePrefixSuffix i (forestJoinPrefix G c i x_lt b) ω₂)) :
    ∀ᵐ q ∂(martonCouplingMeasure G hG c X μ i x_lt a b), P q := by
  unfold martonCouplingMeasure; cases hpar : forestParentIdx G hG c i with
  | none =>
    dsimp only; rw [ae_map_iff (measurable_martonMap_none G c i x_lt a b).aemeasurable hP]
    exact Filter.Eventually.of_forall fun ω_gt ↦ h ω_gt ω_gt fun _ _ ↦ rfl
  | some p =>
    dsimp only; have _ := nonempty_coord_of_isProbabilityMeasure μ (forestReindexedVec G c X) p
    rw [ae_map_iff (measurable_martonMap_some G c i p x_lt a b).aemeasurable hP]
    refine Filter.Eventually.of_forall fun q ↦ h q.1 _ fun ⟨j, hj⟩ hne ↦ ?_
    simp [assembleErase, show j ≠ p from fun h' ↦ hne (hpar.trans (congrArg some h'.symm)),
      suffixToErase]

/-- First-marginal full-vector law `(C1)`--`(C2)` of the Marton coupling. -/
theorem martonCoupling_fst_eq (G : SimpleGraph V) (hG : G.IsAcyclic) (c : V → ℝ)
    (X : ∀ v, Ω₀ → α v) (μ : Measure Ω₀) [IsProbabilityMeasure μ] (i : Fin (Fintype.card V))
    (x_lt : ∀ j : strictPrefixFinset i, α (forestOrder G c j.1)) (a b : α (forestOrder G c i)) :
    (martonCouplingMeasure G hG c X μ i x_lt a b).map Prod.fst =
      (suffixCondKernel (forestReindexedVec G c X) μ i (forestJoinPrefix G c i x_lt a)).map
        (mergePrefixSuffix i (forestJoinPrefix G c i x_lt a)) := by
  unfold martonCouplingMeasure; cases forestParentIdx G hG c i with
  | none =>
    dsimp only; rw [Measure.map_map measurable_fst (measurable_martonMap_none G c i x_lt a b)]; rfl
  | some p =>
    dsimp only; have _ := nonempty_coord_of_isProbabilityMeasure μ (forestReindexedVec G c X) p
    rw [Measure.map_map measurable_fst (measurable_martonMap_some G c i p x_lt a b)]
    change (_ ⊗ₘ _).map (mergePrefixSuffix (β := fun j ↦ α (forestOrder G c j)) i
      (forestJoinPrefix G c i x_lt a) ∘ Prod.fst) = _
    rw [← Measure.map_map
      (measurable_mergePrefixSuffix_right (β := fun j ↦ α (forestOrder G c j)) i _) measurable_fst,
      ← Measure.fst, Measure.fst_compProd]

/-- First-marginal suffix law `(A1)` of the Marton coupling: holds identically for all `x_lt`,
`a`, and `b`. -/
theorem martonCoupling_fst_suffix_eq (G : SimpleGraph V) (hG : G.IsAcyclic) (c : V → ℝ)
    (X : ∀ v, Ω₀ → α v) (μ : Measure Ω₀) [IsProbabilityMeasure μ] (i : Fin (Fintype.card V))
    (x_lt : ∀ j : strictPrefixFinset i, α (forestOrder G c j.1)) (a b : α (forestOrder G c i)) :
    (martonCouplingMeasure G hG c X μ i x_lt a b).map (fun p ↦ subVec (suffixFinset i) p.1) =
      suffixCondKernel (forestReindexedVec G c X) μ i (forestJoinPrefix G c i x_lt a) := by
  let βG := fun j ↦ α (forestOrder G c j)
  have h := congrArg (Measure.map (subVec (β := βG) (suffixFinset i)))
    (martonCoupling_fst_eq G hG c X μ i x_lt a b)
  rw [Measure.map_map (measurable_subVec (β := βG) _) measurable_fst,
    Measure.map_map (measurable_subVec (β := βG) _)
      (measurable_mergePrefixSuffix_right (β := βG) i _),
    show subVec (β := βG) (suffixFinset i) ∘ mergePrefixSuffix i (forestJoinPrefix G c i x_lt a) =
      id from funext fun _ ↦ subVec_suffix_mergePrefixSuffix _ _ _, Measure.map_id] at h
  exact h

private lemma suffix_apply_eq_cond_of_map_eq {G : SimpleGraph V} {c : V → ℝ}
    {X : ∀ v, Ω₀ → α v} {μ : Measure Ω₀} [IsProbabilityMeasure μ] (hX : ∀ v, Measurable (X v))
    {i : Fin (Fintype.card V)}
    {π : Measure ((∀ j, α (forestOrder G c j)) × (∀ j, α (forestOrder G c j)))}
    {proj : (∀ j, α (forestOrder G c j)) × (∀ j, α (forestOrder G c j)) →
      ∀ j, α (forestOrder G c j)} (hproj : Measurable proj)
    {x_le : ∀ j : prefixFinset i, α (forestOrder G c j.1)}
    (hmap : π.map (fun q ↦ subVec (suffixFinset i) (proj q)) =
      suffixCondKernel (forestReindexedVec G c X) μ i x_le)
    (hx : μ {ω | subVec (prefixFinset i) (vecY (forestReindexedVec G c X) ω) = x_le} ≠ 0)
    (ω_gt : ∀ j : suffixFinset i, α (forestOrder G c j.1)) :
    π {q | subVec (suffixFinset i) (proj q) = ω_gt} =
      μ[{ω | subVec (suffixFinset i) (vecY (forestReindexedVec G c X) ω) = ω_gt} |
        {ω | subVec (prefixFinset i) (vecY (forestReindexedVec G c X) ω) = x_le}] := by
  let Y := forestReindexedVec G c X
  have _ := nonempty_pi_of_isProbabilityMeasure μ Y (suffixFinset i)
  have hY : ∀ j, Measurable (Y j) := fun j ↦ hX (forestOrder G c j)
  have hm : Measurable fun q ↦ subVec (suffixFinset i) (proj q) :=
    measurable_of_eq ((measurable_subVec (β := fun j ↦ α (forestOrder G c j)) _).comp hproj)
      fun _ ↦ rfl
  rw [suffixCondKernel_def] at hmap
  have h := congrArg (fun ν ↦ ν {ω_gt}) hmap
  rw [Measure.map_apply hm (measurableSet_singleton ω_gt)] at h
  exact h.trans (condDistrib_singleton_eq_cond_of_ne_zero
    ((measurable_subVec _).comp (measurable_vecY hY))
    ((measurable_subVec _).comp (measurable_vecY hY)) hx ω_gt)

/-- Discrete positive-point-mass evaluation of `(A1)`: when
`{X_{≤ i} = forestJoinPrefix G c i x_lt a}` has nonzero probability, the first-marginal suffix
probability of `ω_gt` equals `μ[X_{> i} = ω_gt | X_{≤ i} = forestJoinPrefix G c i x_lt a]`. -/
theorem martonCoupling_fst_suffix_apply_of_ne_zero (G : SimpleGraph V) (hG : G.IsAcyclic)
    (c : V → ℝ) {X : ∀ v, Ω₀ → α v} {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    (hX : ∀ v, Measurable (X v)) (i : Fin (Fintype.card V))
    (x_lt : ∀ j : strictPrefixFinset i, α (forestOrder G c j.1)) (a b : α (forestOrder G c i))
    (ha : μ {ω | subVec (prefixFinset i) (vecY (forestReindexedVec G c X) ω) =
      forestJoinPrefix G c i x_lt a} ≠ 0)
    (ω_gt : ∀ j : suffixFinset i, α (forestOrder G c j.1)) :
    (martonCouplingMeasure G hG c X μ i x_lt a b) {q | subVec (suffixFinset i) q.1 = ω_gt} =
      μ[{ω | subVec (suffixFinset i) (vecY (forestReindexedVec G c X) ω) = ω_gt} |
        {ω | subVec (prefixFinset i) (vecY (forestReindexedVec G c X) ω) =
          forestJoinPrefix G c i x_lt a}] :=
  suffix_apply_eq_cond_of_map_eq hX measurable_fst
    (martonCoupling_fst_suffix_eq G hG c X μ i x_lt a b) ha ω_gt

/-- Support property `(C1)`/`(C3)`: under `martonCouplingMeasure`, the coupled trajectories
`(y, z)` agree outside `{i}` when `i` is a root, and outside `{i, p}` when
`forestParentIdx G hG c i = some p`. -/
theorem martonCoupling_ae_eq_off_step (G : SimpleGraph V) (hG : G.IsAcyclic) (c : V → ℝ)
    (X : ∀ v, Ω₀ → α v) (μ : Measure Ω₀) [IsProbabilityMeasure μ] (i : Fin (Fintype.card V))
    (x_lt : ∀ j : strictPrefixFinset i, α (forestOrder G c j.1)) (a b : α (forestOrder G c i)) :
    ∀ᵐ q ∂(martonCouplingMeasure G hG c X μ i x_lt a b),
      ∀ j : Fin (Fintype.card V), j ≠ i → forestParentIdx G hG c i ≠ some j → q.1 j = q.2 j := by
  have hS : MeasurableSet {q : (∀ j, α (forestOrder G c j)) × (∀ j, α (forestOrder G c j)) |
      ∀ j, j ≠ i → forestParentIdx G hG c i ≠ some j → q.1 j = q.2 j} := by
    rw [show {q : (∀ j, α (forestOrder G c j)) × (∀ j, α (forestOrder G c j)) |
        ∀ j, j ≠ i → forestParentIdx G hG c i ≠ some j → q.1 j = q.2 j} =
        ⋂ j, ⋂ (_ : j ≠ i), ⋂ (_ : forestParentIdx G hG c i ≠ some j), {q | q.1 j = q.2 j}
      from by ext q; simp]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_fst)
        ((measurable_pi_apply j).comp measurable_snd)
  refine ae_martonCouplingMeasure G hG c X μ i x_lt a b hS fun ω₁ ω₂ hω j hji hjp ↦ ?_
  by_cases hj : j ≤ i
  · simp [hj, lt_of_le_of_ne hj hji]
  · simp [lt_of_not_ge hj, hω ⟨j, mem_suffixFinset_iff.mpr (lt_of_not_ge hj)⟩ hjp]

private lemma suffixCondKernel_eq_compProd_erase {n : ℕ} {β : Fin n → Type*}
    [∀ j, MeasurableSpace (β j)] [∀ j, StandardBorelSpace (β j)] {Y : ∀ j : Fin n, Ω₀ → β j}
    (hY : ∀ j, Measurable (Y j)) (μ : Measure Ω₀) [IsProbabilityMeasure μ] (i p : Fin n) :
    let _ := nonempty_coord_of_isProbabilityMeasure μ Y p
    let _ := nonempty_pi_of_isProbabilityMeasure μ Y ((suffixFinset i).erase p)
    let κ_E := condDistrib (fun ω ↦ subVec ((suffixFinset i).erase p) (vecY Y ω))
      (fun ω ↦ subVec (prefixFinset i) (vecY Y ω)) μ
    let κ_p := condDistrib (Y p) (fun ω ↦ (subVec (prefixFinset i) (vecY Y ω),
      subVec ((suffixFinset i).erase p) (vecY Y ω))) μ
    (fun x_le ↦ suffixCondKernel Y μ i x_le) =ᵐ[
      μ.map (fun ω ↦ subVec (prefixFinset i) (vecY Y ω))]
      fun x_le ↦ ((κ_E ⊗ₖ κ_p) x_le).map fun q ↦ assembleErase i p q.1 q.2 := by
  intro _ _ κ_E κ_p; have _ := nonempty_pi_of_isProbabilityMeasure μ Y (suffixFinset i)
  let XP := fun ω ↦ subVec (prefixFinset i) (vecY Y ω)
  let XE := fun ω ↦ subVec ((suffixFinset i).erase p) (vecY Y ω)
  let Xgt := fun ω ↦ subVec (suffixFinset i) (vecY Y ω)
  have hXP : Measurable XP := (measurable_subVec _).comp (measurable_vecY hY)
  have hXE : Measurable XE := (measurable_subVec _).comp (measurable_vecY hY)
  have hassem := measurable_assembleErase (β := β) i p
  have hpair_ker : condDistrib (fun ω ↦ (XE ω, Y p ω)) XP μ =ᵐ[μ.map XP] κ_E ⊗ₖ κ_p := by
    refine condDistrib_ae_eq_of_measure_eq_compProd hXP.aemeasurable
      (hXE.prodMk (hY p)).aemeasurable ?_
    rw [← Measure.compProd_assoc', compProd_map_condDistrib hXP.aemeasurable hXE.aemeasurable,
      compProd_map_condDistrib (hXP.prodMk hXE).aemeasurable (hY p).aemeasurable,
      Measure.map_map MeasurableEquiv.prodAssoc.measurable ((hXP.prodMk hXE).prodMk (hY p))]; rfl
  have hcomp := condDistrib_comp (μ := μ) hXP.aemeasurable (hXE.prodMk (hY p)).aemeasurable hassem
  have heq : ((fun q : (∀ j : (suffixFinset i).erase p, β j.1) × β p ↦
      assembleErase i p q.1 q.2) ∘ fun ω ↦ (XE ω, Y p ω)) = Xgt := funext fun ω ↦
    funext fun ⟨j, _⟩ ↦ by
      by_cases hjp : j = p
      · subst hjp; simp [assembleErase, Xgt]
      · simp [assembleErase, hjp, XE, Xgt]
  rw [heq] at hcomp; filter_upwards [hcomp, hpair_ker] with x_le h1 h2
  rw [suffixCondKernel_def, show condDistrib (fun ω ↦ subVec (suffixFinset i) (vecY Y ω))
    (fun ω ↦ subVec (prefixFinset i) (vecY Y ω)) μ x_le = condDistrib Xgt XP μ x_le from rfl,
    h1, Kernel.map_apply _ hassem, h2]

private lemma exists_ae_martonCoupling_snd_suffix {G : SimpleGraph V} (hG : G.IsAcyclic)
    (c : V → ℝ) {X : ∀ v, Ω₀ → α v} {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    (hdep : IsStrongDependencyGraph G X μ) (i : Fin (Fintype.card V)) :
    ∃ Q : (∀ j : prefixFinset i, α (forestOrder G c j.1)) → Prop,
      (∀ᵐ x_le ∂(μ.map (fun ω ↦ subVec (prefixFinset i) (vecY (forestReindexedVec G c X) ω))),
        Q x_le) ∧
      ∀ (x_lt : ∀ j : strictPrefixFinset i, α (forestOrder G c j.1)) (a b : α (forestOrder G c i)),
        Q (forestJoinPrefix G c i x_lt a) → Q (forestJoinPrefix G c i x_lt b) →
        (martonCouplingMeasure G hG c X μ i x_lt a b).map (fun q ↦ subVec (suffixFinset i) q.2) =
          suffixCondKernel (forestReindexedVec G c X) μ i (forestJoinPrefix G c i x_lt b) := by
  let Y := forestReindexedVec G c X; let βG := fun j ↦ α (forestOrder G c j)
  have _ := nonempty_pi_of_isProbabilityMeasure μ Y (suffixFinset i)
  have _ := nonempty_pi_of_isProbabilityMeasure μ Y (nonParentSuffixFinset G hG c i)
  have hY : ∀ j, Measurable (Y j) := fun j ↦ hdep.measurable (forestOrder G c j)
  let Xle := fun ω ↦ subVec (prefixFinset i) (vecY Y ω)
  let Xgt := fun ω ↦ subVec (suffixFinset i) (vecY Y ω)
  have hXle : Measurable Xle := (measurable_subVec _).comp (measurable_vecY hY)
  have hXgt : Measurable Xgt := (measurable_subVec _).comp (measurable_vecY hY)
  have hae_sub : ∀ {S : Finset (Fin (Fintype.card V))} (hS : S ⊆ suffixFinset i),
      have _ := nonempty_pi_of_isProbabilityMeasure μ Y S
      ∀ᵐ x_le ∂(μ.map Xle), (suffixCondKernel Y μ i x_le).map (restrictSubVec (β := βG) hS) =
        condDistrib (fun ω ↦ subVec S (vecY Y ω)) Xle μ x_le := fun {S} hS ↦ by
    have _ := nonempty_pi_of_isProbabilityMeasure μ Y S
    have hm := measurable_restrictSubVec (β := βG) hS
    filter_upwards [condDistrib_comp (μ := μ) hXle.aemeasurable hXgt.aemeasurable hm] with x hx
    rw [suffixCondKernel_def, ← Kernel.map_apply _ hm]
    refine hx.symm.trans ?_; congr 2; ext ω j; simp [Xgt]
  have hae_S : ∀ᵐ x_le ∂(μ.map Xle), (suffixCondKernel Y μ i x_le).map
      (suffixToNonParent G hG c i) =
      (nonParentCondKernel G hG c X μ i (nonFringePrefixFinset G hG c i))
        (projPrefixToNonFringe G hG c i x_le) := by
    filter_upwards [condDistrib_nonParentSuffix_ae_eq hG c hdep i, hae_sub (fun _ hj ↦
      mem_suffixFinset_iff.mpr ((mem_nonParentSuffixFinset_iff G hG c).mp hj).1)] with x_le hind hx
    rw [hx, ← nonParentCondKernel_def G hG c X μ i (prefixFinset i), hind, Kernel.comap_apply]
  have hmap_ab : ∀ {S' : Finset (Fin (Fintype.card V))} (hsub : S' ⊆ suffixFinset i)
      (hS_eq : nonParentSuffixFinset G hG c i = S')
      {x_lt : ∀ j : strictPrefixFinset i, βG j.1} {a b : βG i},
      (suffixCondKernel Y μ i (forestJoinPrefix G c i x_lt a)).map (suffixToNonParent G hG c i) =
        nonParentCondKernel G hG c X μ i (nonFringePrefixFinset G hG c i)
          (projPrefixToNonFringe G hG c i (forestJoinPrefix G c i x_lt a)) →
      (suffixCondKernel Y μ i (forestJoinPrefix G c i x_lt b)).map (suffixToNonParent G hG c i) =
        nonParentCondKernel G hG c X μ i (nonFringePrefixFinset G hG c i)
          (projPrefixToNonFringe G hG c i (forestJoinPrefix G c i x_lt b)) →
      (suffixCondKernel Y μ i (forestJoinPrefix G c i x_lt a)).map (restrictSubVec (β := βG) hsub) =
        (suffixCondKernel Y μ i (forestJoinPrefix G c i x_lt b)).map
          (restrictSubVec (β := βG) hsub) := fun {S'} hsub hS_eq {x_lt} {a b} ha hb ↦ by
    have hmap_S : (suffixCondKernel Y μ i (forestJoinPrefix G c i x_lt a)).map
          (suffixToNonParent G hG c i) =
        (suffixCondKernel Y μ i (forestJoinPrefix G c i x_lt b)).map (suffixToNonParent G hG c i) :=
      by rw [ha, hb, projPrefixToNonFringe_joinStrictPrefix_eq]
    have hcast := congrArg (Measure.map (restrictSubVec (β := βG) hS_eq.symm.subset)) hmap_S
    rw [Measure.map_map (measurable_restrictSubVec (β := βG) _)
        (measurable_restrictSubVec (β := βG) _),
      Measure.map_map (measurable_restrictSubVec (β := βG) _)
        (measurable_restrictSubVec (β := βG) _),
      show restrictSubVec (β := βG) hS_eq.symm.subset ∘ suffixToNonParent G hG c i =
        restrictSubVec (β := βG) hsub from funext fun _ ↦ funext fun _ ↦ by simp] at hcast
    exact hcast
  have hm_snd : Measurable fun q : (∀ j, βG j) × (∀ j, βG j) ↦ subVec (suffixFinset i) q.2 :=
    measurable_of_eq ((measurable_subVec (β := βG) _).comp measurable_snd) fun _ ↦ rfl
  cases hpar : forestParentIdx G hG c i with
  | none =>
    refine ⟨_, hae_S, fun x_lt a b ha hb ↦ ?_⟩
    have hsuff := hmap_ab Finset.Subset.rfl
      (nonParentSuffixFinset_eq_suffixFinset_of_none hG c hpar) ha hb
    rw [show restrictSubVec (β := βG) Finset.Subset.rfl = id from
      funext fun _ ↦ funext fun _ ↦ by simp, Measure.map_id, Measure.map_id] at hsuff
    unfold martonCouplingMeasure; simp only [hpar]
    rw [Measure.map_map hm_snd (measurable_martonMap_none G c i x_lt a b),
      show ((fun q : (∀ j, βG j) × (∀ j, βG j) ↦ subVec (suffixFinset i) q.2) ∘ fun ω_gt ↦
        (mergePrefixSuffix i (forestJoinPrefix G c i x_lt a) ω_gt,
          mergePrefixSuffix i (forestJoinPrefix G c i x_lt b) ω_gt)) = id from
        funext fun _ ↦ subVec_suffix_mergePrefixSuffix _ _ _, Measure.map_id, hsuff]
  | some p =>
    have _ := nonempty_coord_of_isProbabilityMeasure μ Y p
    have _ := nonempty_pi_of_isProbabilityMeasure μ Y ((suffixFinset i).erase p)
    have hS_eq : nonParentSuffixFinset G hG c i = (suffixFinset i).erase p := by
      rw [nonParentSuffixFinset_def, hpar]
    let XE := fun ω ↦ subVec ((suffixFinset i).erase p) (vecY Y ω)
    let κ_E := condDistrib XE Xle μ; let κ_p := condDistrib (Y p) (fun ω ↦ (Xle ω, XE ω)) μ
    refine ⟨_, hae_S.and ((hae_sub (Finset.erase_subset p (suffixFinset i))).and
      (suffixCondKernel_eq_compProd_erase hY μ i p)),
      fun x_lt a b ⟨ha_S, _, _⟩ ⟨hb_S, hb_E, hb_ch⟩ ↦ ?_⟩
    have hE_ab : (suffixCondKernel Y μ i (forestJoinPrefix G c i x_lt a)).map
        (suffixToErase (β := βG) i p) = κ_E (forestJoinPrefix G c i x_lt b) :=
      (hmap_ab (Finset.erase_subset p (suffixFinset i)) hS_eq ha_S hb_S).trans hb_E
    unfold martonCouplingMeasure; simp only [hpar]
    rw [Measure.map_map hm_snd (measurable_martonMap_some G c i p x_lt a b)]
    have hcomp : ((fun q : (∀ j, βG j) × (∀ j, βG j) ↦ subVec (suffixFinset i) q.2) ∘
        fun q : (∀ j : suffixFinset i, βG j.1) × βG p ↦
          (mergePrefixSuffix i (forestJoinPrefix G c i x_lt a) q.1,
            mergePrefixSuffix i (forestJoinPrefix G c i x_lt b)
              (assembleErase (β := βG) i p (suffixToErase (β := βG) i p q.1) q.2))) =
        (fun r : (∀ j : (suffixFinset i).erase p, βG j.1) × βG p ↦ assembleErase i p r.1 r.2) ∘
          Prod.map (suffixToErase (β := βG) i p) id :=
      funext fun ⟨_, _⟩ ↦ subVec_suffix_mergePrefixSuffix _ _ _
    have hmE := measurable_restrictSubVec (β := βG) (Finset.erase_subset p (suffixFinset i))
    rw [hcomp, ← Measure.map_map (measurable_assembleErase i p) (hmE.prodMap measurable_id)]
    have hprod_map : ((suffixCondKernel Y μ i (forestJoinPrefix G c i x_lt a)) ⊗ₘ
        κ_p.comap (fun ω_gt ↦ (forestJoinPrefix G c i x_lt b, suffixToErase (β := βG) i p ω_gt))
          (measurable_const.prodMk hmE)).map (Prod.map (suffixToErase (β := βG) i p) id) =
        (κ_E ⊗ₖ κ_p) (forestJoinPrefix G c i x_lt b) := by
      rw [Kernel.compProd_apply_eq_compProd_sectR, ← hE_ab]
      refine Measure.ext_prod fun {A B} hA hB ↦ ?_
      rw [Measure.map_apply (hmE.prodMap measurable_id) (hA.prod hB),
        Measure.compProd_apply_prod hA hB,
        show Prod.map (suffixToErase (β := βG) i p) id ⁻¹' (A ×ˢ B) =
          (suffixToErase (β := βG) i p ⁻¹' A) ×ˢ B from rfl,
        Measure.compProd_apply_prod (hmE hA) hB,
        setLIntegral_map hA (Kernel.measurable_coe _ hB) hmE]; rfl
    rw [hprod_map]; exact hb_ch.symm

/-- Second-marginal suffix law `(A2)` of the Marton coupling: holds for
`(μ.map X_{< i})`-a.e. `x_lt` and `(ν_i(x_lt) × ν_i(x_lt))`-a.e. `(a, b)`. -/
theorem martonCoupling_snd_suffix_ae_eq {G : SimpleGraph V} (hG : G.IsAcyclic) (c : V → ℝ)
    {X : ∀ v, Ω₀ → α v} {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    (hdep : IsStrongDependencyGraph G X μ) (i : Fin (Fintype.card V)) :
    ∀ᵐ x_lt ∂(μ.map (fun ω ↦ subVec (strictPrefixFinset i) (vecY (forestReindexedVec G c X) ω))),
      ∀ᵐ p : α (forestOrder G c i) × α (forestOrder G c i) ∂
        ((stepCondKernel (forestReindexedVec G c X) μ i x_lt).prod
          (stepCondKernel (forestReindexedVec G c X) μ i x_lt)),
        (martonCouplingMeasure G hG c X μ i x_lt p.1 p.2).map
            (fun q ↦ subVec (suffixFinset i) q.2) =
          suffixCondKernel (forestReindexedVec G c X) μ i (forestJoinPrefix G c i x_lt p.2) := by
  let Y := forestReindexedVec G c X
  have _ := nonempty_coord_of_isProbabilityMeasure μ Y i
  have hY : ∀ j, Measurable (Y j) := fun j ↦ hdep.measurable (forestOrder G c j)
  let Xlt := fun ω ↦ subVec (strictPrefixFinset i) (vecY Y ω)
  let Xle := fun ω ↦ subVec (prefixFinset i) (vecY Y ω)
  have hXlt : Measurable Xlt := (measurable_subVec _).comp (measurable_vecY hY)
  have hmJ := measurable_joinStrictPrefix (β := fun j ↦ α (forestOrder G c j)) i
  obtain ⟨Q, hQ_ae, hQ_step⟩ := exists_ae_martonCoupling_snd_suffix hG c hdep i
  have hdis_le : μ.map Xle = ((μ.map Xlt) ⊗ₘ stepCondKernel Y μ i).map
      (fun p ↦ forestJoinPrefix G c i p.1 p.2) := by
    rw [stepCondKernel_def, show (μ.map Xlt) ⊗ₘ condDistrib (Y i) Xlt μ =
        μ.map fun ω ↦ (Xlt ω, Y i ω) from compProd_map_condDistrib hXlt.aemeasurable
          (hY i).aemeasurable, Measure.map_map hmJ (hXlt.prodMk (hY i))]
    congr 1; funext ω; dsimp only [Xle, Xlt, Function.comp_apply, forestJoinPrefix]
    rw [← vecY_apply Y ω i]; exact (joinStrictPrefix_subVec i (vecY Y ω)).symm
  rw [hdis_le] at hQ_ae
  filter_upwards [Measure.ae_ae_of_ae_compProd (ae_of_ae_map hmJ.aemeasurable hQ_ae)] with x_lt hx
  filter_upwards [(Measure.quasiMeasurePreserving_fst.ae hx).and
    (Measure.quasiMeasurePreserving_snd.ae hx)] with ⟨a, b⟩ ⟨ha, hb⟩ using hQ_step x_lt a b ha hb

/-- Discrete positive-point-mass corollary of `(A2)`: when both prefix singletons have positive
measure, the second marginal of `martonCouplingMeasure` on `suffixFinset i` coincides with
`suffixCondKernel` at `forestJoinPrefix G c i x_lt b`. -/
theorem martonCoupling_snd_suffix_eq_of_ne_zero {G : SimpleGraph V} (hG : G.IsAcyclic) (c : V → ℝ)
    {X : ∀ v, Ω₀ → α v} {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    (hdep : IsStrongDependencyGraph G X μ) (i : Fin (Fintype.card V))
    (x_lt : ∀ j : strictPrefixFinset i, α (forestOrder G c j.1)) (a b : α (forestOrder G c i))
    (ha : μ {ω | subVec (prefixFinset i) (vecY (forestReindexedVec G c X) ω) =
      forestJoinPrefix G c i x_lt a} ≠ 0)
    (hb : μ {ω | subVec (prefixFinset i) (vecY (forestReindexedVec G c X) ω) =
      forestJoinPrefix G c i x_lt b} ≠ 0) :
    (martonCouplingMeasure G hG c X μ i x_lt a b).map (fun q ↦ subVec (suffixFinset i) q.2) =
      suffixCondKernel (forestReindexedVec G c X) μ i (forestJoinPrefix G c i x_lt b) := by
  have hXle : Measurable fun ω ↦ subVec (prefixFinset i) (vecY (forestReindexedVec G c X) ω) :=
    (measurable_subVec _).comp (measurable_vecY fun j ↦ hdep.measurable (forestOrder G c j))
  obtain ⟨Q, hQ_ae, hQ_step⟩ := exists_ae_martonCoupling_snd_suffix hG c hdep i
  exact hQ_step x_lt a b (ae_eval_of_preimage_ne_zero hXle hQ_ae ha)
    (ae_eval_of_preimage_ne_zero hXle hQ_ae hb)

/-- Discrete positive-point-mass evaluation of `(A2)`: when both prefix singletons have nonzero
probability, the second-marginal suffix probability of `ω_gt` equals
`μ[X_{> i} = ω_gt | X_{≤ i} = forestJoinPrefix G c i x_lt b]`. -/
theorem martonCoupling_snd_suffix_apply_of_ne_zero {G : SimpleGraph V} (hG : G.IsAcyclic)
    (c : V → ℝ) {X : ∀ v, Ω₀ → α v} {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    (hdep : IsStrongDependencyGraph G X μ) (i : Fin (Fintype.card V))
    (x_lt : ∀ j : strictPrefixFinset i, α (forestOrder G c j.1)) (a b : α (forestOrder G c i))
    (ha : μ {ω | subVec (prefixFinset i) (vecY (forestReindexedVec G c X) ω) =
      forestJoinPrefix G c i x_lt a} ≠ 0)
    (hb : μ {ω | subVec (prefixFinset i) (vecY (forestReindexedVec G c X) ω) =
      forestJoinPrefix G c i x_lt b} ≠ 0)
    (ω_gt : ∀ j : suffixFinset i, α (forestOrder G c j.1)) :
    (martonCouplingMeasure G hG c X μ i x_lt a b) {q | subVec (suffixFinset i) q.2 = ω_gt} =
      μ[{ω | subVec (suffixFinset i) (vecY (forestReindexedVec G c X) ω) = ω_gt} |
        {ω | subVec (prefixFinset i) (vecY (forestReindexedVec G c X) ω) =
          forestJoinPrefix G c i x_lt b}] :=
  suffix_apply_eq_cond_of_map_eq hdep.measurable measurable_snd
    (martonCoupling_snd_suffix_eq_of_ne_zero hG c hdep i x_lt a b ha hb) hb ω_gt

private theorem condExpPrefix_sub_le_of_snd_suffix_eq {G : SimpleGraph V} (hG : G.IsAcyclic)
    {c : V → ℝ} {X : ∀ v, Ω₀ → α v} {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {f : (∀ v, α v) → ℝ} (hf_meas : Measurable f) (hf_lip : IsHammingLipschitz f c)
    (i : Fin (Fintype.card V)) (x_lt : ∀ j : strictPrefixFinset i, α (forestOrder G c j.1))
    (a b : α (forestOrder G c i))
    (hsnd : (martonCouplingMeasure G hG c X μ i x_lt a b).map
        (fun q ↦ subVec (suffixFinset i) q.2) =
      suffixCondKernel (forestReindexedVec G c X) μ i (forestJoinPrefix G c i x_lt b)) :
    condExpPrefix (forestReindexedObs G c f) (forestReindexedVec G c X) μ i
        (forestJoinPrefix G c i x_lt a) -
      condExpPrefix (forestReindexedObs G c f) (forestReindexedVec G c X) μ i
        (forestJoinPrefix G c i x_lt b) ≤ stepCost G hG c i := by
  let e := forestOrder G c; let Y := forestReindexedVec G c X; let f' := forestReindexedObs G c f
  have hf'_meas : Measurable f' := hf_meas.comp (MeasurableEquiv.piCongrLeft α e).measurable
  have hf'_lip : IsHammingLipschitz f' (fun j ↦ c (e j)) := hf_lip.comp_piCongrLeft e
  let π := martonCouplingMeasure G hG c X μ i x_lt a b
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  let B : ℝ := (∑ j, c (e j)) + |f' (vecY Y ω₀)|
  have hfB : ∀ y, |f' y| ≤ B := fun y ↦ hf'_lip.abs_le_sum_add_abs (vecY Y ω₀) y
  have hsnd_full : π.map Prod.snd = (suffixCondKernel Y μ i (forestJoinPrefix G c i x_lt b)).map
      (mergePrefixSuffix i (forestJoinPrefix G c i x_lt b)) := by
    have hm_sub : Measurable fun q : (∀ j, α (e j)) × (∀ j, α (e j)) ↦
        subVec (suffixFinset i) q.2 :=
      measurable_of_eq ((measurable_subVec (β := fun j ↦ α (e j)) _).comp measurable_snd)
        fun _ ↦ rfl
    rw [← hsnd, Measure.map_map
      (measurable_mergePrefixSuffix_right (β := fun j ↦ α (e j)) i (forestJoinPrefix G c i x_lt b))
      hm_sub]
    have hS : MeasurableSet {q : (∀ j, α (e j)) × (∀ j, α (e j)) |
        subVec (prefixFinset i) q.2 = forestJoinPrefix G c i x_lt b} :=
      measurableSet_eq_fun ((measurable_subVec _).comp measurable_snd) measurable_const
    refine Measure.map_congr ?_
    filter_upwards [ae_martonCouplingMeasure G hG c X μ i x_lt a b hS
      fun _ _ _ ↦ subVec_prefix_mergePrefixSuffix _ _ _] with q hq
    change q.2 = mergePrefixSuffix i (forestJoinPrefix G c i x_lt b) (subVec (suffixFinset i) q.2)
    rw [← hq, mergePrefixSuffix_subVec]
  have hce : ∀ {g : (∀ j, α (e j)) × (∀ j, α (e j)) → ∀ j, α (e j)} (hg : Measurable g)
      {x_le : ∀ j : prefixFinset i, α (e j.1)},
      π.map g = (suffixCondKernel Y μ i x_le).map (mergePrefixSuffix i x_le) →
      condExpPrefix f' Y μ i x_le = ∫ q, f' (g q) ∂π := fun {g} hg {x_le} hmap ↦ by
    rw [condExpPrefix_apply, ← integral_map
      (measurable_mergePrefixSuffix_right (β := fun j ↦ α (e j)) i x_le).aemeasurable
      hf'_meas.aestronglyMeasurable, ← hmap, integral_map hg.aemeasurable
      hf'_meas.aestronglyMeasurable]
  have hint : ∀ {g : (∀ j, α (e j)) × (∀ j, α (e j)) → ∀ j, α (e j)}, Measurable g →
      Integrable (fun q ↦ f' (g q)) π := fun hg ↦
    Integrable.of_bound (hf'_meas.comp hg).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hfB _)
  rw [hce measurable_fst (martonCoupling_fst_eq G hG c X μ i x_lt a b),
    hce measurable_snd hsnd_full, ← integral_sub (hint measurable_fst) (hint measurable_snd)]
  have hdiff_le : ∀ᵐ q ∂π, f' q.1 - f' q.2 ≤ stepCost G hG c i := by
    filter_upwards [martonCoupling_ae_eq_off_step G hG c X μ i x_lt a b] with q hq
    rw [stepCost_def]; cases hpar : forestParentIdx G hG c i with
    | none => simpa using (le_abs_self _).trans (hf'_lip.abs_sub_le (S := {i}) fun j hj ↦
        hq j (Finset.notMem_singleton.mp hj) (by simp [hpar]))
    | some p =>
      have hlip := hf'_lip.abs_sub_le (S := {i, p}) fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        exact hq j hj.1 (by rw [hpar]; exact fun h ↦ hj.2 (Option.some.inj h).symm)
      rw [Finset.sum_pair (lt_of_forestParentIdx_eq_some hG c hpar).ne] at hlip
      simpa using (le_abs_self _).trans hlip
  exact (integral_mono_ae ((hint measurable_fst).sub (hint measurable_snd)) (integrable_const _)
    hdiff_le).trans_eq (by simp)

/-- Martingale-difference step bound on forests (a.e. form): changing coordinate `i` changes the
regular conditional expectation given `X_{≤ i}` by at most `stepCost G hG c i`. -/
theorem condExpPrefix_sub_le_stepCost {G : SimpleGraph V} (hG : G.IsAcyclic) {c : V → ℝ}
    {X : ∀ v, Ω₀ → α v} {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    (hdep : IsStrongDependencyGraph G X μ) {f : (∀ v, α v) → ℝ} (hf_meas : Measurable f)
    (hf_lip : IsHammingLipschitz f c) (i : Fin (Fintype.card V)) :
    ∀ᵐ x_lt ∂(μ.map (fun ω ↦ subVec (strictPrefixFinset i) (vecY (forestReindexedVec G c X) ω))),
      ∀ᵐ p : α (forestOrder G c i) × α (forestOrder G c i) ∂
        ((stepCondKernel (forestReindexedVec G c X) μ i x_lt).prod
          (stepCondKernel (forestReindexedVec G c X) μ i x_lt)),
        condExpPrefix (forestReindexedObs G c f) (forestReindexedVec G c X) μ i
            (forestJoinPrefix G c i x_lt p.1) -
          condExpPrefix (forestReindexedObs G c f) (forestReindexedVec G c X) μ i
            (forestJoinPrefix G c i x_lt p.2) ≤ stepCost G hG c i := by
  filter_upwards [martonCoupling_snd_suffix_ae_eq hG c hdep i] with x_lt hx_lt
  filter_upwards [hx_lt] with ⟨a, b⟩ hab
  exact condExpPrefix_sub_le_of_snd_suffix_eq hG hf_meas hf_lip i x_lt a b hab

/-- Discrete positive-point-mass martingale-difference bound for a non-root vertex with parent `p`:
the conditional expectation difference is at most `c (e i) + c (e p)`. -/
theorem condExpPrefix_sub_le_of_ne_zero {G : SimpleGraph V} (hG : G.IsAcyclic) {c : V → ℝ}
    {X : ∀ v, Ω₀ → α v} {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    (hdep : IsStrongDependencyGraph G X μ) {f : (∀ v, α v) → ℝ} (hf_meas : Measurable f)
    (hf_lip : IsHammingLipschitz f c) {i p : Fin (Fintype.card V)}
    (hpar : forestParentIdx G hG c i = some p)
    (x_lt : ∀ j : strictPrefixFinset i, α (forestOrder G c j.1)) (a b : α (forestOrder G c i))
    (ha : μ {ω | subVec (prefixFinset i) (vecY (forestReindexedVec G c X) ω) =
      forestJoinPrefix G c i x_lt a} ≠ 0)
    (hb : μ {ω | subVec (prefixFinset i) (vecY (forestReindexedVec G c X) ω) =
      forestJoinPrefix G c i x_lt b} ≠ 0) :
    condExpPrefix (forestReindexedObs G c f) (forestReindexedVec G c X) μ i
        (forestJoinPrefix G c i x_lt a) -
      condExpPrefix (forestReindexedObs G c f) (forestReindexedVec G c X) μ i
        (forestJoinPrefix G c i x_lt b) ≤ c (forestOrder G c i) + c (forestOrder G c p) := by
  simpa [stepCost_def, hpar] using condExpPrefix_sub_le_of_snd_suffix_eq hG hf_meas hf_lip i
    x_lt a b (martonCoupling_snd_suffix_eq_of_ne_zero hG c hdep i x_lt a b ha hb)

end MartonCouplingAndDiff
end Papers.arxiv_2110_05374
