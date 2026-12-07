module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Raveaux, "On the unification of the
   graph edit distance and graph matching problems", arXiv:2104.06186 (v2),
   https://arxiv.org/abs/2104.06186, DOI: https://doi.org/10.1016/j.patrec.2021.02.014. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06186.Unification

/-!
# Strict-Subadditive Solution Bijections and Converse GM-to-GED Unification

Continuation of Section 5 of `arXiv:2104.06186v2`, establishing the 1-to-1 bijections between
optimal solutions of the Graph Matching Model (`GMM`) and the Graph Edit Distance formulations
(`F2`, `F1`, and complete edit paths) under strict edge subadditivity, together with the converse
reduction from nonnegative-edge (and strictly positive-edge) Graph Matching instances to Graph
Edit Distance via `EditCost.ofSimilarity`.

## Main declarations

All declarations live under `Papers.arxiv_2104_06186.AttributedGraph`:

- **Strict edge-subadditive solution bijections**:
  `liftF2_y_eq_of_isF2Optimal`, `isF2Optimal_iff_isMatchingOptimal_and_eq_liftF2`,
  `optimalMatchingEquivOptimalF2`, `optimalMatchingEquivOptimalF2_apply`,
  `optimalMatchingEquivOptimalF2_symm_apply`, `optimalMatchingEquivOptimalF1`,
  `optimalMatchingEquivOptimalF1_apply_y`, `optimalMatchingEquivOptimalF1_apply_z`,
  `optimalMatchingEquivOptimalF1_symm_apply`, `optimalMatchingEquivOptimalEditPath`,
  `optimalMatchingEquivOptimalEditPath_apply_mem_substVertex_iff`,
  `optimalMatchingEquivOptimalEditPath_apply_mem_substEdge_iff`,
  `optimalMatchingEquivOptimalEditPath_symm_y`.
- **Converse GM-to-GED unification via `EditCost.ofSimilarity`**:
  `maxMatchingScore_eq_gedGamma_sub_ged_ofSimilarity`, `graphEditDistance_ofSimilarity`,
  `isF2Optimal_ofSimilarity_liftF2`, `isOptimalEditPath_ofSimilarity_liftF2`,
  `isMatchingOptimal_of_isF2Optimal_ofSimilarity`,
  `isMatchingOptimal_of_isOptimalEditPath_ofSimilarity`,
  `isStrictEdgeSubadditive_ofSimilarity_iff`,
  `optimalMatchingEquivOptimalEditPathOfSimilarity`,
  `optimalMatchingEquivOptimalEditPathOfSimilarity_apply_mem_substVertex_iff`,
  `optimalMatchingEquivOptimalEditPathOfSimilarity_apply_mem_substEdge_iff`,
  `optimalMatchingEquivOptimalEditPathOfSimilarity_symm_y`.

## Source correspondence

- `elsarticle-template-1-num.tex` (Section 5, Proposition 1):
  - Strict-subadditive solution bijections between optimal `GMM` solutions and `F2`/`F1`/edit-path
    optima: `liftF2_y_eq_of_isF2Optimal`, `isF2Optimal_iff_isMatchingOptimal_and_eq_liftF2`,
    `optimalMatchingEquivOptimalF2`, `optimalMatchingEquivOptimalF1`,
    `optimalMatchingEquivOptimalEditPath`.
  - Converse GM-to-GED reduction via `EditCost.ofSimilarity`:
    `maxMatchingScore_eq_gedGamma_sub_ged_ofSimilarity`, `graphEditDistance_ofSimilarity`,
    `isF2Optimal_ofSimilarity_liftF2`, `isOptimalEditPath_ofSimilarity_liftF2`,
    `isMatchingOptimal_of_isF2Optimal_ofSimilarity`,
    `isMatchingOptimal_of_isOptimalEditPath_ofSimilarity`,
    `optimalMatchingEquivOptimalEditPathOfSimilarity`.

## Formalization notes

- In `elsarticle-template-1-num.tex` (Section 5,
  Proposition 1), the source asserts an unconditional equivalence between
  optimal solutions of `F2` (and `F2'`) and `GMM'` / `GMM` under `inducedSimilarity c`. In fact:
  1. **Strict edge subadditivity (`EditCost.IsStrictEdgeSubadditive`)** is required for a 1-to-1
     bijection between optimal solutions (`optimalMatchingEquivOptimalF2`,
     `optimalMatchingEquivOptimalF1`, `optimalMatchingEquivOptimalEditPath`); when equality holds
     in edge subadditivity (`edgeSim = 0`), multiple `F2`-optimal assignments (`z = 0` vs `z = 1`)
     project to the same matching matrix `Y`.
  2. **Converse reduction**: transforming a general `GraphSimilarity s` into an `EditCost` via
     `EditCost.ofSimilarity s` yields value and lifting/projection equivalence when
     `s.IsEdgeNonneg`, and a 1-to-1 bijection (`optimalMatchingEquivOptimalEditPathOfSimilarity`)
     when `0 < s.edgeSim e₁ e₂` everywhere.
-/

public section

namespace Papers.arxiv_2104_06186

open Finset

namespace AttributedGraph

/-! ### Strict edge-subadditive solution bijections -/

section StrictUnification

variable {V₁ V₂ L_V L_E : Type*} [Fintype V₁] [Fintype V₂]
variable {G₁ : AttributedGraph V₁ L_V L_E} {G₂ : AttributedGraph V₂ L_V L_E}

/-- Under strict edge subadditivity, every F2-optimal assignment `xStar` satisfies
`xStar = liftF2 G₁ G₂ xStar.y`. -/
theorem liftF2_y_eq_of_isF2Optimal {c : EditCost G₁ G₂} (hc : c.IsStrictEdgeSubadditive)
    {xStar : F2Assignment G₁ G₂} (hopt : IsF2Optimal c xStar) :
    xStar = liftF2 G₁ G₂ xStar.y := by
  have hprime := (isF2PrimeOptimal_iff_isF2Optimal c xStar).mpr hopt
  have hfeas_lift : IsF2Feasible (liftF2 G₁ G₂ xStar.y) :=
    liftF2_isF2Feasible hopt.1.isMatchingFeasible
  have hge : matchingScore (inducedSimilarity c) xStar.y ≤ f2PrimeScore c xStar := by
    simpa [f2PrimeScore_liftF2] using hprime.2 (liftF2 G₁ G₂ xStar.y) hfeas_lift
  have hle : f2PrimeScore c xStar ≤ matchingScore (inducedSimilarity c) xStar.y :=
    f2PrimeScore_le_matchingScore hc.isEdgeSubadditive hopt.1
  have heq : f2PrimeScore c xStar = matchingScore (inducedSimilarity c) xStar.y :=
    le_antisymm hle hge
  rw [f2PrimeScore_def, matchingScore_def] at heq
  simp only [mul_assoc] at heq
  have hedge_sum :
      ∑ e₁ ∈ G₁.arcFinset, ∑ e₂ ∈ G₂.arcFinset,
        (inducedSimilarity c).edgeSim e₁ e₂ *
          (xStar.y e₁.1.1 e₂.1.1 * xStar.y e₁.1.2 e₂.1.2 - xStar.z e₁ e₂) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hpos_sim : ∀ e₁ e₂, 0 < (inducedSimilarity c).edgeSim e₁ e₂ := fun e₁ e₂ ↦ by
    rw [inducedSimilarity_edgeSim]
    linarith [(EditCost.isStrictEdgeSubadditive_iff c).mp hc e₁ e₂]
  have hterm_nonneg : ∀ e₁ ∈ G₁.arcFinset, ∀ e₂ ∈ G₂.arcFinset,
      0 ≤ (inducedSimilarity c).edgeSim e₁ e₂ *
        (xStar.y e₁.1.1 e₂.1.1 * xStar.y e₁.1.2 e₂.1.2 - xStar.z e₁ e₂) := fun e₁ _ e₂ _ ↦
    mul_nonneg (hpos_sim e₁ e₂).le (sub_nonneg.mpr (hopt.1.z_le_mul_y e₁ e₂))
  have houter := (Finset.sum_eq_zero_iff_of_nonneg fun e₁ he₁ ↦
    Finset.sum_nonneg fun e₂ he₂ ↦ hterm_nonneg e₁ he₁ e₂ he₂).mp hedge_sum
  ext i k
  · rfl
  · have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun e₂ he₂ ↦
      hterm_nonneg i (mem_arcFinset G₁ i) e₂ he₂).mp (houter i (mem_arcFinset G₁ i))
    have hmul0 := hinner k (mem_arcFinset G₂ k)
    rcases mul_eq_zero.mp hmul0 with hsim0 | hdiff0
    · exact False.elim ((hpos_sim i k).ne' hsim0)
    · rw [liftF2_z]
      linarith

/-- Under strict edge subadditivity, `xStar` is F2-optimal if and only if `xStar.y` is matching
optimal for `inducedSimilarity c` and `xStar = liftF2 G₁ G₂ xStar.y`. -/
theorem isF2Optimal_iff_isMatchingOptimal_and_eq_liftF2 {c : EditCost G₁ G₂}
    (hc : c.IsStrictEdgeSubadditive) (xStar : F2Assignment G₁ G₂) :
    IsF2Optimal c xStar ↔
      IsMatchingOptimal (inducedSimilarity c) xStar.y ∧ xStar = liftF2 G₁ G₂ xStar.y := by
  constructor
  · intro hopt
    exact ⟨isMatchingOptimal_y_of_isF2Optimal hc.isEdgeSubadditive hopt,
      liftF2_y_eq_of_isF2Optimal hc hopt⟩
  · rintro ⟨hmatch, heq⟩
    rw [heq]
    exact isF2Optimal_liftF2_of_isMatchingOptimal hc.isEdgeSubadditive hmatch

/-- Under strict edge subadditivity, `liftF2` and `y`-projection restrict to a bijection between
optimal GMM solutions for `inducedSimilarity c` and F2-optimal assignments for `c`. -/
@[expose] noncomputable def optimalMatchingEquivOptimalF2
    (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E)
    (c : EditCost G₁ G₂) (hc : c.IsStrictEdgeSubadditive) :
    {Y : Matrix V₁ V₂ ℝ // IsMatchingOptimal (inducedSimilarity c) Y} ≃
      {x : F2Assignment G₁ G₂ // IsF2Optimal c x} where
  toFun Y := ⟨liftF2 G₁ G₂ Y.1, isF2Optimal_liftF2_of_isMatchingOptimal hc.isEdgeSubadditive Y.2⟩
  invFun x := ⟨x.1.y, isMatchingOptimal_y_of_isF2Optimal hc.isEdgeSubadditive x.2⟩
  left_inv Y := Subtype.ext (liftF2_y G₁ G₂ Y.1)
  right_inv x := Subtype.ext (liftF2_y_eq_of_isF2Optimal hc x.2).symm

@[simp]
theorem optimalMatchingEquivOptimalF2_apply
    (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E)
    (c : EditCost G₁ G₂) (hc : c.IsStrictEdgeSubadditive)
    (Y : {Y : Matrix V₁ V₂ ℝ // IsMatchingOptimal (inducedSimilarity c) Y}) :
    (optimalMatchingEquivOptimalF2 G₁ G₂ c hc Y).1 = liftF2 G₁ G₂ Y.1 :=
  rfl

@[simp]
theorem optimalMatchingEquivOptimalF2_symm_apply
    (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E)
    (c : EditCost G₁ G₂) (hc : c.IsStrictEdgeSubadditive)
    (x : {x : F2Assignment G₁ G₂ // IsF2Optimal c x}) :
    ((optimalMatchingEquivOptimalF2 G₁ G₂ c hc).symm x).1 = x.1.y :=
  rfl

/-- Under strict edge subadditivity, there is a canonical bijection between optimal GMM solutions
for `inducedSimilarity c` and F1-optimal assignments for `c`. -/
@[expose] noncomputable def optimalMatchingEquivOptimalF1
    (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E)
    (c : EditCost G₁ G₂) (hc : c.IsStrictEdgeSubadditive) :
    {Y : Matrix V₁ V₂ ℝ // IsMatchingOptimal (inducedSimilarity c) Y} ≃
      {x : F1Assignment G₁ G₂ // IsF1Optimal c x} where
  toFun Y :=
    ⟨((f1EquivF2 G₁ G₂).symm ⟨liftF2 G₁ G₂ Y.1, liftF2_isF2Feasible Y.2.1⟩).1,
      isF1Optimal_liftF2_of_isMatchingOptimal hc.isEdgeSubadditive Y.2⟩
  invFun x := ⟨x.1.y, isMatchingOptimal_y_of_isF1Optimal hc.isEdgeSubadditive x.2⟩
  left_inv Y := by
    apply Subtype.ext
    simp
  right_inv x := by
    apply Subtype.ext
    let xF2 : {z : F2Assignment G₁ G₂ // IsF2Feasible z} := f1EquivF2 G₁ G₂ ⟨x.1, x.2.1⟩
    have hxF2_opt : IsF2Optimal c xF2.1 :=
      (isF2Optimal_f1EquivF2_iff c ⟨x.1, x.2.1⟩).mpr x.2
    have hlift : liftF2 G₁ G₂ x.1.y = xF2.1 := by
      simpa [xF2] using (liftF2_y_eq_of_isF2Optimal hc hxF2_opt).symm
    have hsub : ∀ hfeas : IsF2Feasible (liftF2 G₁ G₂ x.1.y),
        (⟨liftF2 G₁ G₂ x.1.y, hfeas⟩ : {z : F2Assignment G₁ G₂ // IsF2Feasible z}) = xF2 :=
      fun _ ↦ Subtype.ext hlift
    dsimp only
    rw [hsub]
    exact congrArg Subtype.val ((f1EquivF2 G₁ G₂).symm_apply_apply ⟨x.1, x.2.1⟩)

@[simp]
theorem optimalMatchingEquivOptimalF1_apply_y
    (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E)
    (c : EditCost G₁ G₂) (hc : c.IsStrictEdgeSubadditive)
    (Y : {Y : Matrix V₁ V₂ ℝ // IsMatchingOptimal (inducedSimilarity c) Y}) :
    (optimalMatchingEquivOptimalF1 G₁ G₂ c hc Y).1.y = Y.1 :=
  rfl

@[simp]
theorem optimalMatchingEquivOptimalF1_apply_z
    (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E)
    (c : EditCost G₁ G₂) (hc : c.IsStrictEdgeSubadditive)
    (Y : {Y : Matrix V₁ V₂ ℝ // IsMatchingOptimal (inducedSimilarity c) Y}) :
    (optimalMatchingEquivOptimalF1 G₁ G₂ c hc Y).1.z = (liftF2 G₁ G₂ Y.1).z :=
  rfl

@[simp]
theorem optimalMatchingEquivOptimalF1_symm_apply
    (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E)
    (c : EditCost G₁ G₂) (hc : c.IsStrictEdgeSubadditive)
    (x : {x : F1Assignment G₁ G₂ // IsF1Optimal c x}) :
    ((optimalMatchingEquivOptimalF1 G₁ G₂ c hc).symm x).1 = x.1.y :=
  rfl

/-- Under strict edge subadditivity, there is a canonical bijection between optimal GMM solutions
for `inducedSimilarity c` and optimal complete edit paths for `c`. -/
@[expose] noncomputable def optimalMatchingEquivOptimalEditPath
    (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E)
    (c : EditCost G₁ G₂) (hc : c.IsStrictEdgeSubadditive) :
    {Y : Matrix V₁ V₂ ℝ // IsMatchingOptimal (inducedSimilarity c) Y} ≃
      {lam : Finset (EditOp G₁ G₂) // IsOptimalEditPath c lam} where
  toFun Y :=
    ⟨((editPathEquivF2 G₁ G₂).symm ⟨liftF2 G₁ G₂ Y.1, liftF2_isF2Feasible Y.2.1⟩).1,
      isOptimalEditPath_liftF2_of_isMatchingOptimal hc.isEdgeSubadditive Y.2⟩
  invFun lam :=
    ⟨(editPathEquivF2 G₁ G₂ ⟨lam.1, lam.2.1⟩).1.y,
      isMatchingOptimal_of_isOptimalEditPath hc.isEdgeSubadditive lam.2⟩
  left_inv Y := by
    apply Subtype.ext
    have hη : ∀ z : {x : F2Assignment G₁ G₂ // IsF2Feasible x},
        (⟨((editPathEquivF2 G₁ G₂).symm z).1, ((editPathEquivF2 G₁ G₂).symm z).2⟩ :
          {lam : Finset (EditOp G₁ G₂) // IsEditPath G₁ G₂ lam}) =
        (editPathEquivF2 G₁ G₂).symm z := fun _ ↦ rfl
    dsimp only
    rw [hη, (editPathEquivF2 G₁ G₂).apply_symm_apply]
    exact liftF2_y G₁ G₂ Y.1
  right_inv lam := by
    apply Subtype.ext
    let xF2 : {x : F2Assignment G₁ G₂ // IsF2Feasible x} :=
      editPathEquivF2 G₁ G₂ ⟨lam.1, lam.2.1⟩
    have hxF2_opt : IsF2Optimal c xF2.1 :=
      (isF2Optimal_editPathEquivF2_iff c ⟨lam.1, lam.2.1⟩).mpr lam.2
    have hlift : liftF2 G₁ G₂ xF2.1.y = xF2.1 := (liftF2_y_eq_of_isF2Optimal hc hxF2_opt).symm
    have hsub : (⟨liftF2 G₁ G₂ xF2.1.y, liftF2_isF2Feasible xF2.2.isMatchingFeasible⟩ :
        {x : F2Assignment G₁ G₂ // IsF2Feasible x}) = xF2 :=
      Subtype.ext hlift
    dsimp only
    rw [hsub]
    exact congrArg Subtype.val ((editPathEquivF2 G₁ G₂).symm_apply_apply ⟨lam.1, lam.2.1⟩)

@[simp]
theorem optimalMatchingEquivOptimalEditPath_apply_mem_substVertex_iff
    (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E)
    (c : EditCost G₁ G₂) (hc : c.IsStrictEdgeSubadditive)
    (Y : {Y : Matrix V₁ V₂ ℝ // IsMatchingOptimal (inducedSimilarity c) Y}) (i : V₁) (k : V₂) :
    EditOp.substVertex i k ∈ (optimalMatchingEquivOptimalEditPath G₁ G₂ c hc Y).1 ↔
      Y.1 i k = 1 := by
  change EditOp.substVertex i k ∈
    ((editPathEquivF2 G₁ G₂).symm ⟨liftF2 G₁ G₂ Y.1, liftF2_isF2Feasible Y.2.1⟩).1 ↔ _
  simp

@[simp]
theorem optimalMatchingEquivOptimalEditPath_apply_mem_substEdge_iff
    (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E)
    (c : EditCost G₁ G₂) (hc : c.IsStrictEdgeSubadditive)
    (Y : {Y : Matrix V₁ V₂ ℝ // IsMatchingOptimal (inducedSimilarity c) Y})
    (e₁ : G₁.digraph.arcSet) (e₂ : G₂.digraph.arcSet) :
    EditOp.substEdge e₁ e₂ ∈ (optimalMatchingEquivOptimalEditPath G₁ G₂ c hc Y).1 ↔
      Y.1 e₁.1.1 e₂.1.1 = 1 ∧ Y.1 e₁.1.2 e₂.1.2 = 1 := by
  change EditOp.substEdge e₁ e₂ ∈
    ((editPathEquivF2 G₁ G₂).symm ⟨liftF2 G₁ G₂ Y.1, liftF2_isF2Feasible Y.2.1⟩).1 ↔ _
  rw [substEdge_mem_editPathEquivF2_symm, liftF2_z]
  rcases Y.2.1.isBinaryMatrix e₁.1.1 e₂.1.1 with h1 | h1 <;>
    rcases Y.2.1.isBinaryMatrix e₁.1.2 e₂.1.2 with h2 | h2 <;>
    simp [h1, h2]

@[simp]
theorem optimalMatchingEquivOptimalEditPath_symm_y
    (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E)
    (c : EditCost G₁ G₂) (hc : c.IsStrictEdgeSubadditive)
    (lam : {lam : Finset (EditOp G₁ G₂) // IsOptimalEditPath c lam}) :
    ((optimalMatchingEquivOptimalEditPath G₁ G₂ c hc).symm lam).1 =
      (editPathEquivF2 G₁ G₂ ⟨lam.1, lam.2.1⟩).1.y :=
  rfl

end StrictUnification

/-! ### Converse unification from graph matching to GED via `EditCost.ofSimilarity` -/

section ConverseOfSimilarity

variable {V₁ V₂ L_V L_E : Type*} [Fintype V₁] [Fintype V₂]
variable {G₁ : AttributedGraph V₁ L_V L_E} {G₂ : AttributedGraph V₂ L_V L_E}

/-- Under nonnegative edge similarities, `maxMatchingScore s` equals
`gedGamma (EditCost.ofSimilarity s) - graphEditDistance (EditCost.ofSimilarity s)`. -/
theorem maxMatchingScore_eq_gedGamma_sub_ged_ofSimilarity {s : GraphSimilarity G₁ G₂}
    (hs : s.IsEdgeNonneg) :
    maxMatchingScore s =
      gedGamma (EditCost.ofSimilarity s) - graphEditDistance (EditCost.ofSimilarity s) := by
  have hsub : (EditCost.ofSimilarity s).IsEdgeSubadditive :=
    (isEdgeSubadditive_ofSimilarity_iff s).mpr hs
  simpa [inducedSimilarity_ofSimilarity] using maxMatchingScore_inducedSimilarity hsub

/-- Under nonnegative edge similarities, the graph edit distance of `EditCost.ofSimilarity s`
equals `gedGamma (EditCost.ofSimilarity s) - maxMatchingScore s`. -/
theorem graphEditDistance_ofSimilarity {s : GraphSimilarity G₁ G₂} (hs : s.IsEdgeNonneg) :
    graphEditDistance (EditCost.ofSimilarity s) =
      gedGamma (EditCost.ofSimilarity s) - maxMatchingScore s := by
  linarith [maxMatchingScore_eq_gedGamma_sub_ged_ofSimilarity hs]

/-- Under nonnegative edge similarities, lifting an optimal matching matrix for `s` via `liftF2`
yields an F2-optimal assignment for `EditCost.ofSimilarity s`. -/
theorem isF2Optimal_ofSimilarity_liftF2 {s : GraphSimilarity G₁ G₂} (hs : s.IsEdgeNonneg)
    {YStar : Matrix V₁ V₂ ℝ} (hopt : IsMatchingOptimal s YStar) :
    IsF2Optimal (EditCost.ofSimilarity s) (liftF2 G₁ G₂ YStar) := by
  have hsub : (EditCost.ofSimilarity s).IsEdgeSubadditive :=
    (isEdgeSubadditive_ofSimilarity_iff s).mpr hs
  rw [← inducedSimilarity_ofSimilarity s] at hopt
  exact isF2Optimal_liftF2_of_isMatchingOptimal hsub hopt

/-- Under nonnegative edge similarities, lifting an optimal matching matrix for `s` yields an
optimal edit path for `EditCost.ofSimilarity s`. -/
theorem isOptimalEditPath_ofSimilarity_liftF2 {s : GraphSimilarity G₁ G₂} (hs : s.IsEdgeNonneg)
    {YStar : Matrix V₁ V₂ ℝ} (hopt : IsMatchingOptimal s YStar) :
    IsOptimalEditPath (EditCost.ofSimilarity s)
      ((editPathEquivF2 G₁ G₂).symm ⟨liftF2 G₁ G₂ YStar, liftF2_isF2Feasible hopt.1⟩).1 := by
  have hsub : (EditCost.ofSimilarity s).IsEdgeSubadditive :=
    (isEdgeSubadditive_ofSimilarity_iff s).mpr hs
  rw [← inducedSimilarity_ofSimilarity s] at hopt
  exact isOptimalEditPath_liftF2_of_isMatchingOptimal hsub hopt

/-- Under nonnegative edge similarities, the vertex matrix `xStar.y` of any F2-optimal assignment
for `EditCost.ofSimilarity s` is optimal for `s`. -/
theorem isMatchingOptimal_of_isF2Optimal_ofSimilarity {s : GraphSimilarity G₁ G₂}
    (hs : s.IsEdgeNonneg) {xStar : F2Assignment G₁ G₂}
    (hopt : IsF2Optimal (EditCost.ofSimilarity s) xStar) :
    IsMatchingOptimal s xStar.y := by
  have hsub : (EditCost.ofSimilarity s).IsEdgeSubadditive :=
    (isEdgeSubadditive_ofSimilarity_iff s).mpr hs
  rw [← inducedSimilarity_ofSimilarity s]
  exact isMatchingOptimal_y_of_isF2Optimal hsub hopt

/-- Under nonnegative edge similarities, the vertex matrix induced by any optimal edit path for
`EditCost.ofSimilarity s` is optimal for `s`. -/
theorem isMatchingOptimal_of_isOptimalEditPath_ofSimilarity {s : GraphSimilarity G₁ G₂}
    (hs : s.IsEdgeNonneg) {lam : Finset (EditOp G₁ G₂)}
    (hopt : IsOptimalEditPath (EditCost.ofSimilarity s) lam) :
    IsMatchingOptimal s (editPathEquivF2 G₁ G₂ ⟨lam, hopt.1⟩).1.y := by
  have hsub : (EditCost.ofSimilarity s).IsEdgeSubadditive :=
    (isEdgeSubadditive_ofSimilarity_iff s).mpr hs
  have hopt' := isMatchingOptimal_of_isOptimalEditPath hsub hopt
  rwa [inducedSimilarity_ofSimilarity s] at hopt'

/-- `EditCost.ofSimilarity s` is strictly edge subadditive if and only if all edge similarities of
`s` are strictly positive. -/
theorem isStrictEdgeSubadditive_ofSimilarity_iff (s : GraphSimilarity G₁ G₂) :
    (EditCost.ofSimilarity s).IsStrictEdgeSubadditive ↔ ∀ e₁ e₂, 0 < s.edgeSim e₁ e₂ := by
  simp only [EditCost.isStrictEdgeSubadditive_iff, EditCost.ofSimilarity_edgeSubst s,
    EditCost.ofSimilarity_edgeDel s, EditCost.ofSimilarity_edgeIns s]
  constructor <;> intro h e₁ e₂ <;> linarith [h e₁ e₂]

/-- Under strictly positive edge similarities, there is a canonical bijection between optimal
matching matrices for `s` and optimal edit paths for `EditCost.ofSimilarity s`. -/
@[expose] noncomputable def optimalMatchingEquivOptimalEditPathOfSimilarity
    (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E)
    (s : GraphSimilarity G₁ G₂) (hs : ∀ e₁ e₂, 0 < s.edgeSim e₁ e₂) :
    {Y : Matrix V₁ V₂ ℝ // IsMatchingOptimal s Y} ≃
      {lam : Finset (EditOp G₁ G₂) // IsOptimalEditPath (EditCost.ofSimilarity s) lam} :=
  (Equiv.subtypeEquivRight fun Y ↦ by rw [inducedSimilarity_ofSimilarity]).trans
    (optimalMatchingEquivOptimalEditPath G₁ G₂ (EditCost.ofSimilarity s)
      ((isStrictEdgeSubadditive_ofSimilarity_iff s).mpr hs))

@[simp]
theorem optimalMatchingEquivOptimalEditPathOfSimilarity_apply_mem_substVertex_iff
    (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E)
    (s : GraphSimilarity G₁ G₂) (hs : ∀ e₁ e₂, 0 < s.edgeSim e₁ e₂)
    (Y : {Y : Matrix V₁ V₂ ℝ // IsMatchingOptimal s Y}) (i : V₁) (k : V₂) :
    EditOp.substVertex i k ∈ (optimalMatchingEquivOptimalEditPathOfSimilarity G₁ G₂ s hs Y).1 ↔
      Y.1 i k = 1 :=
  optimalMatchingEquivOptimalEditPath_apply_mem_substVertex_iff G₁ G₂
    (EditCost.ofSimilarity s) ((isStrictEdgeSubadditive_ofSimilarity_iff s).mpr hs)
    ⟨Y.1, (inducedSimilarity_ofSimilarity s).symm ▸ Y.2⟩ i k

@[simp]
theorem optimalMatchingEquivOptimalEditPathOfSimilarity_apply_mem_substEdge_iff
    (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E)
    (s : GraphSimilarity G₁ G₂) (hs : ∀ e₁ e₂, 0 < s.edgeSim e₁ e₂)
    (Y : {Y : Matrix V₁ V₂ ℝ // IsMatchingOptimal s Y})
    (e₁ : G₁.digraph.arcSet) (e₂ : G₂.digraph.arcSet) :
    EditOp.substEdge e₁ e₂ ∈ (optimalMatchingEquivOptimalEditPathOfSimilarity G₁ G₂ s hs Y).1 ↔
      Y.1 e₁.1.1 e₂.1.1 = 1 ∧ Y.1 e₁.1.2 e₂.1.2 = 1 :=
  optimalMatchingEquivOptimalEditPath_apply_mem_substEdge_iff G₁ G₂
    (EditCost.ofSimilarity s) ((isStrictEdgeSubadditive_ofSimilarity_iff s).mpr hs)
    ⟨Y.1, (inducedSimilarity_ofSimilarity s).symm ▸ Y.2⟩ e₁ e₂

@[simp]
theorem optimalMatchingEquivOptimalEditPathOfSimilarity_symm_y
    (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E)
    (s : GraphSimilarity G₁ G₂) (hs : ∀ e₁ e₂, 0 < s.edgeSim e₁ e₂)
    (lam : {lam : Finset (EditOp G₁ G₂) // IsOptimalEditPath (EditCost.ofSimilarity s) lam}) :
    ((optimalMatchingEquivOptimalEditPathOfSimilarity G₁ G₂ s hs).symm lam).1 =
      (editPathEquivF2 G₁ G₂ ⟨lam.1, lam.2.1⟩).1.y :=
  rfl

end ConverseOfSimilarity

end AttributedGraph

end Papers.arxiv_2104_06186
