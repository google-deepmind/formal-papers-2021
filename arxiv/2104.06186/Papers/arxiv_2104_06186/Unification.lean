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

public import Papers.arxiv_2104_06186.ModelF2

/-!
# Unification of Graph Matching and Graph Edit Distance

Formalization of Section 5 of `arXiv:2104.06186v2`, establishing the algebraic and optimization
equivalence between the Graph Edit Distance (GED) formulation `F2` and the quadratic Graph
Matching Model (`GMM`), via the intermediate linear maximization reformulation `F2'` and the
quadratic model `GMM'`, up through the weak edge-subadditive value and optimal-solution
unification theorems. Strict edge-subadditive solution bijections and the converse GM-to-GED
reduction via `EditCost.ofSimilarity` are proved in `Papers.arxiv_2104_06186.UnificationEquiv`.

## Main declarations

All declarations live under `Papers.arxiv_2104_06186.AttributedGraph`:

- **Model `F2'` (linear maximization reformulation)**: `f2PrimeScore`, `f2PrimeScore_def`,
  `f2PrimeScore_zero`, `f2Cost_eq_gedGamma_sub_f2PrimeScore`,
  `f2PrimeScore_eq_gedGamma_sub_f2Cost`, `IsF2PrimeOptimal`, `isF2PrimeOptimal_def`,
  `isF2PrimeOptimal_iff`, `maxF2PrimeScore`, `maxF2PrimeScore_def`,
  `f2PrimeScore_image_nonempty`, `f2PrimeScore_image_bddAbove`,
  `f2PrimeScore_le_maxF2PrimeScore`, `le_maxF2PrimeScore`, `maxF2PrimeScore_le`,
  `zero_le_maxF2PrimeScore`, `isF2PrimeOptimal_iff_f2PrimeScore_eq_maxF2PrimeScore`,
  `isF2PrimeOptimal_iff_isF2Optimal`, `exists_isF2PrimeOptimal`,
  `exists_f2PrimeScore_eq_maxF2PrimeScore`, `maxF2PrimeScore_eq_gedGamma_sub_minF2Cost`,
  `maxF2PrimeScore_eq_gedGamma_sub_graphEditDistance`.
- **Quadratic matrix equivalence (`GMM'` / `GMM`)**:
  `dotProduct_mulVec_affinityMatrix_inducedSimilarity`,
  `isMatchingOptimal_iff_dotProduct_affinityMatrix`.
- **Canonical quadratic lift and unconditional bounds**: `liftF2`, `liftF2_def`, `liftF2_y`,
  `liftF2_z`, `liftF2_isF2Feasible`, `f2PrimeScore_liftF2`, `f2Cost_liftF2`,
  `minF2Cost_le_gedGamma_sub_maxMatchingScore`,
  `maxMatchingScore_inducedSimilarity_le_maxF2PrimeScore`,
  `maxMatchingScore_inducedSimilarity_le_gedGamma_sub_ged`.
- **Weak edge-subadditive unification**: `IsF2Feasible.z_le_mul_y`,
  `f2PrimeScore_le_matchingScore`, `gedGamma_sub_matchingScore_le_f2Cost`,
  `maxMatchingScore_inducedSimilarity`, `graphEditDistance_eq_gedGamma_sub_maxMatchingScore`,
  `minF2Cost_eq_gedGamma_sub_maxMatchingScore`, `maxF2PrimeScore_eq_maxMatchingScore`,
  `isF2Optimal_liftF2_of_isMatchingOptimal`, `isF1Optimal_liftF2_of_isMatchingOptimal`,
  `isOptimalEditPath_liftF2_of_isMatchingOptimal`, `isMatchingOptimal_y_of_isF2Optimal`,
  `isMatchingOptimal_y_of_isF1Optimal`, `isMatchingOptimal_of_isOptimalEditPath`.

## Source correspondence

- `elsarticle-template-1-num.tex` (Section 5):
  - Eq. `(15)` (Model `F2'`): `f2PrimeScore`, `f2Cost_eq_gedGamma_sub_f2PrimeScore`,
    `IsF2PrimeOptimal`, `maxF2PrimeScore`, `isF2PrimeOptimal_iff_isF2Optimal`,
    `maxF2PrimeScore_eq_gedGamma_sub_graphEditDistance`.
  - Model 3, Eqs. `(17a)`–`(17d)` (Model `GMM'`):
    `dotProduct_mulVec_affinityMatrix_inducedSimilarity`,
    `isMatchingOptimal_iff_dotProduct_affinityMatrix`, `liftF2`, `liftF2_isF2Feasible`,
    `f2PrimeScore_liftF2`, `f2Cost_liftF2`.
  - Proposition 1: `maxMatchingScore_inducedSimilarity`,
    `graphEditDistance_eq_gedGamma_sub_maxMatchingScore`,
    `isF2Optimal_liftF2_of_isMatchingOptimal`, `isF1Optimal_liftF2_of_isMatchingOptimal`,
    `isOptimalEditPath_liftF2_of_isMatchingOptimal`, `isMatchingOptimal_y_of_isF2Optimal`,
    `isMatchingOptimal_y_of_isF1Optimal`, `isMatchingOptimal_of_isOptimalEditPath`.

## Formalization notes

- In `elsarticle-template-1-num.tex` (Section 5,
  Proposition 1), the source claims unconditional equivalence between `F2`
  (and `F2'`) and `GMM'` / `GMM` under `inducedSimilarity c` by replacing `z_{ij,kl}` with
  `y_{i,k} y_{j,l}` and dropping `(13d)`–`(13e)`. In fact, `IsF2Feasible` only
  upper-bounds `z_{ij,kl} ≤ y_{i,k} y_{j,l}` (`IsF2Feasible.z_le_mul_y`), allowing `z_{ij,kl} = 0`
  when both endpoint pairs are matched:
  1. **Weak edge subadditivity (`EditCost.IsEdgeSubadditive`)** is required for value equivalence
     (`maxMatchingScore_inducedSimilarity`) and optimal lifting/projection between `GMM` and
     `F2`/`F1`/`IsOptimalEditPath`. Without it (`edgeDel e₁ + edgeIns e₂ < edgeSubst e₁ e₂`, i.e.,
     negative edge similarity), `maxMatchingScore (inducedSimilarity c)` can be strictly smaller
     than `gedGamma c - graphEditDistance c`.
  2. The proof also inherits the missing endpoint restrictions in `(13d)`–`(13e)`
     from Section 4 and assigns the label `eq:objective4` to two distinct displayed equations
     (Eq. `(14)` and Eq. `(16)`).
-/

public section

namespace Papers.arxiv_2104_06186

open Finset PaperLib

namespace AttributedGraph

open scoped F2Assignment

/-! ### Model F2': linear maximization reformulation -/

section ModelF2Prime

variable {V₁ V₂ L_V L_E : Type*} [Fintype V₁] [Fintype V₂]
variable {G₁ : AttributedGraph V₁ L_V L_E} {G₂ : AttributedGraph V₂ L_V L_E}

/-- Objective function `S'(y, z)` of the linear maximization model F2' under the induced
similarity `inducedSimilarity c`. -/
@[expose] noncomputable def f2PrimeScore (c : EditCost G₁ G₂) (x : F2Assignment G₁ G₂) : ℝ :=
  (∑ i : V₁, ∑ k : V₂, (inducedSimilarity c).vertexSim i k * x.y i k) +
    ∑ e₁ ∈ G₁.arcFinset, ∑ e₂ ∈ G₂.arcFinset,
      (inducedSimilarity c).edgeSim e₁ e₂ * x.z e₁ e₂

/-- Definitional unfolding of `f2PrimeScore`. -/
lemma f2PrimeScore_def (c : EditCost G₁ G₂) (x : F2Assignment G₁ G₂) :
    f2PrimeScore c x =
      (∑ i : V₁, ∑ k : V₂, (inducedSimilarity c).vertexSim i k * x.y i k) +
        ∑ e₁ ∈ G₁.arcFinset, ∑ e₂ ∈ G₂.arcFinset,
          (inducedSimilarity c).edgeSim e₁ e₂ * x.z e₁ e₂ :=
  rfl

/-- The F2' objective of the zero assignment `(0, 0)` vanishes. -/
@[simp]
theorem f2PrimeScore_zero (c : EditCost G₁ G₂) : f2PrimeScore c 0 = 0 := by
  rw [f2PrimeScore_def c]
  simp

/-- Unconditional affine duality between Model F2 minimization and Model F2' maximization:
`f2Cost c x = gedGamma c - f2PrimeScore c x`. -/
theorem f2Cost_eq_gedGamma_sub_f2PrimeScore (c : EditCost G₁ G₂) (x : F2Assignment G₁ G₂) :
    f2Cost c x = gedGamma c - f2PrimeScore c x := by
  rw [f2Cost_def c, f2PrimeScore_def c]
  simp only [inducedSimilarity_vertexSim, inducedSimilarity_edgeSim, neg_mul,
    Finset.sum_neg_distrib]
  ring

/-- Unconditional affine duality expressing `f2PrimeScore c x` as `gedGamma c - f2Cost c x`. -/
theorem f2PrimeScore_eq_gedGamma_sub_f2Cost (c : EditCost G₁ G₂) (x : F2Assignment G₁ G₂) :
    f2PrimeScore c x = gedGamma c - f2Cost c x := by
  linarith [f2Cost_eq_gedGamma_sub_f2PrimeScore c x]

/-- Predicate stating that `xStar` is an optimal solution to the linear maximization model F2'
under edit cost `c`. -/
@[expose] def IsF2PrimeOptimal (c : EditCost G₁ G₂) (xStar : F2Assignment G₁ G₂) : Prop :=
  IsF2Feasible xStar ∧ ∀ x, IsF2Feasible x → f2PrimeScore c x ≤ f2PrimeScore c xStar

/-- Definitional unfolding of `IsF2PrimeOptimal`. -/
lemma isF2PrimeOptimal_def (c : EditCost G₁ G₂) (xStar : F2Assignment G₁ G₂) :
    IsF2PrimeOptimal c xStar =
      (IsF2Feasible xStar ∧ ∀ x, IsF2Feasible x → f2PrimeScore c x ≤ f2PrimeScore c xStar) :=
  rfl

/-- Equivalence characterization of `IsF2PrimeOptimal`. -/
@[grind =]
theorem isF2PrimeOptimal_iff (c : EditCost G₁ G₂) (xStar : F2Assignment G₁ G₂) :
    IsF2PrimeOptimal c xStar ↔
      IsF2Feasible xStar ∧ ∀ x, IsF2Feasible x → f2PrimeScore c x ≤ f2PrimeScore c xStar := by
  rw [isF2PrimeOptimal_def c xStar]

/-- Maximum achievable objective value of Model F2' over all F2-feasible assignments on finite
graphs `G₁` and `G₂`. -/
@[expose] noncomputable def maxF2PrimeScore (c : EditCost G₁ G₂) : ℝ :=
  sSup (f2PrimeScore c '' {x | IsF2Feasible x})

/-- Definitional unfolding of `maxF2PrimeScore`. -/
lemma maxF2PrimeScore_def (c : EditCost G₁ G₂) :
    maxF2PrimeScore c = sSup (f2PrimeScore c '' {x | IsF2Feasible x}) :=
  rfl

/-- The set of F2' objective values over feasible assignments is nonempty (witnessed by `0`). -/
theorem f2PrimeScore_image_nonempty (c : EditCost G₁ G₂) :
    (f2PrimeScore c '' {x | IsF2Feasible x}).Nonempty :=
  ⟨f2PrimeScore c 0, 0, zero_isF2Feasible, rfl⟩

/-- The set of F2' objective values over feasible assignments on finite graphs is bounded above. -/
theorem f2PrimeScore_image_bddAbove (c : EditCost G₁ G₂) :
    BddAbove (f2PrimeScore c '' {x | IsF2Feasible x}) :=
  ((finite_isF2Feasible G₁ G₂).image (f2PrimeScore c)).bddAbove

/-- The F2' score of any F2-feasible assignment is at most `maxF2PrimeScore c`. -/
theorem f2PrimeScore_le_maxF2PrimeScore (c : EditCost G₁ G₂)
    {x : F2Assignment G₁ G₂} (hx : IsF2Feasible x) :
    f2PrimeScore c x ≤ maxF2PrimeScore c := by
  rw [maxF2PrimeScore_def]
  exact le_csSup (f2PrimeScore_image_bddAbove c) ⟨x, hx, rfl⟩

/-- Any real lower bound on the F2' score of some feasible assignment is at most
`maxF2PrimeScore c`. -/
theorem le_maxF2PrimeScore (c : EditCost G₁ G₂) {r : ℝ} {x : F2Assignment G₁ G₂}
    (hx : IsF2Feasible x) (hr : r ≤ f2PrimeScore c x) :
    r ≤ maxF2PrimeScore c :=
  hr.trans (f2PrimeScore_le_maxF2PrimeScore c hx)

/-- Any upper bound on all feasible F2' scores bounds `maxF2PrimeScore c` from above. -/
theorem maxF2PrimeScore_le (c : EditCost G₁ G₂) {r : ℝ}
    (hr : ∀ x, IsF2Feasible x → f2PrimeScore c x ≤ r) :
    maxF2PrimeScore c ≤ r := by
  rw [maxF2PrimeScore_def]
  refine csSup_le (f2PrimeScore_image_nonempty c) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hr x hx

/-- `maxF2PrimeScore c` is always nonnegative (achieved at least by `0`). -/
theorem zero_le_maxF2PrimeScore (c : EditCost G₁ G₂) : 0 ≤ maxF2PrimeScore c := by
  simpa using f2PrimeScore_le_maxF2PrimeScore c zero_isF2Feasible

/-- An assignment `xStar` is F2'-optimal if and only if it is F2-feasible and its F2' score equals
`maxF2PrimeScore c`. -/
theorem isF2PrimeOptimal_iff_f2PrimeScore_eq_maxF2PrimeScore
    (c : EditCost G₁ G₂) (xStar : F2Assignment G₁ G₂) :
    IsF2PrimeOptimal c xStar ↔ IsF2Feasible xStar ∧ f2PrimeScore c xStar = maxF2PrimeScore c := by
  rw [isF2PrimeOptimal_iff]
  refine ⟨fun ⟨hfeas, hmax⟩ ↦ ⟨hfeas, le_antisymm ?_ ?_⟩, fun ⟨hfeas, heq⟩ ↦ ⟨hfeas, fun x hx ↦ ?_⟩⟩
  · exact f2PrimeScore_le_maxF2PrimeScore c hfeas
  · exact maxF2PrimeScore_le c hmax
  · rw [heq]
    exact f2PrimeScore_le_maxF2PrimeScore c hx

/-- Unconditional optimality equivalence between Model F2' maximization and Model F2 minimization.
-/
theorem isF2PrimeOptimal_iff_isF2Optimal (c : EditCost G₁ G₂) (xStar : F2Assignment G₁ G₂) :
    IsF2PrimeOptimal c xStar ↔ IsF2Optimal c xStar := by
  rw [isF2PrimeOptimal_iff, isF2Optimal_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  rw [f2Cost_eq_gedGamma_sub_f2PrimeScore, f2Cost_eq_gedGamma_sub_f2PrimeScore]
  exact (sub_le_sub_iff_left (gedGamma c)).symm

/-- Every finite pair of attributed graphs admits an F2'-optimal assignment under any `EditCost`. -/
theorem exists_isF2PrimeOptimal (c : EditCost G₁ G₂) : ∃ xStar, IsF2PrimeOptimal c xStar := by
  obtain ⟨xStar, hopt⟩ := exists_isF2Optimal c
  exact ⟨xStar, (isF2PrimeOptimal_iff_isF2Optimal c xStar).mpr hopt⟩

/-- There exists an F2-feasible assignment attaining `maxF2PrimeScore c`. -/
theorem exists_f2PrimeScore_eq_maxF2PrimeScore (c : EditCost G₁ G₂) :
    ∃ xStar, IsF2Feasible xStar ∧ f2PrimeScore c xStar = maxF2PrimeScore c := by
  obtain ⟨xStar, hopt⟩ := exists_isF2PrimeOptimal c
  exact ⟨xStar, (isF2PrimeOptimal_iff_f2PrimeScore_eq_maxF2PrimeScore c xStar).mp hopt⟩

/-- Unconditional value identity `maxF2PrimeScore c = gedGamma c - minF2Cost c`. -/
theorem maxF2PrimeScore_eq_gedGamma_sub_minF2Cost (c : EditCost G₁ G₂) :
    maxF2PrimeScore c = gedGamma c - minF2Cost c := by
  obtain ⟨xStar, hopt⟩ := exists_isF2Optimal c
  have hmin : f2Cost c xStar = minF2Cost c :=
    ((isF2Optimal_iff_f2Cost_eq_minF2Cost c xStar).mp hopt).2
  have hmax : f2PrimeScore c xStar = maxF2PrimeScore c :=
    ((isF2PrimeOptimal_iff_f2PrimeScore_eq_maxF2PrimeScore c xStar).mp
      ((isF2PrimeOptimal_iff_isF2Optimal c xStar).mpr hopt)).2
  linarith [f2PrimeScore_eq_gedGamma_sub_f2Cost c xStar]

/-- Unconditional value identity `maxF2PrimeScore c = gedGamma c - graphEditDistance c`. -/
theorem maxF2PrimeScore_eq_gedGamma_sub_graphEditDistance (c : EditCost G₁ G₂) :
    maxF2PrimeScore c = gedGamma c - graphEditDistance c := by
  rw [maxF2PrimeScore_eq_gedGamma_sub_minF2Cost c, minF2Cost_eq_graphEditDistance c]

end ModelF2Prime

/-! ### Quadratic matrix equivalence: Model GMM' and Model GMM -/

section QuadraticMatrixEquivalence

variable {V₁ V₂ L_V L_E : Type*} [Fintype V₁] [Fintype V₂]
variable {G₁ : AttributedGraph V₁ L_V L_E} {G₂ : AttributedGraph V₂ L_V L_E}

/-- On any binary matrix `Y`, the quadratic form of `affinityMatrix G₁ G₂ (inducedSimilarity c)`
equals the matching score `matchingScore (inducedSimilarity c) Y`. -/
theorem dotProduct_mulVec_affinityMatrix_inducedSimilarity (c : EditCost G₁ G₂)
    {Y : Matrix V₁ V₂ ℝ} (hY : UnitCommitment.IsBinaryMatrix Y) :
    (fun p : V₁ × V₂ ↦ Y p.1 p.2) ⬝ᵥ
        (affinityMatrix G₁ G₂ (inducedSimilarity c)).mulVec (fun p : V₁ × V₂ ↦ Y p.1 p.2) =
      matchingScore (inducedSimilarity c) Y :=
  dotProduct_mulVec_affinityMatrix_eq (inducedSimilarity c) hY

/-- Equivalence between `IsMatchingOptimal s YStar` and maximizing the affinity-matrix quadratic
form `y ⬝ᵥ (affinityMatrix G₁ G₂ s).mulVec y` over matching-feasible matrices. -/
theorem isMatchingOptimal_iff_dotProduct_affinityMatrix
    (s : GraphSimilarity G₁ G₂) (YStar : Matrix V₁ V₂ ℝ) :
    IsMatchingOptimal s YStar ↔
      IsMatchingFeasible YStar ∧
        ∀ Y, IsMatchingFeasible Y →
          (fun p : V₁ × V₂ ↦ Y p.1 p.2) ⬝ᵥ
              (affinityMatrix G₁ G₂ s).mulVec (fun p : V₁ × V₂ ↦ Y p.1 p.2) ≤
            (fun p : V₁ × V₂ ↦ YStar p.1 p.2) ⬝ᵥ
              (affinityMatrix G₁ G₂ s).mulVec (fun p : V₁ × V₂ ↦ YStar p.1 p.2) := by
  rw [isMatchingOptimal_iff]
  refine and_congr_right fun hStar ↦ forall₂_congr fun Y hY ↦ ?_
  rw [dotProduct_mulVec_affinityMatrix_eq s hY.isBinaryMatrix,
    dotProduct_mulVec_affinityMatrix_eq s hStar.isBinaryMatrix]

end QuadraticMatrixEquivalence

/-! ### Canonical lift from matching matrices to Model F2 and unconditional bounds -/

section LiftF2

variable {V₁ V₂ L_V L_E : Type*}

/-- Canonical quadratic lift of a vertex assignment matrix `Y : Matrix V₁ V₂ ℝ` to an F2
assignment `(y, z)` with `z e₁ e₂ = Y e₁.1.1 e₂.1.1 * Y e₁.1.2 e₂.1.2`. -/
@[expose] def liftF2 (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E)
    (Y : Matrix V₁ V₂ ℝ) : F2Assignment G₁ G₂ where
  y := Y
  z e₁ e₂ := Y e₁.1.1 e₂.1.1 * Y e₁.1.2 e₂.1.2

/-- Definitional unfolding of `liftF2`. -/
lemma liftF2_def (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E)
    (Y : Matrix V₁ V₂ ℝ) :
    liftF2 G₁ G₂ Y = ⟨Y, fun e₁ e₂ ↦ Y e₁.1.1 e₂.1.1 * Y e₁.1.2 e₂.1.2⟩ :=
  rfl

@[simp, grind =]
theorem liftF2_y (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E)
    (Y : Matrix V₁ V₂ ℝ) : (liftF2 G₁ G₂ Y).y = Y :=
  rfl

@[simp, grind =]
theorem liftF2_z (G₁ : AttributedGraph V₁ L_V L_E) (G₂ : AttributedGraph V₂ L_V L_E)
    (Y : Matrix V₁ V₂ ℝ) (e₁ : G₁.digraph.arcSet) (e₂ : G₂.digraph.arcSet) :
    (liftF2 G₁ G₂ Y).z e₁ e₂ = Y e₁.1.1 e₂.1.1 * Y e₁.1.2 e₂.1.2 :=
  rfl

section LiftF2Finite

variable [Fintype V₁] [Fintype V₂]
variable {G₁ : AttributedGraph V₁ L_V L_E} {G₂ : AttributedGraph V₂ L_V L_E}

private lemma sum_filter_arc_mul_le (G₂ : AttributedGraph V₂ L_V L_E)
    {Y : Matrix V₁ V₂ ℝ} (hY : IsMatchingFeasible Y)
    (u₁ u₂ : V₁) (v : V₂) (f g : G₂.digraph.arcSet → V₂)
    (hinj : ∀ e₂ e₂', f e₂ = f e₂' → g e₂ = g e₂' → e₂ = e₂') :
    (by classical exact ∑ e₂ ∈ G₂.arcFinset with f e₂ = v, Y u₁ (f e₂) * Y u₂ (g e₂)) ≤
      Y u₁ v := by
  classical
  let S := G₂.arcFinset.filter fun e₂ ↦ f e₂ = v
  have hfilt : (by classical exact ∑ e₂ ∈ G₂.arcFinset with f e₂ = v, Y u₁ (f e₂) * Y u₂ (g e₂)) =
      ∑ e₂ ∈ S, Y u₁ (f e₂) * Y u₂ (g e₂) := by
    simp only [S, Finset.sum_filter]
  have hfactor : ∑ e₂ ∈ S, Y u₁ (f e₂) * Y u₂ (g e₂) = Y u₁ v * ∑ e₂ ∈ S, Y u₂ (g e₂) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₂ he₂ ↦ ?_
    rw [(Finset.mem_filter.mp he₂).2]
  have hg_inj : Set.InjOn g S := fun e₂ he₂ e₂' he₂' hgg ↦
    hinj e₂ e₂' ((Finset.mem_filter.mp he₂).2.trans (Finset.mem_filter.mp he₂').2.symm) hgg
  have hle : ∑ e₂ ∈ S, Y u₂ (g e₂) ≤ 1 := by
    calc
      ∑ e₂ ∈ S, Y u₂ (g e₂) = ∑ l ∈ S.image g, Y u₂ l :=
        (Finset.sum_image fun e₂ he₂ e₂' he₂' hgg ↦ hg_inj he₂ he₂' hgg).symm
      _ ≤ ∑ l : V₂, Y u₂ l :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ ↦ hY.nonneg u₂ l
      _ = UnitCommitment.rowSum Y u₂ := (UnitCommitment.rowSum_apply Y u₂).symm
      _ ≤ 1 := hY.rowSum_le_one u₂
  rw [hfilt, hfactor]
  exact mul_le_of_le_one_right (hY.nonneg u₁ v) hle

/-- Every feasible matching matrix `Y` lifts unconditionally to an F2-feasible assignment
`liftF2 G₁ G₂ Y`. -/
theorem liftF2_isF2Feasible {Y : Matrix V₁ V₂ ℝ} (hY : IsMatchingFeasible Y) :
    IsF2Feasible (liftF2 G₁ G₂ Y) := by
  rw [isF2Feasible_iff, liftF2_y]
  refine ⟨hY, fun e₁ e₂ ↦ ?_, fun e₁ k ↦ ?_, fun e₁ l ↦ ?_⟩
  · rw [liftF2_z]
    rcases hY.isBinaryMatrix e₁.1.1 e₂.1.1 with h1 | h1 <;>
      rcases hY.isBinaryMatrix e₁.1.2 e₂.1.2 with h2 | h2 <;> simp [h1, h2]
  · simpa only [liftF2_z] using sum_filter_arc_mul_le G₂ hY e₁.1.1 e₁.1.2 k
      (fun e₂ ↦ e₂.1.1) (fun e₂ ↦ e₂.1.2) fun e₂ e₂' h1 h2 ↦ Subtype.ext (Prod.ext h1 h2)
  · have hsum := sum_filter_arc_mul_le G₂ hY e₁.1.2 e₁.1.1 l
      (fun e₂ ↦ e₂.1.2) (fun e₂ ↦ e₂.1.1) fun e₂ e₂' h2 h1 ↦ Subtype.ext (Prod.ext h1 h2)
    simpa only [liftF2_z, mul_comm] using hsum

/-- On any matrix `Y`, the F2' score of `liftF2 G₁ G₂ Y` equals
`matchingScore (inducedSimilarity c) Y`. -/
@[simp]
theorem f2PrimeScore_liftF2 (c : EditCost G₁ G₂) (Y : Matrix V₁ V₂ ℝ) :
    f2PrimeScore c (liftF2 G₁ G₂ Y) = matchingScore (inducedSimilarity c) Y := by
  rw [f2PrimeScore_def c, matchingScore_def]
  simp only [liftF2_y, liftF2_z, mul_assoc]

/-- On any matrix `Y`, the F2 cost of `liftF2 G₁ G₂ Y` equals
`gedGamma c - matchingScore (inducedSimilarity c) Y`. -/
theorem f2Cost_liftF2 (c : EditCost G₁ G₂) (Y : Matrix V₁ V₂ ℝ) :
    f2Cost c (liftF2 G₁ G₂ Y) = gedGamma c - matchingScore (inducedSimilarity c) Y := by
  rw [f2Cost_eq_gedGamma_sub_f2PrimeScore c, f2PrimeScore_liftF2 c]

/-- Unconditional upper bound `minF2Cost c ≤ gedGamma c - maxMatchingScore (inducedSimilarity c)`.
-/
theorem minF2Cost_le_gedGamma_sub_maxMatchingScore (c : EditCost G₁ G₂) :
    minF2Cost c ≤ gedGamma c - maxMatchingScore (inducedSimilarity c) := by
  obtain ⟨YStar, hfeas, hscore⟩ := exists_matchingScore_eq_maxMatchingScore (inducedSimilarity c)
  have hle := minF2Cost_le c (liftF2_isF2Feasible hfeas)
  rw [f2Cost_liftF2, hscore] at hle
  exact hle

/-- Unconditional upper bound `maxMatchingScore (inducedSimilarity c) ≤ maxF2PrimeScore c`. -/
theorem maxMatchingScore_inducedSimilarity_le_maxF2PrimeScore (c : EditCost G₁ G₂) :
    maxMatchingScore (inducedSimilarity c) ≤ maxF2PrimeScore c := by
  rw [maxF2PrimeScore_eq_gedGamma_sub_minF2Cost]
  linarith [minF2Cost_le_gedGamma_sub_maxMatchingScore c]

/-- Unconditional upper bound
`maxMatchingScore (inducedSimilarity c) ≤ gedGamma c - graphEditDistance c`. -/
theorem maxMatchingScore_inducedSimilarity_le_gedGamma_sub_ged (c : EditCost G₁ G₂) :
    maxMatchingScore (inducedSimilarity c) ≤ gedGamma c - graphEditDistance c := by
  rw [← minF2Cost_eq_graphEditDistance]
  linarith [minF2Cost_le_gedGamma_sub_maxMatchingScore c]

end LiftF2Finite

end LiftF2

/-! ### Weak edge-subadditive unification -/

section Unification

variable {V₁ V₂ L_V L_E : Type*} [Fintype V₁] [Fintype V₂]
variable {G₁ : AttributedGraph V₁ L_V L_E} {G₂ : AttributedGraph V₂ L_V L_E}

/-- Every F2-feasible assignment satisfies `x.z e₁ e₂ ≤ x.y e₁.1.1 e₂.1.1 * x.y e₁.1.2 e₂.1.2`. -/
theorem IsF2Feasible.z_le_mul_y {x : F2Assignment G₁ G₂} (hx : IsF2Feasible x)
    (e₁ : G₁.digraph.arcSet) (e₂ : G₂.digraph.arcSet) :
    x.z e₁ e₂ ≤ x.y e₁.1.1 e₂.1.1 * x.y e₁.1.2 e₂.1.2 := by
  have h1 := hx.z_le_y_head e₁ e₂
  have h2 := hx.z_le_y_tail e₁ e₂
  rcases hx.isMatchingFeasible.isBinaryMatrix e₁.1.1 e₂.1.1 with ha | ha <;>
    rcases hx.isMatchingFeasible.isBinaryMatrix e₁.1.2 e₂.1.2 with hb | hb <;>
    rcases hx.z_binary e₁ e₂ with hz | hz <;>
    simp only [ha, hb, hz] at h1 h2 ⊢ <;>
    linarith

/-- Under weak edge subadditivity, the F2' score of any F2-feasible assignment `x` is bounded
above by `matchingScore (inducedSimilarity c) x.y`. -/
theorem f2PrimeScore_le_matchingScore {c : EditCost G₁ G₂} (hc : c.IsEdgeSubadditive)
    {x : F2Assignment G₁ G₂} (hx : IsF2Feasible x) :
    f2PrimeScore c x ≤ matchingScore (inducedSimilarity c) x.y := by
  rw [f2PrimeScore_def, matchingScore_def]
  refine add_le_add le_rfl (Finset.sum_le_sum fun e₁ _ ↦ Finset.sum_le_sum fun e₂ _ ↦ ?_)
  have hnonneg : 0 ≤ (inducedSimilarity c).edgeSim e₁ e₂ :=
    (isEdgeNonneg_inducedSimilarity_iff c).mpr hc e₁ e₂
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hx.z_le_mul_y e₁ e₂) hnonneg

/-- Under weak edge subadditivity, `gedGamma c - matchingScore (inducedSimilarity c) x.y ≤
f2Cost c x` for every F2-feasible assignment `x`. -/
theorem gedGamma_sub_matchingScore_le_f2Cost {c : EditCost G₁ G₂} (hc : c.IsEdgeSubadditive)
    {x : F2Assignment G₁ G₂} (hx : IsF2Feasible x) :
    gedGamma c - matchingScore (inducedSimilarity c) x.y ≤ f2Cost c x := by
  rw [f2Cost_eq_gedGamma_sub_f2PrimeScore]
  linarith [f2PrimeScore_le_matchingScore hc hx]

/-- Under weak edge subadditivity, the maximum matching score for `inducedSimilarity c` equals
`gedGamma c - graphEditDistance c`. -/
theorem maxMatchingScore_inducedSimilarity {c : EditCost G₁ G₂} (hc : c.IsEdgeSubadditive) :
    maxMatchingScore (inducedSimilarity c) = gedGamma c - graphEditDistance c := by
  refine le_antisymm (maxMatchingScore_inducedSimilarity_le_gedGamma_sub_ged c) ?_
  obtain ⟨xStar, hfeas, hmin⟩ := exists_f2Cost_eq_minF2Cost c
  have hscore := matchingScore_le_maxMatchingScore (inducedSimilarity c) hfeas.isMatchingFeasible
  have hle := gedGamma_sub_matchingScore_le_f2Cost hc hfeas
  have hged := minF2Cost_eq_graphEditDistance c
  linarith

/-- Under weak edge subadditivity, `graphEditDistance c` equals
`gedGamma c - maxMatchingScore (inducedSimilarity c)`. -/
theorem graphEditDistance_eq_gedGamma_sub_maxMatchingScore {c : EditCost G₁ G₂}
    (hc : c.IsEdgeSubadditive) :
    graphEditDistance c = gedGamma c - maxMatchingScore (inducedSimilarity c) := by
  linarith [maxMatchingScore_inducedSimilarity hc]

/-- Under weak edge subadditivity, `minF2Cost c` equals
`gedGamma c - maxMatchingScore (inducedSimilarity c)`. -/
theorem minF2Cost_eq_gedGamma_sub_maxMatchingScore {c : EditCost G₁ G₂}
    (hc : c.IsEdgeSubadditive) :
    minF2Cost c = gedGamma c - maxMatchingScore (inducedSimilarity c) := by
  rw [minF2Cost_eq_graphEditDistance, graphEditDistance_eq_gedGamma_sub_maxMatchingScore hc]

/-- Under weak edge subadditivity, `maxF2PrimeScore c = maxMatchingScore (inducedSimilarity c)`.
-/
theorem maxF2PrimeScore_eq_maxMatchingScore {c : EditCost G₁ G₂} (hc : c.IsEdgeSubadditive) :
    maxF2PrimeScore c = maxMatchingScore (inducedSimilarity c) := by
  rw [maxF2PrimeScore_eq_gedGamma_sub_graphEditDistance, maxMatchingScore_inducedSimilarity hc]

/-- Under weak edge subadditivity, lifting an optimal matching matrix `YStar` via `liftF2` yields
an F2-optimal assignment. -/
theorem isF2Optimal_liftF2_of_isMatchingOptimal {c : EditCost G₁ G₂} (hc : c.IsEdgeSubadditive)
    {YStar : Matrix V₁ V₂ ℝ} (hopt : IsMatchingOptimal (inducedSimilarity c) YStar) :
    IsF2Optimal c (liftF2 G₁ G₂ YStar) := by
  rw [isF2Optimal_iff_f2Cost_eq_minF2Cost]
  have hscore := (isMatchingOptimal_iff_matchingScore_eq_maxMatchingScore _ YStar).mp hopt
  refine ⟨liftF2_isF2Feasible hopt.1, ?_⟩
  rw [f2Cost_liftF2, hscore.2, minF2Cost_eq_gedGamma_sub_maxMatchingScore hc]

/-- Under weak edge subadditivity, lifting an optimal matching matrix `YStar` to Model F1 yields
an F1-optimal assignment. -/
theorem isF1Optimal_liftF2_of_isMatchingOptimal {c : EditCost G₁ G₂} (hc : c.IsEdgeSubadditive)
    {YStar : Matrix V₁ V₂ ℝ} (hopt : IsMatchingOptimal (inducedSimilarity c) YStar) :
    IsF1Optimal c
      ((f1EquivF2 G₁ G₂).symm ⟨liftF2 G₁ G₂ YStar, liftF2_isF2Feasible hopt.1⟩).1 :=
  (isF1Optimal_f1EquivF2_symm_iff c
    ⟨liftF2 G₁ G₂ YStar, liftF2_isF2Feasible hopt.1⟩).mpr
    (isF2Optimal_liftF2_of_isMatchingOptimal hc hopt)

/-- Under weak edge subadditivity, lifting an optimal matching matrix `YStar` to complete edit
paths yields an optimal edit path. -/
theorem isOptimalEditPath_liftF2_of_isMatchingOptimal {c : EditCost G₁ G₂}
    (hc : c.IsEdgeSubadditive) {YStar : Matrix V₁ V₂ ℝ}
    (hopt : IsMatchingOptimal (inducedSimilarity c) YStar) :
    IsOptimalEditPath c
      ((editPathEquivF2 G₁ G₂).symm ⟨liftF2 G₁ G₂ YStar, liftF2_isF2Feasible hopt.1⟩).1 :=
  (isOptimalEditPath_editPathEquivF2_symm_iff c
    ⟨liftF2 G₁ G₂ YStar, liftF2_isF2Feasible hopt.1⟩).mpr
    (isF2Optimal_liftF2_of_isMatchingOptimal hc hopt)

/-- Under weak edge subadditivity, the vertex matrix `xStar.y` of any F2-optimal assignment is an
optimal matching matrix for `inducedSimilarity c`. -/
theorem isMatchingOptimal_y_of_isF2Optimal {c : EditCost G₁ G₂} (hc : c.IsEdgeSubadditive)
    {xStar : F2Assignment G₁ G₂} (hopt : IsF2Optimal c xStar) :
    IsMatchingOptimal (inducedSimilarity c) xStar.y := by
  rw [isMatchingOptimal_iff_matchingScore_eq_maxMatchingScore]
  have hx := (isF2Optimal_iff_f2Cost_eq_minF2Cost c xStar).mp hopt
  refine ⟨hx.1.isMatchingFeasible,
    le_antisymm (matchingScore_le_maxMatchingScore _ hx.1.isMatchingFeasible) ?_⟩
  have h1 := gedGamma_sub_matchingScore_le_f2Cost hc hx.1
  have h2 := minF2Cost_eq_gedGamma_sub_maxMatchingScore hc
  linarith [hx.2]

/-- Under weak edge subadditivity, the vertex matrix `xStar.y` of any F1-optimal assignment is an
optimal matching matrix for `inducedSimilarity c`. -/
theorem isMatchingOptimal_y_of_isF1Optimal {c : EditCost G₁ G₂} (hc : c.IsEdgeSubadditive)
    {xStar : F1Assignment G₁ G₂} (hopt : IsF1Optimal c xStar) :
    IsMatchingOptimal (inducedSimilarity c) xStar.y := by
  have hF2 : IsF2Optimal c (f1EquivF2 G₁ G₂ ⟨xStar, hopt.1⟩).1 :=
    (isF2Optimal_f1EquivF2_iff c ⟨xStar, hopt.1⟩).mpr hopt
  simpa using isMatchingOptimal_y_of_isF2Optimal hc hF2

/-- Under weak edge subadditivity, the vertex assignment matrix induced by any optimal edit path
`lam` is an optimal matching matrix for `inducedSimilarity c`. -/
theorem isMatchingOptimal_of_isOptimalEditPath {c : EditCost G₁ G₂} (hc : c.IsEdgeSubadditive)
    {lam : Finset (EditOp G₁ G₂)} (hopt : IsOptimalEditPath c lam) :
    IsMatchingOptimal (inducedSimilarity c) (editPathEquivF2 G₁ G₂ ⟨lam, hopt.1⟩).1.y :=
  isMatchingOptimal_y_of_isF2Optimal hc ((isF2Optimal_editPathEquivF2_iff c ⟨lam, hopt.1⟩).mpr hopt)

end Unification

end AttributedGraph

end Papers.arxiv_2104_06186
