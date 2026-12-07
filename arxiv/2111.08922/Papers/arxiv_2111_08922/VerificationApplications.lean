module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojie Xu, Joel Vaughan, Jie Chen, Aijun
   Zhang, Agus Sudjianto, "Traversing the Local Polytopes of ReLU Neural Networks: A Unified
   Approach for Network Verification", arXiv:2111.08922 (v2), https://arxiv.org/abs/2111.08922.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Papers.arxiv_2111_08922.LocalPolytopes

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.Compact

/-!
# Local Adversarial Attacks and Monotonicity Verification (`arXiv:2111.08922`, §§5.1, 5.3)

Formalizes Sections 5.1 and 5.3 of Xu, Vaughan, Chen, Zhang, and Sudjianto (*Traversing the Local
Polytopes of ReLU Neural Networks: A Unified Approach for Network Verification*,
`arXiv:2111.08922v2`) under standard Lean axioms on canonical `TauCeti.Neuromanifold.MLPSpec`,
`Optimization`, `Real.sigmoid`, and `Finset.softmax` carriers (with §5.2 counterfactual sample
generation and the joint Section 5 witness in `CounterfactualGeneration.lean`):

- **Local adversarial attacks (§5.1, `main.tex:473–506`)**:
  - Scalar ReLU network evaluation `scalarNet` and local affine piece `localAffineScalar`.
  - Exact adversarial deviation identity (`eq:local_adversarial_attack`), polytope-wise `sup'`
    and `inf'` decomposition over `Optimization.hierarchicalTraverse`, and compact convex global
    extremum attainment inside a traversed local polytope.
  - Binary logistic equivalence via strict monotonicity of `Real.sigmoid`.
  - Categorical `Finset.softmax` adversarial minimization equivalence
    (`eq:multiclass_adversarial_attack`) to maximizing the sum of relative exponentials,
    convexity `ConvexOn ℝ Set.univ` of each local multiclass objective, polytope-wise `inf'`
    decomposition over `Optimization.hierarchicalTraverse`
    (`sInf_softmax_eq_inf'_hierarchicalTraverse`), and compact convex global attainment
    (`exists_isMinOn_softmax_hierarchicalTraverse`).
- **Local monotonicity verification (§5.3, `main.tex:552–558`)**:
  - Coordinate monotonicity `IsCoordMonotoneOn` and logistic equivalence
    `isCoordMonotoneOn_sigmoid_iff`.
  - Exact segment-slope characterization `isCoordMonotoneOn_iff_segment_slopes`, sufficiency of
    uniform polytope-wise weight signs `isCoordMonotoneOn_of_hierarchicalTraverse`, and refutation
    by interior-segment sign violation.
  - Source Erratum 3 witness `exists_monotone_with_disagreeing_boundary_polytope` exhibiting a
    monotone ReLU network on `[0, 1]^2` whose boundary-touching polytope in
    `Optimization.hierarchicalTraverse` has opposite local slope sign.

## Source correspondence

- `main.tex` (`arXiv:2111.08922v2`):
  - §5.1 (``, lines 473–506): `scalarNet`, `localAffineScalar`,
    `sSup_abs_scalarNet_sub_eq_max`, `sSup_scalarNet_eq_sup'_hierarchicalTraverse`,
    `sInf_scalarNet_eq_inf'_hierarchicalTraverse`,
    `exists_isMaxOn_and_isMinOn_hierarchicalTraverse`, `isMaxOn_sigmoid_scalarNet_iff`,
    `isMinOn_sigmoid_scalarNet_iff`,
    `softmax_univ_eq_inv_one_add_sum_exp_sub`, `isMinOn_softmax_iff_isMaxOn_sum_exp`,
    `isMinOn_softmax_localPolytope_iff`, `convexOn_local_multiclass_attack`,
    `sInf_softmax_eq_inf'_hierarchicalTraverse`, `exists_isMinOn_softmax_hierarchicalTraverse`.
  - §5.3 (``, lines 552–558): `IsCoordMonotoneOn`,
    `isCoordMonotoneOn_sigmoid_iff`, `not_isCoordMonotoneOn_of_polytope_segment_disagree`,
    `isCoordMonotoneOn_iff_segment_slopes`, `isCoordMonotoneOn_of_hierarchicalTraverse`,
    `exists_monotone_with_disagreeing_boundary_polytope`.

## Formalization Notes

- **Erratum 3 (`main.tex:555`)**: Disagreement of a traversed local polytope's coordinate weight
  sign does not refute monotonicity when `B ∩ R_c` contains no non-degenerate segment parallel to
  coordinate `j` (e.g. touches `B` at a single boundary vertex). Formalized in
  `exists_monotone_with_disagreeing_boundary_polytope` and sharpened to an exact characterization
  in `isCoordMonotoneOn_iff_segment_slopes`.
-/

open Matrix Set PaperLib

namespace Papers.arxiv_2111_08922

public section

/-! ### Section 5.1: Local Adversarial Attacks -/

/-- Scalar output `f(x) ∈ ℝ` of an `L`-hidden-layer ReLU MLP with output width `1`. -/
noncomputable def scalarNet {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (h1 : d (Fin.last (L + 1)) = 1)
    (x : Fin (d 0) → ℝ) : ℝ :=
  (Optimization.reluSpec d).realize θ x (⟨0, by omega⟩ : Fin (d (Fin.last (L + 1))))

lemma scalarNet_def {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (h1 : d (Fin.last (L + 1)) = 1) :
    scalarNet d θ h1 = fun x ↦
      (Optimization.reluSpec d).realize θ x (⟨0, by omega⟩ : Fin (d (Fin.last (L + 1)))) := by
  rfl

@[simp, grind =]
lemma scalarNet_apply {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (h1 : d (Fin.last (L + 1)) = 1)
    (x : Fin (d 0) → ℝ) :
    scalarNet d θ h1 x =
      (Optimization.reluSpec d).realize θ x (⟨0, by omega⟩ : Fin (d (Fin.last (L + 1)))) := by
  rfl

/-- Local affine scalar model `(ŵ^o_c)^T x + b̂^o_c` associated with activation code `c`. -/
def localAffineScalar {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (h1 : d (Fin.last (L + 1)) = 1)
    (c : Optimization.ReluCode d) (x : Fin (d 0) → ℝ) : ℝ :=
  (Optimization.localOutWeight d θ c *ᵥ x + Optimization.localOutBias d θ c) ⟨0, by omega⟩

lemma localAffineScalar_def {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (h1 : d (Fin.last (L + 1)) = 1)
    (c : Optimization.ReluCode d) :
    localAffineScalar d θ h1 c = fun x ↦
      (Optimization.localOutWeight d θ c *ᵥ x + Optimization.localOutBias d θ c)
        ⟨0, by omega⟩ := by
  rfl

@[simp, grind =]
lemma localAffineScalar_apply {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (h1 : d (Fin.last (L + 1)) = 1)
    (c : Optimization.ReluCode d) (x : Fin (d 0) → ℝ) :
    localAffineScalar d θ h1 c x =
      (Optimization.localOutWeight d θ c *ᵥ x + Optimization.localOutBias d θ c)
        ⟨0, by omega⟩ := by
  rfl

/-- Dot-product expansion of the local affine scalar model. -/
theorem localAffineScalar_eq_dotProduct {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (h1 : d (Fin.last (L + 1)) = 1)
    (c : Optimization.ReluCode d) (x : Fin (d 0) → ℝ) :
    localAffineScalar d θ h1 c x =
      dotProduct (Optimization.localOutWeight d θ c ⟨0, by omega⟩) x +
        Optimization.localOutBias d θ c ⟨0, by omega⟩ := by
  rfl

/-- Every scalar ReLU MLP is globally continuous on `Fin (d 0) → ℝ`. -/
theorem continuous_scalarNet {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (h1 : d (Fin.last (L + 1)) = 1) :
    Continuous (scalarNet d θ h1) := by
  have hcomp : Continuous (fun x : Fin (d 0) → ℝ ↦
      (Optimization.reluSpec d).realize θ x (⟨0, by omega⟩ : Fin (d (Fin.last (L + 1))))) :=
    (continuous_apply (⟨0, by omega⟩ : Fin (d (Fin.last (L + 1))))).comp
      (Optimization.continuous_realize_relu d θ)
  exact (scalarNet_def d θ h1).symm ▸ hcomp

/-- On the level-`L` local polytope indexed by `c`, `scalarNet` coincides with
`localAffineScalar`. -/
theorem scalarNet_eq_localAffineScalar_of_mem {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (h1 : d (Fin.last (L + 1)) = 1)
    (c : Optimization.ReluCode d) {x : Fin (d 0) → ℝ}
    (hx : x ∈ Optimization.localPolytope d θ L le_rfl c) :
    scalarNet d θ h1 x = localAffineScalar d θ h1 c x := by
  have heq := congrFun (multilayer_local_linear_model d θ c hx)
    (⟨0, by omega⟩ : Fin (d (Fin.last (L + 1))))
  exact (scalarNet_apply d θ h1 x).trans (heq.trans (localAffineScalar_apply d θ h1 c x).symm)

/-- Exact range-based reformulation of the continuous-response local adversarial attack supremum
over any nonempty region `B` on which `scalarNet` is bounded below and above. -/
theorem sSup_abs_scalarNet_sub_eq_max {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (h1 : d (Fin.last (L + 1)) = 1)
    {B : Set (Fin (d 0) → ℝ)} (hBne : B.Nonempty)
    (hbddBelow : BddBelow (scalarNet d θ h1 '' B))
    (hbddAbove : BddAbove (scalarNet d θ h1 '' B)) (x₀ : Fin (d 0) → ℝ) :
    sSup ((fun x ↦ |scalarNet d θ h1 x - scalarNet d θ h1 x₀|) '' B) =
      max (sSup (scalarNet d θ h1 '' B) - scalarNet d θ h1 x₀)
        (scalarNet d θ h1 x₀ - sInf (scalarNet d θ h1 '' B)) := by
  let f := scalarNet d θ h1
  let y₀ := f x₀
  let M := max (sSup (f '' B) - y₀) (y₀ - sInf (f '' B))
  have hpoint : ∀ x ∈ B, |f x - y₀| ≤ M := fun x hx ↦ by
    rw [abs_le]
    exact ⟨by linarith [csInf_le hbddBelow (mem_image_of_mem f hx),
        le_max_right (sSup (f '' B) - y₀) (y₀ - sInf (f '' B))],
      by linarith [le_csSup hbddAbove (mem_image_of_mem f hx),
        le_max_left (sSup (f '' B) - y₀) (y₀ - sInf (f '' B))]⟩
  have hAbsBdd : BddAbove ((fun x ↦ |f x - y₀|) '' B) :=
    ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact hpoint x hx⟩
  refine le_antisymm (csSup_le (hBne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hpoint x hx))
    (max_le ?_ ?_)
  · have hSup : sSup (f '' B) ≤ sSup ((fun x ↦ |f x - y₀|) '' B) + y₀ := by
      refine csSup_le (hBne.image f) ?_
      rintro _ ⟨x, hx, rfl⟩
      linarith [le_abs_self (f x - y₀), le_csSup hAbsBdd (mem_image_of_mem _ hx)]
    linarith
  · have hInf : y₀ - sSup ((fun x ↦ |f x - y₀|) '' B) ≤ sInf (f '' B) := by
      refine le_csInf (hBne.image f) ?_
      rintro _ ⟨x, hx, rfl⟩
      linarith [neg_le_abs (f x - y₀), le_csSup hAbsBdd (mem_image_of_mem _ hx)]
    linarith

/-- Nonemptiness of `Optimization.hierarchicalTraverse` on any convex set containing `x₀`. -/
theorem hierarchicalTraverse_nonempty {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) {B : Set (Fin (d 0) → ℝ)}
    (hB : Convex ℝ B) {x₀ : Fin (d 0) → ℝ} (hx₀ : x₀ ∈ B) :
    (Optimization.hierarchicalTraverse d θ B x₀).Nonempty := by
  obtain ⟨c, hc, _⟩ := Optimization.exists_mem_hierarchicalTraverse_mem d θ hB hx₀ hx₀
  exact ⟨c, hc⟩

/-- Exact polytope-wise decomposition of the global supremum of `scalarNet` on a convex region `B`
into local linear suprema over `Optimization.hierarchicalTraverse`. -/
theorem sSup_scalarNet_eq_sup'_hierarchicalTraverse {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (h1 : d (Fin.last (L + 1)) = 1)
    {B : Set (Fin (d 0) → ℝ)} (hB : Convex ℝ B) {x₀ : Fin (d 0) → ℝ} (hx₀ : x₀ ∈ B)
    (hbddAbove : BddAbove (scalarNet d θ h1 '' B)) :
    sSup (scalarNet d θ h1 '' B) =
      (Optimization.hierarchicalTraverse d θ B x₀).sup'
        (hierarchicalTraverse_nonempty d θ hB hx₀)
        (fun c ↦ sSup (localAffineScalar d θ h1 c ''
          (B ∩ Optimization.localPolytope d θ L le_rfl c))) := by
  have himg : ∀ c, localAffineScalar d θ h1 c ''
      (B ∩ Optimization.localPolytope d θ L le_rfl c) =
      scalarNet d θ h1 '' (B ∩ Optimization.localPolytope d θ L le_rfl c) :=
    fun c ↦ image_congr fun _ hx ↦ (scalarNet_eq_localAffineScalar_of_mem d θ h1 c hx.2).symm
  apply le_antisymm
  · refine csSup_le ⟨scalarNet d θ h1 x₀, mem_image_of_mem _ hx₀⟩ ?_
    rintro _ ⟨x, hxB, rfl⟩
    obtain ⟨c, hcS, hxP⟩ := Optimization.exists_mem_hierarchicalTraverse_mem d θ hB hx₀ hxB
    have hlocBdd : BddAbove (localAffineScalar d θ h1 c ''
        (B ∩ Optimization.localPolytope d θ L le_rfl c)) := by
      rw [himg c]; exact hbddAbove.mono (image_mono inter_subset_left)
    have hx_le : scalarNet d θ h1 x ≤ sSup (localAffineScalar d θ h1 c ''
        (B ∩ Optimization.localPolytope d θ L le_rfl c)) := by
      rw [scalarNet_eq_localAffineScalar_of_mem d θ h1 c hxP]
      exact le_csSup hlocBdd (mem_image_of_mem _ ⟨hxB, hxP⟩)
    exact hx_le.trans (Finset.le_sup' (f := fun c ↦ sSup (localAffineScalar d θ h1 c ''
      (B ∩ Optimization.localPolytope d θ L le_rfl c))) hcS)
  · refine Finset.sup'_le _ _ fun c hcS ↦ ?_
    refine csSup_le (((Optimization.mem_hierarchicalTraverse_iff d θ hB hx₀).mp hcS).image _) ?_
    rintro _ ⟨x, ⟨hxB, hxP⟩, rfl⟩
    rw [← scalarNet_eq_localAffineScalar_of_mem d θ h1 c hxP]
    exact le_csSup hbddAbove (mem_image_of_mem _ hxB)

/-- Exact polytope-wise decomposition of the global infimum of `scalarNet` on a convex region `B`
into local linear infima over `Optimization.hierarchicalTraverse`. -/
theorem sInf_scalarNet_eq_inf'_hierarchicalTraverse {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (h1 : d (Fin.last (L + 1)) = 1)
    {B : Set (Fin (d 0) → ℝ)} (hB : Convex ℝ B) {x₀ : Fin (d 0) → ℝ} (hx₀ : x₀ ∈ B)
    (hbddBelow : BddBelow (scalarNet d θ h1 '' B)) :
    sInf (scalarNet d θ h1 '' B) =
      (Optimization.hierarchicalTraverse d θ B x₀).inf'
        (hierarchicalTraverse_nonempty d θ hB hx₀)
        (fun c ↦ sInf (localAffineScalar d θ h1 c ''
          (B ∩ Optimization.localPolytope d θ L le_rfl c))) := by
  have himg : ∀ c, localAffineScalar d θ h1 c ''
      (B ∩ Optimization.localPolytope d θ L le_rfl c) =
      scalarNet d θ h1 '' (B ∩ Optimization.localPolytope d θ L le_rfl c) :=
    fun c ↦ image_congr fun _ hx ↦ (scalarNet_eq_localAffineScalar_of_mem d θ h1 c hx.2).symm
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun c hcS ↦ ?_
    refine le_csInf (((Optimization.mem_hierarchicalTraverse_iff d θ hB hx₀).mp hcS).image _) ?_
    rintro _ ⟨x, ⟨hxB, hxP⟩, rfl⟩
    rw [← scalarNet_eq_localAffineScalar_of_mem d θ h1 c hxP]
    exact csInf_le hbddBelow (mem_image_of_mem _ hxB)
  · refine le_csInf ⟨scalarNet d θ h1 x₀, mem_image_of_mem _ hx₀⟩ ?_
    rintro _ ⟨x, hxB, rfl⟩
    obtain ⟨c, hcS, hxP⟩ := Optimization.exists_mem_hierarchicalTraverse_mem d θ hB hx₀ hxB
    have hlocBdd : BddBelow (localAffineScalar d θ h1 c ''
        (B ∩ Optimization.localPolytope d θ L le_rfl c)) := by
      rw [himg c]; exact hbddBelow.mono (image_mono inter_subset_left)
    have hle_x : sInf (localAffineScalar d θ h1 c ''
        (B ∩ Optimization.localPolytope d θ L le_rfl c)) ≤ scalarNet d θ h1 x := by
      rw [scalarNet_eq_localAffineScalar_of_mem d θ h1 c hxP]
      exact csInf_le hlocBdd (mem_image_of_mem _ ⟨hxB, hxP⟩)
    exact (Finset.inf'_le (f := fun c ↦ sInf (localAffineScalar d θ h1 c ''
      (B ∩ Optimization.localPolytope d θ L le_rfl c))) hcS).trans hle_x

/-- Compact convex attainment: on a compact convex region `B` containing `x₀`, `scalarNet` attains
both its global maximum and its global minimum inside `B ∩ localPolytope` for traversed codes in
`Optimization.hierarchicalTraverse`. -/
theorem exists_isMaxOn_and_isMinOn_hierarchicalTraverse {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (h1 : d (Fin.last (L + 1)) = 1)
    {B : Set (Fin (d 0) → ℝ)} (hBcomp : IsCompact B) (hBconv : Convex ℝ B)
    {x₀ : Fin (d 0) → ℝ} (hx₀ : x₀ ∈ B) :
    (∃ c ∈ Optimization.hierarchicalTraverse d θ B x₀,
      ∃ xMax ∈ B ∩ Optimization.localPolytope d θ L le_rfl c,
        IsMaxOn (scalarNet d θ h1) B xMax ∧
        IsMaxOn (localAffineScalar d θ h1 c)
          (B ∩ Optimization.localPolytope d θ L le_rfl c) xMax) ∧
    (∃ c ∈ Optimization.hierarchicalTraverse d θ B x₀,
      ∃ xMin ∈ B ∩ Optimization.localPolytope d θ L le_rfl c,
        IsMinOn (scalarNet d θ h1) B xMin ∧
        IsMinOn (localAffineScalar d θ h1 c)
          (B ∩ Optimization.localPolytope d θ L le_rfl c) xMin) := by
  have hcont : ContinuousOn (scalarNet d θ h1) B := (continuous_scalarNet d θ h1).continuousOn
  obtain ⟨xMax, hxMaxB, hMax⟩ := hBcomp.exists_isMaxOn ⟨x₀, hx₀⟩ hcont
  obtain ⟨cMax, hcMax, hxMaxP⟩ :=
    Optimization.exists_mem_hierarchicalTraverse_mem d θ hBconv hx₀ hxMaxB
  obtain ⟨xMin, hxMinB, hMin⟩ := hBcomp.exists_isMinOn ⟨x₀, hx₀⟩ hcont
  obtain ⟨cMin, hcMin, hxMinP⟩ :=
    Optimization.exists_mem_hierarchicalTraverse_mem d θ hBconv hx₀ hxMinB
  refine ⟨⟨cMax, hcMax, xMax, ⟨hxMaxB, hxMaxP⟩, hMax, ?_⟩,
    ⟨cMin, hcMin, xMin, ⟨hxMinB, hxMinP⟩, hMin, ?_⟩⟩
  · rw [isMaxOn_iff] at hMax ⊢
    intro y ⟨hyB, hyP⟩
    rw [← scalarNet_eq_localAffineScalar_of_mem d θ h1 cMax hyP,
      ← scalarNet_eq_localAffineScalar_of_mem d θ h1 cMax hxMaxP]
    exact hMax y hyB
  · rw [isMinOn_iff] at hMin ⊢
    intro y ⟨hyB, hyP⟩
    rw [← scalarNet_eq_localAffineScalar_of_mem d θ h1 cMin hyP,
      ← scalarNet_eq_localAffineScalar_of_mem d θ h1 cMin hxMinP]
    exact hMin y hyB

/-- Binary logistic adversarial maximizer equivalence (`y = 0`): maximizing `Real.sigmoid ∘ f` on
`B` is equivalent to maximizing the pre-sigmoid scalar output `f`. -/
theorem isMaxOn_sigmoid_scalarNet_iff {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (h1 : d (Fin.last (L + 1)) = 1)
    (B : Set (Fin (d 0) → ℝ)) (xStar : Fin (d 0) → ℝ) :
    IsMaxOn (fun x ↦ Real.sigmoid (scalarNet d θ h1 x)) B xStar ↔
      IsMaxOn (scalarNet d θ h1) B xStar := by
  simp only [isMaxOn_iff, Real.sigmoid_le_iff]

/-- Binary logistic adversarial minimizer equivalence (`y = 1`): minimizing `Real.sigmoid ∘ f` on
`B` is equivalent to minimizing the pre-sigmoid scalar output `f`. -/
theorem isMinOn_sigmoid_scalarNet_iff {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (h1 : d (Fin.last (L + 1)) = 1)
    (B : Set (Fin (d 0) → ℝ)) (xStar : Fin (d 0) → ℝ) :
    IsMinOn (fun x ↦ Real.sigmoid (scalarNet d θ h1 x)) B xStar ↔
      IsMinOn (scalarNet d θ h1) B xStar := by
  simp only [isMinOn_iff, Real.sigmoid_le_iff]

/-- Reciprocal sum-of-exponentials representation of `Finset.softmax Finset.univ o q`. -/
theorem softmax_univ_eq_inv_one_add_sum_exp_sub {Q : ℕ} (o : Fin Q → ℝ) (q : Fin Q) :
    Finset.softmax Finset.univ o q =
      (1 + ∑ i ∈ Finset.univ.erase q, Real.exp (o i - o q))⁻¹ := by
  rw [Finset.softmax_apply]
  have hsplit : (∑ j : Fin Q, Real.exp (o j)) =
      Real.exp (o q) + ∑ i ∈ Finset.univ.erase q, Real.exp (o i) :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ Real.exp (o j)) (Finset.mem_univ q)).symm
  have hfactor : (∑ i ∈ Finset.univ.erase q, Real.exp (o i)) =
      Real.exp (o q) * ∑ i ∈ Finset.univ.erase q, Real.exp (o i - o q) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.exp_add, add_sub_cancel]
  rw [hsplit, hfactor]
  have hexp : Real.exp (o q) ≠ 0 := Real.exp_ne_zero (o q)
  have hden : Real.exp (o q) + Real.exp (o q) * ∑ i ∈ Finset.univ.erase q, Real.exp (o i - o q) =
      Real.exp (o q) * (1 + ∑ i ∈ Finset.univ.erase q, Real.exp (o i - o q)) := by ring
  rw [hden, div_mul_eq_div_div, div_self hexp, one_div]

private lemma isMinOn_softmax_vec_iff {α : Type*} {Q : ℕ} (o : α → Fin Q → ℝ) (B : Set α)
    (q : Fin Q) (xStar : α) :
    IsMinOn (fun x ↦ Finset.softmax Finset.univ (o x) q) B xStar ↔
      IsMaxOn (fun x ↦ ∑ i ∈ Finset.univ.erase q, Real.exp (o x i - o x q)) B xStar := by
  rw [isMinOn_iff, isMaxOn_iff]
  refine forall₂_congr fun x _ ↦ ?_
  rw [softmax_univ_eq_inv_one_add_sum_exp_sub, softmax_univ_eq_inv_one_add_sum_exp_sub]
  have hnn1 : 0 ≤ ∑ i ∈ Finset.univ.erase q, Real.exp (o xStar i - o xStar q) :=
    Finset.sum_nonneg fun i _ ↦ Real.exp_nonneg (o xStar i - o xStar q)
  have hnn2 : 0 ≤ ∑ i ∈ Finset.univ.erase q, Real.exp (o x i - o x q) :=
    Finset.sum_nonneg fun i _ ↦ Real.exp_nonneg (o x i - o x q)
  rw [inv_le_inv₀ (by linarith) (by linarith)]
  exact add_le_add_iff_left 1

/-- Categorical softmax adversarial attack equivalence: minimizing the predicted probability of
true class `q` on `B` is equivalent to maximizing `∑_{i ≠ q} exp(o_i(x) - o_q(x))` on `B`. -/
theorem isMinOn_softmax_iff_isMaxOn_sum_exp {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (B : Set (Fin (d 0) → ℝ))
    (q : Fin (d (Fin.last (L + 1)))) (xStar : Fin (d 0) → ℝ) :
    IsMinOn (fun x ↦ Finset.softmax (Finset.univ : Finset (Fin (d (Fin.last (L + 1)))))
        ((Optimization.reluSpec d).realize θ x : Fin (d (Fin.last (L + 1))) → ℝ) q) B xStar ↔
      IsMaxOn (fun x ↦ ∑ i ∈ (Finset.univ : Finset (Fin (d (Fin.last (L + 1))))).erase q,
        Real.exp (((Optimization.reluSpec d).realize θ x : Fin (d (Fin.last (L + 1))) → ℝ) i -
          ((Optimization.reluSpec d).realize θ x : Fin (d (Fin.last (L + 1))) → ℝ) q)) B xStar :=
  isMinOn_softmax_vec_iff (fun x i ↦ (Optimization.reluSpec d).realize θ x i) B q xStar

/-- Within `B ∩ localPolytope d θ L le_rfl c`, minimizing the softmax probability of class `q` is
equivalent to maximizing the local exponential sum objective. -/
theorem isMinOn_softmax_localPolytope_iff {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (B : Set (Fin (d 0) → ℝ))
    (c : Optimization.ReluCode d) (q : Fin (d (Fin.last (L + 1)))) (xStar : Fin (d 0) → ℝ)
    (hxStar : xStar ∈ Optimization.localPolytope d θ L le_rfl c) :
    IsMinOn (fun x ↦ Finset.softmax (Finset.univ : Finset (Fin (d (Fin.last (L + 1)))))
        ((Optimization.reluSpec d).realize θ x : Fin (d (Fin.last (L + 1))) → ℝ) q)
        (B ∩ Optimization.localPolytope d θ L le_rfl c) xStar ↔
      IsMaxOn (fun x ↦ ∑ i ∈ (Finset.univ : Finset (Fin (d (Fin.last (L + 1))))).erase q,
        Real.exp (dotProduct (Optimization.localOutWeight d θ c i -
            Optimization.localOutWeight d θ c q) x +
          (Optimization.localOutBias d θ c i - Optimization.localOutBias d θ c q)))
        (B ∩ Optimization.localPolytope d θ L le_rfl c) xStar := by
  have hbase := isMinOn_softmax_iff_isMaxOn_sum_exp d θ
    (B ∩ Optimization.localPolytope d θ L le_rfl c) q xStar
  have hlin : ∀ z ∈ Optimization.localPolytope d θ L le_rfl c, ∀ i : Fin (d (Fin.last (L + 1))),
      ((Optimization.reluSpec d).realize θ z : Fin (d (Fin.last (L + 1))) → ℝ) i -
        ((Optimization.reluSpec d).realize θ z : Fin (d (Fin.last (L + 1))) → ℝ) q =
        dotProduct (Optimization.localOutWeight d θ c i -
            Optimization.localOutWeight d θ c q) z +
          (Optimization.localOutBias d θ c i - Optimization.localOutBias d θ c q) := by
    intro z hz i
    have hz_eq := multilayer_local_linear_model d θ c hz
    have hi : (Optimization.localOutWeight d θ c *ᵥ z + Optimization.localOutBias d θ c) i =
        dotProduct (Optimization.localOutWeight d θ c i) z +
          Optimization.localOutBias d θ c i := rfl
    have hq : (Optimization.localOutWeight d θ c *ᵥ z + Optimization.localOutBias d θ c) q =
        dotProduct (Optimization.localOutWeight d θ c q) z +
          Optimization.localOutBias d θ c q := rfl
    have hsub : ((Optimization.reluSpec d).realize θ z : Fin (d (Fin.last (L + 1))) → ℝ) i -
        ((Optimization.reluSpec d).realize θ z : Fin (d (Fin.last (L + 1))) → ℝ) q =
        (dotProduct (Optimization.localOutWeight d θ c i) z +
          Optimization.localOutBias d θ c i) -
        (dotProduct (Optimization.localOutWeight d θ c q) z +
          Optimization.localOutBias d θ c q) := by
      exact congrArg₂ Sub.sub ((congrFun hz_eq i).trans hi) ((congrFun hz_eq q).trans hq)
    rw [sub_dotProduct]
    linarith
  have hsum : ∀ z ∈ Optimization.localPolytope d θ L le_rfl c,
      (∑ i ∈ (Finset.univ : Finset (Fin (d (Fin.last (L + 1))))).erase q,
        Real.exp (((Optimization.reluSpec d).realize θ z : Fin (d (Fin.last (L + 1))) → ℝ) i -
          ((Optimization.reluSpec d).realize θ z : Fin (d (Fin.last (L + 1))) → ℝ) q)) =
      ∑ i ∈ (Finset.univ : Finset (Fin (d (Fin.last (L + 1))))).erase q,
        Real.exp (dotProduct (Optimization.localOutWeight d θ c i -
            Optimization.localOutWeight d θ c q) z +
          (Optimization.localOutBias d θ c i - Optimization.localOutBias d θ c q)) :=
    fun z hz ↦ Finset.sum_congr rfl fun i _ ↦ congrArg Real.exp (hlin z hz i)
  refine hbase.trans ⟨fun h ↦ isMaxOn_iff.mpr fun x hx ↦ ?_,
    fun h ↦ isMaxOn_iff.mpr fun x hx ↦ ?_⟩
  · linarith [isMaxOn_iff.mp h x hx, hsum x hx.2, hsum xStar hxStar]
  · linarith [isMaxOn_iff.mp h x hx, hsum x hx.2, hsum xStar hxStar]

private def dotLinearMap {P : ℕ} (v : Fin P → ℝ) : (Fin P → ℝ) →ₗ[ℝ] ℝ where
  toFun x := dotProduct v x
  map_add' x y := dotProduct_add v x y
  map_smul' r x := by simp [dotProduct_smul]

private lemma convexOn_univ_sum {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) (g : ι → E → ℝ) (hg : ∀ i ∈ s, ConvexOn ℝ Set.univ (g i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | @insert a t ha ih =>
    have h1 := hg a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha, Pi.add_def] using h1.add h2

/-- Convexity of the local categorical adversarial attack objective on `Fin (d 0) → ℝ`. -/
theorem convexOn_local_multiclass_attack {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (c : Optimization.ReluCode d)
    (q : Fin (d (Fin.last (L + 1)))) :
    ConvexOn ℝ Set.univ (fun x : Fin (d 0) → ℝ ↦
      ∑ i ∈ (Finset.univ : Finset (Fin (d (Fin.last (L + 1))))).erase q,
        Real.exp (dotProduct (Optimization.localOutWeight d θ c i -
            Optimization.localOutWeight d θ c q) x +
          (Optimization.localOutBias d θ c i - Optimization.localOutBias d θ c q))) := by
  refine convexOn_univ_sum _ _ fun i _ ↦ ?_
  let v := Optimization.localOutWeight d θ c i - Optimization.localOutWeight d θ c q
  let β := Optimization.localOutBias d θ c i - Optimization.localOutBias d θ c q
  have hcomp : ConvexOn ℝ Set.univ (fun x : Fin (d 0) → ℝ ↦ Real.exp (dotProduct v x)) :=
    convexOn_exp.comp_linearMap (dotLinearMap v)
  have hsmul : ConvexOn ℝ Set.univ
      (fun x : Fin (d 0) → ℝ ↦ Real.exp β • Real.exp (dotProduct v x)) :=
    hcomp.smul (Real.exp_nonneg β)
  have hEq : (fun x : Fin (d 0) → ℝ ↦ Real.exp (dotProduct v x + β)) =
      (fun x : Fin (d 0) → ℝ ↦ Real.exp β • Real.exp (dotProduct v x)) := by
    ext x; rw [Real.exp_add, smul_eq_mul, mul_comm]
  rwa [hEq]

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (g : ι → α → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have h1 := hg a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha, Pi.add_def] using h1.add h2

private lemma continuous_softmax_realize {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (q : Fin (d (Fin.last (L + 1)))) :
    Continuous (fun x : Fin (d 0) → ℝ ↦
      Finset.softmax (Finset.univ : Finset (Fin (d (Fin.last (L + 1)))))
        ((Optimization.reluSpec d).realize θ x : Fin (d (Fin.last (L + 1))) → ℝ) q) := by
  have hcoord : ∀ j : Fin (d (Fin.last (L + 1))),
      Continuous (fun x : Fin (d 0) → ℝ ↦
        ((Optimization.reluSpec d).realize θ x : Fin (d (Fin.last (L + 1))) → ℝ) j) :=
    fun j ↦ (continuous_apply j).comp (Optimization.continuous_realize_relu d θ)
  have heq : (fun x : Fin (d 0) → ℝ ↦
      Finset.softmax (Finset.univ : Finset (Fin (d (Fin.last (L + 1)))))
        ((Optimization.reluSpec d).realize θ x : Fin (d (Fin.last (L + 1))) → ℝ) q) =
      fun x ↦ Real.exp (((Optimization.reluSpec d).realize θ x) q) /
        ∑ j : Fin (d (Fin.last (L + 1))),
          Real.exp (((Optimization.reluSpec d).realize θ x) j) :=
    funext fun x ↦ Finset.softmax_apply Finset.univ
      ((Optimization.reluSpec d).realize θ x : Fin (d (Fin.last (L + 1))) → ℝ) q
  rw [heq]
  refine (Real.continuous_exp.comp (hcoord q)).div ?_ fun x ↦ ?_
  · exact continuous_sum_finset Finset.univ _ fun j _ ↦ Real.continuous_exp.comp (hcoord j)
  · exact ne_of_gt (Finset.sum_exp_pos ⟨q, Finset.mem_univ q⟩ _)

/-- Exact polytope-wise decomposition of the global infimum of class-`q` softmax probability on
a convex region `B` into local affine softmax infima over `Optimization.hierarchicalTraverse`. -/
theorem sInf_softmax_eq_inf'_hierarchicalTraverse {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) {B : Set (Fin (d 0) → ℝ)}
    (hB : Convex ℝ B) {x₀ : Fin (d 0) → ℝ} (hx₀ : x₀ ∈ B)
    (q : Fin (d (Fin.last (L + 1)))) :
    sInf ((fun x ↦ Finset.softmax (Finset.univ : Finset (Fin (d (Fin.last (L + 1)))))
        ((Optimization.reluSpec d).realize θ x : Fin (d (Fin.last (L + 1))) → ℝ) q) '' B) =
      (Optimization.hierarchicalTraverse d θ B x₀).inf'
        (hierarchicalTraverse_nonempty d θ hB hx₀)
        (fun c ↦ sInf ((fun x ↦ Finset.softmax (Finset.univ : Finset (Fin (d (Fin.last (L + 1)))))
            (Optimization.localOutWeight d θ c *ᵥ x + Optimization.localOutBias d θ c) q) ''
          (B ∩ Optimization.localPolytope d θ L le_rfl c))) := by
  let g : (Fin (d 0) → ℝ) → ℝ := fun x ↦
    Finset.softmax (Finset.univ : Finset (Fin (d (Fin.last (L + 1)))))
      ((Optimization.reluSpec d).realize θ x : Fin (d (Fin.last (L + 1))) → ℝ) q
  have hbddBelow : BddBelow (g '' B) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    let v : Fin (d (Fin.last (L + 1))) → ℝ := (Optimization.reluSpec d).realize θ x
    have hv : g x = Real.exp (v q) / ∑ j : Fin (d (Fin.last (L + 1))), Real.exp (v j) :=
      Finset.softmax_apply Finset.univ v q
    rw [hv]
    exact div_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)
  have himg : ∀ c,
      (fun x ↦ Finset.softmax (Finset.univ : Finset (Fin (d (Fin.last (L + 1)))))
        (Optimization.localOutWeight d θ c *ᵥ x + Optimization.localOutBias d θ c) q) ''
        (B ∩ Optimization.localPolytope d θ L le_rfl c) =
      g '' (B ∩ Optimization.localPolytope d θ L le_rfl c) := by
    intro c
    refine image_congr fun x hx ↦ ?_
    have hmod := multilayer_local_linear_model d θ c hx.2
    have hfun : (fun j : Fin (d (Fin.last (L + 1))) ↦
        (Optimization.reluSpec d).realize θ x j) =
        Optimization.localOutWeight d θ c *ᵥ x + Optimization.localOutBias d θ c :=
      funext fun j ↦ congrFun hmod j
    exact congrFun (congrArg (Finset.softmax Finset.univ) hfun.symm) q
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun c hcS ↦ ?_
    rw [himg c]
    refine le_csInf (((Optimization.mem_hierarchicalTraverse_iff d θ hB hx₀).mp hcS).image g) ?_
    rintro _ ⟨x, ⟨hxB, _⟩, rfl⟩
    exact csInf_le hbddBelow (mem_image_of_mem g hxB)
  · refine le_csInf ⟨g x₀, mem_image_of_mem g hx₀⟩ ?_
    rintro _ ⟨x, hxB, rfl⟩
    obtain ⟨c, hcS, hxP⟩ := Optimization.exists_mem_hierarchicalTraverse_mem d θ hB hx₀ hxB
    have hlocBdd : BddBelow (g '' (B ∩ Optimization.localPolytope d θ L le_rfl c)) :=
      hbddBelow.mono (image_mono inter_subset_left)
    have hle_x : sInf ((fun z ↦ Finset.softmax (Finset.univ : Finset (Fin (d (Fin.last (L + 1)))))
          (Optimization.localOutWeight d θ c *ᵥ z + Optimization.localOutBias d θ c) q) ''
        (B ∩ Optimization.localPolytope d θ L le_rfl c)) ≤ g x := by
      rw [himg c]
      exact csInf_le hlocBdd (mem_image_of_mem g ⟨hxB, hxP⟩)
    exact (Finset.inf'_le (f := fun c ↦
      sInf ((fun z ↦ Finset.softmax (Finset.univ : Finset (Fin (d (Fin.last (L + 1)))))
          (Optimization.localOutWeight d θ c *ᵥ z + Optimization.localOutBias d θ c) q) ''
        (B ∩ Optimization.localPolytope d θ L le_rfl c))) hcS).trans hle_x

/-- Global categorical softmax adversarial attainment over `Optimization.hierarchicalTraverse`:
on a compact convex region `B` containing `x₀`, there exists a traversed local polytope
`c ∈ Optimization.hierarchicalTraverse d θ B x₀` and `xStar ∈ B ∩ localPolytope d θ L le_rfl c`
globally minimizing the softmax probability of class `q` on `B` while maximizing the convex local
exponential-sum objective on `B ∩ localPolytope d θ L le_rfl c`. -/
theorem exists_isMinOn_softmax_hierarchicalTraverse {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) {B : Set (Fin (d 0) → ℝ)}
    (hBcomp : IsCompact B) (hBconv : Convex ℝ B) {x₀ : Fin (d 0) → ℝ} (hx₀ : x₀ ∈ B)
    (q : Fin (d (Fin.last (L + 1)))) :
    ∃ c ∈ Optimization.hierarchicalTraverse d θ B x₀,
      ∃ xStar ∈ B ∩ Optimization.localPolytope d θ L le_rfl c,
        IsMinOn (fun x ↦ Finset.softmax (Finset.univ : Finset (Fin (d (Fin.last (L + 1)))))
            ((Optimization.reluSpec d).realize θ x : Fin (d (Fin.last (L + 1))) → ℝ) q)
          B xStar ∧
        IsMaxOn (fun x ↦ ∑ i ∈ (Finset.univ : Finset (Fin (d (Fin.last (L + 1))))).erase q,
            Real.exp (dotProduct (Optimization.localOutWeight d θ c i -
                Optimization.localOutWeight d θ c q) x +
              (Optimization.localOutBias d θ c i - Optimization.localOutBias d θ c q)))
          (B ∩ Optimization.localPolytope d θ L le_rfl c) xStar := by
  obtain ⟨xStar, hxStarB, hMin⟩ :=
    hBcomp.exists_isMinOn ⟨x₀, hx₀⟩ (continuous_softmax_realize d θ q).continuousOn
  obtain ⟨c, hcS, hxStarP⟩ :=
    Optimization.exists_mem_hierarchicalTraverse_mem d θ hBconv hx₀ hxStarB
  refine ⟨c, hcS, xStar, ⟨hxStarB, hxStarP⟩, hMin, ?_⟩
  exact (isMinOn_softmax_localPolytope_iff d θ B c q xStar hxStarP).mp
    (isMinOn_iff.mpr fun y hy ↦ isMinOn_iff.mp hMin y hy.1)

/-! ### Section 5.3: Local Monotonicity Verification & Source Erratum 3 -/

/-- Directional coordinate monotonicity of `f : (Fin P → ℝ) → ℝ` on region `B` with respect to
feature `j : Fin P` (`dir = true` for nondecreasing, `dir = false` for nonincreasing). -/
def IsCoordMonotoneOn {P : ℕ} (f : (Fin P → ℝ) → ℝ) (B : Set (Fin P → ℝ))
    (j : Fin P) (dir : Bool) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, (∀ k, k ≠ j → x k = y k) → x j ≤ y j →
    (dir = true → f x ≤ f y) ∧ (dir = false → f y ≤ f x)

lemma isCoordMonotoneOn_def {P : ℕ} (f : (Fin P → ℝ) → ℝ) (B : Set (Fin P → ℝ))
    (j : Fin P) (dir : Bool) :
    IsCoordMonotoneOn f B j dir =
      (∀ x ∈ B, ∀ y ∈ B, (∀ k, k ≠ j → x k = y k) → x j ≤ y j →
        (dir = true → f x ≤ f y) ∧ (dir = false → f y ≤ f x)) := by
  rfl

@[simp, grind =]
theorem isCoordMonotoneOn_iff {P : ℕ} (f : (Fin P → ℝ) → ℝ) (B : Set (Fin P → ℝ))
    (j : Fin P) (dir : Bool) :
    IsCoordMonotoneOn f B j dir ↔
      ∀ x ∈ B, ∀ y ∈ B, (∀ k, k ≠ j → x k = y k) → x j ≤ y j →
        (dir = true → f x ≤ f y) ∧ (dir = false → f y ≤ f x) := by
  rfl

/-- Logistic monotonicity equivalence: post-composing with `Real.sigmoid` preserves coordinate
monotonicity in both directions. -/
theorem isCoordMonotoneOn_sigmoid_iff {P : ℕ} (f : (Fin P → ℝ) → ℝ) (B : Set (Fin P → ℝ))
    (j : Fin P) (dir : Bool) :
    IsCoordMonotoneOn (fun x ↦ Real.sigmoid (f x)) B j dir ↔
      IsCoordMonotoneOn f B j dir := by
  simp only [isCoordMonotoneOn_iff, Real.sigmoid_le_iff]

private lemma isClosed_biUnion_finset {α β : Type*} [TopologicalSpace β] (S : Finset α)
    (C : α → Set β) (hC : ∀ i ∈ S, IsClosed (C i)) :
    IsClosed (⋃ i ∈ S, C i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i₀ s hi₀ ih =>
    simpa [Finset.set_biUnion_insert] using
      (hC i₀ (Finset.mem_insert_self i₀ s)).union
        (ih fun i hi ↦ hC i (Finset.mem_insert_of_mem hi))

private lemma mono_on_Icc_of_finite_closed_cover {α : Type*} (g : ℝ → ℝ) (b : ℝ) :
    ∀ (n : ℕ) (S : Finset α), S.card = n →
      ∀ (C : α → Set ℝ), (∀ i ∈ S, IsClosed (C i)) →
      ∀ a ≤ b, Set.Icc a b ⊆ (⋃ i ∈ S, C i) →
      (∀ i ∈ S, ∀ s ∈ Set.Icc a b ∩ C i, ∀ t ∈ Set.Icc a b ∩ C i, s ≤ t → g s ≤ g t) →
      g a ≤ g b := by
  classical
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro S hcard C hClosed a hab hcov hmono
    have ha_mem : a ∈ ⋃ i ∈ S, C i := hcov (left_mem_Icc.mpr hab)
    simp only [mem_iUnion, exists_prop] at ha_mem
    rcases ha_mem with ⟨i₀, hi₀, ha_i₀⟩
    let K := Set.Icc a b ∩ C i₀
    obtain ⟨m, hmK, hmMax⟩ := (isCompact_Icc.inter_right (hClosed i₀ hi₀)).exists_isMaxOn
      ⟨a, left_mem_Icc.mpr hab, ha_i₀⟩ continuousOn_id
    rw [isMaxOn_iff] at hmMax
    have ham : g a ≤ g m := hmono i₀ hi₀ a ⟨left_mem_Icc.mpr hab, ha_i₀⟩ m hmK hmK.1.1
    rcases eq_or_lt_of_le hmK.1.2 with rfl | hmb
    · exact ham
    · let S' := S.erase i₀
      have hcard' : S'.card < n := hcard ▸ Finset.card_erase_lt_of_mem hi₀
      have hIoc : Set.Ioc m b ⊆ ⋃ i ∈ S', C i := by
        intro t ht
        have ht_ab : t ∈ Set.Icc a b := ⟨hmK.1.1.trans ht.1.le, ht.2⟩
        have ht_cov := hcov ht_ab
        simp only [mem_iUnion, exists_prop] at ht_cov ⊢
        rcases ht_cov with ⟨i, hiS, hti⟩
        refine ⟨i, Finset.mem_erase.mpr ⟨?_, hiS⟩, hti⟩
        rintro rfl
        have htm : t ≤ m := hmMax t ⟨ht_ab, hti⟩
        linarith [ht.1]
      have hU_closed : IsClosed (⋃ i ∈ S', C i) :=
        isClosed_biUnion_finset S' C fun i hi ↦ hClosed i (Finset.mem_of_mem_erase hi)
      have hm_mem_U : m ∈ ⋃ i ∈ S', C i := by
        rw [← hU_closed.closure_eq, Metric.mem_closure_iff]
        intro ε hε
        let t := min b (m + ε / 2)
        have hmt : m < t := lt_min hmb (by linarith)
        refine ⟨t, hIoc ⟨hmt, min_le_left b (m + ε / 2)⟩, ?_⟩
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hmt)]
        linarith [min_le_right b (m + ε / 2)]
      have hcov' : Set.Icc m b ⊆ ⋃ i ∈ S', C i := fun t ht ↦
        (eq_or_lt_of_le ht.1).elim (fun h ↦ h ▸ hm_mem_U) (fun hmt ↦ hIoc ⟨hmt, ht.2⟩)
      exact ham.trans (ih S'.card hcard' S' rfl C
        (fun i hi ↦ hClosed i (Finset.mem_of_mem_erase hi)) m hmb.le hcov'
        (fun i hi s hs t ht hst ↦ hmono i (Finset.mem_of_mem_erase hi)
          s ⟨⟨hmK.1.1.trans hs.1.1, hs.1.2⟩, hs.2⟩
          t ⟨⟨hmK.1.1.trans ht.1.1, ht.1.2⟩, ht.2⟩ hst))

private lemma localAffineScalar_sub_of_coord_eq {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (h1 : d (Fin.last (L + 1)) = 1)
    (c : Optimization.ReluCode d) (j : Fin (d 0)) {x y : Fin (d 0) → ℝ}
    (hk : ∀ k, k ≠ j → x k = y k) :
    localAffineScalar d θ h1 c y - localAffineScalar d θ h1 c x =
      Optimization.localOutWeight d θ c ⟨0, by omega⟩ j * (y j - x j) := by
  rw [localAffineScalar_eq_dotProduct, localAffineScalar_eq_dotProduct]
  have hsum : dotProduct (Optimization.localOutWeight d θ c ⟨0, by omega⟩) y -
      dotProduct (Optimization.localOutWeight d θ c ⟨0, by omega⟩) x =
      ∑ k : Fin (d 0),
        Optimization.localOutWeight d θ c ⟨0, by omega⟩ k * (y k - x k) := by
    rw [← dotProduct_sub]; rfl
  have hsingle : (∑ k : Fin (d 0),
      Optimization.localOutWeight d θ c ⟨0, by omega⟩ k * (y k - x k)) =
      Optimization.localOutWeight d θ c ⟨0, by omega⟩ j * (y j - x j) := by
    refine Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (fun hj ↦ absurd (Finset.mem_univ j) hj)
    rw [← hk k hkj, sub_self, mul_zero]
  linarith

/-- Any local polytope containing a non-degenerate `j`-parallel segment inside `B` whose local
slope strictly disagrees with `dir` refutes `IsCoordMonotoneOn` on `B`. -/
theorem not_isCoordMonotoneOn_of_polytope_segment_disagree {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (h1 : d (Fin.last (L + 1)) = 1)
    {B : Set (Fin (d 0) → ℝ)} (c : Optimization.ReluCode d) (j : Fin (d 0)) (dir : Bool)
    {x y : Fin (d 0) → ℝ} (hx : x ∈ B ∩ Optimization.localPolytope d θ L le_rfl c)
    (hy : y ∈ B ∩ Optimization.localPolytope d θ L le_rfl c)
    (hk : ∀ k, k ≠ j → x k = y k) (hlt : x j < y j)
    (hdis : (dir = true ∧ Optimization.localOutWeight d θ c ⟨0, by omega⟩ j < 0) ∨
      (dir = false ∧ 0 < Optimization.localOutWeight d θ c ⟨0, by omega⟩ j)) :
    ¬ IsCoordMonotoneOn (scalarNet d θ h1) B j dir := by
  intro hmono
  have hpair := (isCoordMonotoneOn_iff _ B j dir).mp hmono x hx.1 y hy.1 hk hlt.le
  have hdiff : scalarNet d θ h1 y - scalarNet d θ h1 x =
      Optimization.localOutWeight d θ c ⟨0, by omega⟩ j * (y j - x j) := by
    rw [scalarNet_eq_localAffineScalar_of_mem d θ h1 c hx.2,
      scalarNet_eq_localAffineScalar_of_mem d θ h1 c hy.2]
    exact localAffineScalar_sub_of_coord_eq d θ h1 c j hk
  rcases hdis with ⟨rfl, hw⟩ | ⟨rfl, hw⟩
  · linarith [hpair.1 rfl, mul_neg_of_neg_of_pos hw (sub_pos.mpr hlt)]
  · linarith [hpair.2 rfl, mul_pos hw (sub_pos.mpr hlt)]

/-- Exact segment-slope characterization of local coordinate monotonicity on a convex domain `B`:
`scalarNet` is `dir`-monotone in coordinate `j` on `B` iff every traversed local polytope whose
intersection with `B` contains a non-degenerate `j`-parallel segment has `dir`-consistent local
coordinate weight. -/
theorem isCoordMonotoneOn_iff_segment_slopes {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (h1 : d (Fin.last (L + 1)) = 1)
    {B : Set (Fin (d 0) → ℝ)} (hB : Convex ℝ B) {x₀ : Fin (d 0) → ℝ} (hx₀ : x₀ ∈ B)
    (j : Fin (d 0)) (dir : Bool) :
    IsCoordMonotoneOn (scalarNet d θ h1) B j dir ↔
      ∀ c ∈ Optimization.hierarchicalTraverse d θ B x₀,
        (∃ x ∈ B ∩ Optimization.localPolytope d θ L le_rfl c,
         ∃ y ∈ B ∩ Optimization.localPolytope d θ L le_rfl c,
           (∀ k, k ≠ j → x k = y k) ∧ x j < y j) →
        (dir = true → 0 ≤ Optimization.localOutWeight d θ c ⟨0, by omega⟩ j) ∧
        (dir = false → Optimization.localOutWeight d θ c ⟨0, by omega⟩ j ≤ 0) := by
  refine ⟨fun hmono c _ hseg ↦ ?_, fun hslopes ↦ ?_⟩
  · rcases hseg with ⟨x, hx, y, hy, hk, hlt⟩
    refine ⟨fun hdir ↦ ?_, fun hdir ↦ ?_⟩ <;> by_contra hbad
    · exact not_isCoordMonotoneOn_of_polytope_segment_disagree d θ h1 c j dir hx hy hk hlt
        (Or.inl ⟨hdir, not_le.mp hbad⟩) hmono
    · exact not_isCoordMonotoneOn_of_polytope_segment_disagree d θ h1 c j dir hx hy hk hlt
        (Or.inr ⟨hdir, not_le.mp hbad⟩) hmono
  · rw [isCoordMonotoneOn_iff]
    intro x hxB y hyB hk hxy
    let γ : ℝ → Fin (d 0) → ℝ := fun t ↦ Function.update x j t
    have hγx : γ (x j) = x := Function.update_eq_self j x
    have hγy : γ (y j) = y := by
      ext k; by_cases hkj : k = j
      · subst hkj; simp [γ]
      · simp [γ, hkj, hk k hkj]
    have hγ_cont : Continuous γ := by
      refine continuous_pi fun k ↦ ?_
      by_cases hkj : k = j
      · subst hkj; simpa [γ] using continuous_id'
      · simpa [γ, hkj] using continuous_const
    have hγB : ∀ t ∈ Set.Icc (x j) (y j), γ t ∈ B := by
      intro t ht
      rcases eq_or_lt_of_le hxy with heq | hlt
      · rw [le_antisymm (ht.2.trans heq.symm.le) ht.1, hγx]; exact hxB
      · have hden : 0 < y j - x j := sub_pos.mpr hlt
        have hθ0 : 0 ≤ (t - x j) / (y j - x j) := div_nonneg (sub_nonneg.mpr ht.1) hden.le
        have hθ1 : 0 ≤ 1 - (t - x j) / (y j - x j) := by
          linarith [(div_le_one hden).mpr (by linarith [ht.2] : t - x j ≤ y j - x j)]
        have hcomb : (1 - (t - x j) / (y j - x j)) • x +
            ((t - x j) / (y j - x j)) • y = γ t := by
          ext k
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hkj : k = j
          · subst hkj
            simp only [γ, Function.update_self]
            have hne : y k - x k ≠ 0 := ne_of_gt hden
            field_simp [hne]; ring
          · simp only [γ, Function.update_of_ne hkj, ← hk k hkj]; ring
        rw [← hcomb]
        exact hB hxB hyB hθ1 hθ0 (by ring)
    let S := Optimization.hierarchicalTraverse d θ B x₀
    let C : Optimization.ReluCode d → Set ℝ :=
      fun c ↦ {t | γ t ∈ Optimization.localPolytope d θ L le_rfl c}
    have hC_closed : ∀ c ∈ S, IsClosed (C c) :=
      fun c _ ↦ (Optimization.isClosed_localPolytope d θ L le_rfl c).preimage hγ_cont
    have hcov : Set.Icc (x j) (y j) ⊆ ⋃ c ∈ S, C c := fun t ht ↦ by
      obtain ⟨c, hcS, hcP⟩ := Optimization.exists_mem_hierarchicalTraverse_mem d θ hB hx₀ (hγB t ht)
      exact mem_biUnion hcS hcP
    let sgn : ℝ := if dir then 1 else -1
    have hle := mono_on_Icc_of_finite_closed_cover (fun t ↦ sgn * scalarNet d θ h1 (γ t))
      (y j) S.card S rfl C hC_closed (x j) hxy hcov fun c hcS s hs t ht hst ↦ by
        rcases eq_or_lt_of_le hst with rfl | hslt
        · exact le_rfl
        · have hkγ : ∀ k, k ≠ j → γ s k = γ t k := fun k hkj ↦ by simp [γ, hkj]
          have hseg := hslopes c hcS ⟨γ s, ⟨hγB s hs.1, hs.2⟩, γ t, ⟨hγB t ht.1, ht.2⟩,
            hkγ, by simpa [γ] using hslt⟩
          have hdiff : scalarNet d θ h1 (γ t) - scalarNet d θ h1 (γ s) =
              Optimization.localOutWeight d θ c ⟨0, by omega⟩ j * (t - s) := by
            rw [scalarNet_eq_localAffineScalar_of_mem d θ h1 c hs.2,
              scalarNet_eq_localAffineScalar_of_mem d θ h1 c ht.2]
            simpa [γ] using localAffineScalar_sub_of_coord_eq d θ h1 c j hkγ
          cases dir
          · simp only [sgn, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
            linarith [mul_nonpos_of_nonpos_of_nonneg (hseg.2 rfl) (sub_nonneg.mpr hst)]
          · simp only [sgn, ↓reduceIte, one_mul]
            linarith [mul_nonneg (hseg.1 rfl) (sub_nonneg.mpr hst)]
    rw [hγx, hγy] at hle
    exact ⟨fun hdir ↦ by simpa [sgn, hdir] using hle,
      fun hdir ↦ by simpa [sgn, hdir] using hle⟩

/-- Sufficiency of uniform polytope-wise coordinate weight signs across
`Optimization.hierarchicalTraverse` for global coordinate monotonicity on a convex domain `B`. -/
theorem isCoordMonotoneOn_of_hierarchicalTraverse {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (h1 : d (Fin.last (L + 1)) = 1)
    {B : Set (Fin (d 0) → ℝ)} (hB : Convex ℝ B) {x₀ : Fin (d 0) → ℝ} (hx₀ : x₀ ∈ B)
    (j : Fin (d 0)) (dir : Bool)
    (hsign : ∀ c ∈ Optimization.hierarchicalTraverse d θ B x₀,
      (dir = true → 0 ≤ Optimization.localOutWeight d θ c ⟨0, by omega⟩ j) ∧
      (dir = false → Optimization.localOutWeight d θ c ⟨0, by omega⟩ j ≤ 0)) :
    IsCoordMonotoneOn (scalarNet d θ h1) B j dir := by
  rw [isCoordMonotoneOn_iff_segment_slopes d θ h1 hB hx₀ j dir]
  exact fun c hc _ ↦ hsign c hc

/-- Boundary-touching polytope slope-sign witness: on `B = [0, 1]^2` with `x₀ = ![0, 0]`, the
1-hidden-layer ReLU MLP `f(x₀, x₁) = 2 ReLU(-x₀ - x₁) + ReLU(x₀)` equals `x₀` throughout `B` and
is monotonically increasing in coordinate `0`, yet the boundary-touching polytope
`c = ![true, true]` (intersecting `B` only at `![0, 0]`) belongs to
`Optimization.hierarchicalTraverse` and has local slope `-1 < 0`. -/
theorem exists_monotone_with_disagreeing_boundary_polytope :
    let d : Fin 3 → ℕ := ![2, 2, 1]
    let B : Set (Fin (d 0) → ℝ) := Optimization.hypercubeBox ![0, 0] ![1, 1]
    ∃ (θ : (Optimization.reluSpec d).Parameters) (c : Optimization.ReluCode d),
      IsCoordMonotoneOn (scalarNet d θ (by decide)) B ⟨0, by decide⟩ true ∧
      c ∈ Optimization.hierarchicalTraverse d θ B ![0, 0] ∧
      Optimization.localOutWeight d θ c ⟨0, by decide⟩ ⟨0, by decide⟩ < 0 := by
  intro d B
  let W : Matrix (Fin 2) (Fin 2) ℝ := ![![-1, -1], ![1, 0]]
  let b : Fin 2 → ℝ := ![0, 0]
  let Wo : Matrix (Fin 1) (Fin 2) ℝ := ![![2, 1]]
  let bo : Fin 1 → ℝ := ![0]
  let θ : (Optimization.reluSpec d).Parameters := oneHiddenParams W b Wo bo
  let c : Optimization.ReluCode d := oneHiddenToReluCode (P := 2) (Q := 1) ![true, true]
  have hx0B : (![0, 0] : Fin (d 0) → ℝ) ∈ B := by
    change (![0, 0] : Fin 2 → ℝ) ∈ Optimization.hypercubeBox ![0, 0] ![1, 1]
    rw [Optimization.mem_hypercubeBox_iff]
    intro j; fin_cases j <;> norm_num
  have hvalB : ∀ x : Fin 2 → ℝ, x ∈ Optimization.hypercubeBox ![0, 0] ![1, 1] →
      scalarNet d θ (by decide) x = x 0 := by
    intro x hx
    rw [Optimization.mem_hypercubeBox_iff] at hx
    have hx0 : 0 ≤ x 0 := by simpa using (hx 0).1
    have hx1 : 0 ≤ x 1 := by simpa using (hx 1).1
    have hreal := congrFun (oneHiddenLayerNN_eq_realize W b Wo bo x).symm ⟨0, by decide⟩
    change scalarNet d θ (by decide) x = oneHiddenLayerNN W b Wo bo x 0 at hreal
    rw [hreal, oneHiddenLayerNN_apply]
    have hp0 : (W *ᵥ x + b) 0 = -x 0 - x 1 := by
      simp [W, b, mulVec, dotProduct, Fin.sum_univ_two]; ring
    have hp1 : (W *ᵥ x + b) 1 = x 0 := by
      simp [W, b, mulVec, dotProduct, Fin.sum_univ_two]
    simp only [Wo, bo, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue]
    rw [hp0, hp1, Real.relu_of_nonpos (by linarith), Real.relu_of_nonneg hx0]
    norm_num [Wo, bo]
  refine ⟨θ, c, ?_, ?_, ?_⟩
  · rw [isCoordMonotoneOn_iff]
    intro x hx y hy _ hxy
    rw [hvalB x hx, hvalB y hy]
    exact ⟨fun _ ↦ hxy, fun h ↦ Bool.noConfusion h⟩
  · have hconv : Convex ℝ B := Optimization.convex_hypercubeBox (![0, 0] : Fin 2 → ℝ) ![1, 1]
    rw [Optimization.mem_hierarchicalTraverse_iff d θ hconv hx0B]
    refine ⟨![0, 0], hx0B, ?_⟩
    have hmem : (![0, 0] : Fin 2 → ℝ) ∈ oneHiddenPolytope W b ![true, true] := by
      rw [mem_oneHiddenPolytope_iff]
      intro m; fin_cases m <;> simp [W, b, mulVec, dotProduct]
    exact oneHiddenPolytope_eq_localPolytope W b Wo bo ![true, true] ▸ hmem
  · have hw := congrFun (congrFun (oneHiddenOutWeight_eq_localOutWeight W b Wo bo ![true, true])
      ⟨0, by decide⟩) ⟨0, by decide⟩
    have hlt : oneHiddenOutWeight Wo W ![true, true] ⟨0, by decide⟩ ⟨0, by decide⟩ < 0 := by
      rw [oneHiddenOutWeight_def, Matrix.mul_apply, Fin.sum_univ_two,
        oneHiddenMaskedWeight_apply, oneHiddenMaskedWeight_apply]
      norm_num [Wo, W]
    exact hw ▸ hlt

end

end Papers.arxiv_2111_08922
