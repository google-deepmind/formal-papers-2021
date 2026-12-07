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

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2111_08922.VerificationApplications

/-!
# Counterfactual Sample Generation via Dynamic Shrinking Traversal (`arXiv:2111.08922`, §5.2)

Formalizes Section 5.2 of Xu, Vaughan, Chen, Zhang, and Sudjianto (*Traversing the Local Polytopes
of ReLU Neural Networks: A Unified Approach for Network Verification*, `arXiv:2111.08922v2`) under
standard Lean axioms on canonical `TauCeti.Neuromanifold.MLPSpec`, `Optimization`, `Finset.softmax`,
and `WithLp` (`PiLp`) carriers, together with the joint intended-domain verification witness for
Section 5:

- **Binary counterfactual local subproblem & Source Erratum 2 (`main.tex:517–526`)**:
  - `exists_binary_boundary_proj_erratum` refuting the literal constraint
    `(-1)^{ŷ₀} ((ŵ^o)^T x + b̂^o) > γ` (`eq:binary_boundary_proj`) for `ŷ₀ = 1` and `γ ≠ 0`.
  - Repaired local subproblem `repairedBinaryCounterfactualSet`, sign-power identity
    `repairedBinaryCounterfactualSet_eq_signed_sub`, strict prediction-flip equivalence
    `mem_repairedBinaryCounterfactualSet_iff_flip_of_ne`, and convexity
    `convex_repairedBinaryCounterfactualSet`.
- **Categorical counterfactual local subproblem (`main.tex:527–543`)**:
  - Local class-`q` logit dominance cone `classRegion` (`eq:multi_boundary_proj`), `Finset.softmax`
    strict-argmax invariance `mem_classRegion_iff_softmax_lt_of_mem`, and convexity
    `convex_classRegion_inter_localPolytope`.
- **Dynamic shrinking-`L_∞` traversal & global `L_p` counterfactual optimality (`eq:boundary_proj`,
  `main.tex:509–515, 525–526, 538–542`)**:
  - Coordinate-to-`L_p` bound `norm_sub_apply_le_piLp` (`1 ≤ p`) and `L_p`-ball to `L_∞`-box
    inclusion `piLp_ball_subset_linf_box`.
  - Dynamic shrinking-region BFS `dynamicBfsTraverse` (`dynamic_shrinking_bfs_covers`) and
    hierarchical lift `dynamicHierarchicalTraverse` (`dynamic_hierarchical_shrinking_covers`).
  - Global `L_p` counterfactual `IsMinOn` and `sInf` optimality theorems for both binary
    classification (`isMinOn_binaryCounterfactual_of_dynamicHierarchicalTraverse`,
    `sInf_binaryCounterfactual_eq_sInf_dynamicHierarchicalTraverse`) and categorical classification
    (`isMinOn_multiclassCounterfactual_of_dynamicHierarchicalTraverse`,
    `sInf_multiclassCounterfactual_eq_sInf_dynamicHierarchicalTraverse`), proving that solving the
    local convex subproblems across `dynamicHierarchicalTraverse` recovers the exact global `L_p`
    counterfactual optimum whenever the active search regions contain the `L_∞` box of radius `d*`.
- **Joint intended-domain witness**: `exists_joint_verification_witness` simultaneously verifying
  all Section 5 properties on a non-degenerate 2-hidden-layer ReLU MLP over `[-1, 1]^2`.

## Source correspondence

- `main.tex` (`arXiv:2111.08922v2`):
  - §5.2 (``, lines 508–543, ``,
    ``, ``):
    `exists_binary_boundary_proj_erratum`, `repairedBinaryCounterfactualSet`,
    `repairedBinaryCounterfactualSet_eq_signed_sub`,
    `mem_repairedBinaryCounterfactualSet_iff_flip_of_ne`,
    `convex_repairedBinaryCounterfactualSet`, `classRegion`,
    `mem_classRegion_iff_softmax_lt_of_mem`, `convex_classRegion_inter_localPolytope`,
    `norm_sub_apply_le_piLp`, `piLp_ball_subset_linf_box`, `dynamicBfsStep`, `dynamicBfsTraverse`,
    `dynamic_shrinking_bfs_covers`, `prefixOfReluCode`, `HierarchicalAdjIn`,
    `dynamicHierarchicalTraverse`, `dynamic_hierarchical_shrinking_covers`,
    `binaryCounterfactualSet`, `isMinOn_binaryCounterfactual_of_dynamicHierarchicalTraverse`,
    `sInf_binaryCounterfactual_eq_sInf_dynamicHierarchicalTraverse`,
    `multiclassCounterfactualSet`,
    `isMinOn_multiclassCounterfactual_of_dynamicHierarchicalTraverse`,
    `sInf_multiclassCounterfactual_eq_sInf_dynamicHierarchicalTraverse`,
    `exists_joint_verification_witness`.

## Formalization Notes

- **Erratum 2 (`main.tex:520`, `eq:binary_boundary_proj`)**: Writing
  `(-1)^{ŷ₀} ((ŵ^o)^T x + b̂^o) > γ` negates the left-hand side when `ŷ₀ = 1` without negating
  the threshold `γ`, giving `f(x) < -γ` instead of the class-flipping condition `f(x) < γ`
  (`(-1)^{ŷ₀} (f(x) - γ) > 0`). Formalized in `exists_binary_boundary_proj_erratum` and repaired
  in `repairedBinaryCounterfactualSet`.
-/

open Matrix Set PaperLib
open scoped ENNReal

namespace Papers.arxiv_2111_08922

public section

/-! ### Local Binary and Categorical Counterfactual Subproblems -/

/-- Threshold sign-flip discrepancy witness: on a 1-hidden-layer ReLU MLP realizing `f(x) = x₀`,
for original class `ŷ₀ = 1` (`f(x₀) > γ`), the literal constraint `(-1)^1 ((ŵ^o)^T x + b̂^o) > γ`
equals `f(x) < -γ` rather than `f(x) < γ`, rejecting a genuine counterfactual when `γ = 1` and
accepting a non-counterfactual point of class `1` when `γ = -1`. -/
theorem exists_binary_boundary_proj_erratum :
    let d : Fin 3 → ℕ := ![1, 2, 1]
    ∃ (θ : (Optimization.reluSpec d).Parameters) (x₀ xPos xNeg : Fin (d 0) → ℝ)
      (c : Optimization.ReluCode d),
      xPos ∈ Optimization.localPolytope d θ 1 le_rfl c ∧
      xNeg ∈ Optimization.localPolytope d θ 1 le_rfl c ∧
      (1 : ℝ) < scalarNet d θ (by decide) x₀ ∧
      scalarNet d θ (by decide) xPos < (1 : ℝ) ∧
      ¬ ((-1 : ℝ) ^ (1 : ℕ) * localAffineScalar d θ (by decide) c xPos > (1 : ℝ)) ∧
      (-1 : ℝ) < scalarNet d θ (by decide) x₀ ∧
      ((-1 : ℝ) ^ (1 : ℕ) * localAffineScalar d θ (by decide) c xNeg > (-1 : ℝ)) ∧
      (-1 : ℝ) < scalarNet d θ (by decide) xNeg := by
  intro d
  let W : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![-1]]
  let b : Fin 2 → ℝ := ![0, 0]
  let Wo : Matrix (Fin 1) (Fin 2) ℝ := ![![1, -1]]
  let bo : Fin 1 → ℝ := ![0]
  let θ : (Optimization.reluSpec d).Parameters := oneHiddenParams W b Wo bo
  let c : Optimization.ReluCode d := oneHiddenToReluCode (P := 1) (Q := 1) ![true, false]
  have hval : ∀ z : Fin 1 → ℝ, 0 ≤ z 0 →
      z ∈ Optimization.localPolytope d θ 1 le_rfl c ∧
      scalarNet d θ (by decide) z = z 0 ∧
      localAffineScalar d θ (by decide) c z = z 0 := by
    intro z hz
    have hmem1 : z ∈ oneHiddenPolytope W b ![true, false] := by
      rw [mem_oneHiddenPolytope_iff]
      intro m; fin_cases m <;> simp [W, b, mulVec, dotProduct, hz]
    have hmem : z ∈ Optimization.localPolytope d θ 1 le_rfl c := by
      rwa [← oneHiddenPolytope_eq_localPolytope W b Wo bo ![true, false]]
    have hsc : scalarNet d θ (by decide) z = z 0 := by
      let h1 : d (Fin.last 2) = 1 := by decide
      have hreal := congrFun (oneHiddenLayerNN_eq_realize W b Wo bo z).symm
        (⟨0, by omega⟩ : Fin 1)
      refine (scalarNet_apply d θ h1 z).trans (hreal.trans ?_)
      rw [oneHiddenLayerNN_apply]
      have hp0 : (W *ᵥ z + b) 0 = z 0 := by simp [W, b, mulVec, dotProduct]
      have hp1 : (W *ᵥ z + b) 1 = -z 0 := by simp [W, b, mulVec, dotProduct]
      simp only [Wo, bo, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue]
      rw [hp0, hp1, Real.relu_of_nonneg hz, Real.relu_of_nonpos (by linarith)]
      norm_num
    exact ⟨hmem, hsc,
      (scalarNet_eq_localAffineScalar_of_mem d θ (by decide) c hmem).symm.trans hsc⟩
  obtain ⟨_, hx0, _⟩ := hval ![2] (by norm_num)
  obtain ⟨hmemHalf, hscHalf, hlocHalf⟩ := hval ![1 / 2] (by norm_num)
  refine ⟨θ, ![2], ![1 / 2], ![1 / 2], c, hmemHalf, hmemHalf, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [hx0, hscHalf, hlocHalf]

/-- Repaired local binary counterfactual feasible set on `localPolytope d θ L le_rfl c`,
requiring `f_c(x) < γ` when `ŷ₀ = true` and `γ < f_c(x)` when `ŷ₀ = false`. -/
def repairedBinaryCounterfactualSet {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (h1 : d (Fin.last (L + 1)) = 1)
    (γ : ℝ) (yHat0 : Bool) (c : Optimization.ReluCode d) : Set (Fin (d 0) → ℝ) :=
  {x ∈ Optimization.localPolytope d θ L le_rfl c |
    if yHat0 then localAffineScalar d θ h1 c x < γ else γ < localAffineScalar d θ h1 c x}

lemma repairedBinaryCounterfactualSet_def {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (h1 : d (Fin.last (L + 1)) = 1)
    (γ : ℝ) (yHat0 : Bool) (c : Optimization.ReluCode d) :
    repairedBinaryCounterfactualSet d θ h1 γ yHat0 c =
      {x ∈ Optimization.localPolytope d θ L le_rfl c |
        if yHat0 then localAffineScalar d θ h1 c x < γ
        else γ < localAffineScalar d θ h1 c x} := by
  rfl

@[simp, grind =]
theorem mem_repairedBinaryCounterfactualSet_iff {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (h1 : d (Fin.last (L + 1)) = 1)
    (γ : ℝ) (yHat0 : Bool) (c : Optimization.ReluCode d) (x : Fin (d 0) → ℝ) :
    x ∈ repairedBinaryCounterfactualSet d θ h1 γ yHat0 c ↔
      x ∈ Optimization.localPolytope d θ L le_rfl c ∧
        (if yHat0 then localAffineScalar d θ h1 c x < γ
         else γ < localAffineScalar d θ h1 c x) := by
  rfl

/-- Repaired sign-power form: `x ∈ repairedBinaryCounterfactualSet` iff `x` lies in the local
polytope and `(-1)^{ŷ₀} (scalarNet(x) - γ) > 0`. -/
theorem repairedBinaryCounterfactualSet_eq_signed_sub {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (h1 : d (Fin.last (L + 1)) = 1)
    (γ : ℝ) (yHat0 : Bool) (c : Optimization.ReluCode d) :
    repairedBinaryCounterfactualSet d θ h1 γ yHat0 c =
      {x ∈ Optimization.localPolytope d θ L le_rfl c |
        0 < (-1 : ℝ) ^ (yHat0.toNat) * (scalarNet d θ h1 x - γ)} := by
  ext x
  rw [mem_repairedBinaryCounterfactualSet_iff]
  refine and_congr_right fun hx ↦ ?_
  rw [← scalarNet_eq_localAffineScalar_of_mem d θ h1 c hx]
  cases yHat0 <;> simp

/-- Every point in `repairedBinaryCounterfactualSet` flips the thresholded binary prediction
`γ < scalarNet d θ h1 x`, with exact equality off the decision boundary `scalarNet d θ h1 x ≠ γ`. -/
theorem mem_repairedBinaryCounterfactualSet_iff_flip_of_ne {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (h1 : d (Fin.last (L + 1)) = 1)
    (γ : ℝ) (yHat0 : Bool) (c : Optimization.ReluCode d) {x : Fin (d 0) → ℝ}
    (hne : scalarNet d θ h1 x ≠ γ) :
    x ∈ repairedBinaryCounterfactualSet d θ h1 γ yHat0 c ↔
      x ∈ Optimization.localPolytope d θ L le_rfl c ∧
        ((γ < scalarNet d θ h1 x) ↔ ¬ yHat0) := by
  rw [mem_repairedBinaryCounterfactualSet_iff]
  refine and_congr_right fun hx ↦ ?_
  rw [← scalarNet_eq_localAffineScalar_of_mem d θ h1 c hx]
  cases yHat0
  · simp
  · simp only [↓reduceIte, not_true_eq_false, iff_false, not_lt]
    exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle hne⟩

/-- Convexity of the repaired local binary counterfactual feasible set. -/
theorem convex_repairedBinaryCounterfactualSet {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (h1 : d (Fin.last (L + 1)) = 1)
    (γ : ℝ) (yHat0 : Bool) (c : Optimization.ReluCode d) :
    Convex ℝ (repairedBinaryCounterfactualSet d θ h1 γ yHat0 c) := by
  intro x hx y hy a b ha hb hab
  rw [mem_repairedBinaryCounterfactualSet_iff] at hx hy ⊢
  refine ⟨(Optimization.convex_localPolytope d θ L le_rfl c) hx.1 hy.1 ha hb hab, ?_⟩
  have hlin : localAffineScalar d θ h1 c (a • x + b • y) =
      a * localAffineScalar d θ h1 c x + b * localAffineScalar d θ h1 c y := by
    simp only [localAffineScalar_eq_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul]
    linear_combination Optimization.localOutBias d θ c ⟨0, by omega⟩ * hab.symm
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_smul, zero_add] at hab ⊢
    subst hab
    simpa [one_smul] using hy.2
  · cases yHat0 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx hy ⊢ <;> rw [hlin]
    · linarith [mul_lt_mul_of_pos_left hx.2 ha_pos, mul_le_mul_of_nonneg_left hy.2.le hb,
        show a * γ + b * γ = γ by linear_combination γ * hab]
    · linarith [mul_lt_mul_of_pos_left hx.2 ha_pos, mul_le_mul_of_nonneg_left hy.2.le hb,
        show a * γ + b * γ = γ by linear_combination γ * hab]

/-- Local polyhedral cone `C_q` of inputs whose local linear logit in class `q` strictly dominates
all other classes `i ≠ q`. -/
def classRegion {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (Optimization.reluSpec d).Parameters)
    (c : Optimization.ReluCode d) (q : Fin (d (Fin.last (L + 1)))) : Set (Fin (d 0) → ℝ) :=
  {x | ∀ i, i ≠ q →
    (Optimization.localOutWeight d θ c *ᵥ x + Optimization.localOutBias d θ c) i <
      (Optimization.localOutWeight d θ c *ᵥ x + Optimization.localOutBias d θ c) q}

lemma classRegion_def {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (Optimization.reluSpec d).Parameters)
    (c : Optimization.ReluCode d) (q : Fin (d (Fin.last (L + 1)))) :
    classRegion d θ c q =
      {x | ∀ i, i ≠ q →
        (Optimization.localOutWeight d θ c *ᵥ x + Optimization.localOutBias d θ c) i <
          (Optimization.localOutWeight d θ c *ᵥ x + Optimization.localOutBias d θ c) q} := by
  rfl

@[simp, grind =]
theorem mem_classRegion_iff {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (c : Optimization.ReluCode d)
    (q : Fin (d (Fin.last (L + 1)))) (x : Fin (d 0) → ℝ) :
    x ∈ classRegion d θ c q ↔
      ∀ i, i ≠ q →
        (Optimization.localOutWeight d θ c *ᵥ x + Optimization.localOutBias d θ c) i <
          (Optimization.localOutWeight d θ c *ᵥ x + Optimization.localOutBias d θ c) q := by
  rfl

/-- Softmax rank-preservation: on `localPolytope d θ L le_rfl c`, `x ∈ classRegion d θ c q` holds
iff class `q` has strictly largest `Finset.softmax` probability among all classes. -/
theorem mem_classRegion_iff_softmax_lt_of_mem {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (c : Optimization.ReluCode d)
    (q : Fin (d (Fin.last (L + 1)))) {x : Fin (d 0) → ℝ}
    (hx : x ∈ Optimization.localPolytope d θ L le_rfl c) :
    x ∈ classRegion d θ c q ↔
      ∀ i, i ≠ q →
        Finset.softmax (Finset.univ : Finset (Fin (d (Fin.last (L + 1)))))
          ((Optimization.reluSpec d).realize θ x : Fin (d (Fin.last (L + 1))) → ℝ) i <
          Finset.softmax (Finset.univ : Finset (Fin (d (Fin.last (L + 1)))))
            ((Optimization.reluSpec d).realize θ x : Fin (d (Fin.last (L + 1))) → ℝ) q := by
  let o : Fin (d (Fin.last (L + 1))) → ℝ :=
    Optimization.localOutWeight d θ c *ᵥ x + Optimization.localOutBias d θ c
  have hmod := multilayer_local_linear_model d θ c hx
  have hfun : (fun j : Fin (d (Fin.last (L + 1))) ↦ (Optimization.reluSpec d).realize θ x j) = o :=
    funext fun j ↦ congrFun hmod j
  have hden : 0 < ∑ j : Fin (d (Fin.last (L + 1))), Real.exp (o j) :=
    Finset.sum_exp_pos ⟨q, Finset.mem_univ q⟩ o
  have hsoft : ∀ j : Fin (d (Fin.last (L + 1))),
      Finset.softmax (Finset.univ : Finset (Fin (d (Fin.last (L + 1)))))
        ((Optimization.reluSpec d).realize θ x : Fin (d (Fin.last (L + 1))) → ℝ) j =
      Real.exp (o j) / ∑ r : Fin (d (Fin.last (L + 1))), Real.exp (o r) := fun j ↦
    (congrFun (congrArg (Finset.softmax Finset.univ) hfun) j).trans
      (Finset.softmax_apply Finset.univ o j)
  refine ⟨fun h i hiq ↦ ?_, fun h ↦ (mem_classRegion_iff d θ c q x).mpr fun i hiq ↦ ?_⟩
  · have hi : o i < o q := (mem_classRegion_iff d θ c q x).mp h i hiq
    have hexp : Real.exp (o i) / (∑ r, Real.exp (o r)) <
        Real.exp (o q) / (∑ r, Real.exp (o r)) :=
      (div_lt_div_iff_of_pos_right hden).mpr (Real.exp_lt_exp.mpr hi)
    exact (hsoft i).symm ▸ (hsoft q).symm ▸ hexp
  · have hi : Real.exp (o i) / (∑ r, Real.exp (o r)) <
        Real.exp (o q) / (∑ r, Real.exp (o r)) :=
      (hsoft i) ▸ (hsoft q) ▸ h i hiq
    rwa [div_lt_div_iff_of_pos_right hden, Real.exp_lt_exp] at hi

/-- Convexity of the categorical counterfactual feasible region
`classRegion d θ c q ∩ localPolytope d θ L le_rfl c`. -/
theorem convex_classRegion_inter_localPolytope {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (c : Optimization.ReluCode d)
    (q : Fin (d (Fin.last (L + 1)))) :
    Convex ℝ (classRegion d θ c q ∩ Optimization.localPolytope d θ L le_rfl c) := by
  refine Convex.inter ?_ (Optimization.convex_localPolytope d θ L le_rfl c)
  intro x hx y hy a b ha hb hab i hiq
  rw [mem_classRegion_iff] at hx hy
  have haff : ∀ r : Fin (d (Fin.last (L + 1))),
      (Optimization.localOutWeight d θ c *ᵥ (a • x + b • y) + Optimization.localOutBias d θ c) r =
        a * (Optimization.localOutWeight d θ c *ᵥ x + Optimization.localOutBias d θ c) r +
        b * (Optimization.localOutWeight d θ c *ᵥ y + Optimization.localOutBias d θ c) r := by
    intro r
    simp only [Pi.add_apply, mulVec_add, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    linear_combination Optimization.localOutBias d θ c r * hab.symm
  rw [haff i, haff q]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hy i hiq
  · linarith [mul_lt_mul_of_pos_left (hx i hiq) ha_pos,
      mul_le_mul_of_nonneg_left (hy i hiq).le hb]

/-! ### Dynamic Shrinking-Region BFS Traversal -/

/-- Coordinate perturbation bound by the `L_p` norm (`1 ≤ p`), justifying dynamic `L_∞` bounding
boxes around `x₀` when minimizing `‖x - x₀‖_p`. -/
theorem norm_sub_apply_le_piLp {P : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x x₀ : Fin P → ℝ) (j : Fin P) :
    |x j - x₀ j| ≤ ‖WithLp.toLp p x - WithLp.toLp p x₀‖ := by
  have hle := PiLp.norm_apply_le (WithLp.toLp p x - WithLp.toLp p x₀) j
  rwa [PiLp.sub_apply, PiLp.toLp_apply, PiLp.toLp_apply, Real.norm_eq_abs] at hle

/-- Inclusion of the open `L_p` ball of radius `dStar` around `x₀` inside the `L_∞` coordinate box
`{x | ∀ j, |x j - x₀ j| < dStar}`. -/
theorem piLp_ball_subset_linf_box {P : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x₀ : Fin P → ℝ) (dStar : ℝ) :
    {x : Fin P → ℝ | ‖WithLp.toLp p x - WithLp.toLp p x₀‖ < dStar} ⊆
      {x : Fin P → ℝ | ∀ j, |x j - x₀ j| < dStar} :=
  fun x hx j ↦ (norm_sub_apply_le_piLp p x x₀ j).trans_lt hx

/-- Dynamic shrinking-region BFS transition on halfspace sign codes, where each visited code `u`
screens and expands neighbors within its current active search region `B_step u`. -/
def dynamicBfsStep {P : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → Fin P → ℝ) (b : ι → ℝ) (B_step : (ι → Bool) → Set (Fin P → ℝ))
    (u v : ι → Bool) : Prop :=
  ∃ m ∈ Optimization.prescreenHyperplanes w b (B_step u),
    v = Optimization.flipBit u m ∧ (B_step u ∩ Optimization.signPolytope w b v).Nonempty

lemma dynamicBfsStep_def {P : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → Fin P → ℝ) (b : ι → ℝ) (B_step : (ι → Bool) → Set (Fin P → ℝ)) :
    dynamicBfsStep w b B_step = fun u v ↦
      ∃ m ∈ Optimization.prescreenHyperplanes w b (B_step u),
        v = Optimization.flipBit u m ∧
          (B_step u ∩ Optimization.signPolytope w b v).Nonempty := by
  rfl

@[simp, grind =]
theorem dynamicBfsStep_iff {P : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → Fin P → ℝ) (b : ι → ℝ) (B_step : (ι → Bool) → Set (Fin P → ℝ))
    (u v : ι → Bool) :
    dynamicBfsStep w b B_step u v ↔
      ∃ m ∈ Optimization.prescreenHyperplanes w b (B_step u),
        v = Optimization.flipBit u m ∧
          (B_step u ∩ Optimization.signPolytope w b v).Nonempty := by
  rfl

/-- Multi-step dynamic BFS traversal of halfspace sign polytopes starting from `x₀`, where each
node `u` expands using active search region `B_step u`. -/
noncomputable def dynamicBfsTraverse {P : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → Fin P → ℝ) (b : ι → ℝ) (B_step : (ι → Bool) → Set (Fin P → ℝ))
    (x₀ : Fin P → ℝ) : Finset (ι → Bool) :=
  Optimization.bfsTraverse (dynamicBfsStep w b B_step) (Optimization.encodeHalfspaces w b x₀)

lemma dynamicBfsTraverse_def {P : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → Fin P → ℝ) (b : ι → ℝ) (B_step : (ι → Bool) → Set (Fin P → ℝ))
    (x₀ : Fin P → ℝ) :
    dynamicBfsTraverse w b B_step x₀ =
      Optimization.bfsTraverse (dynamicBfsStep w b B_step)
        (Optimization.encodeHalfspaces w b x₀) := by
  rfl

@[simp, grind =]
theorem mem_dynamicBfsTraverse_iff {P : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → Fin P → ℝ) (b : ι → ℝ) (B_step : (ι → Bool) → Set (Fin P → ℝ))
    (x₀ : Fin P → ℝ) (c : ι → Bool) :
    c ∈ dynamicBfsTraverse w b B_step x₀ ↔
      Relation.ReflTransGen (dynamicBfsStep w b B_step)
        (Optimization.encodeHalfspaces w b x₀) c := by
  rw [dynamicBfsTraverse_def, Optimization.mem_bfsTraverse_iff]

/-- Soundness of dynamic shrinking-region halfspace BFS: whenever every visited region `B_step u`
contains the final convex region `B_final` (`x₀ ∈ B_final`), `dynamicBfsTraverse` visits every code
`c` whose sign polytope intersects `B_final`. -/
theorem dynamic_shrinking_bfs_covers {P : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → Fin P → ℝ) (b : ι → ℝ) (B_step : (ι → Bool) → Set (Fin P → ℝ))
    {B_final : Set (Fin P → ℝ)} (hB : Convex ℝ B_final) {x₀ : Fin P → ℝ} (hx₀ : x₀ ∈ B_final)
    (hshrink : ∀ u ∈ dynamicBfsTraverse w b B_step x₀, B_final ⊆ B_step u)
    {c : ι → Bool} (hc : (B_final ∩ Optimization.signPolytope w b c).Nonempty) :
    c ∈ dynamicBfsTraverse w b B_step x₀ := by
  have hc₀ : (B_final ∩ Optimization.signPolytope w b
      (Optimization.encodeHalfspaces w b x₀)).Nonempty :=
    ⟨x₀, hx₀, Optimization.mem_signPolytope_encodeHalfspaces w b x₀⟩
  have hpath := Optimization.reachable_oneAdjacentIn_of_convex w b hB hc₀ hc
  clear hc
  induction hpath with
  | refl => rw [mem_dynamicBfsTraverse_iff]
  | @tail u v _ huv ih =>
    have huB : B_final ⊆ B_step u := hshrink u ih
    rw [Optimization.isOneAdjacentIn_iff] at huv
    rcases huv with ⟨hu_ne, hv_ne, m, rfl⟩
    have hu_step := hu_ne.mono (inter_subset_inter_left _ huB)
    have hv_step := hv_ne.mono (inter_subset_inter_left _ huB)
    have hadj_step : Optimization.IsOneAdjacentIn w b (B_step u) u (Optimization.flipBit u m) :=
      (Optimization.isOneAdjacentIn_iff w b (B_step u) u (Optimization.flipBit u m)).mpr
        ⟨hu_step, hv_step, m, rfl⟩
    have hm := Optimization.mem_prescreenHyperplanes_of_oneAdjacentIn hadj_step
    rw [mem_dynamicBfsTraverse_iff] at ih ⊢
    exact Relation.ReflTransGen.tail ih
      ((dynamicBfsStep_iff w b B_step u (Optimization.flipBit u m)).mpr ⟨m, hm, rfl, hv_step⟩)

/-- Truncation of a full `ReluCode d` to its `l`-layer prefix code (`l ≤ L`). -/
def prefixOfReluCode {L l : ℕ} {d : Fin (L + 2) → ℕ} (hl : l ≤ L)
    (c : Optimization.ReluCode d) : Optimization.ReluPrefixCode d l :=
  fun k ↦ c ⟨k.1, Nat.lt_of_lt_of_le k.2 hl⟩

lemma prefixOfReluCode_def {L l : ℕ} {d : Fin (L + 2) → ℕ} (hl : l ≤ L)
    (c : Optimization.ReluCode d) :
    prefixOfReluCode hl c = fun (k : Fin l) ↦ c ⟨k.1, Nat.lt_of_lt_of_le k.2 hl⟩ := by
  rfl

@[simp, grind =]
lemma prefixOfReluCode_apply {L l : ℕ} {d : Fin (L + 2) → ℕ} (hl : l ≤ L)
    (c : Optimization.ReluCode d) (k : Fin l) :
    prefixOfReluCode hl c k = c ⟨k.1, Nat.lt_of_lt_of_le k.2 hl⟩ := by
  rfl

/-- Hierarchical adjacency transition between full activation codes in region `B`: at some layer
`l + 1 ≤ L`, their `(l + 1)`-layer prefixes are level-`(l + 1)` one-adjacent in `B`, and both full
level-`L` polytopes intersect `B`. -/
def HierarchicalAdjIn {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (Optimization.reluSpec d).Parameters)
    (B : Set (Fin (d 0) → ℝ)) (u v : Optimization.ReluCode d) : Prop :=
  (B ∩ Optimization.localPolytope d θ L le_rfl u).Nonempty ∧
  (B ∩ Optimization.localPolytope d θ L le_rfl v).Nonempty ∧
  ∃ (l : ℕ) (hl : l + 1 ≤ L),
    Optimization.IsLevelOneAdjacent d θ hl B (prefixOfReluCode hl u) (prefixOfReluCode hl v)

lemma hierarchicalAdjIn_def {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (B : Set (Fin (d 0) → ℝ))
    (u v : Optimization.ReluCode d) :
    HierarchicalAdjIn d θ B u v =
      ((B ∩ Optimization.localPolytope d θ L le_rfl u).Nonempty ∧
       (B ∩ Optimization.localPolytope d θ L le_rfl v).Nonempty ∧
       ∃ (l : ℕ) (hl : l + 1 ≤ L),
         Optimization.IsLevelOneAdjacent d θ hl B
           (prefixOfReluCode hl u) (prefixOfReluCode hl v)) := by
  rfl

@[simp, grind =]
theorem hierarchicalAdjIn_iff {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (B : Set (Fin (d 0) → ℝ))
    (u v : Optimization.ReluCode d) :
    HierarchicalAdjIn d θ B u v ↔
      (B ∩ Optimization.localPolytope d θ L le_rfl u).Nonempty ∧
      (B ∩ Optimization.localPolytope d θ L le_rfl v).Nonempty ∧
      ∃ (l : ℕ) (hl : l + 1 ≤ L),
        Optimization.IsLevelOneAdjacent d θ hl B
          (prefixOfReluCode hl u) (prefixOfReluCode hl v) := by
  rfl

/-- Multi-step dynamic hierarchical BFS traversal on `Optimization.ReluCode d` starting from `x₀`,
expanding each visited code `u` under active search region `B_step u`. -/
noncomputable def dynamicHierarchicalTraverse {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters)
    (B_step : Optimization.ReluCode d → Set (Fin (d 0) → ℝ))
    (x₀ : Fin (d 0) → ℝ) : Finset (Optimization.ReluCode d) :=
  Optimization.bfsTraverse (fun u v ↦ HierarchicalAdjIn d θ (B_step u) u v)
    (Optimization.encodeRelu d θ x₀)

lemma dynamicHierarchicalTraverse_def {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters)
    (B_step : Optimization.ReluCode d → Set (Fin (d 0) → ℝ))
    (x₀ : Fin (d 0) → ℝ) :
    dynamicHierarchicalTraverse d θ B_step x₀ =
      Optimization.bfsTraverse (fun u v ↦ HierarchicalAdjIn d θ (B_step u) u v)
        (Optimization.encodeRelu d θ x₀) := by
  rfl

@[simp, grind =]
theorem mem_dynamicHierarchicalTraverse_iff {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters)
    (B_step : Optimization.ReluCode d → Set (Fin (d 0) → ℝ))
    (x₀ : Fin (d 0) → ℝ) (c : Optimization.ReluCode d) :
    c ∈ dynamicHierarchicalTraverse d θ B_step x₀ ↔
      Relation.ReflTransGen (fun u v ↦ HierarchicalAdjIn d θ (B_step u) u v)
        (Optimization.encodeRelu d θ x₀) c := by
  rw [dynamicHierarchicalTraverse_def, Optimization.mem_bfsTraverse_iff]

private lemma localPolytope_subset_prefixOfReluCode {L l : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (hl : l ≤ L) (c : Optimization.ReluCode d) :
    Optimization.localPolytope d θ L le_rfl c ⊆
      Optimization.localPolytope d θ l hl (prefixOfReluCode hl c) := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ L) (hlm : l ≤ m),
      Optimization.localPolytope d θ m hm (prefixOfReluCode hm c) ⊆
        Optimization.localPolytope d θ l hl (prefixOfReluCode hl c) := by
    intro m; induction m with
    | zero =>
      intro hm hlm
      obtain rfl : l = 0 := Nat.eq_zero_of_le_zero hlm
      exact Subset.rfl
    | succ m ih =>
      intro hm hlm
      by_cases heq : l = m + 1
      · subst heq; exact Subset.rfl
      · rw [Optimization.localPolytope_succ]
        have hinit : Optimization.initCode (prefixOfReluCode hm c) =
            prefixOfReluCode (Nat.le_of_succ_le hm) c :=
          Optimization.ReluPrefixCode.ext fun _ _ ↦ rfl
        rw [hinit]
        exact inter_subset_left.trans (ih (Nat.le_of_succ_le hm) (by omega))
  have htop : prefixOfReluCode le_rfl c = c := Optimization.ReluPrefixCode.ext fun _ _ ↦ rfl
  simpa [htop] using hgen L le_rfl hl

private noncomputable def extendPrefixWithPoint {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (x : Fin (d 0) → ℝ) :
    (l rem : ℕ) → l + rem = L → Optimization.ReluPrefixCode d l → Optimization.ReluCode d
  | l, 0, hl, p => Optimization.castPrefix hl p
  | l, rem + 1, hl, p =>
    let hl' : l ≤ L := by omega
    let cl := Optimization.encodeHalfspaces
      (fun i ↦ Optimization.effWeight d θ l hl' p i) (Optimization.effBias d θ l hl' p) x
    extendPrefixWithPoint d θ x (l + 1) rem (by omega)
      (Optimization.snocCode (Nat.succ_le_succ hl') p cl)

private lemma extendPrefixWithPoint_spec {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (x : Fin (d 0) → ℝ) :
    ∀ (rem l : ℕ) (hl : l + rem = L) (p : Optimization.ReluPrefixCode d l),
      x ∈ Optimization.localPolytope d θ l (by omega) p →
      prefixOfReluCode (by omega : l ≤ L) (extendPrefixWithPoint d θ x l rem hl p) = p ∧
        x ∈ Optimization.localPolytope d θ L le_rfl (extendPrefixWithPoint d θ x l rem hl p) := by
  intro rem; induction rem with
  | zero =>
    intro l hl p hx
    dsimp [extendPrefixWithPoint]
    have hlL : l = L := by omega
    subst hlL
    rw [Optimization.castPrefix_rfl]
    exact ⟨Optimization.ReluPrefixCode.ext fun _ _ ↦ rfl, hx⟩
  | succ rem ih =>
    intro l hl p hx
    have hl' : l ≤ L := by omega
    have hsucc : l + 1 ≤ L := by omega
    let cl := Optimization.encodeHalfspaces
      (fun i ↦ Optimization.effWeight d θ l hl' p i) (Optimization.effBias d θ l hl' p) x
    let pNext := Optimization.snocCode (Nat.succ_le_succ hl') p cl
    have hxNext : x ∈ Optimization.localPolytope d θ (l + 1) hsucc pNext := by
      rw [Optimization.localPolytope_succ, Optimization.initCode_snocCode,
        Optimization.lastCode_snocCode]
      exact ⟨hx, Optimization.mem_signPolytope_encodeHalfspaces _ _ x⟩
    obtain ⟨hpref, hxFull⟩ := ih (l + 1) (by omega) pNext hxNext
    dsimp [extendPrefixWithPoint]
    refine ⟨Optimization.ReluPrefixCode.ext fun k j ↦ ?_, hxFull⟩
    have hk := congrFun (congrFun hpref k.castSucc) j
    have hinit : Optimization.initCode pNext = p :=
      Optimization.initCode_snocCode (Nat.succ_le_succ hl') p cl
    exact hk.trans (congrFun (congrFun hinit k) j)

private lemma reachable_hierarchicalAdjIn_of_convex {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) {B : Set (Fin (d 0) → ℝ)} (hB : Convex ℝ B) :
    ∀ (rem l : ℕ) (hl : l + rem = L),
      ∀ {u v : Optimization.ReluCode d},
        prefixOfReluCode (by omega : l ≤ L) u = prefixOfReluCode (by omega : l ≤ L) v →
        (B ∩ Optimization.localPolytope d θ L le_rfl u).Nonempty →
        (B ∩ Optimization.localPolytope d θ L le_rfl v).Nonempty →
        Relation.ReflTransGen (HierarchicalAdjIn d θ B) u v := by
  intro rem; induction rem with
  | zero =>
    intro l hl u v hpref _ _
    have hlL : l = L := by omega
    subst hlL
    have huv : u = v := Optimization.ReluPrefixCode.ext fun k j ↦ congrFun (congrFun hpref k) j
    subst huv
    exact Relation.ReflTransGen.refl
  | succ rem ih =>
    intro l hl u v hpref hu hv
    have hsucc : l + 1 ≤ L := by omega
    have hinit : Optimization.initCode (prefixOfReluCode hsucc u) =
        Optimization.initCode (prefixOfReluCode hsucc v) :=
      Optimization.ReluPrefixCode.ext fun k j ↦ congrFun (congrFun hpref k) j
    have hpu := hu.mono (inter_subset_inter_right _
      (localPolytope_subset_prefixOfReluCode d θ hsucc u))
    have hpv := hv.mono (inter_subset_inter_right _
      (localPolytope_subset_prefixOfReluCode d θ hsucc v))
    have hlev := Optimization.reachable_isLevelOneAdjacent_of_convex d θ hsucc hB hinit hpu hpv
    have hchain : ∀ q : Optimization.ReluPrefixCode d (l + 1),
        Relation.ReflTransGen (Optimization.IsLevelOneAdjacent d θ hsucc B)
          (prefixOfReluCode hsucc u) q →
        ∃ w : Optimization.ReluCode d,
          prefixOfReluCode hsucc w = q ∧
          (B ∩ Optimization.localPolytope d θ L le_rfl w).Nonempty ∧
          Relation.ReflTransGen (HierarchicalAdjIn d θ B) u w := by
      intro q hq; induction hq with
      | refl => exact ⟨u, rfl, hu, Relation.ReflTransGen.refl⟩
      | @tail q₁ q₂ _ hq12 ihq =>
        rcases ihq with ⟨w₁, hw₁_pref, hw₁_ne, hw₁_reach⟩
        have hadj := (Optimization.isLevelOneAdjacent_iff d θ hsucc B q₁ q₂).mp hq12
        have hiso := (Optimization.isOneAdjacentIn_iff _ _ _ _ _).mp hadj.2
        rcases hiso.2.1 with ⟨y, ⟨hyB, hyP⟩, hyS⟩
        have hyP₂ : y ∈ Optimization.localPolytope d θ (l + 1) hsucc q₂ := by
          rw [Optimization.localPolytope_succ, ← hadj.1]; exact ⟨hyP, hyS⟩
        let w₂ := extendPrefixWithPoint d θ y (l + 1) rem (by omega) q₂
        obtain ⟨hw₂_pref, hyFull⟩ := extendPrefixWithPoint_spec d θ y rem (l + 1) (by omega) q₂ hyP₂
        have hw₂_ne : (B ∩ Optimization.localPolytope d θ L le_rfl w₂).Nonempty := ⟨y, hyB, hyFull⟩
        have hstep : HierarchicalAdjIn d θ B w₁ w₂ := by
          rw [hierarchicalAdjIn_iff]
          exact ⟨hw₁_ne, hw₂_ne, l, hsucc, by rwa [hw₁_pref, hw₂_pref]⟩
        exact ⟨w₂, hw₂_pref, hw₂_ne, Relation.ReflTransGen.tail hw₁_reach hstep⟩
    obtain ⟨w, hw_pref, hw_ne, hw_reach⟩ := hchain (prefixOfReluCode hsucc v) hlev
    exact hw_reach.trans (ih (l + 1) (by omega) hw_pref hw_ne hv)

private lemma hierarchicalAdjIn_mono {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) {B₁ B₂ : Set (Fin (d 0) → ℝ)} (hsub : B₁ ⊆ B₂)
    {u v : Optimization.ReluCode d} (h : HierarchicalAdjIn d θ B₁ u v) :
    HierarchicalAdjIn d θ B₂ u v := by
  rw [hierarchicalAdjIn_iff] at h ⊢
  rcases h with ⟨hu, hv, l, hl, hadj⟩
  refine ⟨hu.mono (inter_subset_inter_left _ hsub),
    hv.mono (inter_subset_inter_left _ hsub), l, hl, ?_⟩
  rw [Optimization.isLevelOneAdjacent_iff] at hadj ⊢
  refine ⟨hadj.1, ?_⟩
  have hadj2 := hadj.2
  rw [Optimization.isOneAdjacentIn_iff] at hadj2 ⊢
  rcases hadj2 with ⟨h1, h2, m, hm⟩
  have hsub' : B₁ ∩ Optimization.localPolytope d θ l (Nat.le_of_succ_le hl)
      (Optimization.initCode (prefixOfReluCode hl u)) ⊆
      B₂ ∩ Optimization.localPolytope d θ l (Nat.le_of_succ_le hl)
      (Optimization.initCode (prefixOfReluCode hl u)) := inter_subset_inter_left _ hsub
  exact ⟨h1.mono (inter_subset_inter_left _ hsub'),
    h2.mono (inter_subset_inter_left _ hsub'), m, hm⟩

/-- Multilayer dynamic shrinking-region traversal soundness: whenever `B_final` is convex,
`x₀ ∈ B_final`, and every visited region `B_step u` contains `B_final`,
`dynamicHierarchicalTraverse` visits every full code `c` whose level-`L` local polytope overlaps
`B_final`. -/
theorem dynamic_hierarchical_shrinking_covers {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters)
    (B_step : Optimization.ReluCode d → Set (Fin (d 0) → ℝ))
    {B_final : Set (Fin (d 0) → ℝ)} (hB : Convex ℝ B_final) {x₀ : Fin (d 0) → ℝ}
    (hx₀ : x₀ ∈ B_final)
    (hshrink : ∀ u ∈ dynamicHierarchicalTraverse d θ B_step x₀, B_final ⊆ B_step u)
    {c : Optimization.ReluCode d}
    (hc : (B_final ∩ Optimization.localPolytope d θ L le_rfl c).Nonempty) :
    c ∈ dynamicHierarchicalTraverse d θ B_step x₀ := by
  let c₀ := Optimization.encodeRelu d θ x₀
  have hc₀ : (B_final ∩ Optimization.localPolytope d θ L le_rfl c₀).Nonempty :=
    ⟨x₀, hx₀, Optimization.mem_localPolytope_encodeRelu d θ x₀⟩
  have hpref0 : prefixOfReluCode (Nat.zero_le L) c₀ = prefixOfReluCode (Nat.zero_le L) c :=
    Optimization.ReluPrefixCode.ext fun k ↦ Fin.elim0 k
  have hpath := reachable_hierarchicalAdjIn_of_convex d θ hB L 0 (zero_add L) hpref0 hc₀ hc
  clear hc hpref0
  induction hpath with
  | refl => rw [mem_dynamicHierarchicalTraverse_iff]
  | @tail u v _ huv ih =>
    have huB : B_final ⊆ B_step u := hshrink u ih
    rw [mem_dynamicHierarchicalTraverse_iff] at ih ⊢
    exact Relation.ReflTransGen.tail ih (hierarchicalAdjIn_mono d θ huB huv)

/-! ### Global `L_p` Counterfactual Optimality via Dynamic Shrinking Traversal -/

private lemma convex_open_linf_box {P : ℕ} (x₀ : Fin P → ℝ) (r : ℝ) :
    Convex ℝ {x : Fin P → ℝ | ∀ j, |x j - x₀ j| < r} := by
  intro x hx y hy a b ha hb hab j
  have hsub : (a • x + b • y) j - x₀ j = a * (x j - x₀ j) + b * (y j - x₀ j) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -x₀ j * hab.symm
  rw [hsub]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hy j
  · have htri : |a * (x j - x₀ j) + b * (y j - x₀ j)| ≤
        a * |x j - x₀ j| + b * |y j - x₀ j| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos ha_pos, abs_of_nonneg hb]
    have hstrict : a * |x j - x₀ j| + b * |y j - x₀ j| < r := by
      rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1
        simpa using hx j
      · linarith [mul_lt_mul_of_pos_left (hx j) ha_pos,
          mul_lt_mul_of_pos_left (hy j) hb_pos,
          show a * r + b * r = r by linear_combination r * hab]
    exact htri.trans_lt hstrict

private lemma mem_open_linf_box_self {P : ℕ} (x₀ : Fin P → ℝ) {r : ℝ} (hr : 0 < r) :
    x₀ ∈ {x : Fin P → ℝ | ∀ j, |x j - x₀ j| < r} :=
  fun j ↦ by simpa using hr

/-- Global strict binary counterfactual set of inputs strictly flipping the thresholded prediction
`yHat0` (`scalarNet x < γ` if `yHat0 = true`, and `γ < scalarNet x` if `yHat0 = false`). -/
def binaryCounterfactualSet {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (h1 : d (Fin.last (L + 1)) = 1)
    (γ : ℝ) (yHat0 : Bool) : Set (Fin (d 0) → ℝ) :=
  {x | if yHat0 then scalarNet d θ h1 x < γ else γ < scalarNet d θ h1 x}

lemma binaryCounterfactualSet_def {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (h1 : d (Fin.last (L + 1)) = 1)
    (γ : ℝ) (yHat0 : Bool) :
    binaryCounterfactualSet d θ h1 γ yHat0 =
      {x | if yHat0 then scalarNet d θ h1 x < γ else γ < scalarNet d θ h1 x} := by
  rfl

@[simp, grind =]
theorem mem_binaryCounterfactualSet_iff {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (h1 : d (Fin.last (L + 1)) = 1)
    (γ : ℝ) (yHat0 : Bool) (x : Fin (d 0) → ℝ) :
    x ∈ binaryCounterfactualSet d θ h1 γ yHat0 ↔
      (if yHat0 then scalarNet d θ h1 x < γ else γ < scalarNet d θ h1 x) := by
  rfl

/-- Partition of `binaryCounterfactualSet` into local `repairedBinaryCounterfactualSet` pieces. -/
theorem iUnion_repairedBinaryCounterfactualSet_eq {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (h1 : d (Fin.last (L + 1)) = 1)
    (γ : ℝ) (yHat0 : Bool) :
    (⋃ c : Optimization.ReluCode d, repairedBinaryCounterfactualSet d θ h1 γ yHat0 c) =
      binaryCounterfactualSet d θ h1 γ yHat0 := by
  ext x
  simp only [mem_iUnion, mem_repairedBinaryCounterfactualSet_iff, mem_binaryCounterfactualSet_iff]
  refine ⟨fun ⟨c, hxP, hcond⟩ ↦ ?_, fun hcond ↦ ?_⟩
  · rwa [scalarNet_eq_localAffineScalar_of_mem d θ h1 c hxP]
  · refine ⟨Optimization.encodeRelu d θ x, Optimization.mem_localPolytope_encodeRelu d θ x, ?_⟩
    rwa [← scalarNet_eq_localAffineScalar_of_mem d θ h1 _
      (Optimization.mem_localPolytope_encodeRelu d θ x)]

/-- Global `L_p` (`1 ≤ p`) optimality of a binary counterfactual candidate `xStar` found via
`dynamicHierarchicalTraverse`: if every active search region `B_step u` contains the open `L_∞` box
of radius `‖xStar - x₀‖_p` around `x₀` and no traversed local `repairedBinaryCounterfactualSet`
contains a strictly closer point, then `xStar` globally minimizes `‖x - x₀‖_p` over
`binaryCounterfactualSet`. -/
theorem isMinOn_binaryCounterfactual_of_dynamicHierarchicalTraverse {L : ℕ}
    (d : Fin (L + 2) → ℕ) (θ : (Optimization.reluSpec d).Parameters)
    (h1 : d (Fin.last (L + 1)) = 1) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (γ : ℝ) (yHat0 : Bool) (B_step : Optimization.ReluCode d → Set (Fin (d 0) → ℝ))
    (x₀ xStar : Fin (d 0) → ℝ)
    (hshrink : ∀ u ∈ dynamicHierarchicalTraverse d θ B_step x₀,
      {x : Fin (d 0) → ℝ | ∀ j, |x j - x₀ j| < ‖WithLp.toLp p xStar - WithLp.toLp p x₀‖} ⊆
        B_step u)
    (hloc : ∀ c ∈ dynamicHierarchicalTraverse d θ B_step x₀,
      ∀ x ∈ repairedBinaryCounterfactualSet d θ h1 γ yHat0 c,
        ‖WithLp.toLp p xStar - WithLp.toLp p x₀‖ ≤ ‖WithLp.toLp p x - WithLp.toLp p x₀‖) :
    IsMinOn (fun x : Fin (d 0) → ℝ ↦ ‖WithLp.toLp p x - WithLp.toLp p x₀‖)
      (binaryCounterfactualSet d θ h1 γ yHat0) xStar := by
  rw [isMinOn_iff]
  intro x hx
  by_contra hlt
  push Not at hlt
  let dStar := ‖WithLp.toLp p xStar - WithLp.toLp p x₀‖
  have hdPos : 0 < dStar := (norm_nonneg _).trans_lt hlt
  let B_final := {z : Fin (d 0) → ℝ | ∀ j, |z j - x₀ j| < dStar}
  have hxB : x ∈ B_final := piLp_ball_subset_linf_box p x₀ dStar hlt
  let c := Optimization.encodeRelu d θ x
  have hxP : x ∈ Optimization.localPolytope d θ L le_rfl c :=
    Optimization.mem_localPolytope_encodeRelu d θ x
  have hc_mem : c ∈ dynamicHierarchicalTraverse d θ B_step x₀ :=
    dynamic_hierarchical_shrinking_covers d θ B_step
      (convex_open_linf_box x₀ dStar) (mem_open_linf_box_self x₀ hdPos) hshrink ⟨x, hxB, hxP⟩
  have hx_rep : x ∈ repairedBinaryCounterfactualSet d θ h1 γ yHat0 c := by
    rw [mem_repairedBinaryCounterfactualSet_iff]
    rw [mem_binaryCounterfactualSet_iff,
      scalarNet_eq_localAffineScalar_of_mem d θ h1 c hxP] at hx
    exact ⟨hxP, hx⟩
  linarith [hloc c hc_mem x hx_rep]

/-- Exact global `L_p` (`1 ≤ p`) infimum reduction for binary counterfactual generation: when a
counterfactual witness `x_feas` satisfies `‖x_feas - x₀‖_p < dStar` and every visited active region
`B_step u` contains `{x | ∀ j, |x j - x₀ j| < dStar}`, the global `L_p` distance infimum over
`binaryCounterfactualSet` equals the `L_p` distance infimum over the union of local convex
`repairedBinaryCounterfactualSet` subproblems across `dynamicHierarchicalTraverse`. -/
theorem sInf_binaryCounterfactual_eq_sInf_dynamicHierarchicalTraverse {L : ℕ}
    (d : Fin (L + 2) → ℕ) (θ : (Optimization.reluSpec d).Parameters)
    (h1 : d (Fin.last (L + 1)) = 1) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (γ : ℝ) (yHat0 : Bool) (B_step : Optimization.ReluCode d → Set (Fin (d 0) → ℝ))
    (x₀ x_feas : Fin (d 0) → ℝ) (dStar : ℝ)
    (hfeas : x_feas ∈ binaryCounterfactualSet d θ h1 γ yHat0)
    (hdStar : ‖WithLp.toLp p x_feas - WithLp.toLp p x₀‖ < dStar)
    (hshrink : ∀ u ∈ dynamicHierarchicalTraverse d θ B_step x₀,
      {x : Fin (d 0) → ℝ | ∀ j, |x j - x₀ j| < dStar} ⊆ B_step u) :
    sInf ((fun x : Fin (d 0) → ℝ ↦ ‖WithLp.toLp p x - WithLp.toLp p x₀‖) ''
        binaryCounterfactualSet d θ h1 γ yHat0) =
      sInf ((fun x : Fin (d 0) → ℝ ↦ ‖WithLp.toLp p x - WithLp.toLp p x₀‖) ''
        (⋃ c ∈ dynamicHierarchicalTraverse d θ B_step x₀,
          repairedBinaryCounterfactualSet d θ h1 γ yHat0 c)) := by
  let distLp : (Fin (d 0) → ℝ) → ℝ := fun x ↦ ‖WithLp.toLp p x - WithLp.toLp p x₀‖
  let S_trav := ⋃ c ∈ dynamicHierarchicalTraverse d θ B_step x₀,
    repairedBinaryCounterfactualSet d θ h1 γ yHat0 c
  have hdPos : 0 < dStar := (norm_nonneg _).trans_lt hdStar
  have hsub : S_trav ⊆ binaryCounterfactualSet d θ h1 γ yHat0 := by
    intro x hx
    simp only [S_trav, mem_iUnion] at hx
    rcases hx with ⟨c, _, hx_rep⟩
    rw [← iUnion_repairedBinaryCounterfactualSet_eq]
    exact mem_iUnion.mpr ⟨c, hx_rep⟩
  have hmem_feas : ∀ z ∈ binaryCounterfactualSet d θ h1 γ yHat0,
      distLp z < dStar → z ∈ S_trav := by
    intro z hz hzd
    let c := Optimization.encodeRelu d θ z
    have hzP : z ∈ Optimization.localPolytope d θ L le_rfl c :=
      Optimization.mem_localPolytope_encodeRelu d θ z
    have hzB : z ∈ {x : Fin (d 0) → ℝ | ∀ j, |x j - x₀ j| < dStar} :=
      piLp_ball_subset_linf_box p x₀ dStar hzd
    have hc_mem : c ∈ dynamicHierarchicalTraverse d θ B_step x₀ :=
      dynamic_hierarchical_shrinking_covers d θ B_step
        (convex_open_linf_box x₀ dStar) (mem_open_linf_box_self x₀ hdPos) hshrink ⟨z, hzB, hzP⟩
    have hz_rep : z ∈ repairedBinaryCounterfactualSet d θ h1 γ yHat0 c := by
      rw [mem_repairedBinaryCounterfactualSet_iff]
      rw [mem_binaryCounterfactualSet_iff,
        scalarNet_eq_localAffineScalar_of_mem d θ h1 c hzP] at hz
      exact ⟨hzP, hz⟩
    exact mem_biUnion hc_mem hz_rep
  have hx_feas_trav : x_feas ∈ S_trav := hmem_feas x_feas hfeas hdStar
  have hbdd_glob : BddBelow (distLp '' binaryCounterfactualSet d θ h1 γ yHat0) :=
    ⟨0, by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg _⟩
  have hbdd_trav : BddBelow (distLp '' S_trav) := hbdd_glob.mono (image_mono hsub)
  apply le_antisymm
  · refine le_csInf ⟨distLp x_feas, mem_image_of_mem distLp hx_feas_trav⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact csInf_le hbdd_glob (mem_image_of_mem distLp (hsub hx))
  · refine le_csInf ⟨distLp x_feas, mem_image_of_mem distLp hfeas⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    by_cases hlt : distLp x < dStar
    · exact csInf_le hbdd_trav (mem_image_of_mem distLp (hmem_feas x hx hlt))
    · have hle_feas : sInf (distLp '' S_trav) ≤ distLp x_feas :=
        csInf_le hbdd_trav (mem_image_of_mem distLp hx_feas_trav)
      linarith [not_lt.mp hlt]

/-- Global categorical counterfactual set of inputs whose network logit in some target class
`q ≠ qHat0` strictly dominates all other classes `i ≠ q`. -/
def multiclassCounterfactualSet {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (qHat0 : Fin (d (Fin.last (L + 1)))) :
    Set (Fin (d 0) → ℝ) :=
  {x | ∃ q, q ≠ qHat0 ∧ ∀ i, i ≠ q →
    (Optimization.reluSpec d).realize θ x i < (Optimization.reluSpec d).realize θ x q}

lemma multiclassCounterfactualSet_def {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (qHat0 : Fin (d (Fin.last (L + 1)))) :
    multiclassCounterfactualSet d θ qHat0 =
      {x | ∃ q, q ≠ qHat0 ∧ ∀ i, i ≠ q →
        (Optimization.reluSpec d).realize θ x i < (Optimization.reluSpec d).realize θ x q} := by
  rfl

@[simp, grind =]
theorem mem_multiclassCounterfactualSet_iff {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (qHat0 : Fin (d (Fin.last (L + 1))))
    (x : Fin (d 0) → ℝ) :
    x ∈ multiclassCounterfactualSet d θ qHat0 ↔
      ∃ q, q ≠ qHat0 ∧ ∀ i, i ≠ q →
        (Optimization.reluSpec d).realize θ x i < (Optimization.reluSpec d).realize θ x q := by
  rfl

/-- Partition of `multiclassCounterfactualSet` into local convex intersections
`classRegion d θ c q ∩ localPolytope d θ L le_rfl c` across `c` and `q ≠ qHat0`. -/
theorem biUnion_classRegion_inter_localPolytope_eq {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (qHat0 : Fin (d (Fin.last (L + 1)))) :
    (⋃ (c : Optimization.ReluCode d)
       (q ∈ (Finset.univ : Finset (Fin (d (Fin.last (L + 1))))).erase qHat0),
      classRegion d θ c q ∩ Optimization.localPolytope d θ L le_rfl c) =
      multiclassCounterfactualSet d θ qHat0 := by
  ext x
  simp only [mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, mem_inter_iff,
    mem_classRegion_iff, mem_multiclassCounterfactualSet_iff]
  refine ⟨fun ⟨c, q, hq, hdom, hxP⟩ ↦ ⟨q, hq, fun i hiq ↦ ?_⟩, fun ⟨q, hq, hdom⟩ ↦ ?_⟩
  · have hmod := multilayer_local_linear_model d θ c hxP
    rw [congrFun hmod i, congrFun hmod q]
    exact hdom i hiq
  · let c := Optimization.encodeRelu d θ x
    have hxP : x ∈ Optimization.localPolytope d θ L le_rfl c :=
      Optimization.mem_localPolytope_encodeRelu d θ x
    have hmod := multilayer_local_linear_model d θ c hxP
    refine ⟨c, q, hq, fun i hiq ↦ ?_, hxP⟩
    rw [← congrFun hmod i, ← congrFun hmod q]
    exact hdom i hiq

/-- Global `L_p` (`1 ≤ p`) optimality of a categorical counterfactual candidate `xStar` found via
`dynamicHierarchicalTraverse`: if every active search region `B_step u` contains the open `L_∞` box
of radius `‖xStar - x₀‖_p` around `x₀` and no local convex subproblem `classRegion d θ c q ∩ R_c`
(`c ∈ dynamicHierarchicalTraverse`, `q ≠ qHat0`) contains a strictly closer point, then `xStar`
globally minimizes `‖x - x₀‖_p` over `multiclassCounterfactualSet`. -/
theorem isMinOn_multiclassCounterfactual_of_dynamicHierarchicalTraverse {L : ℕ}
    (d : Fin (L + 2) → ℕ) (θ : (Optimization.reluSpec d).Parameters)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (qHat0 : Fin (d (Fin.last (L + 1))))
    (B_step : Optimization.ReluCode d → Set (Fin (d 0) → ℝ))
    (x₀ xStar : Fin (d 0) → ℝ)
    (hshrink : ∀ u ∈ dynamicHierarchicalTraverse d θ B_step x₀,
      {x : Fin (d 0) → ℝ | ∀ j, |x j - x₀ j| < ‖WithLp.toLp p xStar - WithLp.toLp p x₀‖} ⊆
        B_step u)
    (hloc : ∀ c ∈ dynamicHierarchicalTraverse d θ B_step x₀,
      ∀ q ≠ qHat0, ∀ x ∈ classRegion d θ c q ∩ Optimization.localPolytope d θ L le_rfl c,
        ‖WithLp.toLp p xStar - WithLp.toLp p x₀‖ ≤ ‖WithLp.toLp p x - WithLp.toLp p x₀‖) :
    IsMinOn (fun x : Fin (d 0) → ℝ ↦ ‖WithLp.toLp p x - WithLp.toLp p x₀‖)
      (multiclassCounterfactualSet d θ qHat0) xStar := by
  rw [isMinOn_iff]
  intro x hx
  by_contra hlt
  push Not at hlt
  let dStar := ‖WithLp.toLp p xStar - WithLp.toLp p x₀‖
  have hdPos : 0 < dStar := (norm_nonneg _).trans_lt hlt
  let B_final := {z : Fin (d 0) → ℝ | ∀ j, |z j - x₀ j| < dStar}
  have hxB : x ∈ B_final := piLp_ball_subset_linf_box p x₀ dStar hlt
  let c := Optimization.encodeRelu d θ x
  have hxP : x ∈ Optimization.localPolytope d θ L le_rfl c :=
    Optimization.mem_localPolytope_encodeRelu d θ x
  have hc_mem : c ∈ dynamicHierarchicalTraverse d θ B_step x₀ :=
    dynamic_hierarchical_shrinking_covers d θ B_step
      (convex_open_linf_box x₀ dStar) (mem_open_linf_box_self x₀ hdPos) hshrink ⟨x, hxB, hxP⟩
  rcases (mem_multiclassCounterfactualSet_iff d θ qHat0 x).mp hx with ⟨q, hq, hdom⟩
  have hmod := multilayer_local_linear_model d θ c hxP
  have hx_reg : x ∈ classRegion d θ c q := by
    rw [mem_classRegion_iff]
    intro i hiq
    rw [← congrFun hmod i, ← congrFun hmod q]
    exact hdom i hiq
  linarith [hloc c hc_mem q hq x ⟨hx_reg, hxP⟩]

/-- Exact global `L_p` (`1 ≤ p`) infimum reduction for categorical counterfactual generation: when
a counterfactual witness `x_feas` satisfies `‖x_feas - x₀‖_p < dStar` and every visited active
region `B_step u` contains `{x | ∀ j, |x j - x₀ j| < dStar}`, the global `L_p` distance infimum over
`multiclassCounterfactualSet` equals the `L_p` distance infimum over the union of local convex
`classRegion d θ c q ∩ localPolytope` subproblems across `c ∈ dynamicHierarchicalTraverse` and
`q ≠ qHat0`. -/
theorem sInf_multiclassCounterfactual_eq_sInf_dynamicHierarchicalTraverse {L : ℕ}
    (d : Fin (L + 2) → ℕ) (θ : (Optimization.reluSpec d).Parameters)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (qHat0 : Fin (d (Fin.last (L + 1))))
    (B_step : Optimization.ReluCode d → Set (Fin (d 0) → ℝ))
    (x₀ x_feas : Fin (d 0) → ℝ) (dStar : ℝ)
    (hfeas : x_feas ∈ multiclassCounterfactualSet d θ qHat0)
    (hdStar : ‖WithLp.toLp p x_feas - WithLp.toLp p x₀‖ < dStar)
    (hshrink : ∀ u ∈ dynamicHierarchicalTraverse d θ B_step x₀,
      {x : Fin (d 0) → ℝ | ∀ j, |x j - x₀ j| < dStar} ⊆ B_step u) :
    sInf ((fun x : Fin (d 0) → ℝ ↦ ‖WithLp.toLp p x - WithLp.toLp p x₀‖) ''
        multiclassCounterfactualSet d θ qHat0) =
      sInf ((fun x : Fin (d 0) → ℝ ↦ ‖WithLp.toLp p x - WithLp.toLp p x₀‖) ''
        (⋃ c ∈ dynamicHierarchicalTraverse d θ B_step x₀,
         ⋃ q ∈ (Finset.univ : Finset (Fin (d (Fin.last (L + 1))))).erase qHat0,
          classRegion d θ c q ∩ Optimization.localPolytope d θ L le_rfl c)) := by
  let distLp : (Fin (d 0) → ℝ) → ℝ := fun x ↦ ‖WithLp.toLp p x - WithLp.toLp p x₀‖
  let S_trav := ⋃ c ∈ dynamicHierarchicalTraverse d θ B_step x₀,
    ⋃ q ∈ (Finset.univ : Finset (Fin (d (Fin.last (L + 1))))).erase qHat0,
      classRegion d θ c q ∩ Optimization.localPolytope d θ L le_rfl c
  have hdPos : 0 < dStar := (norm_nonneg _).trans_lt hdStar
  have hsub : S_trav ⊆ multiclassCounterfactualSet d θ qHat0 := by
    intro x hx
    simp only [S_trav, mem_iUnion] at hx
    rcases hx with ⟨c, _, q, hq, hx_reg⟩
    rw [← biUnion_classRegion_inter_localPolytope_eq]
    exact mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hq, hx_reg⟩⟩⟩
  have hmem_feas : ∀ z ∈ multiclassCounterfactualSet d θ qHat0,
      distLp z < dStar → z ∈ S_trav := by
    intro z hz hzd
    let c := Optimization.encodeRelu d θ z
    have hzP : z ∈ Optimization.localPolytope d θ L le_rfl c :=
      Optimization.mem_localPolytope_encodeRelu d θ z
    have hzB : z ∈ {x : Fin (d 0) → ℝ | ∀ j, |x j - x₀ j| < dStar} :=
      piLp_ball_subset_linf_box p x₀ dStar hzd
    have hc_mem : c ∈ dynamicHierarchicalTraverse d θ B_step x₀ :=
      dynamic_hierarchical_shrinking_covers d θ B_step
        (convex_open_linf_box x₀ dStar) (mem_open_linf_box_self x₀ hdPos) hshrink ⟨z, hzB, hzP⟩
    rcases (mem_multiclassCounterfactualSet_iff d θ qHat0 z).mp hz with ⟨q, hq, hdom⟩
    have hmod := multilayer_local_linear_model d θ c hzP
    have hz_reg : z ∈ classRegion d θ c q := by
      rw [mem_classRegion_iff]
      intro i hiq
      rw [← congrFun hmod i, ← congrFun hmod q]
      exact hdom i hiq
    exact mem_biUnion hc_mem (mem_biUnion (Finset.mem_erase.mpr ⟨hq, Finset.mem_univ q⟩)
      ⟨hz_reg, hzP⟩)
  have hx_feas_trav : x_feas ∈ S_trav := hmem_feas x_feas hfeas hdStar
  have hbdd_glob : BddBelow (distLp '' multiclassCounterfactualSet d θ qHat0) :=
    ⟨0, by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg _⟩
  have hbdd_trav : BddBelow (distLp '' S_trav) := hbdd_glob.mono (image_mono hsub)
  apply le_antisymm
  · refine le_csInf ⟨distLp x_feas, mem_image_of_mem distLp hx_feas_trav⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact csInf_le hbdd_glob (mem_image_of_mem distLp (hsub hx))
  · refine le_csInf ⟨distLp x_feas, mem_image_of_mem distLp hfeas⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    by_cases hlt : distLp x < dStar
    · exact csInf_le hbdd_trav (mem_image_of_mem distLp (hmem_feas x hx hlt))
    · have hle_feas : sInf (distLp '' S_trav) ≤ distLp x_feas :=
        csInf_le hbdd_trav (mem_image_of_mem distLp hx_feas_trav)
      linarith [not_lt.mp hlt]

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

private lemma sum_fin_two_eq {n : ℕ} (hn : n = 2) (f : Fin n → ℝ) :
    ∑ i, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hn; exact Fin.sum_univ_two f

private lemma sum_fin_one_eq {n : ℕ} (hn : n = 1) (f : Fin n → ℝ) :
    ∑ i, f i = f ⟨0, by omega⟩ := by
  subst hn; exact Fin.sum_univ_one f

/-- Joint intended-domain verification witness: a 2-hidden-layer ReLU MLP (`d = ![2, 2, 1, 1]`)
realizing `f(x₀, x₁) = ReLU(ReLU(x₀) + ReLU(x₁) - 1)` on `B = [-1, 1]^2` around `x₀ = ![0, 0]`,
simultaneously verifying hierarchical polytope coverage, exact local adversarial range `1`,
repaired binary counterfactual generation at `![1, 1]` for threshold `γ = 1 / 2`, and coordinate
monotonicity on `B`. -/
theorem exists_joint_verification_witness :
    let d : Fin 4 → ℕ := ![2, 2, 1, 1]
    let B : Set (Fin (d 0) → ℝ) := Optimization.hypercubeBox ![-1, -1] ![1, 1]
    let x₀ : Fin (d 0) → ℝ := ![0, 0]
    ∃ (θ : (Optimization.reluSpec d).Parameters),
      IsCompact B ∧
      Convex ℝ B ∧
      x₀ ∈ B ∧
      (∀ x : Fin (d 0) → ℝ,
        scalarNet d θ (by decide) x =
          Real.relu (Real.relu (x ⟨0, by decide⟩) + Real.relu (x ⟨1, by decide⟩) - 1)) ∧
      (∀ x ∈ B, ∃ c ∈ Optimization.hierarchicalTraverse d θ B x₀,
        x ∈ Optimization.localPolytope d θ 2 le_rfl c ∧
          scalarNet d θ (by decide) x = localAffineScalar d θ (by decide) c x) ∧
      sSup ((fun x ↦ |scalarNet d θ (by decide) x - scalarNet d θ (by decide) x₀|) '' B) = 1 ∧
      (∃ c ∈ Optimization.hierarchicalTraverse d θ B x₀,
        (![1, 1] : Fin (d 0) → ℝ) ∈ B ∧
          (![1, 1] : Fin (d 0) → ℝ) ∈
            repairedBinaryCounterfactualSet d θ (by decide) (1 / 2) false c) ∧
      IsCoordMonotoneOn (scalarNet d θ (by decide)) B ⟨0, by decide⟩ true := by
  intro d B x₀
  let W0 : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 1]]
  let b0 : Fin 2 → ℝ := ![0, 0]
  let W1 : Matrix (Fin 1) (Fin 2) ℝ := ![![1, 1]]
  let b1 : Fin 1 → ℝ := ![-1]
  let W2 : Matrix (Fin 1) (Fin 1) ℝ := ![![1]]
  let b2 : Fin 1 → ℝ := ![0]
  let θ : (Optimization.reluSpec d).Parameters := fun i ↦
    match i with
    | ⟨0, _⟩ => (W0, b0)
    | ⟨1, _⟩ => (W1, b1)
    | ⟨2, _⟩ => (W2, b2)
  let h1 : d (Fin.last 3) = 1 := by decide
  let x1 : Fin (d 0) → ℝ := ![1, 1]
  have hBcomp : IsCompact B := Optimization.isCompact_hypercubeBox (![-1, -1] : Fin 2 → ℝ) ![1, 1]
  have hBconv : Convex ℝ B := Optimization.convex_hypercubeBox (![-1, -1] : Fin 2 → ℝ) ![1, 1]
  have hx0B : x₀ ∈ B := by
    change (![0, 0] : Fin 2 → ℝ) ∈ Optimization.hypercubeBox ![-1, -1] ![1, 1]
    rw [Optimization.mem_hypercubeBox_iff]
    intro j; fin_cases j <;> norm_num
  have hx1B : x1 ∈ B := by
    change (![1, 1] : Fin 2 → ℝ) ∈ Optimization.hypercubeBox ![-1, -1] ![1, 1]
    rw [Optimization.mem_hypercubeBox_iff]
    intro j; fin_cases j <;> norm_num
  have hform : ∀ x : Fin (d 0) → ℝ,
      scalarNet d θ h1 x =
        Real.relu (Real.relu (x ⟨0, by decide⟩) + Real.relu (x ⟨1, by decide⟩) - 1) := by
    intro x
    have h0 : (Optimization.reluSpec d).evalPrefix θ x 0 = x :=
      (Optimization.reluSpec d).evalPrefix_zero θ x
    have hp1 : (Optimization.reluSpec d).evalPrefix θ x 1 = fun j ↦ Real.relu (x j) := by
      ext j
      have hev := congrFun ((Optimization.reluSpec d).evalPrefix_succ θ x 0) j
      have hact : (Optimization.reluSpec d).layerActivation 0 = Real.relu :=
        (Optimization.reluSpec d).layerActivation_of_lt 0 (by decide)
      change (Optimization.reluSpec d).evalPrefix θ x 1 j =
        (Optimization.reluSpec d).layerActivation 0
          (((θ 0).1 *ᵥ (Optimization.reluSpec d).evalPrefix θ x 0) j + (θ 0).2 j) at hev
      rw [hev, hact, h0]
      congr 1
      fin_cases j <;>
        · simp only [θ, W0, b0, mulVec, dotProduct]
          rw [sum_fin_two_eq (by simp [d])]
          simp [d]
    have hp2 : (Optimization.reluSpec d).evalPrefix θ x 2 =
        fun _ ↦ Real.relu (Real.relu (x ⟨0, by decide⟩) + Real.relu (x ⟨1, by decide⟩) - 1) := by
      ext j; fin_cases j
      have hev := congrFun ((Optimization.reluSpec d).evalPrefix_succ θ x 1) ⟨0, by decide⟩
      have hact : (Optimization.reluSpec d).layerActivation 1 = Real.relu :=
        (Optimization.reluSpec d).layerActivation_of_lt 1 (by decide)
      change (Optimization.reluSpec d).evalPrefix θ x 2 ⟨0, by decide⟩ =
        (Optimization.reluSpec d).layerActivation 1
          (((θ 1).1 *ᵥ (Optimization.reluSpec d).evalPrefix θ x 1) ⟨0, by decide⟩ +
            (θ 1).2 ⟨0, by decide⟩) at hev
      rw [hev, hact, hp1]
      congr 1
      simp only [θ, W1, b1, mulVec, dotProduct]
      rw [sum_fin_two_eq (by simp [d])]
      simp [d]; ring
    have hlt0 : 0 < d (Fin.last 3) := by omega
    have hreal := congrFun ((Optimization.reluSpec d).realize_succ θ x) ⟨0, hlt0⟩
    change (Optimization.reluSpec d).realize θ x ⟨0, hlt0⟩ =
      ((θ (Fin.last 2)).1 *ᵥ (Optimization.reluSpec d).evalPrefix θ x 2) ⟨0, by decide⟩ +
        (θ (Fin.last 2)).2 ⟨0, by decide⟩ at hreal
    have hθ2 : θ (Fin.last 2) = (W2, b2) := rfl
    refine (scalarNet_apply d θ h1 x).trans (hreal.trans ?_)
    rw [hθ2, hp2]
    simp only [W2, b2, mulVec, dotProduct]
    rw [sum_fin_one_eq (by simp [d])]
    simp [d]
  have hval0 : scalarNet d θ h1 x₀ = 0 := by
    rw [hform x₀]
    change Real.relu (Real.relu 0 + Real.relu 0 - 1) = 0
    rw [Real.relu_zero]
    norm_num
    exact Real.relu_of_nonpos (by norm_num)
  have hval1 : scalarNet d θ h1 x1 = 1 := by
    rw [hform x1]
    change Real.relu (Real.relu 1 + Real.relu 1 - 1) = 1
    rw [Real.relu_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
    exact Real.relu_of_nonneg (by norm_num)
  have hbounds : ∀ x ∈ B, 0 ≤ scalarNet d θ h1 x ∧ scalarNet d θ h1 x ≤ 1 := by
    have hB_le : ∀ y : Fin 2 → ℝ, y ∈ Optimization.hypercubeBox ![-1, -1] ![1, 1] →
        y ⟨0, by decide⟩ ≤ 1 ∧ y ⟨1, by decide⟩ ≤ 1 := by
      intro y hy
      rw [Optimization.mem_hypercubeBox_iff] at hy
      exact ⟨by simpa using (hy 0).2, by simpa using (hy 1).2⟩
    intro x hx
    obtain ⟨hx0_le, hx1_le⟩ := hB_le x hx
    rw [hform x]
    refine ⟨Real.relu_nonneg _, ?_⟩
    have hr0 : Real.relu (x ⟨0, by decide⟩) ≤ 1 :=
      (Real.relu_mono hx0_le).trans_eq (Real.relu_of_nonneg (by norm_num))
    have hr1 : Real.relu (x ⟨1, by decide⟩) ≤ 1 :=
      (Real.relu_mono hx1_le).trans_eq (Real.relu_of_nonneg (by norm_num))
    exact (Real.relu_mono (by linarith :
      Real.relu (x ⟨0, by decide⟩) + Real.relu (x ⟨1, by decide⟩) - 1 ≤ 1)).trans_eq
      (Real.relu_of_nonneg (by norm_num))
  refine ⟨θ, hBcomp, hBconv, hx0B, hform, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨c, hcS, hxP⟩ := Optimization.exists_mem_hierarchicalTraverse_mem d θ hBconv hx0B hx
    exact ⟨c, hcS, hxP, scalarNet_eq_localAffineScalar_of_mem d θ h1 c hxP⟩
  · apply le_antisymm
    · refine csSup_le ⟨|scalarNet d θ h1 x₀ - scalarNet d θ h1 x₀|, mem_image_of_mem _ hx0B⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [hval0, sub_zero, abs_of_nonneg (hbounds x hx).1]
      exact (hbounds x hx).2
    · have hbdd : BddAbove ((fun x ↦ |scalarNet d θ h1 x - scalarNet d θ h1 x₀|) '' B) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        dsimp only
        rw [hval0, sub_zero, abs_of_nonneg (hbounds x hx).1]
        exact (hbounds x hx).2
      refine le_csSup hbdd ⟨x1, hx1B, ?_⟩
      dsimp only
      rw [hval1, hval0]
      norm_num
  · obtain ⟨c, hcS, hx1P⟩ := Optimization.exists_mem_hierarchicalTraverse_mem d θ hBconv hx0B hx1B
    refine ⟨c, hcS, hx1B, (mem_repairedBinaryCounterfactualSet_iff d θ h1 (1 / 2) false c x1).mpr
      ⟨hx1P, ?_⟩⟩
    simp only [Bool.false_eq_true, ↓reduceIte,
      ← scalarNet_eq_localAffineScalar_of_mem d θ h1 c hx1P, hval1]
    norm_num
  · rw [isCoordMonotoneOn_iff]
    intro x _ y _ hk hxy
    have hx1_eq : x ⟨1, by decide⟩ = y ⟨1, by decide⟩ := hk ⟨1, by decide⟩ (by decide)
    rw [hform x, hform y, hx1_eq]
    exact ⟨fun _ ↦ Real.relu_mono (by linarith [Real.relu_mono hxy]),
      fun h ↦ Bool.noConfusion h⟩

end

end Papers.arxiv_2111_08922
