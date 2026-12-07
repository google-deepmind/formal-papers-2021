module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Đ. Khuê Lê-Huu, Karteek Alahari,
   "Regularized Frank-Wolfe for Dense CRFs: Generalizing Mean Field and Beyond",
   arXiv:2110.14759 (v2), https://arxiv.org/abs/2110.14759. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.SemiConcave
public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# MRF/CRF Discrete and Continuous Energies, Product Simplex, and Vanilla FW Zero-Gradient

Formalization of the MRF/CRF inference setup, continuous relaxation, energy regularity, and
piecewise-constancy of vanilla Frank-Wolfe updates from Lê-Huu and Alahari (`arXiv:2110.14759v2`,
Sections 2.1, 2.2, 2.3, 3.1, 3.2, and Appendix C.1). All results hold under standard Lean axioms.

## Main declarations

- **Discrete MRF/CRF MAP problem**: `mrfEnergy`, `mrfPartition`, `mrfDistribution`,
  `IsDiscreteMAP`, `isMinOn_mrfEnergy_iff_isMaxOn_mrfDistribution`, and
  `exp_neg_mrfEnergy_eq_prod_potentials`.
- **Product simplex and discrete embeddings**: `nodeSlice`, `crfSimplex`, `oneHotAssign`,
  `discreteSimplex`, `mem_discreteSimplex_iff_exists_oneHotAssign`,
  `norm_sub_sq_le_of_mem_crfSimplex`.
- **Continuous energy, gradient, and semi-concavity**: `continuousEnergy`, `energyGrad`,
  `continuousEnergy_oneHotAssign_eq_mrfEnergy`, `isMinOn_continuousEnergy_add_iff_of_const`,
  `hasFDerivAt_continuousEnergy`, `hasGradientAt_continuousEnergy`, `lipschitz_energyGrad`,
  `isSemiConcaveOn_continuousEnergy`, `concaveOn_half_mul_norm_sq_sub_continuousEnergy`.
- **Vanilla Frank-Wolfe zero-gradient property**: `isMinOn_inner_stdSimplex_single`,
  `eq_single_of_isMinOn_inner_stdSimplex`, `isMinOn_inner_crfSimplex_oneHotAssign`,
  `strictMinChamber`, `simplexMinIndex`, `simplexLMO`, `hasFDerivAt_simplexLMO_zero`,
  `not_continuousAt_simplexLMO_of_tie`.

## Source correspondence

- `arXiv:2110.14759v2`, Section 2.1 (`sec:inference-in-CRFs`, `eq:mrf-distribution`,
  `eq:mrf-energy`, `eq:map-S`): discrete Gibbs distribution, energy, and MAP problem.
- `arXiv:2110.14759v2`, Sections 2.2–2.3 (`sec:continuous-relaxation`,
  `sec:frank-wolfe-for-map-inference`, `eq:energy-xi`, `eq:set-X`, `eq:energy-x`,
  `eq:vanilla-Frank-Wolfe`): continuous relaxation on the product simplex and vanilla Frank-Wolfe.
- `arXiv:2110.14759v2`, Sections 3.1–3.2 (`sec:smoothing-perspective`,
  `sec:regularized-energy-perspective`, `eq:direction-regularized`, `eq:composite`):
  constant-regularizer invariance on the discrete simplex and quadratic energy regularity.
- `arXiv:2110.14759v2`, Appendix C.1 (`sec:non-diff-vanilla-FW`, `eq:argmin`): piecewise-constancy
  and tie-boundary discontinuity of the simplex linear minimization oracle.
-/

public section

open Filter Set
open scoped Gradient NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2110_14759

/-! ### 1. Discrete MRF / CRF energy and MAP problem -/

section DiscreteMRF

variable {V S : Type*}

/-- Discrete MRF/CRF energy `e(σ)` for unary potentials `θ₁ : V → S → ℝ` and pairwise potentials
`θ₂ : V → V → S → S → ℝ` over finite node type `V` and label type `S`. Self-interactions `i = j`
are excluded and the factor `1 / 2` avoids double-counting ordered pairs `(i, j)`. -/
@[expose]
noncomputable def mrfEnergy [Fintype V] [DecidableEq V]
    (θ₁ : V → S → ℝ) (θ₂ : V → V → S → S → ℝ) (σ : V → S) : ℝ :=
  ∑ i : V, θ₁ i (σ i) +
    (1 / 2) * ∑ i : V, ∑ j : V, if i ≠ j then θ₂ i j (σ i) (σ j) else 0

/-- Definitional unfolding of `mrfEnergy`. -/
theorem mrfEnergy_def [Fintype V] [DecidableEq V]
    (θ₁ : V → S → ℝ) (θ₂ : V → V → S → S → ℝ) (σ : V → S) :
    mrfEnergy θ₁ θ₂ σ = ∑ i : V, θ₁ i (σ i) +
      (1 / 2) * ∑ i : V, ∑ j : V, if i ≠ j then θ₂ i j (σ i) (σ j) else 0 := rfl

/-- Partition function `Z = ∑ σ, exp (-e(σ))` normalizing the MRF/CRF distribution. -/
@[expose]
noncomputable def mrfPartition [Fintype V] [DecidableEq V] [Fintype S]
    (θ₁ : V → S → ℝ) (θ₂ : V → V → S → S → ℝ) : ℝ :=
  ∑ σ : V → S, Real.exp (-mrfEnergy θ₁ θ₂ σ)

/-- Definitional unfolding of `mrfPartition`. -/
theorem mrfPartition_def [Fintype V] [DecidableEq V] [Fintype S]
    (θ₁ : V → S → ℝ) (θ₂ : V → V → S → S → ℝ) :
    mrfPartition θ₁ θ₂ = ∑ σ : V → S, Real.exp (-mrfEnergy θ₁ θ₂ σ) := rfl

/-- The MRF/CRF partition function is strictly positive whenever `V → S` is nonempty. -/
theorem mrfPartition_pos [Fintype V] [DecidableEq V] [Fintype S] [Nonempty (V → S)]
    (θ₁ : V → S → ℝ) (θ₂ : V → V → S → S → ℝ) :
    0 < mrfPartition θ₁ θ₂ :=
  Finset.sum_pos (fun σ _ ↦ Real.exp_pos (-mrfEnergy θ₁ θ₂ σ)) Finset.univ_nonempty

/-- Normalized Gibbs probability distribution `p(σ) = exp (-e(σ)) / Z` of the MRF/CRF. -/
@[expose]
noncomputable def mrfDistribution [Fintype V] [DecidableEq V] [Fintype S]
    (θ₁ : V → S → ℝ) (θ₂ : V → V → S → S → ℝ) (σ : V → S) : ℝ :=
  Real.exp (-mrfEnergy θ₁ θ₂ σ) / mrfPartition θ₁ θ₂

/-- Definitional unfolding of `mrfDistribution`. -/
theorem mrfDistribution_def [Fintype V] [DecidableEq V] [Fintype S]
    (θ₁ : V → S → ℝ) (θ₂ : V → V → S → S → ℝ) (σ : V → S) :
    mrfDistribution θ₁ θ₂ σ = Real.exp (-mrfEnergy θ₁ θ₂ σ) / mrfPartition θ₁ θ₂ := rfl

/-- Gibbs probabilities are nonnegative. -/
theorem mrfDistribution_nonneg [Fintype V] [DecidableEq V] [Fintype S]
    (θ₁ : V → S → ℝ) (θ₂ : V → V → S → S → ℝ) (σ : V → S) :
    0 ≤ mrfDistribution θ₁ θ₂ σ :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)

/-- Gibbs probabilities are strictly positive at any assignment `σ`. -/
theorem mrfDistribution_pos [Fintype V] [DecidableEq V] [Fintype S]
    (θ₁ : V → S → ℝ) (θ₂ : V → V → S → S → ℝ) (σ : V → S) :
    0 < mrfDistribution θ₁ θ₂ σ := by
  have : Nonempty (V → S) := ⟨σ⟩
  exact div_pos (Real.exp_pos _) (mrfPartition_pos θ₁ θ₂)

/-- The Gibbs probabilities `mrfDistribution θ₁ θ₂` sum to `1`. -/
@[simp]
theorem sum_mrfDistribution_eq_one [Fintype V] [DecidableEq V] [Fintype S] [Nonempty (V → S)]
    (θ₁ : V → S → ℝ) (θ₂ : V → V → S → S → ℝ) :
    ∑ σ : V → S, mrfDistribution θ₁ θ₂ σ = 1 := by
  simp only [mrfDistribution_def, ← Finset.sum_div, ← mrfPartition_def]
  exact div_self (mrfPartition_pos θ₁ θ₂).ne'

/-- Predicate stating that `σ : V → S` is a discrete MAP (minimum-energy) assignment. -/
@[expose]
def IsDiscreteMAP [Fintype V] [DecidableEq V]
    (θ₁ : V → S → ℝ) (θ₂ : V → V → S → S → ℝ) (σ : V → S) : Prop :=
  IsMinOn (mrfEnergy θ₁ θ₂) Set.univ σ

/-- Definitional unfolding of `IsDiscreteMAP`. -/
theorem isDiscreteMAP_def [Fintype V] [DecidableEq V]
    (θ₁ : V → S → ℝ) (θ₂ : V → V → S → S → ℝ) (σ : V → S) :
    IsDiscreteMAP θ₁ θ₂ σ ↔ IsMinOn (mrfEnergy θ₁ θ₂) Set.univ σ := Iff.rfl

/-- Characterization of `IsDiscreteMAP` as minimizing `mrfEnergy` over all assignments. -/
@[simp, grind =]
theorem isDiscreteMAP_iff [Fintype V] [DecidableEq V]
    {θ₁ : V → S → ℝ} {θ₂ : V → V → S → S → ℝ} {σ : V → S} :
    IsDiscreteMAP θ₁ θ₂ σ ↔ ∀ τ : V → S, mrfEnergy θ₁ θ₂ σ ≤ mrfEnergy θ₁ θ₂ τ :=
  isMinOn_univ_iff

private lemma isMinOn_iff_isMaxOn_exp_neg_div {α : Type*} (e : α → ℝ) {s : Set α} {x : α}
    {Z : ℝ} (hZ : 0 < Z) :
    IsMinOn e s x ↔ IsMaxOn (fun y ↦ Real.exp (-e y) / Z) s x := by
  simp only [isMinOn_iff, isMaxOn_iff]
  refine forall₂_congr fun y _ ↦ ?_
  rw [div_le_div_iff_of_pos_right hZ, Real.exp_le_exp, neg_le_neg_iff]

/-- Equivalence between energy minimization (`argmin e(s)`) and MAP probability maximization
(`argmax p(s)`) for `p(s) = exp (-e(s)) / Z`. -/
theorem isMinOn_mrfEnergy_iff_isMaxOn_mrfDistribution [Fintype V] [DecidableEq V] [Fintype S]
    (θ₁ : V → S → ℝ) (θ₂ : V → V → S → S → ℝ) (σ : V → S) :
    IsMinOn (mrfEnergy θ₁ θ₂) Set.univ σ ↔ IsMaxOn (mrfDistribution θ₁ θ₂) Set.univ σ := by
  have : Nonempty (V → S) := ⟨σ⟩
  exact isMinOn_iff_isMaxOn_exp_neg_div (mrfEnergy θ₁ θ₂) (mrfPartition_pos θ₁ θ₂)

/-- An assignment is a discrete MAP solution iff it maximizes `mrfDistribution`. -/
theorem isDiscreteMAP_iff_isMaxOn_mrfDistribution [Fintype V] [DecidableEq V] [Fintype S]
    {θ₁ : V → S → ℝ} {θ₂ : V → V → S → S → ℝ} {σ : V → S} :
    IsDiscreteMAP θ₁ θ₂ σ ↔ IsMaxOn (mrfDistribution θ₁ θ₂) Set.univ σ :=
  isMinOn_mrfEnergy_iff_isMaxOn_mrfDistribution θ₁ θ₂ σ

/-- Unnormalized Gibbs factor `exp (-e(σ))` matches the product of unary and symmetric pairwise
potentials `φ₁`, `φ₂` under `θ = -log φ`. -/
theorem exp_neg_mrfEnergy_eq_prod_potentials [Fintype V] [LinearOrder V]
    {φ₁ : V → S → ℝ} {φ₂ : V → V → S → S → ℝ}
    (hφ₁ : ∀ i s, 0 < φ₁ i s) (hφ₂ : ∀ i j s t, i ≠ j → 0 < φ₂ i j s t)
    (hsym : ∀ i j s t, φ₂ i j s t = φ₂ j i t s) (σ : V → S) :
    Real.exp (-mrfEnergy (fun i s ↦ -Real.log (φ₁ i s))
      (fun i j s t ↦ -Real.log (φ₂ i j s t)) σ) =
      (∏ i : V, φ₁ i (σ i)) * ∏ i : V, ∏ j : V, if i < j then φ₂ i j (σ i) (σ j) else 1 := by
  let f : V → V → ℝ := fun i j ↦ -Real.log (φ₂ i j (σ i) (σ j))
  have hf_sym : ∀ i j, f i j = f j i := fun i j ↦ by simp [f, hsym]
  have hsum_split : ∑ i : V, ∑ j : V, (if i ≠ j then f i j else 0) =
      2 * ∑ i : V, ∑ j : V, if i < j then f i j else 0 := by
    have hsplit (i j : V) :
        (if i ≠ j then f i j else 0) =
          (if i < j then f i j else 0) + (if j < i then f j i else 0) := by
      rcases lt_trichotomy i j with hij | rfl | hij
      · simp [hij, hij.ne, hij.not_gt]
      · simp
      · simp [hij, hij.ne.symm, hij.not_gt, hf_sym i j]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j ↦ if j < i then f j i else 0), two_mul]
  have hlog_pair : -((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
      if i ≠ j then -Real.log (φ₂ i j (σ i) (σ j)) else 0) =
      ∑ i : V, ∑ j : V, if i < j then Real.log (φ₂ i j (σ i) (σ j)) else 0 := by
    have hneg : (∑ i : V, ∑ j : V, if i ≠ j then -Real.log (φ₂ i j (σ i) (σ j)) else 0) =
        -(2 * ∑ i : V, ∑ j : V, if i < j then Real.log (φ₂ i j (σ i) (σ j)) else 0) := by
      calc (∑ i : V, ∑ j : V, if i ≠ j then -Real.log (φ₂ i j (σ i) (σ j)) else 0)
          = ∑ i : V, ∑ j : V, if i ≠ j then f i j else 0 := rfl
        _ = 2 * ∑ i : V, ∑ j : V, if i < j then f i j else 0 := hsum_split
        _ = -(2 * ∑ i : V, ∑ j : V, if i < j then Real.log (φ₂ i j (σ i) (σ j)) else 0) := by
            rw [← mul_neg, ← Finset.sum_neg_distrib]
            refine congrArg (2 * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs <;> simp [f]
    rw [hneg, mul_neg, neg_neg, ← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul]
  have hlog : -mrfEnergy (fun i s ↦ -Real.log (φ₁ i s))
      (fun i j s t ↦ -Real.log (φ₂ i j s t)) σ =
      ∑ i : V, Real.log (φ₁ i (σ i)) +
        ∑ i : V, ∑ j : V, if i < j then Real.log (φ₂ i j (σ i) (σ j)) else 0 := by
    rw [mrfEnergy_def, neg_add, ← Finset.sum_neg_distrib]
    simp only [neg_neg]
    exact congrArg ((∑ i : V, Real.log (φ₁ i (σ i))) + ·) hlog_pair
  rw [hlog, Real.exp_add, Real.exp_sum, Real.exp_sum]
  congr 1
  · exact Finset.prod_congr rfl fun i _ ↦ Real.exp_log (hφ₁ i (σ i))
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · exact Real.exp_log (hφ₂ i j (σ i) (σ j) hij.ne)
    · simp

end DiscreteMRF

/-! ### 2. Continuous product simplex and discrete embeddings -/

section ProductSimplex

variable {V S : Type*}

/-- Node slice `x_i ∈ ℝ^S` extracted from a concatenated vector `x ∈ ℝ^{V × S}`. -/
@[expose]
def nodeSlice (x : EuclideanSpace ℝ (V × S)) (i : V) : EuclideanSpace ℝ S :=
  WithLp.toLp 2 (fun s ↦ x (i, s))

/-- Definitional unfolding of `nodeSlice`. -/
theorem nodeSlice_def (x : EuclideanSpace ℝ (V × S)) (i : V) :
    nodeSlice x i = WithLp.toLp 2 (fun s ↦ x (i, s)) := rfl

/-- Coordinate access for `nodeSlice`. -/
@[simp, grind =]
theorem nodeSlice_apply (x : EuclideanSpace ℝ (V × S)) (i : V) (s : S) :
    nodeSlice x i s = x (i, s) := rfl

/-- `nodeSlice` commutes with vector addition. -/
@[simp]
theorem nodeSlice_add (x y : EuclideanSpace ℝ (V × S)) (i : V) :
    nodeSlice (x + y) i = nodeSlice x i + nodeSlice y i := by
  ext s; rfl

/-- `nodeSlice` commutes with vector subtraction. -/
@[simp]
theorem nodeSlice_sub (x y : EuclideanSpace ℝ (V × S)) (i : V) :
    nodeSlice (x - y) i = nodeSlice x i - nodeSlice y i := by
  ext s; rfl

/-- `nodeSlice` commutes with scalar multiplication. -/
@[simp]
theorem nodeSlice_smul (c : ℝ) (x : EuclideanSpace ℝ (V × S)) (i : V) :
    nodeSlice (c • x) i = c • nodeSlice x i := by
  ext s; rfl

/-- `nodeSlice` sends `0` to `0`. -/
@[simp]
theorem nodeSlice_zero (i : V) : nodeSlice (0 : EuclideanSpace ℝ (V × S)) i = 0 := by
  ext s; rfl

/-- Each coordinate slice map `x ↦ nodeSlice x i` is continuous. -/
@[fun_prop, continuity]
theorem continuous_nodeSlice (i : V) :
    Continuous (fun x : EuclideanSpace ℝ (V × S) ↦ nodeSlice x i) :=
  (PiLp.continuous_toLp 2 (fun _ : S ↦ ℝ)).comp
    (continuous_pi fun s ↦ PiLp.continuous_apply 2 (fun _ : V × S ↦ ℝ) (i, s))

/-- Squared Euclidean norm decomposes as the sum of squared node-slice norms. -/
theorem norm_sq_eq_sum_nodeSlice [Fintype V] [Fintype S] (x : EuclideanSpace ℝ (V × S)) :
    ‖x‖ ^ 2 = ∑ i : V, ‖nodeSlice x i‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, nodeSlice_apply]

/-- Inner product decomposes as the sum of node-slice inner products. -/
theorem inner_eq_sum_nodeSlice [Fintype V] [Fintype S] (x y : EuclideanSpace ℝ (V × S)) :
    ⟪x, y⟫ = ∑ i : V, ⟪nodeSlice x i, nodeSlice y i⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type,
    nodeSlice_apply]

/-- Continuous product-simplex feasible set `X = {x ∈ ℝ^{V × S} | ∀ i, x_i ∈ Δ_S}`. -/
@[expose]
def crfSimplex (V S : Type*) [Fintype S] : Set (EuclideanSpace ℝ (V × S)) :=
  {x | ∀ i, nodeSlice x i ∈ Optimization.stdSimplex S}

/-- Definitional unfolding of `crfSimplex`. -/
theorem crfSimplex_def (V S : Type*) [Fintype S] :
    crfSimplex V S = {x | ∀ i, nodeSlice x i ∈ Optimization.stdSimplex S} := rfl

/-- Membership characterization for `crfSimplex`. -/
@[simp, grind =]
theorem mem_crfSimplex_iff [Fintype S] {x : EuclideanSpace ℝ (V × S)} :
    x ∈ crfSimplex V S ↔ ∀ i, nodeSlice x i ∈ Optimization.stdSimplex S := Iff.rfl

/-- Coordinatewise characterization of `crfSimplex` in terms of nonnegativity and unit slice sums.
-/
theorem mem_crfSimplex_iff_coords [Fintype S] {x : EuclideanSpace ℝ (V × S)} :
    x ∈ crfSimplex V S ↔ (∀ i s, 0 ≤ x (i, s)) ∧ ∀ i, ∑ s : S, x (i, s) = 1 := by
  simp only [mem_crfSimplex_iff, Optimization.mem_stdSimplex_iff, nodeSlice_apply, forall_and]

/-- `crfSimplex V S` is convex. -/
theorem convex_crfSimplex [Fintype S] : Convex ℝ (crfSimplex V S) := by
  intro x hx y hy a b ha hb hab i
  rw [nodeSlice_add, nodeSlice_smul, nodeSlice_smul]
  exact Optimization.convex_stdSimplex (hx i) (hy i) ha hb hab

/-- `crfSimplex V S` is closed. -/
theorem isClosed_crfSimplex [Fintype S] : IsClosed (crfSimplex V S) := by
  have hset : crfSimplex V S = ⋂ i : V, (fun x ↦ nodeSlice x i) ⁻¹' Optimization.stdSimplex S := by
    ext x; simp
  rw [hset]
  exact isClosed_iInter fun i ↦ Optimization.isClosed_stdSimplex.preimage (continuous_nodeSlice i)

private lemma norm_sq_le_one_of_mem_stdSimplex [Fintype S] {z : EuclideanSpace ℝ S}
    (hz : z ∈ Optimization.stdSimplex S) : ‖z‖ ^ 2 ≤ 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hle : ∀ s : S, z s ≤ 1 := fun s ↦ by
    calc z s ≤ ∑ t : S, z t := Finset.single_le_sum (fun t _ ↦ hz.1 t) (Finset.mem_univ s)
      _ = 1 := hz.2
  calc ∑ s : S, z s ^ 2 ≤ ∑ s : S, z s :=
        Finset.sum_le_sum fun s _ ↦ by nlinarith [hz.1 s, hle s]
    _ = 1 := hz.2

/-- Diameter bound on the standard simplex: `‖u - v‖ ^ 2 ≤ 2` for `u, v ∈ stdSimplex S`. -/
theorem norm_sub_sq_le_two_of_mem_stdSimplex [Fintype S] {u v : EuclideanSpace ℝ S}
    (hu : u ∈ Optimization.stdSimplex S) (hv : v ∈ Optimization.stdSimplex S) :
    ‖u - v‖ ^ 2 ≤ 2 := by
  have hu_sq : ‖u‖ ^ 2 ≤ 1 := norm_sq_le_one_of_mem_stdSimplex hu
  have hv_sq : ‖v‖ ^ 2 ≤ 1 := norm_sq_le_one_of_mem_stdSimplex hv
  have hinn : 0 ≤ ⟪u, v⟫ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (hv.1 s) (hu.1 s)
  rw [norm_sub_sq_real]
  linarith

/-- Squared norm bound `‖x‖ ^ 2 ≤ |V|` for all `x ∈ crfSimplex V S`. -/
theorem norm_sq_le_card_of_mem_crfSimplex [Fintype V] [Fintype S] {x : EuclideanSpace ℝ (V × S)}
    (hx : x ∈ crfSimplex V S) : ‖x‖ ^ 2 ≤ (Fintype.card V : ℝ) := by
  rw [norm_sq_eq_sum_nodeSlice]
  calc ∑ i : V, ‖nodeSlice x i‖ ^ 2 ≤ ∑ _i : V, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ norm_sq_le_one_of_mem_stdSimplex (hx i)
    _ = Fintype.card V := by simp

/-- Squared diameter bound `‖x - y‖ ^ 2 ≤ 2 * |V|` on `crfSimplex V S`. -/
theorem norm_sub_sq_le_of_mem_crfSimplex [Fintype V] [Fintype S]
    {x : EuclideanSpace ℝ (V × S)} (hx : x ∈ crfSimplex V S)
    {y : EuclideanSpace ℝ (V × S)} (hy : y ∈ crfSimplex V S) :
    ‖x - y‖ ^ 2 ≤ 2 * (Fintype.card V : ℝ) := by
  rw [norm_sq_eq_sum_nodeSlice]
  calc ∑ i : V, ‖nodeSlice (x - y) i‖ ^ 2
      = ∑ i : V, ‖nodeSlice x i - nodeSlice y i‖ ^ 2 := by simp_rw [nodeSlice_sub]
    _ ≤ ∑ _i : V, (2 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ norm_sub_sq_le_two_of_mem_stdSimplex (hx i) (hy i)
    _ = 2 * (Fintype.card V : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- `crfSimplex V S` is bounded. -/
theorem isBounded_crfSimplex [Finite V] [Fintype S] : Bornology.IsBounded (crfSimplex V S) := by
  let : Fintype V := Fintype.ofFinite V
  have hb : Bornology.IsBounded
      (Metric.closedBall (0 : EuclideanSpace ℝ (V × S)) √(Fintype.card V)) :=
    Metric.isBounded_closedBall
  refine hb.subset fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact Real.le_sqrt_of_sq_le (norm_sq_le_card_of_mem_crfSimplex hx)

/-- `crfSimplex V S` is compact. -/
theorem isCompact_crfSimplex [Finite V] [Fintype S] : IsCompact (crfSimplex V S) := by
  let : Fintype V := Fintype.ofFinite V
  exact Metric.isCompact_of_isClosed_isBounded isClosed_crfSimplex isBounded_crfSimplex

/-- One-hot indicator vector in `ℝ^{V × S}` encoding a discrete assignment `σ : V → S`. -/
@[expose]
def oneHotAssign [DecidableEq S] (σ : V → S) : EuclideanSpace ℝ (V × S) :=
  WithLp.toLp 2 (fun p ↦ if p.2 = σ p.1 then 1 else 0)

/-- Definitional unfolding of `oneHotAssign`. -/
theorem oneHotAssign_def [DecidableEq S] (σ : V → S) :
    oneHotAssign σ = WithLp.toLp 2 (fun p ↦ if p.2 = σ p.1 then 1 else 0) := rfl

/-- Coordinate access for `oneHotAssign`. -/
@[simp, grind =]
theorem oneHotAssign_apply [DecidableEq S] (σ : V → S) (i : V) (s : S) :
    oneHotAssign σ (i, s) = if s = σ i then 1 else 0 := rfl

/-- Each node slice of `oneHotAssign σ` is the standard basis vector `e_{σ i}`. -/
@[simp]
theorem nodeSlice_oneHotAssign [DecidableEq S] (σ : V → S) (i : V) :
    nodeSlice (oneHotAssign σ) i = EuclideanSpace.single (σ i) (1 : ℝ) := by
  ext s
  simp [EuclideanSpace.single, PiLp.single_apply]

/-- `oneHotAssign σ` belongs to `crfSimplex V S`. -/
theorem oneHotAssign_mem_crfSimplex [Fintype S] [DecidableEq S] (σ : V → S) :
    oneHotAssign σ ∈ crfSimplex V S := by
  rw [mem_crfSimplex_iff_coords]
  refine ⟨fun i s ↦ by dsimp; split_ifs <;> norm_num, fun i ↦ by simp⟩

/-- `crfSimplex V S` is nonempty when `V → S` is nonempty. -/
theorem crfSimplex_nonempty [Fintype S] [Nonempty (V → S)] :
    (crfSimplex V S).Nonempty := by
  classical
  exact ⟨oneHotAssign (Classical.arbitrary (V → S)), oneHotAssign_mem_crfSimplex _⟩

/-- Binary feasible set `X̄ = X ∩ {0, 1}^{V × S}` representing discrete assignments. -/
@[expose]
def discreteSimplex (V S : Type*) [Fintype S] : Set (EuclideanSpace ℝ (V × S)) :=
  {x ∈ crfSimplex V S | ∀ p, x p = 0 ∨ x p = 1}

/-- Definitional unfolding of `discreteSimplex`. -/
theorem discreteSimplex_def (V S : Type*) [Fintype S] :
    discreteSimplex V S = {x ∈ crfSimplex V S | ∀ p, x p = 0 ∨ x p = 1} := rfl

/-- Membership characterization for `discreteSimplex`. -/
@[simp, grind =]
theorem mem_discreteSimplex_iff [Fintype S] {x : EuclideanSpace ℝ (V × S)} :
    x ∈ discreteSimplex V S ↔ x ∈ crfSimplex V S ∧ ∀ p, x p = 0 ∨ x p = 1 := Iff.rfl

/-- `oneHotAssign σ` belongs to `discreteSimplex V S`. -/
theorem oneHotAssign_mem_discreteSimplex [Fintype S] [DecidableEq S] (σ : V → S) :
    oneHotAssign σ ∈ discreteSimplex V S := by
  refine ⟨oneHotAssign_mem_crfSimplex σ, fun p ↦ ?_⟩
  change (if p.2 = σ p.1 then (1 : ℝ) else 0) = 0 ∨
    (if p.2 = σ p.1 then (1 : ℝ) else 0) = 1
  split_ifs <;> simp

/-- `oneHotAssign` is injective. -/
theorem oneHotAssign_injective [DecidableEq S] :
    Function.Injective (oneHotAssign (V := V) (S := S)) := by
  intro σ τ h
  funext i
  have hi := congrFun (congrArg WithLp.ofLp h) (i, σ i)
  change oneHotAssign σ (i, σ i) = oneHotAssign τ (i, σ i) at hi
  simp only [oneHotAssign_apply, ↓reduceIte] at hi
  split_ifs at hi with heq
  · exact heq
  · norm_num at hi

/-- Elements of `discreteSimplex V S` are in exact bijection with assignments `σ : V → S`. -/
theorem mem_discreteSimplex_iff_exists_oneHotAssign [Fintype S] [DecidableEq S]
    {x : EuclideanSpace ℝ (V × S)} :
    x ∈ discreteSimplex V S ↔ ∃ σ : V → S, x = oneHotAssign σ := by
  refine ⟨fun ⟨hx_simp, hx_bin⟩ ↦ ?_, fun ⟨σ, hσ⟩ ↦ hσ ▸ oneHotAssign_mem_discreteSimplex σ⟩
  have hcoords := mem_crfSimplex_iff_coords.1 hx_simp
  have hex : ∀ i : V, ∃ s : S, x (i, s) = 1 := fun i ↦ by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ s : S, x (i, s) = 0 := fun s ↦ (hx_bin (i, s)).resolve_right (hnone s)
    have hsum : ∑ s : S, x (i, s) = 0 := Finset.sum_eq_zero fun s _ ↦ hzero s
    linarith [hcoords.2 i]
  choose σ hσ using hex
  refine ⟨σ, ?_⟩
  ext ⟨i, s⟩
  change x (i, s) = oneHotAssign σ (i, s)
  rw [oneHotAssign_apply]
  split_ifs with hs
  · rw [hs, hσ i]
  · have hsum_le : x (i, s) + x (i, σ i) ≤ ∑ t : S, x (i, t) := by
      have hsub : ({s, σ i} : Finset S) ⊆ Finset.univ := Finset.subset_univ _
      simpa [Finset.sum_pair hs] using
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦ hcoords.1 i t
    have hle0 : x (i, s) ≤ 0 := by linarith [hcoords.2 i, hσ i]
    exact le_antisymm hle0 (hcoords.1 i s)

end ProductSimplex

/-! ### 3. Continuous energy `E(x)`, discrete equivalence, gradient, and semi-concavity -/

section ContinuousEnergy

variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]

/-- Continuous quadratic CRF energy `E(x) = (1 / 2) * ⟪x, P x⟫ + ⟪u, x⟫`. -/
@[expose]
noncomputable def continuousEnergy (P : Matrix (V × S) (V × S) ℝ)
    (u x : EuclideanSpace ℝ (V × S)) : ℝ :=
  (1 / 2) * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) P x⟫ + ⟪u, x⟫

/-- Definitional unfolding of `continuousEnergy`. -/
theorem continuousEnergy_def (P : Matrix (V × S) (V × S) ℝ)
    (u x : EuclideanSpace ℝ (V × S)) :
    continuousEnergy P u x =
      (1 / 2) * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) P x⟫ + ⟪u, x⟫ := rfl

/-- Gradient `∇E(x) = P x + u` of the continuous CRF energy when `P` is symmetric. -/
@[expose]
noncomputable def energyGrad (P : Matrix (V × S) (V × S) ℝ)
    (u x : EuclideanSpace ℝ (V × S)) : EuclideanSpace ℝ (V × S) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) P x + u

/-- Definitional unfolding of `energyGrad`. -/
theorem energyGrad_def (P : Matrix (V × S) (V × S) ℝ) (u x : EuclideanSpace ℝ (V × S)) :
    energyGrad P u x = Matrix.toEuclideanCLM (𝕜 := ℝ) P x + u := rfl

/-- Coordinate expression of `energyGrad P u x`. -/
@[simp, grind =]
theorem energyGrad_apply (P : Matrix (V × S) (V × S) ℝ)
    (u x : EuclideanSpace ℝ (V × S)) (p : V × S) :
    energyGrad P u x p = ∑ q : V × S, P p q * x q + u p := by
  rw [energyGrad_def, PiLp.add_apply]
  have hmul : Matrix.toEuclideanCLM (𝕜 := ℝ) P x p = ∑ q : V × S, P p q * x q := by
    have h := congrFun (Matrix.ofLp_toEuclideanCLM P x) p
    exact h
  rw [hmul]

/-- Coordinate block expansion of `continuousEnergy` into unary slices and pairwise blocks. -/
theorem continuousEnergy_eq_sum_blocks (P : Matrix (V × S) (V × S) ℝ)
    (u x : EuclideanSpace ℝ (V × S)) :
    continuousEnergy P u x =
      ∑ i : V, ⟪nodeSlice u i, nodeSlice x i⟫ +
        (1 / 2) * ∑ i : V, ∑ j : V, ∑ s : S, ∑ t : S, x (i, s) * P (i, s) (j, t) * x (j, t) := by
  rw [continuousEnergy_def, add_comm, Matrix.inner_toEuclideanCLM, inner_eq_sum_nodeSlice]
  congr 2
  rw [dotProduct]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦
    Finset.sum_congr rfl fun t _ ↦ ?_
  change x (i, s) * (P (i, s) (j, t) * x (j, t)) = x (i, s) * P (i, s) (j, t) * x (j, t)
  ring

/-- Exact identity between the continuous relaxation evaluated at `oneHotAssign σ` and the
discrete MRF energy `mrfEnergy θ₁ θ₂ σ` when `P` has zero diagonal blocks and matches `θ₂`
off-diagonally. -/
theorem continuousEnergy_oneHotAssign_eq_mrfEnergy
    {P : Matrix (V × S) (V × S) ℝ} {u : EuclideanSpace ℝ (V × S)}
    {θ₁ : V → S → ℝ} {θ₂ : V → V → S → S → ℝ}
    (hP_diag : ∀ i s t, P (i, s) (i, t) = 0)
    (hP_off : ∀ i j, i ≠ j → ∀ s t, P (i, s) (j, t) = θ₂ i j s t)
    (hu : ∀ i s, u (i, s) = θ₁ i s) (σ : V → S) :
    continuousEnergy P u (oneHotAssign σ) = mrfEnergy θ₁ θ₂ σ := by
  rw [continuousEnergy_eq_sum_blocks, mrfEnergy_def]
  have h1 : ∑ i : V, ⟪nodeSlice u i, nodeSlice (oneHotAssign σ) i⟫ = ∑ i : V, θ₁ i (σ i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [nodeSlice_oneHotAssign, EuclideanSpace.inner_single_right, conj_trivial, one_mul,
      nodeSlice_apply, hu i (σ i)]
  have h2 : (∑ i : V, ∑ j : V, ∑ s : S, ∑ t : S,
      oneHotAssign σ (i, s) * P (i, s) (j, t) * oneHotAssign σ (j, t)) =
      ∑ i : V, ∑ j : V, if i ≠ j then θ₂ i j (σ i) (σ j) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hs : ∀ s : S,
        (∑ t : S, oneHotAssign σ (i, s) * P (i, s) (j, t) * oneHotAssign σ (j, t)) =
          oneHotAssign σ (i, s) * P (i, s) (j, σ j) := fun s ↦ by
      simp [oneHotAssign_apply]
    simp_rw [hs]
    have hsum : (∑ s : S, oneHotAssign σ (i, s) * P (i, s) (j, σ j)) = P (i, σ i) (j, σ j) := by
      simp [oneHotAssign_apply]
    rw [hsum]
    by_cases hij : i = j
    · subst hij; simp [hP_diag]
    · simp [hij, hP_off i j hij]
  rw [h1, h2]

/-- Equivalence between discrete MAP inference and minimization of `continuousEnergy` over
`discreteSimplex V S`. -/
theorem isMinOn_continuousEnergy_discreteSimplex_iff
    {P : Matrix (V × S) (V × S) ℝ} {u : EuclideanSpace ℝ (V × S)}
    {θ₁ : V → S → ℝ} {θ₂ : V → V → S → S → ℝ}
    (hP_diag : ∀ i s t, P (i, s) (i, t) = 0)
    (hP_off : ∀ i j, i ≠ j → ∀ s t, P (i, s) (j, t) = θ₂ i j s t)
    (hu : ∀ i s, u (i, s) = θ₁ i s) (σ : V → S) :
    IsMinOn (continuousEnergy P u) (discreteSimplex V S) (oneHotAssign σ) ↔
      IsDiscreteMAP θ₁ θ₂ σ := by
  simp only [isMinOn_iff, mem_discreteSimplex_iff_exists_oneHotAssign, isDiscreteMAP_iff]
  constructor
  · intro h τ
    have hle := h (oneHotAssign τ) ⟨τ, rfl⟩
    rwa [continuousEnergy_oneHotAssign_eq_mrfEnergy hP_diag hP_off hu σ,
      continuousEnergy_oneHotAssign_eq_mrfEnergy hP_diag hP_off hu τ] at hle
  · rintro h y ⟨τ, rfl⟩
    rw [continuousEnergy_oneHotAssign_eq_mrfEnergy hP_diag hP_off hu σ,
      continuousEnergy_oneHotAssign_eq_mrfEnergy hP_diag hP_off hu τ]
    exact h τ

/-- Constant-regularizer invariance on `discreteSimplex V S`: adding a regularizer `r` that is
constant on `discreteSimplex V S` preserves minimizers on `discreteSimplex V S`. -/
theorem isMinOn_continuousEnergy_add_iff_of_const (P : Matrix (V × S) (V × S) ℝ)
    (u : EuclideanSpace ℝ (V × S)) {r : EuclideanSpace ℝ (V × S) → ℝ}
    (hr : ∀ y ∈ discreteSimplex V S, ∀ z ∈ discreteSimplex V S, r y = r z)
    {x : EuclideanSpace ℝ (V × S)} (hx : x ∈ discreteSimplex V S) :
    IsMinOn (fun y ↦ continuousEnergy P u y + r y) (discreteSimplex V S) x ↔
      IsMinOn (continuousEnergy P u) (discreteSimplex V S) x := by
  simp only [isMinOn_iff]
  refine forall₂_congr fun y hy ↦ ?_
  rw [hr y hy x hx, add_le_add_iff_right]

private lemma adjoint_toEuclideanCLM_eq_self {P : Matrix (V × S) (V × S) ℝ} (hP : P.IsSymm) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) P).adjoint = Matrix.toEuclideanCLM (𝕜 := ℝ) P := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hP.eq]

/-- Exact Fréchet derivative of `continuousEnergy P u` at `x` when `P` is symmetric. -/
theorem hasFDerivAt_continuousEnergy (P : Matrix (V × S) (V × S) ℝ) (u x : EuclideanSpace ℝ (V × S))
    (hP : P.IsSymm) :
    HasFDerivAt (continuousEnergy P u) (innerSL ℝ (energyGrad P u x)) x := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) P
  have hquad : HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * ⟪y, T y⟫) (innerSL ℝ (T x)) x := by
    have hinner := (hasFDerivAt_id x).inner ℝ T.hasFDerivAt
    have hm := hinner.const_mul (1 / 2 : ℝ)
    refine hm.congr_fderiv ?_
    ext v
    have hadj : ⟪x, T v⟫ = ⟪T x, v⟫ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_toEuclideanCLM_eq_self hP]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, smul_eq_mul]
    rw [id_eq, hadj, real_inner_comm v (T x)]
    ring
  have hlin : HasFDerivAt (fun y ↦ ⟪u, y⟫) (innerSL ℝ u) x :=
    (innerSL ℝ u).hasFDerivAt
  have hsum := hquad.add hlin
  refine hsum.congr_fderiv ?_
  ext v
  simp [energyGrad_def, T]

/-- Exact gradient of `continuousEnergy P u` at `x` when `P` is symmetric. -/
theorem hasGradientAt_continuousEnergy (P : Matrix (V × S) (V × S) ℝ)
    (u x : EuclideanSpace ℝ (V × S)) (hP : P.IsSymm) :
    HasGradientAt (continuousEnergy P u) (energyGrad P u x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hasFDerivAt_continuousEnergy P u x hP

/-- The Mathlib gradient `∇ (continuousEnergy P u)` equals `energyGrad P u`. -/
theorem gradient_continuousEnergy (P : Matrix (V × S) (V × S) ℝ) (u : EuclideanSpace ℝ (V × S))
    (hP : P.IsSymm) :
    ∇ (continuousEnergy P u) = energyGrad P u :=
  gradient_eq fun x ↦ hasGradientAt_continuousEnergy P u x hP

/-- Global `‖Matrix.toEuclideanCLM P‖`-Lipschitz gradient bound for `energyGrad P u`. -/
theorem lipschitz_energyGrad (P : Matrix (V × S) (V × S) ℝ) (u x y : EuclideanSpace ℝ (V × S)) :
    ‖energyGrad P u x - energyGrad P u y‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P‖ * ‖x - y‖ := by
  have hsub : energyGrad P u x - energyGrad P u y = Matrix.toEuclideanCLM (𝕜 := ℝ) P (x - y) := by
    simp only [energyGrad_def, add_sub_add_right_eq_sub, map_sub]
  rw [hsub]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) P).le_opNorm (x - y)

/-- `continuousEnergy P u` is `‖Matrix.toEuclideanCLM P‖`-semi-concave on `Set.univ` when `P` is
symmetric. -/
theorem isSemiConcaveOn_continuousEnergy (P : Matrix (V × S) (V × S) ℝ)
    (u : EuclideanSpace ℝ (V × S)) (hP : P.IsSymm) :
    TauCeti.IsSemiConcaveOn ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P‖ Set.univ (continuousEnergy P u) := by
  have hdiff : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (V × S))),
      DifferentiableAt ℝ (continuousEnergy P u) x := fun x _ ↦
    (hasFDerivAt_continuousEnergy P u x hP).differentiableAt
  have hlip : LipschitzOnWith ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P‖₊
      (∇ (continuousEnergy P u)) Set.univ := by
    rw [gradient_continuousEnergy P u hP]
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    simpa only [dist_eq_norm, coe_nnNorm] using lipschitz_energyGrad P u x y
  simpa only [coe_nnNorm] using
    TauCeti.isSemiConcaveOn_of_lipschitzOnWith_gradient convex_univ hdiff hlip

/-- Quadratic shift `x ↦ E(x) - (‖P‖₂ / 2) * ‖x‖ ^ 2` is globally concave on `Set.univ`. -/
theorem concaveOn_half_mul_norm_sq_sub_continuousEnergy (P : Matrix (V × S) (V × S) ℝ)
    (u : EuclideanSpace ℝ (V × S)) (hP : P.IsSymm) :
    ConcaveOn ℝ Set.univ (fun x ↦
      continuousEnergy P u x - (‖Matrix.toEuclideanCLM (𝕜 := ℝ) P‖ / 2) * ‖x‖ ^ 2) := by
  have hconv := (isSemiConcaveOn_continuousEnergy P u hP).convexOn_half_mul_norm_sq_sub convex_univ
  rw [← neg_concaveOn_iff] at hconv
  refine hconv.congr fun x _ ↦ ?_
  simp only [Pi.neg_apply, neg_sub]

end ContinuousEnergy

/-! ### 4. Vanilla Frank-Wolfe zero-gradient property (Appendix C.1, `sec:non-diff-vanilla-FW`) -/

section VanillaFWZeroGrad

variable {V S : Type*}

/-- Any coordinate minimizer `sStar` of `b` yields an optimal vertex `EuclideanSpace.single sStar 1`
for minimizing `z ↦ ⟪b, z⟫` over `Optimization.stdSimplex S`. -/
theorem isMinOn_inner_stdSimplex_single [Fintype S] [DecidableEq S]
    (b : EuclideanSpace ℝ S) {sStar : S} (hsStar : ∀ t : S, b sStar ≤ b t) :
    IsMinOn (fun z ↦ ⟪b, z⟫) (Optimization.stdSimplex S) (EuclideanSpace.single sStar (1 : ℝ)) := by
  rw [isMinOn_iff]
  intro z hz
  rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul, PiLp.inner_apply]
  calc b sStar = b sStar * ∑ s : S, z s := by rw [hz.2, mul_one]
    _ = ∑ s : S, b sStar * z s := Finset.mul_sum _ _ _
    _ ≤ ∑ s : S, z s * b s := by
      refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [mul_comm (z s) (b s)]
      exact mul_le_mul_of_nonneg_right (hsStar s) (hz.1 s)

/-- Product-simplex LP reduction: choosing a coordinatewise minimum label `σ i` of `nodeSlice c i`
at every node `i : V` yields a global minimizer `oneHotAssign σ` of `p ↦ ⟪c, p⟫` over
`crfSimplex V S`. -/
theorem isMinOn_inner_crfSimplex_oneHotAssign [Fintype V] [Fintype S] [DecidableEq S]
    (c : EuclideanSpace ℝ (V × S)) (σ : V → S) (hσ : ∀ i : V, ∀ t : S, c (i, σ i) ≤ c (i, t)) :
    IsMinOn (fun p ↦ ⟪c, p⟫) (crfSimplex V S) (oneHotAssign σ) := by
  rw [isMinOn_iff]
  intro p hp
  rw [inner_eq_sum_nodeSlice, inner_eq_sum_nodeSlice]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [nodeSlice_oneHotAssign]
  exact isMinOn_inner_stdSimplex_single (nodeSlice c i) (hσ i) (hp i)

/-- Strict uniqueness of the simplex LP minimizer: if `b sStar < b t` for all `t ≠ sStar`, then
`EuclideanSpace.single sStar 1` is the unique minimizer of `z ↦ ⟪b, z⟫` on `stdSimplex S`. -/
theorem eq_single_of_isMinOn_inner_stdSimplex [Fintype S] [DecidableEq S]
    {b : EuclideanSpace ℝ S} {sStar : S} (hstrict : ∀ t : S, t ≠ sStar → b sStar < b t)
    {z : EuclideanSpace ℝ S} (hz : z ∈ Optimization.stdSimplex S)
    (hmin : IsMinOn (fun w ↦ ⟪b, w⟫) (Optimization.stdSimplex S) z) :
    z = EuclideanSpace.single sStar (1 : ℝ) := by
  have hsingle_mem : EuclideanSpace.single sStar (1 : ℝ) ∈ Optimization.stdSimplex S := by
    refine ⟨fun t ↦ ?_, by simp [EuclideanSpace.single, PiLp.single_apply]⟩
    simp only [EuclideanSpace.single, PiLp.single_apply]
    split_ifs <;> norm_num
  have hle : ⟪b, z⟫ ≤ b sStar := by
    have h := isMinOn_iff.1 hmin _ hsingle_mem
    rwa [EuclideanSpace.inner_single_right, conj_trivial, one_mul] at h
  have hdiff : ∑ t : S, (b t - b sStar) * z t ≤ 0 := by
    have hid : ∑ t : S, (b t - b sStar) * z t = ⟪b, z⟫ - b sStar := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hz.2, mul_one,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      congr 1
      refine Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
    linarith
  have hterm_nonneg : ∀ t ∈ Finset.univ, 0 ≤ (b t - b sStar) * z t := fun t _ ↦ by
    by_cases ht : t = sStar
    · subst ht; simp
    · exact mul_nonneg (sub_nonneg.2 (hstrict t ht).le) (hz.1 t)
  have hterm_zero : ∀ t ∈ Finset.univ, (b t - b sStar) * z t = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).1
      (le_antisymm hdiff (Finset.sum_nonneg hterm_nonneg))
  have hz_off : ∀ t : S, t ≠ sStar → z t = 0 := fun t ht ↦ by
    have h0 := hterm_zero t (Finset.mem_univ t)
    exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 (hstrict t ht).ne')
  have hz_on : z sStar = 1 := by
    have hsum := hz.2
    rw [← Finset.add_sum_erase Finset.univ (fun t ↦ z t) (Finset.mem_univ sStar)] at hsum
    have hrest : ∑ t ∈ Finset.univ.erase sStar, z t = 0 :=
      Finset.sum_eq_zero fun t ht ↦ hz_off t (Finset.ne_of_mem_erase ht)
    linarith
  ext t
  change z t = EuclideanSpace.single sStar (1 : ℝ) t
  simp only [EuclideanSpace.single, PiLp.single_apply]
  split_ifs with ht
  · rw [ht, hz_on]
  · exact hz_off t ht

/-- Open chamber `U_{s*} = {b | ∀ t ≠ sStar, b sStar < b t}` where `sStar` is the unique minimal
coordinate of `b`. -/
@[expose]
def strictMinChamber (sStar : S) : Set (EuclideanSpace ℝ S) :=
  {b | ∀ t : S, t ≠ sStar → b sStar < b t}

/-- Definitional unfolding of `strictMinChamber`. -/
theorem strictMinChamber_def (sStar : S) :
    strictMinChamber sStar = {b | ∀ t : S, t ≠ sStar → b sStar < b t} := rfl

/-- Membership characterization for `strictMinChamber`. -/
@[simp, grind =]
theorem mem_strictMinChamber_iff {sStar : S} {b : EuclideanSpace ℝ S} :
    b ∈ strictMinChamber sStar ↔ ∀ t : S, t ≠ sStar → b sStar < b t := Iff.rfl

/-- Each `strictMinChamber sStar` is open in `EuclideanSpace ℝ S`. -/
theorem isOpen_strictMinChamber [Finite S] (sStar : S) :
    IsOpen (strictMinChamber sStar : Set (EuclideanSpace ℝ S)) := by
  have heq : (strictMinChamber sStar : Set (EuclideanSpace ℝ S)) =
      ⋂ t ∈ ({t : S | t ≠ sStar} : Set S), {b : EuclideanSpace ℝ S | b sStar < b t} := by
    ext b; simp
  rw [heq]
  exact (Set.toFinite _).isOpen_biInter fun t _ ↦
    isOpen_lt (PiLp.continuous_apply 2 (fun _ : S ↦ ℝ) sStar)
      (PiLp.continuous_apply 2 (fun _ : S ↦ ℝ) t)

/-- Canonical chosen minimum-coordinate index of `b : EuclideanSpace ℝ S`. -/
@[expose]
noncomputable def simplexMinIndex [Fintype S] [Nonempty S] (b : EuclideanSpace ℝ S) : S :=
  (Finset.univ.exists_min_image (fun s : S ↦ b s) Finset.univ_nonempty).choose

/-- Definitional unfolding of `simplexMinIndex`. -/
theorem simplexMinIndex_def [Fintype S] [Nonempty S] (b : EuclideanSpace ℝ S) :
    simplexMinIndex b =
      (Finset.univ.exists_min_image (fun s : S ↦ b s) Finset.univ_nonempty).choose := rfl

/-- `simplexMinIndex b` minimizes the coordinates of `b`. -/
theorem apply_simplexMinIndex_le [Fintype S] [Nonempty S] (b : EuclideanSpace ℝ S) (t : S) :
    b (simplexMinIndex b) ≤ b t :=
  (Finset.univ.exists_min_image (fun s : S ↦ b s) Finset.univ_nonempty).choose_spec.2
    t (Finset.mem_univ t)

/-- Canonical simplex linear minimization oracle `simplexLMO b = e_{s*}`. -/
@[expose]
noncomputable def simplexLMO [Fintype S] [DecidableEq S] [Nonempty S]
    (b : EuclideanSpace ℝ S) : EuclideanSpace ℝ S :=
  EuclideanSpace.single (simplexMinIndex b) (1 : ℝ)

/-- Definitional unfolding of `simplexLMO`. -/
theorem simplexLMO_def [Fintype S] [DecidableEq S] [Nonempty S] (b : EuclideanSpace ℝ S) :
    simplexLMO b = EuclideanSpace.single (simplexMinIndex b) (1 : ℝ) := rfl

/-- Coordinate access for `simplexLMO`. -/
@[simp, grind =]
theorem simplexLMO_apply [Fintype S] [DecidableEq S] [Nonempty S]
    (b : EuclideanSpace ℝ S) (t : S) :
    simplexLMO b t = if simplexMinIndex b = t then 1 else 0 := by
  simp only [simplexLMO_def, EuclideanSpace.single, PiLp.single_apply, eq_comm]

/-- `simplexLMO b` belongs to `Optimization.stdSimplex S`. -/
theorem simplexLMO_mem_stdSimplex [Fintype S] [DecidableEq S] [Nonempty S]
    (b : EuclideanSpace ℝ S) : simplexLMO b ∈ Optimization.stdSimplex S := by
  refine ⟨fun t ↦ ?_, by simp⟩
  rw [simplexLMO_apply]
  split_ifs <;> norm_num

/-- `simplexLMO b` minimizes `z ↦ ⟪b, z⟫` over `Optimization.stdSimplex S`. -/
theorem isMinOn_inner_stdSimplex_simplexLMO [Fintype S] [DecidableEq S] [Nonempty S]
    (b : EuclideanSpace ℝ S) :
    IsMinOn (fun z ↦ ⟪b, z⟫) (Optimization.stdSimplex S) (simplexLMO b) :=
  isMinOn_inner_stdSimplex_single b (apply_simplexMinIndex_le b)

/-- Any simplex LP minimizer map agrees with `EuclideanSpace.single sStar 1` on the open chamber
`strictMinChamber sStar`. -/
theorem eq_single_on_strictMinChamber_of_isMinOn [Fintype S] [DecidableEq S]
    {L : EuclideanSpace ℝ S → EuclideanSpace ℝ S}
    (hL_mem : ∀ b, L b ∈ Optimization.stdSimplex S)
    (hL_min : ∀ b, IsMinOn (fun z ↦ ⟪b, z⟫) (Optimization.stdSimplex S) (L b))
    {sStar : S} {b : EuclideanSpace ℝ S} (hb : b ∈ strictMinChamber sStar) :
    L b = EuclideanSpace.single sStar (1 : ℝ) :=
  eq_single_of_isMinOn_inner_stdSimplex hb (hL_mem b) (hL_min b)

/-- On `strictMinChamber sStar`, `simplexLMO` is constant and equal to `e_{s*}`. -/
theorem simplexLMO_eq_single_of_mem_strictMinChamber [Fintype S] [DecidableEq S] [Nonempty S]
    {sStar : S} {b : EuclideanSpace ℝ S} (hb : b ∈ strictMinChamber sStar) :
    simplexLMO b = EuclideanSpace.single sStar (1 : ℝ) :=
  eq_single_on_strictMinChamber_of_isMinOn simplexLMO_mem_stdSimplex
    isMinOn_inner_stdSimplex_simplexLMO hb

/-- Zero-gradient property on open chambers: any simplex LP minimizer selector `L` is locally
constant with zero Fréchet derivative throughout every `strictMinChamber sStar`. -/
theorem hasFDerivAt_zero_of_mem_strictMinChamber [Fintype S]
    {L : EuclideanSpace ℝ S → EuclideanSpace ℝ S}
    (hL_mem : ∀ b, L b ∈ Optimization.stdSimplex S)
    (hL_min : ∀ b, IsMinOn (fun z ↦ ⟪b, z⟫) (Optimization.stdSimplex S) (L b))
    {sStar : S} {b : EuclideanSpace ℝ S} (hb : b ∈ strictMinChamber sStar) :
    HasFDerivAt L (0 : EuclideanSpace ℝ S →L[ℝ] EuclideanSpace ℝ S) b := by
  classical
  have hev : L =ᶠ[𝓝 b] fun _ ↦ EuclideanSpace.single sStar (1 : ℝ) := by
    filter_upwards [(isOpen_strictMinChamber sStar).mem_nhds hb] with y hy
    exact eq_single_on_strictMinChamber_of_isMinOn hL_mem hL_min hy
  exact (hasFDerivAt_const (EuclideanSpace.single sStar (1 : ℝ)) b).congr_of_eventuallyEq hev

/-- `simplexLMO` has zero Fréchet derivative on every open chamber `strictMinChamber sStar`. -/
theorem hasFDerivAt_simplexLMO_zero [Fintype S] [DecidableEq S] [Nonempty S]
    {sStar : S} {b : EuclideanSpace ℝ S} (hb : b ∈ strictMinChamber sStar) :
    HasFDerivAt (simplexLMO (S := S)) (0 : EuclideanSpace ℝ S →L[ℝ] EuclideanSpace ℝ S) b :=
  hasFDerivAt_zero_of_mem_strictMinChamber simplexLMO_mem_stdSimplex
    isMinOn_inner_stdSimplex_simplexLMO hb

private lemma sub_pos_smul_single_mem_strictMinChamber [DecidableEq S]
    {b : EuclideanSpace ℝ S} {s' : S} (hs' : ∀ t : S, b s' ≤ b t) {ε : ℝ} (hε : 0 < ε) :
    b - ε • EuclideanSpace.single s' (1 : ℝ) ∈ strictMinChamber s' := by
  intro t ht
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
    PiLp.single_apply, ↓reduceIte, mul_one, ht, ↓reduceIte, mul_zero, sub_zero]
  linarith [hs' t]

/-- Discontinuity on boundary ties: at any `b` where two distinct minimal coordinates `s₁ ≠ s₂`
tie, every simplex LP minimizer selector `L` fails to be continuous (and hence is
non-differentiable) at `b`. -/
theorem not_continuousAt_of_isMinOn_stdSimplex_tie [Fintype S]
    {L : EuclideanSpace ℝ S → EuclideanSpace ℝ S}
    (hL_mem : ∀ c, L c ∈ Optimization.stdSimplex S)
    (hL_min : ∀ c, IsMinOn (fun z ↦ ⟪c, z⟫) (Optimization.stdSimplex S) (L c))
    {b : EuclideanSpace ℝ S} {s₁ s₂ : S} (hne : s₁ ≠ s₂)
    (hmin₁ : ∀ t : S, b s₁ ≤ b t) (htie : b s₁ = b s₂) :
    ¬ ContinuousAt L b := by
  classical
  intro hcont
  have hmin₂ : ∀ t : S, b s₂ ≤ b t := fun t ↦ htie ▸ hmin₁ t
  have hpick : ∃ s' : S, (∀ t : S, b s' ≤ b t) ∧ L b ≠ EuclideanSpace.single s' (1 : ℝ) := by
    by_cases h1 : L b = EuclideanSpace.single s₁ (1 : ℝ)
    · refine ⟨s₂, hmin₂, fun h2 ↦ hne ?_⟩
      have heq : EuclideanSpace.single s₁ (1 : ℝ) = EuclideanSpace.single s₂ (1 : ℝ) :=
        h1.symm.trans h2
      have hcoord := congrArg (fun v : EuclideanSpace ℝ S ↦ v s₁) heq
      simp only [EuclideanSpace.single, PiLp.single_apply, ↓reduceIte] at hcoord
      split_ifs at hcoord with hs
      · exact hs
      · norm_num at hcoord
    · exact ⟨s₁, hmin₁, h1⟩
  obtain ⟨s', hs', hne_L⟩ := hpick
  have hpath : Tendsto (fun t : ℝ ↦ b - t • EuclideanSpace.single s' (1 : ℝ)) (𝓝[>] 0) (𝓝 b) := by
    have hcont_path : Continuous (fun t : ℝ ↦ b - t • EuclideanSpace.single s' (1 : ℝ)) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    simpa using (hcont_path.tendsto' 0 b (by simp)).mono_left nhdsWithin_le_nhds
  have hev : (fun t : ℝ ↦ L (b - t • EuclideanSpace.single s' (1 : ℝ))) =ᶠ[𝓝[>] (0 : ℝ)]
      fun _ ↦ EuclideanSpace.single s' (1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact eq_single_on_strictMinChamber_of_isMinOn hL_mem hL_min
      (sub_pos_smul_single_mem_strictMinChamber hs' ht)
  exact hne_L (tendsto_nhds_unique ((hcont.tendsto.comp hpath).congr' hev) tendsto_const_nhds)

/-- `simplexLMO` is discontinuous (hence non-differentiable) at every boundary tie point `b`. -/
theorem not_continuousAt_simplexLMO_of_tie [Fintype S] [DecidableEq S] [Nonempty S]
    {b : EuclideanSpace ℝ S} {s₁ s₂ : S} (hne : s₁ ≠ s₂)
    (hmin₁ : ∀ t : S, b s₁ ≤ b t) (htie : b s₁ = b s₂) :
    ¬ ContinuousAt (simplexLMO (S := S)) b :=
  not_continuousAt_of_isMinOn_stdSimplex_tie simplexLMO_mem_stdSimplex
    isMinOn_inner_stdSimplex_simplexLMO hne hmin₁ htie

/-- When `2 ≤ |S|`, `simplexLMO` is discontinuous at `0`. -/
theorem not_continuousAt_simplexLMO_zero [Fintype S] [DecidableEq S] [Nonempty S]
    (hcard : 2 ≤ Fintype.card S) :
    ¬ ContinuousAt (simplexLMO (S := S)) (0 : EuclideanSpace ℝ S) := by
  have : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨s₁, s₂, hne⟩ := exists_pair_ne S
  exact not_continuousAt_simplexLMO_of_tie (b := (0 : EuclideanSpace ℝ S)) hne (fun _ ↦ le_rfl) rfl

end VanillaFWZeroGrad

end Papers.arxiv_2110_14759
