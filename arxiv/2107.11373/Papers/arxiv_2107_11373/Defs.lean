/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenan Fan, Huang Fang, Michael P.
   Friedlander, "Cardinality-constrained structured data-fitting problems", arXiv:2107.11373v2
   (2021-07-23), https://arxiv.org/abs/2107.11373. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.Convex.AtomicGauge
public import PaperLib.Analysis.Convex.ConjugateSmoothness
public import PaperLib.Analysis.Convex.SublevelPerspective

/-!
# Problem Formulations, Weak Duality, and Polyhedral Essential Cones

Core definitions, optimization formulations, weak duality, induced atomic operator norms,
atom-identification tolerances, polyhedral essential cones/spans, `δ`-nondegeneracy, and reduced
recovery optimality for cardinality-constrained structured data-fitting problems.

## Main declarations

* **Feasibility and primal formulations**: `Papers.arxiv_2107_11373.IsMainFeasible`,
  `Papers.arxiv_2107_11373.isMainFeasible_def`,
  `Papers.arxiv_2107_11373.IsMainFeasible.of_mem_cone_card`,
  `Papers.arxiv_2107_11373.atomicCard_le_of_mem_cone`,
  `Papers.arxiv_2107_11373.primalObj₁`, `Papers.arxiv_2107_11373.primalObj₁_def`,
  `Papers.arxiv_2107_11373.primalFeas₂`, `Papers.arxiv_2107_11373.primalFeas₂_def`,
  `Papers.arxiv_2107_11373.primalObj₂`, `Papers.arxiv_2107_11373.primalObj₂_def`,
  `Papers.arxiv_2107_11373.primalFeas₃`, `Papers.arxiv_2107_11373.primalFeas₃_def`,
  `Papers.arxiv_2107_11373.primalObj₃`, `Papers.arxiv_2107_11373.primalObj₃_def`,
  `Papers.arxiv_2107_11373.IsPrimalOpt₁`, `Papers.arxiv_2107_11373.isPrimalOpt₁_def`,
  `Papers.arxiv_2107_11373.IsPrimalOpt₂`, `Papers.arxiv_2107_11373.isPrimalOpt₂_def`,
  `Papers.arxiv_2107_11373.IsPrimalOpt₃`, `Papers.arxiv_2107_11373.isPrimalOpt₃_def`,
  `Papers.arxiv_2107_11373.IsBlanketFeasible`,
  `Papers.arxiv_2107_11373.isBlanketFeasible_def`,
  `Papers.arxiv_2107_11373.IsBlanketFeasible.isMainFeasible`.
* **Dual formulations and weak duality**: `Papers.arxiv_2107_11373.dualFeas₁`,
  `Papers.arxiv_2107_11373.dualFeas₁_def`, `Papers.arxiv_2107_11373.dualObj₁`,
  `Papers.arxiv_2107_11373.dualObj₁_def`, `Papers.arxiv_2107_11373.dualObj₂`,
  `Papers.arxiv_2107_11373.dualObj₂_def`, `Papers.arxiv_2107_11373.dualFeas₃`,
  `Papers.arxiv_2107_11373.dualFeas₃_def`, `Papers.arxiv_2107_11373.dualObj₃Param`,
  `Papers.arxiv_2107_11373.dualObj₃Param_def`,
  `Papers.arxiv_2107_11373.dualObj₃Param_eq_sublevelPerspective_sub`,
  `Papers.arxiv_2107_11373.dualObj₃`, `Papers.arxiv_2107_11373.dualObj₃_def`,
  `Papers.arxiv_2107_11373.IsDualOpt₁`, `Papers.arxiv_2107_11373.isDualOpt₁_def`,
  `Papers.arxiv_2107_11373.IsDualOpt₂`, `Papers.arxiv_2107_11373.isDualOpt₂_def`,
  `Papers.arxiv_2107_11373.IsDualOpt₃`, `Papers.arxiv_2107_11373.isDualOpt₃_def`,
  `Papers.arxiv_2107_11373.IsDualOpt₃WithBeta`,
  `Papers.arxiv_2107_11373.isDualOpt₃WithBeta_def`,
  `Papers.arxiv_2107_11373.weak_duality₁`, `Papers.arxiv_2107_11373.weak_duality₂`,
  `Papers.arxiv_2107_11373.weak_duality₃Param`, `Papers.arxiv_2107_11373.weak_duality₃`,
  `Papers.arxiv_2107_11373.IsPrimalDualOpt₁`,
  `Papers.arxiv_2107_11373.isPrimalDualOpt₁_def`,
  `Papers.arxiv_2107_11373.IsPrimalDualOpt₂`,
  `Papers.arxiv_2107_11373.isPrimalDualOpt₂_def`,
  `Papers.arxiv_2107_11373.IsPrimalDualOpt₃`,
  `Papers.arxiv_2107_11373.isPrimalDualOpt₃_def`.
* **Induced atomic norm and tolerances**: `Papers.arxiv_2107_11373.atomicOpNorm`,
  `Papers.arxiv_2107_11373.atomicOpNorm_nonneg`,
  `Papers.arxiv_2107_11373.norm_map_le_atomicOpNorm`,
  `Papers.arxiv_2107_11373.abs_inner_adjoint_sub_le_atomicOpNorm`,
  `Papers.arxiv_2107_11373.abs_supportFun_adjoint_sub_le`,
  `Papers.arxiv_2107_11373.epsTol₁`, `Papers.arxiv_2107_11373.epsTol₂`,
  `Papers.arxiv_2107_11373.epsTol₃`.
* **Polyhedral cones, spans, centrosymmetry, and recovery**:
  `Papers.arxiv_2107_11373.IsTopKAtoms`, `Papers.arxiv_2107_11373.IsTopKAtoms.exists`,
  `Papers.arxiv_2107_11373.IsEssConePolyhedral`,
  `Papers.arxiv_2107_11373.IsEssSpanPolyhedral`,
  `Papers.arxiv_2107_11373.IsCentrosymmetric`,
  `Papers.arxiv_2107_11373.IsCentrosymmetric.cone_eq_span`,
  `Papers.arxiv_2107_11373.IsEssConePolyhedral.card_le`,
  `Papers.arxiv_2107_11373.IsEssSpanPolyhedral.card_le`,
  `Papers.arxiv_2107_11373.IsDeltaNondegenerate`,
  `Papers.arxiv_2107_11373.IsConeRecoveredSol`,
  `Papers.arxiv_2107_11373.IsAlgStoppingAt`.

## Source correspondence

Read against `main.tex` (`arXiv:2107.11373v2`):
* `\label{eq:main_prob}`, `\label{alg:primal_recover}`:
  `Papers.arxiv_2107_11373.IsMainFeasible`, `Papers.arxiv_2107_11373.IsAlgStoppingAt`.
* `\label{prob:primal1}`, `\label{prob:primal3}`:
  `Papers.arxiv_2107_11373.primalObj₁`, `Papers.arxiv_2107_11373.primalFeas₂`,
  `Papers.arxiv_2107_11373.primalObj₂`, `Papers.arxiv_2107_11373.primalFeas₃`,
  `Papers.arxiv_2107_11373.primalObj₃`, `Papers.arxiv_2107_11373.IsPrimalOpt₁`,
  `Papers.arxiv_2107_11373.IsPrimalOpt₂`, `Papers.arxiv_2107_11373.IsPrimalOpt₃`.
* `\label{ass:blanket}`: `Papers.arxiv_2107_11373.IsBlanketFeasible`.
* `\label{prob:dual1}`, `\label{prob:dual3}`:
  `Papers.arxiv_2107_11373.dualFeas₁`, `Papers.arxiv_2107_11373.dualFeas₁_def`,
  `Papers.arxiv_2107_11373.dualObj₁`, `Papers.arxiv_2107_11373.dualObj₂`,
  `Papers.arxiv_2107_11373.dualFeas₃`, `Papers.arxiv_2107_11373.dualObj₃Param`,
  `Papers.arxiv_2107_11373.dualObj₃`, `Papers.arxiv_2107_11373.IsDualOpt₁`,
  `Papers.arxiv_2107_11373.IsDualOpt₂`, `Papers.arxiv_2107_11373.IsDualOpt₃`,
  `Papers.arxiv_2107_11373.IsDualOpt₃WithBeta`.
* `\label{thm:p0}`: `Papers.arxiv_2107_11373.atomicOpNorm`, `Papers.arxiv_2107_11373.epsTol₁`,
  `Papers.arxiv_2107_11373.epsTol₂`, `Papers.arxiv_2107_11373.epsTol₃`.
* `\label{eq:top-k}`, `\label{eq-centro-symmetric}`:
  `Papers.arxiv_2107_11373.IsTopKAtoms`, `Papers.arxiv_2107_11373.IsEssConePolyhedral`,
  `Papers.arxiv_2107_11373.IsEssSpanPolyhedral`,
  `Papers.arxiv_2107_11373.IsCentrosymmetric`,
  `Papers.arxiv_2107_11373.IsDeltaNondegenerate`,
  `Papers.arxiv_2107_11373.IsConeRecoveredSol`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Bornology Filter Set Topology
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2107_11373

/-! ### Private Helpers -/

section PrivateHelpers

private lemma finsupp_finset_sum_apply {α β ι : Type*} [AddCommMonoid β] (s : Finset ι)
    (f : ι → α →₀ β) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum (Finsupp.applyAddHom a) f s

private lemma ereal_eq_coe_neg_coe_of_add_eq_zero {a b : EReal} (hab : a + b = 0) :
    ∃ r : ℝ, a = (r : EReal) ∧ b = (-r : EReal) := by
  cases a with
  | bot => simp at hab
  | top => cases b <;> simp at hab
  | coe r =>
    cases b with
    | bot => simp at hab
    | top => simp at hab
    | coe s =>
      rw [← EReal.coe_add, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at hab
      exact ⟨r, rfl, by rw [show s = -r by linarith, EReal.coe_neg]⟩

private lemma ereal_ne_top_left_of_add_eq_zero {a b : EReal} (hab : a + b = 0) : a ≠ ⊤ := by
  obtain ⟨r, rfl, _⟩ := ereal_eq_coe_neg_coe_of_add_eq_zero hab
  exact EReal.coe_ne_top r

private lemma ereal_ne_top_right_of_add_eq_zero {a b : EReal} (hab : a + b = 0) : b ≠ ⊤ :=
  ereal_ne_top_left_of_add_eq_zero (add_comm a b ▸ hab)

private lemma ereal_le_of_add_eq_zero_of_nonneg_add {a b c : EReal} (hab : a + b = 0)
    (hcb : 0 ≤ c + b) : a ≤ c := by
  obtain ⟨r, rfl, rfl⟩ := ereal_eq_coe_neg_coe_of_add_eq_zero hab
  cases c with
  | bot => simp at hcb
  | top => exact le_top
  | coe s =>
    rw [← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hcb
    exact EReal.coe_le_coe_iff.2 (by linarith)

private lemma ereal_le_of_add_eq_zero_of_nonneg_add' {a b c : EReal} (hab : a + b = 0)
    (hac : 0 ≤ a + c) : b ≤ c :=
  ereal_le_of_add_eq_zero_of_nonneg_add (add_comm a b ▸ hab) (add_comm a c ▸ hac)

end PrivateHelpers

/-! ### 1. Problem `(P)` and Primal Formulations `(P₁)`, `(P₂)`, `(P₃)` -/

section PrimalBasic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- If `x ∈ Convex.cone S` for a subset `S ⊆ A`, then `Convex.atomicCard A x ≤ S.encard`. -/
theorem atomicCard_le_of_mem_cone {A S : Set E} (hSA : S ⊆ A) {x : E}
    (hx : x ∈ Convex.cone S) : Convex.atomicCard A x ≤ S.encard := by
  rcases eq_or_ne S.encard ⊤ with htop | hne_top
  · rw [htop]; exact le_top
  have hSfin : S.Finite := Set.encard_ne_top_iff.1 hne_top
  rw [Convex.cone_def] at hx
  obtain ⟨ι, _, w, y, hw₀, _, hy, hy_eq⟩ := mem_convexHull_iff_exists_fintype.1 hx
  have hy_ray : ∀ i, ∃ t : ℝ, 0 ≤ t ∧ ∃ a ∈ S, y i = t • a := fun i ↦
    (Convex.mem_ray_iff).1 (hy i)
  choose t ht a ha hya using hy_ray
  classical
  let c : A →₀ ℝ := ∑ i : ι, Finsupp.single ⟨a i, hSA (ha i)⟩ (w i * t i)
  have hc_nonneg : ∀ b : A, 0 ≤ c b := fun b ↦ by
    rw [finsupp_finset_sum_apply]
    exact Finset.sum_nonneg fun i _ ↦ by
      rw [Finsupp.single_apply]
      split_ifs <;> [exact mul_nonneg (hw₀ i) (ht i); exact le_rfl]
  have hsum_x : c.sum (fun b r ↦ r • (b : E)) = x := by
    let eval : (A →₀ ℝ) →ₗ[ℝ] E := Finsupp.linearCombination ℝ Subtype.val
    have heval : ∀ c' : A →₀ ℝ, eval c' = c'.sum (fun b r ↦ r • (b : E)) := fun c' ↦ by
      simp [eval, Finsupp.linearCombination_apply]
    rw [← heval, ← hy_eq]
    simp only [c, map_sum, eval, Finsupp.linearCombination_single]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hya i, smul_smul]
  have hsupp_sub : (c.support.image Subtype.val : Set E) ⊆ S := by
    intro z hz
    rw [Finset.mem_coe, Finset.mem_image] at hz
    rcases hz with ⟨b, hb, rfl⟩
    by_contra hbS
    have hcb : c b = 0 := by
      rw [finsupp_finset_sum_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [Finsupp.single_apply, ite_eq_right]
        intro heq
        exact absurd (congrArg Subtype.val heq ▸ ha i) hbS
    exact Finsupp.mem_support_iff.1 hb hcb
  have hcard_le : c.support.card ≤ hSfin.toFinset.card := by
    rw [← Finset.card_image_of_injective c.support Subtype.val_injective]
    refine Finset.card_le_card fun z hz ↦ ?_
    rw [Set.Finite.mem_toFinset]
    exact hsupp_sub hz
  calc Convex.atomicCard A x ≤ (c.support.card : ℕ∞) := by
        rw [Convex.atomicCard_def]
        exact sInf_le ⟨c, hc_nonneg, hsum_x, rfl⟩
    _ ≤ (hSfin.toFinset.card : ℕ∞) := Nat.cast_le.2 hcard_le
    _ = S.encard := hSfin.encard_eq_coe_toFinset_card.symm

/-- Feasibility predicate for problem `(P₂)`: `Convex.atomicGauge A x ≤ (τ : EReal)`. -/
def primalFeas₂ (A : Set E) (τ : ℝ) (x : E) : Prop := Convex.atomicGauge A x ≤ (τ : EReal)
/-- Definitional formula for `Papers.arxiv_2107_11373.primalFeas₂`. -/
theorem primalFeas₂_def (A : Set E) (τ : ℝ) (x : E) :
    primalFeas₂ A τ x = (Convex.atomicGauge A x ≤ (τ : EReal)) := rfl
/-- Characterization of `Papers.arxiv_2107_11373.primalFeas₂`. -/
@[simp, grind =] theorem primalFeas₂_iff {A : Set E} {τ : ℝ} {x : E} :
    primalFeas₂ A τ x ↔ Convex.atomicGauge A x ≤ (τ : EReal) := Iff.rfl

/-- Objective function for problem `(P₃)`: `x ↦ Convex.atomicGauge A x`. -/
def primalObj₃ (A : Set E) (x : E) : EReal := Convex.atomicGauge A x
/-- Definitional formula for `Papers.arxiv_2107_11373.primalObj₃`. -/
theorem primalObj₃_def (A : Set E) (x : E) : primalObj₃ A x = Convex.atomicGauge A x := rfl
/-- Evaluation formula for `Papers.arxiv_2107_11373.primalObj₃`. -/
@[simp, grind =] theorem primalObj₃_apply (A : Set E) (x : E) :
    primalObj₃ A x = Convex.atomicGauge A x := rfl

end PrimalBasic

section PrimalWithOperator

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- Feasibility predicate for problem `(P)`: `f (b - M x) ≤ α ∧ Convex.atomicCard A x ≤ k`. -/
def IsMainFeasible (A : Set E) (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (α : ℝ) (k : ℕ)
    (x : E) : Prop := f (b - M x) ≤ α ∧ Convex.atomicCard A x ≤ (k : ℕ∞)
/-- Definitional formula for `Papers.arxiv_2107_11373.IsMainFeasible`. -/
theorem isMainFeasible_def (A : Set E) (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (α : ℝ) (k : ℕ)
    (x : E) :
    IsMainFeasible A M f b α k x =
      (f (b - M x) ≤ α ∧ Convex.atomicCard A x ≤ (k : ℕ∞)) := rfl
/-- Characterization of `Papers.arxiv_2107_11373.IsMainFeasible`. -/
@[simp, grind =] theorem isMainFeasible_iff {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F}
    {α : ℝ} {k : ℕ} {x : E} :
    IsMainFeasible A M f b α k x ↔
      f (b - M x) ≤ α ∧ Convex.atomicCard A x ≤ (k : ℕ∞) := Iff.rfl

/-- Any point `x` in `Convex.cone S` (`S ⊆ A`, `S.encard ≤ k`) satisfying `f (b - M x) ≤ α` is
feasible for problem `(P)`. -/
theorem IsMainFeasible.of_mem_cone_card {A S : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F}
    {α : ℝ} {k : ℕ} {x : E} (hfit : f (b - M x) ≤ α) (hSA : S ⊆ A)
    (hx : x ∈ Convex.cone S) (hcard : S.encard ≤ (k : ℕ∞)) :
    IsMainFeasible A M f b α k x :=
  ⟨hfit, (atomicCard_le_of_mem_cone hSA hx).trans hcard⟩

/-- Objective function for `(P₁)`: `(f (b - M x) : EReal) + (lam : EReal) * atomicGauge A x`. -/
def primalObj₁ (A : Set E) (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (lam : ℝ) (x : E) : EReal :=
  (f (b - M x) : EReal) + (lam : EReal) * Convex.atomicGauge A x
/-- Definitional formula for `Papers.arxiv_2107_11373.primalObj₁`. -/
theorem primalObj₁_def (A : Set E) (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (lam : ℝ) (x : E) :
    primalObj₁ A M f b lam x =
      (f (b - M x) : EReal) + (lam : EReal) * Convex.atomicGauge A x := rfl
/-- Evaluation formula for `Papers.arxiv_2107_11373.primalObj₁`. -/
@[simp, grind =] theorem primalObj₁_apply (A : Set E) (M : E →L[ℝ] F) (f : F → ℝ) (b : F)
    (lam : ℝ) (x : E) :
    primalObj₁ A M f b lam x =
      (f (b - M x) : EReal) + (lam : EReal) * Convex.atomicGauge A x := rfl

/-- Objective function for problem `(P₂)`: `x ↦ f (b - M x)`. -/
def primalObj₂ (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (x : E) : ℝ := f (b - M x)
/-- Definitional formula for `Papers.arxiv_2107_11373.primalObj₂`. -/
theorem primalObj₂_def (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (x : E) :
    primalObj₂ M f b x = f (b - M x) := rfl
/-- Evaluation formula for `Papers.arxiv_2107_11373.primalObj₂`. -/
@[simp, grind =] theorem primalObj₂_apply (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (x : E) :
    primalObj₂ M f b x = f (b - M x) := rfl

/-- Feasibility predicate for problem `(P₃)`: `f (b - M x) ≤ α`. -/
def primalFeas₃ (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (α : ℝ) (x : E) : Prop := f (b - M x) ≤ α
/-- Definitional formula for `Papers.arxiv_2107_11373.primalFeas₃`. -/
theorem primalFeas₃_def (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (α : ℝ) (x : E) :
    primalFeas₃ M f b α x = (f (b - M x) ≤ α) := rfl
/-- Characterization of `Papers.arxiv_2107_11373.primalFeas₃`. -/
@[simp, grind =] theorem primalFeas₃_iff {M : E →L[ℝ] F} {f : F → ℝ} {b : F} {α : ℝ}
    {x : E} : primalFeas₃ M f b α x ↔ f (b - M x) ≤ α := Iff.rfl

/-- Primal optimality predicate for `(P₁)`. -/
def IsPrimalOpt₁ (A : Set E) (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (lam : ℝ)
    (xStar : E) : Prop := ∀ x, primalObj₁ A M f b lam xStar ≤ primalObj₁ A M f b lam x
/-- Definitional formula for `Papers.arxiv_2107_11373.IsPrimalOpt₁`. -/
theorem isPrimalOpt₁_def (A : Set E) (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (lam : ℝ) (xStar : E) :
    IsPrimalOpt₁ A M f b lam xStar =
      (∀ x, primalObj₁ A M f b lam xStar ≤ primalObj₁ A M f b lam x) := rfl
/-- Characterization of `Papers.arxiv_2107_11373.IsPrimalOpt₁`. -/
@[simp, grind =] theorem isPrimalOpt₁_iff {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F}
    {lam : ℝ} {xStar : E} :
    IsPrimalOpt₁ A M f b lam xStar ↔
      ∀ x, primalObj₁ A M f b lam xStar ≤ primalObj₁ A M f b lam x := Iff.rfl

/-- Primal optimality predicate for `(P₂)`. -/
def IsPrimalOpt₂ (A : Set E) (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (τ : ℝ) (xStar : E) : Prop :=
  primalFeas₂ A τ xStar ∧ ∀ x, primalFeas₂ A τ x → primalObj₂ M f b xStar ≤ primalObj₂ M f b x
/-- Definitional formula for `Papers.arxiv_2107_11373.IsPrimalOpt₂`. -/
theorem isPrimalOpt₂_def (A : Set E) (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (τ : ℝ) (xStar : E) :
    IsPrimalOpt₂ A M f b τ xStar =
      (primalFeas₂ A τ xStar ∧
        ∀ x, primalFeas₂ A τ x → primalObj₂ M f b xStar ≤ primalObj₂ M f b x) := rfl
/-- Characterization of `Papers.arxiv_2107_11373.IsPrimalOpt₂`. -/
@[simp, grind =] theorem isPrimalOpt₂_iff {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F}
    {τ : ℝ} {xStar : E} :
    IsPrimalOpt₂ A M f b τ xStar ↔
      primalFeas₂ A τ xStar ∧
        ∀ x, primalFeas₂ A τ x → primalObj₂ M f b xStar ≤ primalObj₂ M f b x := Iff.rfl

/-- Primal optimality predicate for `(P₃)`. -/
def IsPrimalOpt₃ (A : Set E) (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (α : ℝ) (xStar : E) : Prop :=
  primalFeas₃ M f b α xStar ∧ ∀ x, primalFeas₃ M f b α x → primalObj₃ A xStar ≤ primalObj₃ A x
/-- Definitional formula for `Papers.arxiv_2107_11373.IsPrimalOpt₃`. -/
theorem isPrimalOpt₃_def (A : Set E) (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (α : ℝ) (xStar : E) :
    IsPrimalOpt₃ A M f b α xStar =
      (primalFeas₃ M f b α xStar ∧
        ∀ x, primalFeas₃ M f b α x → primalObj₃ A xStar ≤ primalObj₃ A x) := rfl
/-- Characterization of `Papers.arxiv_2107_11373.IsPrimalOpt₃`. -/
@[simp, grind =] theorem isPrimalOpt₃_iff {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F}
    {α : ℝ} {xStar : E} :
    IsPrimalOpt₃ A M f b α xStar ↔
      primalFeas₃ M f b α xStar ∧
        ∀ x, primalFeas₃ M f b α x → primalObj₃ A xStar ≤ primalObj₃ A x := Iff.rfl

/-- Blanket feasibility assumption on an optimal relaxation solution `xStar` with atomic support
`S`: `f (b - M xStar) ≤ α ∧ Convex.IsAtomicSupport A xStar S ∧ S.encard ≤ (k : ℕ∞)`. -/
def IsBlanketFeasible (A : Set E) (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (α : ℝ) (k : ℕ)
    (xStar : E) (S : Set E) : Prop :=
  f (b - M xStar) ≤ α ∧ Convex.IsAtomicSupport A xStar S ∧ S.encard ≤ (k : ℕ∞)
/-- Definitional formula for `Papers.arxiv_2107_11373.IsBlanketFeasible`. -/
theorem isBlanketFeasible_def (A : Set E) (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (α : ℝ) (k : ℕ)
    (xStar : E) (S : Set E) :
    IsBlanketFeasible A M f b α k xStar S =
      (f (b - M xStar) ≤ α ∧ Convex.IsAtomicSupport A xStar S ∧ S.encard ≤ (k : ℕ∞)) := rfl
/-- Characterization of `Papers.arxiv_2107_11373.IsBlanketFeasible`. -/
@[simp, grind =] theorem isBlanketFeasible_iff {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F}
    {α : ℝ} {k : ℕ} {xStar : E} {S : Set E} :
    IsBlanketFeasible A M f b α k xStar S ↔
      f (b - M xStar) ≤ α ∧ Convex.IsAtomicSupport A xStar S ∧ S.encard ≤ (k : ℕ∞) := Iff.rfl

/-- Any solution satisfying `IsBlanketFeasible` is feasible for `(P)`. -/
theorem IsBlanketFeasible.isMainFeasible {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F}
    {α : ℝ} {k : ℕ} {xStar : E} {S : Set E} (h : IsBlanketFeasible A M f b α k xStar S) :
    IsMainFeasible A M f b α k xStar :=
  ⟨h.1, h.2.1.encard_ge_atomicCard.trans h.2.2⟩

end PrimalWithOperator

/-! ### 2. Dual Formulations `(D₁)`, `(D₂)`, `(D₃)` -/

section DualObjectives

variable {F : Type*} [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Objective function for dual problem `(D₁)`: `y ↦ f⋆ y - ⟪b, y⟫_ℝ`. -/
def dualObj₁ (f : F → ℝ) (b y : F) : EReal :=
  TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) y - (⟪b, y⟫_ℝ : EReal)
/-- Definitional formula for `Papers.arxiv_2107_11373.dualObj₁`. -/
theorem dualObj₁_def (f : F → ℝ) (b y : F) : dualObj₁ f b y =
    TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) y - (⟪b, y⟫_ℝ : EReal) := rfl
/-- Evaluation formula for `Papers.arxiv_2107_11373.dualObj₁`. -/
@[simp, grind =] theorem dualObj₁_apply (f : F → ℝ) (b y : F) : dualObj₁ f b y =
    TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) y - (⟪b, y⟫_ℝ : EReal) := rfl

/-- `dualObj₁ f b y` never takes the value `⊥`. -/
theorem dualObj₁_ne_bot (f : F → ℝ) (b y : F) : dualObj₁ f b y ≠ ⊥ := by
  rw [dualObj₁_def, sub_eq_add_neg, ← EReal.coe_neg]
  exact EReal.add_ne_bot_iff.2
    ⟨TauCeti.fenchelConjugate_ne_bot (innerₗ F) (x := 0) (EReal.coe_ne_top (f 0)) y,
     EReal.coe_ne_bot _⟩

/-- Parametric objective for dual problem `(D₃)`:
`(β : EReal) * (f⋆ (β⁻¹ • y) + (α : EReal)) - (⟪b, y⟫_ℝ : EReal)`. -/
def dualObj₃Param (f : F → ℝ) (b : F) (α : ℝ) (y : F) (β : ℝ) : EReal :=
  ((β : ℝ) : EReal) *
      (TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) (β⁻¹ • y) + (α : EReal)) -
    (⟪b, y⟫_ℝ : EReal)
/-- Definitional formula for `Papers.arxiv_2107_11373.dualObj₃Param`. -/
theorem dualObj₃Param_def (f : F → ℝ) (b : F) (α : ℝ) (y : F) (β : ℝ) :
    dualObj₃Param f b α y β =
      ((β : ℝ) : EReal) *
          (TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) (β⁻¹ • y) + (α : EReal)) -
        (⟪b, y⟫_ℝ : EReal) := rfl
/-- Evaluation formula for `Papers.arxiv_2107_11373.dualObj₃Param`. -/
@[simp, grind =] theorem dualObj₃Param_apply (f : F → ℝ) (b : F) (α : ℝ) (y : F) (β : ℝ) :
    dualObj₃Param f b α y β =
      ((β : ℝ) : EReal) *
          (TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) (β⁻¹ • y) + (α : EReal)) -
        (⟪b, y⟫_ℝ : EReal) := rfl

/-- For `0 ≤ β`, `dualObj₃Param f b α y β` never takes the value `⊥`. -/
theorem dualObj₃Param_ne_bot (f : F → ℝ) (b : F) (α : ℝ) (y : F) {β : ℝ} (hβ : 0 ≤ β) :
    dualObj₃Param f b α y β ≠ ⊥ := by
  rw [dualObj₃Param_def, sub_eq_add_neg, ← EReal.coe_neg]
  refine EReal.add_ne_bot_iff.2 ⟨(EReal.mul_ne_bot _ _).2 ?_, EReal.coe_ne_bot _⟩
  exact ⟨.inl (EReal.coe_ne_bot β),
    .inr (EReal.add_ne_bot_iff.2
      ⟨TauCeti.fenchelConjugate_ne_bot (innerₗ F) (x := 0) (EReal.coe_ne_top (f 0)) (β⁻¹ • y),
       EReal.coe_ne_bot α⟩),
    .inl (EReal.coe_ne_top β), .inl (EReal.coe_nonneg.2 hβ)⟩

/-- Express `dualObj₃Param` via `Convex.sublevelPerspective` for `0 < β`. -/
theorem dualObj₃Param_eq_sublevelPerspective_sub (f : F → ℝ) (b : F) (α : ℝ) (y : F) {β : ℝ}
    (hβ : 0 < β) :
    dualObj₃Param f b α y β = Convex.sublevelPerspective f α y β - (⟪b, y⟫_ℝ : EReal) := by
  rw [dualObj₃Param_def, Convex.sublevelPerspective_of_pos f α y hβ]

/-- Infimal objective for `(D₃)`: `⨅ β : {β : ℝ // 0 < β}, dualObj₃Param f b α y β`. -/
def dualObj₃ (f : F → ℝ) (b : F) (α : ℝ) (y : F) : EReal :=
  ⨅ β : {β : ℝ // 0 < β}, dualObj₃Param f b α y β
/-- Definitional formula for `Papers.arxiv_2107_11373.dualObj₃`. -/
theorem dualObj₃_def (f : F → ℝ) (b : F) (α : ℝ) (y : F) :
    dualObj₃ f b α y = ⨅ β : {β : ℝ // 0 < β}, dualObj₃Param f b α y β := rfl
/-- Evaluation formula for `Papers.arxiv_2107_11373.dualObj₃`. -/
@[simp, grind =] theorem dualObj₃_apply (f : F → ℝ) (b : F) (α : ℝ) (y : F) :
    dualObj₃ f b α y = ⨅ β : {β : ℝ // 0 < β}, dualObj₃Param f b α y β := rfl

end DualObjectives

section DualAdjoint

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Feasibility predicate for `(D₁)`: `Convex.erealSupportFun A (M.adjoint y) ≤ (lam : EReal)`. -/
def dualFeas₁ (A : Set E) (M : E →L[ℝ] F) (lam : ℝ) (y : F) : Prop :=
  Convex.erealSupportFun A (M.adjoint y) ≤ (lam : EReal)
/-- Definitional formula for `Papers.arxiv_2107_11373.dualFeas₁`. -/
theorem dualFeas₁_def (A : Set E) (M : E →L[ℝ] F) (lam : ℝ) (y : F) :
    dualFeas₁ A M lam y = (Convex.erealSupportFun A (M.adjoint y) ≤ (lam : EReal)) := rfl
/-- Characterization of `Papers.arxiv_2107_11373.dualFeas₁`. -/
@[simp, grind =] theorem dualFeas₁_iff {A : Set E} {M : E →L[ℝ] F} {lam : ℝ} {y : F} :
    dualFeas₁ A M lam y ↔ Convex.erealSupportFun A (M.adjoint y) ≤ (lam : EReal) := Iff.rfl

/-- Objective function for dual problem `(D₂)`:
`f⋆ y - ⟪b, y⟫_ℝ + (τ : EReal) * Convex.erealSupportFun A (M.adjoint y)`. -/
def dualObj₂ (A : Set E) (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (τ : ℝ) (y : F) : EReal :=
  TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) y - (⟪b, y⟫_ℝ : EReal) +
    (τ : EReal) * Convex.erealSupportFun A (M.adjoint y)
/-- Definitional formula for `Papers.arxiv_2107_11373.dualObj₂`. -/
theorem dualObj₂_def (A : Set E) (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (τ : ℝ) (y : F) :
    dualObj₂ A M f b τ y =
      TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) y - (⟪b, y⟫_ℝ : EReal) +
        (τ : EReal) * Convex.erealSupportFun A (M.adjoint y) := rfl
/-- Evaluation formula for `Papers.arxiv_2107_11373.dualObj₂`. -/
@[simp, grind =] theorem dualObj₂_apply (A : Set E) (M : E →L[ℝ] F) (f : F → ℝ) (b : F)
    (τ : ℝ) (y : F) :
    dualObj₂ A M f b τ y =
      TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) y - (⟪b, y⟫_ℝ : EReal) +
        (τ : EReal) * Convex.erealSupportFun A (M.adjoint y) := rfl

/-- When `A` is nonempty and `0 ≤ τ`, `dualObj₂ A M f b τ y` never takes `⊥`. -/
theorem dualObj₂_ne_bot {A : Set E} (hA : A.Nonempty) (M : E →L[ℝ] F) (f : F → ℝ) (b : F)
    {τ : ℝ} (hτ : 0 ≤ τ) (y : F) : dualObj₂ A M f b τ y ≠ ⊥ := by
  rw [dualObj₂_def]
  refine EReal.add_ne_bot_iff.2 ⟨dualObj₁_ne_bot f b y, (EReal.mul_ne_bot _ _).2 ?_⟩
  exact ⟨.inl (EReal.coe_ne_bot τ),
    .inr (Convex.erealSupportFun_ne_bot_of_nonempty hA (M.adjoint y)),
    .inl (EReal.coe_ne_top τ), .inl (EReal.coe_nonneg.2 hτ)⟩

/-- Feasibility predicate for `(D₃)`: `Convex.erealSupportFun A (M.adjoint y) ≤ 1`. -/
def dualFeas₃ (A : Set E) (M : E →L[ℝ] F) (y : F) : Prop :=
  Convex.erealSupportFun A (M.adjoint y) ≤ 1
/-- Definitional formula for `Papers.arxiv_2107_11373.dualFeas₃`. -/
theorem dualFeas₃_def (A : Set E) (M : E →L[ℝ] F) (y : F) :
    dualFeas₃ A M y = (Convex.erealSupportFun A (M.adjoint y) ≤ 1) := rfl
/-- Characterization of `Papers.arxiv_2107_11373.dualFeas₃`. -/
@[simp, grind =] theorem dualFeas₃_iff {A : Set E} {M : E →L[ℝ] F} {y : F} :
    dualFeas₃ A M y ↔ Convex.erealSupportFun A (M.adjoint y) ≤ 1 := Iff.rfl

/-- Dual optimality predicate for `(D₁)`. -/
def IsDualOpt₁ (A : Set E) (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (lam : ℝ)
    (yStar : F) : Prop :=
  dualFeas₁ A M lam yStar ∧ ∀ y, dualFeas₁ A M lam y → dualObj₁ f b yStar ≤ dualObj₁ f b y
/-- Definitional formula for `Papers.arxiv_2107_11373.IsDualOpt₁`. -/
theorem isDualOpt₁_def (A : Set E) (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (lam : ℝ) (yStar : F) :
    IsDualOpt₁ A M f b lam yStar = (dualFeas₁ A M lam yStar ∧
      ∀ y, dualFeas₁ A M lam y → dualObj₁ f b yStar ≤ dualObj₁ f b y) := rfl
/-- Characterization of `Papers.arxiv_2107_11373.IsDualOpt₁`. -/
@[simp, grind =] theorem isDualOpt₁_iff {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F}
    {lam : ℝ} {yStar : F} : IsDualOpt₁ A M f b lam yStar ↔ (dualFeas₁ A M lam yStar ∧
      ∀ y, dualFeas₁ A M lam y → dualObj₁ f b yStar ≤ dualObj₁ f b y) := Iff.rfl

/-- Dual optimality predicate for `(D₂)`. -/
def IsDualOpt₂ (A : Set E) (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (τ : ℝ) (yStar : F) : Prop :=
  ∀ y, dualObj₂ A M f b τ yStar ≤ dualObj₂ A M f b τ y
/-- Definitional formula for `Papers.arxiv_2107_11373.IsDualOpt₂`. -/
theorem isDualOpt₂_def (A : Set E) (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (τ : ℝ) (yStar : F) :
    IsDualOpt₂ A M f b τ yStar = ∀ y, dualObj₂ A M f b τ yStar ≤ dualObj₂ A M f b τ y := rfl
/-- Characterization of `Papers.arxiv_2107_11373.IsDualOpt₂`. -/
@[simp, grind =] theorem isDualOpt₂_iff {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F}
    {τ : ℝ} {yStar : F} :
    IsDualOpt₂ A M f b τ yStar ↔ ∀ y, dualObj₂ A M f b τ yStar ≤ dualObj₂ A M f b τ y := Iff.rfl

/-- Dual optimality predicate for `(D₃)` in `yStar` alone. -/
def IsDualOpt₃ (A : Set E) (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (α : ℝ) (yStar : F) : Prop :=
  dualFeas₃ A M yStar ∧ ∀ y, dualFeas₃ A M y → dualObj₃ f b α yStar ≤ dualObj₃ f b α y
/-- Definitional formula for `Papers.arxiv_2107_11373.IsDualOpt₃`. -/
theorem isDualOpt₃_def (A : Set E) (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (α : ℝ) (yStar : F) :
    IsDualOpt₃ A M f b α yStar =
      (dualFeas₃ A M yStar ∧ ∀ y, dualFeas₃ A M y → dualObj₃ f b α yStar ≤ dualObj₃ f b α y) := rfl
/-- Characterization of `Papers.arxiv_2107_11373.IsDualOpt₃`. -/
@[simp, grind =] theorem isDualOpt₃_iff {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F}
    {α : ℝ} {yStar : F} : IsDualOpt₃ A M f b α yStar ↔
      dualFeas₃ A M yStar ∧ ∀ y, dualFeas₃ A M y → dualObj₃ f b α yStar ≤ dualObj₃ f b α y :=
  Iff.rfl

/-- Joint dual optimality predicate for `(D₃)` with perspective scalar `betaStar > 0`. -/
def IsDualOpt₃WithBeta (A : Set E) (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (α : ℝ) (yStar : F)
    (betaStar : ℝ) : Prop :=
  dualFeas₃ A M yStar ∧ 0 < betaStar ∧
    ∀ y β, dualFeas₃ A M y → 0 < β →
      dualObj₃Param f b α yStar betaStar ≤ dualObj₃Param f b α y β
/-- Definitional formula for `Papers.arxiv_2107_11373.IsDualOpt₃WithBeta`. -/
theorem isDualOpt₃WithBeta_def (A : Set E) (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (α : ℝ)
    (yStar : F) (betaStar : ℝ) :
    IsDualOpt₃WithBeta A M f b α yStar betaStar =
      (dualFeas₃ A M yStar ∧ 0 < betaStar ∧ ∀ y β, dualFeas₃ A M y → 0 < β →
        dualObj₃Param f b α yStar betaStar ≤ dualObj₃Param f b α y β) := rfl
/-- Characterization of `Papers.arxiv_2107_11373.IsDualOpt₃WithBeta`. -/
@[simp, grind =] theorem isDualOpt₃WithBeta_iff {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ}
    {b : F} {α : ℝ} {yStar : F} {betaStar : ℝ} :
    IsDualOpt₃WithBeta A M f b α yStar betaStar ↔
      dualFeas₃ A M yStar ∧ 0 < betaStar ∧ ∀ y β, dualFeas₃ A M y → 0 < β →
        dualObj₃Param f b α yStar betaStar ≤ dualObj₃Param f b α y β := Iff.rfl

/-- For `IsDualOpt₃WithBeta`, `dualObj₃` equals `dualObj₃Param` at `(yStar, betaStar)`. -/
theorem IsDualOpt₃WithBeta.dualObj₃_eq {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F} {α : ℝ}
    {yStar : F} {betaStar : ℝ} (h : IsDualOpt₃WithBeta A M f b α yStar betaStar) :
    dualObj₃ f b α yStar = dualObj₃Param f b α yStar betaStar := by
  rw [dualObj₃_def]
  exact le_antisymm
    (iInf_le (fun β : {β : ℝ // 0 < β} ↦ dualObj₃Param f b α yStar β.1) ⟨betaStar, h.2.1⟩)
    (le_iInf fun β ↦ h.2.2 yStar β.1 h.1 β.2)

/-- Joint `(D₃)` optimality with `betaStar` implies `IsDualOpt₃` in `yStar`. -/
theorem IsDualOpt₃WithBeta.isDualOpt₃ {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F} {α : ℝ}
    {yStar : F} {betaStar : ℝ} (h : IsDualOpt₃WithBeta A M f b α yStar betaStar) :
    IsDualOpt₃ A M f b α yStar := by
  refine ⟨h.1, fun y hy ↦ ?_⟩
  rw [h.dualObj₃_eq, dualObj₃_def]
  exact le_iInf fun β ↦ h.2.2 y β.1 hy β.2

end DualAdjoint

/-! ### 3. Weak Duality and Primal–Dual Zero-Gap Optimality -/

section WeakDuality

section FenchelHelper

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma fenchel_young_sub_add {f : F → ℝ} (b : F) (Mx y : F) :
    ((-⟪Mx, y⟫_ℝ : ℝ) : EReal) ≤
      (f (b - Mx) : EReal) +
        (TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) y - (⟪b, y⟫_ℝ : EReal)) := by
  have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) (b - Mx) y
  have hbot : TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) y ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ F) (x := 0) (EReal.coe_ne_top (f 0)) y
  rw [innerₗ_apply_apply, inner_sub_left, EReal.sub_le_iff_le_add
    (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))] at hfy
  rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) y) ⊤ with
      htop | hne_top
  · rw [htop, EReal.top_sub_coe, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  · rw [← EReal.coe_toReal hne_top hbot] at hfy ⊢
    simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hfy ⊢; linarith

private lemma neg_inner_le_dualObj₃Param {M : E →L[ℝ] F} {f : F → ℝ} {b : F} {α : ℝ}
    {x : E} (hx : primalFeas₃ M f b α x) (y : F) {β : ℝ} (hβ : 0 < β) :
    ((-⟪M x, y⟫_ℝ : ℝ) : EReal) ≤ dualObj₃Param f b α y β := by
  rw [dualObj₃Param_def]
  have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ F)
    (fun w ↦ (f w : EReal)) (b - M x) (β⁻¹ • y)
  rw [innerₗ_apply_apply, EReal.sub_le_iff_le_add
    (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))] at hfy
  have hle_α : ((⟪b - M x, β⁻¹ • y⟫_ℝ : ℝ) : EReal) ≤
      TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) (β⁻¹ • y) + (α : EReal) :=
    hfy.trans (add_le_add le_rfl (EReal.coe_le_coe_iff.2 hx))
  have hmul := mul_le_mul_of_nonneg_left hle_α (EReal.coe_nonneg.2 hβ.le)
  have hinner_eq : ((β : ℝ) : EReal) * ((⟪b - M x, β⁻¹ • y⟫_ℝ : ℝ) : EReal) =
      ((⟪b, y⟫_ℝ - ⟪M x, y⟫_ℝ : ℝ) : EReal) := by
    rw [← EReal.coe_mul]; congr 1
    rw [real_inner_smul_right, inner_sub_left]; field_simp [hβ.ne']
  rw [hinner_eq] at hmul
  rw [EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
  refine hmul.trans_eq' ?_; rw [← EReal.coe_add]; congr 1; ring

end FenchelHelper

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private lemma inner_adjoint_le_smul_atomicGauge {A : Set E} {M : E →L[ℝ] F} {lam : ℝ}
    (hlam : 0 < lam) {y : F} (hy : dualFeas₁ A M lam y) (x : E) :
    (⟪M x, y⟫_ℝ : EReal) ≤ (lam : EReal) * Convex.atomicGauge A x := by
  have hpol : M.adjoint y ∈ lam • Convex.realPolar A := by
    rw [Convex.smul_realPolar_eq_setOf_erealSupportFun_le A hlam]; exact hy
  have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ E)
    (fun z ↦ (lam : EReal) * Convex.atomicGauge A z) x (M.adjoint y)
  rw [Convex.fenchelConjugate_smul_atomicGauge A hlam, TauCeti.erealIndicator_of_mem hpol,
    innerₗ_apply_apply, ContinuousLinearMap.adjoint_inner_right] at hfy
  exact EReal.sub_nonpos.1 hfy

/-- **Weak duality for `(P₁)`–`(D₁)`** (`0 < lam`): for any `x` and any `(D₁)`-feasible `y`,
`0 ≤ primalObj₁ A M f b lam x + dualObj₁ f b y`. -/
theorem weak_duality₁ {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F} {lam : ℝ}
    (hlam : 0 < lam) (x : E) {y : F} (hy : dualFeas₁ A M lam y) :
    0 ≤ primalObj₁ A M f b lam x + dualObj₁ f b y := by
  rw [primalObj₁_def, dualObj₁_def]
  have h1 := inner_adjoint_le_smul_atomicGauge hlam hy x
  have h2 := fenchel_young_sub_add (f := f) b (M x) y
  have hadd := add_le_add h2 h1
  have hlhs : ((-⟪M x, y⟫_ℝ : ℝ) : EReal) + (⟪M x, y⟫_ℝ : EReal) = 0 := by
    rw [← EReal.coe_add, neg_add_cancel, EReal.coe_zero]
  rw [hlhs] at hadd
  refine hadd.trans_eq ?_
  set p := (f (b - M x) : EReal)
  set g := (lam : EReal) * Convex.atomicGauge A x
  set d := TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) y - (⟪b, y⟫_ℝ : EReal)
  rw [add_assoc p d g, add_comm d g, ← add_assoc p g d]

private lemma inner_adjoint_le_mul_erealSupportFun_of_atomicGauge_le {A : Set E}
    (h0 : (0 : E) ∈ convexHull ℝ A) {τ : ℝ} (hτ_or_bdd : 0 < τ ∨ IsBounded A)
    {M : E →L[ℝ] F} {x : E} (hx : primalFeas₂ A τ x) (y : F) :
    (⟪M x, y⟫_ℝ : EReal) ≤ (τ : EReal) * Convex.erealSupportFun A (M.adjoint y) := by
  have hτ0 : 0 ≤ τ := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_zero]
    exact (Convex.atomicGauge_nonneg A x).trans hx
  rcases hτ_or_bdd with hτ_pos | hAbd
  · rcases eq_or_ne (Convex.erealSupportFun A (M.adjoint y)) ⊤ with htop | htop
    · rw [htop, EReal.coe_mul_top_of_pos hτ_pos]; exact le_top
    have hnn : 0 ≤ Convex.erealSupportFun A (M.adjoint y) :=
      Convex.erealSupportFun_nonneg_of_zero_mem_convexHull h0 (M.adjoint y)
    have hbot : Convex.erealSupportFun A (M.adjoint y) ≠ ⊥ :=
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) hnn
    set s : ℝ := (Convex.erealSupportFun A (M.adjoint y)).toReal
    have hs_eq : Convex.erealSupportFun A (M.adjoint y) = (s : EReal) :=
      (EReal.coe_toReal htop hbot).symm
    have hs0 : 0 ≤ s := by simpa [hs_eq] using hnn
    rw [hs_eq, ← EReal.coe_mul, EReal.coe_le_coe_iff, ← ContinuousLinearMap.adjoint_inner_right]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ : ℝ := ε / (s + 1)
    have hδ_pos : 0 < δ := div_pos hε (by linarith)
    have hlt : Convex.atomicGauge A x < ((τ + δ : ℝ) : EReal) :=
      hx.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right τ hδ_pos))
    rw [Convex.atomicGauge_def] at hlt
    obtain ⟨_, ⟨c, hc, hsum, rfl⟩, hu⟩ := sInf_lt_iff.1 hlt
    rw [EReal.coe_lt_coe_iff] at hu
    have hinner : ⟪x, M.adjoint y⟫_ℝ ≤ (c.sum fun _ r ↦ r) * s := by
      rw [← hsum, Finsupp.sum_inner]
      calc ∑ a ∈ c.support, ⟪c a • (a : E), M.adjoint y⟫_ℝ
          = ∑ a ∈ c.support, c a * ⟪(a : E), M.adjoint y⟫_ℝ :=
              Finset.sum_congr rfl fun _ _ ↦ real_inner_smul_left _ _ _
        _ ≤ ∑ a ∈ c.support, c a * s := Finset.sum_le_sum fun a _ ↦
              mul_le_mul_of_nonneg_left
                (by simpa [hs_eq] using Convex.le_erealSupportFun a.2 (M.adjoint y)) (hc a)
        _ = (c.sum fun _ r ↦ r) * s := (Finset.sum_mul _ _ _).symm
    have hδs : δ * s ≤ ε := by
      dsimp only [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith [hε.le]
    nlinarith [mul_le_mul_of_nonneg_right hu.le hs0]
  · have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ E)
      (TauCeti.erealIndicator {z : E | Convex.atomicGauge A z ≤ (τ : EReal)}) x (M.adjoint y)
    rw [Convex.fenchelConjugate_erealIndicator_sublevel_atomicGauge hAbd h0 hτ0,
      TauCeti.erealIndicator_of_mem hx, sub_zero, innerₗ_apply_apply,
      ContinuousLinearMap.adjoint_inner_right] at hfy
    exact hfy

/-- **Weak duality for `(P₂)`–`(D₂)`**: when `0 ∈ convexHull ℝ A` and either `0 < τ` or `A` is
bounded, every `(P₂)`-feasible `x` and `y : F` satisfy
`0 ≤ (primalObj₂ M f b x : EReal) + dualObj₂ A M f b τ y`. -/
theorem weak_duality₂ {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F} {τ : ℝ}
    (h0 : (0 : E) ∈ convexHull ℝ A) (hτ_or_bdd : 0 < τ ∨ IsBounded A)
    {x : E} (hx : primalFeas₂ A τ x) (y : F) :
    0 ≤ (primalObj₂ M f b x : EReal) + dualObj₂ A M f b τ y := by
  rw [primalObj₂_def, dualObj₂_def]
  have h1 := inner_adjoint_le_mul_erealSupportFun_of_atomicGauge_le (M := M) h0 hτ_or_bdd hx y
  have h2 := fenchel_young_sub_add (f := f) b (M x) y
  have hadd := add_le_add h2 h1
  have hlhs : ((-⟪M x, y⟫_ℝ : ℝ) : EReal) + (⟪M x, y⟫_ℝ : EReal) = 0 := by
    rw [← EReal.coe_add, neg_add_cancel, EReal.coe_zero]
  rw [hlhs] at hadd
  exact hadd.trans_eq (add_assoc _ _ _)

/-- Positive-`τ` specialization of `weak_duality₂`. -/
theorem weak_duality₂_of_pos {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F} {τ : ℝ}
    (h0 : (0 : E) ∈ convexHull ℝ A) (hτ : 0 < τ)
    {x : E} (hx : primalFeas₂ A τ x) (y : F) :
    0 ≤ (primalObj₂ M f b x : EReal) + dualObj₂ A M f b τ y :=
  weak_duality₂ h0 (.inl hτ) hx y

/-- Bounded-dictionary specialization of `weak_duality₂`, valid for all `τ ≥ 0`. -/
theorem weak_duality₂_of_isBounded {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F} {τ : ℝ}
    (h0 : (0 : E) ∈ convexHull ℝ A) (hAbd : IsBounded A)
    {x : E} (hx : primalFeas₂ A τ x) (y : F) :
    0 ≤ (primalObj₂ M f b x : EReal) + dualObj₂ A M f b τ y :=
  weak_duality₂ h0 (.inr hAbd) hx y

private lemma inner_adjoint_le_atomicGauge {A : Set E} {M : E →L[ℝ] F} {y : F}
    (hy : dualFeas₃ A M y) (x : E) :
    (⟪M x, y⟫_ℝ : EReal) ≤ Convex.atomicGauge A x := by
  have hpol : M.adjoint y ∈ Convex.realPolar A :=
    Convex.mem_realPolar_iff_erealSupportFun_le_one.2 hy
  have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ E) (Convex.atomicGauge A) x (M.adjoint y)
  rw [Convex.fenchelConjugate_atomicGauge_eq_erealIndicator A, TauCeti.erealIndicator_of_mem hpol,
    innerₗ_apply_apply, ContinuousLinearMap.adjoint_inner_right] at hfy
  exact EReal.sub_nonpos.1 hfy

/-- **Parametric weak duality for `(P₃)`–`(D₃)`**: for `(P₃)`-feasible `x`, `(D₃)`-feasible `y`,
and `0 < β`, `0 ≤ primalObj₃ A x + dualObj₃Param f b α y β`. -/
theorem weak_duality₃Param {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F} {α : ℝ}
    {x : E} (hx : primalFeas₃ M f b α x) {y : F} (hy : dualFeas₃ A M y)
    {β : ℝ} (hβ : 0 < β) :
    0 ≤ primalObj₃ A x + dualObj₃Param f b α y β := by
  rw [primalObj₃_def]
  have hadd := add_le_add (inner_adjoint_le_atomicGauge hy x) (neg_inner_le_dualObj₃Param hx y hβ)
  have hlhs : (⟪M x, y⟫_ℝ : EReal) + ((-⟪M x, y⟫_ℝ : ℝ) : EReal) = 0 := by
    rw [← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
  exact hlhs ▸ hadd

/-- **Weak duality for `(P₃)`–`(D₃)`**: for `(P₃)`-feasible `x` and `(D₃)`-feasible `y`,
`0 ≤ primalObj₃ A x + dualObj₃ f b α y`. -/
theorem weak_duality₃ {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F} {α : ℝ}
    {x : E} (hx : primalFeas₃ M f b α x) {y : F} (hy : dualFeas₃ A M y) :
    0 ≤ primalObj₃ A x + dualObj₃ f b α y := by
  rw [primalObj₃_def, dualObj₃_def]
  have h2 : ((-⟪M x, y⟫_ℝ : ℝ) : EReal) ≤
      ⨅ β : {β : ℝ // 0 < β}, dualObj₃Param f b α y β :=
    le_iInf fun β ↦ neg_inner_le_dualObj₃Param hx y β.2
  have hadd := add_le_add (inner_adjoint_le_atomicGauge hy x) h2
  have hlhs : (⟪M x, y⟫_ℝ : EReal) + ((-⟪M x, y⟫_ℝ : ℝ) : EReal) = 0 := by
    rw [← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
  exact hlhs ▸ hadd

/-- Primal–dual zero-gap optimality predicate for `(P₁)`–`(D₁)`. -/
def IsPrimalDualOpt₁ (A : Set E) (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (lam : ℝ)
    (xStar : E) (yStar : F) : Prop :=
  dualFeas₁ A M lam yStar ∧ primalObj₁ A M f b lam xStar + dualObj₁ f b yStar = 0
/-- Definitional formula for `Papers.arxiv_2107_11373.IsPrimalDualOpt₁`. -/
theorem isPrimalDualOpt₁_def (A : Set E) (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (lam : ℝ)
    (xStar : E) (yStar : F) :
    IsPrimalDualOpt₁ A M f b lam xStar yStar =
      (dualFeas₁ A M lam yStar ∧ primalObj₁ A M f b lam xStar + dualObj₁ f b yStar = 0) := rfl
/-- Characterization of `Papers.arxiv_2107_11373.IsPrimalDualOpt₁`. -/
@[simp, grind =] theorem isPrimalDualOpt₁_iff {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F}
    {lam : ℝ} {xStar : E} {yStar : F} :
    IsPrimalDualOpt₁ A M f b lam xStar yStar ↔
      dualFeas₁ A M lam yStar ∧ primalObj₁ A M f b lam xStar + dualObj₁ f b yStar = 0 :=
  Iff.rfl
/-- At a primal–dual zero-gap pair for `(P₁)`–`(D₁)`, `primalObj₁` is not `⊤`. -/
theorem IsPrimalDualOpt₁.primalObj₁_ne_top {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F}
    {lam : ℝ} {xStar : E} {yStar : F} (h : IsPrimalDualOpt₁ A M f b lam xStar yStar) :
    primalObj₁ A M f b lam xStar ≠ ⊤ := ereal_ne_top_left_of_add_eq_zero h.2
/-- At a primal–dual zero-gap pair for `(P₁)`–`(D₁)`, `dualObj₁` is not `⊤`. -/
theorem IsPrimalDualOpt₁.dualObj₁_ne_top {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F}
    {lam : ℝ} {xStar : E} {yStar : F} (h : IsPrimalDualOpt₁ A M f b lam xStar yStar) :
    dualObj₁ f b yStar ≠ ⊤ := ereal_ne_top_right_of_add_eq_zero h.2
/-- A primal–dual zero-gap pair for `(P₁)`–`(D₁)` (`0 < lam`) yields a `(P₁)`-optimal `xStar`. -/
theorem IsPrimalDualOpt₁.isPrimalOpt₁ {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F}
    {lam : ℝ} (hlam : 0 < lam) {xStar : E} {yStar : F}
    (h : IsPrimalDualOpt₁ A M f b lam xStar yStar) :
    IsPrimalOpt₁ A M f b lam xStar := fun x ↦
  ereal_le_of_add_eq_zero_of_nonneg_add h.2 (weak_duality₁ hlam x h.1)
/-- A primal–dual zero-gap pair for `(P₁)`–`(D₁)` (`0 < lam`) yields a `(D₁)`-optimal `yStar`. -/
theorem IsPrimalDualOpt₁.isDualOpt₁ {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F}
    {lam : ℝ} (hlam : 0 < lam) {xStar : E} {yStar : F}
    (h : IsPrimalDualOpt₁ A M f b lam xStar yStar) :
    IsDualOpt₁ A M f b lam yStar :=
  ⟨h.1, fun _ hy ↦ ereal_le_of_add_eq_zero_of_nonneg_add' h.2 (weak_duality₁ hlam xStar hy)⟩

/-- Primal–dual zero-gap optimality predicate for `(P₂)`–`(D₂)`. -/
def IsPrimalDualOpt₂ (A : Set E) (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (τ : ℝ)
    (xStar : E) (yStar : F) : Prop :=
  primalFeas₂ A τ xStar ∧ (primalObj₂ M f b xStar : EReal) + dualObj₂ A M f b τ yStar = 0
/-- Definitional formula for `Papers.arxiv_2107_11373.IsPrimalDualOpt₂`. -/
theorem isPrimalDualOpt₂_def (A : Set E) (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (τ : ℝ)
    (xStar : E) (yStar : F) :
    IsPrimalDualOpt₂ A M f b τ xStar yStar =
      (primalFeas₂ A τ xStar ∧
        (primalObj₂ M f b xStar : EReal) + dualObj₂ A M f b τ yStar = 0) := rfl
/-- Characterization of `Papers.arxiv_2107_11373.IsPrimalDualOpt₂`. -/
@[simp, grind =] theorem isPrimalDualOpt₂_iff {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F}
    {τ : ℝ} {xStar : E} {yStar : F} :
    IsPrimalDualOpt₂ A M f b τ xStar yStar ↔
      primalFeas₂ A τ xStar ∧
        (primalObj₂ M f b xStar : EReal) + dualObj₂ A M f b τ yStar = 0 := Iff.rfl
/-- At a primal–dual zero-gap pair for `(P₂)`–`(D₂)`, `dualObj₂` is not `⊤`. -/
theorem IsPrimalDualOpt₂.dualObj₂_ne_top {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F}
    {τ : ℝ} {xStar : E} {yStar : F} (h : IsPrimalDualOpt₂ A M f b τ xStar yStar) :
    dualObj₂ A M f b τ yStar ≠ ⊤ := ereal_ne_top_right_of_add_eq_zero h.2
/-- A primal–dual zero-gap pair for `(P₂)`–`(D₂)` yields a `(P₂)`-optimal `xStar`. -/
theorem IsPrimalDualOpt₂.isPrimalOpt₂ {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F}
    {τ : ℝ} (h0 : (0 : E) ∈ convexHull ℝ A) (hτ_or_bdd : 0 < τ ∨ IsBounded A)
    {xStar : E} {yStar : F} (h : IsPrimalDualOpt₂ A M f b τ xStar yStar) :
    IsPrimalOpt₂ A M f b τ xStar :=
  ⟨h.1, fun _ hx ↦ EReal.coe_le_coe_iff.1
    (ereal_le_of_add_eq_zero_of_nonneg_add h.2 (weak_duality₂ h0 hτ_or_bdd hx yStar))⟩
/-- A primal–dual zero-gap pair for `(P₂)`–`(D₂)` yields a `(D₂)`-optimal `yStar`. -/
theorem IsPrimalDualOpt₂.isDualOpt₂ {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F}
    {τ : ℝ} (h0 : (0 : E) ∈ convexHull ℝ A) (hτ_or_bdd : 0 < τ ∨ IsBounded A)
    {xStar : E} {yStar : F} (h : IsPrimalDualOpt₂ A M f b τ xStar yStar) :
    IsDualOpt₂ A M f b τ yStar := fun y ↦
  ereal_le_of_add_eq_zero_of_nonneg_add' h.2 (weak_duality₂ h0 hτ_or_bdd h.1 y)

/-- Primal–dual zero-gap optimality predicate for `(P₃)`–`(D₃)`. -/
def IsPrimalDualOpt₃ (A : Set E) (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (α : ℝ)
    (xStar : E) (yStar : F) (betaStar : ℝ) : Prop :=
  primalFeas₃ M f b α xStar ∧ dualFeas₃ A M yStar ∧ 0 < betaStar ∧
    primalObj₃ A xStar + dualObj₃Param f b α yStar betaStar = 0
/-- Definitional formula for `Papers.arxiv_2107_11373.IsPrimalDualOpt₃`. -/
theorem isPrimalDualOpt₃_def (A : Set E) (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (α : ℝ)
    (xStar : E) (yStar : F) (betaStar : ℝ) :
    IsPrimalDualOpt₃ A M f b α xStar yStar betaStar =
      (primalFeas₃ M f b α xStar ∧ dualFeas₃ A M yStar ∧ 0 < betaStar ∧
        primalObj₃ A xStar + dualObj₃Param f b α yStar betaStar = 0) := rfl
/-- Characterization of `Papers.arxiv_2107_11373.IsPrimalDualOpt₃`. -/
@[simp, grind =] theorem isPrimalDualOpt₃_iff {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F}
    {α : ℝ} {xStar : E} {yStar : F} {betaStar : ℝ} :
    IsPrimalDualOpt₃ A M f b α xStar yStar betaStar ↔
      primalFeas₃ M f b α xStar ∧ dualFeas₃ A M yStar ∧ 0 < betaStar ∧
        primalObj₃ A xStar + dualObj₃Param f b α yStar betaStar = 0 := Iff.rfl
/-- At a primal–dual zero-gap pair for `(P₃)`–`(D₃)`, `primalObj₃` is not `⊤`. -/
theorem IsPrimalDualOpt₃.primalObj₃_ne_top {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F}
    {α : ℝ} {xStar : E} {yStar : F} {betaStar : ℝ}
    (h : IsPrimalDualOpt₃ A M f b α xStar yStar betaStar) :
    primalObj₃ A xStar ≠ ⊤ := ereal_ne_top_left_of_add_eq_zero h.2.2.2
/-- At a primal–dual zero-gap pair for `(P₃)`–`(D₃)`, `dualObj₃Param` is not `⊤`. -/
theorem IsPrimalDualOpt₃.dualObj₃Param_ne_top {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F}
    {α : ℝ} {xStar : E} {yStar : F} {betaStar : ℝ}
    (h : IsPrimalDualOpt₃ A M f b α xStar yStar betaStar) :
    dualObj₃Param f b α yStar betaStar ≠ ⊤ := ereal_ne_top_right_of_add_eq_zero h.2.2.2
/-- A primal–dual zero-gap pair for `(P₃)`–`(D₃)` yields a `(P₃)`-optimal `xStar`. -/
theorem IsPrimalDualOpt₃.isPrimalOpt₃ {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F}
    {α : ℝ} {xStar : E} {yStar : F} {betaStar : ℝ}
    (h : IsPrimalDualOpt₃ A M f b α xStar yStar betaStar) :
    IsPrimalOpt₃ A M f b α xStar :=
  ⟨h.1, fun _ hx ↦
    ereal_le_of_add_eq_zero_of_nonneg_add h.2.2.2 (weak_duality₃Param hx h.2.1 h.2.2.1)⟩
/-- A primal–dual zero-gap pair for `(P₃)`–`(D₃)` yields joint `(D₃)` optimality with `betaStar`.
-/
theorem IsPrimalDualOpt₃.isDualOpt₃WithBeta {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F}
    {α : ℝ} {xStar : E} {yStar : F} {betaStar : ℝ}
    (h : IsPrimalDualOpt₃ A M f b α xStar yStar betaStar) :
    IsDualOpt₃WithBeta A M f b α yStar betaStar :=
  ⟨h.2.1, h.2.2.1, fun _ _ hy hβ ↦
    ereal_le_of_add_eq_zero_of_nonneg_add' h.2.2.2 (weak_duality₃Param h.1 hy hβ)⟩
/-- A primal–dual zero-gap pair for `(P₃)`–`(D₃)` yields `(D₃)` optimality in `yStar`. -/
theorem IsPrimalDualOpt₃.isDualOpt₃ {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F}
    {α : ℝ} {xStar : E} {yStar : F} {betaStar : ℝ}
    (h : IsPrimalDualOpt₃ A M f b α xStar yStar betaStar) :
    IsDualOpt₃ A M f b α yStar :=
  h.isDualOpt₃WithBeta.isDualOpt₃
/-- At a primal–dual zero-gap pair for `(P₃)`–`(D₃)`, `dualObj₃` equals `dualObj₃Param` at
`betaStar`. -/
theorem IsPrimalDualOpt₃.dualObj₃_eq {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F}
    {α : ℝ} {xStar : E} {yStar : F} {betaStar : ℝ}
    (h : IsPrimalDualOpt₃ A M f b α xStar yStar betaStar) :
    dualObj₃ f b α yStar = dualObj₃Param f b α yStar betaStar :=
  h.isDualOpt₃WithBeta.dualObj₃_eq

end WeakDuality

/-! ### 4. Induced Atomic Operator Norm and Atom-Identification Tolerances -/

section AtomicOpNormAndTolerances

section BasicNorm

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Induced atomic operator norm `‖M‖_A := sup_{a ∈ A} ‖M a‖`. -/
def atomicOpNorm (A : Set E) (M : E →L[ℝ] F) : ℝ := sSup ((fun a ↦ ‖M a‖) '' A)
/-- Definitional formula for `Papers.arxiv_2107_11373.atomicOpNorm`. -/
theorem atomicOpNorm_def (A : Set E) (M : E →L[ℝ] F) :
    atomicOpNorm A M = sSup ((fun a ↦ ‖M a‖) '' A) := rfl

/-- The induced atomic operator norm is always nonnegative. -/
theorem atomicOpNorm_nonneg (A : Set E) (M : E →L[ℝ] F) : 0 ≤ atomicOpNorm A M :=
  Real.sSup_nonneg fun _ ⟨_, _, ha⟩ ↦ ha ▸ norm_nonneg _

/-- For bounded `A` and `a ∈ A`, `‖M a‖ ≤ atomicOpNorm A M`. -/
theorem norm_map_le_atomicOpNorm {A : Set E} (hA : IsBounded A) (M : E →L[ℝ] F) {a : E}
    (ha : a ∈ A) : ‖M a‖ ≤ atomicOpNorm A M := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hA
  have hbdd : BddAbove ((fun x ↦ ‖M x‖) '' A) := by
    refine ⟨‖M‖ * max R 0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (M.le_opNorm x).trans
      (mul_le_mul_of_nonneg_left ((hR x hx).trans (le_max_left R 0)) (norm_nonneg M))
  exact le_csSup hbdd (Set.mem_image_of_mem _ ha)

end BasicNorm

section AdjointNorm

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- For bounded `A` and `a ∈ A`,
`|⟪a, M.adjoint y₁⟫_ℝ - ⟪a, M.adjoint y₂⟫_ℝ| ≤ atomicOpNorm A M * ‖y₁ - y₂‖`. -/
theorem abs_inner_adjoint_sub_le_atomicOpNorm {A : Set E} (hA : IsBounded A) (M : E →L[ℝ] F)
    {a : E} (ha : a ∈ A) (y₁ y₂ : F) :
    |⟪a, M.adjoint y₁⟫_ℝ - ⟪a, M.adjoint y₂⟫_ℝ| ≤ atomicOpNorm A M * ‖y₁ - y₂‖ := by
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    ← inner_sub_right]
  exact (abs_real_inner_le_norm (M a) (y₁ - y₂)).trans
    (mul_le_mul_of_nonneg_right (norm_map_le_atomicOpNorm hA M ha) (norm_nonneg _))

/-- Lipschitz bound for `y ↦ Convex.supportFun A (M.adjoint y)` on nonempty bounded `A`. -/
theorem abs_supportFun_adjoint_sub_le {A : Set E} (hAne : A.Nonempty) (hAbd : IsBounded A)
    (M : E →L[ℝ] F) (y₁ y₂ : F) :
    |Convex.supportFun A (M.adjoint y₁) - Convex.supportFun A (M.adjoint y₂)| ≤
      atomicOpNorm A M * ‖y₁ - y₂‖ := by
  have hside (u v : F) : Convex.supportFun A (M.adjoint u) -
      Convex.supportFun A (M.adjoint v) ≤ atomicOpNorm A M * ‖u - v‖ := by
    rw [sub_le_iff_le_add, Convex.supportFun_le_iff hAne hAbd]
    intro a ha
    have h1 := Convex.inner_le_supportFun hAbd ha (M.adjoint v)
    have h2 := (le_abs_self _).trans (abs_inner_adjoint_sub_le_atomicOpNorm hAbd M ha u v)
    linarith
  have h2 := hside y₂ y₁
  rw [norm_sub_rev] at h2
  exact abs_le.2 ⟨by linarith, hside y₁ y₂⟩

end AdjointNorm

section TolerancesNoComplete

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Generalized atom-identification tolerance `ε₁` for problem `(P₁)`–`(D₁)`. -/
def epsTol₁ (A : Set E) (M : E →L[ℝ] F) (L : ℝ) (f : F → ℝ) (b y yStar : F) : ℝ :=
  atomicOpNorm A M * Real.sqrt (2 * L * (dualObj₁ f b y - dualObj₁ f b yStar).toReal)
/-- Definitional formula for `Papers.arxiv_2107_11373.epsTol₁`. -/
theorem epsTol₁_def (A : Set E) (M : E →L[ℝ] F) (L : ℝ) (f : F → ℝ) (b y yStar : F) :
    epsTol₁ A M L f b y yStar =
      atomicOpNorm A M * Real.sqrt (2 * L * (dualObj₁ f b y - dualObj₁ f b yStar).toReal) := rfl
/-- Evaluation formula for `Papers.arxiv_2107_11373.epsTol₁`. -/
@[simp, grind =] theorem epsTol₁_apply (A : Set E) (M : E →L[ℝ] F) (L : ℝ) (f : F → ℝ)
    (b y yStar : F) :
    epsTol₁ A M L f b y yStar =
      atomicOpNorm A M * Real.sqrt (2 * L * (dualObj₁ f b y - dualObj₁ f b yStar).toReal) := rfl
/-- `epsTol₁` is always nonnegative. -/
theorem epsTol₁_nonneg (A : Set E) (M : E →L[ℝ] F) (L : ℝ) (f : F → ℝ) (b y yStar : F) :
    0 ≤ epsTol₁ A M L f b y yStar :=
  mul_nonneg (atomicOpNorm_nonneg A M) (Real.sqrt_nonneg _)

/-- Generalized atom-identification tolerance `ε₃` for problem `(P₃)`–`(D₃)`. -/
def epsTol₃ (A : Set E) (M : E →L[ℝ] F) (L : ℝ) (f : F → ℝ) (b : F)
    (α betaLo betaHi : ℝ) (y yStar : F) (betaStar : ℝ) : ℝ :=
  2 * atomicOpNorm A M * Real.sqrt (2 * betaHi * L *
    (max (dualObj₃Param f b α y betaLo) (dualObj₃Param f b α y betaHi) -
      dualObj₃Param f b α yStar betaStar).toReal)
/-- Definitional formula for `Papers.arxiv_2107_11373.epsTol₃`. -/
theorem epsTol₃_def (A : Set E) (M : E →L[ℝ] F) (L : ℝ) (f : F → ℝ) (b : F)
    (α betaLo betaHi : ℝ) (y yStar : F) (betaStar : ℝ) :
    epsTol₃ A M L f b α betaLo betaHi y yStar betaStar =
      2 * atomicOpNorm A M * Real.sqrt (2 * betaHi * L *
        (max (dualObj₃Param f b α y betaLo) (dualObj₃Param f b α y betaHi) -
          dualObj₃Param f b α yStar betaStar).toReal) := rfl
/-- Evaluation formula for `Papers.arxiv_2107_11373.epsTol₃`. -/
@[simp, grind =] theorem epsTol₃_apply (A : Set E) (M : E →L[ℝ] F) (L : ℝ) (f : F → ℝ) (b : F)
    (α betaLo betaHi : ℝ) (y yStar : F) (betaStar : ℝ) :
    epsTol₃ A M L f b α betaLo betaHi y yStar betaStar =
      2 * atomicOpNorm A M * Real.sqrt (2 * betaHi * L *
        (max (dualObj₃Param f b α y betaLo) (dualObj₃Param f b α y betaHi) -
          dualObj₃Param f b α yStar betaStar).toReal) := rfl
/-- `epsTol₃` is always nonnegative. -/
theorem epsTol₃_nonneg (A : Set E) (M : E →L[ℝ] F) (L : ℝ) (f : F → ℝ) (b : F)
    (α betaLo betaHi : ℝ) (y yStar : F) (betaStar : ℝ) :
    0 ≤ epsTol₃ A M L f b α betaLo betaHi y yStar betaStar :=
  mul_nonneg (mul_nonneg (by norm_num) (atomicOpNorm_nonneg A M)) (Real.sqrt_nonneg _)

end TolerancesNoComplete

section ToleranceTwo

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Generalized atom-identification tolerance `ε₂` for problem `(P₂)`–`(D₂)`. -/
def epsTol₂ (A : Set E) (M : E →L[ℝ] F) (L : ℝ) (f : F → ℝ) (b : F) (τ : ℝ)
    (y yStar : F) : ℝ :=
  2 * atomicOpNorm A M *
    Real.sqrt (2 * L * (dualObj₂ A M f b τ y - dualObj₂ A M f b τ yStar).toReal)
/-- Definitional formula for `Papers.arxiv_2107_11373.epsTol₂`. -/
theorem epsTol₂_def (A : Set E) (M : E →L[ℝ] F) (L : ℝ) (f : F → ℝ) (b : F) (τ : ℝ)
    (y yStar : F) :
    epsTol₂ A M L f b τ y yStar =
      2 * atomicOpNorm A M *
        Real.sqrt (2 * L * (dualObj₂ A M f b τ y - dualObj₂ A M f b τ yStar).toReal) := rfl
/-- Evaluation formula for `Papers.arxiv_2107_11373.epsTol₂`. -/
@[simp, grind =] theorem epsTol₂_apply (A : Set E) (M : E →L[ℝ] F) (L : ℝ) (f : F → ℝ) (b : F)
    (τ : ℝ) (y yStar : F) :
    epsTol₂ A M L f b τ y yStar =
      2 * atomicOpNorm A M *
        Real.sqrt (2 * L * (dualObj₂ A M f b τ y - dualObj₂ A M f b τ yStar).toReal) := rfl
/-- `epsTol₂` is always nonnegative. -/
theorem epsTol₂_nonneg (A : Set E) (M : E →L[ℝ] F) (L : ℝ) (f : F → ℝ) (b : F) (τ : ℝ)
    (y yStar : F) : 0 ≤ epsTol₂ A M L f b τ y yStar :=
  mul_nonneg (mul_nonneg (by norm_num) (atomicOpNorm_nonneg A M)) (Real.sqrt_nonneg _)

end ToleranceTwo

end AtomicOpNormAndTolerances

/-! ### 5. Polyhedral Essential Cones, Spans, Centrosymmetry, and `δ`-Nondegeneracy -/

section PolyhedralAndRecovery

section CentrosymmetryDef

variable {E : Type*} [Neg E]

/-- A set `A` is centrosymmetric if `a ∈ A ↔ -a ∈ A` for every `a`. -/
def IsCentrosymmetric (A : Set E) : Prop := ∀ a, a ∈ A ↔ -a ∈ A
/-- Definitional formula for `Papers.arxiv_2107_11373.IsCentrosymmetric`. -/
theorem isCentrosymmetric_def (A : Set E) :
    IsCentrosymmetric A = ∀ a, a ∈ A ↔ -a ∈ A := rfl
/-- Characterization of `Papers.arxiv_2107_11373.IsCentrosymmetric`. -/
@[simp, grind =] theorem isCentrosymmetric_iff {A : Set E} :
    IsCentrosymmetric A ↔ ∀ a, a ∈ A ↔ -a ∈ A := Iff.rfl

end CentrosymmetryDef

section CentrosymmetryCone

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma neg_mem_cone_of_isCentrosymmetric {A : Set E} (hsym : IsCentrosymmetric A)
    {x : E} (hx : x ∈ Convex.cone A) : -x ∈ Convex.cone A := by
  rw [Convex.cone_def] at hx ⊢
  have hneg : -x ∈ (-1 : ℝ) • convexHull ℝ (Convex.ray A) := ⟨x, hx, by simp⟩
  rw [← convexHull_smul] at hneg
  refine convexHull_mono (fun y hy ↦ ?_) hneg
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨t, ht, a, ha, rfl⟩ := (Convex.mem_ray_iff).1 hz
  exact (Convex.mem_ray_iff).2 ⟨t, ht, -a, (hsym a).1 ha, by simp [smul_neg]⟩

private lemma add_mem_cone {A : Set E} {x y : E} (hx : x ∈ Convex.cone A)
    (hy : y ∈ Convex.cone A) : x + y ∈ Convex.cone A := by
  have hx2 : (2 : ℝ) • x ∈ Convex.cone A := Convex.smul_mem_cone (by norm_num) hx
  have hy2 : (2 : ℝ) • y ∈ Convex.cone A := Convex.smul_mem_cone (by norm_num) hy
  have hmid := Convex.convex_cone A hx2 hy2 (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  simpa [smul_smul] using hmid

/-- For any nonempty centrosymmetric set `A`, `Convex.cone A = (Submodule.span ℝ A : Set E)`. -/
theorem IsCentrosymmetric.cone_eq_span {A : Set E} (hA : A.Nonempty)
    (hsym : IsCentrosymmetric A) :
    Convex.cone A = (Submodule.span ℝ A : Set E) := by
  refine Subset.antisymm ?_ ?_
  · rw [Convex.cone_def]
    refine convexHull_min (fun x hx ↦ ?_) (Submodule.span ℝ A).convex
    obtain ⟨t, _, a, ha, rfl⟩ := (Convex.mem_ray_iff).1 hx
    exact Submodule.smul_mem _ t (Submodule.subset_span ha)
  · intro x hx
    refine Submodule.span_induction (fun a ha ↦ Convex.subset_cone A ha) ?_ ?_ ?_ hx
    · rw [Convex.cone_def]
      exact subset_convexHull ℝ (Convex.ray A) (Convex.zero_mem_ray_of_nonempty hA)
    · intro _ _ _ _ hu hv
      exact add_mem_cone hu hv
    · intro r u _ hu
      rcases le_or_gt 0 r with hr | hr
      · exact Convex.smul_mem_cone hr hu
      · have hneg : (-r) • (-u) ∈ Convex.cone A :=
          Convex.smul_mem_cone (neg_pos.2 hr).le (neg_mem_cone_of_isCentrosymmetric hsym hu)
        simpa [smul_neg, neg_smul] using hneg

end CentrosymmetryCone

section TopKAndPolyhedral

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `Ak` is a top-`k` subset of `A` in direction `z`: `Ak ⊆ A`, `Ak.Finite`,
`Ak.ncard = min k A.ncard`, and `⟪z, a₂⟫_ℝ ≤ ⟪z, a₁⟫_ℝ` for `a₁ ∈ Ak`, `a₂ ∈ A \ Ak`. -/
def IsTopKAtoms (A : Set E) (k : ℕ) (z : E) (Ak : Set E) : Prop :=
  Ak ⊆ A ∧ Ak.Finite ∧ Ak.ncard = min k A.ncard ∧
    ∀ a₁ ∈ Ak, ∀ a₂ ∈ A \ Ak, ⟪z, a₂⟫_ℝ ≤ ⟪z, a₁⟫_ℝ
/-- Definitional formula for `Papers.arxiv_2107_11373.IsTopKAtoms`. -/
theorem isTopKAtoms_def (A : Set E) (k : ℕ) (z : E) (Ak : Set E) :
    IsTopKAtoms A k z Ak =
      (Ak ⊆ A ∧ Ak.Finite ∧ Ak.ncard = min k A.ncard ∧
        ∀ a₁ ∈ Ak, ∀ a₂ ∈ A \ Ak, ⟪z, a₂⟫_ℝ ≤ ⟪z, a₁⟫_ℝ) := rfl
/-- Characterization of `Papers.arxiv_2107_11373.IsTopKAtoms`. -/
@[simp, grind =] theorem isTopKAtoms_iff {A : Set E} {k : ℕ} {z : E} {Ak : Set E} :
    IsTopKAtoms A k z Ak ↔
      Ak ⊆ A ∧ Ak.Finite ∧ Ak.ncard = min k A.ncard ∧
        ∀ a₁ ∈ Ak, ∀ a₂ ∈ A \ Ak, ⟪z, a₂⟫_ℝ ≤ ⟪z, a₁⟫_ℝ := Iff.rfl

/-- Existence of a top-`k` atom set for every finite atomic set `A`, `k : ℕ`, and `z : E`. -/
theorem IsTopKAtoms.exists {A : Set E} (hA : A.Finite) (k : ℕ) (z : E) :
    ∃ Ak, IsTopKAtoms A k z Ak := by
  classical
  induction k with
  | zero =>
    exact ⟨∅, empty_subset A, finite_empty, by simp, fun _ h ↦ False.elim h⟩
  | succ k ih =>
    obtain ⟨Ak, hAk_sub, hAk_fin, hAk_card, hAk_top⟩ := ih
    by_cases hlt : Ak.ncard < A.ncard
    · have hk_lt : k < A.ncard := by
        rw [hAk_card] at hlt
        rcases min_cases k A.ncard with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have hk_eq : Ak.ncard = k := by rw [hAk_card, min_eq_left hk_lt.le]
      have hdiff_ne : (hA.toFinset \ hAk_fin.toFinset).Nonempty := by
        rw [← Finset.card_pos]
        have hsub : hAk_fin.toFinset ⊆ hA.toFinset := fun x hx ↦
          (Set.Finite.mem_toFinset hA).2 (hAk_sub ((Set.Finite.mem_toFinset hAk_fin).1 hx))
        rw [Finset.card_sdiff_of_subset hsub, ← Set.ncard_eq_toFinset_card A hA,
          ← Set.ncard_eq_toFinset_card Ak hAk_fin]
        omega
      obtain ⟨a₀, ha₀_mem, ha₀_max⟩ :=
        Finset.exists_max_image (hA.toFinset \ hAk_fin.toFinset) (fun a ↦ ⟪z, a⟫_ℝ) hdiff_ne
      rw [Finset.mem_sdiff, Set.Finite.mem_toFinset hA, Set.Finite.mem_toFinset hAk_fin]
        at ha₀_mem
      refine ⟨insert a₀ Ak, insert_subset_iff.2 ⟨ha₀_mem.1, hAk_sub⟩, hAk_fin.insert a₀, ?_, ?_⟩
      · rw [Set.ncard_insert_of_notMem ha₀_mem.2 hAk_fin, hk_eq, min_eq_left hk_lt]
      · intro a₁ ha₁ a₂ ha₂
        have ha₂_diff : a₂ ∈ A \ Ak := ⟨ha₂.1, fun h ↦ ha₂.2 (mem_insert_of_mem a₀ h)⟩
        rcases mem_insert_iff.1 ha₁ with rfl | ha₁_Ak
        · exact ha₀_max a₂ (Finset.mem_sdiff.2
            ⟨(Set.Finite.mem_toFinset hA).2 ha₂_diff.1,
             fun h ↦ ha₂_diff.2 ((Set.Finite.mem_toFinset hAk_fin).1 h)⟩)
        · exact hAk_top a₁ ha₁_Ak a₂ ha₂_diff
    · have hge : A.ncard ≤ k := (hAk_card ▸ not_lt.1 hlt).trans (min_le_left _ _)
      refine ⟨Ak, hAk_sub, hAk_fin, ?_, hAk_top⟩
      rw [hAk_card, min_eq_right hge, min_eq_right (hge.trans (Nat.le_succ k))]

/-- Polyhedral essential cone predicate: `C = Convex.cone Ak` for a top-`k` subset `Ak`. -/
def IsEssConePolyhedral (A : Set E) (k : ℕ) (z : E) (C : Set E) : Prop :=
  ∃ Ak, IsTopKAtoms A k z Ak ∧ C = Convex.cone Ak
/-- Definitional formula for `Papers.arxiv_2107_11373.IsEssConePolyhedral`. -/
theorem isEssConePolyhedral_def (A : Set E) (k : ℕ) (z : E) (C : Set E) :
    IsEssConePolyhedral A k z C = ∃ Ak, IsTopKAtoms A k z Ak ∧ C = Convex.cone Ak := rfl
/-- Characterization of `Papers.arxiv_2107_11373.IsEssConePolyhedral`. -/
@[simp, grind =] theorem isEssConePolyhedral_iff {A : Set E} {k : ℕ} {z : E} {C : Set E} :
    IsEssConePolyhedral A k z C ↔ ∃ Ak, IsTopKAtoms A k z Ak ∧ C = Convex.cone Ak := Iff.rfl

/-- Every point of a polyhedral essential cone has atomic cardinality at most `k`. -/
theorem IsEssConePolyhedral.card_le {A : Set E} {k : ℕ} {z : E} {C : Set E}
    (hC : IsEssConePolyhedral A k z C) {x : E} (hx : x ∈ C) :
    Convex.atomicCard A x ≤ (k : ℕ∞) := by
  obtain ⟨Ak, ⟨hAk_sub, hAk_fin, hAk_card, _⟩, rfl⟩ := hC
  refine (atomicCard_le_of_mem_cone hAk_sub hx).trans ?_
  rw [← hAk_fin.cast_ncard_eq, hAk_card]
  exact Nat.cast_le.2 (min_le_left k A.ncard)

/-- Polyhedral essential span predicate: `C = (Submodule.span ℝ Ak : Set E)` for top-`k` `Ak`.
-/
def IsEssSpanPolyhedral (A : Set E) (k : ℕ) (z : E) (C : Set E) : Prop :=
  ∃ Ak, IsTopKAtoms A k z Ak ∧ C = (Submodule.span ℝ Ak : Set E)
/-- Definitional formula for `Papers.arxiv_2107_11373.IsEssSpanPolyhedral`. -/
theorem isEssSpanPolyhedral_def (A : Set E) (k : ℕ) (z : E) (C : Set E) :
    IsEssSpanPolyhedral A k z C =
      ∃ Ak, IsTopKAtoms A k z Ak ∧ C = (Submodule.span ℝ Ak : Set E) := rfl
/-- Characterization of `Papers.arxiv_2107_11373.IsEssSpanPolyhedral`. -/
@[simp, grind =] theorem isEssSpanPolyhedral_iff {A : Set E} {k : ℕ} {z : E} {C : Set E} :
    IsEssSpanPolyhedral A k z C ↔
      ∃ Ak, IsTopKAtoms A k z Ak ∧ C = (Submodule.span ℝ Ak : Set E) := Iff.rfl

/-- When `A` is centrosymmetric, every point of a polyhedral essential span has atomic cardinality
at most `k`. -/
theorem IsEssSpanPolyhedral.card_le {A : Set E} (hsym : IsCentrosymmetric A) {k : ℕ} {z : E}
    {C : Set E} (hC : IsEssSpanPolyhedral A k z C) {x : E} (hx : x ∈ C) :
    Convex.atomicCard A x ≤ (k : ℕ∞) := by
  classical
  obtain ⟨Ak, ⟨hAk_sub, hAk_fin, hAk_card, _⟩, rfl⟩ := hC
  change x ∈ Submodule.span ℝ Ak at hx
  obtain ⟨g, hg⟩ := (Finsupp.mem_span_iff_linearCombination ℝ Ak x).1 hx
  let φ' : Ak → A := fun b ↦
    if 0 ≤ g b then ⟨b.1, hAk_sub b.2⟩ else ⟨-b.1, (hsym b.1).1 (hAk_sub b.2)⟩
  let w' : Ak → ℝ := fun b ↦ if 0 ≤ g b then g b else -g b
  let d : A →₀ ℝ := ∑ b ∈ g.support, Finsupp.single (φ' b) (w' b)
  have hd_nonneg : ∀ b : A, 0 ≤ d b := fun b ↦ by
    rw [finsupp_finset_sum_apply]
    exact Finset.sum_nonneg fun i _ ↦ by
      rw [Finsupp.single_apply]; split_ifs
      · dsimp only [w']; split_ifs <;> linarith
      · exact le_rfl
  have hd_sum : d.sum (fun b r ↦ r • (b : E)) = x := by
    let eval : (A →₀ ℝ) →ₗ[ℝ] E := Finsupp.linearCombination ℝ Subtype.val
    have heval : ∀ c' : A →₀ ℝ, eval c' = c'.sum (fun b r ↦ r • (b : E)) := fun c' ↦ by
      simp [eval, Finsupp.linearCombination_apply]
    have hlhs : d.sum (fun b r ↦ r • (b : E)) =
        ∑ b ∈ g.support, eval (Finsupp.single (φ' b) (w' b)) := by
      rw [← heval]; dsimp only [d]; rw [map_sum]
    rw [hlhs, ← hg, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [show eval (Finsupp.single (φ' b) (w' b)) = w' b • ((φ' b : A) : E) by
      simp [eval, Finsupp.linearCombination_single]]
    by_cases hgb : 0 ≤ g b
    · simp [φ', w', hgb]
    · simp [φ', w', hgb, smul_neg, neg_smul]
  have hd_supp : d.support ⊆ g.support.image φ' := fun b hb ↦ by
    by_contra hnot
    have hdb : d b = 0 := by
      rw [finsupp_finset_sum_apply]
      exact Finset.sum_eq_zero fun i hi ↦ by
        rw [Finsupp.single_apply, ite_eq_right]
        exact fun heq ↦ absurd (Finset.mem_image.2 ⟨i, hi, heq⟩) hnot
    exact Finsupp.mem_support_iff.1 hb hdb
  have hcard_d : d.support.card ≤ k := by
    have h1 : d.support.card ≤ g.support.card :=
      (Finset.card_le_card hd_supp).trans Finset.card_image_le
    have h2 : g.support.card ≤ hAk_fin.toFinset.card := by
      rw [← Finset.card_image_of_injective g.support Subtype.val_injective]
      refine Finset.card_le_card fun z hz ↦ ?_
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hz
      exact (Set.Finite.mem_toFinset hAk_fin).2 b.2
    have h3 : hAk_fin.toFinset.card ≤ k := by
      rw [← Set.ncard_eq_toFinset_card Ak hAk_fin, hAk_card]; exact min_le_left k A.ncard
    exact h1.trans (h2.trans h3)
  calc Convex.atomicCard A x ≤ (d.support.card : ℕ∞) := by
        rw [Convex.atomicCard_def]; exact sInf_le ⟨d, hd_nonneg, hd_sum, rfl⟩
    _ ≤ (k : ℕ∞) := Nat.cast_le.2 hcard_d

end TopKAndPolyhedral

section NondegenerateAndRecovery

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- `δ`-nondegeneracy condition for a primal–dual pair `(xStar, yStar)` relative to an atomic
support `S` of `xStar`. -/
def IsDeltaNondegenerate (A : Set E) (M : E →L[ℝ] F) (xStar : E) (S : Set E) (yStar : F)
    (δ : ℝ) : Prop :=
  0 < δ ∧ Convex.IsAtomicSupport A xStar S ∧
    ∀ a ∈ A, a ∈ S ∨
      ((⟪a, M.adjoint yStar⟫_ℝ : EReal) ≤ Convex.erealSupportFun A (M.adjoint yStar) - (δ : EReal))
/-- Definitional formula for `Papers.arxiv_2107_11373.IsDeltaNondegenerate`. -/
theorem isDeltaNondegenerate_def (A : Set E) (M : E →L[ℝ] F) (xStar : E) (S : Set E) (yStar : F)
    (δ : ℝ) :
    IsDeltaNondegenerate A M xStar S yStar δ =
      (0 < δ ∧ Convex.IsAtomicSupport A xStar S ∧
        ∀ a ∈ A, a ∈ S ∨ ((⟪a, M.adjoint yStar⟫_ℝ : EReal) ≤
          Convex.erealSupportFun A (M.adjoint yStar) - (δ : EReal))) := rfl
/-- Characterization of `Papers.arxiv_2107_11373.IsDeltaNondegenerate`. -/
@[simp, grind =] theorem isDeltaNondegenerate_iff {A : Set E} {M : E →L[ℝ] F} {xStar : E}
    {S : Set E} {yStar : F} {δ : ℝ} :
    IsDeltaNondegenerate A M xStar S yStar δ ↔
      0 < δ ∧ Convex.IsAtomicSupport A xStar S ∧
        ∀ a ∈ A, a ∈ S ∨ ((⟪a, M.adjoint yStar⟫_ℝ : EReal) ≤
          Convex.erealSupportFun A (M.adjoint yStar) - (δ : EReal)) := Iff.rfl

end NondegenerateAndRecovery

section ConeRecovery

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- Optimality predicate for the reduced primal-retrieval subproblem over `C`. -/
def IsConeRecoveredSol (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (C : Set E) (xHat : E) : Prop :=
  xHat ∈ C ∧ ∀ x ∈ C, f (b - M xHat) ≤ f (b - M x)
/-- Definitional formula for `Papers.arxiv_2107_11373.IsConeRecoveredSol`. -/
theorem isConeRecoveredSol_def (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (C : Set E) (xHat : E) :
    IsConeRecoveredSol M f b C xHat =
      (xHat ∈ C ∧ ∀ x ∈ C, f (b - M xHat) ≤ f (b - M x)) := rfl
/-- Characterization of `Papers.arxiv_2107_11373.IsConeRecoveredSol`. -/
@[simp, grind =] theorem isConeRecoveredSol_iff {M : E →L[ℝ] F} {f : F → ℝ} {b : F}
    {C : Set E} {xHat : E} :
    IsConeRecoveredSol M f b C xHat ↔
      xHat ∈ C ∧ ∀ x ∈ C, f (b - M xHat) ≤ f (b - M x) := Iff.rfl

/-- Stopping criterion `f (b - M xHat) ≤ α + ε` of the primal-retrieval algorithm at tolerance
`ε ≥ 0`. -/
def IsAlgStoppingAt (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (α ε : ℝ) (xHat : E) : Prop :=
  f (b - M xHat) ≤ α + ε
/-- Definitional formula for `Papers.arxiv_2107_11373.IsAlgStoppingAt`. -/
theorem isAlgStoppingAt_def (M : E →L[ℝ] F) (f : F → ℝ) (b : F) (α ε : ℝ) (xHat : E) :
    IsAlgStoppingAt M f b α ε xHat = (f (b - M xHat) ≤ α + ε) := rfl
/-- Characterization of `Papers.arxiv_2107_11373.IsAlgStoppingAt`. -/
@[simp, grind =] theorem isAlgStoppingAt_iff {M : E →L[ℝ] F} {f : F → ℝ} {b : F} {α ε : ℝ}
    {xHat : E} : IsAlgStoppingAt M f b α ε xHat ↔ f (b - M xHat) ≤ α + ε := Iff.rfl

end ConeRecovery

section AlgStoppingFeasible

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- Any recovered iterate `xHat` satisfying `IsAlgStoppingAt M f b α ε xHat` and
`Convex.atomicCard A xHat ≤ k` is `ε`-feasible (`IsMainFeasible A M f b (α + ε) k xHat`). -/
theorem IsAlgStoppingAt.isMainFeasible_add_eps {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F}
    {α ε : ℝ} {k : ℕ} {xHat : E} (hstop : IsAlgStoppingAt M f b α ε xHat)
    (hcard : Convex.atomicCard A xHat ≤ (k : ℕ∞)) :
    IsMainFeasible A M f b (α + ε) k xHat :=
  ⟨hstop, hcard⟩

end AlgStoppingFeasible

end PolyhedralAndRecovery

end Papers.arxiv_2107_11373

end
