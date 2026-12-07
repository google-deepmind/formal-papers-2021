module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jochen Schmid and Miltiadis Poursanidis, "Approximate solutions of convex semi-infinite
optimization problems in finitely many iterations", arXiv:2105.08417,
https://arxiv.org/abs/2105.08417. Original paper copyright (c) 2021 Jochen Schmid and
Miltiadis Poursanidis, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.NonlinearProgramming.SemiInfinite.Basic
public import PaperLib.Optimization.NonlinearProgramming.SemiInfinite.ConvergenceRate
public import PaperLib.Optimization.NonlinearProgramming.SemiInfinite.LocalReduction
public import PaperLib.Optimization.NonlinearProgramming.SemiInfinite.Restricted

/-!
# Convex Semi-Infinite Optimization: Preliminaries and Restricted Convergence

Formalization of Sections 1 and 2 of Jochen Schmid and Miltiadis Poursanidis, *Approximate
solutions of convex semi-infinite optimization problems in finitely many iterations*
(`arXiv:2105.08417`), built over `PaperLib.Optimization.SemiInfinite` and
`TauCeti.IsApproxMinOn`:

1. **Approximate SIP and auxiliary-maximization solutions
   (`Papers.arxiv_2105_08417.IsSipApproxSol`,
   `Papers.arxiv_2105_08417.IsAuxApproxMax`)**: wrappers around `TauCeti.IsApproxMinOn`,
   `Optimization.sipFeasibleSet`, `Optimization.sipStrictFeasibleSet`, and
   `Optimization.sipModulus`, with unfolding, feasibility/membership, infimum, pointwise comparison,
   tolerance monotonicity, and compact-domain attainment APIs.
2. **Standing continuity and strict-convexity conditions
   (`Papers.arxiv_2105_08417.IsSipContinuous`,
   `Papers.arxiv_2105_08417.IsSipContinuousOn`,
   `Papers.arxiv_2105_08417.IsSipStrictlyConvex`)**: compact-metric
   continuity on abstract spaces and subsets `X : Set E`, strict convexity on compact convex `X`
   in a normed space, and subtype transfer `.to_isSipContinuous`.
3. **Solvability, restricted convergence rate, Lipschitz linear rate, and quasiconvex gap**:
   existence and uniqueness of exact SIP solutions, quantitative modulus-of-continuity rate and
   monotone convergence as `ε → 0⁺`, linear convergence rate for Lipschitz objectives, and the
   quasiconvex non-convergence counterexample on `[-2, 2]` with concrete witness.

## Main declarations

- `Papers.arxiv_2105_08417.IsSipApproxSol`, `Papers.arxiv_2105_08417.isSipApproxSol_def`,
  `Papers.arxiv_2105_08417.isSipApproxSol_iff`, `Papers.arxiv_2105_08417.IsSipApproxSol.mem`,
  `Papers.arxiv_2105_08417.IsSipApproxSol.le_sInf_add`,
  `Papers.arxiv_2105_08417.IsSipApproxSol.le_of_mem`,
  `Papers.arxiv_2105_08417.IsSipApproxSol.mono`,
  `Papers.arxiv_2105_08417.IsSipApproxSol.le_sInf_add_of_subset`,
  `Papers.arxiv_2105_08417.isSipApproxSol_iff_forall_le_of_isCompact`,
  `Papers.arxiv_2105_08417.exists_isSipApproxSol_of_isCompact`.
- `Papers.arxiv_2105_08417.IsAuxApproxMax`, `Papers.arxiv_2105_08417.isAuxApproxMax_def`,
  `Papers.arxiv_2105_08417.isAuxApproxMax_iff`, `Papers.arxiv_2105_08417.IsAuxApproxMax.mem`,
  `Papers.arxiv_2105_08417.IsAuxApproxMax.le_sInf_add`,
  `Papers.arxiv_2105_08417.IsAuxApproxMax.le_of_mem`,
  `Papers.arxiv_2105_08417.IsAuxApproxMax.le_add`,
  `Papers.arxiv_2105_08417.IsAuxApproxMax.le_add_of_isCompact`,
  `Papers.arxiv_2105_08417.IsAuxApproxMax.mono`,
  `Papers.arxiv_2105_08417.isAuxApproxMax_iff_forall_le_of_isCompact`,
  `Papers.arxiv_2105_08417.exists_isAuxApproxMax_of_isCompact`.
- `Papers.arxiv_2105_08417.IsSipContinuous`, `Papers.arxiv_2105_08417.isSipContinuous_def`,
  `Papers.arxiv_2105_08417.isSipContinuous_iff`,
  `Papers.arxiv_2105_08417.isSipContinuous_of_continuous`,
  `Papers.arxiv_2105_08417.IsSipContinuous.nonempty_domain`,
  `Papers.arxiv_2105_08417.IsSipContinuous.compactSpace_domain`,
  `Papers.arxiv_2105_08417.IsSipContinuous.nonempty_param`,
  `Papers.arxiv_2105_08417.IsSipContinuous.compactSpace_param`,
  `Papers.arxiv_2105_08417.IsSipContinuous.nonempty_index`,
  `Papers.arxiv_2105_08417.IsSipContinuous.finite_index`,
  `Papers.arxiv_2105_08417.IsSipContinuous.continuous_f`,
  `Papers.arxiv_2105_08417.IsSipContinuous.continuous_g`,
  `Papers.arxiv_2105_08417.IsSipContinuous.to_isSipContinuousOn`,
  `Papers.arxiv_2105_08417.IsSipContinuousOn`, `Papers.arxiv_2105_08417.isSipContinuousOn_def`,
  `Papers.arxiv_2105_08417.isSipContinuousOn_iff`,
  `Papers.arxiv_2105_08417.IsSipContinuousOn.nonempty`,
  `Papers.arxiv_2105_08417.IsSipContinuousOn.isCompact`,
  `Papers.arxiv_2105_08417.IsSipContinuousOn.nonempty_param`,
  `Papers.arxiv_2105_08417.IsSipContinuousOn.compactSpace_param`,
  `Papers.arxiv_2105_08417.IsSipContinuousOn.nonempty_index`,
  `Papers.arxiv_2105_08417.IsSipContinuousOn.finite_index`,
  `Papers.arxiv_2105_08417.IsSipContinuousOn.continuousOn_f`,
  `Papers.arxiv_2105_08417.IsSipContinuousOn.continuousOn_g`,
  `Papers.arxiv_2105_08417.IsSipContinuousOn.continuousOn_g_left`,
  `Papers.arxiv_2105_08417.IsSipContinuousOn.continuousOn_g_right`,
  `Papers.arxiv_2105_08417.IsSipContinuousOn.to_isSipContinuous`.
- `Papers.arxiv_2105_08417.IsSipStrictlyConvex`,
  `Papers.arxiv_2105_08417.isSipStrictlyConvex_def`,
  `Papers.arxiv_2105_08417.isSipStrictlyConvex_iff`,
  `Papers.arxiv_2105_08417.IsSipStrictlyConvex.nonempty`,
  `Papers.arxiv_2105_08417.IsSipStrictlyConvex.isCompact`,
  `Papers.arxiv_2105_08417.IsSipStrictlyConvex.convex`,
  `Papers.arxiv_2105_08417.IsSipStrictlyConvex.nonempty_param`,
  `Papers.arxiv_2105_08417.IsSipStrictlyConvex.compactSpace_param`,
  `Papers.arxiv_2105_08417.IsSipStrictlyConvex.nonempty_index`,
  `Papers.arxiv_2105_08417.IsSipStrictlyConvex.finite_index`,
  `Papers.arxiv_2105_08417.IsSipStrictlyConvex.continuousOn_f`,
  `Papers.arxiv_2105_08417.IsSipStrictlyConvex.strictConvexOn_f`,
  `Papers.arxiv_2105_08417.IsSipStrictlyConvex.continuousOn_g`,
  `Papers.arxiv_2105_08417.IsSipStrictlyConvex.convexOn_g`,
  `Papers.arxiv_2105_08417.IsSipStrictlyConvex.to_isSipContinuousOn`,
  `Papers.arxiv_2105_08417.IsSipStrictlyConvex.to_isSipContinuous`.
- `Papers.arxiv_2105_08417.exists_isMinOn_sip_of_isSipContinuous`,
  `Papers.arxiv_2105_08417.exists_isMinOn_sip_of_isSipContinuousOn`,
  `Papers.arxiv_2105_08417.existsUnique_isMinOn_sip_of_isSipStrictlyConvex`,
  `Papers.arxiv_2105_08417.sInf_sipFeasibleSet_le_add_sipModulus_paper`,
  `Papers.arxiv_2105_08417.tendsto_and_monotoneOn_sInf_sipFeasibleSet_paper`,
  `Papers.arxiv_2105_08417.sInf_sipFeasibleSet_le_add_mul_of_lipschitzOnWith_paper`,
  `Papers.arxiv_2105_08417.quasiconvex_gap_example`,
  `Papers.arxiv_2105_08417.quasiconvex_gap_witness`.

## Source correspondence

Anchored to `main.tex` (Sections 1–2, `arXiv:2105.08417v2`):
- Eq. (1.1), Eq. (1.3), and Eq. (1.7): `Optimization.sipFeasibleSet`.
- Eq. (1.2): `Papers.arxiv_2105_08417.IsSipApproxSol`.
- Eq. (1.6): `Papers.arxiv_2105_08417.IsAuxApproxMax`.
- Eq. (1.9): `Optimization.sipModulus`.
- Condition 2.1: `Papers.arxiv_2105_08417.IsSipContinuous`,
  `Papers.arxiv_2105_08417.IsSipContinuousOn`.
- Condition 2.2: `Papers.arxiv_2105_08417.IsSipStrictlyConvex`.
- Proposition 2.3:
  `Papers.arxiv_2105_08417.exists_isMinOn_sip_of_isSipContinuous`,
  `Papers.arxiv_2105_08417.existsUnique_isMinOn_sip_of_isSipStrictlyConvex`.
- Proposition 2.4 (Eq. (2.1), Eq. (2.2), Eq. (2.3)):
  `Optimization.sipStrictFeasibleSet`,
  `Papers.arxiv_2105_08417.sInf_sipFeasibleSet_le_add_sipModulus_paper`,
  `Papers.arxiv_2105_08417.tendsto_and_monotoneOn_sInf_sipFeasibleSet_paper`.
- Corollary 2.5 (lines 387–404):
  `Papers.arxiv_2105_08417.sInf_sipFeasibleSet_le_add_mul_of_lipschitzOnWith_paper`.
- Example 2.6 (lines 420–442):
  `Papers.arxiv_2105_08417.quasiconvex_gap_example`,
  `Papers.arxiv_2105_08417.quasiconvex_gap_witness`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped NNReal

open PaperLib.Optimization

namespace Papers.arxiv_2105_08417

/-! ### 1. Approximate Solutions of Restricted SIP and Auxiliary Maximization Problems -/

section ApproxSolutions

variable {E Y ι : Type*}

/-- A point `x : E` is a `δ`-approximate solution of the `ε`-restricted semi-infinite optimization
problem on `X : Set E` with objective `f`, constraint family `g`, and parameter subset `Ystar`,
meaning `TauCeti.IsApproxMinOn f (Optimization.sipFeasibleSet X g ε Ystar) δ x`. -/
@[expose] def IsSipApproxSol (X : Set E) (f : E → ℝ) (g : ι → E → Y → ℝ)
    (ε : ℝ) (Ystar : Set Y) (δ : ℝ) (x : E) : Prop :=
  TauCeti.IsApproxMinOn f (sipFeasibleSet X g ε Ystar) δ x

/-- Definitional expansion of `Papers.arxiv_2105_08417.IsSipApproxSol` in terms of
`TauCeti.IsApproxMinOn`. -/
theorem isSipApproxSol_def (X : Set E) (f : E → ℝ) (g : ι → E → Y → ℝ)
    (ε : ℝ) (Ystar : Set Y) (δ : ℝ) (x : E) :
    IsSipApproxSol X f g ε Ystar δ x =
      TauCeti.IsApproxMinOn f (sipFeasibleSet X g ε Ystar) δ x := rfl

/-- Characterization of `Papers.arxiv_2105_08417.IsSipApproxSol` via feasibility and the infimum
bound. -/
@[simp, grind =]
theorem isSipApproxSol_iff {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ}
    {ε : ℝ} {Ystar : Set Y} {δ : ℝ} {x : E} :
    IsSipApproxSol X f g ε Ystar δ x ↔
      x ∈ sipFeasibleSet X g ε Ystar ∧ f x ≤ sInf (f '' sipFeasibleSet X g ε Ystar) + δ :=
  TauCeti.isApproxMinOn_iff

/-- Feasibility projection from `Papers.arxiv_2105_08417.IsSipApproxSol`. -/
theorem IsSipApproxSol.mem {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ}
    {ε : ℝ} {Ystar : Set Y} {δ : ℝ} {x : E} (h : IsSipApproxSol X f g ε Ystar δ x) :
    x ∈ sipFeasibleSet X g ε Ystar :=
  TauCeti.IsApproxMinOn.mem h

/-- Objective infimum bound from `Papers.arxiv_2105_08417.IsSipApproxSol`. -/
theorem IsSipApproxSol.le_sInf_add {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ}
    {ε : ℝ} {Ystar : Set Y} {δ : ℝ} {x : E} (h : IsSipApproxSol X f g ε Ystar δ x) :
    f x ≤ sInf (f '' sipFeasibleSet X g ε Ystar) + δ :=
  TauCeti.IsApproxMinOn.le_sInf_add h

/-- Pointwise objective comparison against any feasible point `x'` when `f` is bounded below on
`Optimization.sipFeasibleSet X g ε Ystar`. -/
theorem IsSipApproxSol.le_of_mem {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ}
    {ε : ℝ} {Ystar : Set Y} {δ : ℝ} {x : E} (h : IsSipApproxSol X f g ε Ystar δ x)
    (hbdd : BddBelow (f '' sipFeasibleSet X g ε Ystar))
    {x' : E} (hx' : x' ∈ sipFeasibleSet X g ε Ystar) :
    f x ≤ f x' + δ :=
  h.le_sInf_add.trans (add_le_add_left (csInf_le hbdd (mem_image_of_mem f hx')) δ)

/-- Relaxation comparison for `Papers.arxiv_2105_08417.IsSipApproxSol`: if `Ystar ⊆ Yfull`, `f` is
bounded
below on `Optimization.sipFeasibleSet X g ε Ystar`, and `Optimization.sipFeasibleSet X g ε Yfull` is
nonempty, then `f x ≤ sInf (f '' Optimization.sipFeasibleSet X g ε Yfull) + δ`. -/
theorem IsSipApproxSol.le_sInf_add_of_subset {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ}
    {ε : ℝ} {Ystar Yfull : Set Y} {δ : ℝ} {x : E} (h : IsSipApproxSol X f g ε Ystar δ x)
    (hsub : Ystar ⊆ Yfull) (hbdd : BddBelow (f '' sipFeasibleSet X g ε Ystar))
    (hne : (sipFeasibleSet X g ε Yfull).Nonempty) :
    f x ≤ sInf (f '' sipFeasibleSet X g ε Yfull) + δ := by
  have hle : sInf (f '' sipFeasibleSet X g ε Ystar) ≤ sInf (f '' sipFeasibleSet X g ε Yfull) :=
    csInf_le_csInf hbdd (hne.image f) (image_mono (sipFeasibleSet_anti_indexSet hsub))
  exact h.le_sInf_add.trans (add_le_add_left hle δ)

/-- Monotonicity of `Papers.arxiv_2105_08417.IsSipApproxSol` in the tolerance parameter `δ`. -/
theorem IsSipApproxSol.mono {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ}
    {ε : ℝ} {Ystar : Set Y} {δ₁ δ₂ : ℝ} {x : E}
    (h : IsSipApproxSol X f g ε Ystar δ₁ x) (hδ : δ₁ ≤ δ₂) :
    IsSipApproxSol X f g ε Ystar δ₂ x :=
  TauCeti.IsApproxMinOn.mono h hδ

/-- Compact-domain pointwise characterization of `Papers.arxiv_2105_08417.IsSipApproxSol`. -/
theorem isSipApproxSol_iff_forall_le_of_isCompact [TopologicalSpace E] {X : Set E}
    {f : E → ℝ} {g : ι → E → Y → ℝ} {ε : ℝ} {Ystar : Set Y} {δ : ℝ} {x : E}
    (hX : IsCompact X) (hne : (sipFeasibleSet X g ε Ystar).Nonempty)
    (hf : ContinuousOn f X) (hg : ∀ i, ∀ y ∈ Ystar, ContinuousOn (fun z ↦ g i z y) X) :
    IsSipApproxSol X f g ε Ystar δ x ↔
      x ∈ sipFeasibleSet X g ε Ystar ∧ ∀ x' ∈ sipFeasibleSet X g ε Ystar, f x ≤ f x' + δ :=
  isApproxMinOn_iff_forall_le_of_isCompact (isCompact_sipFeasibleSet hX hg) hne
    (hf.mono sipFeasibleSet_subset)

/-- Existence of a `δ`-approximate SIP solution on a nonempty restricted feasible set for `0 ≤ δ`
when `X` is compact and `f`, `g i · y` are continuous on `X`. -/
theorem exists_isSipApproxSol_of_isCompact [TopologicalSpace E] {X : Set E}
    {f : E → ℝ} {g : ι → E → Y → ℝ} {ε δ : ℝ} {Ystar : Set Y}
    (hX : IsCompact X) (hne : (sipFeasibleSet X g ε Ystar).Nonempty)
    (hf : ContinuousOn f X) (hg : ∀ i, ∀ y ∈ Ystar, ContinuousOn (fun z ↦ g i z y) X)
    (hδ : 0 ≤ δ) :
    ∃ x, IsSipApproxSol X f g ε Ystar δ x :=
  exists_isApproxMinOn_sipFeasibleSet hX hne hf hg hδ

/-- A point `y : Y` is a `δ`-approximate solution of the auxiliary maximization problem
`max_{z ∈ Ystar} g i x z`, defined as a `δ`-approximate minimizer of `z ↦ -g i x z` on `Ystar`
via `TauCeti.IsApproxMinOn`. -/
@[expose] def IsAuxApproxMax (g : ι → E → Y → ℝ) (Ystar : Set Y) (i : ι) (x : E)
    (δ : ℝ) (y : Y) : Prop :=
  TauCeti.IsApproxMinOn (fun z ↦ -g i x z) Ystar δ y

/-- Definitional expansion of `Papers.arxiv_2105_08417.IsAuxApproxMax` in terms of
`TauCeti.IsApproxMinOn`.
-/
theorem isAuxApproxMax_def (g : ι → E → Y → ℝ) (Ystar : Set Y) (i : ι) (x : E)
    (δ : ℝ) (y : Y) :
    IsAuxApproxMax g Ystar i x δ y =
      TauCeti.IsApproxMinOn (fun z ↦ -g i x z) Ystar δ y := rfl

/-- Characterization of `Papers.arxiv_2105_08417.IsAuxApproxMax` via membership in `Ystar` and the
infimum
bound for `z ↦ -g i x z`. -/
@[simp, grind =]
theorem isAuxApproxMax_iff {g : ι → E → Y → ℝ} {Ystar : Set Y} {i : ι} {x : E}
    {δ : ℝ} {y : Y} :
    IsAuxApproxMax g Ystar i x δ y ↔
      y ∈ Ystar ∧ -g i x y ≤ sInf ((fun z ↦ -g i x z) '' Ystar) + δ :=
  TauCeti.isApproxMinOn_iff

/-- Membership projection from `Papers.arxiv_2105_08417.IsAuxApproxMax`. -/
theorem IsAuxApproxMax.mem {g : ι → E → Y → ℝ} {Ystar : Set Y} {i : ι} {x : E}
    {δ : ℝ} {y : Y} (h : IsAuxApproxMax g Ystar i x δ y) :
    y ∈ Ystar :=
  TauCeti.IsApproxMinOn.mem h

/-- Negated-objective infimum bound from `Papers.arxiv_2105_08417.IsAuxApproxMax`. -/
theorem IsAuxApproxMax.le_sInf_add {g : ι → E → Y → ℝ} {Ystar : Set Y} {i : ι} {x : E}
    {δ : ℝ} {y : Y} (h : IsAuxApproxMax g Ystar i x δ y) :
    -g i x y ≤ sInf ((fun z ↦ -g i x z) '' Ystar) + δ :=
  TauCeti.IsApproxMinOn.le_sInf_add h

/-- Pointwise negated-objective comparison against any `y' ∈ Ystar` when `z ↦ -g i x z` is
bounded below on `Ystar`. -/
theorem IsAuxApproxMax.le_of_mem {g : ι → E → Y → ℝ} {Ystar : Set Y} {i : ι} {x : E}
    {δ : ℝ} {y : Y} (h : IsAuxApproxMax g Ystar i x δ y)
    (hbdd : BddBelow ((fun z ↦ -g i x z) '' Ystar))
    {y' : Y} (hy' : y' ∈ Ystar) :
    -g i x y ≤ -g i x y' + δ :=
  h.le_sInf_add.trans (add_le_add_left (csInf_le hbdd (mem_image_of_mem _ hy')) δ)

/-- Pointwise approximate-maximum bound `g i x y' ≤ g i x y + δ` for any `y' ∈ Ystar` when
`z ↦ g i x z` is bounded above on `Ystar`. -/
theorem IsAuxApproxMax.le_add {g : ι → E → Y → ℝ} {Ystar : Set Y} {i : ι} {x : E}
    {δ : ℝ} {y : Y} (h : IsAuxApproxMax g Ystar i x δ y)
    (hbdd : BddAbove ((fun z ↦ g i x z) '' Ystar))
    {y' : Y} (hy' : y' ∈ Ystar) :
    g i x y' ≤ g i x y + δ := by
  have hbdd_neg : BddBelow ((fun z ↦ -g i x z) '' Ystar) := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨-M, by rintro _ ⟨z, hz, rfl⟩; exact neg_le_neg (hM (mem_image_of_mem _ hz))⟩
  linarith [h.le_of_mem hbdd_neg hy']

/-- Pointwise approximate-maximum bound `g i x y' ≤ g i x y + δ` on a compact set `Ystar` when
`z ↦ g i x z` is continuous on `Ystar`. -/
theorem IsAuxApproxMax.le_add_of_isCompact [TopologicalSpace Y] {g : ι → E → Y → ℝ}
    {Ystar : Set Y} {i : ι} {x : E} {δ : ℝ} {y : Y} (h : IsAuxApproxMax g Ystar i x δ y)
    (hY : IsCompact Ystar) (hg : ContinuousOn (fun z ↦ g i x z) Ystar)
    {y' : Y} (hy' : y' ∈ Ystar) :
    g i x y' ≤ g i x y + δ :=
  h.le_add (hY.image_of_continuousOn hg).bddAbove hy'

/-- Monotonicity of `Papers.arxiv_2105_08417.IsAuxApproxMax` in the tolerance parameter `δ`. -/
theorem IsAuxApproxMax.mono {g : ι → E → Y → ℝ} {Ystar : Set Y} {i : ι} {x : E}
    {δ₁ δ₂ : ℝ} {y : Y} (h : IsAuxApproxMax g Ystar i x δ₁ y) (hδ : δ₁ ≤ δ₂) :
    IsAuxApproxMax g Ystar i x δ₂ y :=
  TauCeti.IsApproxMinOn.mono h hδ

/-- Compact-domain pointwise characterization of `Papers.arxiv_2105_08417.IsAuxApproxMax`. -/
theorem isAuxApproxMax_iff_forall_le_of_isCompact [TopologicalSpace Y] {g : ι → E → Y → ℝ}
    {Ystar : Set Y} {i : ι} {x : E} {δ : ℝ} {y : Y} (hY : IsCompact Ystar)
    (hne : Ystar.Nonempty) (hg : ContinuousOn (fun z ↦ g i x z) Ystar) :
    IsAuxApproxMax g Ystar i x δ y ↔ y ∈ Ystar ∧ ∀ y' ∈ Ystar, g i x y' ≤ g i x y + δ :=
  isApproxMinOn_neg_iff_forall_le_of_isCompact hY hne hg

/-- Existence of a `δ`-approximate maximizer of `z ↦ g i x z` on a nonempty compact set `Ystar`
for every `0 ≤ δ`. -/
theorem exists_isAuxApproxMax_of_isCompact [TopologicalSpace Y] {g : ι → E → Y → ℝ}
    {Ystar : Set Y} (i : ι) (x : E) {δ : ℝ} (hY : IsCompact Ystar)
    (hne : Ystar.Nonempty) (hg : ContinuousOn (fun z ↦ g i x z) Ystar) (hδ : 0 ≤ δ) :
    ∃ y, IsAuxApproxMax g Ystar i x δ y :=
  exists_isApproxMinOn_of_isCompact hY hne hg.neg hδ

end ApproxSolutions

/-! ### 2. Standing Continuity and Strict-Convexity Conditions -/

section Conditions

/-- Standing continuity condition on metric spaces `X` and `Y` (`X, Y` compact and nonempty) with
a finite nonempty index set `ι`: `f` is continuous on `X`, and each constraint `g i` is jointly
continuous on `X × Y`. -/
@[expose] def IsSipContinuous {X Y ι : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → ℝ) (g : ι → X → Y → ℝ) : Prop :=
  Nonempty X ∧ CompactSpace X ∧ Nonempty Y ∧ CompactSpace Y ∧ Nonempty ι ∧ Finite ι ∧
    Continuous f ∧ ∀ i, Continuous (fun p : X × Y ↦ g i p.1 p.2)

/-- Definitional expansion of `Papers.arxiv_2105_08417.IsSipContinuous`. -/
theorem isSipContinuous_def {X Y ι : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → ℝ) (g : ι → X → Y → ℝ) :
    IsSipContinuous f g =
      (Nonempty X ∧ CompactSpace X ∧ Nonempty Y ∧ CompactSpace Y ∧ Nonempty ι ∧ Finite ι ∧
        Continuous f ∧ ∀ i, Continuous (fun p : X × Y ↦ g i p.1 p.2)) := rfl

/-- Equivalence characterization of `Papers.arxiv_2105_08417.IsSipContinuous`. -/
@[simp, grind =]
theorem isSipContinuous_iff {X Y ι : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → ℝ} {g : ι → X → Y → ℝ} :
    IsSipContinuous f g ↔
      Nonempty X ∧ CompactSpace X ∧ Nonempty Y ∧ CompactSpace Y ∧ Nonempty ι ∧ Finite ι ∧
        Continuous f ∧ ∀ i, Continuous (fun p : X × Y ↦ g i p.1 p.2) := Iff.rfl

/-- Constructor for `Papers.arxiv_2105_08417.IsSipContinuous` when compactness and nonemptiness
are available
as typeclass instances. -/
theorem isSipContinuous_of_continuous {X Y ι : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] [Finite ι] [Nonempty ι]
    {f : X → ℝ} {g : ι → X → Y → ℝ}
    (hf : Continuous f) (hg : ∀ i, Continuous (fun p : X × Y ↦ g i p.1 p.2)) :
    IsSipContinuous f g :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hf, hg⟩

/-- Nonemptiness of `X` from `Papers.arxiv_2105_08417.IsSipContinuous`. -/
theorem IsSipContinuous.nonempty_domain {X Y ι : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → ℝ} {g : ι → X → Y → ℝ} (h : IsSipContinuous f g) : Nonempty X := h.1

/-- Compactness of `X` from `Papers.arxiv_2105_08417.IsSipContinuous`. -/
theorem IsSipContinuous.compactSpace_domain {X Y ι : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → ℝ} {g : ι → X → Y → ℝ} (h : IsSipContinuous f g) : CompactSpace X := h.2.1

/-- Nonemptiness of `Y` from `Papers.arxiv_2105_08417.IsSipContinuous`. -/
theorem IsSipContinuous.nonempty_param {X Y ι : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → ℝ} {g : ι → X → Y → ℝ} (h : IsSipContinuous f g) : Nonempty Y := h.2.2.1

/-- Compactness of `Y` from `Papers.arxiv_2105_08417.IsSipContinuous`. -/
theorem IsSipContinuous.compactSpace_param {X Y ι : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → ℝ} {g : ι → X → Y → ℝ} (h : IsSipContinuous f g) : CompactSpace Y := h.2.2.2.1

/-- Nonemptiness of `ι` from `Papers.arxiv_2105_08417.IsSipContinuous`. -/
theorem IsSipContinuous.nonempty_index {X Y ι : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → ℝ} {g : ι → X → Y → ℝ} (h : IsSipContinuous f g) : Nonempty ι := h.2.2.2.2.1

/-- Finiteness of `ι` from `Papers.arxiv_2105_08417.IsSipContinuous`. -/
theorem IsSipContinuous.finite_index {X Y ι : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → ℝ} {g : ι → X → Y → ℝ} (h : IsSipContinuous f g) : Finite ι := h.2.2.2.2.2.1

/-- Continuity of `f` from `Papers.arxiv_2105_08417.IsSipContinuous`. -/
theorem IsSipContinuous.continuous_f {X Y ι : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → ℝ} {g : ι → X → Y → ℝ} (h : IsSipContinuous f g) : Continuous f := h.2.2.2.2.2.2.1

/-- Joint continuity of each constraint `g i` on `X × Y` from
`Papers.arxiv_2105_08417.IsSipContinuous`. -/
theorem IsSipContinuous.continuous_g {X Y ι : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → ℝ} {g : ι → X → Y → ℝ} (h : IsSipContinuous f g) (i : ι) :
    Continuous (fun p : X × Y ↦ g i p.1 p.2) := h.2.2.2.2.2.2.2 i

/-- Standing continuity condition on a subset `X : Set E` in a metric space `E`, with compact
nonempty metric parameter space `Y` and finite nonempty index set `ι`: `X` is nonempty and compact,
`f` is continuous on `X`, and each `g i` is jointly continuous on `X ×ˢ Set.univ`. -/
@[expose] def IsSipContinuousOn {E Y ι : Type*} [MetricSpace E] [MetricSpace Y]
    (X : Set E) (f : E → ℝ) (g : ι → E → Y → ℝ) : Prop :=
  X.Nonempty ∧ IsCompact X ∧ Nonempty Y ∧ CompactSpace Y ∧ Nonempty ι ∧ Finite ι ∧
    ContinuousOn f X ∧ ∀ i, ContinuousOn (fun p : E × Y ↦ g i p.1 p.2) (X ×ˢ Set.univ)

/-- Definitional expansion of `Papers.arxiv_2105_08417.IsSipContinuousOn`. -/
theorem isSipContinuousOn_def {E Y ι : Type*} [MetricSpace E] [MetricSpace Y]
    (X : Set E) (f : E → ℝ) (g : ι → E → Y → ℝ) :
    IsSipContinuousOn X f g =
      (X.Nonempty ∧ IsCompact X ∧ Nonempty Y ∧ CompactSpace Y ∧ Nonempty ι ∧ Finite ι ∧
        ContinuousOn f X ∧ ∀ i, ContinuousOn (fun p : E × Y ↦ g i p.1 p.2) (X ×ˢ Set.univ)) :=
  rfl

/-- Equivalence characterization of `Papers.arxiv_2105_08417.IsSipContinuousOn`. -/
@[simp, grind =]
theorem isSipContinuousOn_iff {E Y ι : Type*} [MetricSpace E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ} :
    IsSipContinuousOn X f g ↔
      X.Nonempty ∧ IsCompact X ∧ Nonempty Y ∧ CompactSpace Y ∧ Nonempty ι ∧ Finite ι ∧
        ContinuousOn f X ∧ ∀ i, ContinuousOn (fun p : E × Y ↦ g i p.1 p.2) (X ×ˢ Set.univ) :=
  Iff.rfl

/-- Nonemptiness of `X` from `Papers.arxiv_2105_08417.IsSipContinuousOn`. -/
theorem IsSipContinuousOn.nonempty {E Y ι : Type*} [MetricSpace E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ} (h : IsSipContinuousOn X f g) :
    X.Nonempty := h.1

/-- Compactness of `X` from `Papers.arxiv_2105_08417.IsSipContinuousOn`. -/
theorem IsSipContinuousOn.isCompact {E Y ι : Type*} [MetricSpace E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ} (h : IsSipContinuousOn X f g) :
    IsCompact X := h.2.1

/-- Nonemptiness of `Y` from `Papers.arxiv_2105_08417.IsSipContinuousOn`. -/
theorem IsSipContinuousOn.nonempty_param {E Y ι : Type*} [MetricSpace E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ} (h : IsSipContinuousOn X f g) :
    Nonempty Y := h.2.2.1

/-- Compactness of `Y` from `Papers.arxiv_2105_08417.IsSipContinuousOn`. -/
theorem IsSipContinuousOn.compactSpace_param {E Y ι : Type*} [MetricSpace E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ} (h : IsSipContinuousOn X f g) :
    CompactSpace Y := h.2.2.2.1

/-- Nonemptiness of `ι` from `Papers.arxiv_2105_08417.IsSipContinuousOn`. -/
theorem IsSipContinuousOn.nonempty_index {E Y ι : Type*} [MetricSpace E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ} (h : IsSipContinuousOn X f g) :
    Nonempty ι := h.2.2.2.2.1

/-- Finiteness of `ι` from `Papers.arxiv_2105_08417.IsSipContinuousOn`. -/
theorem IsSipContinuousOn.finite_index {E Y ι : Type*} [MetricSpace E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ} (h : IsSipContinuousOn X f g) :
    Finite ι := h.2.2.2.2.2.1

/-- Continuity of `f` on `X` from `Papers.arxiv_2105_08417.IsSipContinuousOn`. -/
theorem IsSipContinuousOn.continuousOn_f {E Y ι : Type*} [MetricSpace E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ} (h : IsSipContinuousOn X f g) :
    ContinuousOn f X := h.2.2.2.2.2.2.1

/-- Joint continuity of each `g i` on `X ×ˢ Set.univ` from
`Papers.arxiv_2105_08417.IsSipContinuousOn`. -/
theorem IsSipContinuousOn.continuousOn_g {E Y ι : Type*} [MetricSpace E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ} (h : IsSipContinuousOn X f g) (i : ι) :
    ContinuousOn (fun p : E × Y ↦ g i p.1 p.2) (X ×ˢ Set.univ) := h.2.2.2.2.2.2.2 i

/-- Continuity of `x ↦ g i x y` on `X` for each `i : ι` and `y : Y`, deduced from
`Papers.arxiv_2105_08417.IsSipContinuousOn`. -/
theorem IsSipContinuousOn.continuousOn_g_left {E Y ι : Type*} [MetricSpace E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ} (h : IsSipContinuousOn X f g)
    (i : ι) (y : Y) :
    ContinuousOn (fun x ↦ g i x y) X :=
  (h.continuousOn_g i).comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ hx ↦ ⟨hx, mem_univ y⟩

/-- Continuity of `y ↦ g i x y` on `Set.univ` for each `x ∈ X` and `i : ι`, deduced from
`Papers.arxiv_2105_08417.IsSipContinuousOn`. -/
theorem IsSipContinuousOn.continuousOn_g_right {E Y ι : Type*} [MetricSpace E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ} (h : IsSipContinuousOn X f g)
    {x : E} (hx : x ∈ X) (i : ι) :
    ContinuousOn (fun y ↦ g i x y) Set.univ :=
  (h.continuousOn_g i).comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ hy ↦ ⟨hx, hy⟩

/-- Restriction of `Papers.arxiv_2105_08417.IsSipContinuousOn X f g` to the compact metric subtype
`↥X`
yields `Papers.arxiv_2105_08417.IsSipContinuous`. -/
theorem IsSipContinuousOn.to_isSipContinuous {E Y ι : Type*} [MetricSpace E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ} (h : IsSipContinuousOn X f g) :
    IsSipContinuous (fun x : ↥X ↦ f x.1) (fun i (x : ↥X) y ↦ g i x.1 y) := by
  refine ⟨h.nonempty.to_subtype, isCompact_iff_compactSpace.mp h.isCompact,
    h.nonempty_param, h.compactSpace_param, h.nonempty_index, h.finite_index, ?_, ?_⟩
  · exact h.continuousOn_f.comp_continuous continuous_subtype_val fun x ↦ x.2
  · intro i
    exact (h.continuousOn_g i).comp_continuous (continuous_subtype_val.prodMap continuous_id)
      fun p ↦ ⟨p.1.2, mem_univ p.2⟩

/-- Viewing `Papers.arxiv_2105_08417.IsSipContinuous f g` as
`Papers.arxiv_2105_08417.IsSipContinuousOn Set.univ f g`. -/
theorem IsSipContinuous.to_isSipContinuousOn {X Y ι : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → ℝ} {g : ι → X → Y → ℝ} (h : IsSipContinuous f g) :
    IsSipContinuousOn (Set.univ : Set X) f g := by
  have : CompactSpace X := h.compactSpace_domain
  exact ⟨⟨h.nonempty_domain.some, mem_univ _⟩, isCompact_univ, h.nonempty_param,
    h.compactSpace_param, h.nonempty_index, h.finite_index, h.continuous_f.continuousOn,
    fun i ↦ (h.continuous_g i).continuousOn⟩

/-- Standing strict-convexity and continuity condition on `X : Set E` in a real normed space `E`,
with compact nonempty metric parameter space `Y` and finite nonempty index set `ι`: `X` is nonempty,
compact, and convex, `f` is continuous and strictly convex on `X`, each `g i` is jointly continuous
on `X ×ˢ Set.univ`, and each `g i · y` is convex on `X`. -/
@[expose]
def IsSipStrictlyConvex {E Y ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]
    (X : Set E) (f : E → ℝ) (g : ι → E → Y → ℝ) : Prop :=
  X.Nonempty ∧ IsCompact X ∧ Convex ℝ X ∧ Nonempty Y ∧ CompactSpace Y ∧ Nonempty ι ∧ Finite ι ∧
    ContinuousOn f X ∧ StrictConvexOn ℝ X f ∧
    (∀ i, ContinuousOn (fun p : E × Y ↦ g i p.1 p.2) (X ×ˢ Set.univ)) ∧
    (∀ i y, ConvexOn ℝ X (fun x ↦ g i x y))

/-- Definitional expansion of `Papers.arxiv_2105_08417.IsSipStrictlyConvex`. -/
theorem isSipStrictlyConvex_def {E Y ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MetricSpace Y] (X : Set E) (f : E → ℝ) (g : ι → E → Y → ℝ) :
    IsSipStrictlyConvex X f g =
      (X.Nonempty ∧ IsCompact X ∧ Convex ℝ X ∧ Nonempty Y ∧ CompactSpace Y ∧ Nonempty ι ∧
        Finite ι ∧ ContinuousOn f X ∧ StrictConvexOn ℝ X f ∧
        (∀ i, ContinuousOn (fun p : E × Y ↦ g i p.1 p.2) (X ×ˢ Set.univ)) ∧
        (∀ i y, ConvexOn ℝ X (fun x ↦ g i x y))) := rfl

/-- Equivalence characterization of `Papers.arxiv_2105_08417.IsSipStrictlyConvex`. -/
@[simp, grind =]
theorem isSipStrictlyConvex_iff {E Y ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MetricSpace Y] {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ} :
    IsSipStrictlyConvex X f g ↔
      X.Nonempty ∧ IsCompact X ∧ Convex ℝ X ∧ Nonempty Y ∧ CompactSpace Y ∧ Nonempty ι ∧
        Finite ι ∧ ContinuousOn f X ∧ StrictConvexOn ℝ X f ∧
        (∀ i, ContinuousOn (fun p : E × Y ↦ g i p.1 p.2) (X ×ˢ Set.univ)) ∧
        (∀ i y, ConvexOn ℝ X (fun x ↦ g i x y)) := Iff.rfl

/-- Nonemptiness of `X` from `Papers.arxiv_2105_08417.IsSipStrictlyConvex`. -/
theorem IsSipStrictlyConvex.nonempty {E Y ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MetricSpace Y] {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ}
    (h : IsSipStrictlyConvex X f g) : X.Nonempty := h.1

/-- Compactness of `X` from `Papers.arxiv_2105_08417.IsSipStrictlyConvex`. -/
theorem IsSipStrictlyConvex.isCompact {E Y ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MetricSpace Y] {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ}
    (h : IsSipStrictlyConvex X f g) : IsCompact X := h.2.1

/-- Convexity of `X` from `Papers.arxiv_2105_08417.IsSipStrictlyConvex`. -/
theorem IsSipStrictlyConvex.convex {E Y ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MetricSpace Y] {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ}
    (h : IsSipStrictlyConvex X f g) : Convex ℝ X := h.2.2.1

/-- Nonemptiness of `Y` from `Papers.arxiv_2105_08417.IsSipStrictlyConvex`. -/
theorem IsSipStrictlyConvex.nonempty_param {E Y ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MetricSpace Y] {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ}
    (h : IsSipStrictlyConvex X f g) : Nonempty Y := h.2.2.2.1

/-- Compactness of `Y` from `Papers.arxiv_2105_08417.IsSipStrictlyConvex`. -/
theorem IsSipStrictlyConvex.compactSpace_param {E Y ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MetricSpace Y] {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ}
    (h : IsSipStrictlyConvex X f g) : CompactSpace Y := h.2.2.2.2.1

/-- Nonemptiness of `ι` from `Papers.arxiv_2105_08417.IsSipStrictlyConvex`. -/
theorem IsSipStrictlyConvex.nonempty_index {E Y ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MetricSpace Y] {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ}
    (h : IsSipStrictlyConvex X f g) : Nonempty ι := h.2.2.2.2.2.1

/-- Finiteness of `ι` from `Papers.arxiv_2105_08417.IsSipStrictlyConvex`. -/
theorem IsSipStrictlyConvex.finite_index {E Y ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MetricSpace Y] {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ}
    (h : IsSipStrictlyConvex X f g) : Finite ι := h.2.2.2.2.2.2.1

/-- Continuity of `f` on `X` from `Papers.arxiv_2105_08417.IsSipStrictlyConvex`. -/
theorem IsSipStrictlyConvex.continuousOn_f {E Y ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MetricSpace Y] {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ}
    (h : IsSipStrictlyConvex X f g) : ContinuousOn f X := h.2.2.2.2.2.2.2.1

/-- Strict convexity of `f` on `X` from `Papers.arxiv_2105_08417.IsSipStrictlyConvex`. -/
theorem IsSipStrictlyConvex.strictConvexOn_f {E Y ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MetricSpace Y] {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ}
    (h : IsSipStrictlyConvex X f g) : StrictConvexOn ℝ X f := h.2.2.2.2.2.2.2.2.1

/-- Joint continuity of each `g i` on `X ×ˢ Set.univ` from
`Papers.arxiv_2105_08417.IsSipStrictlyConvex`. -/
theorem IsSipStrictlyConvex.continuousOn_g {E Y ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MetricSpace Y] {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ}
    (h : IsSipStrictlyConvex X f g) (i : ι) :
    ContinuousOn (fun p : E × Y ↦ g i p.1 p.2) (X ×ˢ Set.univ) := h.2.2.2.2.2.2.2.2.2.1 i

/-- Convexity of each `x ↦ g i x y` on `X` from `Papers.arxiv_2105_08417.IsSipStrictlyConvex`. -/
theorem IsSipStrictlyConvex.convexOn_g {E Y ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MetricSpace Y] {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ}
    (h : IsSipStrictlyConvex X f g) (i : ι) (y : Y) :
    ConvexOn ℝ X (fun x ↦ g i x y) := h.2.2.2.2.2.2.2.2.2.2 i y

/-- Weakening `Papers.arxiv_2105_08417.IsSipStrictlyConvex` to
`Papers.arxiv_2105_08417.IsSipContinuousOn`. -/
theorem IsSipStrictlyConvex.to_isSipContinuousOn {E Y ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MetricSpace Y] {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ}
    (h : IsSipStrictlyConvex X f g) : IsSipContinuousOn X f g :=
  ⟨h.nonempty, h.isCompact, h.nonempty_param, h.compactSpace_param, h.nonempty_index,
    h.finite_index, h.continuousOn_f, h.continuousOn_g⟩

/-- Restriction of `Papers.arxiv_2105_08417.IsSipStrictlyConvex` to the compact metric subtype
`↥X` yields
`Papers.arxiv_2105_08417.IsSipContinuous`. -/
theorem IsSipStrictlyConvex.to_isSipContinuous {E Y ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MetricSpace Y] {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ}
    (h : IsSipStrictlyConvex X f g) :
    IsSipContinuous (fun x : ↥X ↦ f x.1) (fun i (x : ↥X) y ↦ g i x.1 y) :=
  h.to_isSipContinuousOn.to_isSipContinuous

end Conditions

/-! ### 3. Solvability, Restricted Convergence Rates, and Quasiconvex Sharpness -/

section MainResults

/-- Existence of a minimizer for the `ε`-restricted semi-infinite problem on `Ystar ⊆ Y` when
the feasible set is nonempty and `Papers.arxiv_2105_08417.IsSipContinuous f g` holds. -/
theorem exists_isMinOn_sip_of_isSipContinuous
    {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] {f : X → ℝ} {g : ι → X → Y → ℝ}
    (hc : IsSipContinuous f g) {ε : ℝ} {Ystar : Set Y}
    (hne : (sipFeasibleSet Set.univ g ε Ystar).Nonempty) :
    ∃ x₀ ∈ sipFeasibleSet Set.univ g ε Ystar,
      IsMinOn f (sipFeasibleSet Set.univ g ε Ystar) x₀ := by
  have : CompactSpace X := hc.compactSpace_domain
  exact exists_isMinOn_sipFeasibleSet isCompact_univ hne hc.continuous_f.continuousOn
    fun i y _ ↦ ((hc.continuous_g i).comp (continuous_id.prodMk continuous_const)).continuousOn

/-- Subset version of solvability: existence of a minimizer for the `ε`-restricted semi-infinite
problem on `X : Set E` and `Ystar ⊆ Y` when the feasible set is nonempty and
`Papers.arxiv_2105_08417.IsSipContinuousOn X f g` holds. -/
theorem exists_isMinOn_sip_of_isSipContinuousOn
    {E Y ι : Type*} [MetricSpace E] [MetricSpace Y] {X : Set E} {f : E → ℝ}
    {g : ι → E → Y → ℝ} (hc : IsSipContinuousOn X f g) {ε : ℝ} {Ystar : Set Y}
    (hne : (sipFeasibleSet X g ε Ystar).Nonempty) :
    ∃ x₀ ∈ sipFeasibleSet X g ε Ystar, IsMinOn f (sipFeasibleSet X g ε Ystar) x₀ :=
  exists_isMinOn_sipFeasibleSet hc.isCompact hne hc.continuousOn_f
    fun i y _ ↦ hc.continuousOn_g_left i y

/-- Existence and uniqueness of the minimizer for the `ε`-restricted convex semi-infinite problem
on `X : Set E` and `Ystar ⊆ Y` when the feasible set is nonempty and
`Papers.arxiv_2105_08417.IsSipStrictlyConvex X f g` holds. -/
theorem existsUnique_isMinOn_sip_of_isSipStrictlyConvex
    {E Y ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ}
    (hsc : IsSipStrictlyConvex X f g) {ε : ℝ} {Ystar : Set Y}
    (hne : (sipFeasibleSet X g ε Ystar).Nonempty) :
    ∃! x₀, x₀ ∈ sipFeasibleSet X g ε Ystar ∧ IsMinOn f (sipFeasibleSet X g ε Ystar) x₀ :=
  existsUnique_isMinOn_sipFeasibleSet hsc.isCompact hne hsc.continuousOn_f
    hsc.strictConvexOn_f (fun i y _ ↦ hsc.to_isSipContinuousOn.continuousOn_g_left i y)
    (fun i y _ ↦ hsc.convexOn_g i y)

/-- Quantitative modulus-of-continuity convergence rate for the optimal values of the
`ε`-restricted convex semi-infinite problem: under continuity on compact convex `X ⊆ E`, compact
metric `Y`, finite nonempty `ι`, and convexity of each `x ↦ g i x y`, for every `εStar > 0` with
`(Optimization.sipFeasibleSet X g εStar Set.univ).Nonempty` and every `ε ∈ Set.Ioc 0 εStar`,
`sInf (f '' Optimization.sipFeasibleSet X g ε Set.univ)` is bounded above by
`sInf (f '' Optimization.sipFeasibleSet X g 0 Set.univ) +`
`Optimization.sipModulus X f (Metric.diam X * ε / εStar)`. -/
theorem sInf_sipFeasibleSet_le_add_sipModulus_paper
    {E Y ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ}
    (hc : IsSipContinuousOn X f g) (hX_conv : Convex ℝ X)
    (hg_conv : ∀ i y, ConvexOn ℝ X (fun x ↦ g i x y))
    {εStar : ℝ} (hεStar_pos : 0 < εStar)
    (hεStar_ne : (sipFeasibleSet X g εStar Set.univ).Nonempty)
    {ε : ℝ} (hε : ε ∈ Set.Ioc 0 εStar) :
    sInf (f '' sipFeasibleSet X g ε Set.univ) ≤
      sInf (f '' sipFeasibleSet X g 0 Set.univ) +
        sipModulus X f (Metric.diam X * ε / εStar) :=
  sInf_sipFeasibleSet_le_add_sipModulus hc.isCompact hX_conv hc.continuousOn_f
    (fun i y _ ↦ hc.continuousOn_g_left i y) (fun i y _ ↦ hg_conv i y)
    hεStar_pos hεStar_ne hε

/-- Monotonic right-hand convergence of the restricted optimal values as `ε → 0⁺`: under continuity
on compact convex `X ⊆ E`, compact metric `Y`, finite nonempty `ι`, strict feasibility, and
convexity of each `x ↦ g i x y`, `sInf (f '' Optimization.sipFeasibleSet X g ε Set.univ)` converges
to `sInf (f '' Optimization.sipFeasibleSet X g 0 Set.univ)` along `𝓝[>] 0` and is monotone
nondecreasing on `{ε : ℝ | 0 ≤ ε ∧ (Optimization.sipFeasibleSet X g ε Set.univ).Nonempty}`. -/
theorem tendsto_and_monotoneOn_sInf_sipFeasibleSet_paper
    {E Y ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ}
    (hc : IsSipContinuousOn X f g) (hX_conv : Convex ℝ X)
    (hstrict : (sipStrictFeasibleSet X g Set.univ).Nonempty)
    (hg_conv : ∀ i y, ConvexOn ℝ X (fun x ↦ g i x y)) :
    Tendsto (fun ε ↦ sInf (f '' sipFeasibleSet X g ε Set.univ)) (𝓝[>] 0)
        (𝓝 (sInf (f '' sipFeasibleSet X g 0 Set.univ))) ∧
      MonotoneOn (fun ε ↦ sInf (f '' sipFeasibleSet X g ε Set.univ))
        {ε : ℝ | 0 ≤ ε ∧ (sipFeasibleSet X g ε Set.univ).Nonempty} := by
  have : CompactSpace Y := hc.compactSpace_param
  have : Finite ι := hc.finite_index
  exact ⟨tendsto_sInf_sipFeasibleSet_nhdsWithin_zero hc.isCompact hX_conv isCompact_univ
      hc.continuousOn_f hc.continuousOn_g (fun i y _ ↦ hg_conv i y) hstrict,
    monotoneOn_sInf_sipFeasibleSet
      (hc.isCompact.image_of_continuousOn hc.continuousOn_f).bddBelow⟩

/-- Linear convergence rate for the `ε`-restricted convex semi-infinite optimal values when `f` is
`LStar`-Lipschitz on `X`. -/
theorem sInf_sipFeasibleSet_le_add_mul_of_lipschitzOnWith_paper
    {E Y ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : ι → E → Y → ℝ} {LStar : ℝ≥0}
    (hc : IsSipContinuousOn X f g) (hX_conv : Convex ℝ X)
    (hg_conv : ∀ i y, ConvexOn ℝ X (fun x ↦ g i x y))
    (hf_lip : LipschitzOnWith LStar f X)
    {εStar : ℝ} (hεStar_pos : 0 < εStar)
    (hεStar_ne : (sipFeasibleSet X g εStar Set.univ).Nonempty)
    {ε : ℝ} (hε : ε ∈ Set.Ioc 0 εStar) :
    sInf (f '' sipFeasibleSet X g ε Set.univ) ≤
      sInf (f '' sipFeasibleSet X g 0 Set.univ) +
        (LStar : ℝ) * (Metric.diam X * ε / εStar) := by
  have hrate := sInf_sipFeasibleSet_le_add_sipModulus_paper hc hX_conv hg_conv
    hεStar_pos hεStar_ne hε
  have hr_nn : 0 ≤ Metric.diam X * ε / εStar :=
    div_nonneg (mul_nonneg Metric.diam_nonneg hε.1.le) hεStar_pos.le
  exact hrate.trans (add_le_add le_rfl (sipModulus_le_of_lipschitzOnWith hf_lip hr_nn))

private lemma quasiconvex_gap_constraint_eq (x : ℝ) :
    (if x ∈ Set.Icc (-1 : ℝ) 1 then x ^ 2 - 1 else 0) = min (x ^ 2 - 1) 0 := by
  split_ifs with hx
  · exact (min_eq_left (by nlinarith [hx.1, hx.2])).symm
  · rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h | h <;> exact (min_eq_right (by nlinarith)).symm

/-- Quasiconvex non-convergence counterexample on `X = [-2, 2]` and `Y = [0, 1]`: for every
`c > 0` and continuous `f` on `[-2, 2]` with `sInf (f '' [-2, 2]) + c ≤ sInf (f '' [-1, 1])`, the
flat-plateau constraint `g _ x _ = if x ∈ [-1, 1] then x ^ 2 - 1 else 0` is jointly continuous on
`X ×ˢ Y` and quasiconvex in `x`, the problem is strictly feasible with `F_{0-}(Y) = (-1, 1)` and
`F_0(Y) = [-2, 2]`, yet `sInf (f '' F_0(Y)) + c ≤ sInf (f '' F_{-ε}(Y))` for all `ε ∈ (0, 1]`
so the restricted optimal values fail to converge to the nominal optimal value as `ε → 0⁺`. -/
theorem quasiconvex_gap_example {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-2 : ℝ) 2))
    (hgap : sInf (f '' Set.Icc (-2 : ℝ) 2) + c ≤ sInf (f '' Set.Icc (-1 : ℝ) 1)) :
    let X : Set ℝ := Set.Icc (-2) 2
    let Y : Set ℝ := Set.Icc 0 1
    let g : Fin 2 → ℝ → ℝ → ℝ := fun _ x _ ↦ if x ∈ Set.Icc (-1 : ℝ) 1 then x ^ 2 - 1 else 0
    ContinuousOn (fun p : ℝ × ℝ ↦ g 0 p.1 p.2) (X ×ˢ Y) ∧
      (sipStrictFeasibleSet X g Y).Nonempty ∧
      Convex ℝ X ∧
      (∀ y ∈ Y, QuasiconvexOn ℝ X (fun x ↦ g 0 x y)) ∧
      sipStrictFeasibleSet X g Y = Set.Ioo (-1) 1 ∧
      sipFeasibleSet X g 0 Y = X ∧
      (∀ ε ∈ Set.Ioc (0 : ℝ) 1,
        sInf (f '' sipFeasibleSet X g 0 Y) + c ≤ sInf (f '' sipFeasibleSet X g ε Y)) ∧
      ¬ Tendsto (fun ε ↦ sInf (f '' sipFeasibleSet X g ε Y)) (𝓝[>] 0)
        (𝓝 (sInf (f '' sipFeasibleSet X g 0 Y))) := by
  intro X Y g
  have hg_eq : ∀ i x y, g i x y = min (x ^ 2 - 1) 0 := fun _ x _ ↦
    quasiconvex_gap_constraint_eq x
  have hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ g 0 p.1 p.2) (X ×ˢ Y) := by
    have hfun : (fun p : ℝ × ℝ ↦ g 0 p.1 p.2) = fun p : ℝ × ℝ ↦ min (p.1 ^ 2 - 1) 0 :=
      funext fun p ↦ hg_eq 0 p.1 p.2
    rw [hfun]
    exact (((continuous_fst.pow 2).sub continuous_const).min continuous_const).continuousOn
  have hconvX : Convex ℝ X := convex_Icc (-2) 2
  have hsq_conv : ConvexOn ℝ X (fun x : ℝ ↦ x ^ 2 - 1) := by
    refine ⟨hconvX, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hnonneg : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hid : a * (x ^ 2 - 1) + b * (y ^ 2 - 1) - ((a * x + b * y) ^ 2 - 1) =
        a * b * (x - y) ^ 2 := by
      calc a * (x ^ 2 - 1) + b * (y ^ 2 - 1) - ((a * x + b * y) ^ 2 - 1)
          = a * (1 - a) * x ^ 2 + b * (1 - b) * y ^ 2 - 2 * a * b * x * y + (1 - (a + b)) := by
            ring
        _ = a * b * x ^ 2 + b * a * y ^ 2 - 2 * a * b * x * y + 0 := by
            rw [show 1 - a = b by linarith, show 1 - b = a by linarith,
              show 1 - (a + b) = 0 by linarith]
        _ = a * b * (x - y) ^ 2 := by ring
    linarith
  have hqconv : ∀ y ∈ Y, QuasiconvexOn ℝ X (fun x ↦ g 0 x y) := by
    intro y _
    have heq : (fun x ↦ g 0 x y) = (fun t : ℝ ↦ min t 0) ∘ (fun x : ℝ ↦ x ^ 2 - 1) := by
      ext x
      exact hg_eq 0 x y
    rw [heq]
    exact hsq_conv.quasiconvexOn.monotone_comp (monotone_id.min monotone_const)
  have hstrict_eq : sipStrictFeasibleSet X g Y = Set.Ioo (-1) 1 := by
    ext x
    simp only [mem_sipStrictFeasibleSet_iff, mem_Ioo, hg_eq]
    constructor
    · rintro ⟨_, hlt⟩
      have h0 := hlt 0 ⟨le_rfl, zero_le_one⟩ 0
      have hsq : x ^ 2 - 1 < 0 := (min_lt_iff.mp h0).resolve_right (lt_irrefl 0)
      exact ⟨by nlinarith, by nlinarith⟩
    · intro hx
      exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
        fun _ _ _ ↦ min_lt_iff.mpr (Or.inl (by nlinarith [hx.1, hx.2]))⟩
  have hstrict_ne : (sipStrictFeasibleSet X g Y).Nonempty := by
    rw [hstrict_eq]
    exact ⟨0, by norm_num⟩
  have hF0 : sipFeasibleSet X g 0 Y = X := by
    ext x
    simp only [mem_sipFeasibleSet_iff, neg_zero, hg_eq]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun _ _ _ ↦ min_le_right _ 0⟩⟩
  have hIcc_sub : Set.Icc (-1 : ℝ) 1 ⊆ X := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hbdd_Icc : BddBelow (f '' Set.Icc (-1 : ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn (hf.mono hIcc_sub)).bddBelow
  have hbound : ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      sInf (f '' sipFeasibleSet X g 0 Y) + c ≤ sInf (f '' sipFeasibleSet X g ε Y) := by
    intro ε hε
    have h0_mem : (0 : ℝ) ∈ sipFeasibleSet X g ε Y := by
      refine mem_sipFeasibleSet_iff.mpr ⟨⟨by norm_num, by norm_num⟩, fun y _ i ↦ ?_⟩
      rw [hg_eq i 0 y]
      exact min_le_of_left_le (by norm_num; linarith [hε.2])
    have hsub_Icc : sipFeasibleSet X g ε Y ⊆ Set.Icc (-1 : ℝ) 1 := by
      intro x hx
      have hs : x ∈ sipStrictFeasibleSet X g Y :=
        sipFeasibleSet_pos_subset_sipStrictFeasibleSet hε.1 hx
      rw [hstrict_eq] at hs
      exact Ioo_subset_Icc_self hs
    have hinf_le : sInf (f '' Set.Icc (-1 : ℝ) 1) ≤ sInf (f '' sipFeasibleSet X g ε Y) :=
      csInf_le_csInf hbdd_Icc (Set.Nonempty.image f ⟨0, h0_mem⟩) (image_mono hsub_Icc)
    rw [hF0]
    exact hgap.trans hinf_le
  have hnot_tend : ¬ Tendsto (fun ε ↦ sInf (f '' sipFeasibleSet X g ε Y)) (𝓝[>] 0)
      (𝓝 (sInf (f '' sipFeasibleSet X g 0 Y))) := by
    intro htend
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        sInf (f '' sipFeasibleSet X g 0 Y) + c ≤ sInf (f '' sipFeasibleSet X g ε Y) :=
      Filter.eventually_of_mem (Ioc_mem_nhdsGT one_pos) hbound
    linarith [ge_of_tendsto htend hev]
  exact ⟨hg_cont, hstrict_ne, hconvX, hqconv, hstrict_eq, hF0, hbound, hnot_tend⟩

/-- Concrete objective witness `f x = -c * max (|x| - 1) 0` for
`Papers.arxiv_2105_08417.quasiconvex_gap_example`: for every `c > 0`, `f` is continuous on
`[-2, 2]` and
satisfies `sInf (f '' [-2, 2]) + c ≤ sInf (f '' [-1, 1])`, furnishing an explicit instance of the
quasiconvex non-convergence phenomenon. -/
theorem quasiconvex_gap_witness {c : ℝ} (hc : 0 < c) :
    let X : Set ℝ := Set.Icc (-2) 2
    let Y : Set ℝ := Set.Icc 0 1
    let f : ℝ → ℝ := fun x ↦ -c * max (|x| - 1) 0
    let g : Fin 2 → ℝ → ℝ → ℝ := fun _ x _ ↦ if x ∈ Set.Icc (-1 : ℝ) 1 then x ^ 2 - 1 else 0
    ContinuousOn f X ∧
      sInf (f '' X) + c ≤ sInf (f '' Set.Icc (-1) 1) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ g 0 p.1 p.2) (X ×ˢ Y) ∧
      (sipStrictFeasibleSet X g Y).Nonempty ∧
      Convex ℝ X ∧
      (∀ y ∈ Y, QuasiconvexOn ℝ X (fun x ↦ g 0 x y)) ∧
      sipStrictFeasibleSet X g Y = Set.Ioo (-1) 1 ∧
      sipFeasibleSet X g 0 Y = X ∧
      (∀ ε ∈ Set.Ioc (0 : ℝ) 1,
        sInf (f '' sipFeasibleSet X g 0 Y) + c ≤ sInf (f '' sipFeasibleSet X g ε Y)) ∧
      ¬ Tendsto (fun ε ↦ sInf (f '' sipFeasibleSet X g ε Y)) (𝓝[>] 0)
        (𝓝 (sInf (f '' sipFeasibleSet X g 0 Y))) := by
  intro X Y f g
  have hf_cont : ContinuousOn f X :=
    (continuous_const.mul ((continuous_abs.sub continuous_const).max continuous_const)).continuousOn
  have himg_Icc : f '' Set.Icc (-1 : ℝ) 1 = {0} := by
    ext y
    simp only [mem_image, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have habs : |x| ≤ 1 := abs_le.mpr hx
      simp [f, max_eq_right (sub_nonpos.mpr habs)]
    · rintro rfl
      exact ⟨0, ⟨by norm_num, by norm_num⟩, by simp [f]⟩
  have hinf_Icc : sInf (f '' Set.Icc (-1 : ℝ) 1) = 0 := by
    rw [himg_Icc, csInf_singleton]
  have hbdd_X : BddBelow (f '' X) := by
    refine ⟨-c, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have habs : |x| ≤ 2 := abs_le.mpr hx
    have hmax : max (|x| - 1) 0 ≤ 1 := max_le (by linarith) zero_le_one
    dsimp [f]
    nlinarith
  have hinf_X_le : sInf (f '' X) ≤ -c := by
    have h2 : (2 : ℝ) ∈ X := ⟨by norm_num, by norm_num⟩
    have hf2 : f 2 = -c := by dsimp [f]; norm_num
    exact (csInf_le hbdd_X (mem_image_of_mem f h2)).trans_eq hf2
  have hgap : sInf (f '' X) + c ≤ sInf (f '' Set.Icc (-1 : ℝ) 1) := by
    linarith
  obtain ⟨hc_g, hs_ne, hconv, hqc, hs_eq, hF0, hbound, hnot⟩ :=
    quasiconvex_gap_example hc hf_cont hgap
  exact ⟨hf_cont, hgap, hc_g, hs_ne, hconv, hqc, hs_eq, hF0, hbound, hnot⟩

end MainResults

end Papers.arxiv_2105_08417
