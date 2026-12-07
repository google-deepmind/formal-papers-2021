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
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.Strong

/-!
# Generalized Frank-Wolfe: Assumptions, Stationarity, and Fundamental Descent Lemma

Foundations of the generalized Frank-Wolfe method in an arbitrary real inner product space `E` for
minimizing a composite objective `F(x) = f(x) + g(x)`, following Sections 3.2 and 4.1 and Appendix
B (`B.1`–`B.2`) of Lê-Huu and Alahari (`arXiv:2110.14759v2`). All results hold under standard Lean
axioms.

## Main declarations

- **Assumptions & composite objective**: `IsSemiConcaveAssumption`, `IsStrongConvexRegAssumption`,
  `IsGFWAssumptions`, `TauCeti.compositeObj`, and bridges to `TauCeti.IsSemiConcaveOn` and
  `StrongConvexOn`.
- **Quadratic inequalities**: `semiConcave_le_add_inner_add_sq` and
  `strongConvex_add_inner_add_sq_le`.
- **Subproblem & stationarity**: `IsGFWSubproblemSol`, `exists_isGFWSubproblemSol`,
  `IsGFWSubproblemSol.eq_of_pos`, `isGFWSubproblemSol_iff_neg_mem_subdifferential`, `condGradNorm`,
  `condGradNorm_eq_sSup`, `half_mul_norm_sub_sq_le_condGradNorm`, `condGradNorm_nonneg`, and
  `condGradNorm_eq_zero_iff_stationary`.
- **Trajectories & descent tools**: `IsGFWTrajectory`, `descentCoeff`,
  `compositeObj_add_smul_sub_le`, `compositeObj_sub_succ_ge`, `min_condGradNorm_le_sum_div`,
  `adaptiveStepRatio`, `adaptiveStepSize`, `IsExactLineSearchStep`, `IsExactLineSearchGFW`,
  and the adaptive/strongly-convex one-step decrease bounds.

## Source correspondence

- `neurips_2021_regularizedFW.tex`, Section 3.2 (`eq:composite`, `eq:direction-FW-generalized`,
  Algorithm 1 `algo:regularized-FW`), Section 4.1 (`assumption-f`, `assumption-g`,
  `eq:conditional-gradient-norm`, Lemma 1 `lemma:stationarity`,
  `eq:stepsize-adaptive-linesearch`), Appendix B (Lemma 2 `eq:f-inequality`, `eq:g-inequality`),
  Appendix B.1 (Proof of Lemma 1, `eq:s-inequality`), and Appendix B.2 (Lemma 3
  `lemma:fundamental-lemma`, `eq:decrease-raw`, `eq:bound-on-S`, `eq:stepsize-adaptive-short`,
  `eq:toto`, `eq:tata`, `eq:decrease-strongly-convex-small`, `eq:decrease-strongly-convex-large`,
  `eq:decrease-strongly-convex-combined`, `eq:decrease-strongly-convex-large2`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2110_14759

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Standing assumptions and composite objective (Sections 3.2 and 4.1) -/

section Assumptions

/-- Standing semi-concavity hypothesis on `f`: `0 ≤ Lf`, `domf` is open and convex, `f` is Fréchet
differentiable on `domf` with gradient `gradf`, and `x ↦ f x - (Lf / 2) * ‖x‖ ^ 2` is concave on
`domf`. -/
@[expose]
def IsSemiConcaveAssumption (domf : Set E) (Lf : ℝ) (f : E → ℝ) (gradf : E → E) : Prop :=
  0 ≤ Lf ∧ IsOpen domf ∧ Convex ℝ domf ∧
    (∀ x ∈ domf, HasFDerivAt f (innerSL ℝ (gradf x)) x) ∧
    ConcaveOn ℝ domf (fun x ↦ f x - (Lf / 2) * ‖x‖ ^ 2)

/-- Definitional unfolding of `IsSemiConcaveAssumption`. -/
theorem isSemiConcaveAssumption_def (domf : Set E) (Lf : ℝ) (f : E → ℝ) (gradf : E → E) :
    IsSemiConcaveAssumption domf Lf f gradf =
      (0 ≤ Lf ∧ IsOpen domf ∧ Convex ℝ domf ∧
        (∀ x ∈ domf, HasFDerivAt f (innerSL ℝ (gradf x)) x) ∧
        ConcaveOn ℝ domf (fun x ↦ f x - (Lf / 2) * ‖x‖ ^ 2)) := rfl

/-- Characterization of `IsSemiConcaveAssumption`. -/
@[simp, grind =]
theorem isSemiConcaveAssumption_iff {domf : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E} :
    IsSemiConcaveAssumption domf Lf f gradf ↔
      0 ≤ Lf ∧ IsOpen domf ∧ Convex ℝ domf ∧
        (∀ x ∈ domf, HasFDerivAt f (innerSL ℝ (gradf x)) x) ∧
        ConcaveOn ℝ domf (fun x ↦ f x - (Lf / 2) * ‖x‖ ^ 2) := Iff.rfl

namespace IsSemiConcaveAssumption

/-- The semi-concavity modulus `Lf` is nonnegative. -/
theorem nonneg {domf : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    (hf : IsSemiConcaveAssumption domf Lf f gradf) : 0 ≤ Lf := hf.1

/-- The domain `domf` is open. -/
theorem isOpen {domf : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    (hf : IsSemiConcaveAssumption domf Lf f gradf) : IsOpen domf := hf.2.1

/-- The domain `domf` is convex. -/
theorem convex {domf : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    (hf : IsSemiConcaveAssumption domf Lf f gradf) : Convex ℝ domf := hf.2.2.1

/-- `f` has Fréchet derivative `innerSL ℝ (gradf x)` at every `x ∈ domf`. -/
theorem hasFDerivAt {domf : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    (hf : IsSemiConcaveAssumption domf Lf f gradf) {x : E} (hx : x ∈ domf) :
    HasFDerivAt f (innerSL ℝ (gradf x)) x := hf.2.2.2.1 x hx

/-- `x ↦ f x - (Lf / 2) * ‖x‖ ^ 2` is concave on `domf`. -/
theorem concaveOn {domf : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    (hf : IsSemiConcaveAssumption domf Lf f gradf) :
    ConcaveOn ℝ domf (fun x ↦ f x - (Lf / 2) * ‖x‖ ^ 2) := hf.2.2.2.2

/-- When `Lf = 0`, `IsSemiConcaveAssumption domf 0 f gradf` implies concavity of `f` on `domf`. -/
theorem concaveOn_of_zero {domf : Set E} {f : E → ℝ} {gradf : E → E}
    (hf : IsSemiConcaveAssumption domf 0 f gradf) : ConcaveOn ℝ domf f := by
  simpa using hf.concaveOn

end IsSemiConcaveAssumption

/-- Standing regularizer hypothesis on `g : E → EReal`: `0 ≤ σg`, `g` is proper, lower
semicontinuous, and `σg`-strongly convex, with compact effective domain `{x | g x ≠ ⊤} ⊆ domf`. -/
@[expose]
def IsStrongConvexRegAssumption (domf : Set E) (σg : ℝ) (g : E → EReal) : Prop :=
  0 ≤ σg ∧ (∃ x, g x ≠ ⊤) ∧ (∀ x, g x ≠ ⊥) ∧ LowerSemicontinuous g ∧
    VariationalAnalysis.IsStronglyConvexWith σg g ∧
    IsCompact {x | g x ≠ ⊤} ∧ {x | g x ≠ ⊤} ⊆ domf

/-- Definitional unfolding of `IsStrongConvexRegAssumption`. -/
theorem isStrongConvexRegAssumption_def (domf : Set E) (σg : ℝ) (g : E → EReal) :
    IsStrongConvexRegAssumption domf σg g =
      (0 ≤ σg ∧ (∃ x, g x ≠ ⊤) ∧ (∀ x, g x ≠ ⊥) ∧ LowerSemicontinuous g ∧
        VariationalAnalysis.IsStronglyConvexWith σg g ∧
        IsCompact {x | g x ≠ ⊤} ∧ {x | g x ≠ ⊤} ⊆ domf) := rfl

/-- Characterization of `IsStrongConvexRegAssumption`. -/
@[simp, grind =]
theorem isStrongConvexRegAssumption_iff {domf : Set E} {σg : ℝ} {g : E → EReal} :
    IsStrongConvexRegAssumption domf σg g ↔
      0 ≤ σg ∧ (∃ x, g x ≠ ⊤) ∧ (∀ x, g x ≠ ⊥) ∧ LowerSemicontinuous g ∧
        VariationalAnalysis.IsStronglyConvexWith σg g ∧
        IsCompact {x | g x ≠ ⊤} ∧ {x | g x ≠ ⊤} ⊆ domf := Iff.rfl

namespace IsStrongConvexRegAssumption

/-- The strong-convexity modulus `σg` is nonnegative. -/
theorem nonneg {domf : Set E} {σg : ℝ} {g : E → EReal}
    (hg : IsStrongConvexRegAssumption domf σg g) : 0 ≤ σg := hg.1

/-- `g` is finite at least at one point. -/
theorem exists_ne_top {domf : Set E} {σg : ℝ} {g : E → EReal}
    (hg : IsStrongConvexRegAssumption domf σg g) : ∃ x, g x ≠ ⊤ := hg.2.1

/-- `g` never takes the value `⊥`. -/
theorem ne_bot {domf : Set E} {σg : ℝ} {g : E → EReal}
    (hg : IsStrongConvexRegAssumption domf σg g) (x : E) : g x ≠ ⊥ := hg.2.2.1 x

/-- `g` is lower semicontinuous. -/
theorem lowerSemicontinuous {domf : Set E} {σg : ℝ} {g : E → EReal}
    (hg : IsStrongConvexRegAssumption domf σg g) : LowerSemicontinuous g := hg.2.2.2.1

/-- `g` is `σg`-strongly convex. -/
theorem isStronglyConvexWith {domf : Set E} {σg : ℝ} {g : E → EReal}
    (hg : IsStrongConvexRegAssumption domf σg g) :
    VariationalAnalysis.IsStronglyConvexWith σg g := hg.2.2.2.2.1

/-- The effective domain `{x | g x ≠ ⊤}` is compact. -/
theorem isCompact_dom {domf : Set E} {σg : ℝ} {g : E → EReal}
    (hg : IsStrongConvexRegAssumption domf σg g) : IsCompact {x | g x ≠ ⊤} := hg.2.2.2.2.2.1

/-- The effective domain `{x | g x ≠ ⊤}` is contained in `domf`. -/
theorem dom_subset {domf : Set E} {σg : ℝ} {g : E → EReal}
    (hg : IsStrongConvexRegAssumption domf σg g) : {x | g x ≠ ⊤} ⊆ domf := hg.2.2.2.2.2.2

/-- Properness of `g` as `VariationalAnalysis.IsProperPotential g`. -/
theorem isProperPotential {domf : Set E} {σg : ℝ} {g : E → EReal}
    (hg : IsStrongConvexRegAssumption domf σg g) : VariationalAnalysis.IsProperPotential g :=
  ⟨hg.ne_bot, hg.exists_ne_top⟩

/-- Bridge to Mathlib's `StrongConvexOn` on the effective domain `{x | g x ≠ ⊤}`. -/
theorem strongConvexOn {domf : Set E} {σg : ℝ} {g : E → EReal}
    (hg : IsStrongConvexRegAssumption domf σg g) :
    StrongConvexOn {x | g x ≠ ⊤} σg (fun x ↦ (g x).toReal) :=
  (VariationalAnalysis.isStronglyConvexWith_iff_strongConvexOn hg.ne_bot).1 hg.isStronglyConvexWith

/-- The effective domain `{x | g x ≠ ⊤}` is convex. -/
theorem convex_dom {domf : Set E} {σg : ℝ} {g : E → EReal}
    (hg : IsStrongConvexRegAssumption domf σg g) : Convex ℝ {x | g x ≠ ⊤} :=
  hg.strongConvexOn.1

/-- The effective domain `{x | g x ≠ ⊤}` is nonempty. -/
theorem nonempty_dom {domf : Set E} {σg : ℝ} {g : E → EReal}
    (hg : IsStrongConvexRegAssumption domf σg g) : {x | g x ≠ ⊤}.Nonempty :=
  hg.exists_ne_top

/-- The effective domain `{x | g x ≠ ⊤}` is closed. -/
theorem isClosed_dom {domf : Set E} {σg : ℝ} {g : E → EReal}
    (hg : IsStrongConvexRegAssumption domf σg g) : IsClosed {x | g x ≠ ⊤} :=
  hg.isCompact_dom.isClosed

end IsStrongConvexRegAssumption

/-- Combined semi-concavity and regularizer hypotheses `IsSemiConcaveAssumption domf Lf f gradf`
and `IsStrongConvexRegAssumption domf σg g` for generalized Frank-Wolfe. -/
@[expose]
def IsGFWAssumptions (domf : Set E) (Lf σg : ℝ) (f : E → ℝ) (gradf : E → E)
    (g : E → EReal) : Prop :=
  IsSemiConcaveAssumption domf Lf f gradf ∧ IsStrongConvexRegAssumption domf σg g

/-- Definitional unfolding of `IsGFWAssumptions`. -/
theorem isGFWAssumptions_def (domf : Set E) (Lf σg : ℝ) (f : E → ℝ) (gradf : E → E)
    (g : E → EReal) :
    IsGFWAssumptions domf Lf σg f gradf g =
      (IsSemiConcaveAssumption domf Lf f gradf ∧ IsStrongConvexRegAssumption domf σg g) := rfl

/-- Characterization of `IsGFWAssumptions`. -/
@[simp, grind =]
theorem isGFWAssumptions_iff {domf : Set E} {Lf σg : ℝ} {f : E → ℝ} {gradf : E → E}
    {g : E → EReal} :
    IsGFWAssumptions domf Lf σg f gradf g ↔
      IsSemiConcaveAssumption domf Lf f gradf ∧ IsStrongConvexRegAssumption domf σg g := Iff.rfl

/-- Extracts the semi-concavity hypothesis on `f` from `IsGFWAssumptions`. -/
theorem IsGFWAssumptions.semiConcave {domf : Set E} {Lf σg : ℝ} {f : E → ℝ} {gradf : E → E}
    {g : E → EReal} (h : IsGFWAssumptions domf Lf σg f gradf g) :
    IsSemiConcaveAssumption domf Lf f gradf := h.1

/-- Extracts the regularizer hypothesis on `g` from `IsGFWAssumptions`. -/
theorem IsGFWAssumptions.strongConvex {domf : Set E} {Lf σg : ℝ} {f : E → ℝ} {gradf : E → E}
    {g : E → EReal} (h : IsGFWAssumptions domf Lf σg f gradf g) :
    IsStrongConvexRegAssumption domf σg g := h.2

end Assumptions

/-! ### Quadratic inequalities (Appendix B, Lemma 2: `eq:f-inequality`, `eq:g-inequality`) -/

section QuadraticBounds

private lemma concaveOn_sub_sq_le_add_inner_add_sq {domf : Set E} {Lf : ℝ} {f : E → ℝ}
    {gradf : E → E} (hdiff : ∀ x ∈ domf, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (hconc : ConcaveOn ℝ domf (fun x ↦ f x - (Lf / 2) * ‖x‖ ^ 2))
    {x y : E} (hx : x ∈ domf) (hy : y ∈ domf) :
    f y ≤ f x + ⟪gradf x, y - x⟫ + (Lf / 2) * ‖y - x‖ ^ 2 := by
  have hconv : ConvexOn ℝ domf (fun z ↦ (Lf / 2) * ‖z‖ ^ 2 - f z) := by
    convert hconc.neg using 1
    ext z
    simp only [Pi.neg_apply]
    ring
  have hsc : StrongConvexOn domf 0 (fun z ↦ (Lf / 2) * ‖z‖ ^ 2 - f z) :=
    strongConvexOn_zero.2 hconv
  have hderiv_sq : HasFDerivAt (fun z : E ↦ (Lf / 2) * ‖z‖ ^ 2)
      ((Lf / 2) • (2 • innerSL ℝ x)) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (Lf / 2)
  have hderiv : HasFDerivWithinAt (fun z : E ↦ (Lf / 2) * ‖z‖ ^ 2 - f z)
      ((Lf / 2) • (2 • innerSL ℝ x) - innerSL ℝ (gradf x)) domf x :=
    (hderiv_sq.sub (hdiff x hx)).hasFDerivWithinAt
  have hle := hsc.add_add_le_of_hasFDerivWithinAt hx hy hderiv
  simp only [sub_apply, smul_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply, zero_div, zero_mul, add_zero] at hle
  have hnorm : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫ + ‖y - x‖ ^ 2 := by
    have h := norm_add_sq_real x (y - x)
    rw [add_sub_cancel] at h
    linarith
  rw [hnorm] at hle
  linarith

/-- Quadratic upper bound for an `Lf`-semi-concave differentiable function:
`f y ≤ f x + ⟪gradf x, y - x⟫ + (Lf / 2) * ‖y - x‖ ^ 2` for all `x, y ∈ domf`. -/
theorem semiConcave_le_add_inner_add_sq {domf : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    (hf : IsSemiConcaveAssumption domf Lf f gradf) {x y : E} (hx : x ∈ domf) (hy : y ∈ domf) :
    f y ≤ f x + ⟪gradf x, y - x⟫ + (Lf / 2) * ‖y - x‖ ^ 2 :=
  concaveOn_sub_sq_le_add_inner_add_sq hf.2.2.2.1 hf.concaveOn hx hy

/-- Dot-notation alias for `semiConcave_le_add_inner_add_sq`. -/
theorem IsSemiConcaveAssumption.le_add_inner_add_sq {domf : Set E} {Lf : ℝ} {f : E → ℝ}
    {gradf : E → E} (hf : IsSemiConcaveAssumption domf Lf f gradf) {x y : E} (hx : x ∈ domf)
    (hy : y ∈ domf) : f y ≤ f x + ⟪gradf x, y - x⟫ + (Lf / 2) * ‖y - x‖ ^ 2 :=
  semiConcave_le_add_inner_add_sq hf hx hy

/-- `IsSemiConcaveAssumption domf Lf f gradf` implies `TauCeti.IsSemiConcaveOn Lf domf f` in any
real inner product space. -/
theorem IsSemiConcaveAssumption.to_isSemiConcaveOn {domf : Set E} {Lf : ℝ} {f : E → ℝ}
    {gradf : E → E} (hf : IsSemiConcaveAssumption domf Lf f gradf) :
    TauCeti.IsSemiConcaveOn Lf domf f :=
  fun _ hx ↦ ⟨gradf _, fun _ hy ↦ semiConcave_le_add_inner_add_sq hf hx hy⟩

/-- For a Fréchet-differentiable function on a convex set `domf`, `TauCeti.IsSemiConcaveOn` is
equivalent to concavity of `x ↦ f x - (Lf / 2) * ‖x‖ ^ 2` on `domf`. -/
theorem isSemiConcaveOn_iff_concaveOn_of_hasFDerivAt {domf : Set E} {Lf : ℝ} {f : E → ℝ}
    {gradf : E → E} (hconv : Convex ℝ domf)
    (hdiff : ∀ x ∈ domf, HasFDerivAt f (innerSL ℝ (gradf x)) x) :
    TauCeti.IsSemiConcaveOn Lf domf f ↔ ConcaveOn ℝ domf (fun x ↦ f x - (Lf / 2) * ‖x‖ ^ 2) := by
  refine ⟨fun hsc ↦ ?_, fun hconc _ hx ↦
    ⟨gradf _, fun _ hy ↦ concaveOn_sub_sq_le_add_inner_add_sq hdiff hconc hx hy⟩⟩
  convert (hsc.convexOn_half_mul_norm_sq_sub hconv).neg using 1
  ext x
  simp only [Pi.neg_apply]
  ring

/-- Subgradient quadratic lower bound for `σg`-strongly convex `g`: for `d ∈ ∂g(x)` and `g y ≠ ⊤`,
`(g x).toReal + ⟪d, y - x⟫ + (σg / 2) * ‖y - x‖ ^ 2 ≤ (g y).toReal`. -/
theorem strongConvex_add_inner_add_sq_le {σg : ℝ} {g : E → EReal}
    (hg : VariationalAnalysis.IsStronglyConvexWith σg g) {x y d : E}
    (hd : d ∈ TauCeti.subdifferential (innerₗ E) g x) (hy : g y ≠ ⊤) :
    (g x).toReal + ⟪d, y - x⟫ + (σg / 2) * ‖y - x‖ ^ 2 ≤ (g y).toReal := by
  rw [real_inner_comm]
  exact hg.toReal_add_inner_add_sq_le hd hy

/-- Dot-notation version of `strongConvex_add_inner_add_sq_le` under
`IsStrongConvexRegAssumption`. -/
theorem IsStrongConvexRegAssumption.toReal_add_inner_add_sq_le {domf : Set E} {σg : ℝ}
    {g : E → EReal} (hg : IsStrongConvexRegAssumption domf σg g) {x y d : E}
    (hd : d ∈ TauCeti.subdifferential (innerₗ E) g x) (hy : g y ≠ ⊤) :
    (g x).toReal + ⟪d, y - x⟫ + (σg / 2) * ‖y - x‖ ^ 2 ≤ (g y).toReal :=
  strongConvex_add_inner_add_sq_le hg.isStronglyConvexWith hd hy

end QuadraticBounds

/-! ### Subproblem, conditional gradient norm, and stationarity (Section 4.1 & Appendix B.1) -/

section SubproblemAndStationarity

/-- Minimizer predicate for the generalized Frank-Wolfe linear-plus-regularizer subproblem:
`g p ≠ ⊤` and `⟪gradf x, p⟫ + (g p).toReal ≤ ⟪gradf x, q⟫ + (g q).toReal` for all `q` with
`g q ≠ ⊤`. -/
@[expose]
def IsGFWSubproblemSol (gradf : E → E) (g : E → EReal) (x p : E) : Prop :=
  g p ≠ ⊤ ∧ ∀ q, g q ≠ ⊤ → ⟪gradf x, p⟫ + (g p).toReal ≤ ⟪gradf x, q⟫ + (g q).toReal

/-- Definitional unfolding of `IsGFWSubproblemSol`. -/
theorem isGFWSubproblemSol_def (gradf : E → E) (g : E → EReal) (x p : E) :
    IsGFWSubproblemSol gradf g x p =
      (g p ≠ ⊤ ∧ ∀ q, g q ≠ ⊤ → ⟪gradf x, p⟫ + (g p).toReal ≤ ⟪gradf x, q⟫ + (g q).toReal) :=
  rfl

/-- Characterization of `IsGFWSubproblemSol`. -/
@[simp, grind =]
theorem isGFWSubproblemSol_iff {gradf : E → E} {g : E → EReal} {x p : E} :
    IsGFWSubproblemSol gradf g x p ↔
      g p ≠ ⊤ ∧ ∀ q, g q ≠ ⊤ → ⟪gradf x, p⟫ + (g p).toReal ≤ ⟪gradf x, q⟫ + (g q).toReal :=
  Iff.rfl

/-- Any subproblem minimizer `p` belongs to the effective domain `{z | g z ≠ ⊤}`. -/
theorem IsGFWSubproblemSol.mem_dom {gradf : E → E} {g : E → EReal} {x p : E}
    (hp : IsGFWSubproblemSol gradf g x p) : p ∈ {z | g z ≠ ⊤} := hp.1

/-- Optimality inequality `⟪gradf x, p⟫ + (g p).toReal ≤ ⟪gradf x, q⟫ + (g q).toReal` for any `q`
with `g q ≠ ⊤`. -/
theorem IsGFWSubproblemSol.le {gradf : E → E} {g : E → EReal} {x p q : E}
    (hp : IsGFWSubproblemSol gradf g x p) (hq : g q ≠ ⊤) :
    ⟪gradf x, p⟫ + (g p).toReal ≤ ⟪gradf x, q⟫ + (g q).toReal := hp.2 q hq

private lemma innerₗ_sub_neg (u a b : E) :
    innerₗ E (b - a) (-u) = ⟪u, a⟫ - ⟪u, b⟫ := by
  rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm, inner_sub_right]
  ring

/-- When `g` never takes the value `⊥`, `p` solves the generalized Frank-Wolfe subproblem at `x`
if and only if `-gradf x ∈ ∂g(p)`. -/
theorem isGFWSubproblemSol_iff_neg_mem_subdifferential {gradf : E → E} {g : E → EReal}
    (hbot : ∀ z, g z ≠ ⊥) {x p : E} :
    IsGFWSubproblemSol gradf g x p ↔ -gradf x ∈ TauCeti.subdifferential (innerₗ E) g p := by
  refine ⟨fun hp ↦ ?_, fun hsub ↦ ?_⟩
  · rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E) hbot hp.mem_dom]
    intro q hq
    rw [innerₗ_sub_neg]
    linarith [hp.le hq]
  · have hp_dom : g p ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hsub
    refine ⟨hp_dom, fun q hq ↦ ?_⟩
    have h := (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E) hbot hp_dom).1
      hsub q hq
    rw [innerₗ_sub_neg] at h
    linarith

/-- Existence of a generalized Frank-Wolfe subproblem minimizer when `g` is proper, lower
semicontinuous, and has compact effective domain. -/
theorem exists_isGFWSubproblemSol {g : E → EReal}
    (hne : ∃ z, g z ≠ ⊤) (hbot : ∀ z, g z ≠ ⊥) (hlsc : LowerSemicontinuous g)
    (hcomp : IsCompact {z | g z ≠ ⊤}) (gradf : E → E) (x : E) :
    ∃ p, IsGFWSubproblemSol gradf g x p := by
  let φ : E → EReal := fun q ↦ ((⟪gradf x, q⟫ : ℝ) : EReal) + g q
  have hlin : LowerSemicontinuous (fun q : E ↦ ((⟪gradf x, q⟫ : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.comp (innerSL ℝ (gradf x)).continuous).lowerSemicontinuous
  have hφ : LowerSemicontinuous φ :=
    hlin.add' hlsc fun _ ↦
      EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨p, hp_mem, hp_min⟩ :=
    (hφ.lowerSemicontinuousOn {z | g z ≠ ⊤}).exists_isMinOn ⟨z₀, hz₀⟩ hcomp
  refine ⟨p, hp_mem, fun q hq ↦ ?_⟩
  have hle := isMinOn_iff.1 hp_min q hq
  dsimp only [φ] at hle
  rwa [← EReal.coe_toReal hp_mem (hbot p), ← EReal.coe_toReal hq (hbot q),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle

/-- Existence of a generalized Frank-Wolfe subproblem minimizer under
`IsStrongConvexRegAssumption`. -/
theorem IsStrongConvexRegAssumption.exists_isGFWSubproblemSol {domf : Set E} {σg : ℝ}
    {g : E → EReal} (hg : IsStrongConvexRegAssumption domf σg g) (gradf : E → E) (x : E) :
    ∃ p, IsGFWSubproblemSol gradf g x p :=
  Papers.arxiv_2110_14759.exists_isGFWSubproblemSol hg.exists_ne_top hg.ne_bot
    hg.lowerSemicontinuous hg.isCompact_dom gradf x

/-- Uniqueness of the subproblem minimizer when `g` is `σg`-strongly convex with `σg > 0`. -/
theorem IsGFWSubproblemSol.eq_of_pos {σg : ℝ} {gradf : E → E} {g : E → EReal}
    (hg : VariationalAnalysis.IsStronglyConvexWith σg g) (hbot : ∀ z, g z ≠ ⊥)
    (hσ : 0 < σg) {x p q : E}
    (hp : IsGFWSubproblemSol gradf g x p) (hq : IsGFWSubproblemSol gradf g x q) : p = q := by
  have hsp := (isGFWSubproblemSol_iff_neg_mem_subdifferential hbot).1 hp
  have hsq := (isGFWSubproblemSol_iff_neg_mem_subdifferential hbot).1 hq
  have h1 := strongConvex_add_inner_add_sq_le hg hsp hq.mem_dom
  have h2 := strongConvex_add_inner_add_sq_le hg hsq hp.mem_dom
  rw [show p - q = -(q - p) by abel, inner_neg_right, norm_neg] at h2
  have hsq_nonpos : σg * ‖q - p‖ ^ 2 ≤ 0 := by linarith
  have hnorm_zero : ‖q - p‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hsq_nonpos hσ) (sq_nonneg _)
  exact (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm_zero))).symm

/-- Conditional gradient norm `S(x) = ⟪gradf x, x - p⟫ + (g x).toReal - (g p).toReal` at `x` with
subproblem candidate `p`. -/
@[expose]
def condGradNorm (gradf : E → E) (g : E → EReal) (x p : E) : ℝ :=
  ⟪gradf x, x - p⟫ + (g x).toReal - (g p).toReal

/-- Definitional unfolding of `condGradNorm`. -/
theorem condGradNorm_def (gradf : E → E) (g : E → EReal) (x p : E) :
    condGradNorm gradf g x p = ⟪gradf x, x - p⟫ + (g x).toReal - (g p).toReal := rfl

/-- Evaluation formula for `condGradNorm`. -/
@[simp, grind =]
theorem condGradNorm_apply (gradf : E → E) (g : E → EReal) (x p : E) :
    condGradNorm gradf g x p = ⟪gradf x, x - p⟫ + (g x).toReal - (g p).toReal := rfl

/-- `condGradNorm` is independent of the choice of subproblem minimizer `p`. -/
theorem condGradNorm_eq_of_isGFWSubproblemSol {gradf : E → E} {g : E → EReal} {x p₁ p₂ : E}
    (hp₁ : IsGFWSubproblemSol gradf g x p₁) (hp₂ : IsGFWSubproblemSol gradf g x p₂) :
    condGradNorm gradf g x p₁ = condGradNorm gradf g x p₂ := by
  have h12 := hp₁.le hp₂.mem_dom
  have h21 := hp₂.le hp₁.mem_dom
  simp only [condGradNorm_apply, inner_sub_right]
  linarith

/-- `condGradNorm gradf g x p` is the greatest element of
`{ ⟪gradf x, x - q⟫ + (g x).toReal - (g q).toReal | q ∈ dom g }`. -/
theorem isGreatest_condGradNorm {gradf : E → E} {g : E → EReal} {x p : E}
    (hp : IsGFWSubproblemSol gradf g x p) :
    IsGreatest ((fun q ↦ ⟪gradf x, x - q⟫ + (g x).toReal - (g q).toReal) '' {q | g q ≠ ⊤})
      (condGradNorm gradf g x p) := by
  refine ⟨⟨p, hp.mem_dom, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have hle := hp.le hq
  simp only [condGradNorm_apply, inner_sub_right]
  linarith

/-- Variational supremum representation of `condGradNorm`: for any subproblem minimizer `p`,
`condGradNorm gradf g x p` equals the supremum of `⟪gradf x, x - q⟫ + (g x).toReal - (g q).toReal`
over `{q | g q ≠ ⊤}`. -/
theorem condGradNorm_eq_sSup {gradf : E → E} {g : E → EReal} {x p : E}
    (hp : IsGFWSubproblemSol gradf g x p) :
    condGradNorm gradf g x p =
      sSup ((fun q ↦ ⟪gradf x, x - q⟫ + (g x).toReal - (g q).toReal) '' {q | g q ≠ ⊤}) :=
  (isGreatest_condGradNorm hp).csSup_eq.symm

/-- Quadratic lower bound on the conditional gradient norm: for `σg`-strongly convex `g` never
equal to `⊥`, `g x ≠ ⊤`, and subproblem minimizer `p`,
`(σg / 2) * ‖x - p‖ ^ 2 ≤ condGradNorm gradf g x p`. -/
theorem half_mul_norm_sub_sq_le_condGradNorm {σg : ℝ} {gradf : E → E} {g : E → EReal}
    (hg : VariationalAnalysis.IsStronglyConvexWith σg g) (hbot : ∀ z, g z ≠ ⊥) {x p : E}
    (hx : g x ≠ ⊤) (hp : IsGFWSubproblemSol gradf g x p) :
    (σg / 2) * ‖x - p‖ ^ 2 ≤ condGradNorm gradf g x p := by
  have hsub := (isGFWSubproblemSol_iff_neg_mem_subdifferential hbot).1 hp
  have hineq := strongConvex_add_inner_add_sq_le hg hsub hx
  rw [inner_neg_left] at hineq
  simp only [condGradNorm_apply]
  linarith

/-- Nonnegativity of `condGradNorm` at any `x ∈ dom g` (valid even when `σg = 0`). -/
theorem condGradNorm_nonneg {gradf : E → E} {g : E → EReal} {x p : E}
    (hx : g x ≠ ⊤) (hp : IsGFWSubproblemSol gradf g x p) :
    0 ≤ condGradNorm gradf g x p := by
  have hle := hp.le hx
  simp only [condGradNorm_apply, inner_sub_right]
  linarith

/-- Stationarity characterization via the conditional gradient norm: when `g` never equals `⊥`,
`g x ≠ ⊤`, and `p` solves the subproblem at `x`, `condGradNorm gradf g x p = 0` iff
`-gradf x ∈ ∂g(x)`. -/
theorem condGradNorm_eq_zero_iff_stationary {gradf : E → E} {g : E → EReal}
    (hbot : ∀ z, g z ≠ ⊥) {x p : E} (hx : g x ≠ ⊤)
    (hp : IsGFWSubproblemSol gradf g x p) :
    condGradNorm gradf g x p = 0 ↔ -gradf x ∈ TauCeti.subdifferential (innerₗ E) g x := by
  rw [le_antisymm_iff, and_iff_left (condGradNorm_nonneg hx hp),
    TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E) hbot hx]
  refine ⟨fun hle q hq ↦ ?_, fun hsub ↦ ?_⟩
  · have hq' := hp.le hq
    rw [innerₗ_sub_neg]
    simp only [condGradNorm_apply, inner_sub_right] at hle
    linarith
  · have hp' := hsub p hp.mem_dom
    rw [innerₗ_sub_neg] at hp'
    simp only [condGradNorm_apply, inner_sub_right]
    linarith

end SubproblemAndStationarity

/-! ### Trajectories, Fundamental Descent Lemma, and Stepsize Schemes (Sections 3.2, 4.1 & B.2) -/

section FundamentalDescent

/-- Generalized Frank-Wolfe trajectory: `x 0` lies in `{z | g z ≠ ⊤}`, and for every `k`, `p k`
solves the subproblem at `x k`, `α k ∈ [0, 1]`, and `x (k + 1) = x k + α k • (p k - x k)`. -/
@[expose]
def IsGFWTrajectory (gradf : E → E) (g : E → EReal) (x p : ℕ → E) (α : ℕ → ℝ) : Prop :=
  x 0 ∈ {z | g z ≠ ⊤} ∧
    ∀ k, IsGFWSubproblemSol gradf g (x k) (p k) ∧ α k ∈ Set.Icc (0 : ℝ) 1 ∧
      x (k + 1) = x k + α k • (p k - x k)

/-- Definitional unfolding of `IsGFWTrajectory`. -/
theorem isGFWTrajectory_def (gradf : E → E) (g : E → EReal) (x p : ℕ → E) (α : ℕ → ℝ) :
    IsGFWTrajectory gradf g x p α =
      (x 0 ∈ {z | g z ≠ ⊤} ∧
        ∀ k, IsGFWSubproblemSol gradf g (x k) (p k) ∧ α k ∈ Set.Icc (0 : ℝ) 1 ∧
          x (k + 1) = x k + α k • (p k - x k)) := rfl

/-- Characterization of `IsGFWTrajectory`. -/
@[simp, grind =]
theorem isGFWTrajectory_iff {gradf : E → E} {g : E → EReal} {x p : ℕ → E} {α : ℕ → ℝ} :
    IsGFWTrajectory gradf g x p α ↔
      x 0 ∈ {z | g z ≠ ⊤} ∧
        ∀ k, IsGFWSubproblemSol gradf g (x k) (p k) ∧ α k ∈ Set.Icc (0 : ℝ) 1 ∧
          x (k + 1) = x k + α k • (p k - x k) := Iff.rfl

namespace IsGFWTrajectory

/-- At step `k`, `p k` solves the generalized Frank-Wolfe subproblem at `x k`. -/
theorem sol {gradf : E → E} {g : E → EReal} {x p : ℕ → E} {α : ℕ → ℝ}
    (htraj : IsGFWTrajectory gradf g x p α) (k : ℕ) :
    IsGFWSubproblemSol gradf g (x k) (p k) := (htraj.2 k).1

/-- At step `k`, the subproblem minimizer `p k` belongs to `{z | g z ≠ ⊤}`. -/
theorem sol_mem_dom {gradf : E → E} {g : E → EReal} {x p : ℕ → E} {α : ℕ → ℝ}
    (htraj : IsGFWTrajectory gradf g x p α) (k : ℕ) :
    p k ∈ {z | g z ≠ ⊤} := (htraj.sol k).mem_dom

/-- At step `k`, the stepsize `α k` lies in `[0, 1]`. -/
theorem step_mem_Icc {gradf : E → E} {g : E → EReal} {x p : ℕ → E} {α : ℕ → ℝ}
    (htraj : IsGFWTrajectory gradf g x p α) (k : ℕ) : α k ∈ Set.Icc (0 : ℝ) 1 := (htraj.2 k).2.1

/-- Convex-combination update `x (k + 1) = x k + α k • (p k - x k)` at step `k`. -/
theorem step_eq {gradf : E → E} {g : E → EReal} {x p : ℕ → E} {α : ℕ → ℝ}
    (htraj : IsGFWTrajectory gradf g x p α) (k : ℕ) :
    x (k + 1) = x k + α k • (p k - x k) := (htraj.2 k).2.2

/-- Every iterate `x k` of a generalized FW trajectory remains in `dom g` when `dom g` is
convex. -/
theorem mem_dom {gradf : E → E} {g : E → EReal} {x p : ℕ → E} {α : ℕ → ℝ}
    (htraj : IsGFWTrajectory gradf g x p α) (hconv : Convex ℝ {z | g z ≠ ⊤}) (k : ℕ) :
    x k ∈ {z | g z ≠ ⊤} := by
  induction k with
  | zero => exact htraj.1
  | succ k ih =>
    rw [htraj.step_eq k]
    exact hconv.add_smul_sub_mem ih (htraj.sol_mem_dom k) (htraj.step_mem_Icc k)

/-- Under `IsStrongConvexRegAssumption`, every iterate `x k` lies in `domf`. -/
theorem mem_domf {domf : Set E} {σg : ℝ} {gradf : E → E} {g : E → EReal} {x p : ℕ → E}
    {α : ℕ → ℝ} (htraj : IsGFWTrajectory gradf g x p α)
    (hg : IsStrongConvexRegAssumption domf σg g) (k : ℕ) : x k ∈ domf :=
  hg.dom_subset (htraj.mem_dom hg.convex_dom k)

/-- Under `IsStrongConvexRegAssumption`, every subproblem solution `p k` lies in `domf`. -/
theorem sol_mem_domf {domf : Set E} {σg : ℝ} {gradf : E → E} {g : E → EReal} {x p : ℕ → E}
    {α : ℕ → ℝ} (htraj : IsGFWTrajectory gradf g x p α)
    (hg : IsStrongConvexRegAssumption domf σg g) (k : ℕ) : p k ∈ domf :=
  hg.dom_subset (htraj.sol_mem_dom k)

end IsGFWTrajectory

omit [InnerProductSpace ℝ E] in
/-- Diameter bound on `‖y - x‖` for points in a compact effective domain `dom g`. -/
theorem norm_sub_le_diam_dom {g : E → EReal} (hcomp : IsCompact {z | g z ≠ ⊤})
    {x y : E} (hx : g x ≠ ⊤) (hy : g y ≠ ⊤) :
    ‖y - x‖ ≤ Metric.diam {z | g z ≠ ⊤} := by
  rw [← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem hcomp.isBounded hy hx

omit [InnerProductSpace ℝ E] in
/-- Squared diameter bound on `‖y - x‖ ^ 2` for points in a compact effective domain `dom g`. -/
theorem norm_sub_sq_le_diam_sq_dom {g : E → EReal} (hcomp : IsCompact {z | g z ≠ ⊤})
    {x y : E} (hx : g x ≠ ⊤) (hy : g y ≠ ⊤) :
    ‖y - x‖ ^ 2 ≤ Metric.diam {z | g z ≠ ⊤} ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_diam_dom hcomp hx hy) 2

/-- Quadratic descent coefficient `K(α) = (1 / 2) * ((Lf + σg) * α ^ 2 - σg * α)`. -/
@[expose]
def descentCoeff (Lf σg α : ℝ) : ℝ := (1 / 2) * ((Lf + σg) * α ^ 2 - σg * α)

/-- Definitional unfolding of `descentCoeff`. -/
theorem descentCoeff_def (Lf σg α : ℝ) :
    descentCoeff Lf σg α = (1 / 2) * ((Lf + σg) * α ^ 2 - σg * α) := rfl

/-- Evaluation formula for `descentCoeff`. -/
@[simp, grind =]
theorem descentCoeff_apply (Lf σg α : ℝ) :
    descentCoeff Lf σg α = (1 / 2) * ((Lf + σg) * α ^ 2 - σg * α) := rfl

/-- At zero stepsize, `descentCoeff Lf σg 0 = 0`. -/
theorem descentCoeff_zero (Lf σg : ℝ) : descentCoeff Lf σg 0 = 0 := by simp

/-- At unit stepsize, `descentCoeff Lf σg 1 = Lf / 2`. -/
theorem descentCoeff_one (Lf σg : ℝ) : descentCoeff Lf σg 1 = Lf / 2 := by
  simp only [descentCoeff_apply]
  ring

/-- When `σg = 0`, `descentCoeff Lf 0 α = (Lf / 2) * α ^ 2`. -/
theorem descentCoeff_convex (Lf α : ℝ) : descentCoeff Lf 0 α = (Lf / 2) * α ^ 2 := by
  simp only [descentCoeff_apply]
  ring

/-- When `Lf = 0`, `descentCoeff 0 σg α = -(σg / 2) * α * (1 - α)`. -/
theorem descentCoeff_concave (σg α : ℝ) : descentCoeff 0 σg α = -(σg / 2) * α * (1 - α) := by
  simp only [descentCoeff_apply]
  ring

/-- `descentCoeff Lf σg α ≤ 0` when `0 ≤ α` and `(Lf + σg) * α ≤ σg`. -/
theorem descentCoeff_nonpos_of_mul_le {Lf σg α : ℝ} (hα : 0 ≤ α) (hle : (Lf + σg) * α ≤ σg) :
    descentCoeff Lf σg α ≤ 0 := by
  rw [descentCoeff_apply]
  nlinarith

/-- `0 < descentCoeff Lf σg α` when `0 < α` and `σg < (Lf + σg) * α`. -/
theorem descentCoeff_pos_of_lt_mul {Lf σg α : ℝ} (hα : 0 < α) (hlt : σg < (Lf + σg) * α) :
    0 < descentCoeff Lf σg α := by
  rw [descentCoeff_apply]
  nlinarith

/-- Fundamental one-step upper bound without compactness of `{z | g z ≠ ⊤}`: for `g x ≠ ⊤`,
subproblem minimizer `p`, and `α ∈ [0, 1]`,
`F(x + α • (p - x)) - F(x) ≤ -α * S(x) + K(α) * ‖p - x‖ ^ 2`. -/
theorem compositeObj_add_smul_sub_le_of_isStronglyConvexWith {domf : Set E} {Lf σg : ℝ}
    {f : E → ℝ} {gradf : E → E} {g : E → EReal}
    (hf : IsSemiConcaveAssumption domf Lf f gradf) (hbot : ∀ z, g z ≠ ⊥)
    (hg : VariationalAnalysis.IsStronglyConvexWith σg g) (hdom : {z | g z ≠ ⊤} ⊆ domf)
    {x p : E} (hx : g x ≠ ⊤) (hp : IsGFWSubproblemSol gradf g x p)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.compositeObj f g (x + α • (p - x)) - TauCeti.compositeObj f g x ≤
      -α * condGradNorm gradf g x p + descentCoeff Lf σg α * ‖p - x‖ ^ 2 := by
  have hsc := (VariationalAnalysis.isStronglyConvexWith_iff_strongConvexOn hbot).1 hg
  have hy_dom : x + α • (p - x) ∈ {z | g z ≠ ⊤} :=
    hsc.1.add_smul_sub_mem hx hp.mem_dom hα
  have hf_le := semiConcave_le_add_inner_add_sq hf (hdom hx) (hdom hy_dom)
  rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hα.1, mul_pow]
    at hf_le
  have hg_le := hsc.2 hx hp.mem_dom (sub_nonneg.2 hα.2) hα.1 (sub_add_cancel 1 α)
  have hpt : (1 - α) • x + α • p = x + α • (p - x) := by module
  dsimp only at hg_le
  simp only [hpt, smul_eq_mul, norm_sub_rev x p] at hg_le
  have hcomb := add_le_add hf_le hg_le
  rw [inner_sub_right] at hcomb
  have hid :
      f x + α * (⟪gradf x, p⟫ - ⟪gradf x, x⟫) + Lf / 2 * (α ^ 2 * ‖p - x‖ ^ 2) +
          ((1 - α) * (g x).toReal + α * (g p).toReal -
            (1 - α) * α * (σg / 2 * ‖p - x‖ ^ 2)) - (f x + (g x).toReal) =
        -α * (⟪gradf x, x⟫ - ⟪gradf x, p⟫ + (g x).toReal - (g p).toReal) +
          1 / 2 * ((Lf + σg) * α ^ 2 - σg * α) * ‖p - x‖ ^ 2 := by
    ring
  simp only [TauCeti.compositeObj_def, condGradNorm_apply, descentCoeff_apply, inner_sub_right]
  linarith

/-- Fundamental one-step upper bound
`F(x + α • (p - x)) - F(x) ≤ -α * S(x) + K(α) * ‖p - x‖ ^ 2` under `IsSemiConcaveAssumption` and
`IsStrongConvexRegAssumption`. -/
theorem compositeObj_add_smul_sub_le {domf : Set E} {Lf σg : ℝ} {f : E → ℝ} {gradf : E → E}
    {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : E} (hx : g x ≠ ⊤)
    (hp : IsGFWSubproblemSol gradf g x p) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.compositeObj f g (x + α • (p - x)) - TauCeti.compositeObj f g x ≤
      -α * condGradNorm gradf g x p + descentCoeff Lf σg α * ‖p - x‖ ^ 2 :=
  compositeObj_add_smul_sub_le_of_isStronglyConvexWith hf hg.ne_bot hg.isStronglyConvexWith
    hg.dom_subset hx hp hα

/-- One-step composite objective decrease along a generalized Frank-Wolfe trajectory:
`α k * S_k - K(α k) * ‖p k - x k‖ ^ 2 ≤ F_k - F_{k+1}`. -/
theorem compositeObj_sub_succ_ge {domf : Set E} {Lf σg : ℝ} {f : E → ℝ} {gradf : E → E}
    {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : ℕ → E} {α : ℕ → ℝ}
    (htraj : IsGFWTrajectory gradf g x p α) (k : ℕ) :
    α k * condGradNorm gradf g (x k) (p k) - descentCoeff Lf σg (α k) * ‖p k - x k‖ ^ 2 ≤
      TauCeti.compositeObj f g (x k) - TauCeti.compositeObj f g (x (k + 1)) := by
  have hle := compositeObj_add_smul_sub_le hf hg (htraj.mem_dom hg.convex_dom k)
    (htraj.sol k) (htraj.step_mem_Icc k)
  rw [← htraj.step_eq k] at hle
  linarith

private lemma sum_Icc_sub_succ (u : ℕ → ℝ) {k₀ k : ℕ} (hk : k₀ ≤ k) :
    ∑ i ∈ Finset.Icc k₀ k, (u i - u (i + 1)) = u k₀ - u (k + 1) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hm), ih]
    ring

/-- Shifted telescoping bound on `min_{k₀ ≤ i ≤ k} S_i`: for `k₀ ≤ k`, `0 < ∑ i ∈ Icc k₀ k, α i`,
and `Fstar ≤ F(x (k + 1))`,
`min_{k₀ ≤ i ≤ k} S_i ≤ (F(x k₀) - Fstar + ∑ i ∈ Icc k₀ k, ‖p i - x i‖ ^ 2 * K(α i)) / ∑ α i`. -/
theorem min_condGradNorm_Icc_le_sum_div {domf : Set E} {Lf σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : ℕ → E} {α : ℕ → ℝ}
    (htraj : IsGFWTrajectory gradf g x p α) {k₀ k : ℕ} (hk : k₀ ≤ k)
    (hα_pos : 0 < ∑ i ∈ Finset.Icc k₀ k, α i) {Fstar : ℝ}
    (hFstar : Fstar ≤ TauCeti.compositeObj f g (x (k + 1))) :
    (Finset.Icc k₀ k).inf' (Finset.nonempty_Icc.2 hk) (fun i ↦ condGradNorm gradf g (x i) (p i)) ≤
      ((TauCeti.compositeObj f g (x k₀) - Fstar) +
        ∑ i ∈ Finset.Icc k₀ k, ‖p i - x i‖ ^ 2 * descentCoeff Lf σg (α i)) /
          ∑ i ∈ Finset.Icc k₀ k, α i := by
  set Smin := (Finset.Icc k₀ k).inf' (Finset.nonempty_Icc.2 hk)
    (fun i ↦ condGradNorm gradf g (x i) (p i))
  have hsum :
      Smin * ∑ i ∈ Finset.Icc k₀ k, α i -
        ∑ i ∈ Finset.Icc k₀ k, ‖p i - x i‖ ^ 2 * descentCoeff Lf σg (α i) ≤
      TauCeti.compositeObj f g (x k₀) - TauCeti.compositeObj f g (x (k + 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← sum_Icc_sub_succ (fun i ↦ TauCeti.compositeObj f g (x i)) hk]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hstep := compositeObj_sub_succ_ge hf hg htraj i
    have hS : Smin ≤ condGradNorm gradf g (x i) (p i) := Finset.inf'_le _ hi
    have hmul : Smin * α i ≤ α i * condGradNorm gradf g (x i) (p i) := by
      rw [mul_comm Smin]
      exact mul_le_mul_of_nonneg_left hS (htraj.step_mem_Icc i).1
    nlinarith [mul_comm (‖p i - x i‖ ^ 2) (descentCoeff Lf σg (α i))]
  exact (le_div_iff₀ hα_pos).2 (by linarith)

/-- Telescoping bound on the minimum conditional gradient norm over `0 ≤ i ≤ k`: when
`0 < ∑ i ∈ range (k + 1), α i` and `Fstar ≤ F(x (k + 1))`,
`min_{0 ≤ i ≤ k} S_i ≤ (F(x 0) - Fstar + ∑ i < k + 1, ‖p i - x i‖ ^ 2 * K(α i)) / ∑ α i`. -/
theorem min_condGradNorm_le_sum_div {domf : Set E} {Lf σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : ℕ → E} {α : ℕ → ℝ}
    (htraj : IsGFWTrajectory gradf g x p α) (k : ℕ)
    (hα_pos : 0 < ∑ i ∈ Finset.range (k + 1), α i) {Fstar : ℝ}
    (hFstar : Fstar ≤ TauCeti.compositeObj f g (x (k + 1))) :
    (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
        (fun i ↦ condGradNorm gradf g (x i) (p i)) ≤
      ((TauCeti.compositeObj f g (x 0) - Fstar) +
        ∑ i ∈ Finset.range (k + 1), ‖p i - x i‖ ^ 2 * descentCoeff Lf σg (α i)) /
          ∑ i ∈ Finset.range (k + 1), α i := by
  have hIcc : Finset.Icc 0 k = Finset.range (k + 1) := by
    ext i
    simp
  have h := min_condGradNorm_Icc_le_sum_div hf hg htraj (Nat.zero_le k)
    (by simpa only [hIcc] using hα_pos) hFstar
  simpa only [hIcc] using h

/-- Unclipped adaptive stepsize ratio
`(1 / (Lf + σg)) * (condGradNorm gradf g x p / ‖p - x‖ ^ 2 + σg / 2)`. -/
@[expose]
def adaptiveStepRatio (Lf σg : ℝ) (gradf : E → E) (g : E → EReal) (x p : E) : ℝ :=
  (1 / (Lf + σg)) * (condGradNorm gradf g x p / ‖p - x‖ ^ 2 + σg / 2)

/-- Definitional unfolding of `adaptiveStepRatio`. -/
theorem adaptiveStepRatio_def (Lf σg : ℝ) (gradf : E → E) (g : E → EReal) (x p : E) :
    adaptiveStepRatio Lf σg gradf g x p =
      (1 / (Lf + σg)) * (condGradNorm gradf g x p / ‖p - x‖ ^ 2 + σg / 2) := rfl

/-- Evaluation formula for `adaptiveStepRatio`. -/
@[simp, grind =]
theorem adaptiveStepRatio_apply (Lf σg : ℝ) (gradf : E → E) (g : E → EReal) (x p : E) :
    adaptiveStepRatio Lf σg gradf g x p =
      (1 / (Lf + σg)) * (condGradNorm gradf g x p / ‖p - x‖ ^ 2 + σg / 2) := rfl

/-- Adaptive stepsize: equals `min 1 (adaptiveStepRatio Lf σg gradf g x p)` when `0 < Lf + σg`,
and `1` when `Lf + σg ≤ 0`. -/
@[expose]
def adaptiveStepSize (Lf σg : ℝ) (gradf : E → E) (g : E → EReal) (x p : E) : ℝ :=
  if Lf + σg ≤ 0 then 1 else min 1 (adaptiveStepRatio Lf σg gradf g x p)

/-- Definitional unfolding of `adaptiveStepSize`. -/
theorem adaptiveStepSize_def (Lf σg : ℝ) (gradf : E → E) (g : E → EReal) (x p : E) :
    adaptiveStepSize Lf σg gradf g x p =
      if Lf + σg ≤ 0 then 1 else min 1 (adaptiveStepRatio Lf σg gradf g x p) := rfl

/-- Evaluation formula for `adaptiveStepSize`. -/
@[simp, grind =]
theorem adaptiveStepSize_apply (Lf σg : ℝ) (gradf : E → E) (g : E → EReal) (x p : E) :
    adaptiveStepSize Lf σg gradf g x p =
      if Lf + σg ≤ 0 then 1 else min 1 (adaptiveStepRatio Lf σg gradf g x p) := rfl

/-- Simplification of `adaptiveStepSize` when `0 < Lf + σg`. -/
theorem adaptiveStepSize_of_pos {Lf σg : ℝ} (hpos : 0 < Lf + σg)
    (gradf : E → E) (g : E → EReal) (x p : E) :
    adaptiveStepSize Lf σg gradf g x p = min 1 (adaptiveStepRatio Lf σg gradf g x p) := by
  rw [adaptiveStepSize_apply, ite_eq_right_iff]
  exact fun h ↦ absurd h hpos.not_ge

/-- For `0 ≤ σg`, `x ∈ dom g`, and subproblem minimizer `p`, `adaptiveStepSize` lies in
`[0, 1]`. -/
theorem adaptiveStepSize_mem_Icc {Lf σg : ℝ} (hσ : 0 ≤ σg)
    {gradf : E → E} {g : E → EReal} {x p : E} (hx : g x ≠ ⊤)
    (hp : IsGFWSubproblemSol gradf g x p) :
    adaptiveStepSize Lf σg gradf g x p ∈ Set.Icc (0 : ℝ) 1 := by
  rw [adaptiveStepSize_apply]
  split_ifs with hle
  · exact right_mem_Icc.2 zero_le_one
  · have hS := condGradNorm_nonneg hx hp
    have hpos : 0 < Lf + σg := not_le.1 hle
    have hratio : 0 ≤ adaptiveStepRatio Lf σg gradf g x p := by
      rw [adaptiveStepRatio_apply]
      positivity
    exact ⟨le_min zero_le_one hratio, min_le_left _ _⟩

/-- One-step adaptive decrease bound in the unclipped regime
`adaptiveStepRatio Lf σg gradf g x p ≤ 1` when `0 < Lf + σg`. -/
theorem compositeObj_sub_adaptive_ge_toto {domf : Set E} {Lf σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) (hpos : 0 < Lf + σg)
    {x p : E} (hx : g x ≠ ⊤) (hp : IsGFWSubproblemSol gradf g x p)
    (hratio : adaptiveStepRatio Lf σg gradf g x p ≤ 1) :
    ‖p - x‖ ^ 2 / (2 * (Lf + σg)) *
        (condGradNorm gradf g x p / ‖p - x‖ ^ 2 + σg / 2) ^ 2 ≤
      TauCeti.compositeObj f g x -
        TauCeti.compositeObj f g (x + adaptiveStepSize Lf σg gradf g x p • (p - x)) := by
  by_cases hr0 : ‖p - x‖ ^ 2 = 0
  · have hpx : p = x := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hr0))
    simp [hpx]
  · have hnorm0 : ‖p - x‖ ≠ 0 := fun h ↦ hr0 (by simp [h])
    have hα_eq : adaptiveStepSize Lf σg gradf g x p = adaptiveStepRatio Lf σg gradf g x p := by
      rw [adaptiveStepSize_of_pos hpos, min_eq_right hratio]
    have hα_mem := adaptiveStepSize_mem_Icc (Lf := Lf) hg.nonneg hx hp
    have hfund := compositeObj_add_smul_sub_le hf hg hx hp hα_mem
    rw [hα_eq] at hfund
    have hid :
        adaptiveStepRatio Lf σg gradf g x p * condGradNorm gradf g x p -
          descentCoeff Lf σg (adaptiveStepRatio Lf σg gradf g x p) * ‖p - x‖ ^ 2 =
        ‖p - x‖ ^ 2 / (2 * (Lf + σg)) *
          (condGradNorm gradf g x p / ‖p - x‖ ^ 2 + σg / 2) ^ 2 := by
      rw [adaptiveStepRatio_apply, descentCoeff_apply]
      field_simp [hpos.ne', hnorm0]
      ring
    rw [hα_eq]
    linarith

/-- One-step adaptive decrease bound `S(x) - (Lf / 2) * ‖p - x‖ ^ 2 ≤ F(x) - F(x + α • (p - x))`
in the clipped regime `1 < adaptiveStepRatio Lf σg gradf g x p` when `0 < Lf + σg`. -/
theorem compositeObj_sub_adaptive_ge_tata {domf : Set E} {Lf σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) (hpos : 0 < Lf + σg)
    {x p : E} (hx : g x ≠ ⊤) (hp : IsGFWSubproblemSol gradf g x p)
    (hratio : 1 < adaptiveStepRatio Lf σg gradf g x p) :
    condGradNorm gradf g x p - (Lf / 2) * ‖p - x‖ ^ 2 ≤
      TauCeti.compositeObj f g x -
        TauCeti.compositeObj f g (x + adaptiveStepSize Lf σg gradf g x p • (p - x)) := by
  have hα_eq : adaptiveStepSize Lf σg gradf g x p = 1 := by
    rw [adaptiveStepSize_of_pos hpos, min_eq_left hratio.le]
  have hfund := compositeObj_add_smul_sub_le hf hg hx hp (right_mem_Icc.2 zero_le_one)
  rw [one_smul, descentCoeff_one] at hfund
  rw [hα_eq, one_smul]
  linarith

/-- One-step decrease `α * S(x) ≤ F(x) - F(x + α • (p - x))` when `α ∈ [0, 1]` satisfies
`(Lf + σg) * α ≤ σg`. -/
theorem compositeObj_sub_smul_ge_small {domf : Set E} {Lf σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : E} (hx : g x ≠ ⊤)
    (hp : IsGFWSubproblemSol gradf g x p) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hle : (Lf + σg) * α ≤ σg) :
    α * condGradNorm gradf g x p ≤
      TauCeti.compositeObj f g x - TauCeti.compositeObj f g (x + α • (p - x)) := by
  have hfund := compositeObj_add_smul_sub_le hf hg hx hp hα
  have hK : descentCoeff Lf σg α ≤ 0 := descentCoeff_nonpos_of_mul_le hα.1 hle
  have hK_mul : descentCoeff Lf σg α * ‖p - x‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hK (sq_nonneg _)
  linarith

/-- One-step decrease `α * (2 - ((Lf + σg) / σg) * α) * S(x) ≤ F(x) - F(x + α • (p - x))` when
`0 < σg`, `α ∈ [0, 1]`, and `σg < (Lf + σg) * α`. -/
theorem compositeObj_sub_smul_ge_large {domf : Set E} {Lf σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) (hσ : 0 < σg) {x p : E} (hx : g x ≠ ⊤)
    (hp : IsGFWSubproblemSol gradf g x p) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hlt : σg < (Lf + σg) * α) :
    α * (2 - ((Lf + σg) / σg) * α) * condGradNorm gradf g x p ≤
      TauCeti.compositeObj f g x - TauCeti.compositeObj f g (x + α • (p - x)) := by
  have hα_pos : 0 < α := by
    by_contra h0
    have hα0 : α = 0 := le_antisymm (not_lt.1 h0) hα.1
    rw [hα0, mul_zero] at hlt
    exact hσ.not_ge hlt.le
  have hK : 0 < descentCoeff Lf σg α := descentCoeff_pos_of_lt_mul hα_pos hlt
  have hfund := compositeObj_add_smul_sub_le hf hg hx hp hα
  have hr := half_mul_norm_sub_sq_le_condGradNorm hg.isStronglyConvexWith hg.ne_bot hx hp
  rw [norm_sub_rev] at hr
  have hr_le : ‖p - x‖ ^ 2 ≤ (2 / σg) * condGradNorm gradf g x p := by
    rw [← le_div_iff₀' (half_pos hσ)] at hr
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hr
  have hK_le : descentCoeff Lf σg α * ‖p - x‖ ^ 2 ≤
      descentCoeff Lf σg α * ((2 / σg) * condGradNorm gradf g x p) :=
    mul_le_mul_of_nonneg_left hr_le hK.le
  have hid :
      α * condGradNorm gradf g x p -
        descentCoeff Lf σg α * ((2 / σg) * condGradNorm gradf g x p) =
      α * (2 - ((Lf + σg) / σg) * α) * condGradNorm gradf g x p := by
    rw [descentCoeff_apply]
    field_simp [hσ.ne']
    ring
  linarith

/-- Combined one-step decrease bound for `0 < σg` and any `α ∈ [0, 1]`:
`α * min 1 (2 - ((Lf + σg) / σg) * α) * S(x) ≤ F(x) - F(x + α • (p - x))`. -/
theorem compositeObj_sub_smul_ge_combined {domf : Set E} {Lf σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) (hσ : 0 < σg) {x p : E} (hx : g x ≠ ⊤)
    (hp : IsGFWSubproblemSol gradf g x p) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    α * min 1 (2 - ((Lf + σg) / σg) * α) * condGradNorm gradf g x p ≤
      TauCeti.compositeObj f g x - TauCeti.compositeObj f g (x + α • (p - x)) := by
  by_cases hle : (Lf + σg) * α ≤ σg
  · have hdiv : ((Lf + σg) / σg) * α ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hσ]
      exact hle
    have hmin : min (1 : ℝ) (2 - ((Lf + σg) / σg) * α) = 1 := min_eq_left (by linarith)
    rw [hmin, mul_one]
    exact compositeObj_sub_smul_ge_small hf hg hx hp hα hle
  · have hlt : σg < (Lf + σg) * α := not_le.1 hle
    have hdiv : 1 < ((Lf + σg) / σg) * α := by
      rw [div_mul_eq_mul_div, one_lt_div hσ]
      exact hlt
    have hmin : min (1 : ℝ) (2 - ((Lf + σg) / σg) * α) = 2 - ((Lf + σg) / σg) * α :=
      min_eq_right (by linarith)
    rw [hmin]
    exact compositeObj_sub_smul_ge_large hf hg hσ hx hp hα hlt

/-- Diameter-bounded one-step decrease when `0 ≤ descentCoeff Lf σg α`:
`α * S(x) - K(α) * (diam {z | g z ≠ ⊤}) ^ 2 ≤ F(x) - F(x + α • (p - x))`. -/
theorem compositeObj_sub_smul_ge_large_diam {domf : Set E} {Lf σg : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : E} (hx : g x ≠ ⊤)
    (hp : IsGFWSubproblemSol gradf g x p) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hK : 0 ≤ descentCoeff Lf σg α) :
    α * condGradNorm gradf g x p - descentCoeff Lf σg α * Metric.diam {z | g z ≠ ⊤} ^ 2 ≤
      TauCeti.compositeObj f g x - TauCeti.compositeObj f g (x + α • (p - x)) := by
  have hfund := compositeObj_add_smul_sub_le hf hg hx hp hα
  have hdiam := norm_sub_sq_le_diam_sq_dom hg.isCompact_dom hx hp.mem_dom
  have hmul := mul_le_mul_of_nonneg_left hdiam hK
  linarith

/-- One-step exact line-search optimality: `α ∈ [0, 1]` minimizes `t ↦ F(x + t • (p - x))` over
`t ∈ [0, 1]`. -/
@[expose]
def IsExactLineSearchStep (f : E → ℝ) (g : E → EReal) (x p : E) (α : ℝ) : Prop :=
  α ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      TauCeti.compositeObj f g (x + α • (p - x)) ≤ TauCeti.compositeObj f g (x + t • (p - x))

/-- Definitional unfolding of `IsExactLineSearchStep`. -/
theorem isExactLineSearchStep_def (f : E → ℝ) (g : E → EReal) (x p : E) (α : ℝ) :
    IsExactLineSearchStep f g x p α =
      (α ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          TauCeti.compositeObj f g (x + α • (p - x)) ≤
            TauCeti.compositeObj f g (x + t • (p - x))) := rfl

/-- Characterization of `IsExactLineSearchStep`. -/
@[simp, grind =]
theorem isExactLineSearchStep_iff {f : E → ℝ} {g : E → EReal} {x p : E} {α : ℝ} :
    IsExactLineSearchStep f g x p α ↔
      α ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          TauCeti.compositeObj f g (x + α • (p - x)) ≤
            TauCeti.compositeObj f g (x + t • (p - x)) := Iff.rfl

/-- Exact line search decrease dominates the decrease of any feasible stepsize `t ∈ [0, 1]`. -/
theorem IsExactLineSearchStep.compositeObj_sub_ge_of_mem_Icc {f : E → ℝ} {g : E → EReal}
    {x p : E} {α : ℝ} (hls : IsExactLineSearchStep f g x p α) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.compositeObj f g x - TauCeti.compositeObj f g (x + t • (p - x)) ≤
      TauCeti.compositeObj f g x - TauCeti.compositeObj f g (x + α • (p - x)) :=
  sub_le_sub_left (hls.2 t ht) _

/-- Exact line search decrease dominates the adaptive stepsize decrease. -/
theorem IsExactLineSearchStep.compositeObj_sub_ge_adaptive {Lf σg : ℝ}
    (hσ : 0 ≤ σg) {f : E → ℝ} {gradf : E → E} {g : E → EReal} {x p : E} {α : ℝ}
    (hls : IsExactLineSearchStep f g x p α) (hx : g x ≠ ⊤)
    (hp : IsGFWSubproblemSol gradf g x p) :
    TauCeti.compositeObj f g x -
        TauCeti.compositeObj f g (x + adaptiveStepSize Lf σg gradf g x p • (p - x)) ≤
      TauCeti.compositeObj f g x - TauCeti.compositeObj f g (x + α • (p - x)) :=
  hls.compositeObj_sub_ge_of_mem_Icc (adaptiveStepSize_mem_Icc hσ hx hp)

/-- Existence of an exact line-search stepsize on `[0, 1]` under `IsSemiConcaveAssumption` and
`IsStrongConvexRegAssumption`. -/
theorem exists_isExactLineSearchStep {domf : Set E} {Lf σg : ℝ} {f : E → ℝ} {gradf : E → E}
    {g : E → EReal} (hf : IsSemiConcaveAssumption domf Lf f gradf)
    (hg : IsStrongConvexRegAssumption domf σg g) {x p : E} (hx : g x ≠ ⊤) (hp : g p ≠ ⊤) :
    ∃ α, IsExactLineSearchStep f g x p α := by
  let γ : ℝ → E := fun t ↦ x + t • (p - x)
  have hγ_cont : Continuous γ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hγ_dom : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ {z | g z ≠ ⊤} := fun t ht ↦
    hg.convex_dom.add_smul_sub_mem hx hp ht
  have hf_lsc : LowerSemicontinuousOn (fun t ↦ ((f (γ t) : ℝ) : EReal)) (Set.Icc 0 1) := by
    refine ContinuousOn.lowerSemicontinuousOn fun t ht ↦ ?_
    have hf_at : ContinuousAt f (γ t) :=
      (hf.hasFDerivAt (hg.dom_subset (hγ_dom t ht))).continuousAt
    exact (continuous_coe_real_ereal.continuousAt.comp
      (hf_at.comp hγ_cont.continuousAt)).continuousWithinAt
  have hg_lsc : LowerSemicontinuousOn (fun t ↦ g (γ t)) (Set.Icc 0 1) :=
    (hg.lowerSemicontinuous.comp hγ_cont).lowerSemicontinuousOn _
  have hF_lsc : LowerSemicontinuousOn (fun t ↦ ((f (γ t) : ℝ) : EReal) + g (γ t)) (Set.Icc 0 1) :=
    hf_lsc.add' hg_lsc fun _ _ ↦
      EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))
  obtain ⟨α, hα_mem, hα_min⟩ :=
    hF_lsc.exists_isMinOn ⟨0, left_mem_Icc.2 zero_le_one⟩ isCompact_Icc
  refine ⟨α, hα_mem, fun t ht ↦ ?_⟩
  have hle : ((f (γ α) : ℝ) : EReal) + g (γ α) ≤ ((f (γ t) : ℝ) : EReal) + g (γ t) := hα_min ht
  rwa [← EReal.coe_toReal (hγ_dom α hα_mem) (hg.ne_bot _),
    ← EReal.coe_toReal (hγ_dom t ht) (hg.ne_bot _), ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hle

/-- Generalized Frank-Wolfe trajectory in which every stepsize `α k` satisfies
`IsExactLineSearchStep f g (x k) (p k) (α k)`. -/
@[expose]
def IsExactLineSearchGFW (f : E → ℝ) (gradf : E → E) (g : E → EReal)
    (x p : ℕ → E) (α : ℕ → ℝ) : Prop :=
  IsGFWTrajectory gradf g x p α ∧ ∀ k, IsExactLineSearchStep f g (x k) (p k) (α k)

/-- Definitional unfolding of `IsExactLineSearchGFW`. -/
theorem isExactLineSearchGFW_def (f : E → ℝ) (gradf : E → E) (g : E → EReal)
    (x p : ℕ → E) (α : ℕ → ℝ) :
    IsExactLineSearchGFW f gradf g x p α =
      (IsGFWTrajectory gradf g x p α ∧ ∀ k, IsExactLineSearchStep f g (x k) (p k) (α k)) := rfl

/-- Characterization of `IsExactLineSearchGFW`. -/
@[simp, grind =]
theorem isExactLineSearchGFW_iff {f : E → ℝ} {gradf : E → E} {g : E → EReal}
    {x p : ℕ → E} {α : ℕ → ℝ} :
    IsExactLineSearchGFW f gradf g x p α ↔
      IsGFWTrajectory gradf g x p α ∧ ∀ k, IsExactLineSearchStep f g (x k) (p k) (α k) := Iff.rfl

/-- Underlying generalized Frank-Wolfe trajectory of an exact line-search trajectory. -/
theorem IsExactLineSearchGFW.to_trajectory {f : E → ℝ} {gradf : E → E} {g : E → EReal}
    {x p : ℕ → E} {α : ℕ → ℝ} (h : IsExactLineSearchGFW f gradf g x p α) :
    IsGFWTrajectory gradf g x p α := h.1

/-- At step `k`, `α k` is an exact line-search stepsize on `[0, 1]`. -/
theorem IsExactLineSearchGFW.step {f : E → ℝ} {gradf : E → E} {g : E → EReal}
    {x p : ℕ → E} {α : ℕ → ℝ} (h : IsExactLineSearchGFW f gradf g x p α) (k : ℕ) :
    IsExactLineSearchStep f g (x k) (p k) (α k) := h.2 k

end FundamentalDescent

end Papers.arxiv_2110_14759

end

end
