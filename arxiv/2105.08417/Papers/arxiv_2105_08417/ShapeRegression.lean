module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jochen Schmid and Miltiadis Poursanidis, "Approximate solutions of convex semi-infinite
optimization problems in finitely many iterations", arXiv:2105.08417,
https://arxiv.org/abs/2105.08417. Original paper copyright (c) 2021 Jochen Schmid and
Miltiadis Poursanidis, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.FunctionSpace.ContDiffSpace.ArzelaAscoli
public import PaperLib.Analysis.FunctionSpace.ContDiffSpace.Basic
public import PaperLib.Analysis.FunctionSpace.ContDiffSpace.Completeness
public import PaperLib.Analysis.FunctionSpace.ContDiffSpace.Counterexample
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Papers.arxiv_2105_08417.Preliminaries

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Shape-Constrained Regression via Convex Semi-Infinite Optimization

Formalization of Section 6 of Jochen Schmid and Miltiadis Poursanidis, *Approximate solutions of
convex semi-infinite optimization problems in finitely many iterations* (`arXiv:2105.08417`),
built on `ContDiffCompactMap` (`PaperLib.Analysis.ContDiffSpace`) and
`Papers.arxiv_2105_08417.Preliminaries`:

1. **Shape-constrained regression (`Papers.arxiv_2105_08417.scrpObj`,
   `Papers.arxiv_2105_08417.scrpConstraint`)**:
   continuity, strict convexity, and constraint convexity showing derivative-constrained MSE
   regression satisfies `Papers.arxiv_2105_08417.IsSipStrictlyConvex`.
2. **Parametric polynomial regression (`Papers.arxiv_2105_08417.polyDegLeMap`,
   `Papers.arxiv_2105_08417.polyDegLeCLM`,
   `Papers.arxiv_2105_08417.polyReg`)**: finite-dimensional polynomial ansatz spaces, injectivity
   when
   `(interior U).Nonempty`, strictly convex coefficient-norm regularization (plus the singleton
   non-injectivity witness), and both function-space and coefficient-space formulations.
3. **Non-parametric regression and $C^{m+1}$ vs. $C^{m,1}$ compactness
   (`Papers.arxiv_2105_08417.not_isClosed_and_not_isCompact_cSucc_ball`,
   `Papers.arxiv_2105_08417.nonparamBall`,
   `Papers.arxiv_2105_08417.l2Reg`)**: non-compactness of the $C^{m+1}$ ball in $C^m$, the
   repaired
   $C^{m,1}$ ball (`ContDiffCompactMap.lipschitzBall`), infinite dimensionality, continuity and
   strict convexity of $L^2$ regularization, and `Papers.arxiv_2105_08417.IsSipStrictlyConvex`.

## Main declarations

- `Papers.arxiv_2105_08417.scrpObj`, `Papers.arxiv_2105_08417.scrpObj_def`,
  `Papers.arxiv_2105_08417.scrpObj_apply`,
  `Papers.arxiv_2105_08417.scrpConstraint`, `Papers.arxiv_2105_08417.scrpConstraint_def`,
  `Papers.arxiv_2105_08417.scrpConstraint_apply`,
  `Papers.arxiv_2105_08417.continuousOn_scrpObj`,
  `Papers.arxiv_2105_08417.continuous_scrpConstraint`,
  `Papers.arxiv_2105_08417.continuousOn_scrpConstraint`,
  `Papers.arxiv_2105_08417.continuousOn_scrpConstraint_of_locallyLipschitz`,
  `Papers.arxiv_2105_08417.isSipContinuousOn_scrp_of_locallyLipschitz`,
  `Papers.arxiv_2105_08417.strictConvexOn_scrpObj`,
  `Papers.arxiv_2105_08417.convexOn_scrpConstraint`,
  `Papers.arxiv_2105_08417.isSipStrictlyConvex_scrp`,
  `Papers.arxiv_2105_08417.isSipStrictlyConvex_scrp_of_locallyLipschitz`.
- `Papers.arxiv_2105_08417.polyDegLeMap`, `Papers.arxiv_2105_08417.polyDegLeMap_def`,
  `Papers.arxiv_2105_08417.polyDegLeMap_apply`,
  `Papers.arxiv_2105_08417.polyDegLeMap_eval`, `Papers.arxiv_2105_08417.polyDegLeCLM`,
  `Papers.arxiv_2105_08417.polyDegLeCLM_def`,
  `Papers.arxiv_2105_08417.polyDegLeCLM_eq_polyDegLeMap`,
  `Papers.arxiv_2105_08417.polyDegLeCLM_apply`,
  `Papers.arxiv_2105_08417.isCompact_polyDegLe_image`,
  `Papers.arxiv_2105_08417.convex_polyDegLe_image`,
  `Papers.arxiv_2105_08417.finite_span_polyDegLe_image`,
  `Papers.arxiv_2105_08417.injective_polyDegLeMap`,
  `Papers.arxiv_2105_08417.injective_polyDegLeCLM`, `Papers.arxiv_2105_08417.polyReg`,
  `Papers.arxiv_2105_08417.polyReg_def`,
  `Papers.arxiv_2105_08417.polyReg_apply_polyDegLeMap`,
  `Papers.arxiv_2105_08417.polyReg_apply_polyDegLeCLM`,
  `Papers.arxiv_2105_08417.continuousOn_polyReg`,
  `Papers.arxiv_2105_08417.continuousOn_polyReg_image`,
  `Papers.arxiv_2105_08417.strictConvexOn_polyReg`,
  `Papers.arxiv_2105_08417.isSipStrictlyConvex_polyParam`,
  `Papers.arxiv_2105_08417.isSipStrictlyConvex_polyCoeff`,
  `Papers.arxiv_2105_08417.not_injective_polyDegLe_singleton`.
- `Papers.arxiv_2105_08417.not_isClosed_and_not_isCompact_cSucc_ball`,
  `Papers.arxiv_2105_08417.nonparamBall`,
  `Papers.arxiv_2105_08417.nonparamBall_def`, `Papers.arxiv_2105_08417.mem_nonparamBall_iff`,
  `Papers.arxiv_2105_08417.nonempty_nonparamBall`,
  `Papers.arxiv_2105_08417.isClosed_nonparamBall`,
  `Papers.arxiv_2105_08417.convex_nonparamBall`,
  `Papers.arxiv_2105_08417.isCompact_nonparamBall`,
  `Papers.arxiv_2105_08417.not_finite_span_nonparamBall`, `Papers.arxiv_2105_08417.l2Reg`,
  `Papers.arxiv_2105_08417.l2Reg_def`,
  `Papers.arxiv_2105_08417.l2Reg_apply`, `Papers.arxiv_2105_08417.continuous_l2Reg`,
  `Papers.arxiv_2105_08417.strictConvexOn_l2Reg`,
  `Papers.arxiv_2105_08417.isSipStrictlyConvex_nonparam`,
  `Papers.arxiv_2105_08417.nonparam_symmUnitInterval_witness`.

## Source correspondence

Anchored to `main.tex` (Section 6, `arXiv:2105.08417v2`):
- Eq. (6.1) (lines 1300–1307): `Papers.arxiv_2105_08417.scrpObj`,
  `Papers.arxiv_2105_08417.scrpConstraint`.
- Proposition 6.1 (lines 1312–1327; interpreting the domain of $\psi_i$ as
  $\mathbb{R}^d \times \mathbb{R}^{\overline{m}}$ matching $u \in U \subset \mathbb{R}^d$):
  `Papers.arxiv_2105_08417.continuousOn_scrpObj`,
  `Papers.arxiv_2105_08417.continuousOn_scrpConstraint`,
  `Papers.arxiv_2105_08417.continuousOn_scrpConstraint_of_locallyLipschitz`,
  `Papers.arxiv_2105_08417.isSipContinuousOn_scrp_of_locallyLipschitz`,
  `Papers.arxiv_2105_08417.strictConvexOn_scrpObj`,
  `Papers.arxiv_2105_08417.convexOn_scrpConstraint`,
  `Papers.arxiv_2105_08417.isSipStrictlyConvex_scrp`,
  `Papers.arxiv_2105_08417.isSipStrictlyConvex_scrp_of_locallyLipschitz`.
- Example 6.2 (lines 1341–1352): `Papers.arxiv_2105_08417.polyDegLeCLM`,
  `Papers.arxiv_2105_08417.polyDegLeMap`,
  `Papers.arxiv_2105_08417.isCompact_polyDegLe_image`,
  `Papers.arxiv_2105_08417.convex_polyDegLe_image`,
  `Papers.arxiv_2105_08417.finite_span_polyDegLe_image`,
  `Papers.arxiv_2105_08417.injective_polyDegLeCLM`,
  `Papers.arxiv_2105_08417.polyReg`, `Papers.arxiv_2105_08417.continuousOn_polyReg`,
  `Papers.arxiv_2105_08417.strictConvexOn_polyReg`,
  `Papers.arxiv_2105_08417.isSipStrictlyConvex_polyParam`,
  `Papers.arxiv_2105_08417.isSipStrictlyConvex_polyCoeff`,
  `Papers.arxiv_2105_08417.not_injective_polyDegLe_singleton`.
- Example 6.3 (lines 1356–1366):
  `Papers.arxiv_2105_08417.not_isClosed_and_not_isCompact_cSucc_ball`,
  `Papers.arxiv_2105_08417.nonparamBall`, `Papers.arxiv_2105_08417.isClosed_nonparamBall`,
  `Papers.arxiv_2105_08417.convex_nonparamBall`,
  `Papers.arxiv_2105_08417.isCompact_nonparamBall`,
  `Papers.arxiv_2105_08417.not_finite_span_nonparamBall`, `Papers.arxiv_2105_08417.l2Reg`,
  `Papers.arxiv_2105_08417.continuous_l2Reg`, `Papers.arxiv_2105_08417.strictConvexOn_l2Reg`,
  `Papers.arxiv_2105_08417.isSipStrictlyConvex_nonparam`,
  `Papers.arxiv_2105_08417.nonparam_symmUnitInterval_witness`.

## Formalization Notes

1. Proposition 6.1 and Section 6 carry `[Fact (m = 0 ∨ UniqueDiffOn ℝ U)]` (automatic for `m = 0`
   and for convex `U` with nonempty interior) so `ContDiffCompactMap m U ℝ` has a well-defined
   `C^m(U, ℝ)` norm and continuous/linear partial derivatives `multiIndexDerivWithin`, together
   with `(hU_ne : U.Nonempty)`, `(hV_ne : V.Nonempty)`, and `(hI_ne : Nonempty I)` from
   Conditions 2.1–2.2.
2. Example 6.2 defines $\sigma(v_w) := \varsigma |w|^2$ on $V = \{v_w : w \in W\}$ assuming only
   compactness of $U$, which fails well-definedness on degenerate sets such as $U = \{0\}$
   (`Papers.arxiv_2105_08417.not_injective_polyDegLe_singleton`). Adding `(interior U).Nonempty`
   yields injectivity (`Papers.arxiv_2105_08417.injective_polyDegLeCLM`), while the
   coefficient-space formulation (`Papers.arxiv_2105_08417.isSipStrictlyConvex_polyCoeff`) holds
   without interior assumptions.
3. Example 6.3 asserts that $\{v \in C^{m+1}(U, \mathbb{R}) : \|v\|_{C^{m+1}} \le R\}$ is compact
   in $C^m(U, \mathbb{R})$, whereas it is neither closed nor compact
   (`Papers.arxiv_2105_08417.not_isClosed_and_not_isCompact_cSucc_ball`); moreover, infinite
   dimensionality requires `1 ≤ d` (for `d = 0`, `ℝ^0 = {0}` has nonempty interior yet
   `C^m(U, ℝ)` is 1-dimensional). Replacing the ansatz set with
   `Papers.arxiv_2105_08417.nonparamBall` restores compactness
   (`Papers.arxiv_2105_08417.isCompact_nonparamBall`), infinite dimensionality for `1 ≤ d`
   (`Papers.arxiv_2105_08417.not_finite_span_nonparamBall`), and
   `Papers.arxiv_2105_08417.IsSipStrictlyConvex`
   (`Papers.arxiv_2105_08417.isSipStrictlyConvex_nonparam`).
-/

public section

noncomputable section

open Filter Metric Set Topology MeasureTheory

open PaperLib
open PaperLib.Optimization
open scoped PaperLib.ContDiffCompactMap

namespace Papers.arxiv_2105_08417

/-! ### 1. General Shape-Constrained Regression Problems -/

section Proposition61

/-- Mean-squared error plus regularization objective for shape-constrained regression on
`ContDiffCompactMap m U ℝ`. -/
@[expose]
def scrpObj {N m d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (uData : Fin N → U) (tData : Fin N → ℝ) (σ : ContDiffCompactMap m U ℝ → ℝ)
    (v : ContDiffCompactMap m U ℝ) : ℝ :=
  ∑ l : Fin N, (v (uData l) - tData l) ^ 2 + σ v

/-- Definitional expansion of `Papers.arxiv_2105_08417.scrpObj`. -/
theorem scrpObj_def {N m d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (uData : Fin N → U) (tData : Fin N → ℝ) (σ : ContDiffCompactMap m U ℝ → ℝ) :
    scrpObj uData tData σ = fun v ↦ ∑ l : Fin N, (v (uData l) - tData l) ^ 2 + σ v :=
  rfl

/-- Evaluation of `Papers.arxiv_2105_08417.scrpObj`. -/
@[simp, grind =]
theorem scrpObj_apply {N m d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (uData : Fin N → U) (tData : Fin N → ℝ) (σ : ContDiffCompactMap m U ℝ → ℝ)
    (v : ContDiffCompactMap m U ℝ) :
    scrpObj uData tData σ v = ∑ l : Fin N, (v (uData l) - tData l) ^ 2 + σ v :=
  rfl

/-- Derivative-based semi-infinite shape constraint `ψ i (u, (∂^α v(u))_{|α| ≤ m})` on
`ContDiffCompactMap m U ℝ` with parameter space `↥U`. -/
@[expose]
def scrpConstraint {m d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))} {I : Type*}
    (ψ : I → EuclideanSpace ℝ (Fin d) × ({α : Fin d → ℕ // ∑ j, α j ≤ m} → ℝ) → ℝ)
    (i : I) (v : ContDiffCompactMap m U ℝ) (u : U) : ℝ :=
  ψ i (u.1, fun α ↦ v.multiIndexDerivWithin α.1 u)

/-- Definitional expansion of `Papers.arxiv_2105_08417.scrpConstraint`. -/
theorem scrpConstraint_def {m d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) {I : Type*}
    (ψ : I → EuclideanSpace ℝ (Fin d) × ({α : Fin d → ℕ // ∑ j, α j ≤ m} → ℝ) → ℝ) (i : I) :
    scrpConstraint (U := U) ψ i =
      fun v u ↦ ψ i (u.1, fun α ↦ v.multiIndexDerivWithin α.1 u) :=
  rfl

/-- Evaluation of `Papers.arxiv_2105_08417.scrpConstraint`. -/
@[simp, grind =]
theorem scrpConstraint_apply {m d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))} {I : Type*}
    (ψ : I → EuclideanSpace ℝ (Fin d) × ({α : Fin d → ℕ // ∑ j, α j ≤ m} → ℝ) → ℝ)
    (i : I) (v : ContDiffCompactMap m U ℝ) (u : U) :
    scrpConstraint ψ i v u = ψ i (u.1, fun α ↦ v.multiIndexDerivWithin α.1 u) :=
  rfl

/-- Continuity of the regression objective `Papers.arxiv_2105_08417.scrpObj` on `V` when `σ` is
continuous
on `V`. -/
theorem continuousOn_scrpObj {N m d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)]
    {V : Set (ContDiffCompactMap m U ℝ)} (uData : Fin N → U) (tData : Fin N → ℝ)
    {σ : ContDiffCompactMap m U ℝ → ℝ} (hσ : ContinuousOn σ V) :
    ContinuousOn (scrpObj uData tData σ) V := by
  have hev : ∀ l : Fin N,
      Continuous (fun v : ContDiffCompactMap m U ℝ ↦ (v (uData l) - tData l) ^ 2) := fun l ↦ by
    have hpt : Continuous (fun v : ContDiffCompactMap m U ℝ ↦ v (uData l)) :=
      (ContDiffCompactMap.continuous_eval (m := m) (U := U) (F := ℝ)).comp
        (continuous_id.prodMk continuous_const)
    exact (hpt.sub continuous_const).pow 2
  have hsum : Continuous (fun v : ContDiffCompactMap m U ℝ ↦
      ∑ l : Fin N, (v (uData l) - tData l) ^ 2) :=
    continuous_finsetSum Finset.univ fun l _ ↦ hev l
  simpa only [scrpObj_def, Pi.add_def] using hsum.continuousOn.add hσ

/-- Joint continuity of `Papers.arxiv_2105_08417.scrpConstraint ψ i` on
`(ContDiffCompactMap m U ℝ) × ↥U`
when `ψ i` is continuous. -/
theorem continuous_scrpConstraint {m d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)] {I : Type*}
    {ψ : I → EuclideanSpace ℝ (Fin d) × ({α : Fin d → ℕ // ∑ j, α j ≤ m} → ℝ) → ℝ}
    (i : I) (hψ : Continuous (ψ i)) :
    Continuous (fun p : ContDiffCompactMap m U ℝ × U ↦ scrpConstraint ψ i p.1 p.2) := by
  have hu : Continuous (fun p : ContDiffCompactMap m U ℝ × U ↦ p.2.1) :=
    continuous_subtype_val.comp continuous_snd
  have hjet : Continuous (fun (p : ContDiffCompactMap m U ℝ × U)
      (α : {α : Fin d → ℕ // ∑ j, α j ≤ m}) ↦ p.1.multiIndexDerivWithin α.1 p.2) :=
    continuous_pi fun α ↦
      ContDiffCompactMap.continuous_multiIndexDerivWithin_prod (m := m) (U := U) (F := ℝ) α.2
  simpa only [Function.comp_def, scrpConstraint_apply] using hψ.comp (hu.prodMk hjet)

/-- Joint continuity of `Papers.arxiv_2105_08417.scrpConstraint ψ i` on `V ×ˢ Set.univ` when `ψ i`
is
continuous. -/
theorem continuousOn_scrpConstraint {m d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)] {I : Type*}
    (V : Set (ContDiffCompactMap m U ℝ))
    {ψ : I → EuclideanSpace ℝ (Fin d) × ({α : Fin d → ℕ // ∑ j, α j ≤ m} → ℝ) → ℝ}
    (i : I) (hψ : Continuous (ψ i)) :
    ContinuousOn (fun p : ContDiffCompactMap m U ℝ × U ↦ scrpConstraint ψ i p.1 p.2)
      (V ×ˢ Set.univ) :=
  (continuous_scrpConstraint i hψ).continuousOn

/-- Joint continuity of `Papers.arxiv_2105_08417.scrpConstraint ψ i` on `V ×ˢ Set.univ` when `ψ i`
is
locally Lipschitz continuous. -/
theorem continuousOn_scrpConstraint_of_locallyLipschitz {m d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)]
    {I : Type*} (V : Set (ContDiffCompactMap m U ℝ))
    {ψ : I → EuclideanSpace ℝ (Fin d) × ({α : Fin d → ℕ // ∑ j, α j ≤ m} → ℝ) → ℝ}
    (i : I) (hψ : LocallyLipschitz (ψ i)) :
    ContinuousOn (fun p : ContDiffCompactMap m U ℝ × U ↦ scrpConstraint ψ i p.1 p.2)
      (V ×ˢ Set.univ) :=
  continuousOn_scrpConstraint V i hψ.continuous

/-- For nonempty compact `U` and `V ⊆ ContDiffCompactMap m U ℝ`, finite nonempty index set `I`,
continuous regularization `σ` on `V`, and locally Lipschitz constraint maps `ψ i`,
shape-constrained regression satisfies `Papers.arxiv_2105_08417.IsSipContinuousOn` on `V` with
parameter space
`↥U`. -/
theorem isSipContinuousOn_scrp_of_locallyLipschitz {N m d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)]
    {I : Type*} {V : Set (ContDiffCompactMap m U ℝ)}
    (hU_ne : U.Nonempty) (hV_ne : V.Nonempty) (hV_comp : IsCompact V)
    (hI_ne : Nonempty I) (hI_fin : Finite I)
    (uData : Fin N → U) (tData : Fin N → ℝ)
    {σ : ContDiffCompactMap m U ℝ → ℝ} (hσ_cont : ContinuousOn σ V)
    {ψ : I → EuclideanSpace ℝ (Fin d) × ({α : Fin d → ℕ // ∑ j, α j ≤ m} → ℝ) → ℝ}
    (hψ_lip : ∀ i, LocallyLipschitz (ψ i)) :
    IsSipContinuousOn V (scrpObj uData tData σ) (scrpConstraint ψ) :=
  isSipContinuousOn_iff.mpr ⟨hV_ne, hV_comp, hU_ne.to_subtype, inferInstance, hI_ne, hI_fin,
    continuousOn_scrpObj uData tData hσ_cont,
    fun i ↦ continuousOn_scrpConstraint_of_locallyLipschitz V i (hψ_lip i)⟩

private lemma sq_convex_gap {x y a b : ℝ} (hab : a + b = 1) :
    a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
  calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
      = a * (1 - a) * x ^ 2 + b * (1 - b) * y ^ 2 - 2 * a * b * x * y := by ring
    _ = a * b * x ^ 2 + b * a * y ^ 2 - 2 * a * b * x * y := by
        rw [show 1 - a = b by linarith, show 1 - b = a by linarith]
    _ = a * b * (x - y) ^ 2 := by ring

private lemma convexOn_sq_comp_sub {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {V : Set E} (hV : Convex ℝ V) (φ : E →ₗ[ℝ] ℝ) (t : ℝ) :
    ConvexOn ℝ V (fun x ↦ (φ x - t) ^ 2) := by
  refine ⟨hV, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, map_add, map_smul]
  have hid : a * (φ x - t) ^ 2 + b * (φ y - t) ^ 2 - (a * φ x + b * φ y - t) ^ 2 =
      a * b * (φ x - φ y) ^ 2 := by
    have ht : a * (φ x - t) + b * (φ y - t) = a * φ x + b * φ y - t := by
      have h1 : (a + b) * t = t := by rw [hab, one_mul]
      linarith
    rw [← ht, sq_convex_gap hab]
    ring
  have hnn : 0 ≤ a * b * (φ x - φ y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

private lemma convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {V : Set E} (hV : Convex ℝ V) (s : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, ConvexOn ℝ V (f i)) :
    ConvexOn ℝ V (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using convexOn_const (0 : ℝ) hV
  | insert a s ha ih =>
    have hadd : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x
      simp [Finset.sum_insert ha]
    rw [hadd]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Strict convexity of `Papers.arxiv_2105_08417.scrpObj` on a convex set `V` when `σ` is strictly
convex
on `V`. -/
theorem strictConvexOn_scrpObj {N m d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {V : Set (ContDiffCompactMap m U ℝ)} (hV : Convex ℝ V)
    (uData : Fin N → U) (tData : Fin N → ℝ)
    {σ : ContDiffCompactMap m U ℝ → ℝ} (hσ : StrictConvexOn ℝ V σ) :
    StrictConvexOn ℝ V (scrpObj uData tData σ) := by
  have hmse : ConvexOn ℝ V (fun v : ContDiffCompactMap m U ℝ ↦
      ∑ l : Fin N, (v (uData l) - tData l) ^ 2) := by
    refine convexOn_finset_sum hV Finset.univ _ fun l _ ↦ ?_
    let ev : ContDiffCompactMap m U ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ v (uData l)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact convexOn_sq_comp_sub hV ev (tData l)
  rw [scrpObj_def]
  convert hmse.add_strictConvexOn hσ

/-- Convexity of `v ↦ Papers.arxiv_2105_08417.scrpConstraint ψ i v u` on a convex set `V` when
`ψ i (u.1, ·)` is affine. -/
theorem convexOn_scrpConstraint {m d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    [Fact (m = 0 ∨ UniqueDiffOn ℝ U)] {I : Type*}
    {V : Set (ContDiffCompactMap m U ℝ)} (hV : Convex ℝ V)
    {ψ : I → EuclideanSpace ℝ (Fin d) × ({α : Fin d → ℕ // ∑ j, α j ≤ m} → ℝ) → ℝ}
    (hψ_aff : ∀ i (u : U),
      ∃ (L : ({α : Fin d → ℕ // ∑ j, α j ≤ m} → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
        ∀ z, ψ i (u.1, z) = L z + c)
    (i : I) (u : U) :
    ConvexOn ℝ V (fun v ↦ scrpConstraint ψ i v u) := by
  obtain ⟨L, c, hL⟩ := hψ_aff i u
  refine ⟨hV, fun v₁ _ v₂ _ a b ha hb hab ↦ ?_⟩
  simp only [scrpConstraint_apply, hL, smul_eq_mul]
  have hlin : (fun α : {α : Fin d → ℕ // ∑ j, α j ≤ m} ↦
      (a • v₁ + b • v₂).multiIndexDerivWithin α.1 u) =
      a • (fun α ↦ v₁.multiIndexDerivWithin α.1 u) +
        b • (fun α ↦ v₂.multiIndexDerivWithin α.1 u) := by
    ext α
    simp [ContDiffCompactMap.multiIndexDerivWithin_add α.2,
      ContDiffCompactMap.multiIndexDerivWithin_smul α.2]
  rw [hlin, L.map_add, L.map_smul, L.map_smul, smul_eq_mul, smul_eq_mul]
  linarith [show a * c + b * c = c by rw [← add_mul, hab, one_mul]]

/-- Shape-constrained regression problems satisfy `Papers.arxiv_2105_08417.IsSipStrictlyConvex` on
`V ⊆ ContDiffCompactMap m U ℝ` with parameter space `↥U` under compactness, convexity,
continuous strictly convex regularization `σ`, continuous constraints `ψ i`, and affine
dependence of `ψ i (u.1, ·)` on the derivative jet. -/
theorem isSipStrictlyConvex_scrp {N m d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)] {I : Type*}
    {V : Set (ContDiffCompactMap m U ℝ)}
    (hU_ne : U.Nonempty) (hV_ne : V.Nonempty) (hV_comp : IsCompact V) (hV_conv : Convex ℝ V)
    (hI_ne : Nonempty I) (hI_fin : Finite I)
    (uData : Fin N → U) (tData : Fin N → ℝ)
    {σ : ContDiffCompactMap m U ℝ → ℝ}
    (hσ_cont : ContinuousOn σ V) (hσ_sconv : StrictConvexOn ℝ V σ)
    {ψ : I → EuclideanSpace ℝ (Fin d) × ({α : Fin d → ℕ // ∑ j, α j ≤ m} → ℝ) → ℝ}
    (hψ_cont : ∀ i, Continuous (ψ i))
    (hψ_aff : ∀ i (u : U),
      ∃ (L : ({α : Fin d → ℕ // ∑ j, α j ≤ m} → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
        ∀ z, ψ i (u.1, z) = L z + c) :
    IsSipStrictlyConvex V (scrpObj uData tData σ) (scrpConstraint ψ) := by
  refine isSipStrictlyConvex_iff.mpr ⟨hV_ne, hV_comp, hV_conv, hU_ne.to_subtype, inferInstance,
    hI_ne, hI_fin, continuousOn_scrpObj uData tData hσ_cont,
    strictConvexOn_scrpObj hV_conv uData tData hσ_sconv,
    fun i ↦ continuousOn_scrpConstraint V i (hψ_cont i),
    fun i u ↦ convexOn_scrpConstraint hV_conv hψ_aff i u⟩

/-- Locally Lipschitz variant of `Papers.arxiv_2105_08417.isSipStrictlyConvex_scrp`. -/
theorem isSipStrictlyConvex_scrp_of_locallyLipschitz {N m d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)]
    {I : Type*} {V : Set (ContDiffCompactMap m U ℝ)}
    (hU_ne : U.Nonempty) (hV_ne : V.Nonempty) (hV_comp : IsCompact V) (hV_conv : Convex ℝ V)
    (hI_ne : Nonempty I) (hI_fin : Finite I)
    (uData : Fin N → U) (tData : Fin N → ℝ)
    {σ : ContDiffCompactMap m U ℝ → ℝ}
    (hσ_cont : ContinuousOn σ V) (hσ_sconv : StrictConvexOn ℝ V σ)
    {ψ : I → EuclideanSpace ℝ (Fin d) × ({α : Fin d → ℕ // ∑ j, α j ≤ m} → ℝ) → ℝ}
    (hψ_lip : ∀ i, LocallyLipschitz (ψ i))
    (hψ_aff : ∀ i (u : U),
      ∃ (L : ({α : Fin d → ℕ // ∑ j, α j ≤ m} → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
        ∀ z, ψ i (u.1, z) = L z + c) :
    IsSipStrictlyConvex V (scrpObj uData tData σ) (scrpConstraint ψ) :=
  isSipStrictlyConvex_scrp hU_ne hV_ne hV_comp hV_conv hI_ne hI_fin uData tData
    hσ_cont hσ_sconv (fun i ↦ (hψ_lip i).continuous) hψ_aff

end Proposition61

/-! ### 2. Parametric Polynomial Regression -/

section Example62

/-- Linear map sending a coefficient vector `w` over multi-indices of total degree at most `n`
to the polynomial `∑ α, w α • ContDiffCompactMap.monomialMap m U α.1` in
`ContDiffCompactMap m U ℝ`. -/
@[expose]
def polyDegLeMap (n m : ℕ) {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) :
    ({α : Fin d → ℕ // ∑ j, α j ≤ n} → ℝ) →ₗ[ℝ] ContDiffCompactMap m U ℝ :=
  Fintype.linearCombination ℝ (fun α : {α : Fin d → ℕ // ∑ j, α j ≤ n} ↦
    ContDiffCompactMap.monomialMap m U α.1)

/-- Definitional expansion of `Papers.arxiv_2105_08417.polyDegLeMap`. -/
theorem polyDegLeMap_def (n m : ℕ) {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) :
    polyDegLeMap n m U =
      Fintype.linearCombination ℝ (fun α : {α : Fin d → ℕ // ∑ j, α j ≤ n} ↦
        ContDiffCompactMap.monomialMap m U α.1) :=
  rfl

/-- Evaluation of `Papers.arxiv_2105_08417.polyDegLeMap` as a linear combination of monomial maps.
-/
@[simp, grind =]
theorem polyDegLeMap_apply (n m : ℕ) {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (w : {α : Fin d → ℕ // ∑ j, α j ≤ n} → ℝ) :
    polyDegLeMap n m U w =
      ∑ α : {α : Fin d → ℕ // ∑ j, α j ≤ n}, w α • ContDiffCompactMap.monomialMap m U α.1 :=
  Fintype.linearCombination_apply ℝ _ w

/-- Pointwise evaluation of `Papers.arxiv_2105_08417.polyDegLeMap n m U w` at `u : U`. -/
theorem polyDegLeMap_eval (n m : ℕ) {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (w : {α : Fin d → ℕ // ∑ j, α j ≤ n} → ℝ) (u : U) :
    polyDegLeMap n m U w u =
      ∑ α : {α : Fin d → ℕ // ∑ j, α j ≤ n}, w α * ∏ j : Fin d, (u.1 j) ^ (α.1 j) := by
  let coeLM : ContDiffCompactMap m U ℝ →ₗ[ℝ] (U → ℝ) :=
    { toFun := DFunLike.coe, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hsum : (polyDegLeMap n m U w : U → ℝ) =
      ∑ α : {α : Fin d → ℕ // ∑ j, α j ≤ n},
        coeLM (w α • ContDiffCompactMap.monomialMap m U α.1) := by
    rw [polyDegLeMap_apply]; exact map_sum coeLM _ _
  refine (congrFun hsum u).trans
    ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun α _ ↦ ?_))
  change (w α • ContDiffCompactMap.monomialMap m U α.1) u = _
  rw [ContDiffCompactMap.smul_apply, smul_eq_mul, ContDiffCompactMap.monomialMap_apply]

/-- Continuous linear map sending degree-`≤ n` polynomial coefficients to
`ContDiffCompactMap m U ℝ`. -/
@[expose]
def polyDegLeCLM (n m : ℕ) {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)] :
    ({α : Fin d → ℕ // ∑ j, α j ≤ n} → ℝ) →L[ℝ] ContDiffCompactMap m U ℝ :=
  (polyDegLeMap n m U).toContinuousLinearMap

/-- Definitional expansion of `Papers.arxiv_2105_08417.polyDegLeCLM` as a `LinearMap`. -/
theorem polyDegLeCLM_def (n m : ℕ) {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)] :
    (polyDegLeCLM n m U).toLinearMap = polyDegLeMap n m U := rfl

/-- Agreement of `Papers.arxiv_2105_08417.polyDegLeCLM` and
`Papers.arxiv_2105_08417.polyDegLeMap` on vectors. -/
theorem polyDegLeCLM_eq_polyDegLeMap (n m : ℕ) {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)]
    (w : {α : Fin d → ℕ // ∑ j, α j ≤ n} → ℝ) :
    polyDegLeCLM n m U w = polyDegLeMap n m U w := rfl

/-- Evaluation of `Papers.arxiv_2105_08417.polyDegLeCLM` as a linear combination of monomial maps.
-/
@[simp, grind =]
theorem polyDegLeCLM_apply (n m : ℕ) {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)]
    (w : {α : Fin d → ℕ // ∑ j, α j ≤ n} → ℝ) :
    polyDegLeCLM n m U w =
      ∑ α : {α : Fin d → ℕ // ∑ j, α j ≤ n}, w α • ContDiffCompactMap.monomialMap m U α.1 :=
  polyDegLeMap_apply n m U w

/-- The image of a compact coefficient set `W` under `Papers.arxiv_2105_08417.polyDegLeCLM` is
compact. -/
theorem isCompact_polyDegLe_image (n m : ℕ) {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)]
    {W : Set ({α : Fin d → ℕ // ∑ j, α j ≤ n} → ℝ)} (hW : IsCompact W) :
    IsCompact (polyDegLeCLM n m U '' W) :=
  hW.image (polyDegLeCLM n m U).continuous

/-- The image of a convex coefficient set `W` under `Papers.arxiv_2105_08417.polyDegLeCLM` is
convex. -/
theorem convex_polyDegLe_image (n m : ℕ) {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)]
    {W : Set ({α : Fin d → ℕ // ∑ j, α j ≤ n} → ℝ)} (hW : Convex ℝ W) :
    Convex ℝ (polyDegLeCLM n m U '' W) :=
  hW.linear_image (polyDegLeCLM n m U).toLinearMap

/-- The linear span of `Papers.arxiv_2105_08417.polyDegLeCLM n m U '' W` is finite-dimensional. -/
theorem finite_span_polyDegLe_image (n m : ℕ) {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)]
    (W : Set ({α : Fin d → ℕ // ∑ j, α j ≤ n} → ℝ)) :
    Module.Finite ℝ (Submodule.span ℝ (polyDegLeCLM n m U '' W)) := by
  have hle : Submodule.span ℝ (polyDegLeCLM n m U '' W) ≤
      LinearMap.range (polyDegLeMap n m U) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, _, rfl⟩
    exact ⟨w, (polyDegLeCLM_eq_polyDegLeMap n m U w).symm⟩
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- Injectivity of `Papers.arxiv_2105_08417.polyDegLeMap` when `(interior U).Nonempty`. -/
theorem injective_polyDegLeMap (n m : ℕ) {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : (interior U).Nonempty) :
    Function.Injective (polyDegLeMap n m U) := by
  rw [polyDegLeMap_def]
  exact ((ContDiffCompactMap.linearIndependent_monomial m hU).comp
    Subtype.val Subtype.val_injective).fintypeLinearCombination_injective

/-- Injectivity of `Papers.arxiv_2105_08417.polyDegLeCLM` when `(interior U).Nonempty`. -/
theorem injective_polyDegLeCLM (n m : ℕ) {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)] (hU : (interior U).Nonempty) :
    Function.Injective (polyDegLeCLM n m U) :=
  injective_polyDegLeMap n m hU

/-- Quadratic coefficient-norm regularization `ς * ∑ α, (w α)^2` pulled back to
`ContDiffCompactMap m U ℝ` via `Function.invFun (Papers.arxiv_2105_08417.polyDegLeMap n m U)`. -/
@[expose]
def polyReg (n m : ℕ) {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (ς : ℝ)
    (v : ContDiffCompactMap m U ℝ) : ℝ :=
  ς * ∑ α : {α : Fin d → ℕ // ∑ j, α j ≤ n},
    (Function.invFun (polyDegLeMap n m U) v α) ^ 2

/-- Definitional expansion of `Papers.arxiv_2105_08417.polyReg`. -/
theorem polyReg_def (n m : ℕ) {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (ς : ℝ)
    (v : ContDiffCompactMap m U ℝ) :
    polyReg n m U ς v =
      ς * ∑ α : {α : Fin d → ℕ // ∑ j, α j ≤ n},
        (Function.invFun (polyDegLeMap n m U) v α) ^ 2 :=
  rfl

/-- Evaluation of `Papers.arxiv_2105_08417.polyReg` on
`Papers.arxiv_2105_08417.polyDegLeMap n m U w` when `(interior U).Nonempty`. -/
theorem polyReg_apply_polyDegLeMap (n m : ℕ) {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (ς : ℝ) (hU : (interior U).Nonempty) (w : {α : Fin d → ℕ // ∑ j, α j ≤ n} → ℝ) :
    polyReg n m U ς (polyDegLeMap n m U w) = ς * ∑ α, (w α) ^ 2 := by
  rw [polyReg_def, Function.leftInverse_invFun (injective_polyDegLeMap n m hU) w]

/-- Evaluation of `Papers.arxiv_2105_08417.polyReg` on
`Papers.arxiv_2105_08417.polyDegLeCLM n m U w` when `(interior U).Nonempty`. -/
@[grind =]
theorem polyReg_apply_polyDegLeCLM (n m : ℕ) {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)] (ς : ℝ)
    (hU : (interior U).Nonempty) (w : {α : Fin d → ℕ // ∑ j, α j ≤ n} → ℝ) :
    polyReg n m U ς (polyDegLeCLM n m U w) = ς * ∑ α, (w α) ^ 2 :=
  polyReg_apply_polyDegLeMap n m ς hU w

/-- Continuity of `Papers.arxiv_2105_08417.polyReg` on the polynomial subspace
`Set.range (Papers.arxiv_2105_08417.polyDegLeCLM n m U)` when `(interior U).Nonempty`. -/
theorem continuousOn_polyReg (n m : ℕ) {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)] (ς : ℝ)
    (hU : (interior U).Nonempty) :
    ContinuousOn (polyReg n m U ς) (Set.range (polyDegLeCLM n m U)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let ec : ({α : Fin d → ℕ // ∑ j, α j ≤ n} → ℝ) ≃L[ℝ] LinearMap.range (polyDegLeMap n m U) :=
    (LinearEquiv.ofInjective (polyDegLeMap n m U)
      (injective_polyDegLeMap n m hU)).toContinuousLinearEquiv
  have hmem : ∀ v : Set.range (polyDegLeCLM n m U),
      v.1 ∈ LinearMap.range (polyDegLeMap n m U) := fun v ↦
    let ⟨w, hw⟩ := v.2
    ⟨w, by rw [← hw, polyDegLeCLM_eq_polyDegLeMap]⟩
  have hcoe : (Set.range (polyDegLeCLM n m U)).domRestrict (polyReg n m U ς) =
      fun v : Set.range (polyDegLeCLM n m U) ↦
        ς * ∑ α : {α : Fin d → ℕ // ∑ j, α j ≤ n}, ((ec.symm ⟨v.1, hmem v⟩) α) ^ 2 := by
    ext v
    obtain ⟨w, hw⟩ := v.2
    rw [Set.domRestrict_apply]
    have hv_eq : v.1 = polyDegLeMap n m U w := by rw [← hw, polyDegLeCLM_eq_polyDegLeMap]
    have hec : ec.symm ⟨v.1, hmem v⟩ = w :=
      ec.injective (Subtype.ext (by simpa [ec] using hv_eq))
    have hleft : polyReg n m U ς v.1 = ς * ∑ α, (w α) ^ 2 := by
      rw [hv_eq, polyReg_apply_polyDegLeMap n m ς hU w]
    rw [hleft, hec]
  rw [hcoe]
  have hmap : Continuous (fun v : Set.range (polyDegLeCLM n m U) ↦ ec.symm ⟨v.1, hmem v⟩) :=
    ec.symm.continuous.comp (continuous_subtype_val.subtype_mk hmem)
  exact continuous_const.mul (continuous_finsetSum Finset.univ fun α _ ↦
    ((continuous_apply α).comp hmap).pow 2)

/-- Continuity of `Papers.arxiv_2105_08417.polyReg` on
`Papers.arxiv_2105_08417.polyDegLeCLM n m U '' W` when `(interior U).Nonempty`. -/
theorem continuousOn_polyReg_image (n m : ℕ) {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)] (ς : ℝ)
    (hU : (interior U).Nonempty) (W : Set ({α : Fin d → ℕ // ∑ j, α j ≤ n} → ℝ)) :
    ContinuousOn (polyReg n m U ς) (polyDegLeCLM n m U '' W) :=
  (continuousOn_polyReg n m ς hU).mono (Set.image_subset_range _ W)

private lemma strictConvexOn_sum_sq {κ : Type*} [Fintype κ] {S : Set (κ → ℝ)}
    (hS : Convex ℝ S) {ς : ℝ} (hς : 0 < ς) :
    StrictConvexOn ℝ S (fun w ↦ ς * ∑ α : κ, (w α) ^ 2) := by
  refine ⟨hS, fun w₁ _ w₂ _ hne a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  have hterm : ∀ α : κ, a * (w₁ α) ^ 2 + b * (w₂ α) ^ 2 - (a * w₁ α + b * w₂ α) ^ 2 =
      a * b * (w₁ α - w₂ α) ^ 2 := fun α ↦ sq_convex_gap hab
  obtain ⟨α₀, hα₀⟩ := Function.ne_iff.mp hne
  have hpos_term : 0 < a * b * (w₁ α₀ - w₂ α₀) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hα₀))
  have hle : a * (w₁ α₀) ^ 2 + b * (w₂ α₀) ^ 2 - (a * w₁ α₀ + b * w₂ α₀) ^ 2 ≤
      ∑ α : κ, (a * (w₁ α) ^ 2 + b * (w₂ α) ^ 2 - (a * w₁ α + b * w₂ α) ^ 2) :=
    Finset.single_le_sum
      (f := fun α : κ ↦ a * (w₁ α) ^ 2 + b * (w₂ α) ^ 2 - (a * w₁ α + b * w₂ α) ^ 2)
      (fun α _ ↦ by rw [hterm α]; exact mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg _))
      (Finset.mem_univ α₀)
  have hsum_pos : 0 < ∑ α : κ, (a * (w₁ α) ^ 2 + b * (w₂ α) ^ 2 - (a * w₁ α + b * w₂ α) ^ 2) :=
    lt_of_lt_of_le (hterm α₀ ▸ hpos_term) hle
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_pos
  nlinarith

/-- Strict convexity of `Papers.arxiv_2105_08417.polyReg` on
`Papers.arxiv_2105_08417.polyDegLeCLM n m U '' W` for
convex `W`, `(interior U).Nonempty`, and `ς > 0`. -/
theorem strictConvexOn_polyReg (n m : ℕ) {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)]
    {W : Set ({α : Fin d → ℕ // ∑ j, α j ≤ n} → ℝ)} (hW : Convex ℝ W)
    {ς : ℝ} (hς : 0 < ς) (hU : (interior U).Nonempty) :
    StrictConvexOn ℝ (polyDegLeCLM n m U '' W) (polyReg n m U ς) := by
  refine ⟨convex_polyDegLe_image n m U hW, ?_⟩
  rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ hvne a b ha hb hab
  have hwne : w₁ ≠ w₂ := fun h ↦ hvne (by rw [h])
  have hlin : a • polyDegLeCLM n m U w₁ + b • polyDegLeCLM n m U w₂ =
      polyDegLeCLM n m U (a • w₁ + b • w₂) := by
    rw [← (polyDegLeCLM n m U).map_smul, ← (polyDegLeCLM n m U).map_smul,
      ← (polyDegLeCLM n m U).map_add]
  rw [hlin, polyReg_apply_polyDegLeCLM n m ς hU, polyReg_apply_polyDegLeCLM n m ς hU,
    polyReg_apply_polyDegLeCLM n m ς hU]
  exact (strictConvexOn_sum_sq hW hς).2 hw₁ hw₂ hwne ha hb hab

/-- Function-space polynomial regression: for compact convex nonempty `W`,
`(interior U).Nonempty`, and `ς > 0`, parametric polynomial regression on
`V = Papers.arxiv_2105_08417.polyDegLeCLM n m U '' W` with continuous affine-in-jet constraints
`ψ i` satisfies `Papers.arxiv_2105_08417.IsSipStrictlyConvex`. -/
theorem isSipStrictlyConvex_polyParam {N n m d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)]
    {I : Type*} {W : Set ({α : Fin d → ℕ // ∑ j, α j ≤ n} → ℝ)}
    (hU_int : (interior U).Nonempty) (hW_ne : W.Nonempty) (hW_comp : IsCompact W)
    (hW_conv : Convex ℝ W) (hI_ne : Nonempty I) (hI_fin : Finite I)
    (uData : Fin N → U) (tData : Fin N → ℝ) {ς : ℝ} (hς : 0 < ς)
    {ψ : I → EuclideanSpace ℝ (Fin d) × ({α : Fin d → ℕ // ∑ j, α j ≤ m} → ℝ) → ℝ}
    (hψ_cont : ∀ i, Continuous (ψ i))
    (hψ_aff : ∀ i (u : U),
      ∃ (L : ({α : Fin d → ℕ // ∑ j, α j ≤ m} → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
        ∀ z, ψ i (u.1, z) = L z + c) :
    IsSipStrictlyConvex (polyDegLeCLM n m U '' W)
      (scrpObj uData tData (polyReg n m U ς)) (scrpConstraint ψ) :=
  isSipStrictlyConvex_scrp (hU_int.mono interior_subset) (hW_ne.image _)
    (isCompact_polyDegLe_image n m U hW_comp) (convex_polyDegLe_image n m U hW_conv)
    hI_ne hI_fin uData tData (continuousOn_polyReg_image n m ς hU_int W)
    (strictConvexOn_polyReg n m hW_conv hς hU_int) hψ_cont hψ_aff

/-- Coefficient-space polynomial regression: directly on compact convex nonempty `W`, the
parametric polynomial regression problem with continuous affine-in-jet constraints `ψ i` satisfies
`Papers.arxiv_2105_08417.IsSipStrictlyConvex` for any nonempty compact `U` (without requiring
`(interior U).Nonempty`). -/
theorem isSipStrictlyConvex_polyCoeff {N n m d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)]
    {I : Type*} {W : Set ({α : Fin d → ℕ // ∑ j, α j ≤ n} → ℝ)}
    (hU_ne : U.Nonempty) (hW_ne : W.Nonempty) (hW_comp : IsCompact W) (hW_conv : Convex ℝ W)
    (hI_ne : Nonempty I) (hI_fin : Finite I)
    (uData : Fin N → U) (tData : Fin N → ℝ) {ς : ℝ} (hς : 0 < ς)
    {ψ : I → EuclideanSpace ℝ (Fin d) × ({α : Fin d → ℕ // ∑ j, α j ≤ m} → ℝ) → ℝ}
    (hψ_cont : ∀ i, Continuous (ψ i))
    (hψ_aff : ∀ i (u : U),
      ∃ (L : ({α : Fin d → ℕ // ∑ j, α j ≤ m} → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
        ∀ z, ψ i (u.1, z) = L z + c) :
    IsSipStrictlyConvex W
      (fun w ↦ ∑ l : Fin N, (polyDegLeCLM n m U w (uData l) - tData l) ^ 2 +
        ς * ∑ α, (w α) ^ 2)
      (fun i w u ↦ scrpConstraint ψ i (polyDegLeCLM n m U w) u) := by
  refine isSipStrictlyConvex_iff.mpr ⟨hW_ne, hW_comp, hW_conv, hU_ne.to_subtype, inferInstance,
    hI_ne, hI_fin, ?_, ?_, ?_, ?_⟩
  · have hev : ∀ l : Fin N, Continuous (fun w : {α : Fin d → ℕ // ∑ j, α j ≤ n} → ℝ ↦
        (polyDegLeCLM n m U w (uData l) - tData l) ^ 2) := fun l ↦ by
      have hpt : Continuous (fun w : {α : Fin d → ℕ // ∑ j, α j ≤ n} → ℝ ↦
          polyDegLeCLM n m U w (uData l)) :=
        ((ContDiffCompactMap.continuous_eval (m := m) (U := U) (F := ℝ)).comp
          ((polyDegLeCLM n m U).continuous.prodMk continuous_const))
      exact (hpt.sub continuous_const).pow 2
    have hmse : Continuous (fun w : {α : Fin d → ℕ // ∑ j, α j ≤ n} → ℝ ↦
        ∑ l : Fin N, (polyDegLeCLM n m U w (uData l) - tData l) ^ 2) :=
      continuous_finsetSum Finset.univ fun l _ ↦ hev l
    have hreg : Continuous (fun w : {α : Fin d → ℕ // ∑ j, α j ≤ n} → ℝ ↦
        ς * ∑ α, (w α) ^ 2) :=
      continuous_const.mul (continuous_finsetSum Finset.univ fun α _ ↦ (continuous_apply α).pow 2)
    simpa only [Pi.add_def] using (hmse.add hreg).continuousOn
  · have hmse_conv : ConvexOn ℝ W (fun w : {α : Fin d → ℕ // ∑ j, α j ≤ n} → ℝ ↦
        ∑ l : Fin N, (polyDegLeCLM n m U w (uData l) - tData l) ^ 2) := by
      refine convexOn_finset_sum hW_conv Finset.univ _ fun l _ ↦ ?_
      let ev : ({α : Fin d → ℕ // ∑ j, α j ≤ n} → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun w ↦ polyDegLeCLM n m U w (uData l)
          map_add' := fun w₁ w₂ ↦ by
            rw [map_add, ContDiffCompactMap.add_apply]
          map_smul' := fun c w ↦ by
            rw [map_smul, ContDiffCompactMap.smul_apply, smul_eq_mul, smul_eq_mul,
              RingHom.id_apply] }
      exact convexOn_sq_comp_sub hW_conv ev (tData l)
    convert hmse_conv.add_strictConvexOn (strictConvexOn_sum_sq hW_conv hς)
  · intro i
    exact ((continuous_scrpConstraint i (hψ_cont i)).comp
      ((polyDegLeCLM n m U).continuous.prodMap continuous_id)).continuousOn
  · intro i u
    have hlin : (fun w : {α : Fin d → ℕ // ∑ j, α j ≤ n} → ℝ ↦
        scrpConstraint ψ i (polyDegLeCLM n m U w) u) =
        (fun v ↦ scrpConstraint ψ i v u) ∘ (polyDegLeCLM n m U).toLinearMap := rfl
    rw [hlin]
    exact ((convexOn_scrpConstraint convex_univ hψ_aff i u).comp_linearMap
      (polyDegLeCLM n m U).toLinearMap).subset (Set.subset_univ W) hW_conv

/-- Non-injectivity on a singleton compact domain `U = {0} ⊂ ℝ^1` (`d = 1, n = 1, m = 0`):
`Papers.arxiv_2105_08417.polyDegLeCLM 1 0 U` is not injective, and distinct coefficient vectors
yield the same
function on `U` with different squared norms `∑ α, (w α)^2`. -/
theorem not_injective_polyDegLe_singleton {U : Set (EuclideanSpace ℝ (Fin 1))}
    (hU : U = {0}) [CompactSpace U] :
    ¬ Function.Injective (polyDegLeCLM 1 0 U) ∧
      ∃ w₁ w₂ : {α : Fin 1 → ℕ // ∑ j, α j ≤ 1} → ℝ,
        w₁ ≠ w₂ ∧ polyDegLeCLM 1 0 U w₁ = polyDegLeCLM 1 0 U w₂ ∧
          ∑ α, (w₁ α) ^ 2 ≠ ∑ α, (w₂ α) ^ 2 := by
  let α₁ : {α : Fin 1 → ℕ // ∑ j, α j ≤ 1} := ⟨fun _ ↦ 1, by simp⟩
  let w₁ : {α : Fin 1 → ℕ // ∑ j, α j ≤ 1} → ℝ := 0
  let w₂ : {α : Fin 1 → ℕ // ∑ j, α j ≤ 1} → ℝ := fun α ↦ if α = α₁ then 1 else 0
  have hwne : w₁ ≠ w₂ := fun h ↦ by simpa [w₁, w₂] using congrFun h α₁
  have hval : polyDegLeCLM 1 0 U w₁ = polyDegLeCLM 1 0 U w₂ := by
    ext u
    have hu0 : u.1 = 0 := Set.mem_singleton_iff.mp (hU ▸ u.2)
    rw [polyDegLeCLM_eq_polyDegLeMap, polyDegLeCLM_eq_polyDegLeMap,
      polyDegLeMap_eval, polyDegLeMap_eval]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases hα : α = α₁
    · subst hα; simp [w₁, α₁, hu0]
    · simp [w₁, w₂, hα]
  have hnorm : ∑ α, (w₁ α) ^ 2 ≠ ∑ α, (w₂ α) ^ 2 := by
    have hs1 : ∑ α, (w₁ α) ^ 2 = 0 := by simp [w₁]
    have hs2 : ∑ α, (w₂ α) ^ 2 = 1 := by
      rw [Finset.sum_eq_single α₁]
      · simp [w₂]
      · intro α _ hα; simp [w₂, hα]
      · intro hnot; exact absurd (Finset.mem_univ α₁) hnot
    rw [hs1, hs2]; norm_num
  exact ⟨fun hinj ↦ hwne (hinj hval), w₁, w₂, hwne, hval, hnorm⟩

end Example62

/-! ### 3. Non-Parametric Regression and `C^{m+1}` vs. `C^{m,1}` Balls -/

section Example63

/-- On `U = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-1) 1}` and `R ≥ 3`, the literal
`C^{m+1}` ball `{v : ContDiffCompactMap m U ℝ | ∃ w : ContDiffCompactMap (m + 1) U ℝ,
(∀ u, w u = v u) ∧ ‖w‖ ≤ R}` is neither closed nor compact in `ContDiffCompactMap m U ℝ`. -/
theorem not_isClosed_and_not_isCompact_cSucc_ball (m : ℕ)
    {U : Set (EuclideanSpace ℝ (Fin 1))}
    (hU : U = {x | x 0 ∈ Set.Icc (-1 : ℝ) 1}) {R : ℝ} (hR : 3 ≤ R)
    [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)]
    [Fact (m + 1 = 0 ∨ UniqueDiffOn ℝ U)] :
    ¬ IsClosed {v : ContDiffCompactMap m U ℝ |
        ∃ w : ContDiffCompactMap (m + 1) U ℝ, (∀ u, w u = v u) ∧ ‖w‖ ≤ R} ∧
      ¬ IsCompact {v : ContDiffCompactMap m U ℝ |
        ∃ w : ContDiffCompactMap (m + 1) U ℝ, (∀ u, w u = v u) ∧ ‖w‖ ≤ R} := by
  have heq : {v : ContDiffCompactMap m U ℝ |
      ∃ w : ContDiffCompactMap (m + 1) U ℝ, (∀ u, w u = v u) ∧ ‖w‖ ≤ R} =
      ContDiffCompactMap.ofLeCLM (U := U) (F := ℝ) (Nat.le_succ m) ''
        Metric.closedBall (0 : ContDiffCompactMap (m + 1) U ℝ) R := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun ⟨w, hwv, hwR⟩ ↦ ⟨w, hwR, ContDiffCompactMap.ext fun u ↦ by
      rw [ContDiffCompactMap.ofLeCLM_apply, ContDiffCompactMap.ofLe_apply, hwv u]⟩,
      fun ⟨w, hwR, hwv⟩ ↦ ⟨w, fun u ↦ DFunLike.congr_fun hwv u, hwR⟩⟩
  rw [heq]
  exact ⟨ContDiffCompactMap.not_isClosed_cSucc_ball m hU hR,
    ContDiffCompactMap.not_isCompact_cSucc_ball m hU hR⟩

/-- Repaired `C^{m,1}` ansatz ball `ContDiffCompactMap.lipschitzBall m U ℝ R R` for
non-parametric shape-constrained regression. -/
@[expose]
def nonparamBall (m : ℕ) {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (R : ℝ) :
    Set (ContDiffCompactMap m U ℝ) :=
  ContDiffCompactMap.lipschitzBall m U ℝ R R

/-- Definitional expansion of `Papers.arxiv_2105_08417.nonparamBall`. -/
theorem nonparamBall_def (m : ℕ) {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (R : ℝ) :
    nonparamBall m U R = ContDiffCompactMap.lipschitzBall m U ℝ R R :=
  rfl

/-- Membership characterization for `Papers.arxiv_2105_08417.nonparamBall`. -/
@[simp, grind =]
theorem mem_nonparamBall_iff {m d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    {v : ContDiffCompactMap m U ℝ} :
    v ∈ nonparamBall m U R ↔
      ‖v‖ ≤ R ∧ ∀ x y : U, ‖v.derivWithin m x - v.derivWithin m y‖ ≤ R * dist x y :=
  ContDiffCompactMap.mem_lipschitzBall_iff

/-- `Papers.arxiv_2105_08417.nonparamBall m U R` is nonempty whenever `0 ≤ R` (witnessed by `0`).
-/
theorem nonempty_nonparamBall (m : ℕ) {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)] {R : ℝ} (hR : 0 ≤ R) :
    (nonparamBall m U R).Nonempty :=
  ⟨0, mem_nonparamBall_iff.mpr ⟨by simpa only [norm_zero] using hR, fun x y ↦ by
    simp only [ContDiffCompactMap.derivWithin_zero_eq, sub_self, norm_zero]
    exact mul_nonneg hR dist_nonneg⟩⟩

/-- `Papers.arxiv_2105_08417.nonparamBall m U R` is closed in `ContDiffCompactMap m U ℝ`. -/
theorem isClosed_nonparamBall (m : ℕ) {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)] (R : ℝ) :
    IsClosed (nonparamBall m U R) :=
  ContDiffCompactMap.isClosed_lipschitzBall m U ℝ R R

/-- `Papers.arxiv_2105_08417.nonparamBall m U R` is convex in `ContDiffCompactMap m U ℝ`. -/
theorem convex_nonparamBall (m : ℕ) {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)] (R : ℝ) :
    Convex ℝ (nonparamBall m U R) :=
  ContDiffCompactMap.convex_lipschitzBall m U ℝ R R

/-- `Papers.arxiv_2105_08417.nonparamBall m U R` is compact on compact convex domains `U` with
nonempty
interior when `m ≥ 1`. -/
theorem isCompact_nonparamBall (m : ℕ) {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace U] [Fact (Convex ℝ U)] [Fact (m = 0 ∨ (interior U).Nonempty)] (R : ℝ) :
    IsCompact (nonparamBall m U R) :=
  ContDiffCompactMap.isCompact_lipschitzBall m U ℝ R R

/-- For `1 ≤ d` and compact convex `U` with nonempty interior and `R > 0`,
`Papers.arxiv_2105_08417.nonparamBall m U R` spans an infinite-dimensional subspace of
`ContDiffCompactMap m U ℝ`. -/
theorem not_finite_span_nonparamBall (m : ℕ) {d : ℕ} (hd : 1 ≤ d)
    (U : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace U] [Fact (Convex ℝ U)]
    [Fact (interior U).Nonempty] {R : ℝ} (hR : 0 < R) :
    ¬ Module.Finite ℝ (Submodule.span ℝ (nonparamBall m U R)) :=
  ContDiffCompactMap.not_finite_span_lipschitzBall m hd hR hR

/-- `L^2` regularization `ς * ∫ x in U, (Function.extend Subtype.val v 0 x) ^ 2` on
`ContDiffCompactMap m U ℝ`. -/
@[expose]
def l2Reg (ς : ℝ) {d m : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (v : ContDiffCompactMap m U ℝ) : ℝ :=
  ς * ∫ x in U, (Function.extend Subtype.val v 0 x) ^ 2

/-- Definitional expansion of `Papers.arxiv_2105_08417.l2Reg`. -/
theorem l2Reg_def (ς : ℝ) {d m : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) :
    l2Reg ς (m := m) (U := U) = fun v : ContDiffCompactMap m U ℝ ↦
      ς * ∫ x in U, (Function.extend Subtype.val (⇑v) 0 x) ^ 2 :=
  rfl

/-- Evaluation of `Papers.arxiv_2105_08417.l2Reg`. -/
@[simp, grind =]
theorem l2Reg_apply (ς : ℝ) {d m : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (v : ContDiffCompactMap m U ℝ) :
    l2Reg ς v = ς * ∫ x in U, (Function.extend Subtype.val v 0 x) ^ 2 :=
  rfl

private lemma integrableOn_extend_sq {d m : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsCompact U) (v : ContDiffCompactMap m U ℝ) :
    IntegrableOn (fun x ↦ (Function.extend Subtype.val (⇑v) 0 x) ^ 2) U volume := by
  have hdom : Continuous (U.domRestrict (Function.extend Subtype.val (⇑v) 0)) := by
    have heq : U.domRestrict (Function.extend Subtype.val (⇑v) 0) = ⇑v := by
      ext u; exact Subtype.val_injective.extend_apply _ _ u
    rw [heq]; exact v.continuous
  exact ((continuousOn_iff_continuous_domRestrict.mpr hdom).pow 2).integrableOn_compact hU

/-- Continuity of `Papers.arxiv_2105_08417.l2Reg ς` on `ContDiffCompactMap m U ℝ` when `U` is
compact. -/
theorem continuous_l2Reg {d m : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)] (ς : ℝ) :
    Continuous (l2Reg ς (m := m) (U := U)) := by
  rw [Metric.continuous_iff]
  intro v ε hε
  have hU_comp : IsCompact U := isCompact_iff_compactSpace.mpr inferInstance
  let M : ℝ := |ς| * (2 * ‖v‖ + 1) * volume.real U + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨min 1 (ε / M), lt_min one_pos (div_pos hε hM_pos), fun w hw ↦ ?_⟩
  have hw1 : dist w v < 1 := hw.trans_le (min_le_left _ _)
  have hwM : dist w v < ε / M := hw.trans_le (min_le_right _ _)
  have hpt : ∀ x ∈ U, ‖(Function.extend Subtype.val (⇑w) 0 x) ^ 2 -
      (Function.extend Subtype.val (⇑v) 0 x) ^ 2‖ ≤ (2 * ‖v‖ + 1) * dist w v := fun x hx ↦ by
    let u : U := ⟨x, hx⟩
    rw [Subtype.val_injective.extend_apply _ _ u, Subtype.val_injective.extend_apply _ _ u,
      Real.norm_eq_abs, show w u ^ 2 - v u ^ 2 = (w u - v u) * (w u + v u) by ring, abs_mul]
    have hdiff : |w u - v u| ≤ dist w v := by
      simpa only [ContDiffCompactMap.sub_apply, Real.norm_eq_abs, dist_eq_norm] using
        (w - v).norm_apply_le u
    have hsum : |w u + v u| ≤ 2 * ‖v‖ + 1 := by
      have hw_norm : ‖w‖ ≤ ‖v‖ + 1 := by
        have htri : ‖w‖ ≤ ‖w - v‖ + ‖v‖ := by
          simpa only [sub_add_cancel] using norm_add_le (w - v) v
        rw [← dist_eq_norm] at htri; linarith
      calc |w u + v u| ≤ |w u| + |v u| := abs_add_le _ _
        _ ≤ ‖w‖ + ‖v‖ := add_le_add (w.norm_apply_le u) (v.norm_apply_le u)
        _ ≤ 2 * ‖v‖ + 1 := by linarith
    exact (mul_le_mul hdiff hsum (abs_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
  have hint_le : |(∫ x in U, (Function.extend Subtype.val (⇑w) 0 x) ^ 2) -
      (∫ x in U, (Function.extend Subtype.val (⇑v) 0 x) ^ 2)| ≤
      (2 * ‖v‖ + 1) * dist w v * volume.real U := by
    rw [← MeasureTheory.integral_sub (integrableOn_extend_sq hU_comp w)
      (integrableOn_extend_sq hU_comp v)]
    simpa only [Real.norm_eq_abs] using
      MeasureTheory.norm_setIntegral_le_of_norm_le_const hU_comp.measure_lt_top hpt
  have hdist : dist (l2Reg ς w) (l2Reg ς v) ≤
      (|ς| * (2 * ‖v‖ + 1) * volume.real U) * dist w v := by
    rw [Real.dist_eq, l2Reg_apply, l2Reg_apply, ← mul_sub, abs_mul]
    exact (mul_le_mul_of_nonneg_left hint_le (abs_nonneg _)).trans_eq (by ring)
  calc dist (l2Reg ς w) (l2Reg ς v)
      ≤ (|ς| * (2 * ‖v‖ + 1) * volume.real U) * dist w v := hdist
    _ ≤ M * dist w v := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) dist_nonneg
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hwM hM_pos
    _ = ε := mul_div_cancel₀ _ hM_pos.ne'

private lemma integral_extend_sq_pos_of_ne_zero {d m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) (hU_int : (interior U).Nonempty)
    {h : ContDiffCompactMap m U ℝ} (hh : h ≠ 0) :
    0 < ∫ x in U, (Function.extend Subtype.val (⇑h) 0 x) ^ 2 := by
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : U, h u₀ ≠ 0 := by
    by_contra hzero; push Not at hzero; exact hh (ContDiffCompactMap.ext hzero)
  let c : ℝ := (h u₀) ^ 2 / 2
  have hc_pos : 0 < c := by positivity
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp (h.continuous.pow 2).continuousAt c hc_pos
  let O : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball u₀.1 r ∩ interior U
  have hO_open : IsOpen O := Metric.isOpen_ball.inter isOpen_interior
  have hU_clos : closure (interior U) = U :=
    (hU_conv.closure_interior_eq_closure_of_nonempty_interior hU_int).trans
      hU_comp.isClosed.closure_eq
  have hO_ne : O.Nonempty := by
    have hu₀_clos : u₀.1 ∈ closure (interior U) := by rw [hU_clos]; exact u₀.2
    obtain ⟨y, hy_int, hy_dist⟩ := Metric.mem_closure_iff.mp hu₀_clos r hr
    exact ⟨y, by simpa only [Metric.mem_ball, dist_comm] using hy_dist, hy_int⟩
  have hOU : O ⊆ U := Set.inter_subset_right.trans interior_subset
  have hO_ne_top : volume O ≠ ⊤ :=
    ((MeasureTheory.measure_mono hOU).trans_lt hU_comp.measure_lt_top).ne
  have hO_pos : 0 < volume.real O :=
    ENNReal.toReal_pos (hO_open.measure_pos volume hO_ne).ne' hO_ne_top
  have hO_le : ∀ x ∈ O, c ≤ (Function.extend Subtype.val (⇑h) 0 x) ^ 2 := fun x hx ↦ by
    have hxU : x ∈ U := hOU hx
    have hclose := hball (show dist (⟨x, hxU⟩ : U) u₀ < r from hx.1)
    rw [Real.dist_eq] at hclose
    rw [Subtype.val_injective.extend_apply _ _ ⟨x, hxU⟩]
    dsimp [c] at hclose ⊢; linarith [(abs_lt.mp hclose).1]
  have hint_U := integrableOn_extend_sq hU_comp h
  have hge_O : c * volume.real O ≤ ∫ x in O, (Function.extend Subtype.val (⇑h) 0 x) ^ 2 :=
    MeasureTheory.setIntegral_ge_of_const_le_real hO_open.measurableSet hO_ne_top hO_le
      (hint_U.mono_set hOU)
  have hle_U : ∫ x in O, (Function.extend Subtype.val (⇑h) 0 x) ^ 2 ≤
      ∫ x in U, (Function.extend Subtype.val (⇑h) 0 x) ^ 2 :=
    MeasureTheory.setIntegral_mono_set hint_U (ae_of_all _ fun _ ↦ sq_nonneg _)
      hOU.eventuallySubset
  exact lt_of_lt_of_le (mul_pos hc_pos hO_pos) (hge_O.trans hle_U)

/-- Strict convexity of `Papers.arxiv_2105_08417.l2Reg ς` on all of `ContDiffCompactMap m U ℝ` for
`ς > 0`
when `U` is compact, convex, and has nonempty interior. -/
theorem strictConvexOn_l2Reg {d m : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace U] [hconv : Fact (Convex ℝ U)] [hint : Fact (interior U).Nonempty]
    {ς : ℝ} (hς : 0 < ς) :
    StrictConvexOn ℝ Set.univ (l2Reg ς (m := m) (U := U)) := by
  have hU_comp : IsCompact U := isCompact_iff_compactSpace.mpr inferInstance
  refine ⟨convex_univ, fun v _ w _ hvw a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, l2Reg_apply]
  let Fv : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (Function.extend Subtype.val (⇑v) 0 x) ^ 2
  let Fw : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (Function.extend Subtype.val (⇑w) 0 x) ^ 2
  let Fc : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ (Function.extend Subtype.val (⇑(a • v + b • w)) 0 x) ^ 2
  let G : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ (Function.extend Subtype.val (⇑(v - w)) 0 x) ^ 2
  have hint_v := integrableOn_extend_sq hU_comp v
  have hint_w := integrableOn_extend_sq hU_comp w
  have hint_c := integrableOn_extend_sq hU_comp (a • v + b • w)
  have heq_on : Set.EqOn (fun x ↦ a * Fv x + b * Fw x - Fc x)
      (fun x ↦ (a * b) * G x) U := fun x hx ↦ by
    let u : U := ⟨x, hx⟩
    dsimp [Fv, Fw, Fc, G]
    rw [Subtype.val_injective.extend_apply _ _ u, Subtype.val_injective.extend_apply _ _ u,
      Subtype.val_injective.extend_apply _ _ u, Subtype.val_injective.extend_apply _ _ u]
    simp only [ContDiffCompactMap.add_apply, ContDiffCompactMap.sub_apply,
      ContDiffCompactMap.smul_apply, smul_eq_mul]
    exact sq_convex_gap hab
  have hcomb : a * (∫ x in U, Fv x) + b * (∫ x in U, Fw x) - (∫ x in U, Fc x) =
      (a * b) * ∫ x in U, G x := by
    calc a * (∫ x in U, Fv x) + b * (∫ x in U, Fw x) - (∫ x in U, Fc x)
        = (∫ x in U, a * Fv x) + (∫ x in U, b * Fw x) - (∫ x in U, Fc x) := by
          simp only [← smul_eq_mul, MeasureTheory.integral_smul]
      _ = (∫ x in U, (a * Fv x + b * Fw x)) - (∫ x in U, Fc x) := by
          rw [← MeasureTheory.integral_add (hint_v.const_mul a) (hint_w.const_mul b)]
      _ = ∫ x in U, (a * Fv x + b * Fw x - Fc x) := by
          have hint_ab : IntegrableOn (fun x ↦ a * Fv x + b * Fw x) U volume :=
            (hint_v.const_mul a).add (hint_w.const_mul b)
          rw [← MeasureTheory.integral_sub hint_ab hint_c]
      _ = ∫ x in U, (a * b) * G x :=
          MeasureTheory.setIntegral_congr_fun hU_comp.measurableSet heq_on
      _ = (a * b) * ∫ x in U, G x := by simp only [← smul_eq_mul, MeasureTheory.integral_smul]
  have hG_pos : 0 < ∫ x in U, G x :=
    integral_extend_sq_pos_of_ne_zero hU_comp hconv.out hint.out (sub_ne_zero.mpr hvw)
  have hgap : 0 < a * (∫ x in U, Fv x) + b * (∫ x in U, Fw x) - (∫ x in U, Fc x) :=
    hcomb ▸ mul_pos (mul_pos ha hb) hG_pos
  change ς * (∫ x in U, Fc x) < a * (ς * ∫ x in U, Fv x) + b * (ς * ∫ x in U, Fw x)
  nlinarith

/-- Non-parametric shape-constrained regression on the repaired `C^{m,1}` ball
`Papers.arxiv_2105_08417.nonparamBall m U R` with `L^2` regularization
`Papers.arxiv_2105_08417.l2Reg ς` satisfies
`Papers.arxiv_2105_08417.IsSipStrictlyConvex`. -/
theorem isSipStrictlyConvex_nonparam {N m d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace U] [Fact (Convex ℝ U)] [hint : Fact (interior U).Nonempty]
    {I : Type*} (hI_ne : Nonempty I) (hI_fin : Finite I)
    (uData : Fin N → U) (tData : Fin N → ℝ)
    {R ς : ℝ} (hR : 0 < R) (hς : 0 < ς)
    {ψ : I → EuclideanSpace ℝ (Fin d) × ({α : Fin d → ℕ // ∑ j, α j ≤ m} → ℝ) → ℝ}
    (hψ_cont : ∀ i, Continuous (ψ i))
    (hψ_aff : ∀ i (u : U),
      ∃ (L : ({α : Fin d → ℕ // ∑ j, α j ≤ m} → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
        ∀ z, ψ i (u.1, z) = L z + c) :
    IsSipStrictlyConvex (nonparamBall m U R)
      (scrpObj uData tData (l2Reg ς)) (scrpConstraint ψ) :=
  isSipStrictlyConvex_scrp (hint.out.mono interior_subset) (nonempty_nonparamBall m U hR.le)
    (isCompact_nonparamBall m U R) (convex_nonparamBall m U R) hI_ne hI_fin uData tData
    (continuous_l2Reg ς).continuousOn
    ((strictConvexOn_l2Reg hς).subset (Set.subset_univ _) (convex_nonparamBall m U R))
    hψ_cont hψ_aff

/-- Concrete intended-domain non-vacuity witness on `ContDiffCompactMap.symmUnitInterval`: for
`R > 0` and `ς > 0`, the `C^{m,1}` ball `Papers.arxiv_2105_08417.nonparamBall` is compact, convex,
infinite-dimensional, and (with boundedness constraint `-1 ≤ v(u) ≤ 1`) satisfies
`Papers.arxiv_2105_08417.IsSipStrictlyConvex` and strict feasibility. -/
theorem nonparam_symmUnitInterval_witness (m : ℕ) {N : ℕ}
    (uData : Fin N → ContDiffCompactMap.symmUnitInterval) (tData : Fin N → ℝ)
    {R ς : ℝ} (hR : 0 < R) (hς : 0 < ς) :
    IsCompact (nonparamBall m ContDiffCompactMap.symmUnitInterval R) ∧
      Convex ℝ (nonparamBall m ContDiffCompactMap.symmUnitInterval R) ∧
      ¬ Module.Finite ℝ
          (Submodule.span ℝ (nonparamBall m ContDiffCompactMap.symmUnitInterval R)) ∧
      IsSipStrictlyConvex (nonparamBall m ContDiffCompactMap.symmUnitInterval R)
        (scrpObj uData tData (l2Reg ς))
        (scrpConstraint (fun (i : Fin 2)
          (p : EuclideanSpace ℝ (Fin 1) × ({α : Fin 1 → ℕ // ∑ j, α j ≤ m} → ℝ)) ↦
            if i = 0 then p.2 ⟨0, by simp⟩ - 1 else -p.2 ⟨0, by simp⟩ - 1)) ∧
      (sipStrictFeasibleSet (nonparamBall m ContDiffCompactMap.symmUnitInterval R)
        (scrpConstraint (fun (i : Fin 2)
          (p : EuclideanSpace ℝ (Fin 1) × ({α : Fin 1 → ℕ // ∑ j, α j ≤ m} → ℝ)) ↦
            if i = 0 then p.2 ⟨0, by simp⟩ - 1 else -p.2 ⟨0, by simp⟩ - 1))
        Set.univ).Nonempty := by
  let U := ContDiffCompactMap.symmUnitInterval
  let α₀ : {α : Fin 1 → ℕ // ∑ j, α j ≤ m} := ⟨0, by simp⟩
  let ψ : Fin 2 → EuclideanSpace ℝ (Fin 1) × ({α : Fin 1 → ℕ // ∑ j, α j ≤ m} → ℝ) → ℝ :=
    fun i p ↦ if i = 0 then p.2 α₀ - 1 else -p.2 α₀ - 1
  have hψ_cont : ∀ i : Fin 2, Continuous (ψ i) := by
    intro i
    by_cases hi : i = 0
    · simp only [ψ, hi, ↓reduceIte]
      exact ((continuous_apply α₀).comp continuous_snd).sub continuous_const
    · simp only [ψ, hi, ↓reduceIte]
      exact (((continuous_apply α₀).comp continuous_snd).neg).sub continuous_const
  have hψ_aff : ∀ i (u : U),
      ∃ (L : ({α : Fin 1 → ℕ // ∑ j, α j ≤ m} → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
        ∀ z, ψ i (u.1, z) = L z + c := fun i _ ↦
    if hi : i = 0 then
      ⟨LinearMap.proj α₀, -1, fun z ↦ by simp [ψ, hi, sub_eq_add_neg]⟩
    else
      ⟨-LinearMap.proj α₀, -1, fun z ↦ by simp [ψ, hi, sub_eq_add_neg]⟩
  have hstrict : (sipStrictFeasibleSet (nonparamBall m U R)
      (scrpConstraint ψ) Set.univ).Nonempty := by
    refine ⟨0, mem_sipStrictFeasibleSet_iff.mpr ⟨?_, fun u _ i ↦ ?_⟩⟩
    · exact mem_nonparamBall_iff.mpr ⟨by simpa only [norm_zero] using hR.le, fun x y ↦ by
        simp only [ContDiffCompactMap.derivWithin_zero_eq, sub_self, norm_zero]
        exact mul_nonneg hR.le dist_nonneg⟩
    · simp only [ψ, scrpConstraint_apply, α₀, ContDiffCompactMap.multiIndexDerivWithin_zero]
      split_ifs <;> norm_num
  exact ⟨isCompact_nonparamBall m U R, convex_nonparamBall m U R,
    not_finite_span_nonparamBall m le_rfl U hR,
    isSipStrictlyConvex_nonparam ⟨(0 : Fin 2)⟩ inferInstance uData tData hR hς hψ_cont hψ_aff,
    hstrict⟩

end Example63

end Papers.arxiv_2105_08417
