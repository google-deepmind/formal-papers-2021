module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yadollah AryaNejad, Nishteman Zandi, "2D
   viscoelastic equation from the perspective of Lie groups", arXiv:2110.06849 (v2),
   https://arxiv.org/abs/2110.06849. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_06849.Foundations

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Similarity Variables, Invariant Functions, and Reduced PDEs for the 2D Viscoelastic Equation

Formalization of Section 4 and Tables 3–4 of Yadollah AryaNejad and Nishteman Zandi,
*2D viscoelastic equation from the perspective of Lie groups* (`arXiv:2110.06849v2`,
`ViscoelasticEQ.tex`, lines 360–440, CC0 1.0):

1. **Table 3 similarity projections, sections, and invariant function characterizations**:
   defines the five continuous linear projection maps `simMap1`–`simMap5 : (Fin 3 → ℝ) →L[ℝ]
   (Fin 2 → ℝ)` and right-inverse sections `secMap1`–`secMap5 : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ)`,
   associates point vector fields `genH1`–`genH5 : PdePointVectorField 3 2`, and proves for every
   differentiable scalar function `u : (Fin 3 → ℝ) → ℝ` that `u` is annihilated by `H_i` if and
   only if `u = h ∘ simMap_i` for some differentiable `h : (Fin 2 → ℝ) → ℝ` (namely
   `h = u ∘ secMap_i`, which also inherits `C^k` regularity whenever `u` is `C^k`).
2. **Exact reduced PDEs for Table 3 and rotational equivalence**:
   defines the 2D multi-indices `rXX`, `rYY`, `rXXX`, `rXXY`, `rXYY`, `rYYY` and the five exact
   reduced PDE residuals `reducedResidual1`–`reducedResidual5`, proves chain-rule residual
   reductions `viscoelasticResidual_comp_simMap1`–`viscoelasticResidual_comp_simMap5` and solution
   equivalences `isViscoelasticSolution_comp_simMap1_iff`–`isViscoelasticSolution_comp_simMap5_iff`
   for general `a, b : ℝ` and `ContDiff ℝ 3 h`, and links `(H₁, H₂)` and `(H₄, H₅)` via the
   rotational flow `flowX4 (π / 2)` from `Foundations.lean`.
3. **Refutations of Section 4 and Table 4 discrepancies**:
   defines the five printed residuals `printedReducedResidual1`–`printedReducedResidual5`
   from Table 4 and Eq. `\eqref{redu}`, proves explicit `ContDiff ℝ ⊤` solution counterexamples
   refuting every printed row under its exact sharpness condition (`a ≠ 0 ∨ b ≠ 0` for rows 1, 2,
   4, 5, and unconditionally for all `a, b : ℝ` for row 3), and proves that the generator
   `X₁ + X₃` printed on line 419 fails to annihilate `(x, y - t)` and differs from the
   characteristic equation on line 422 (`X₂ + X₃`).

## Main declarations

- `Papers.arxiv_2110_06849.simMap1`–`simMap5`, `Papers.arxiv_2110_06849.secMap1`–`secMap5`.
- `Papers.arxiv_2110_06849.genH1`–`genH5`.
- `Papers.arxiv_2110_06849.isInvariantH1_iff`–`isInvariantH5_iff`.
- `Papers.arxiv_2110_06849.rXX`, `Papers.arxiv_2110_06849.rYY`,
  `Papers.arxiv_2110_06849.rXXX`, `Papers.arxiv_2110_06849.rXXY`,
  `Papers.arxiv_2110_06849.rXYY`, `Papers.arxiv_2110_06849.rYYY`.
- `Papers.arxiv_2110_06849.reducedResidual1`–`reducedResidual5`,
  `Papers.arxiv_2110_06849.viscoelasticResidual_comp_simMap1`–
  `viscoelasticResidual_comp_simMap5`,
  `Papers.arxiv_2110_06849.isViscoelasticSolution_comp_simMap1_iff`–
  `isViscoelasticSolution_comp_simMap5_iff`.
- `Papers.arxiv_2110_06849.simMap1_comp_flowX4_pi_div_two`,
  `Papers.arxiv_2110_06849.simMap4_comp_flowX4_pi_div_two`.
- `Papers.arxiv_2110_06849.printedReducedResidual1`–`printedReducedResidual5`,
  `Papers.arxiv_2110_06849.printedReducedResidual1_counterexample`–
  `printedReducedResidual5_counterexample`,
  `Papers.arxiv_2110_06849.genH4_actionBase_simMap5_fst_ne_zero`.

## Source correspondence

`ViscoelasticEQ.tex` (`arXiv:2110.06849v2`), Section 4, Tables 3–4 (lines 360–440):
- Table 3: `simMap1`–`simMap5`, `secMap1`–`secMap5`, `genH1`–`genH5`,
  `isInvariantH1_iff`–`isInvariantH5_iff`, and `contDiff_invariantH1`–`contDiff_invariantH5`.
- Table 4 and Eq. `\eqref{redu}` (exact reductions):
  `reducedResidual1`–`reducedResidual5`,
  `viscoelasticResidual_comp_simMap1`–`viscoelasticResidual_comp_simMap5`,
  `isViscoelasticSolution_comp_simMap1_iff`–`isViscoelasticSolution_comp_simMap5_iff`.
- Table 4 and Section 4 refutations:
  `printedReducedResidual1`–`printedReducedResidual5`,
  `printedReducedResidual1_counterexample`–`printedReducedResidual5_counterexample`,
  `genH4_actionBase_simMap5_fst_ne_zero`.

## Formalization Notes

In `arXiv:2110.06849v2` (Section 4 and Tables 3–4):
1. Table 4 Rows 1–2 add spurious terms `-a h_{ηηη} - b h_{ηη}` absent from the true reduced PDE
   `h_{ηη} - a h_{ξξη} - b h_{ξξ} - g = 0`; refutations hold whenever `a ≠ 0 ∨ b ≠ 0`.
2. Table 4 Row 3 (`H₃ = ∂_t`) duplicates Rows 1–2 instead of `-b (h_{ξξ} + h_{ηη}) - g = 0`;
   refuted unconditionally for all `a, b : ℝ` by `u(x, y, t) = y²`, `f(x, y, t) = -2 b`.
3. Table 4 Row 4 (`H₄ = ∂_x + ∂_t`) prints `+ a h_{ξξη}` and doubles `-b h_{ξξ}` instead of
   `(1 - b) h_{ξξ} + a h_{ξξξ} + a h_{ξηη} - b h_{ηη} - g = 0`; refuted whenever `a ≠ 0 ∨ b ≠ 0`.
4. Table 4 Row 5 (`H₅ = ∂_y + ∂_t`) and Eq. `\eqref{redu}` double `a h_{ηηη}`, `-b h_{ξξ}`, and
   `-b h_{ηη}` relative to `(1 - b) h_{ηη} + a h_{ξξη} + a h_{ηηη} - b h_{ξξ} - g = 0`; refuted
   whenever `a ≠ 0 ∨ b ≠ 0`.
5. Line 419 and line 437 name `H₅ := X₁ + X₃` while the characteristic equation on line 422
   (`dx / 0 = dy / 1 = dt / 1`) and the similarity coordinates `(x, y - t)` on line 426 and
   Table 3 Row 5 belong to `X₂ + X₃` (`genH4_actionBase_simMap5_fst_ne_zero`).
-/

@[expose] public section

open ContinuousLinearMap (proj comp_apply proj_apply)
open scoped ContDiff

namespace Papers.arxiv_2110_06849

open Manifold

/-! ### 1. Similarity projections, sections, generators, and invariant functions -/

section InvariantVariables

/-- Similarity variable projection `π₁(x, y, t) = (y, t)` for `H₁ = ∂_x`. -/
noncomputable def simMap1 : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    match i with
    | 0 => ContinuousLinearMap.proj 1
    | 1 => ContinuousLinearMap.proj 2

/-- Similarity variable projection `π₂(x, y, t) = (x, t)` for `H₂ = ∂_y`. -/
noncomputable def simMap2 : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    match i with
    | 0 => ContinuousLinearMap.proj 0
    | 1 => ContinuousLinearMap.proj 2

/-- Similarity variable projection `π₃(x, y, t) = (x, y)` for `H₃ = ∂_t`. -/
noncomputable def simMap3 : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    match i with
    | 0 => ContinuousLinearMap.proj 0
    | 1 => ContinuousLinearMap.proj 1

/-- Similarity variable projection `π₄(x, y, t) = (x - t, y)` for `H₄ = ∂_x + ∂_t`. -/
noncomputable def simMap4 : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    match i with
    | 0 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
    | 1 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1

/-- Similarity variable projection `π₅(x, y, t) = (x, y - t)` for `H₅ = ∂_y + ∂_t`. -/
noncomputable def simMap5 : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    match i with
    | 0 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
    | 1 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2

/-- Section `σ₁(ξ, η) = (0, ξ, η)` satisfying `π₁ ∘ σ₁ = id`. -/
noncomputable def secMap1 : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun j ↦
    match j with
    | 0 => 0
    | 1 => ContinuousLinearMap.proj 0
    | 2 => ContinuousLinearMap.proj 1

/-- Section `σ₂(ξ, η) = (ξ, 0, η)` satisfying `π₂ ∘ σ₂ = id`. -/
noncomputable def secMap2 : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun j ↦
    match j with
    | 0 => ContinuousLinearMap.proj 0
    | 1 => 0
    | 2 => ContinuousLinearMap.proj 1

/-- Section `σ₃(ξ, η) = (ξ, η, 0)` satisfying `π₃ ∘ σ₃ = id`. -/
noncomputable def secMap3 : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun j ↦
    match j with
    | 0 => ContinuousLinearMap.proj 0
    | 1 => ContinuousLinearMap.proj 1
    | 2 => 0

/-- Section `σ₄(ξ, η) = (ξ, η, 0)` satisfying `π₄ ∘ σ₄ = id`. -/
noncomputable def secMap4 : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun j ↦
    match j with
    | 0 => ContinuousLinearMap.proj 0
    | 1 => ContinuousLinearMap.proj 1
    | 2 => 0

/-- Section `σ₅(ξ, η) = (ξ, η, 0)` satisfying `π₅ ∘ σ₅ = id`. -/
noncomputable def secMap5 : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun j ↦
    match j with
    | 0 => ContinuousLinearMap.proj 0
    | 1 => ContinuousLinearMap.proj 1
    | 2 => 0

section SimMapSimp

variable (p : Fin 3 → ℝ) (q : Fin 2 → ℝ)

@[simp] theorem simMap1_apply : simMap1 p = ![p 1, p 2] := by
  ext i; fin_cases i <;> simp [simMap1]
@[simp] theorem simMap2_apply : simMap2 p = ![p 0, p 2] := by
  ext i; fin_cases i <;> simp [simMap2]
@[simp] theorem simMap3_apply : simMap3 p = ![p 0, p 1] := by
  ext i; fin_cases i <;> simp [simMap3]
@[simp] theorem simMap4_apply : simMap4 p = ![p 0 - p 2, p 1] := by
  ext i; fin_cases i <;> simp [simMap4]
@[simp] theorem simMap5_apply : simMap5 p = ![p 0, p 1 - p 2] := by
  ext i; fin_cases i <;> simp [simMap5]

@[simp] theorem secMap1_apply : secMap1 q = ![0, q 0, q 1] := by
  ext j; fin_cases j <;> simp [secMap1]
@[simp] theorem secMap2_apply : secMap2 q = ![q 0, 0, q 1] := by
  ext j; fin_cases j <;> simp [secMap2]
@[simp] theorem secMap3_apply : secMap3 q = ![q 0, q 1, 0] := by
  ext j; fin_cases j <;> simp [secMap3]
@[simp] theorem secMap4_apply : secMap4 q = ![q 0, q 1, 0] := by
  ext j; fin_cases j <;> simp [secMap4]
@[simp] theorem secMap5_apply : secMap5 q = ![q 0, q 1, 0] := by
  ext j; fin_cases j <;> simp [secMap5]

theorem simMap1_secMap1 : simMap1 (secMap1 q) = q := by
  ext i; fin_cases i <;> simp
theorem simMap2_secMap2 : simMap2 (secMap2 q) = q := by
  ext i; fin_cases i <;> simp
theorem simMap3_secMap3 : simMap3 (secMap3 q) = q := by
  ext i; fin_cases i <;> simp
theorem simMap4_secMap4 : simMap4 (secMap4 q) = q := by
  ext i; fin_cases i <;> simp
theorem simMap5_secMap5 : simMap5 (secMap5 q) = q := by
  ext i; fin_cases i <;> simp

end SimMapSimp

/-- Table 3 generator `H₁ = X₁ = ∂_x`. -/
def genH1 : PdePointVectorField 3 2 := genX1

/-- Table 3 generator `H₂ = X₂ = ∂_y`. -/
def genH2 : PdePointVectorField 3 2 := genX2

/-- Table 3 generator `H₃ = X₃ = ∂_t`. -/
def genH3 : PdePointVectorField 3 2 := genX3

/-- Table 3 generator `H₄ = X₁ + X₃ = ∂_x + ∂_t`. -/
def genH4 : PdePointVectorField 3 2 := genX1 + genX3

/-- Table 3 generator `H₅ = X₂ + X₃ = ∂_y + ∂_t`. -/
def genH5 : PdePointVectorField 3 2 := genX2 + genX3

section GenHSimp

variable (p : Fin 3 → ℝ) (uf : Fin 2 → ℝ)

@[simp] theorem genH1_xi : genH1.xi p uf = ![1, 0, 0] := by
  ext i; fin_cases i <;> simp [genH1]
@[simp] theorem genH1_phi : genH1.phi p uf = 0 := rfl
@[simp] theorem genH2_xi : genH2.xi p uf = ![0, 1, 0] := by
  ext i; fin_cases i <;> simp [genH2]
@[simp] theorem genH2_phi : genH2.phi p uf = 0 := rfl
@[simp] theorem genH3_xi : genH3.xi p uf = ![0, 0, 1] := by
  ext i; fin_cases i <;> simp [genH3]
@[simp] theorem genH3_phi : genH3.phi p uf = 0 := rfl
@[simp] theorem genH4_xi : genH4.xi p uf = ![1, 0, 1] := by
  ext i; fin_cases i <;> simp [genH4]
@[simp] theorem genH4_phi : genH4.phi p uf = 0 := by simp [genH4]
@[simp] theorem genH5_xi : genH5.xi p uf = ![0, 1, 1] := by
  ext i; fin_cases i <;> simp [genH5]
@[simp] theorem genH5_phi : genH5.phi p uf = 0 := by simp [genH5]

end GenHSimp

private lemma isInvariant_const_flow_iff {V : PdePointVectorField 3 2} {v : Fin 3 → ℝ}
    {π : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ)} {σ : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ)}
    (hVxi : ∀ p uf, V.xi p uf = v) (hVphi : ∀ p uf, V.phi p uf = 0)
    (hπv : π v = 0) (hker : ∀ p : Fin 3 → ℝ, ∃ s : ℝ, p + s • v = σ (π p))
    {u : (Fin 3 → ℝ) → ℝ} (hu : Differentiable ℝ u) :
    (∀ p, V.actionBase (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ u z.1) p 0 = 0) ↔
      ∃ h : (Fin 2 → ℝ) → ℝ, Differentiable ℝ h ∧ u = h ∘ π := by
  constructor
  · intro hinv
    refine ⟨u ∘ σ, hu.comp σ.differentiable, funext fun p ↦ ?_⟩
    obtain ⟨s₀, hs₀⟩ := hker p
    have hline : Differentiable ℝ (fun s : ℝ ↦ u (p + s • v)) :=
      hu.comp ((differentiable_const p).add (differentiable_id.smul_const v))
    have hderiv : ∀ s : ℝ, deriv (fun t : ℝ ↦ u (p + t • v)) s = 0 := fun s ↦ by
      let γ : ℝ → (Fin 3 → ℝ) × (Fin 2 → ℝ) := fun t ↦ (p + t • v, 0)
      have hγ : HasDerivAt γ (v, (0 : Fin 2 → ℝ)) s := by
        have hv : HasDerivAt (fun t : ℝ ↦ p + t • v) v s := by
          simpa using ((hasDerivAt_id s).smul_const v).const_add p
        exact hv.prodMk (hasDerivAt_const s (0 : Fin 2 → ℝ))
      have huprod : HasFDerivAt (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ u z.1)
          (fderiv ℝ (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ u z.1) (γ s)) (γ s) :=
        ((hu (γ s).1).hasFDerivAt.comp (γ s) hasFDerivAt_fst).differentiableAt.hasFDerivAt
      have hd : deriv (fun t : ℝ ↦ u (p + t • v)) s =
          (fderiv ℝ (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ u z.1) (γ s)) (v, (0 : Fin 2 → ℝ)) :=
        (huprod.comp_hasDerivAt s hγ).deriv
      have hact := hinv (p + s • v)
      rw [PdePointVectorField.actionBase_def, hVxi, hVphi] at hact
      exact hd.trans hact
    have hconst := is_const_of_deriv_eq_zero hline hderiv 0 s₀
    simpa [hs₀] using hconst
  · rintro ⟨h, hh, rfl⟩ p
    have hcomp : (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (h ∘ π) z.1) =
        h ∘ ⇑(π.comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))) := rfl
    have hlin : HasFDerivAt
        (⇑(π.comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))))
        (π.comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))) (p, 0) :=
      (π.comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))).hasFDerivAt
    have hd := (hh (π p)).hasFDerivAt.comp (p, (0 : Fin 2 → ℝ)) hlin
    rw [PdePointVectorField.actionBase_def, hVxi, hVphi, hcomp, hd.fderiv]
    simp [hπv]

private lemma simMap1_ker_vec (p : Fin 3 → ℝ) :
    p + (-p 0) • (![1, 0, 0] : Fin 3 → ℝ) = secMap1 (simMap1 p) := by
  ext i; fin_cases i <;> simp

private lemma simMap2_ker_vec (p : Fin 3 → ℝ) :
    p + (-p 1) • (![0, 1, 0] : Fin 3 → ℝ) = secMap2 (simMap2 p) := by
  ext i; fin_cases i <;> simp

private lemma simMap3_ker_vec (p : Fin 3 → ℝ) :
    p + (-p 2) • (![0, 0, 1] : Fin 3 → ℝ) = secMap3 (simMap3 p) := by
  ext i; fin_cases i <;> simp

private lemma simMap4_ker_vec (p : Fin 3 → ℝ) :
    p + (-p 2) • (![1, 0, 1] : Fin 3 → ℝ) = secMap4 (simMap4 p) := by
  ext i; fin_cases i <;> simp [sub_eq_add_neg]

private lemma simMap5_ker_vec (p : Fin 3 → ℝ) :
    p + (-p 2) • (![0, 1, 1] : Fin 3 → ℝ) = secMap5 (simMap5 p) := by
  ext i; fin_cases i <;> simp [sub_eq_add_neg]

/-- Characterization of `H₁ = ∂_x`-invariant differentiable functions: `H₁(u) = 0` everywhere iff
`u(x, y, t) = h(y, t)` for a differentiable `h : (Fin 2 → ℝ) → ℝ`. -/
theorem isInvariantH1_iff {u : (Fin 3 → ℝ) → ℝ} (hu : Differentiable ℝ u) :
    (∀ p, genH1.actionBase (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ u z.1) p 0 = 0) ↔
      ∃ h : (Fin 2 → ℝ) → ℝ, Differentiable ℝ h ∧ u = h ∘ simMap1 :=
  isInvariant_const_flow_iff genH1_xi genH1_phi
    (by ext i; fin_cases i <;> simp) (fun p ↦ ⟨-p 0, simMap1_ker_vec p⟩) hu

/-- Characterization of `H₂ = ∂_y`-invariant differentiable functions: `H₂(u) = 0` everywhere iff
`u(x, y, t) = h(x, t)` for a differentiable `h : (Fin 2 → ℝ) → ℝ`. -/
theorem isInvariantH2_iff {u : (Fin 3 → ℝ) → ℝ} (hu : Differentiable ℝ u) :
    (∀ p, genH2.actionBase (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ u z.1) p 0 = 0) ↔
      ∃ h : (Fin 2 → ℝ) → ℝ, Differentiable ℝ h ∧ u = h ∘ simMap2 :=
  isInvariant_const_flow_iff genH2_xi genH2_phi
    (by ext i; fin_cases i <;> simp) (fun p ↦ ⟨-p 1, simMap2_ker_vec p⟩) hu

/-- Characterization of `H₃ = ∂_t`-invariant differentiable functions: `H₃(u) = 0` everywhere iff
`u(x, y, t) = h(x, y)` for a differentiable `h : (Fin 2 → ℝ) → ℝ`. -/
theorem isInvariantH3_iff {u : (Fin 3 → ℝ) → ℝ} (hu : Differentiable ℝ u) :
    (∀ p, genH3.actionBase (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ u z.1) p 0 = 0) ↔
      ∃ h : (Fin 2 → ℝ) → ℝ, Differentiable ℝ h ∧ u = h ∘ simMap3 :=
  isInvariant_const_flow_iff genH3_xi genH3_phi
    (by ext i; fin_cases i <;> simp) (fun p ↦ ⟨-p 2, simMap3_ker_vec p⟩) hu

/-- Characterization of `H₄ = ∂_x + ∂_t`-invariant differentiable functions: `H₄(u) = 0`
everywhere iff `u(x, y, t) = h(x - t, y)` for a differentiable `h : (Fin 2 → ℝ) → ℝ`. -/
theorem isInvariantH4_iff {u : (Fin 3 → ℝ) → ℝ} (hu : Differentiable ℝ u) :
    (∀ p, genH4.actionBase (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ u z.1) p 0 = 0) ↔
      ∃ h : (Fin 2 → ℝ) → ℝ, Differentiable ℝ h ∧ u = h ∘ simMap4 :=
  isInvariant_const_flow_iff genH4_xi genH4_phi
    (by ext i; fin_cases i <;> simp) (fun p ↦ ⟨-p 2, simMap4_ker_vec p⟩) hu

/-- Characterization of `H₅ = ∂_y + ∂_t`-invariant differentiable functions: `H₅(u) = 0`
everywhere iff `u(x, y, t) = h(x, y - t)` for a differentiable `h : (Fin 2 → ℝ) → ℝ`. -/
theorem isInvariantH5_iff {u : (Fin 3 → ℝ) → ℝ} (hu : Differentiable ℝ u) :
    (∀ p, genH5.actionBase (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ u z.1) p 0 = 0) ↔
      ∃ h : (Fin 2 → ℝ) → ℝ, Differentiable ℝ h ∧ u = h ∘ simMap5 :=
  isInvariant_const_flow_iff genH5_xi genH5_phi
    (by ext i; fin_cases i <;> simp) (fun p ↦ ⟨-p 2, simMap5_ker_vec p⟩) hu

/-- Regularity transfer for `H₁`: if `u` is `C^k` and `H₁(u) = 0`, then `u = h ∘ simMap1` for a
`C^k` function `h = u ∘ secMap1`. -/
theorem contDiff_invariantH1 {k : ℕ∞ω} {u : (Fin 3 → ℝ) → ℝ} (hu : ContDiff ℝ k u) (hk : k ≠ 0)
    (hinv : ∀ p, genH1.actionBase (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ u z.1) p 0 = 0) :
    ContDiff ℝ k (u ∘ secMap1) ∧ u = (u ∘ secMap1) ∘ simMap1 := by
  obtain ⟨h, _, rfl⟩ := (isInvariantH1_iff (hu.differentiable hk)).mp hinv
  have hcomp : (h ∘ simMap1) ∘ secMap1 = h := funext fun q ↦ by
    rw [Function.comp_apply, Function.comp_apply, simMap1_secMap1]
  exact ⟨hu.comp secMap1.contDiff, funext fun p ↦ by
    rw [Function.comp_apply, Function.comp_apply, hcomp]⟩

/-- Regularity transfer for `H₂`: if `u` is `C^k` and `H₂(u) = 0`, then `u = h ∘ simMap2` for a
`C^k` function `h = u ∘ secMap2`. -/
theorem contDiff_invariantH2 {k : ℕ∞ω} {u : (Fin 3 → ℝ) → ℝ} (hu : ContDiff ℝ k u) (hk : k ≠ 0)
    (hinv : ∀ p, genH2.actionBase (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ u z.1) p 0 = 0) :
    ContDiff ℝ k (u ∘ secMap2) ∧ u = (u ∘ secMap2) ∘ simMap2 := by
  obtain ⟨h, _, rfl⟩ := (isInvariantH2_iff (hu.differentiable hk)).mp hinv
  have hcomp : (h ∘ simMap2) ∘ secMap2 = h := funext fun q ↦ by
    rw [Function.comp_apply, Function.comp_apply, simMap2_secMap2]
  exact ⟨hu.comp secMap2.contDiff, funext fun p ↦ by
    rw [Function.comp_apply, Function.comp_apply, hcomp]⟩

/-- Regularity transfer for `H₃`: if `u` is `C^k` and `H₃(u) = 0`, then `u = h ∘ simMap3` for a
`C^k` function `h = u ∘ secMap3`. -/
theorem contDiff_invariantH3 {k : ℕ∞ω} {u : (Fin 3 → ℝ) → ℝ} (hu : ContDiff ℝ k u) (hk : k ≠ 0)
    (hinv : ∀ p, genH3.actionBase (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ u z.1) p 0 = 0) :
    ContDiff ℝ k (u ∘ secMap3) ∧ u = (u ∘ secMap3) ∘ simMap3 := by
  obtain ⟨h, _, rfl⟩ := (isInvariantH3_iff (hu.differentiable hk)).mp hinv
  have hcomp : (h ∘ simMap3) ∘ secMap3 = h := funext fun q ↦ by
    rw [Function.comp_apply, Function.comp_apply, simMap3_secMap3]
  exact ⟨hu.comp secMap3.contDiff, funext fun p ↦ by
    rw [Function.comp_apply, Function.comp_apply, hcomp]⟩

/-- Regularity transfer for `H₄`: if `u` is `C^k` and `H₄(u) = 0`, then `u = h ∘ simMap4` for a
`C^k` function `h = u ∘ secMap4`. -/
theorem contDiff_invariantH4 {k : ℕ∞ω} {u : (Fin 3 → ℝ) → ℝ} (hu : ContDiff ℝ k u) (hk : k ≠ 0)
    (hinv : ∀ p, genH4.actionBase (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ u z.1) p 0 = 0) :
    ContDiff ℝ k (u ∘ secMap4) ∧ u = (u ∘ secMap4) ∘ simMap4 := by
  obtain ⟨h, _, rfl⟩ := (isInvariantH4_iff (hu.differentiable hk)).mp hinv
  have hcomp : (h ∘ simMap4) ∘ secMap4 = h := funext fun q ↦ by
    rw [Function.comp_apply, Function.comp_apply, simMap4_secMap4]
  exact ⟨hu.comp secMap4.contDiff, funext fun p ↦ by
    rw [Function.comp_apply, Function.comp_apply, hcomp]⟩

/-- Regularity transfer for `H₅`: if `u` is `C^k` and `H₅(u) = 0`, then `u = h ∘ simMap5` for a
`C^k` function `h = u ∘ secMap5`. -/
theorem contDiff_invariantH5 {k : ℕ∞ω} {u : (Fin 3 → ℝ) → ℝ} (hu : ContDiff ℝ k u) (hk : k ≠ 0)
    (hinv : ∀ p, genH5.actionBase (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ u z.1) p 0 = 0) :
    ContDiff ℝ k (u ∘ secMap5) ∧ u = (u ∘ secMap5) ∘ simMap5 := by
  obtain ⟨h, _, rfl⟩ := (isInvariantH5_iff (hu.differentiable hk)).mp hinv
  have hcomp : (h ∘ simMap5) ∘ secMap5 = h := funext fun q ↦ by
    rw [Function.comp_apply, Function.comp_apply, simMap5_secMap5]
  exact ⟨hu.comp secMap5.contDiff, funext fun p ↦ by
    rw [Function.comp_apply, Function.comp_apply, hcomp]⟩

end InvariantVariables

/-! ### 2. Exact reduced PDEs and rotational equivalence -/

section ExactReductions

/-- 2D multi-index `(2, 0)` corresponding to `∂_{ξξ}`. -/
def rXX : MultiIndex 2 := ![2, 0]

/-- 2D multi-index `(0, 2)` corresponding to `∂_{ηη}`. -/
def rYY : MultiIndex 2 := ![0, 2]

/-- 2D multi-index `(3, 0)` corresponding to `∂_{ξξξ}`. -/
def rXXX : MultiIndex 2 := ![3, 0]

/-- 2D multi-index `(2, 1)` corresponding to `∂_{ξξη}`. -/
def rXXY : MultiIndex 2 := ![2, 1]

/-- 2D multi-index `(1, 2)` corresponding to `∂_{ξηη}`. -/
def rXYY : MultiIndex 2 := ![1, 2]

/-- 2D multi-index `(0, 3)` corresponding to `∂_{ηηη}`. -/
def rYYY : MultiIndex 2 := ![0, 3]

@[simp] theorem rXX_zero : rXX 0 = 2 := rfl
@[simp] theorem rXX_one : rXX 1 = 0 := rfl
@[simp] theorem rYY_zero : rYY 0 = 0 := rfl
@[simp] theorem rYY_one : rYY 1 = 2 := rfl
@[simp] theorem rXXX_zero : rXXX 0 = 3 := rfl
@[simp] theorem rXXX_one : rXXX 1 = 0 := rfl
@[simp] theorem rXXY_zero : rXXY 0 = 2 := rfl
@[simp] theorem rXXY_one : rXXY 1 = 1 := rfl
@[simp] theorem rXYY_zero : rXYY 0 = 1 := rfl
@[simp] theorem rXYY_one : rXYY 1 = 2 := rfl
@[simp] theorem rYYY_zero : rYYY 0 = 0 := rfl
@[simp] theorem rYYY_one : rYYY 1 = 3 := rfl

@[simp] theorem multiIndexToList_rXX : multiIndexToList rXX = [0, 0] := by
  rw [multiIndexToList_def]; simp [List.finRange_succ, rXX]
@[simp] theorem multiIndexToList_rYY : multiIndexToList rYY = [1, 1] := by
  rw [multiIndexToList_def]; simp [List.finRange_succ, rYY]
@[simp] theorem multiIndexToList_rXXX : multiIndexToList rXXX = [0, 0, 0] := by
  rw [multiIndexToList_def]; simp [List.finRange_succ, rXXX]
@[simp] theorem multiIndexToList_rXXY : multiIndexToList rXXY = [0, 0, 1] := by
  rw [multiIndexToList_def]; simp [List.finRange_succ, rXXY]
@[simp] theorem multiIndexToList_rXYY : multiIndexToList rXYY = [0, 1, 1] := by
  rw [multiIndexToList_def]; simp [List.finRange_succ, rXYY]
@[simp] theorem multiIndexToList_rYYY : multiIndexToList rYYY = [1, 1, 1] := by
  rw [multiIndexToList_def]; simp [List.finRange_succ, rYYY]

/-- Exact reduced PDE residual for Row 1 (`H₁ = ∂_x`, `ξ = y, η = t`):
`h_{ηη} - a h_{ξξη} - b h_{ξξ} - g`. -/
noncomputable def reducedResidual1 (a b : ℝ) (h g : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) : ℝ :=
  MultiIndex.iteratedCoordDeriv ℝ rYY h q -
    a * MultiIndex.iteratedCoordDeriv ℝ rXXY h q -
    b * MultiIndex.iteratedCoordDeriv ℝ rXX h q -
    g q

/-- Exact reduced PDE residual for Row 2 (`H₂ = ∂_y`, `ξ = x, η = t`):
`h_{ηη} - a h_{ξξη} - b h_{ξξ} - g`. -/
noncomputable def reducedResidual2 (a b : ℝ) (h g : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) : ℝ :=
  MultiIndex.iteratedCoordDeriv ℝ rYY h q -
    a * MultiIndex.iteratedCoordDeriv ℝ rXXY h q -
    b * MultiIndex.iteratedCoordDeriv ℝ rXX h q -
    g q

/-- Exact reduced PDE residual for Row 3 (`H₃ = ∂_t`, `ξ = x, η = y`):
`-b (h_{ξξ} + h_{ηη}) - g`. -/
noncomputable def reducedResidual3 (_a b : ℝ) (h g : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) : ℝ :=
  -b * (MultiIndex.iteratedCoordDeriv ℝ rXX h q + MultiIndex.iteratedCoordDeriv ℝ rYY h q) - g q

/-- Exact reduced PDE residual for Row 4 (`H₄ = ∂_x + ∂_t`, `ξ = x - t, η = y`):
`(1 - b) h_{ξξ} + a h_{ξξξ} + a h_{ξηη} - b h_{ηη} - g`. -/
noncomputable def reducedResidual4 (a b : ℝ) (h g : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) : ℝ :=
  (1 - b) * MultiIndex.iteratedCoordDeriv ℝ rXX h q +
    a * MultiIndex.iteratedCoordDeriv ℝ rXXX h q +
    a * MultiIndex.iteratedCoordDeriv ℝ rXYY h q -
    b * MultiIndex.iteratedCoordDeriv ℝ rYY h q -
    g q

/-- Exact reduced PDE residual for Row 5 (`H₅ = ∂_y + ∂_t`, `ξ = x, η = y - t`):
`(1 - b) h_{ηη} + a h_{ξξη} + a h_{ηηη} - b h_{ξξ} - g`. -/
noncomputable def reducedResidual5 (a b : ℝ) (h g : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) : ℝ :=
  (1 - b) * MultiIndex.iteratedCoordDeriv ℝ rYY h q +
    a * MultiIndex.iteratedCoordDeriv ℝ rXXY h q +
    a * MultiIndex.iteratedCoordDeriv ℝ rYYY h q -
    b * MultiIndex.iteratedCoordDeriv ℝ rXX h q -
    g q

theorem reducedResidual1_def (a b : ℝ) (h g : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) :
    reducedResidual1 a b h g q =
      MultiIndex.iteratedCoordDeriv ℝ rYY h q -
        a * MultiIndex.iteratedCoordDeriv ℝ rXXY h q -
        b * MultiIndex.iteratedCoordDeriv ℝ rXX h q -
        g q := rfl

theorem reducedResidual2_def (a b : ℝ) (h g : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) :
    reducedResidual2 a b h g q =
      MultiIndex.iteratedCoordDeriv ℝ rYY h q -
        a * MultiIndex.iteratedCoordDeriv ℝ rXXY h q -
        b * MultiIndex.iteratedCoordDeriv ℝ rXX h q -
        g q := rfl

theorem reducedResidual3_def (a b : ℝ) (h g : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) :
    reducedResidual3 a b h g q =
      -b * (MultiIndex.iteratedCoordDeriv ℝ rXX h q + MultiIndex.iteratedCoordDeriv ℝ rYY h q) -
        g q := rfl

theorem reducedResidual4_def (a b : ℝ) (h g : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) :
    reducedResidual4 a b h g q =
      (1 - b) * MultiIndex.iteratedCoordDeriv ℝ rXX h q +
        a * MultiIndex.iteratedCoordDeriv ℝ rXXX h q +
        a * MultiIndex.iteratedCoordDeriv ℝ rXYY h q -
        b * MultiIndex.iteratedCoordDeriv ℝ rYY h q -
        g q := rfl

theorem reducedResidual5_def (a b : ℝ) (h g : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) :
    reducedResidual5 a b h g q =
      (1 - b) * MultiIndex.iteratedCoordDeriv ℝ rYY h q +
        a * MultiIndex.iteratedCoordDeriv ℝ rXXY h q +
        a * MultiIndex.iteratedCoordDeriv ℝ rYYY h q -
        b * MultiIndex.iteratedCoordDeriv ℝ rXX h q -
        g q := rfl

private lemma iteratedFDerivAlong_zero_mem {h : (Fin 2 → ℝ) → ℝ} (hh : ContDiff ℝ 3 h)
    {vs : List (Fin 2 → ℝ)} (h0 : (0 : Fin 2 → ℝ) ∈ vs) (hvs : vs.length ≤ 3)
    (q : Fin 2 → ℝ) :
    TauCeti.iteratedFDerivAlong ℝ vs h q = 0 := by
  have hp : ∃ ws : List (Fin 2 → ℝ), vs.Perm (0 :: ws) := by
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem h0
    exact ⟨l₁ ++ l₂, List.perm_middle⟩
  obtain ⟨ws, hperm⟩ := hp
  have hlen : (vs.length : ℕ∞ω) ≤ 3 := by exact_mod_cast hvs
  rw [hperm.iteratedFDerivAlong_eq hh hlen]
  have hdiff : DifferentiableAt ℝ (TauCeti.iteratedFDerivAlong ℝ ws h) q := by
    have hws : (ws.length : ℕ∞ω) < 3 := by
      have hlen_eq : ws.length + 1 = vs.length := by simpa using hperm.length_eq.symm
      exact_mod_cast (by omega : ws.length < 3)
    exact (hh.differentiable_iteratedFDerivAlong ws hws) q
  rw [TauCeti.iteratedFDerivAlong_cons_apply, map_zero]

private lemma iteratedFDerivAlong_neg_head {h : (Fin 2 → ℝ) → ℝ}
    (v : Fin 2 → ℝ) (vs : List (Fin 2 → ℝ)) (q : Fin 2 → ℝ) :
    TauCeti.iteratedFDerivAlong ℝ ((-v) :: vs) h q =
      -TauCeti.iteratedFDerivAlong ℝ (v :: vs) h q := by
  simp only [TauCeti.iteratedFDerivAlong_cons_apply, map_neg]

private lemma iteratedFDerivAlong_neg_three {h : (Fin 2 → ℝ) → ℝ} (hh : ContDiff ℝ 3 h)
    (u v w : Fin 2 → ℝ) (q : Fin 2 → ℝ) :
    TauCeti.iteratedFDerivAlong ℝ [u, v, -w] h q =
      -TauCeti.iteratedFDerivAlong ℝ [u, v, w] h q := by
  have hp1 : ([u, v, -w] : List (Fin 2 → ℝ)).Perm [-w, u, v] := by
    rw [List.perm_iff_count]; intro x; simp only [List.count_cons, List.count_nil]; omega
  have hp2 : ([u, v, w] : List (Fin 2 → ℝ)).Perm [w, u, v] := by
    rw [List.perm_iff_count]; intro x; simp only [List.count_cons, List.count_nil]; omega
  rw [hp1.iteratedFDerivAlong_eq hh (by norm_num),
    hp2.iteratedFDerivAlong_eq hh (by norm_num)]
  exact iteratedFDerivAlong_neg_head w [u, v] q

private lemma iteratedFDerivAlong_neg_two {h : (Fin 2 → ℝ) → ℝ} (hh : ContDiff ℝ 3 h)
    (v : Fin 2 → ℝ) (q : Fin 2 → ℝ) :
    TauCeti.iteratedFDerivAlong ℝ [-v, -v] h q =
      TauCeti.iteratedFDerivAlong ℝ [v, v] h q := by
  have h1 := iteratedFDerivAlong_neg_head (h := h) v [-v] q
  have hp : ([v, -v] : List (Fin 2 → ℝ)).Perm [-v, v] := List.Perm.swap _ _ _
  have h2 : TauCeti.iteratedFDerivAlong ℝ [v, -v] h q =
      TauCeti.iteratedFDerivAlong ℝ [-v, v] h q :=
    congrFun (hp.iteratedFDerivAlong_eq hh (by norm_num)) q
  rw [h1, h2, iteratedFDerivAlong_neg_head v [v] q, neg_neg]

private lemma viscoelasticResidual_comp_clm_eq (a b : ℝ)
    (π : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ)) {h : (Fin 2 → ℝ) → ℝ} (hh : ContDiff ℝ 3 h)
    (g : (Fin 2 → ℝ) → ℝ) (p : Fin 3 → ℝ) :
    viscoelasticResidual a b (h ∘ π) (g ∘ π) p =
      TauCeti.iteratedFDerivAlong ℝ [π (Pi.single 2 1), π (Pi.single 2 1)] h (π p) -
        a * (TauCeti.iteratedFDerivAlong ℝ [π (Pi.single 0 1), π (Pi.single 0 1), π (Pi.single 2 1)]
            h (π p) +
          TauCeti.iteratedFDerivAlong ℝ [π (Pi.single 1 1), π (Pi.single 1 1), π (Pi.single 2 1)]
            h (π p)) -
        b * (TauCeti.iteratedFDerivAlong ℝ [π (Pi.single 0 1), π (Pi.single 0 1)] h (π p) +
          TauCeti.iteratedFDerivAlong ℝ [π (Pi.single 1 1), π (Pi.single 1 1)] h (π p)) -
        g (π p) := by
  rw [viscoelasticResidual_def]
  simp only [iteratedCoordDeriv_eq_iteratedFDerivAlong, multiIndexToList_mTT, multiIndexToList_mXX,
    multiIndexToList_mYY, multiIndexToList_mXXT, multiIndexToList_mYYT, List.map_cons,
    List.map_nil]
  have hcomp : ∀ (vs : List (Fin 3 → ℝ)), (vs.length : ℕ∞ω) ≤ 3 →
      TauCeti.iteratedFDerivAlong ℝ vs (fun z ↦ (h ∘ π) z) p =
        TauCeti.iteratedFDerivAlong ℝ (vs.map π) h (π p) := fun vs hvs ↦
    TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt (fun _ ↦ π.hasFDerivAt) hh vs hvs p
  rw [hcomp [Pi.single 2 1, Pi.single 2 1] (by norm_num),
    hcomp [Pi.single 0 1, Pi.single 0 1, Pi.single 2 1] (by norm_num),
    hcomp [Pi.single 1 1, Pi.single 1 1, Pi.single 2 1] (by norm_num),
    hcomp [Pi.single 0 1, Pi.single 0 1] (by norm_num),
    hcomp [Pi.single 1 1, Pi.single 1 1] (by norm_num)]
  rfl

private lemma simMap1_single_zero : simMap1 (Pi.single 0 (1 : ℝ)) = 0 := by
  ext i; fin_cases i <;> simp
private lemma simMap1_single_one : simMap1 (Pi.single 1 (1 : ℝ)) = Pi.single 0 (1 : ℝ) := by
  ext i; fin_cases i <;> simp
private lemma simMap1_single_two : simMap1 (Pi.single 2 (1 : ℝ)) = Pi.single 1 (1 : ℝ) := by
  ext i; fin_cases i <;> simp

private lemma simMap2_single_zero : simMap2 (Pi.single 0 (1 : ℝ)) = Pi.single 0 (1 : ℝ) := by
  ext i; fin_cases i <;> simp
private lemma simMap2_single_one : simMap2 (Pi.single 1 (1 : ℝ)) = 0 := by
  ext i; fin_cases i <;> simp
private lemma simMap2_single_two : simMap2 (Pi.single 2 (1 : ℝ)) = Pi.single 1 (1 : ℝ) := by
  ext i; fin_cases i <;> simp

private lemma simMap3_single_zero : simMap3 (Pi.single 0 (1 : ℝ)) = Pi.single 0 (1 : ℝ) := by
  ext i; fin_cases i <;> simp
private lemma simMap3_single_one : simMap3 (Pi.single 1 (1 : ℝ)) = Pi.single 1 (1 : ℝ) := by
  ext i; fin_cases i <;> simp
private lemma simMap3_single_two : simMap3 (Pi.single 2 (1 : ℝ)) = 0 := by
  ext i; fin_cases i <;> simp

private lemma simMap4_single_zero : simMap4 (Pi.single 0 (1 : ℝ)) = Pi.single 0 (1 : ℝ) := by
  ext i; fin_cases i <;> simp
private lemma simMap4_single_one : simMap4 (Pi.single 1 (1 : ℝ)) = Pi.single 1 (1 : ℝ) := by
  ext i; fin_cases i <;> simp
private lemma simMap4_single_two : simMap4 (Pi.single 2 (1 : ℝ)) = -Pi.single 0 (1 : ℝ) := by
  ext i; fin_cases i <;> simp

private lemma simMap5_single_zero : simMap5 (Pi.single 0 (1 : ℝ)) = Pi.single 0 (1 : ℝ) := by
  ext i; fin_cases i <;> simp
private lemma simMap5_single_one : simMap5 (Pi.single 1 (1 : ℝ)) = Pi.single 1 (1 : ℝ) := by
  ext i; fin_cases i <;> simp
private lemma simMap5_single_two : simMap5 (Pi.single 2 (1 : ℝ)) = -Pi.single 1 (1 : ℝ) := by
  ext i; fin_cases i <;> simp

/-- Exact Row 1 (`H₁ = ∂_x`) PDE reduction: for any `C^3` function `h(y, t)` and `g(y, t)`,
`viscoelasticResidual a b (h ∘ π₁) (g ∘ π₁) p = reducedResidual1 a b h g (π₁ p)`. -/
theorem viscoelasticResidual_comp_simMap1 (a b : ℝ) {h : (Fin 2 → ℝ) → ℝ} (hh : ContDiff ℝ 3 h)
    (g : (Fin 2 → ℝ) → ℝ) (p : Fin 3 → ℝ) :
    viscoelasticResidual a b (h ∘ simMap1) (g ∘ simMap1) p =
      reducedResidual1 a b h g (simMap1 p) := by
  rw [viscoelasticResidual_comp_clm_eq a b simMap1 hh g p, reducedResidual1_def]
  simp only [simMap1_single_zero, simMap1_single_one, simMap1_single_two,
    iteratedCoordDeriv_eq_iteratedFDerivAlong, multiIndexToList_rXX, multiIndexToList_rYY,
    multiIndexToList_rXXY, List.map_cons, List.map_nil]
  rw [iteratedFDerivAlong_zero_mem hh (vs := [0, 0, Pi.single 1 1]) (by simp) (by norm_num),
    iteratedFDerivAlong_zero_mem hh (vs := [0, 0]) (by simp) (by norm_num)]
  ring

/-- Exact Row 2 (`H₂ = ∂_y`) PDE reduction: for any `C^3` function `h(x, t)` and `g(x, t)`,
`viscoelasticResidual a b (h ∘ π₂) (g ∘ π₂) p = reducedResidual2 a b h g (π₂ p)`. -/
theorem viscoelasticResidual_comp_simMap2 (a b : ℝ) {h : (Fin 2 → ℝ) → ℝ} (hh : ContDiff ℝ 3 h)
    (g : (Fin 2 → ℝ) → ℝ) (p : Fin 3 → ℝ) :
    viscoelasticResidual a b (h ∘ simMap2) (g ∘ simMap2) p =
      reducedResidual2 a b h g (simMap2 p) := by
  rw [viscoelasticResidual_comp_clm_eq a b simMap2 hh g p, reducedResidual2_def]
  simp only [simMap2_single_zero, simMap2_single_one, simMap2_single_two,
    iteratedCoordDeriv_eq_iteratedFDerivAlong, multiIndexToList_rXX, multiIndexToList_rYY,
    multiIndexToList_rXXY, List.map_cons, List.map_nil]
  rw [iteratedFDerivAlong_zero_mem hh (vs := [0, 0, Pi.single 1 1]) (by simp) (by norm_num),
    iteratedFDerivAlong_zero_mem hh (vs := [0, 0]) (by simp) (by norm_num)]
  ring

/-- Exact Row 3 (`H₃ = ∂_t`) PDE reduction: for any `C^3` function `h(x, y)` and `g(x, y)`,
`viscoelasticResidual a b (h ∘ π₃) (g ∘ π₃) p = reducedResidual3 a b h g (π₃ p)`. -/
theorem viscoelasticResidual_comp_simMap3 (a b : ℝ) {h : (Fin 2 → ℝ) → ℝ} (hh : ContDiff ℝ 3 h)
    (g : (Fin 2 → ℝ) → ℝ) (p : Fin 3 → ℝ) :
    viscoelasticResidual a b (h ∘ simMap3) (g ∘ simMap3) p =
      reducedResidual3 a b h g (simMap3 p) := by
  rw [viscoelasticResidual_comp_clm_eq a b simMap3 hh g p, reducedResidual3_def]
  simp only [simMap3_single_zero, simMap3_single_one, simMap3_single_two,
    iteratedCoordDeriv_eq_iteratedFDerivAlong, multiIndexToList_rXX, multiIndexToList_rYY,
    List.map_cons, List.map_nil]
  rw [iteratedFDerivAlong_zero_mem hh (vs := [0, 0]) (by simp) (by norm_num),
    iteratedFDerivAlong_zero_mem hh (vs := [Pi.single 0 1, Pi.single 0 1, 0]) (by simp)
      (by norm_num),
    iteratedFDerivAlong_zero_mem hh (vs := [Pi.single 1 1, Pi.single 1 1, 0]) (by simp)
      (by norm_num)]
  ring

/-- Exact Row 4 (`H₄ = ∂_x + ∂_t`) PDE reduction: for any `C^3` function `h(x - t, y)` and
`g(x - t, y)`, `viscoelasticResidual a b (h ∘ π₄) (g ∘ π₄) p = reducedResidual4 a b h g (π₄ p)`. -/
theorem viscoelasticResidual_comp_simMap4 (a b : ℝ) {h : (Fin 2 → ℝ) → ℝ} (hh : ContDiff ℝ 3 h)
    (g : (Fin 2 → ℝ) → ℝ) (p : Fin 3 → ℝ) :
    viscoelasticResidual a b (h ∘ simMap4) (g ∘ simMap4) p =
      reducedResidual4 a b h g (simMap4 p) := by
  rw [viscoelasticResidual_comp_clm_eq a b simMap4 hh g p, reducedResidual4_def]
  simp only [simMap4_single_zero, simMap4_single_one, simMap4_single_two,
    iteratedCoordDeriv_eq_iteratedFDerivAlong, multiIndexToList_rXX, multiIndexToList_rYY,
    multiIndexToList_rXXX, multiIndexToList_rXYY, List.map_cons, List.map_nil]
  rw [iteratedFDerivAlong_neg_two hh, iteratedFDerivAlong_neg_three hh,
    iteratedFDerivAlong_neg_three hh]
  have hp : ([Pi.single 1 (1 : ℝ), Pi.single 1 1, Pi.single 0 1] : List (Fin 2 → ℝ)).Perm
      [Pi.single 0 1, Pi.single 1 1, Pi.single 1 1] := by
    rw [List.perm_iff_count]
    intro x
    simp only [List.count_cons, List.count_nil]
    omega
  rw [hp.iteratedFDerivAlong_eq hh (by norm_num)]
  ring

/-- Exact Row 5 (`H₅ = ∂_y + ∂_t`) PDE reduction: for any `C^3` function `h(x, y - t)` and
`g(x, y - t)`, `viscoelasticResidual a b (h ∘ π₅) (g ∘ π₅) p = reducedResidual5 a b h g (π₅ p)`. -/
theorem viscoelasticResidual_comp_simMap5 (a b : ℝ) {h : (Fin 2 → ℝ) → ℝ} (hh : ContDiff ℝ 3 h)
    (g : (Fin 2 → ℝ) → ℝ) (p : Fin 3 → ℝ) :
    viscoelasticResidual a b (h ∘ simMap5) (g ∘ simMap5) p =
      reducedResidual5 a b h g (simMap5 p) := by
  rw [viscoelasticResidual_comp_clm_eq a b simMap5 hh g p, reducedResidual5_def]
  simp only [simMap5_single_zero, simMap5_single_one, simMap5_single_two,
    iteratedCoordDeriv_eq_iteratedFDerivAlong, multiIndexToList_rXX, multiIndexToList_rYY,
    multiIndexToList_rXXY, multiIndexToList_rYYY, List.map_cons, List.map_nil]
  rw [iteratedFDerivAlong_neg_two hh, iteratedFDerivAlong_neg_three hh,
    iteratedFDerivAlong_neg_three hh]
  ring

/-- Solution equivalence for Row 1 (`H₁ = ∂_x`): `(h ∘ π₁, g ∘ π₁)` solves the 2D viscoelastic PDE
if and only if `reducedResidual1 a b h g q = 0` for all `q : Fin 2 → ℝ`. -/
theorem isViscoelasticSolution_comp_simMap1_iff (a b : ℝ) {h : (Fin 2 → ℝ) → ℝ}
    (hh : ContDiff ℝ 3 h) (g : (Fin 2 → ℝ) → ℝ) :
    IsViscoelasticSolution a b (h ∘ simMap1) (g ∘ simMap1) ↔
      ∀ q, reducedResidual1 a b h g q = 0 := by
  simp_rw [isViscoelasticSolution_iff, viscoelasticResidual_comp_simMap1 a b hh g]
  exact ⟨fun H q ↦ simMap1_secMap1 q ▸ H (secMap1 q), fun H p ↦ H (simMap1 p)⟩

/-- Solution equivalence for Row 2 (`H₂ = ∂_y`): `(h ∘ π₂, g ∘ π₂)` solves the 2D viscoelastic PDE
if and only if `reducedResidual2 a b h g q = 0` for all `q : Fin 2 → ℝ`. -/
theorem isViscoelasticSolution_comp_simMap2_iff (a b : ℝ) {h : (Fin 2 → ℝ) → ℝ}
    (hh : ContDiff ℝ 3 h) (g : (Fin 2 → ℝ) → ℝ) :
    IsViscoelasticSolution a b (h ∘ simMap2) (g ∘ simMap2) ↔
      ∀ q, reducedResidual2 a b h g q = 0 := by
  simp_rw [isViscoelasticSolution_iff, viscoelasticResidual_comp_simMap2 a b hh g]
  exact ⟨fun H q ↦ simMap2_secMap2 q ▸ H (secMap2 q), fun H p ↦ H (simMap2 p)⟩

/-- Solution equivalence for Row 3 (`H₃ = ∂_t`): `(h ∘ π₃, g ∘ π₃)` solves the 2D viscoelastic PDE
if and only if `reducedResidual3 a b h g q = 0` for all `q : Fin 2 → ℝ`. -/
theorem isViscoelasticSolution_comp_simMap3_iff (a b : ℝ) {h : (Fin 2 → ℝ) → ℝ}
    (hh : ContDiff ℝ 3 h) (g : (Fin 2 → ℝ) → ℝ) :
    IsViscoelasticSolution a b (h ∘ simMap3) (g ∘ simMap3) ↔
      ∀ q, reducedResidual3 a b h g q = 0 := by
  simp_rw [isViscoelasticSolution_iff, viscoelasticResidual_comp_simMap3 a b hh g]
  exact ⟨fun H q ↦ simMap3_secMap3 q ▸ H (secMap3 q), fun H p ↦ H (simMap3 p)⟩

/-- Solution equivalence for Row 4 (`H₄ = ∂_x + ∂_t`): `(h ∘ π₄, g ∘ π₄)` solves the 2D
viscoelastic PDE if and only if `reducedResidual4 a b h g q = 0` for all `q : Fin 2 → ℝ`. -/
theorem isViscoelasticSolution_comp_simMap4_iff (a b : ℝ) {h : (Fin 2 → ℝ) → ℝ}
    (hh : ContDiff ℝ 3 h) (g : (Fin 2 → ℝ) → ℝ) :
    IsViscoelasticSolution a b (h ∘ simMap4) (g ∘ simMap4) ↔
      ∀ q, reducedResidual4 a b h g q = 0 := by
  simp_rw [isViscoelasticSolution_iff, viscoelasticResidual_comp_simMap4 a b hh g]
  exact ⟨fun H q ↦ simMap4_secMap4 q ▸ H (secMap4 q), fun H p ↦ H (simMap4 p)⟩

/-- Solution equivalence for Row 5 (`H₅ = ∂_y + ∂_t`): `(h ∘ π₅, g ∘ π₅)` solves the 2D
viscoelastic PDE if and only if `reducedResidual5 a b h g q = 0` for all `q : Fin 2 → ℝ`. -/
theorem isViscoelasticSolution_comp_simMap5_iff (a b : ℝ) {h : (Fin 2 → ℝ) → ℝ}
    (hh : ContDiff ℝ 3 h) (g : (Fin 2 → ℝ) → ℝ) :
    IsViscoelasticSolution a b (h ∘ simMap5) (g ∘ simMap5) ↔
      ∀ q, reducedResidual5 a b h g q = 0 := by
  simp_rw [isViscoelasticSolution_iff, viscoelasticResidual_comp_simMap5 a b hh g]
  exact ⟨fun H q ↦ simMap5_secMap5 q ▸ H (secMap5 q), fun H p ↦ H (simMap5 p)⟩

/-- Rotational equivalence between `π₁` and `π₂` via the `π / 2` flow of `X₄` from
`Foundations.lean`: `π₁(Φ_{π/2}(x, y, t)) = (-x, t)`. -/
theorem simMap1_comp_flowX4_pi_div_two (p : Fin 3 → ℝ) :
    simMap1 (flowX4 (Real.pi / 2) p) = ![-p 0, p 2] := by
  ext i; fin_cases i <;> simp [flowX4_def, Real.sin_pi_div_two, Real.cos_pi_div_two]

/-- Rotational equivalence between `π₄` and `π₅` via the `π / 2` flow of `X₄` from
`Foundations.lean`: `π₄(Φ_{π/2}(x, y, t)) = (y - t, -x)` (matching `π₅(x, y, t) = (x, y - t)` up to
sign-flip and variable swap). -/
theorem simMap4_comp_flowX4_pi_div_two (p : Fin 3 → ℝ) :
    simMap4 (flowX4 (Real.pi / 2) p) = ![p 1 - p 2, -p 0] := by
  ext i; fin_cases i <;> simp [flowX4_def, Real.sin_pi_div_two, Real.cos_pi_div_two]

/-- Rotational pullback of a `π₁`-invariant solution `(h ∘ π₁, g ∘ π₁)` along `Φ_{π/2}` is a
`π₂`-invariant solution `(q ↦ h (-q 0, q 1)) ∘ π₂`. -/
theorem isViscoelasticSolution_rot_pi_div_two_simMap1 (a b : ℝ) {h : (Fin 2 → ℝ) → ℝ}
    (hh : ContDiff ℝ 3 h) (g : (Fin 2 → ℝ) → ℝ)
    (hred : ∀ q, reducedResidual1 a b h g q = 0) :
    IsViscoelasticSolution a b
      ((fun q : Fin 2 → ℝ ↦ h ![-q 0, q 1]) ∘ simMap2)
      ((fun q : Fin 2 → ℝ ↦ g ![-q 0, q 1]) ∘ simMap2) := by
  have hsol1 : IsViscoelasticSolution a b (h ∘ simMap1) (g ∘ simMap1) :=
    (isViscoelasticSolution_comp_simMap1_iff a b hh g).mpr hred
  have hrot := isViscoelasticSolution_comp_flowX4 a b (Real.pi / 2)
    (hh.comp simMap1.contDiff) hsol1
  have hu_eq : (h ∘ simMap1) ∘ flowX4 (Real.pi / 2) =
      (fun q : Fin 2 → ℝ ↦ h ![-q 0, q 1]) ∘ simMap2 := by
    ext p; dsimp only [Function.comp_apply]
    rw [simMap1_comp_flowX4_pi_div_two]; simp
  have hf_eq : (g ∘ simMap1) ∘ flowX4 (Real.pi / 2) =
      (fun q : Fin 2 → ℝ ↦ g ![-q 0, q 1]) ∘ simMap2 := by
    ext p; dsimp only [Function.comp_apply]
    rw [simMap1_comp_flowX4_pi_div_two]; simp
  rwa [hu_eq, hf_eq] at hrot

end ExactReductions

/-! ### 3. Printed Table 4 / Section 4 residuals and exact counterexamples -/

section PrintedErrata

/-- Printed Row 1 of Table 4:
`h_{ηη} - a h_{ξξη} - a h_{ηηη} - b h_{ξξ} - b h_{ηη} - g`. -/
noncomputable def printedReducedResidual1 (a b : ℝ) (h g : (Fin 2 → ℝ) → ℝ)
    (q : Fin 2 → ℝ) : ℝ :=
  MultiIndex.iteratedCoordDeriv ℝ rYY h q -
    a * MultiIndex.iteratedCoordDeriv ℝ rXXY h q -
    a * MultiIndex.iteratedCoordDeriv ℝ rYYY h q -
    b * MultiIndex.iteratedCoordDeriv ℝ rXX h q -
    b * MultiIndex.iteratedCoordDeriv ℝ rYY h q -
    g q

/-- Printed Row 2 of Table 4:
`h_{ηη} - a h_{ξξη} - a h_{ηηη} - b h_{ξξ} - b h_{ηη} - g`. -/
noncomputable def printedReducedResidual2 (a b : ℝ) (h g : (Fin 2 → ℝ) → ℝ)
    (q : Fin 2 → ℝ) : ℝ :=
  MultiIndex.iteratedCoordDeriv ℝ rYY h q -
    a * MultiIndex.iteratedCoordDeriv ℝ rXXY h q -
    a * MultiIndex.iteratedCoordDeriv ℝ rYYY h q -
    b * MultiIndex.iteratedCoordDeriv ℝ rXX h q -
    b * MultiIndex.iteratedCoordDeriv ℝ rYY h q -
    g q

/-- Printed Row 3 of Table 4:
`h_{ηη} - a h_{ξξη} - a h_{ηηη} - b h_{ξξ} - b h_{ηη} - g`. -/
noncomputable def printedReducedResidual3 (a b : ℝ) (h g : (Fin 2 → ℝ) → ℝ)
    (q : Fin 2 → ℝ) : ℝ :=
  MultiIndex.iteratedCoordDeriv ℝ rYY h q -
    a * MultiIndex.iteratedCoordDeriv ℝ rXXY h q -
    a * MultiIndex.iteratedCoordDeriv ℝ rYYY h q -
    b * MultiIndex.iteratedCoordDeriv ℝ rXX h q -
    b * MultiIndex.iteratedCoordDeriv ℝ rYY h q -
    g q

/-- Printed Row 4 of Table 4:
`h_{ξξ} + a h_{ξξη} + a h_{ηηξ} + a h_{ξξξ} - b h_{ξξ} - b h_{ηη} - b h_{ξξ} - g`. -/
noncomputable def printedReducedResidual4 (a b : ℝ) (h g : (Fin 2 → ℝ) → ℝ)
    (q : Fin 2 → ℝ) : ℝ :=
  MultiIndex.iteratedCoordDeriv ℝ rXX h q +
    a * MultiIndex.iteratedCoordDeriv ℝ rXXY h q +
    a * MultiIndex.iteratedCoordDeriv ℝ rXYY h q +
    a * MultiIndex.iteratedCoordDeriv ℝ rXXX h q -
    b * MultiIndex.iteratedCoordDeriv ℝ rXX h q -
    b * MultiIndex.iteratedCoordDeriv ℝ rYY h q -
    b * MultiIndex.iteratedCoordDeriv ℝ rXX h q -
    g q

/-- Printed Row 5 of Table 4 and Eq. `\eqref{redu}`:
`h_{ηη} + a h_{ξξη} + a h_{ηηη} + a h_{ηηη} - b h_{ξξ} - b h_{ξξ} - b h_{ηη} - b h_{ηη} - g`. -/
noncomputable def printedReducedResidual5 (a b : ℝ) (h g : (Fin 2 → ℝ) → ℝ)
    (q : Fin 2 → ℝ) : ℝ :=
  MultiIndex.iteratedCoordDeriv ℝ rYY h q +
    a * MultiIndex.iteratedCoordDeriv ℝ rXXY h q +
    a * MultiIndex.iteratedCoordDeriv ℝ rYYY h q +
    a * MultiIndex.iteratedCoordDeriv ℝ rYYY h q -
    b * MultiIndex.iteratedCoordDeriv ℝ rXX h q -
    b * MultiIndex.iteratedCoordDeriv ℝ rXX h q -
    b * MultiIndex.iteratedCoordDeriv ℝ rYY h q -
    b * MultiIndex.iteratedCoordDeriv ℝ rYY h q -
    g q

private lemma iter_deriv_const_one (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun _ : ℝ ↦ (1 : ℝ)) x = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp
  | succ k => simp [iteratedDeriv_succ']

private lemma iter_deriv_pow_two (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ s ^ 2) x =
      if k = 0 then x ^ 2 else if k = 1 then 2 * x else if k = 2 then 2 else 0 := by
  have hp : (fun s : ℝ ↦ s ^ 2) = (· ^ 2) := rfl
  rw [hp, iteratedDeriv_pow 2 k]
  rcases k with _ | _ | _ | k
  · simp
  · simp
  · simp
  · simp

private lemma iter_deriv_pow_three (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ s ^ 3) x =
      if k = 0 then x ^ 3 else if k = 1 then 3 * x ^ 2 else if k = 2 then 6 * x
      else if k = 3 then 6 else 0 := by
  have hp : (fun s : ℝ ↦ s ^ 3) = (· ^ 3) := rfl
  rw [hp, iteratedDeriv_pow 3 k]
  rcases k with _ | _ | _ | _ | k
  · simp
  · simp
  · norm_num
  · norm_num
  · simp

private lemma iter_deriv_id (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ s) x = if k = 0 then x else if k = 1 then 1 else 0 := by
  rcases k with _ | _ | k
  · simp
  · simp [iteratedDeriv_one]
  · simp [iteratedDeriv_succ']

private lemma iter_xi_sq_all (α : MultiIndex 2) (q : Fin 2 → ℝ) :
    MultiIndex.iteratedCoordDeriv ℝ α (fun z : Fin 2 → ℝ ↦ (z 0) ^ 2) q =
      if α 1 = 0 then
        if α 0 = 0 then (q 0) ^ 2
        else if α 0 = 1 then 2 * q 0
        else if α 0 = 2 then 2
        else 0
      else 0 := by
  let g : Fin 2 → ℝ → ℝ := fun i s ↦ match i with | 0 => s ^ 2 | 1 => 1
  have hg : ∀ i, ContDiff ℝ ∞ (g i) := fun i ↦ by
    fin_cases i
    · exact contDiff_id.pow 2
    · exact contDiff_const
  have hfun : (fun z : Fin 2 → ℝ ↦ (z 0) ^ 2) = fun z ↦ ∏ i : Fin 2, g i (z i) := by
    ext z; simp [Fin.prod_univ_two, g]
  rw [hfun, MultiIndex.iteratedCoordDeriv_prod hg α]
  simp only [Fin.prod_univ_two, g, iter_deriv_pow_two, iter_deriv_const_one]
  split_ifs <;> simp

private lemma iter_eta_sq_all (α : MultiIndex 2) (q : Fin 2 → ℝ) :
    MultiIndex.iteratedCoordDeriv ℝ α (fun z : Fin 2 → ℝ ↦ (z 1) ^ 2) q =
      if α 0 = 0 then
        if α 1 = 0 then (q 1) ^ 2
        else if α 1 = 1 then 2 * q 1
        else if α 1 = 2 then 2
        else 0
      else 0 := by
  let g : Fin 2 → ℝ → ℝ := fun i s ↦ match i with | 0 => 1 | 1 => s ^ 2
  have hg : ∀ i, ContDiff ℝ ∞ (g i) := fun i ↦ by
    fin_cases i
    · exact contDiff_const
    · exact contDiff_id.pow 2
  have hfun : (fun z : Fin 2 → ℝ ↦ (z 1) ^ 2) = fun z ↦ ∏ i : Fin 2, g i (z i) := by
    ext z; simp [Fin.prod_univ_two, g]
  rw [hfun, MultiIndex.iteratedCoordDeriv_prod hg α]
  simp only [Fin.prod_univ_two, g, iter_deriv_pow_two, iter_deriv_const_one]
  split_ifs <;> simp

private lemma iter_eta_cube (α : MultiIndex 2) (q : Fin 2 → ℝ) :
    MultiIndex.iteratedCoordDeriv ℝ α (fun z : Fin 2 → ℝ ↦ (z 1) ^ 3) q =
      if α 0 = 0 then
        if α 1 = 0 then (q 1) ^ 3
        else if α 1 = 1 then 3 * (q 1) ^ 2
        else if α 1 = 2 then 6 * q 1
        else if α 1 = 3 then 6
        else 0
      else 0 := by
  let g : Fin 2 → ℝ → ℝ := fun i s ↦ match i with | 0 => 1 | 1 => s ^ 3
  have hg : ∀ i, ContDiff ℝ ∞ (g i) := fun i ↦ by
    fin_cases i
    · exact contDiff_const
    · exact contDiff_id.pow 3
  have hfun : (fun z : Fin 2 → ℝ ↦ (z 1) ^ 3) = fun z ↦ ∏ i : Fin 2, g i (z i) := by
    ext z; simp [Fin.prod_univ_two, g]
  rw [hfun, MultiIndex.iteratedCoordDeriv_prod hg α]
  simp only [Fin.prod_univ_two, g, iter_deriv_pow_three, iter_deriv_const_one]
  split_ifs <;> simp

private lemma iter_xi_sq_eta (α : MultiIndex 2) (q : Fin 2 → ℝ) :
    MultiIndex.iteratedCoordDeriv ℝ α (fun z : Fin 2 → ℝ ↦ (z 0) ^ 2 * z 1) q =
      (if α 0 = 0 then (q 0) ^ 2 else if α 0 = 1 then 2 * q 0 else if α 0 = 2 then 2 else 0) *
        (if α 1 = 0 then q 1 else if α 1 = 1 then 1 else 0) := by
  let g : Fin 2 → ℝ → ℝ := fun i s ↦ match i with | 0 => s ^ 2 | 1 => s
  have hg : ∀ i, ContDiff ℝ ∞ (g i) := fun i ↦ by
    fin_cases i
    · exact contDiff_id.pow 2
    · exact contDiff_id
  have hfun : (fun z : Fin 2 → ℝ ↦ (z 0) ^ 2 * z 1) = fun z ↦ ∏ i : Fin 2, g i (z i) := by
    ext z; simp [Fin.prod_univ_two, g]
  rw [hfun, MultiIndex.iteratedCoordDeriv_prod hg α]
  simp only [Fin.prod_univ_two, g, iter_deriv_pow_two, iter_deriv_id]

private lemma contDiff_coord_sq (i : Fin 2) :
    ContDiff ℝ ⊤ (fun q : Fin 2 → ℝ ↦ (q i) ^ 2) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).contDiff.pow 2

private lemma contDiff_coord_cube (i : Fin 2) :
    ContDiff ℝ ⊤ (fun q : Fin 2 → ℝ ↦ (q i) ^ 3) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).contDiff.pow 3

private lemma contDiff_xi_sq_eta :
    ContDiff ℝ ⊤ (fun q : Fin 2 → ℝ ↦ (q 0) ^ 2 * q 1) :=
  (contDiff_coord_sq 0).mul
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff

private lemma printedReducedResidual1_counterexample_of_pi
    (π : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ))
    (hsol : ∀ (a b : ℝ) (h : (Fin 2 → ℝ) → ℝ), ContDiff ℝ 3 h → ∀ g,
      (∀ q, reducedResidual1 a b h g q = 0) →
        IsViscoelasticSolution a b (h ∘ π) (g ∘ π))
    {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ h g : (Fin 2 → ℝ) → ℝ,
      ContDiff ℝ ⊤ (h ∘ π) ∧ ContDiff ℝ ⊤ (g ∘ π) ∧
        IsViscoelasticSolution a b (h ∘ π) (g ∘ π) ∧
        printedReducedResidual1 a b h g 0 ≠ 0 := by
  by_cases hb : b ≠ 0
  · refine ⟨fun q ↦ (q 1) ^ 2, fun _ ↦ 2, (contDiff_coord_sq 1).comp π.contDiff,
      contDiff_const, ?_, ?_⟩
    · refine hsol a b _ ((contDiff_coord_sq 1).of_le le_top) _ fun q ↦ ?_
      rw [reducedResidual1_def, iter_eta_sq_all, iter_eta_sq_all, iter_eta_sq_all]
      simp
    · rw [printedReducedResidual1, iter_eta_sq_all, iter_eta_sq_all, iter_eta_sq_all,
        iter_eta_sq_all]
      simp [hb]
  · push Not at hb
    have ha : a ≠ 0 := hab.resolve_right (not_not.mpr hb)
    let g0 : (Fin 2 → ℝ) → ℝ := fun q ↦ 6 * q 1
    have hg0 : ContDiff ℝ ⊤ g0 :=
      contDiff_const.mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff
    refine ⟨fun q ↦ (q 1) ^ 3, g0, (contDiff_coord_cube 1).comp π.contDiff,
      hg0.comp π.contDiff, ?_, ?_⟩
    · refine hsol a b _ ((contDiff_coord_cube 1).of_le le_top) _ fun q ↦ ?_
      rw [reducedResidual1_def, iter_eta_cube, iter_eta_cube, iter_eta_cube]
      simp [g0]
    · rw [printedReducedResidual1, iter_eta_cube, iter_eta_cube, iter_eta_cube, iter_eta_cube]
      simp [g0, ha]

/-- **Refutation of Table 4 Row 1**: whenever `a ≠ 0 ∨ b ≠ 0`, there exist `C^⊤` functions
`h, g : (Fin 2 → ℝ) → ℝ` such that `(h ∘ π₁, g ∘ π₁)` is an exact `C^⊤` solution of Eq. (1)
while `printedReducedResidual1 a b h g 0 ≠ 0`. -/
theorem printedReducedResidual1_counterexample {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ h g : (Fin 2 → ℝ) → ℝ,
      ContDiff ℝ ⊤ (h ∘ simMap1) ∧ ContDiff ℝ ⊤ (g ∘ simMap1) ∧
        IsViscoelasticSolution a b (h ∘ simMap1) (g ∘ simMap1) ∧
        printedReducedResidual1 a b h g 0 ≠ 0 :=
  printedReducedResidual1_counterexample_of_pi simMap1
    (fun a b _ hh g hred ↦ (isViscoelasticSolution_comp_simMap1_iff a b hh g).mpr hred) hab

/-- **Refutation of Table 4 Row 2**: whenever `a ≠ 0 ∨ b ≠ 0`, there exist `C^⊤` functions
`h, g : (Fin 2 → ℝ) → ℝ` such that `(h ∘ π₂, g ∘ π₂)` is an exact `C^⊤` solution of Eq. (1)
while `printedReducedResidual2 a b h g 0 ≠ 0`. -/
theorem printedReducedResidual2_counterexample {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ h g : (Fin 2 → ℝ) → ℝ,
      ContDiff ℝ ⊤ (h ∘ simMap2) ∧ ContDiff ℝ ⊤ (g ∘ simMap2) ∧
        IsViscoelasticSolution a b (h ∘ simMap2) (g ∘ simMap2) ∧
        printedReducedResidual2 a b h g 0 ≠ 0 :=
  printedReducedResidual1_counterexample_of_pi simMap2
    (fun a b _ hh g hred ↦ (isViscoelasticSolution_comp_simMap2_iff a b hh g).mpr hred) hab

/-- **Refutation of Table 4 Row 3 (unconditional for all `a, b : ℝ`)**: taking `u(x, y, t) = y²`
and `f(x, y, t) = -2 b` yields an exact `C^⊤` solution of Eq. (1) with
`printedReducedResidual3 a b h g 0 = 2 ≠ 0`. -/
theorem printedReducedResidual3_counterexample (a b : ℝ) :
    ∃ h g : (Fin 2 → ℝ) → ℝ,
      ContDiff ℝ ⊤ (h ∘ simMap3) ∧ ContDiff ℝ ⊤ (g ∘ simMap3) ∧
        IsViscoelasticSolution a b (h ∘ simMap3) (g ∘ simMap3) ∧
        printedReducedResidual3 a b h g 0 ≠ 0 := by
  refine ⟨fun q ↦ (q 1) ^ 2, fun _ ↦ -2 * b, (contDiff_coord_sq 1).comp simMap3.contDiff,
    contDiff_const, ?_, ?_⟩
  · refine (isViscoelasticSolution_comp_simMap3_iff a b
      ((contDiff_coord_sq 1).of_le le_top) _).mpr fun q ↦ ?_
    rw [reducedResidual3_def, iter_eta_sq_all, iter_eta_sq_all]
    simp; ring
  · rw [printedReducedResidual3, iter_eta_sq_all, iter_eta_sq_all, iter_eta_sq_all,
      iter_eta_sq_all]
    simp only [Fin.isValue, rYY_zero, ↓reduceIte, rYY_one, rXXY_zero, OfNat.ofNat_ne_zero,
      mul_zero, sub_zero, rYYY_zero, rYYY_one, Nat.succ_ne_self, rXX_zero, neg_mul,
      sub_neg_eq_add, OfNat.ofNat_ne_one]
    intro h0; linarith

/-- **Refutation of Table 4 Row 4**: whenever `a ≠ 0 ∨ b ≠ 0`, there exist `C^⊤` functions
`h, g : (Fin 2 → ℝ) → ℝ` such that `(h ∘ π₄, g ∘ π₄)` is an exact `C^⊤` solution of Eq. (1)
while `printedReducedResidual4 a b h g 0 ≠ 0`. -/
theorem printedReducedResidual4_counterexample {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ h g : (Fin 2 → ℝ) → ℝ,
      ContDiff ℝ ⊤ (h ∘ simMap4) ∧ ContDiff ℝ ⊤ (g ∘ simMap4) ∧
        IsViscoelasticSolution a b (h ∘ simMap4) (g ∘ simMap4) ∧
        printedReducedResidual4 a b h g 0 ≠ 0 := by
  by_cases hb : b ≠ 0
  · refine ⟨fun q ↦ (q 0) ^ 2, fun _ ↦ 2 * (1 - b), (contDiff_coord_sq 0).comp simMap4.contDiff,
      contDiff_const, ?_, ?_⟩
    · refine (isViscoelasticSolution_comp_simMap4_iff a b
        ((contDiff_coord_sq 0).of_le le_top) _).mpr fun q ↦ ?_
      rw [reducedResidual4_def, iter_xi_sq_all, iter_xi_sq_all, iter_xi_sq_all, iter_xi_sq_all]
      simp; ring
    · rw [printedReducedResidual4, iter_xi_sq_all, iter_xi_sq_all, iter_xi_sq_all,
        iter_xi_sq_all, iter_xi_sq_all]
      simp only [Fin.isValue, rXX_one, ↓reduceIte, rXX_zero, OfNat.ofNat_ne_zero, rXXY_one,
        one_ne_zero, mul_zero, add_zero, rXYY_one, rXXX_one, rXXX_zero, Nat.succ_ne_self, rYY_one,
        sub_zero, OfNat.ofNat_ne_one]
      intro h0; apply hb; linarith
  · push Not at hb
    have ha : a ≠ 0 := hab.resolve_right (not_not.mpr hb)
    let h0 : (Fin 2 → ℝ) → ℝ := fun q ↦ (q 0) ^ 2 * q 1
    let g0 : (Fin 2 → ℝ) → ℝ := fun q ↦ (1 - b) * (2 * q 1)
    have hh0 : ContDiff ℝ ⊤ h0 := contDiff_xi_sq_eta
    have hg0 : ContDiff ℝ ⊤ g0 :=
      contDiff_const.mul
        (contDiff_const.mul
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff)
    refine ⟨h0, g0, hh0.comp simMap4.contDiff, hg0.comp simMap4.contDiff, ?_, ?_⟩
    · refine (isViscoelasticSolution_comp_simMap4_iff a b (hh0.of_le le_top) g0).mpr fun q ↦ ?_
      rw [reducedResidual4_def]
      dsimp only [h0, g0]
      rw [iter_xi_sq_eta, iter_xi_sq_eta, iter_xi_sq_eta, iter_xi_sq_eta]
      simp
    · rw [printedReducedResidual4]
      dsimp only [h0, g0]
      rw [iter_xi_sq_eta, iter_xi_sq_eta, iter_xi_sq_eta, iter_xi_sq_eta, iter_xi_sq_eta]
      simp [ha]

/-- **Refutation of Table 4 Row 5 and Eq. `\eqref{redu}`**: whenever `a ≠ 0 ∨ b ≠ 0`, there exist
`C^⊤` functions `h, g : (Fin 2 → ℝ) → ℝ` such that `(h ∘ π₅, g ∘ π₅)` is an exact `C^⊤`
solution of Eq. (1) while `printedReducedResidual5 a b h g 0 ≠ 0`. -/
theorem printedReducedResidual5_counterexample {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ h g : (Fin 2 → ℝ) → ℝ,
      ContDiff ℝ ⊤ (h ∘ simMap5) ∧ ContDiff ℝ ⊤ (g ∘ simMap5) ∧
        IsViscoelasticSolution a b (h ∘ simMap5) (g ∘ simMap5) ∧
        printedReducedResidual5 a b h g 0 ≠ 0 := by
  by_cases hb : b ≠ 0
  · refine ⟨fun q ↦ (q 0) ^ 2, fun _ ↦ -2 * b, (contDiff_coord_sq 0).comp simMap5.contDiff,
      contDiff_const, ?_, ?_⟩
    · refine (isViscoelasticSolution_comp_simMap5_iff a b
        ((contDiff_coord_sq 0).of_le le_top) _).mpr fun q ↦ ?_
      rw [reducedResidual5_def, iter_xi_sq_all, iter_xi_sq_all, iter_xi_sq_all, iter_xi_sq_all]
      simp; ring
    · rw [printedReducedResidual5, iter_xi_sq_all, iter_xi_sq_all, iter_xi_sq_all,
        iter_xi_sq_all]
      simp only [Fin.isValue, rYY_one, OfNat.ofNat_ne_zero, ↓reduceIte, rXXY_one, one_ne_zero,
        mul_zero, add_zero, rYYY_one, rXX_one, rXX_zero, OfNat.ofNat_ne_one, zero_sub, sub_zero,
        neg_mul, sub_neg_eq_add]
      intro h0; apply hb; linarith
  · push Not at hb
    have ha : a ≠ 0 := hab.resolve_right (not_not.mpr hb)
    let g0 : (Fin 2 → ℝ) → ℝ := fun q ↦ (1 - b) * (6 * q 1) + 6 * a
    have hg0 : ContDiff ℝ ⊤ g0 :=
      (contDiff_const.mul (contDiff_const.mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff)).add
        contDiff_const
    refine ⟨fun q ↦ (q 1) ^ 3, g0, (contDiff_coord_cube 1).comp simMap5.contDiff,
      hg0.comp simMap5.contDiff, ?_, ?_⟩
    · refine (isViscoelasticSolution_comp_simMap5_iff a b
        ((contDiff_coord_cube 1).of_le le_top) g0).mpr fun q ↦ ?_
      rw [reducedResidual5_def, iter_eta_cube, iter_eta_cube, iter_eta_cube, iter_eta_cube]
      simp [g0]; ring
    · rw [printedReducedResidual5, iter_eta_cube, iter_eta_cube, iter_eta_cube, iter_eta_cube]
      simp only [rYY_zero, rYY_one, rXXY_zero, rXXY_one, rYYY_zero, rYYY_one, rXX_zero, rXX_one,
        Pi.zero_apply, g0]
      norm_num
      intro h0; apply ha; linarith

/-- Refutation of the line 419/437 generator misidentification (`H₅ := X₁ + X₃`): `genH4 = X₁ + X₃`
does not annihilate the similarity coordinate `ξ₅(x, y, t) = x` (`(simMap5 p) 0`), whereas
`genH5 = X₂ + X₃` annihilates both `ξ₅` and `η₅`. -/
theorem genH4_actionBase_simMap5_fst_ne_zero (p : Fin 3 → ℝ) (uf : Fin 2 → ℝ) :
    genH4.actionBase (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (simMap5 z.1) 0) p uf ≠ 0 := by
  let L : (Fin 3 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      (simMap5.comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)))
  have hL : (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (simMap5 z.1) 0) = L := rfl
  rw [PdePointVectorField.actionBase_def, hL, L.fderiv]
  simp [L]

end PrintedErrata

end Papers.arxiv_2110_06849
