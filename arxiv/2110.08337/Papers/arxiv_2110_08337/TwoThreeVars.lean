module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro F. da Silva Júnior, "On the
   Integrability of Pfaffian Forms on ${\mathbb R}^{n}$", arXiv:2110.08337 (v3),
   https://arxiv.org/abs/2110.08337. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.CrossProduct
public import Papers.arxiv_2110_08337.ClairautFrobenius
public import Papers.arxiv_2110_08337.Defs

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.FinCases
import Mathlib.Topology.ContinuousMap.Algebra
import TauCeti.Analysis.ODE.SmoothParameter

/-!
# Local Integrability of Pfaffian Forms in Two and Three Variables

This module formalizes the local integrability theory for differential `1`-forms in two and three
variables on open subsets of Euclidean space, under standard Lean axioms:

1. **Two-variable ODE first integrals and local integrability**: definition of the associated
   first-order ordinary differential equation slope `twoVarODESlope = -F_1 / F_2`, construction of
   smooth local first integrals `ψ` and integrating factors `μ⁻¹` via parameterized Picard–Lindelöf
   existence and uniqueness, local integrability of every nowhere-vanishing smooth `2`-variable
   Pfaffian form (`locallyIntegrableOn_fin_two`), and local integrability of `n`-variable pullbacks
   of `2`-variable Pfaffian forms (`integrableOn_pullback_two_var_form`).
2. **Three-variable vector curl and necessary integrability condition**: definition of the classical
   three-dimensional curl `curl3D`, Schwarz's vanishing of the curl of a gradient
   (`curl3D_gradient_eq_zero`), the scalar-vector curl Leibniz rule (`curl3D_smul_eq`), direct
   vector-calculus proof of the necessary condition `F · (∇ × F) = 0` for integrability and local
   integrability, and the exact identity `F · (∇ × F) = ℜ_{012}` bridging the vector-calculus
   condition with Clairaut's three-index quantity.
3. **Singular polynomial counterexamples**: explicit smooth `2`-variable and `3`-variable `1`-forms
   on `ℝ²` and `ℝ³` that satisfy `IsNotIdenticallyNullOn` (and `F · (∇ × F) = 0` in dimension `3`)
   yet fail local integrability at the origin.

## Main declarations

* `Papers.«arxiv-2110.08337».twoVarODESlope`: first-order ODE slope `-F_1 / F_2` of a `2`-variable
  `1`-form.
* `Papers.«arxiv-2110.08337».integratingFactor_eq_div_pfaffianComponent`: quotient formula
  `μ⁻¹ = (∂_i ψ) / F_i` wherever `F_i ≠ 0` along an integrating-factor representation `ω = μ dψ`.
* `Papers.«arxiv-2110.08337».locallyIntegrableOn_fin_two`: every smooth nowhere-vanishing Pfaffian
  form in two variables on an open set `B ⊆ ℝ²` is locally integrable on `B`.
* `Papers.«arxiv-2110.08337».integrableOn_pullback_two_var_form`: local integrability of scaled
  `2`-variable pullbacks `λ (dσ + q(σ, x_k) dx_k)` on open subsets of `ℝⁿ`.
* `Papers.«arxiv-2110.08337».curl3D`: classical vector curl `∇ × F` on `EuclideanSpace ℝ (Fin 3)`.
* `Papers.«arxiv-2110.08337».curl3D_gradient_eq_zero` / `curl3D_smul_eq`: curl of a `C²` gradient
  and Leibniz product rule `∇ × (g F) = g (∇ × F) + (∇g) × F`.
* `Papers.«arxiv-2110.08337».inner_pfaffianVectorField_curl3D_eq_zero_of_isIntegrableOn` /
  `inner_pfaffianVectorField_curl3D_eq_zero_of_isLocallyIntegrableOn`: vector-calculus necessity of
  `F · (∇ × F) = 0` for `3`-variable integrability.
* `Papers.«arxiv-2110.08337».inner_pfaffianVectorField_curl3D_eq_clairautTerm` /
  `forall_clairautTerm_fin_three_eq_zero_iff` / `locallyIntegrableOn_fin_three_iff`: equivalence
  between `F · (∇ × F) = 0`, vanishing of `ℜ_{ijk}`, and `3`-variable local integrability.
* `Papers.«arxiv-2110.08337».counterexample_two_vars_notIdenticallyNull` /
  `counterexample_three_vars_notIdenticallyNull`: polynomial counterexamples refuting local
  integrability under `IsNotIdenticallyNullOn` alone.

## Source correspondence

* `arXiv:2110.08337v3`, Section 2.1, Equations (1)–(7) and Theorem 1 (`main.tex:122-173`):
  `twoVarODESlope`, `integratingFactor_eq_div_pfaffianComponent`,
  `locallyIntegrableOn_fin_two`.
* `arXiv:2110.08337v3`, Section 2.2, Equations (29)–(30) (`main.tex:360-368`):
  `integrableOn_pullback_two_var_form`.
* `arXiv:2110.08337v3`, Section 2.1, Equations (8)–(11) and Theorem 2 (`main.tex:177-208, 268`):
  `curl3D`, `curl3D_gradient_eq_zero`, `isInexactOn_of_curl3D_ne_zero`,
  `curl3D_smul_eq`, `inner_pfaffianVectorField_curl3D_eq_zero_of_isIntegrableOn`,
  `inner_pfaffianVectorField_curl3D_eq_zero_of_isLocallyIntegrableOn`,
  `inner_pfaffianVectorField_curl3D_eq_clairautTerm`, `forall_clairautTerm_fin_three_eq_zero_iff`,
  `locallyIntegrableOn_fin_three_iff`.

## Formalization notes

In `arXiv:2110.08337v3` (`main.tex:78, 122`), "non-singular in `B`" is parenthetically glossed as
`IsNotIdenticallyNullOn`, whereas dividing by `F_2` (or `F_1`) in Equation (3) (`main.tex:139-143`)
requires pointwise non-singularity `IsNonsingularOn ω B`. The forms `-x_2 dx_1 + x_1 dx_2` on `ℝ²`
(`counterexample_two_vars_notIdenticallyNull`) and `-x_2 dx_1 + x_1 dx_2 + 0 dx_3` on `ℝ³`
(`counterexample_three_vars_notIdenticallyNull`) vanish at the origin while being non-identically
null (and satisfying `F · (∇ × F) = 0` on `ℝ³`), and neither is locally integrable near `0`. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2110_08337

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

/-! ### Private coordinate helpers -/

private noncomputable def coordProj (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

@[simp]
private theorem coordProj_apply (n : ℕ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordProj n i x = x i :=
  rfl

private theorem contDiffOn_partialDeriv {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (i : Fin n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (partialDeriv f i) U := by
  rw [partialDeriv_def]
  let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
  have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hU (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞))
  exact ev.contDiff.comp_contDiffOn hfd

private theorem partialDeriv_comm {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    partialDeriv (partialDeriv f i) j x = partialDeriv (partialDeriv f j) i x := by
  let ev (k : Fin n) : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd_part : ∀ k : Fin n, HasFDerivAt (partialDeriv f k)
      ((ev k).comp (fderiv ℝ (fderiv ℝ f) x)) x := by
    intro k
    rw [partialDeriv_def]
    exact (ev k).hasFDerivAt.comp x hdf.hasFDerivAt
  have hsymm : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp)
  rw [partialDeriv_apply, (hd_part i).fderiv, partialDeriv_apply, (hd_part j).fderiv]
  simpa [ev] using hsymm.eq (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

/-! ### Two-variable ODE slope and local integrability via Picard–Lindelöf -/

/-- First-order ordinary differential equation slope `f(x_1, x_2) = -F_1(x_1, x_2) / F_2(x_1, x_2)`
associated with a `2`-variable Pfaffian `1`-form `ω = F_1 dx_1 + F_2 dx_2`. -/
noncomputable def twoVarODESlope
    (ω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -pfaffianComponent ω 0 x / pfaffianComponent ω 1 x

theorem twoVarODESlope_def
    (ω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ) :
    twoVarODESlope ω = fun x ↦ -pfaffianComponent ω 0 x / pfaffianComponent ω 1 x := by
  rfl

@[simp]
theorem twoVarODESlope_apply
    (ω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    twoVarODESlope ω x = -pfaffianComponent ω 0 x / pfaffianComponent ω 1 x := by
  rfl

/-- Quotient formula `μ(x)⁻¹ = (∂_i ψ)(x) / F_i(x)` for the integrating factor `integratingFactor μ`
at any point `x ∈ A` where the `i`-th coordinate component `F_i(x)` is nonzero. -/
theorem integratingFactor_eq_div_pfaffianComponent {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {μ ψ : EuclideanSpace ℝ (Fin n) → ℝ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsIntegratingFactorOn ω μ ψ A) {i : Fin n} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ A) (hFi : pfaffianComponent ω i x ≠ 0) :
    integratingFactor μ x = partialDeriv ψ i x / pfaffianComponent ω i x := by
  have hcomp := h.pfaffianComponent_eq i hx
  have hμ0 : μ x ≠ 0 := ((isIntegratingFactorOn_iff ω μ ψ A).mp h).2.2.1 x hx
  rw [integratingFactor_apply, eq_div_iff hFi, hcomp]
  exact inv_mul_cancel_left₀ hμ0 (partialDeriv ψ i x)

/-- Picard–Lindelöf local integrability around a point `p ∈ B ⊆ ℝ²` where `F_2(p) ≠ 0`. -/
private theorem exists_integrable_nhd_of_component_one_ne_zero
    {ω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ}
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hω : IsPfaffianFormOn ω B)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ B) (hp1 : pfaffianComponent ω 1 p ≠ 0) :
    ∃ M ⊆ B, IsOpen M ∧ p ∈ M ∧ IsIntegrableOn ω M := by
  obtain ⟨hB, hF⟩ := isPfaffianFormOn_iff_components.mp hω
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let U₀ : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ B | pfaffianComponent ω 1 x ≠ 0}
  have hU₀ : IsOpen U₀ := isOpen_iff_mem_nhds.mpr fun x hx ↦ by
    filter_upwards [hB.mem_nhds hx.1,
      ((hF 1).continuousOn.continuousAt (hB.mem_nhds hx.1)).eventually_ne hx.2] with y hyB hy1
    exact ⟨hyB, hy1⟩
  have hpU₀ : p ∈ U₀ := ⟨hp, hp1⟩
  have hU₀_sub : U₀ ⊆ B := fun _ hx ↦ hx.1
  have hslope_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (twoVarODESlope ω) U₀ := by
    rw [twoVarODESlope_def]
    exact (((hF 0).mono hU₀_sub).neg).div ((hF 1).mono hU₀_sub) fun _ hx ↦ hx.2
  -- Parameterized state reconstruction Φ(x, (s, z)) = x + s e₀ + z e₁
  let ΦL : (EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (ℝ × ℝ) +
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (ℝ × ℝ))).smulRight e₀ +
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (ℝ × ℝ))).smulRight e₁
  have hΦL_apply : ∀ (x : EuclideanSpace ℝ (Fin 2)) (y : ℝ × ℝ),
      ΦL (x, y) = x + y.1 • e₀ + y.2 • e₁ := fun _ _ ↦ rfl
  let sDom : Set (EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ)) := ΦL ⁻¹' U₀
  have hsDom : IsOpen sDom := hU₀.preimage ΦL.continuous
  have hbase : (p, ((0 : ℝ), (0 : ℝ))) ∈ sDom := by
    change ΦL (p, (0, 0)) ∈ U₀
    simpa [hΦL_apply] using hpU₀
  -- Parameterized autonomous vector field V(x, y) = (p_0 - x_0, (p_0 - x_0) f(Φ(x, y)))
  let V : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) → ℝ × ℝ :=
    fun q ↦ (p 0 - q.1 0, (p 0 - q.1 0) * twoVarODESlope ω (ΦL q))
  have hdx_smooth : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) ↦ p 0 - q.1 0) :=
    contDiff_const.sub ((coordProj 2 0).contDiff.comp contDiff_fst)
  have hV_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) + 1) V sDom := by
    change ContDiffOn ℝ (⊤ : ℕ∞) V sDom
    have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (fun q ↦ twoVarODESlope ω (ΦL q)) sDom :=
      hslope_smooth.comp ΦL.contDiff.contDiffOn fun _ hq ↦ hq
    exact hdx_smooth.contDiffOn.prodMk (hdx_smooth.contDiffOn.mul hcomp)
  have hV_zero : ∀ᶠ y in 𝓝 ((0 : ℝ), (0 : ℝ)), V (p, y) = 0 :=
    Eventually.of_forall fun y ↦ by simp [V]
  obtain ⟨γ, U₁, hU₁, hpU₁, hγ_smooth', hγ_base, hγ_prop⟩ :=
    ODE.exists_contDiffOn_picard_solution (n := (⊤ : ℕ∞)) V p (0, 0) hsDom hbase hV_smooth hV_zero
  have hγ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) γ U₁ := by
    simpa using hγ_smooth'
  -- Smooth local first integral ψ(x) = x_1 + (γ x 1).2
  let t₁ : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let ev1 : C(Icc (0 : ℝ) 1, ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousMap.evalCLM ℝ t₁)
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 1 + ev1 (γ x)
  have hψ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) ψ U₁ :=
    (coordProj 2 1).contDiff.contDiffOn.add (ev1.contDiff.comp_contDiffOn hγ_smooth)
  -- Along x_0 = p_0 in U₁, V(x, y) = 0 so γ x = 0 and ψ(x) = x_1
  have hψ_slice : ∀ x ∈ U₁, x 0 = p 0 → ψ x = x 1 := by
    intro x hx hx0
    have hpic := (hγ_prop x hx).2.1 t₁
    have hv0 : ∀ r : ℝ, V (x, γ x (projIcc 0 1 zero_le_one r)) = 0 := fun r ↦ by
      simp [V, hx0]
    simp only [hv0, intervalIntegral.integral_zero, add_zero] at hpic
    simp [ψ, ev1, hpic]
  have hdψ1_p : partialDeriv ψ 1 p = 1 := by
    have hline : HasDerivAt (fun t : ℝ ↦ p + t • e₁) e₁ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₁).const_add p
    have hψp : HasFDerivAt ψ (fderiv ℝ ψ p) p :=
      ((hψ_smooth.contDiffAt (hU₁.mem_nhds hpU₁)).differentiableAt (by simp)).hasFDerivAt
    have hc : HasDerivAt (fun t : ℝ ↦ ψ (p + t • e₁)) (fderiv ℝ ψ p e₁) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq 0 hψp hline (by simp)
    have hev : (fun t : ℝ ↦ ψ (p + t • e₁)) =ᶠ[𝓝 0] fun t : ℝ ↦ p 1 + t := by
      have hcont : ContinuousAt (fun t : ℝ ↦ p + t • e₁) 0 := hline.continuousAt
      have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), p + t • e₁ ∈ U₁ :=
        hcont.eventually (by simpa using hU₁.mem_nhds hpU₁)
      filter_upwards [hmem] with t ht
      rw [hψ_slice (p + t • e₁) ht (by simp [e₁])]
      simp [e₁]
    have hd_rhs : HasDerivAt (fun t : ℝ ↦ p 1 + t) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_add (p 1)
    rw [partialDeriv_apply]
    exact (hc.congr_of_eventuallyEq hev.symm).unique hd_rhs
  -- Trajectory β(x, r) = ΦL(x, γ x (projIcc r)) and Lipschitz neighborhood shrinking
  let β : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun x r ↦ ΦL (x, γ x (projIcc 0 1 zero_le_one r))
  have hβ_zero : ∀ x ∈ U₁, β x 0 = x := by
    intro x hx
    have hpic := (hγ_prop x hx).2.1 ⟨0, le_rfl, zero_le_one⟩
    have hp0 : projIcc (0 : ℝ) 1 zero_le_one 0 = ⟨0, le_rfl, zero_le_one⟩ :=
      projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩
    simp only [intervalIntegral.integral_same, add_zero] at hpic
    dsimp only [β]
    rw [hΦL_apply, hp0, hpic]
    simp
  have hβ_fst : ∀ x ∈ U₁, ∀ u : Icc (0 : ℝ) 1, (γ x u).1 = (u : ℝ) * (p 0 - x 0) := by
    intro x hx u
    have hV_cont : Continuous (fun r : ℝ ↦ V (x, γ x (projIcc 0 1 zero_le_one r))) :=
      hV_smooth.continuousOn.comp_continuous
        (continuous_const.prodMk ((γ x).continuous.comp continuous_projIcc))
        fun r ↦ (hγ_prop x hx).1 (projIcc 0 1 zero_le_one r)
    have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm
      (hV_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (u : ℝ))
    have hpic := congrArg Prod.fst ((hγ_prop x hx).2.1 u)
    change (γ x u).1 = 0 + (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (∫ r in (0 : ℝ)..(u : ℝ), V (x, γ x (projIcc 0 1 zero_le_one r))) at hpic
    rw [hpic, zero_add, ← hfst]
    change ∫ _ in (0 : ℝ)..(u : ℝ), (p 0 - x 0) = (u : ℝ) * (p 0 - x 0)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hβ_ode : ∀ x ∈ U₁, ∀ r ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt (β x)
        ((p 0 - x 0) • (e₀ + twoVarODESlope ω (β x r) • e₁)) (Ici r) r := by
    intro x hx r hr
    have hdγ := (hγ_prop x hx).2.2.2 r hr
    let Lx : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight e₀ +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight e₁
    have hβ_eq : β x = fun s ↦ x + Lx (γ x (projIcc 0 1 zero_le_one s)) := by
      ext s i
      simp [β, Lx, hΦL_apply, add_assoc]
    have hdL : HasDerivWithinAt (β x)
        (Lx (V (x, γ x (projIcc 0 1 zero_le_one r)))) (Ici r) r := by
      rw [hβ_eq]
      exact (Lx.hasFDerivAt.comp_hasDerivWithinAt r hdγ).const_add x
    convert hdL using 1
    ext i
    simp [Lx, V, β, hΦL_apply, add_assoc, smul_add, mul_smul]
  -- Choose Lipschitz ball B_S ⊆ U₀ ∩ U₁ and nested balls M₀ ⊆ B₀ ⊆ B_S around p
  obtain ⟨K₀, S₀, hS₀_nhds, hLip₀⟩ :=
    ((hslope_smooth.contDiffAt (hU₀.mem_nhds hpU₀)).of_le
      (by simp : ((1 : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).exists_lipschitzOnWith
  obtain ⟨r₁, hr₁, hBS_sub⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem hS₀_nhds (Filter.inter_mem (hU₀.mem_nhds hpU₀)
      (hU₁.mem_nhds hpU₁)))
  let BS : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball p r₁
  -- Helper: if x ∈ U₁ has ∀ t, ΦL(x, γ x t) ∈ V_open around p, this holds eventually near x
  have hev_ball : ∀ {V : Set (EuclideanSpace ℝ (Fin 2))}, IsOpen V → p ∈ V →
      ∀ᶠ x in 𝓝 p, ∀ t : Icc (0 : ℝ) 1, ΦL (x, γ x t) ∈ V := by
    intro V hVo hpV
    let G : EuclideanSpace ℝ (Fin 2) → C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2)) := fun x ↦
      ⟨fun t ↦ ΦL (x, γ x t), ΦL.continuous.comp (continuous_const.prodMk (γ x).continuous)⟩
    have hG_cont : ContinuousAt G p := by
      have hG_on : ContinuousOn G U₁ := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine ContinuousMap.continuous_of_continuous_uncurry (U₁.domRestrict G) ?_
        have hγ_res : Continuous (U₁.domRestrict γ) :=
          continuousOn_iff_continuous_domRestrict.mp hγ_smooth.continuousOn
        have h_unc : Continuous (fun q : U₁ × Icc (0 : ℝ) 1 ↦ (U₁.domRestrict γ q.1) q.2) :=
          (continuous_eval (F := C(Icc (0 : ℝ) 1, ℝ × ℝ))
            (X := Icc (0 : ℝ) 1) (Y := ℝ × ℝ)).comp
            ((hγ_res.comp continuous_fst).prodMk continuous_snd)
        exact ΦL.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk h_unc)
      exact hG_on.continuousAt (hU₁.mem_nhds hpU₁)
    filter_upwards [hG_cont.eventually
      (ContinuousMap.eventually_mapsTo isCompact_univ hVo fun t _ ↦ by
        simpa [G, hγ_base, hΦL_apply] using hpV)] with x hx t
    exact hx (mem_univ t)
  obtain ⟨r₀, hr₀, hB0_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Metric.ball_mem_nhds p hr₁) (hev_ball Metric.isOpen_ball
      (Metric.mem_ball_self hr₁)))
  let B₀ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball p r₀
  obtain ⟨ρ, hρ, hM0_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Metric.ball_mem_nhds p hr₀) (hev_ball Metric.isOpen_ball
      (Metric.mem_ball_self hr₀)))
  let M₀ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball p ρ
  have hM₀_U₁ : M₀ ⊆ U₁ := fun x hx ↦
    (hBS_sub ((hB0_sub ((hM0_sub hx).1)).1)).2.2
  have hM₀_U₀ : M₀ ⊆ U₀ := fun x hx ↦
    (hBS_sub ((hB0_sub ((hM0_sub hx).1)).1)).2.1
  -- Constancy ψ(β x u) = ψ(x) for x ∈ M₀ and u ∈ [0, 1) by ODE uniqueness
  have hψ_const : ∀ x ∈ M₀, ∀ u ∈ Ico (0 : ℝ) 1, ψ (β x u) = ψ x := by
    intro x hx u hu
    have hxU₁ : x ∈ U₁ := hM₀_U₁ hx
    let uIcc : Icc (0 : ℝ) 1 := ⟨u, hu.1, hu.2.le⟩
    have hpu : projIcc (0 : ℝ) 1 zero_le_one u = uIcc := projIcc_of_mem zero_le_one uIcc.2
    let q : EuclideanSpace ℝ (Fin 2) := β x u
    have hq_B₀ : q ∈ B₀ := by
      dsimp [q, β]
      rw [hpu]
      exact (hM0_sub hx).2 uIcc
    have hqU₁ : q ∈ U₁ := (hBS_sub (hB0_sub hq_B₀).1).2.2
    have hq0 : p 0 - q 0 = (1 - u) * (p 0 - x 0) := by
      have h1 : q 0 = x 0 + (γ x uIcc).1 := by simp [q, β, hpu, hΦL_apply, e₀, e₁]
      rw [h1, hβ_fst x hxU₁ uIcc]
      ring
    -- Vector field W(z) = (p_0 - q_0) • (e₀ + slope(z) • e₁) is LipschitzOnWith on BS
    let W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ (p 0 - q 0) • (e₀ + twoVarODESlope ω z • e₁)
    have hLip_e1 : LipschitzWith 1 (fun r : ℝ ↦ r • e₁) := by
      refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
      have hn1 : ‖e₁‖ = 1 := by simp [e₁]
      simp [dist_eq_norm, ← sub_smul, norm_smul, hn1]
    have hLip_W : ∃ K : ℝ≥0, LipschitzOnWith K W BS := by
      have hBS_S₀ : BS ⊆ S₀ := fun z hz ↦ (hBS_sub hz).1
      have h1 : LipschitzOnWith (1 * K₀) (fun z ↦ twoVarODESlope ω z • e₁) BS :=
        hLip_e1.comp_lipschitzOnWith (hLip₀.mono hBS_S₀)
      have h2 : LipschitzOnWith (1 * K₀) (fun z ↦ e₀ + twoVarODESlope ω z • e₁) BS := by
        intro z₁ hz₁ z₂ hz₂
        simpa [edist_dist, dist_add_left] using h1 hz₁ hz₂
      refine ⟨‖p 0 - q 0‖₊ * (1 * K₀), ?_⟩
      exact (lipschitzWith_smul (p 0 - q 0)).comp_lipschitzOnWith h2
    obtain ⟨KW, hKW⟩ := hLip_W
    -- Compare ξ₁(s) = β q s and ξ₂(s) = β x (u + s * (1 - u)) on Icc 0 1
    let τ : ℝ → ℝ := fun s ↦ u + s * (1 - u)
    have hτ_mem : ∀ s ∈ Icc (0 : ℝ) 1, τ s ∈ Icc (0 : ℝ) 1 := fun s hs ↦
      ⟨by nlinarith [hu.1, hu.2, hs.1], by nlinarith [hu.1, hu.2, hs.2]⟩
    have hτ_Ico : ∀ s ∈ Ico (0 : ℝ) 1, τ s ∈ Ico (0 : ℝ) 1 := fun s hs ↦
      ⟨by nlinarith [hu.1, hu.2, hs.1], by nlinarith [hu.1, hu.2, hs.2]⟩
    let ξ₁ : ℝ → EuclideanSpace ℝ (Fin 2) := β q
    let ξ₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ β x (τ s)
    have hβ_cont : ∀ z, Continuous (β z) := fun z ↦
      ΦL.continuous.comp (continuous_const.prodMk ((γ z).continuous.comp continuous_projIcc))
    have hξ₁_BS : ∀ s ∈ Ico (0 : ℝ) 1, ξ₁ s ∈ BS := fun s _ ↦
      (hB0_sub hq_B₀).2 (projIcc 0 1 zero_le_one s)
    have hξ₂_BS : ∀ s ∈ Ico (0 : ℝ) 1, ξ₂ s ∈ BS := fun s _ ↦
      (hB0_sub ((hM0_sub hx).2 (projIcc 0 1 zero_le_one (τ s)))).1
    have hξ₁_ode : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivWithinAt ξ₁ (W (ξ₁ s)) (Ici s) s :=
      fun s hs ↦ hβ_ode q hqU₁ s hs
    have hξ₂_ode : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivWithinAt ξ₂ (W (ξ₂ s)) (Ici s) s := by
      intro s hs
      have hdτ : HasDerivWithinAt τ (1 - u) (Ici s) s :=
        ((((hasDerivAt_id' s).mul_const (1 - u)).const_add u).congr_deriv
          (by ring)).hasDerivWithinAt
      have hmaps : MapsTo τ (Ici s) (Ici (τ s)) := fun r hr ↦ by
        simp only [mem_Ici] at hr ⊢
        dsimp [τ]
        nlinarith [hu.2, hr]
      have hcomp := (hβ_ode x hxU₁ (τ s) (hτ_Ico s hs)).scomp s hdτ hmaps
      exact hcomp.congr_deriv (by
        dsimp [W]
        rw [smul_smul, ← hq0])
    have hinit : ξ₁ 0 = ξ₂ 0 := by
      dsimp [ξ₁, ξ₂, τ]
      rw [hβ_zero q hqU₁, zero_mul, add_zero]
    have heq := ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ W) (s := fun _ ↦ BS)
      (fun _ _ ↦ hKW) (hβ_cont q).continuousOn hξ₁_ode hξ₁_BS
      ((hβ_cont x).comp (by fun_prop : Continuous τ)).continuousOn hξ₂_ode hξ₂_BS hinit
    have h1 : ξ₁ 1 = ξ₂ 1 := heq ⟨zero_le_one, le_rfl⟩
    have hτ1 : τ 1 = 1 := by ring
    have hp1 : projIcc (0 : ℝ) 1 zero_le_one 1 = t₁ :=
      projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩
    have hξ₁_1 : (ξ₁ 1) 1 = ψ q := by
      dsimp [ξ₁, β, ψ, ev1]
      rw [hΦL_apply, hp1]
      simp [e₀, e₁]
    have hξ₂_1 : (ξ₂ 1) 1 = ψ x := by
      dsimp [ξ₂, β, ψ, ev1]
      rw [hτ1, hΦL_apply, hp1]
      simp [e₀, e₁]
    rw [← hξ₁_1, ← hξ₂_1, h1]
  -- Differentiate ψ(β x u) = ψ(x) at u = 0 from the right to obtain the PDE on M₀
  have hpde_mul : ∀ x ∈ M₀,
      (p 0 - x 0) * (partialDeriv ψ 0 x + twoVarODESlope ω x * partialDeriv ψ 1 x) = 0 := by
    intro x hx
    have hxU₁ : x ∈ U₁ := hM₀_U₁ hx
    have hψx : HasFDerivAt ψ (fderiv ℝ ψ x) (β x 0) := by
      rw [hβ_zero x hxU₁]
      exact ((hψ_smooth.contDiffAt (hU₁.mem_nhds hxU₁)).differentiableAt (by simp)).hasFDerivAt
    have hdβ0 : HasDerivWithinAt (β x)
        ((p 0 - x 0) • (e₀ + twoVarODESlope ω x • e₁)) (Ici 0) 0 := by
      simpa [hβ_zero x hxU₁] using hβ_ode x hxU₁ 0 ⟨le_rfl, zero_lt_one⟩
    have hd_comp : HasDerivWithinAt (fun u ↦ ψ (β x u))
        ((p 0 - x 0) * (partialDeriv ψ 0 x + twoVarODESlope ω x * partialDeriv ψ 1 x))
        (Ici 0) 0 :=
      (hψx.comp_hasDerivWithinAt 0 hdβ0).congr_deriv (by
        simp [partialDeriv_apply, map_add, map_smul, smul_eq_mul, e₀, e₁]; ring)
    have hev_const : (fun u ↦ ψ (β x u)) =ᶠ[𝓝[Ici 0] 0] fun _ ↦ ψ x := by
      filter_upwards [Ico_mem_nhdsGE zero_lt_one] with u hu
      exact hψ_const x hx u hu
    have hd_zero : HasDerivWithinAt (fun u ↦ ψ (β x u)) 0 (Ici 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (ψ x)).congr_of_eventuallyEq hev_const
        (by simp [hβ_zero x hxU₁])
    exact (hd_comp.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)).symm.trans
      (hd_zero.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl))
  -- Extend PDE across x_0 = p_0 by density and continuity on M₀
  have hpde : ∀ x ∈ M₀, partialDeriv ψ 0 x + twoVarODESlope ω x * partialDeriv ψ 1 x = 0 := by
    let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ partialDeriv ψ 0 x + twoVarODESlope ω x * partialDeriv ψ 1 x
    have hg_cont : ContinuousOn g M₀ := by
      have hp0_c := (contDiffOn_partialDeriv hU₁ hψ_smooth 0).continuousOn.mono hM₀_U₁
      have hp1_c := (contDiffOn_partialDeriv hU₁ hψ_smooth 1).continuousOn.mono hM₀_U₁
      exact hp0_c.add ((hslope_smooth.continuousOn.mono hM₀_U₀).mul hp1_c)
    intro x hx
    by_cases hx0 : x 0 = p 0
    · have hM₀_open : IsOpen M₀ := Metric.isOpen_ball
      obtain ⟨δ, hδ, hball_x⟩ := Metric.isOpen_iff.mp hM₀_open x hx
      let seq : ℕ → EuclideanSpace ℝ (Fin 2) :=
        fun k ↦ x + (δ / ((k : ℝ) + 2)) • e₀
      have hseq_tendsto : Tendsto seq atTop (𝓝 x) := by
        have ht0 : Tendsto (fun k : ℕ ↦ δ / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [seq] using (ht0.smul_const e₀).const_add x
      have hseq_M₀ : ∀ k : ℕ, seq k ∈ M₀ := by
        intro k
        apply hball_x
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : seq k - x = (δ / ((k : ℝ) + 2)) • e₀ := by dsimp [seq]; abel
        have hpos : 0 < δ / ((k : ℝ) + 2) := by positivity
        have hlt : δ / ((k : ℝ) + 2) < δ :=
          div_lt_self hδ (by linarith : (1 : ℝ) < (k : ℝ) + 2)
        have hn0 : ‖e₀‖ = 1 := by simp [e₀]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, hn0, mul_one]
        exact hlt
      have hseq_zero : ∀ k : ℕ, g (seq k) = 0 := by
        intro k
        have hne : p 0 - (seq k) 0 ≠ 0 := by
          have hs0 : (seq k) 0 = p 0 + δ / ((k : ℝ) + 2) := by simp [seq, hx0, e₀]
          have hpos : 0 < δ / ((k : ℝ) + 2) := by positivity
          linarith
        exact (mul_eq_zero.mp (hpde_mul (seq k) (hseq_M₀ k))).resolve_left hne
      have hlim1 : Tendsto (g ∘ seq) atTop (𝓝 (g x)) :=
        (hg_cont.continuousAt (hM₀_open.mem_nhds hx)).tendsto.comp hseq_tendsto
      have hlim2 : Tendsto (g ∘ seq) atTop (𝓝 0) := by
        simp [Function.comp_def, hseq_zero]
      exact tendsto_nhds_unique hlim1 hlim2
    · have hne : p 0 - x 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx0)
      exact (mul_eq_zero.mp (hpde_mul x hx)).resolve_left hne
  -- Assemble open neighborhood M = {x ∈ M₀ | partialDeriv ψ 1 x ≠ 0} and μ = F_2 / (∂_2 ψ)
  let M : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ M₀ | partialDeriv ψ 1 x ≠ 0}
  have hM₀_open : IsOpen M₀ := Metric.isOpen_ball
  have hdψ1_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (partialDeriv ψ 1) U₁ :=
    contDiffOn_partialDeriv hU₁ hψ_smooth 1
  have hM_open : IsOpen M := isOpen_iff_mem_nhds.mpr fun x hx ↦ by
    filter_upwards [hM₀_open.mem_nhds hx.1,
      (hdψ1_smooth.continuousOn.continuousAt
        (hU₁.mem_nhds (hM₀_U₁ hx.1))).eventually_ne hx.2] with y hy0 hy1
    exact ⟨hy0, hy1⟩
  have hpM : p ∈ M := ⟨Metric.mem_ball_self hρ, by rw [hdψ1_p]; exact one_ne_zero⟩
  have hMB : M ⊆ B := fun x hx ↦ (hM₀_U₀ hx.1).1
  let μ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ pfaffianComponent ω 1 x / partialDeriv ψ 1 x
  refine ⟨M, hMB, hM_open, hpM, (isIntegrableOn_iff ω M).mpr ⟨hM_open, μ, ψ, ?_⟩⟩
  refine (isIntegratingFactorOn_iff ω μ ψ M).mpr ⟨?_, hψ_smooth.mono fun _ hx ↦ hM₀_U₁ hx.1, ?_, ?_⟩
  · exact ((hF 1).mono hMB).div (hdψ1_smooth.mono fun _ hx ↦ hM₀_U₁ hx.1) fun _ hx ↦ hx.2
  · exact fun x hx ↦ div_ne_zero (hM₀_U₀ hx.1).2 hx.2
  · intro x hx
    have hF1_ne : pfaffianComponent ω 1 x ≠ 0 := (hM₀_U₀ hx.1).2
    have hd1_ne : partialDeriv ψ 1 x ≠ 0 := hx.2
    have hμ_d1 : μ x * partialDeriv ψ 1 x = pfaffianComponent ω 1 x :=
      div_mul_cancel₀ _ hd1_ne
    have hμ_d0 : μ x * partialDeriv ψ 0 x = pfaffianComponent ω 0 x := by
      have hp0 := hpde x hx.1
      rw [twoVarODESlope_apply, neg_div, neg_mul] at hp0
      have hd0_eq : partialDeriv ψ 0 x =
          pfaffianComponent ω 0 x / pfaffianComponent ω 1 x * partialDeriv ψ 1 x := by
        linarith
      dsimp [μ]
      rw [hd0_eq]
      field_simp [hF1_ne, hd1_ne]
    ext v
    rw [oneForm_apply_eq_sum_pfaffianComponent, ContinuousAlternatingMap.smul_apply,
      oneForm_apply_eq_sum_pfaffianComponent, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [pfaffianComponent_differentialOneForm, ← partialDeriv_apply, smul_eq_mul]
    calc
      pfaffianComponent ω 0 x * v 0 0 + pfaffianComponent ω 1 x * v 0 1
        = (μ x * partialDeriv ψ 0 x) * v 0 0 + (μ x * partialDeriv ψ 1 x) * v 0 1 := by
            rw [hμ_d0, hμ_d1]
      _ = μ x * (partialDeriv ψ 0 x * v 0 0 + partialDeriv ψ 1 x * v 0 1) := by ring

/-- Every smooth nowhere-vanishing Pfaffian `1`-form in two variables on an open subset
`B ⊆ EuclideanSpace ℝ (Fin 2)` is locally integrable on `B`. -/
theorem locallyIntegrableOn_fin_two
    {ω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ}
    {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hω : IsPfaffianFormOn ω B) (hns : IsNonsingularOn ω B) :
    IsLocallyIntegrableOn ω B := by
  have hBopen : IsOpen B := ((isPfaffianFormOn_iff ω B).mp hω).1
  refine (isLocallyIntegrableOn_iff ω B).mpr ⟨hBopen, fun p hp ↦ ?_⟩
  obtain ⟨i, hi⟩ := isNonsingularOn_iff_exists_component_ne_zero.mp hns p hp
  fin_cases i
  · -- Coordinate swap S(x_0, x_1) = (x_1, x_0) reduces F_0(p) ≠ 0 to the F_1 ≠ 0 case
    change pfaffianComponent ω 0 p ≠ 0 at hi
    let S : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)).toContinuousLinearEquiv
    have hS_apply : ∀ (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2),
        S x j = x (Equiv.swap (0 : Fin 2) 1 j) := by
      intro x j
      simp [S, LinearIsometryEquiv.piLpCongrLeft_apply]
    have hS_invol : ∀ x : EuclideanSpace ℝ (Fin 2), S (S x) = x := by
      intro x
      ext j
      rw [hS_apply, hS_apply, Equiv.swap_apply_self]
    let B' : Set (EuclideanSpace ℝ (Fin 2)) := S ⁻¹' B
    have hB'_open : IsOpen B' := hBopen.preimage S.continuous
    have hp' : S p ∈ B' := by
      change S (S p) ∈ B
      rwa [hS_invol]
    obtain ⟨_, hF⟩ := isPfaffianFormOn_iff_components.mp hω
    let ω' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ :=
      pfaffianFormOfComponents
        ![fun y ↦ pfaffianComponent ω 1 (S y), fun y ↦ pfaffianComponent ω 0 (S y)]
    have hω' : IsPfaffianFormOn ω' B' := by
      rw [isPfaffianFormOn_iff_components]
      refine ⟨hB'_open, fun j ↦ ?_⟩
      fin_cases j
      · change ContDiffOn ℝ (⊤ : ℕ∞) (pfaffianComponent ω' 0) B'
        have hc : pfaffianComponent ω' 0 = fun y ↦ pfaffianComponent ω 1 (S y) := by
          ext y; simp [ω']
        rw [hc]
        exact (hF 1).comp S.contDiff.contDiffOn fun _ hy ↦ hy
      · change ContDiffOn ℝ (⊤ : ℕ∞) (pfaffianComponent ω' 1) B'
        have hc : pfaffianComponent ω' 1 = fun y ↦ pfaffianComponent ω 0 (S y) := by
          ext y; simp [ω']
        rw [hc]
        exact (hF 0).comp S.contDiff.contDiffOn fun _ hy ↦ hy
    have hp'1 : pfaffianComponent ω' 1 (S p) ≠ 0 := by
      simpa [ω', hS_invol p] using hi
    obtain ⟨M', hM'B', hM'_open, hpM', hint'⟩ :=
      exists_integrable_nhd_of_component_one_ne_zero hω' hp' hp'1
    obtain ⟨_, μ', ψ', hIF'⟩ := (isIntegrableOn_iff ω' M').mp hint'
    obtain ⟨hμ', hψ', hμ'0, hω'eq⟩ := (isIntegratingFactorOn_iff ω' μ' ψ' M').mp hIF'
    let M : Set (EuclideanSpace ℝ (Fin 2)) := S ⁻¹' M'
    have hM_open : IsOpen M := hM'_open.preimage S.continuous
    have hMB : M ⊆ B := fun x hx ↦ by
      have hx' : S x ∈ B' := hM'B' hx
      change S (S x) ∈ B at hx'
      rwa [hS_invol] at hx'
    refine ⟨M, hMB, hM_open, hpM', (isIntegrableOn_iff ω M).mpr
      ⟨hM_open, fun x ↦ μ' (S x), fun x ↦ ψ' (S x), ?_⟩⟩
    refine (isIntegratingFactorOn_iff _ _ _ M).mpr
      ⟨hμ'.comp S.contDiff.contDiffOn fun _ hx ↦ hx,
       hψ'.comp S.contDiff.contDiffOn fun _ hx ↦ hx,
       fun x hx ↦ hμ'0 (S x) hx, fun x hx ↦ ?_⟩
    have hψ'd : DifferentiableAt ℝ ψ' (S x) :=
      (hψ'.contDiffAt (hM'_open.mem_nhds hx)).differentiableAt (by simp)
    have hdψ : fderiv ℝ (fun y ↦ ψ' (S y)) x =
        (fderiv ℝ ψ' (S x)).comp S.toContinuousLinearMap :=
      (hψ'd.hasFDerivAt.comp x S.toContinuousLinearMap.hasFDerivAt).fderiv
    have hSe0 : S (EuclideanSpace.single 0 1) = EuclideanSpace.single 1 1 := by
      ext j; fin_cases j <;> simp [hS_apply]
    have hSe1 : S (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 1 := by
      ext j; fin_cases j <;> simp [hS_apply]
    have hc0 := hIF'.pfaffianComponent_eq 1 hx
    have hc1 := hIF'.pfaffianComponent_eq 0 hx
    simp only [ω', pfaffianComponent_pfaffianFormOfComponents, Matrix.cons_val_zero,
      Matrix.cons_val_one, hS_invol x, partialDeriv_apply] at hc0 hc1
    ext v
    rw [oneForm_apply_eq_sum_pfaffianComponent, ContinuousAlternatingMap.smul_apply,
      oneForm_apply_eq_sum_pfaffianComponent, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [pfaffianComponent_differentialOneForm, hdψ, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, hSe0, hSe1, smul_eq_mul, hc0, hc1]
    ring
  · change pfaffianComponent ω 1 p ≠ 0 at hi
    exact exists_integrable_nhd_of_component_one_ne_zero hω hp hi

/-- Pullback integrability of a `2`-variable Pfaffian form to `n` variables: if on an open set
`W ⊆ EuclideanSpace ℝ (Fin n)`, `σ` and `lam` are smooth with `lam x ≠ 0` on `W`, `q` is smooth on
an open set `V ⊆ ℝ²` containing `(σ(x), x_k)` for every `x ∈ W`, and
`ω(x) = lam(x) • (dσ(x) + q(σ(x), x_k) • dx_k)` on `W`, then every `p ∈ W` admits an open
neighborhood `M ⊆ W` on which `ω` is integrable. -/
theorem integrableOn_pullback_two_var_form {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W)
    {σ lam : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ : ContDiffOn ℝ (⊤ : ℕ∞) σ W) (hlam : ContDiffOn ℝ (⊤ : ℕ∞) lam W)
    (hlam0 : ∀ x ∈ W, lam x ≠ 0)
    {k : Fin n} {V : Set (EuclideanSpace ℝ (Fin 2))} (hV : IsOpen V)
    {q : EuclideanSpace ℝ (Fin 2) → ℝ} (hq : ContDiffOn ℝ (⊤ : ℕ∞) q V)
    (hΦV : ∀ x ∈ W, WithLp.toLp 2 ![σ x, x k] ∈ V)
    (hω : ∀ x ∈ W, ω x = lam x • (TauCeti.differentialOneForm ℝ σ x +
      q (WithLp.toLp 2 ![σ x, x k]) • coordOneForm k))
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ W) :
    ∃ M ⊆ W, IsOpen M ∧ p ∈ M ∧ IsIntegrableOn ω M := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![σ x, x k]
  have hΦ_eq : Φ = fun x ↦ σ x • e₀ + (x k) • e₁ := by
    ext x j
    fin_cases j <;> simp [Φ, e₀, e₁]
  have hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ W := by
    rw [hΦ_eq]
    exact (hσ.smul contDiffOn_const).add
      ((coordProj n k).contDiff.contDiffOn.smul contDiffOn_const)
  let η : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ :=
    pfaffianFormOfComponents ![fun _ ↦ 1, q]
  have hη_pfaff : IsPfaffianFormOn η V := by
    rw [isPfaffianFormOn_iff_components]
    refine ⟨hV, fun j ↦ ?_⟩
    fin_cases j
    · change ContDiffOn ℝ (⊤ : ℕ∞) (pfaffianComponent η 0) V
      have hc : pfaffianComponent η 0 = fun _ ↦ 1 := by ext y; simp [η]
      rw [hc]
      exact contDiffOn_const
    · change ContDiffOn ℝ (⊤ : ℕ∞) (pfaffianComponent η 1) V
      have hc : pfaffianComponent η 1 = q := by ext y; simp [η]
      rwa [hc]
  have hη_ns : IsNonsingularOn η V :=
    isNonsingularOn_iff_exists_component_ne_zero.mpr fun y _ ↦ ⟨0, by simp [η]⟩
  obtain ⟨M₂, _, hM₂_open, hpM₂, hint₂⟩ :=
    ((isLocallyIntegrableOn_iff η V).mp (locallyIntegrableOn_fin_two hη_pfaff hη_ns)).2
      (Φ p) (hΦV p hp)
  obtain ⟨_, μ₂, ψ₂, hIF₂⟩ := (isIntegrableOn_iff η M₂).mp hint₂
  obtain ⟨hμ₂, hψ₂, hμ₂0, _⟩ := (isIntegratingFactorOn_iff η μ₂ ψ₂ M₂).mp hIF₂
  let M : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ W | Φ x ∈ M₂}
  have hM_open : IsOpen M := isOpen_iff_mem_nhds.mpr fun x hx ↦ by
    filter_upwards [hW.mem_nhds hx.1,
      (hΦ_smooth.continuousOn.continuousAt
        (hW.mem_nhds hx.1)).eventually (hM₂_open.mem_nhds hx.2)] with y hyW hyM₂
    exact ⟨hyW, hyM₂⟩
  have hMW : M ⊆ W := fun _ hx ↦ hx.1
  have hM_maps : MapsTo Φ M M₂ := fun _ hx ↦ hx.2
  refine ⟨M, hMW, hM_open, ⟨hp, hpM₂⟩, (isIntegrableOn_iff ω M).mpr
    ⟨hM_open, fun x ↦ lam x * μ₂ (Φ x), fun x ↦ ψ₂ (Φ x), ?_⟩⟩
  refine (isIntegratingFactorOn_iff ω _ _ M).mpr
    ⟨(hlam.mono hMW).mul (hμ₂.comp (hΦ_smooth.mono hMW) hM_maps),
     hψ₂.comp (hΦ_smooth.mono hMW) hM_maps,
     fun x hx ↦ mul_ne_zero (hlam0 x hx.1) (hμ₂0 (Φ x) hx.2), fun x hx ↦ ?_⟩
  have hσd : DifferentiableAt ℝ σ x :=
    (hσ.contDiffAt (hW.mem_nhds hx.1)).differentiableAt (by simp)
  have hψ₂d : DifferentiableAt ℝ ψ₂ (Φ x) :=
    (hψ₂.contDiffAt (hM₂_open.mem_nhds hx.2)).differentiableAt (by simp)
  have hdΦ : HasFDerivAt Φ
      ((fderiv ℝ σ x).smulRight e₀ + (coordProj n k).smulRight e₁) x := by
    rw [hΦ_eq]
    exact (hσd.hasFDerivAt.smul_const e₀).add ((coordProj n k).hasFDerivAt.smul_const e₁)
  have hdψ : fderiv ℝ (fun y ↦ ψ₂ (Φ y)) x =
      (fderiv ℝ ψ₂ (Φ x)).comp ((fderiv ℝ σ x).smulRight e₀ + (coordProj n k).smulRight e₁) :=
    (hψ₂d.hasFDerivAt.comp x hdΦ).fderiv
  have hc0 := hIF₂.pfaffianComponent_eq 0 hx.2
  have hc1 := hIF₂.pfaffianComponent_eq 1 hx.2
  simp only [η, pfaffianComponent_pfaffianFormOfComponents, Matrix.cons_val_zero,
    Matrix.cons_val_one, partialDeriv_apply] at hc0 hc1
  ext v
  rw [hω x hx.1]
  have harg : v = fun _ ↦ v 0 := by ext j; rw [Subsingleton.elim j 0]
  conv_lhs => rw [harg]
  conv_rhs => rw [harg]
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
    TauCeti.differentialOneForm_apply, coordOneForm_apply, hdψ, ContinuousLinearMap.comp_apply,
    add_apply, ContinuousLinearMap.smulRight_apply, coordProj_apply, map_add, map_smul,
    smul_eq_mul]
  calc
    lam x * ((fderiv ℝ σ x) (v 0) + q (WithLp.toLp 2 ![σ x, x k]) * v 0 k)
      = lam x * ((fderiv ℝ σ x) (v 0) * 1 + q (Φ x) * v 0 k) := by
          dsimp only [Φ]
          rw [mul_one]
    _ = lam x * ((fderiv ℝ σ x) (v 0) * (μ₂ (Φ x) * (fderiv ℝ ψ₂ (Φ x)) e₀) +
          (μ₂ (Φ x) * (fderiv ℝ ψ₂ (Φ x)) e₁) * v 0 k) := by rw [← hc0, ← hc1]
    _ = lam x * μ₂ (Φ x) *
          ((fderiv ℝ σ x) (v 0) * (fderiv ℝ ψ₂ (Φ x)) e₀ +
            v 0 k * (fderiv ℝ ψ₂ (Φ x)) e₁) := by ring

/-! ### Three-variable curl formulation, necessity, and Clairaut bridge -/

/-- Classical three-dimensional curl `∇ × F` on `EuclideanSpace ℝ (Fin 3)` with components
`(∂_2 F_3 - ∂_3 F_2, ∂_3 F_1 - ∂_1 F_3, ∂_1 F_2 - ∂_2 F_1)`. -/
noncomputable def curl3D
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![partialDeriv (fun y ↦ F y 2) 1 x - partialDeriv (fun y ↦ F y 1) 2 x,
      partialDeriv (fun y ↦ F y 0) 2 x - partialDeriv (fun y ↦ F y 2) 0 x,
      partialDeriv (fun y ↦ F y 1) 0 x - partialDeriv (fun y ↦ F y 0) 1 x]

theorem curl3D_def
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    curl3D F = fun x ↦ WithLp.toLp 2
      ![partialDeriv (fun y ↦ F y 2) 1 x - partialDeriv (fun y ↦ F y 1) 2 x,
        partialDeriv (fun y ↦ F y 0) 2 x - partialDeriv (fun y ↦ F y 2) 0 x,
        partialDeriv (fun y ↦ F y 1) 0 x - partialDeriv (fun y ↦ F y 0) 1 x] := by
  rfl

@[simp]
theorem curl3D_apply_zero
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    curl3D F x 0 = partialDeriv (fun y ↦ F y 2) 1 x - partialDeriv (fun y ↦ F y 1) 2 x := by
  rfl

@[simp]
theorem curl3D_apply_one
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    curl3D F x 1 = partialDeriv (fun y ↦ F y 0) 2 x - partialDeriv (fun y ↦ F y 2) 0 x := by
  rfl

@[simp]
theorem curl3D_apply_two
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    curl3D F x 2 = partialDeriv (fun y ↦ F y 1) 0 x - partialDeriv (fun y ↦ F y 0) 1 x := by
  rfl

private theorem curl3D_congr_of_eventuallyEq
    {F G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (h : F =ᶠ[𝓝 x] G) :
    curl3D F x = curl3D G x := by
  have hc : ∀ i : Fin 3, (fun y ↦ F y i) =ᶠ[𝓝 x] fun y ↦ G y i :=
    fun i ↦ h.mono fun _ hy ↦ congrArg (fun v ↦ v i) hy
  ext k
  fin_cases k
  · change curl3D F x 0 = curl3D G x 0
    simp only [curl3D_apply_zero, partialDeriv_apply, (hc 2).fderiv_eq, (hc 1).fderiv_eq]
  · change curl3D F x 1 = curl3D G x 1
    simp only [curl3D_apply_one, partialDeriv_apply, (hc 0).fderiv_eq, (hc 2).fderiv_eq]
  · change curl3D F x 2 = curl3D G x 2
    simp only [curl3D_apply_two, partialDeriv_apply, (hc 1).fderiv_eq, (hc 0).fderiv_eq]

/-- Schwarz's curl-of-gradient theorem: if `ψ` is `C²` at `x ∈ ℝ³`, the vector curl of its gradient
vector field `pfaffianVectorField (dψ)` vanishes at `x`. -/
theorem curl3D_gradient_eq_zero
    {ψ : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hψ : ContDiffAt ℝ 2 ψ x) :
    curl3D (pfaffianVectorField (TauCeti.differentialOneForm ℝ ψ)) x = 0 := by
  have hgrad : ∀ i : Fin 3,
      (fun y ↦ pfaffianVectorField (TauCeti.differentialOneForm ℝ ψ) y i) = partialDeriv ψ i := by
    intro i
    ext y
    simp
  ext k
  fin_cases k
  · change curl3D (pfaffianVectorField (TauCeti.differentialOneForm ℝ ψ)) x 0 = 0
    simp only [curl3D_apply_zero, hgrad, partialDeriv_comm hψ 2 1, sub_self]
  · change curl3D (pfaffianVectorField (TauCeti.differentialOneForm ℝ ψ)) x 1 = 0
    simp only [curl3D_apply_one, hgrad, partialDeriv_comm hψ 0 2, sub_self]
  · change curl3D (pfaffianVectorField (TauCeti.differentialOneForm ℝ ψ)) x 2 = 0
    simp only [curl3D_apply_two, hgrad, partialDeriv_comm hψ 1 0, sub_self]

/-- Any `3`-variable `1`-form `ω` on an open set `A ⊆ ℝ³` whose vector curl `∇ × F` is nonzero at
some point `x ∈ A` is an inexact differential on `A`. -/
theorem isInexactOn_of_curl3D_ne_zero
    {ω : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ}
    {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : IsOpen A)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ A)
    (hcurl : curl3D (pfaffianVectorField ω) x ≠ 0) :
    IsInexactOn ω A := by
  refine (isInexactOn_iff ω A).mpr ⟨hA, fun hexact ↦ hcurl ?_⟩
  obtain ⟨_, ξ, hξ, hωξ⟩ := (isExactOn_iff ω A).mp hexact
  have hev : pfaffianVectorField ω =ᶠ[𝓝 x]
      pfaffianVectorField (TauCeti.differentialOneForm ℝ ξ) := by
    filter_upwards [hA.mem_nhds hx] with y hy
    ext i
    simp [hωξ y hy]
  rw [curl3D_congr_of_eventuallyEq hev]
  exact curl3D_gradient_eq_zero ((hξ.contDiffAt (hA.mem_nhds hx)).of_le (by simp))

/-- Vector-calculus Leibniz rule `∇ × (g F) = g (∇ × F) + (∇g) × F` for a differentiable scalar
function `g` and differentiable vector field `F` at `x ∈ ℝ³`. -/
theorem curl3D_smul_eq
    {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hg : DifferentiableAt ℝ g x) (hF : DifferentiableAt ℝ F x) :
    curl3D (fun y ↦ g y • F y) x =
      g x • curl3D F x +
        WithLp.toLp 2
          (crossProduct (pfaffianVectorField (TauCeti.differentialOneForm ℝ g) x).ofLp
            (F x).ofLp) := by
  have hprod : ∀ i j : Fin 3,
      partialDeriv (fun y ↦ g y * F y i) j x =
        partialDeriv g j x * F x i + g x * partialDeriv (fun y ↦ F y i) j x := by
    intro i j
    have hFi : DifferentiableAt ℝ (fun y ↦ F y i) x :=
      (coordProj 3 i).differentiableAt.comp x hF
    rw [partialDeriv_apply, fderiv_fun_mul hg hFi]
    simp only [add_apply, smul_apply, smul_eq_mul, partialDeriv_apply]
    ring
  have hcross0 (u v : Fin 3 → ℝ) : crossProduct u v 0 = u 1 * v 2 - u 2 * v 1 := by
    simp [cross_apply]
  have hcross1 (u v : Fin 3 → ℝ) : crossProduct u v 1 = u 2 * v 0 - u 0 * v 2 := by
    simp [cross_apply]
  have hcross2 (u v : Fin 3 → ℝ) : crossProduct u v 2 = u 0 * v 1 - u 1 * v 0 := by
    simp [cross_apply]
  ext k
  fin_cases k
  · change curl3D (fun y ↦ g y • F y) x 0 =
      (g x • curl3D F x + WithLp.toLp 2 (crossProduct
        (pfaffianVectorField (TauCeti.differentialOneForm ℝ g) x).ofLp (F x).ofLp)) 0
    simp only [curl3D_apply_zero, PiLp.smul_apply, smul_eq_mul, hprod, PiLp.add_apply, hcross0,
      pfaffianVectorField_apply, pfaffianComponent_differentialOneForm, ← partialDeriv_apply]
    ring
  · change curl3D (fun y ↦ g y • F y) x 1 =
      (g x • curl3D F x + WithLp.toLp 2 (crossProduct
        (pfaffianVectorField (TauCeti.differentialOneForm ℝ g) x).ofLp (F x).ofLp)) 1
    simp only [curl3D_apply_one, PiLp.smul_apply, smul_eq_mul, hprod, PiLp.add_apply, hcross1,
      pfaffianVectorField_apply, pfaffianComponent_differentialOneForm, ← partialDeriv_apply]
    ring
  · change curl3D (fun y ↦ g y • F y) x 2 =
      (g x • curl3D F x + WithLp.toLp 2 (crossProduct
        (pfaffianVectorField (TauCeti.differentialOneForm ℝ g) x).ofLp (F x).ofLp)) 2
    simp only [curl3D_apply_two, PiLp.smul_apply, smul_eq_mul, hprod, PiLp.add_apply, hcross2,
      pfaffianVectorField_apply, pfaffianComponent_differentialOneForm, ← partialDeriv_apply]
    ring

/-- Vector-calculus necessary condition `F(x) · (∇ × F)(x) = 0` at every point `x` of an open set
`A ⊆ ℝ³` on which `ω` is integrable, proved via `∇ × (μ⁻¹ F) = ∇ × (∇ψ) = 0`. -/
theorem inner_pfaffianVectorField_curl3D_eq_zero_of_isIntegrableOn
    {ω : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ}
    {A : Set (EuclideanSpace ℝ (Fin 3))} (h : IsIntegrableOn ω A)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ A) :
    inner ℝ (pfaffianVectorField ω x) (curl3D (pfaffianVectorField ω) x) = 0 := by
  obtain ⟨hA, μ, ψ, hIF⟩ := (isIntegrableOn_iff ω A).mp h
  obtain ⟨hμ, hψ, hμ0, _⟩ := (isIntegratingFactorOn_iff ω μ ψ A).mp hIF
  have hAnhds : A ∈ 𝓝 x := hA.mem_nhds hx
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := integratingFactor μ
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := pfaffianVectorField ω
  have hg_diff : DifferentiableAt ℝ g x := by
    dsimp only [g]
    rw [integratingFactor_def]
    exact ((hμ.contDiffAt hAnhds).inv (hμ0 x hx)).differentiableAt (by simp)
  have hev_F : F =ᶠ[𝓝 x] fun y ↦ μ y • pfaffianVectorField (TauCeti.differentialOneForm ℝ ψ) y := by
    filter_upwards [hAnhds] with y hy
    ext i
    simp only [F, PiLp.smul_apply, smul_eq_mul, pfaffianVectorField_apply]
    rw [hIF.pfaffianComponent_eq i hy, pfaffianComponent_differentialOneForm, partialDeriv_apply]
  have hgrad_smooth : ContDiffAt ℝ (⊤ : ℕ∞)
      (pfaffianVectorField (TauCeti.differentialOneForm ℝ ψ)) x := by
    rw [contDiffAt_piLp]
    intro i
    have hi : (fun y ↦ pfaffianVectorField (TauCeti.differentialOneForm ℝ ψ) y i) =
        partialDeriv ψ i := by
      ext y
      simp
    rw [hi]
    exact (contDiffOn_partialDeriv hA hψ i).contDiffAt hAnhds
  have hF_diff : DifferentiableAt ℝ F x :=
    (((hμ.contDiffAt hAnhds).differentiableAt (by simp)).smul
      (hgrad_smooth.differentiableAt (by simp))).congr_of_eventuallyEq hev_F
  have hev_prod : (fun y ↦ g y • F y) =ᶠ[𝓝 x]
      pfaffianVectorField (TauCeti.differentialOneForm ℝ ψ) := by
    filter_upwards [hAnhds] with y hy
    ext i
    have hsmul := congrArg (fun α ↦ α (fun _ ↦ EuclideanSpace.single i 1))
      (hIF.integratingFactor_smul_eq hy)
    simpa [g, F, pfaffianVectorField_apply] using hsmul
  have hcurl0 : curl3D (fun y ↦ g y • F y) x = 0 := by
    rw [curl3D_congr_of_eventuallyEq hev_prod]
    exact curl3D_gradient_eq_zero ((hψ.contDiffAt hAnhds).of_le (by simp))
  rw [curl3D_smul_eq hg_diff hF_diff] at hcurl0
  have hinner0 : inner ℝ (F x)
      (g x • curl3D F x +
        WithLp.toLp 2
          (crossProduct (pfaffianVectorField (TauCeti.differentialOneForm ℝ g) x).ofLp
            (F x).ofLp)) = 0 := by
    rw [hcurl0, inner_zero_right]
  rw [inner_add_right, inner_smul_right] at hinner0
  have horth : inner ℝ (F x)
      (WithLp.toLp 2
        (crossProduct (pfaffianVectorField (TauCeti.differentialOneForm ℝ g) x).ofLp
          (F x).ofLp)) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm]
  rw [horth, add_zero] at hinner0
  have hg_ne : g x ≠ 0 := by
    dsimp only [g]
    rw [integratingFactor_apply]
    exact inv_ne_zero (hμ0 x hx)
  exact (mul_eq_zero.mp hinner0).resolve_left hg_ne

/-- Vector-calculus necessary condition `F(x) · (∇ × F)(x) = 0` on any open set `B ⊆ ℝ³` on which
`ω` is locally integrable. -/
theorem inner_pfaffianVectorField_curl3D_eq_zero_of_isLocallyIntegrableOn
    {ω : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ}
    {B : Set (EuclideanSpace ℝ (Fin 3))} (h : IsLocallyIntegrableOn ω B)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ B) :
    inner ℝ (pfaffianVectorField ω x) (curl3D (pfaffianVectorField ω) x) = 0 := by
  obtain ⟨M, _, _, hxM, hintM⟩ := ((isLocallyIntegrableOn_iff ω B).mp h).2 x hx
  exact inner_pfaffianVectorField_curl3D_eq_zero_of_isIntegrableOn hintM hxM

/-- Exact algebraic identity `F(x) · (∇ × F)(x) = ℜ_{012}(x)` equating the three-variable scalar
triple curl product with Clairaut's expression `clairautTerm ω 0 1 2 x`. -/
theorem inner_pfaffianVectorField_curl3D_eq_clairautTerm
    (ω : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (pfaffianVectorField ω x) (curl3D (pfaffianVectorField ω) x) =
      clairautTerm ω 0 1 2 x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, clairautTerm_apply]
  simp only [dotProduct, Fin.sum_univ_three, star_trivial, curl3D_apply_zero, curl3D_apply_one,
    curl3D_apply_two, pfaffianVectorField_apply]
  ring

/-- In three variables, all `27` Clairaut quantities `ℜ_{ijk}(x)` vanish if and only if
`F(x) · (∇ × F)(x) = 0`. -/
theorem forall_clairautTerm_fin_three_eq_zero_iff
    (ω : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (∀ i j k : Fin 3, clairautTerm ω i j k x = 0) ↔
      inner ℝ (pfaffianVectorField ω x) (curl3D (pfaffianVectorField ω) x) = 0 := by
  rw [inner_pfaffianVectorField_curl3D_eq_clairautTerm]
  constructor
  · exact fun h ↦ h 0 1 2
  · intro h012 i j k
    simp [clairautTerm_apply] at h012
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [clairautTerm_apply] <;> linarith

/-- **Theorem 2 (`arXiv:2110.08337v3`, Theorem 2)**: a smooth pointwise non-singular Pfaffian
`1`-form `ω` in three variables on an open set `B ⊆ ℝ³` is locally integrable on `B` if and only
if `F(x) · (∇ × F)(x) = 0` at every `x ∈ B`. -/
theorem locallyIntegrableOn_fin_three_iff
    {ω : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ}
    {B : Set (EuclideanSpace ℝ (Fin 3))}
    (hω : IsPfaffianFormOn ω B) (hns : IsNonsingularOn ω B) :
    IsLocallyIntegrableOn ω B ↔
      ∀ x ∈ B, inner ℝ (pfaffianVectorField ω x) (curl3D (pfaffianVectorField ω) x) = 0 := by
  rw [locallyIntegrableOn_iff_clairautTerm_eq_zero hω hns]
  refine forall₂_congr fun x _ ↦ ?_
  exact forall_clairautTerm_fin_three_eq_zero_iff ω x

/-! ### Singular polynomial counterexamples under `IsNotIdenticallyNullOn` -/

/-- Planar rotation `1`-form `-x_2 dx_1 + x_1 dx_2` on `ℝ²`, smooth and non-identically null on `ℝ²`
with an isolated zero at the origin. -/
private noncomputable def planarRotationForm2 :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ :=
  pfaffianFormOfComponents ![fun x ↦ -x 1, fun x ↦ x 0]

private theorem not_isIntegrableOn_planarRotationForm_of_zero_mem
    {M : Set (EuclideanSpace ℝ (Fin 2))} (h0M : (0 : EuclideanSpace ℝ (Fin 2)) ∈ M) :
    ¬ IsIntegrableOn planarRotationForm2 M := by
  intro hint
  obtain ⟨hMopen, μ, ψ, hIF⟩ := (isIntegrableOn_iff planarRotationForm2 M).mp hint
  obtain ⟨hμ, hψ, hμ0, _⟩ := (isIntegratingFactorOn_iff _ μ ψ M).mp hIF
  have hMnhds : M ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 2)) := hMopen.mem_nhds h0M
  have hμAt : ContDiffAt ℝ (⊤ : ℕ∞) μ 0 := hμ.contDiffAt hMnhds
  have hψAt : ContDiffAt ℝ (⊤ : ℕ∞) ψ 0 := hψ.contDiffAt hMnhds
  have hμ0_ne : μ 0 ≠ 0 := hμ0 0 h0M
  have heq0 : ∀ x ∈ M, -x 1 = μ x * partialDeriv ψ 0 x := by
    intro x hx
    simpa [planarRotationForm2] using hIF.pfaffianComponent_eq 0 hx
  have heq1 : ∀ x ∈ M, x 0 = μ x * partialDeriv ψ 1 x := by
    intro x hx
    simpa [planarRotationForm2] using hIF.pfaffianComponent_eq 1 hx
  have hdψ0_zero : partialDeriv ψ 0 0 = 0 := by
    have h := heq0 0 h0M
    simp only [PiLp.zero_apply, neg_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hμ0_ne
  have hdψ1_zero : partialDeriv ψ 1 0 = 0 := by
    have h := heq1 0 h0M
    simp only [PiLp.zero_apply] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hμ0_ne
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let ev (k : Fin 2) : (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)
  have hdfψ : DifferentiableAt ℝ (fderiv ℝ ψ) 0 :=
    (hψAt.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hμd : DifferentiableAt ℝ μ 0 := hμAt.differentiableAt (by simp)
  -- Differentiate -t = μ(t e₁) * ∂_0 ψ(t e₁) at t = 0
  have hl1 : HasDerivAt (fun t : ℝ ↦ t • e₁) e₁ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const e₁
  have hg1 : HasDerivAt (fun t : ℝ ↦ partialDeriv ψ 0 (t • e₁))
      (fderiv ℝ (fderiv ℝ ψ) 0 e₁ e₀) 0 := by
    have hp : HasFDerivAt (partialDeriv ψ 0) ((ev 0).comp (fderiv ℝ (fderiv ℝ ψ) 0)) 0 := by
      rw [partialDeriv_def]
      exact (ev 0).hasFDerivAt.comp 0 hdfψ.hasFDerivAt
    have hd : HasDerivAt (fun t : ℝ ↦ partialDeriv ψ 0 (t • e₁))
        (((ev 0).comp (fderiv ℝ (fderiv ℝ ψ) 0)) e₁) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq 0 hp hl1 (by simp)
    exact hd
  have hμ1 : HasDerivAt (fun t : ℝ ↦ μ (t • e₁)) (fderiv ℝ μ 0 e₁) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0 hμd.hasFDerivAt hl1 (by simp)
  have hprod1 : HasDerivAt (fun t : ℝ ↦ μ (t • e₁) * partialDeriv ψ 0 (t • e₁))
      (μ 0 * fderiv ℝ (fderiv ℝ ψ) 0 e₁ e₀) 0 := by
    have hm := hμ1.mul hg1
    rw [zero_smul, hdψ0_zero, mul_zero, zero_add] at hm
    exact hm
  have hev1 : (fun t : ℝ ↦ μ (t • e₁) * partialDeriv ψ 0 (t • e₁)) =ᶠ[𝓝 0] fun t ↦ -t := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t • e₁) 0 := hl1.continuousAt
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), t • e₁ ∈ M :=
      hcont.eventually (by simpa using hMnhds)
    filter_upwards [hmem] with t ht
    simpa [e₁] using (heq0 (t • e₁) ht).symm
  have hval1 : μ 0 * fderiv ℝ (fderiv ℝ ψ) 0 e₁ e₀ = -1 :=
    (hprod1.congr_of_eventuallyEq hev1.symm).unique (hasDerivAt_id' (0 : ℝ)).neg
  -- Differentiate t = μ(t e₀) * ∂_1 ψ(t e₀) at t = 0
  have hl0 : HasDerivAt (fun t : ℝ ↦ t • e₀) e₀ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const e₀
  have hg0 : HasDerivAt (fun t : ℝ ↦ partialDeriv ψ 1 (t • e₀))
      (fderiv ℝ (fderiv ℝ ψ) 0 e₀ e₁) 0 := by
    have hp : HasFDerivAt (partialDeriv ψ 1) ((ev 1).comp (fderiv ℝ (fderiv ℝ ψ) 0)) 0 := by
      rw [partialDeriv_def]
      exact (ev 1).hasFDerivAt.comp 0 hdfψ.hasFDerivAt
    have hd : HasDerivAt (fun t : ℝ ↦ partialDeriv ψ 1 (t • e₀))
        (((ev 1).comp (fderiv ℝ (fderiv ℝ ψ) 0)) e₀) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq 0 hp hl0 (by simp)
    exact hd
  have hμ0_d : HasDerivAt (fun t : ℝ ↦ μ (t • e₀)) (fderiv ℝ μ 0 e₀) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0 hμd.hasFDerivAt hl0 (by simp)
  have hprod0 : HasDerivAt (fun t : ℝ ↦ μ (t • e₀) * partialDeriv ψ 1 (t • e₀))
      (μ 0 * fderiv ℝ (fderiv ℝ ψ) 0 e₀ e₁) 0 := by
    have hm := hμ0_d.mul hg0
    rw [zero_smul, hdψ1_zero, mul_zero, zero_add] at hm
    exact hm
  have hev0 : (fun t : ℝ ↦ μ (t • e₀) * partialDeriv ψ 1 (t • e₀)) =ᶠ[𝓝 0] fun t ↦ t := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t • e₀) 0 := hl0.continuousAt
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), t • e₀ ∈ M :=
      hcont.eventually (by simpa using hMnhds)
    filter_upwards [hmem] with t ht
    simpa [e₀] using (heq1 (t • e₀) ht).symm
  have hval0 : μ 0 * fderiv ℝ (fderiv ℝ ψ) 0 e₀ e₁ = 1 :=
    (hprod0.congr_of_eventuallyEq hev0.symm).unique (hasDerivAt_id' (0 : ℝ))
  have hsymm : fderiv ℝ (fderiv ℝ ψ) 0 e₁ e₀ = fderiv ℝ (fderiv ℝ ψ) 0 e₀ e₁ :=
    (hψAt.isSymmSndFDerivAt (by simp)).eq e₁ e₀
  rw [hsymm] at hval1
  linarith

/-- Polynomial counterexample in two variables: there exists a smooth `1`-form on `ℝ²` that is not
identically null on `ℝ²` yet fails to be locally integrable on `ℝ²` (demonstrating that pointwise
non-singularity `IsNonsingularOn` cannot be weakened to `IsNotIdenticallyNullOn`). -/
theorem counterexample_two_vars_notIdenticallyNull :
    ∃ ω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ,
      IsPfaffianFormOn ω univ ∧ IsNotIdenticallyNullOn ω univ ∧ ¬ IsLocallyIntegrableOn ω univ := by
  refine ⟨planarRotationForm2, ?_, ?_, ?_⟩
  · rw [isPfaffianFormOn_iff_components]
    refine ⟨isOpen_univ, fun i ↦ ?_⟩
    fin_cases i
    · change ContDiffOn ℝ (⊤ : ℕ∞) (pfaffianComponent planarRotationForm2 0) univ
      have hc : pfaffianComponent planarRotationForm2 0 = fun x ↦ -x 1 := by
        ext x; simp [planarRotationForm2]
      rw [hc]
      exact (coordProj 2 1).contDiff.neg.contDiffOn
    · change ContDiffOn ℝ (⊤ : ℕ∞) (pfaffianComponent planarRotationForm2 1) univ
      have hc : pfaffianComponent planarRotationForm2 1 = fun x ↦ x 0 := by
        ext x; simp [planarRotationForm2]
      rw [hc]
      exact (coordProj 2 0).contDiff.contDiffOn
  · refine (isNotIdenticallyNullOn_iff planarRotationForm2 univ).mpr
      ⟨EuclideanSpace.single 0 1, mem_univ _, fun h0 ↦ ?_⟩
    have hc : pfaffianComponent planarRotationForm2 1 (EuclideanSpace.single 0 1) = 1 := by
      simp [planarRotationForm2]
    rw [pfaffianComponent_apply, h0] at hc
    norm_num at hc
  · intro hloc
    obtain ⟨M, _, _, h0M, hintM⟩ :=
      ((isLocallyIntegrableOn_iff planarRotationForm2 univ).mp hloc).2 0 (mem_univ 0)
    exact not_isIntegrableOn_planarRotationForm_of_zero_mem h0M hintM

/-- Polynomial counterexample in three variables: there exists a smooth `1`-form on `ℝ³` that is not
identically null on `ℝ³` and satisfies `F(x) · (∇ × F)(x) = 0` everywhere on `ℝ³`, yet fails to be
locally integrable on `ℝ³`. -/
theorem counterexample_three_vars_notIdenticallyNull :
    ∃ ω : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ,
      IsPfaffianFormOn ω univ ∧ IsNotIdenticallyNullOn ω univ ∧
        (∀ x : EuclideanSpace ℝ (Fin 3),
          inner ℝ (pfaffianVectorField ω x) (curl3D (pfaffianVectorField ω) x) = 0) ∧
        ¬ IsLocallyIntegrableOn ω univ := by
  let ω₃ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ :=
    pfaffianFormOfComponents ![fun x ↦ -x 1, fun x ↦ x 0, fun _ ↦ 0]
  have hc0 : pfaffianComponent ω₃ 0 = fun x ↦ -x 1 := by ext x; simp [ω₃]
  have hc1 : pfaffianComponent ω₃ 1 = fun x ↦ x 0 := by ext x; simp [ω₃]
  have hc2 : pfaffianComponent ω₃ 2 = fun _ ↦ 0 := by ext x; simp [ω₃]
  refine ⟨ω₃, ?_, ?_, ?_, ?_⟩
  · rw [isPfaffianFormOn_iff_components]
    refine ⟨isOpen_univ, fun i ↦ ?_⟩
    fin_cases i
    · change ContDiffOn ℝ (⊤ : ℕ∞) (pfaffianComponent ω₃ 0) univ
      rw [hc0]; exact (coordProj 3 1).contDiff.neg.contDiffOn
    · change ContDiffOn ℝ (⊤ : ℕ∞) (pfaffianComponent ω₃ 1) univ
      rw [hc1]; exact (coordProj 3 0).contDiff.contDiffOn
    · change ContDiffOn ℝ (⊤ : ℕ∞) (pfaffianComponent ω₃ 2) univ
      rw [hc2]; exact contDiffOn_const
  · refine (isNotIdenticallyNullOn_iff ω₃ univ).mpr
      ⟨EuclideanSpace.single 0 1, mem_univ _, fun h0 ↦ ?_⟩
    have h1 : pfaffianComponent ω₃ 1 (EuclideanSpace.single 0 1) = 1 := by
      rw [hc1]
      simp
    rw [pfaffianComponent_apply, h0] at h1
    norm_num at h1
  · intro x
    rw [inner_pfaffianVectorField_curl3D_eq_clairautTerm, clairautTerm_apply, hc0, hc1, hc2]
    have hp02 : partialDeriv (fun y : EuclideanSpace ℝ (Fin 3) ↦ -y 1) 2 x = 0 := by
      have h : (fun y : EuclideanSpace ℝ (Fin 3) ↦ -y 1) = fun y ↦ -(coordProj 3 1 y) := rfl
      rw [h, partialDeriv_apply, ((coordProj 3 1).hasFDerivAt.fun_neg).fderiv]
      simp
    have hp12 : partialDeriv (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) 2 x = 0 := by
      have h : (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) = coordProj 3 0 := rfl
      rw [h, partialDeriv_apply, (coordProj 3 0).hasFDerivAt.fderiv]
      simp
    have hp20 : partialDeriv (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) 0 x = 0 := by
      simp [partialDeriv_apply]
    have hp21 : partialDeriv (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) 1 x = 0 := by
      simp [partialDeriv_apply]
    rw [hp02, hp12, hp20, hp21]
    simp
  · intro hloc
    obtain ⟨M₃, _, hM₃_open, h0M₃, hint₃⟩ :=
      ((isLocallyIntegrableOn_iff ω₃ univ).mp hloc).2 0 (mem_univ 0)
    obtain ⟨_, μ₃, ψ₃, hIF₃⟩ := (isIntegrableOn_iff ω₃ M₃).mp hint₃
    obtain ⟨hμ₃, hψ₃, hμ₃0, _⟩ := (isIntegratingFactorOn_iff ω₃ μ₃ ψ₃ M₃).mp hIF₃
    let ι : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (coordProj 2 0).smulRight (EuclideanSpace.single 0 1) +
        (coordProj 2 1).smulRight (EuclideanSpace.single 1 1)
    let M₂ : Set (EuclideanSpace ℝ (Fin 2)) := ι ⁻¹' M₃
    have hM₂_open : IsOpen M₂ := hM₃_open.preimage ι.continuous
    have h0M₂ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ M₂ := by simpa [M₂] using h0M₃
    refine not_isIntegrableOn_planarRotationForm_of_zero_mem h0M₂
      ((isIntegrableOn_iff planarRotationForm2 M₂).mpr
        ⟨hM₂_open, fun y ↦ μ₃ (ι y), fun y ↦ ψ₃ (ι y), ?_⟩)
    refine (isIntegratingFactorOn_iff planarRotationForm2 _ _ M₂).mpr
      ⟨hμ₃.comp ι.contDiff.contDiffOn fun _ hx ↦ hx,
       hψ₃.comp ι.contDiff.contDiffOn fun _ hx ↦ hx,
       fun y hy ↦ hμ₃0 (ι y) hy, fun y hy ↦ ?_⟩
    have hψ₃d : DifferentiableAt ℝ ψ₃ (ι y) :=
      (hψ₃.contDiffAt (hM₃_open.mem_nhds hy)).differentiableAt (by simp)
    have hd : fderiv ℝ (fun z ↦ ψ₃ (ι z)) y = (fderiv ℝ ψ₃ (ι y)).comp ι :=
      (hψ₃d.hasFDerivAt.comp y ι.hasFDerivAt).fderiv
    have hι0 : ι (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
      ext j; fin_cases j <;> simp [ι]
    have hι1 : ι (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 := by
      ext j; fin_cases j <;> simp [ι]
    have he0 := hIF₃.pfaffianComponent_eq 0 hy
    have he1 := hIF₃.pfaffianComponent_eq 1 hy
    rw [hc0] at he0
    rw [hc1] at he1
    dsimp only at he0 he1
    have hiy0 : (ι y) 0 = y 0 := by simp [ι]
    have hiy1 : (ι y) 1 = y 1 := by simp [ι]
    rw [hiy1] at he0
    rw [hiy0] at he1
    simp only [partialDeriv_apply] at he0 he1
    ext v
    rw [oneForm_apply_eq_sum_pfaffianComponent, ContinuousAlternatingMap.smul_apply,
      oneForm_apply_eq_sum_pfaffianComponent, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [planarRotationForm2, pfaffianComponent_pfaffianFormOfComponents,
      Matrix.cons_val_zero, Matrix.cons_val_one, pfaffianComponent_differentialOneForm, hd,
      ContinuousLinearMap.comp_apply, hι0, hι1, smul_eq_mul, he0, he1]
    ring

end Papers.arxiv_2110_08337
