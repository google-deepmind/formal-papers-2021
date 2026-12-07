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

public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Papers.arxiv_2110_08337.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.ODE.Frobenius

/-!
# Clairaut's Integrability Condition and Local Sufficiency on `ℝⁿ`

This module formalizes Section 2.2 of `arXiv:2110.08337v3` on Clairaut's three-index integrability
quantity `ℜ_{ijk}` for Pfaffian `1`-forms on open subsets of `EuclideanSpace ℝ (Fin n)`, under
standard Lean axioms:

1. **Necessity (Lemma 1)**: if `ω` is integrable on an open set `A` (or locally integrable on `B`),
   then `clairautTerm ω i j k x = 0` for all `x` and all `i, j, k : Fin n`.
2. **Coordinate-change invariance (Lemma 2)**: pullback of `1`-forms along `C²` maps transforms
   `clairautTerm` trilinearly via the Jacobian partial derivatives, preserving `ℜ_{ijk} = 0`.
3. **Local sufficiency (Theorem 3)**: if `ω` is a smooth pointwise non-singular Pfaffian form on an
   open set `B` with `clairautTerm ω i j k x = 0` on `B`, then around every `p ∈ B` there exists a
   smooth Frobenius plaque chart straightening `ω` to `μ dψ`, so `ω` is locally integrable on `B`.
4. **Singular-point counterexample**: the polynomial `1`-form `ω = -x_1 dx_0 + x_0 dx_1` on `ℝ²`
   satisfies `clairautTerm = 0` everywhere and `IsNotIdenticallyNullOn`, yet is not locally
   integrable around the origin.

## Main declarations

* `Papers.«arxiv-2110.08337».IsIntegratingFactorOn.partialDeriv_pfaffianComponent_sub`: curl
  identity `∂_i F_j - ∂_j F_i = μ F_i ∂_j(μ⁻¹) - μ F_j ∂_i(μ⁻¹)` for an integrating factor pair.
* `Papers.«arxiv-2110.08337».clairautTerm_eq_zero_of_isIntegrableOn` /
  `clairautTerm_eq_zero_of_isLocallyIntegrableOn`: necessity of `ℜ_{ijk} = 0`.
* `Papers.«arxiv-2110.08337».pullbackPfaffianForm`: pullback `Φ^* ω` of a `1`-form on `ℝⁿ`.
* `Papers.«arxiv-2110.08337».pfaffianComponent_pullbackPfaffianForm` /
  `clairautTerm_pullbackPfaffianForm`: coordinate transformation of components and `ℜ_{ijk}`.
* `Papers.«arxiv-2110.08337».clairautTerm_pullbackPfaffianForm_eq_zero` /
  `forall_clairautTerm_pullback_eq_zero_iff`: change-of-variables invariance of `ℜ_{ijk} = 0`.
* `Papers.«arxiv-2110.08337».clairautTerm_straightened_quotient_deriv_eq_zero`: two-variable
  quotient reduction `∂_i(F_k / λ) = 0` when `F_i = 0` off `{s, k}`.
* `Papers.«arxiv-2110.08337».exists_frobenius_plaque_chart`: local smooth Frobenius plaque chart
  around any non-singular point where `ℜ_{ijk} = 0`.
* `Papers.«arxiv-2110.08337».locallyIntegrableOn_of_clairautTerm_eq_zero` /
  `locallyIntegrableOn_iff_clairautTerm_eq_zero`: sufficiency and full local characterization.
* `Papers.«arxiv-2110.08337».planarRotationForm` /
  `counterexample_clairaut_sufficiency_notIdenticallyNull`: polynomial counterexample under
  `IsNotIdenticallyNullOn` alone.

## Source correspondence

* `arXiv:2110.08337v3`, Lemma 1 (`main.tex:215-267`, Eqs. 13–17):
  `IsIntegratingFactorOn.partialDeriv_pfaffianComponent_sub`,
  `clairautTerm_eq_zero_of_isIntegrableOn`, `clairautTerm_eq_zero_of_isLocallyIntegrableOn`.
* `arXiv:2110.08337v3`, Lemma 2 (`main.tex:270-315`, Eqs. 18–23):
  `pullbackPfaffianForm`, `pfaffianComponent_pullbackPfaffianForm`,
  `clairautTerm_pullbackPfaffianForm`, `clairautTerm_pullbackPfaffianForm_eq_zero`,
  `forall_clairautTerm_pullback_eq_zero_iff`.
* `arXiv:2110.08337v3`, Theorem 3 (`main.tex:317-373`, Eqs. 24–30):
  `clairautTerm_straightened_quotient_deriv_eq_zero`, `exists_frobenius_plaque_chart`,
  `locallyIntegrableOn_of_clairautTerm_eq_zero`, `locallyIntegrableOn_iff_clairautTerm_eq_zero`.

## Formalization notes

Theorem 3 requires pointwise non-singularity (`IsNonsingularOn ω B`): around a zero of `ω`, no
coordinate component `F_k` is invertible, and
`counterexample_clairaut_sufficiency_notIdenticallyNull` exhibits `ω = -x_1 dx_0 + x_0 dx_1` on
`ℝ²` with `ℜ_{ijk} = 0` everywhere and `IsNotIdenticallyNullOn ω Set.univ` but
`¬ IsLocallyIntegrableOn ω Set.univ`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2110_08337

open Set Filter Topology

/-! ### Local germ and calculus helpers -/

private theorem partialDeriv_congr_of_eventuallyEq {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : f =ᶠ[𝓝 x] g) (i : Fin n) :
    partialDeriv f i x = partialDeriv g i x := by
  simp only [partialDeriv_apply, h.fderiv_eq]

private theorem clairautTerm_congr_of_eventuallyEq {n : ℕ}
    {ω₁ ω₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : ω₁ =ᶠ[𝓝 x] ω₂) (i j k : Fin n) :
    clairautTerm ω₁ i j k x = clairautTerm ω₂ i j k x := by
  have hcomp : ∀ a : Fin n, pfaffianComponent ω₁ a =ᶠ[𝓝 x] pfaffianComponent ω₂ a := fun a ↦
    h.mono fun y hy ↦ by simp [pfaffianComponent_apply, hy]
  have hself : ω₁ x = ω₂ x := h.eq_of_nhds
  simp only [clairautTerm_apply, pfaffianComponent_apply, hself,
    partialDeriv_congr_of_eventuallyEq (hcomp i),
    partialDeriv_congr_of_eventuallyEq (hcomp j),
    partialDeriv_congr_of_eventuallyEq (hcomp k)]

private theorem fderiv_partialDeriv_apply {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hψ : DifferentiableAt ℝ (fderiv ℝ ψ) x) (i j : Fin n) :
    partialDeriv (partialDeriv ψ i) j x =
      fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
  let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
  have hev : HasFDerivAt (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single i 1))
      (ev.comp (fderiv ℝ (fderiv ℝ ψ) x)) x :=
    ev.hasFDerivAt.comp x hψ.hasFDerivAt
  rw [partialDeriv_apply, partialDeriv_def ψ i, hev.fderiv]
  rfl

private theorem partialDeriv_div {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hg0 : g x ≠ 0) (i : Fin n) :
    partialDeriv (fun y ↦ f y / g y) i x =
      (partialDeriv f i x * g x - f x * partialDeriv g i x) / (g x) ^ 2 := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) (-(g x ^ 2)⁻¹ • fderiv ℝ g x) x :=
    (hasDerivAt_inv hg0).comp_hasFDerivAt x hg.hasFDerivAt
  have hdiv : HasFDerivAt (fun y ↦ f y / g y)
      (f x • (-(g x ^ 2)⁻¹ • fderiv ℝ g x) + (g x)⁻¹ • fderiv ℝ f x) x := by
    simpa only [div_eq_mul_inv] using hf.hasFDerivAt.fun_mul hinv
  rw [partialDeriv_apply, hdiv.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ← partialDeriv_apply]
  field_simp [hg0]
  ring

private theorem partialDeriv_neg {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv (fun y ↦ -f y) i x = -partialDeriv f i x := by
  rw [partialDeriv_apply]
  change fderiv ℝ (-f) x (EuclideanSpace.single i 1) = -partialDeriv f i x
  rw [fderiv_neg, neg_apply, partialDeriv_apply]

/-! ### Necessity of `ℜ_{ijk} = 0` -/

/-- Curl identity for the coordinate components of `ω` under an integrating factor pair `(μ, ψ)`
on an open set `A`:
`∂_i F_j - ∂_j F_i = μ F_i ∂_j(μ⁻¹) - μ F_j ∂_i(μ⁻¹)`. -/
theorem IsIntegratingFactorOn.partialDeriv_pfaffianComponent_sub {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {μ ψ : EuclideanSpace ℝ (Fin n) → ℝ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsIntegratingFactorOn ω μ ψ A) (hA : IsOpen A)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ A) (i j : Fin n) :
    partialDeriv (pfaffianComponent ω j) i x - partialDeriv (pfaffianComponent ω i) j x =
      μ x * pfaffianComponent ω i x * partialDeriv (integratingFactor μ) j x -
        μ x * pfaffianComponent ω j x * partialDeriv (integratingFactor μ) i x := by
  obtain ⟨hμ, hψ, hμ0, _⟩ := (isIntegratingFactorOn_iff ω μ ψ A).mp h
  have hAnhds : A ∈ 𝓝 x := hA.mem_nhds hx
  have hμAt : ContDiffAt ℝ (⊤ : ℕ∞) μ x := hμ.contDiffAt hAnhds
  have hψAt : ContDiffAt ℝ (⊤ : ℕ∞) ψ x := hψ.contDiffAt hAnhds
  have hμx : μ x ≠ 0 := hμ0 x hx
  have hfderivψ : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψAt.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hdψ : ∀ a : Fin n, DifferentiableAt ℝ (partialDeriv ψ a) x := fun a ↦ by
    rw [partialDeriv_def]
    let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a 1)
    exact ev.differentiableAt.comp x hfderivψ
  have hFeq : ∀ a : Fin n,
      pfaffianComponent ω a =ᶠ[𝓝 x] fun y ↦ μ y * partialDeriv ψ a y := fun a ↦ by
    filter_upwards [hAnhds] with y hy
    exact h.pfaffianComponent_eq a hy
  have hdF : ∀ a : Fin n, DifferentiableAt ℝ (pfaffianComponent ω a) x := fun a ↦
    (hμAt.differentiableAt (by simp) |>.mul (hdψ a)).congr_of_eventuallyEq (hFeq a)
  have hdInv : DifferentiableAt ℝ (integratingFactor μ) x := by
    rw [integratingFactor_def]
    exact (hμAt.differentiableAt (by simp)).inv hμx
  have hψeq : ∀ a : Fin n,
      partialDeriv ψ a =ᶠ[𝓝 x] fun y ↦ integratingFactor μ y * pfaffianComponent ω a y :=
    fun a ↦ by
      filter_upwards [hAnhds] with y hy
      rw [h.pfaffianComponent_eq a hy, integratingFactor_apply,
        ← mul_assoc, inv_mul_cancel₀ (hμ0 y hy), one_mul]
  have hexpand : ∀ a b : Fin n,
      fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) =
        partialDeriv (integratingFactor μ) b x * pfaffianComponent ω a x +
          (μ x)⁻¹ * partialDeriv (pfaffianComponent ω a) b x := fun a b ↦ by
    rw [← fderiv_partialDeriv_apply hfderivψ a b,
      partialDeriv_congr_of_eventuallyEq (hψeq a) b, partialDeriv_apply,
      fderiv_fun_mul hdInv (hdF a)]
    simp only [add_apply, smul_apply, smul_eq_mul, integratingFactor_apply, partialDeriv_apply]
    ring
  have hsymm :
      fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) :=
    (hψAt.isSymmSndFDerivAt (by simp)).eq
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [hexpand j i, hexpand i j] at hsymm
  have h1 := congr_arg (fun t ↦ μ x * t) hsymm
  have hμinv : μ x * (μ x)⁻¹ = 1 := mul_inv_cancel₀ hμx
  linear_combination h1 -
    (partialDeriv (pfaffianComponent ω j) i x - partialDeriv (pfaffianComponent ω i) j x) * hμinv

/-- **Necessity of Clairaut's condition**: if a Pfaffian `1`-form `ω` is integrable on an open set
`A ⊆ ℝⁿ`, then `clairautTerm ω i j k x = 0` for every `x ∈ A` and all `i, j, k`. -/
theorem clairautTerm_eq_zero_of_isIntegrableOn {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hint : IsIntegrableOn ω A) :
    ∀ x ∈ A, ∀ i j k : Fin n, clairautTerm ω i j k x = 0 := by
  obtain ⟨hA, μ, ψ, hif⟩ := (isIntegrableOn_iff ω A).mp hint
  intro x hx i j k
  rw [clairautTerm_apply,
    hif.partialDeriv_pfaffianComponent_sub hA hx j k,
    hif.partialDeriv_pfaffianComponent_sub hA hx k i,
    hif.partialDeriv_pfaffianComponent_sub hA hx i j]
  ring

/-- Local integrability of `ω` on `B` implies `clairautTerm ω i j k x = 0` at every `x ∈ B`. -/
theorem clairautTerm_eq_zero_of_isLocallyIntegrableOn {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))} (hloc : IsLocallyIntegrableOn ω B) :
    ∀ x ∈ B, ∀ i j k : Fin n, clairautTerm ω i j k x = 0 := by
  obtain ⟨_, hcov⟩ := (isLocallyIntegrableOn_iff ω B).mp hloc
  intro x hx i j k
  obtain ⟨M, _, _, hxM, hintM⟩ := hcov x hx
  exact clairautTerm_eq_zero_of_isIntegrableOn hintM x hxM i j k

/-! ### Lemma 2: Change-of-variables invariance of `ℜ_{ijk} = 0` -/

/-- Pullback `(Φ^* ω)_x(v) = ω_{Φ(x)}(DΦ_x(v))` of a differential `1`-form `ω` on
`EuclideanSpace ℝ (Fin n)` along a map `Φ`. -/
noncomputable def pullbackPfaffianForm {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ :=
  (ω (Φ x)).compContinuousLinearMap (fderiv ℝ Φ x)

theorem pullbackPfaffianForm_def {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) :
    pullbackPfaffianForm Φ ω = fun x ↦ (ω (Φ x)).compContinuousLinearMap (fderiv ℝ Φ x) := by
  rfl

@[simp]
theorem pullbackPfaffianForm_apply {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (v : Fin 1 → EuclideanSpace ℝ (Fin n)) :
    pullbackPfaffianForm Φ ω x v = ω (Φ x) (fun _ ↦ fderiv ℝ Φ x (v 0)) := by
  change ω (Φ x) (fderiv ℝ Φ x ∘ v) = ω (Φ x) (fun _ ↦ fderiv ℝ Φ x (v 0))
  congr 1
  ext k
  rw [Fin.eq_zero k]
  rfl

private theorem fderiv_coord_apply {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hΦ : DifferentiableAt ℝ Φ x)
    (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ Φ x v) i = fderiv ℝ (fun y ↦ Φ y i) x v := by
  let pi : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hcomp : HasFDerivAt (fun y ↦ Φ y i) (pi.comp (fderiv ℝ Φ x)) x :=
    pi.hasFDerivAt.comp x hΦ.hasFDerivAt
  rw [hcomp.fderiv]
  rfl

/-- Coordinate transformation law for the components of a pulled-back `1`-form:
`(Φ^* ω)_j(x) = ∑ i, (∂Φ_i / ∂x_j)(x) F_i(Φ(x))`. -/
theorem pfaffianComponent_pullbackPfaffianForm {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hΦ : DifferentiableAt ℝ Φ x) (j : Fin n) :
    pfaffianComponent (pullbackPfaffianForm Φ ω) j x =
      ∑ i : Fin n, partialDeriv (fun y ↦ Φ y i) j x * pfaffianComponent ω i (Φ x) := by
  rw [pfaffianComponent_apply, pullbackPfaffianForm_apply, oneForm_apply_eq_sum_pfaffianComponent]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_coord_apply hΦ i (EuclideanSpace.single j 1), partialDeriv_apply, mul_comm]

private theorem partialDeriv_pullbackPfaffianForm_sub {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffAt ℝ 2 Φ x) (hω : DifferentiableAt ℝ ω (Φ x)) (b c : Fin n) :
    partialDeriv (pfaffianComponent (pullbackPfaffianForm Φ ω) c) b x -
        partialDeriv (pfaffianComponent (pullbackPfaffianForm Φ ω) b) c x =
      ∑ β : Fin n, ∑ γ : Fin n,
        partialDeriv (fun y ↦ Φ y β) b x * partialDeriv (fun y ↦ Φ y γ) c x *
          (partialDeriv (pfaffianComponent ω γ) β (Φ x) -
            partialDeriv (pfaffianComponent ω β) γ (Φ x)) := by
  have hΦdiff : DifferentiableAt ℝ Φ x := hΦ.differentiableAt (by simp)
  have hΦev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Φ y :=
    (hΦ.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hΦcoord2 : ∀ γ : Fin n, ContDiffAt ℝ 2 (fun y ↦ Φ y γ) x := fun γ ↦ by
    let pγ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj γ
    exact pγ.contDiff.contDiffAt.comp x hΦ
  have hdJ : ∀ γ d : Fin n, DifferentiableAt ℝ (partialDeriv (fun y ↦ Φ y γ) d) x := fun γ d ↦ by
    rw [partialDeriv_def]
    let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single d 1)
    have hf : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ Φ y γ)) x :=
      ((hΦcoord2 γ).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    exact ev.differentiableAt.comp x hf
  have hdF : ∀ γ : Fin n, DifferentiableAt ℝ (pfaffianComponent ω γ) (Φ x) := fun γ ↦ by
    rw [pfaffianComponent_def]
    let ev : (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ℝ
        (fun _ ↦ EuclideanSpace.single γ 1)
    exact ev.differentiableAt.comp (Φ x) hω
  have hdFcomp : ∀ γ d : Fin n,
      partialDeriv (fun y ↦ pfaffianComponent ω γ (Φ y)) d x =
        ∑ β : Fin n,
          partialDeriv (fun y ↦ Φ y β) d x * partialDeriv (pfaffianComponent ω γ) β (Φ x) :=
    fun γ d ↦ by
      have hc : fderiv ℝ (fun y ↦ pfaffianComponent ω γ (Φ y)) x =
          (fderiv ℝ (pfaffianComponent ω γ) (Φ x)).comp (fderiv ℝ Φ x) :=
        ((hdF γ).hasFDerivAt.comp x hΦdiff.hasFDerivAt).fderiv
      rw [partialDeriv_apply, hc, ContinuousLinearMap.comp_apply]
      have hexp : fderiv ℝ Φ x (EuclideanSpace.single d 1) =
          ∑ β : Fin n, partialDeriv (fun y ↦ Φ y β) d x • EuclideanSpace.single β 1 := by
        ext β
        simp [Pi.single_apply, fderiv_coord_apply hΦdiff, partialDeriv_apply]
      rw [hexp, map_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      simp only [map_smul, smul_eq_mul, partialDeriv_apply]
  have hterm : ∀ d e : Fin n,
      partialDeriv (pfaffianComponent (pullbackPfaffianForm Φ ω) e) d x =
        ∑ γ : Fin n,
          (fderiv ℝ (fderiv ℝ (fun y ↦ Φ y γ)) x
              (EuclideanSpace.single d 1) (EuclideanSpace.single e 1) *
            pfaffianComponent ω γ (Φ x) +
            partialDeriv (fun y ↦ Φ y γ) e x *
              ∑ β : Fin n,
                partialDeriv (fun y ↦ Φ y β) d x *
                  partialDeriv (pfaffianComponent ω γ) β (Φ x)) := fun d e ↦ by
    have heq : pfaffianComponent (pullbackPfaffianForm Φ ω) e =ᶠ[𝓝 x]
        fun y ↦ ∑ γ : Fin n, partialDeriv (fun z ↦ Φ z γ) e y * pfaffianComponent ω γ (Φ y) :=
      hΦev.mono fun y hy ↦ pfaffianComponent_pullbackPfaffianForm ω hy e
    rw [partialDeriv_congr_of_eventuallyEq heq d, partialDeriv_apply]
    have hcomp_diff : ∀ γ : Fin n, DifferentiableAt ℝ (fun y ↦ pfaffianComponent ω γ (Φ y)) x :=
      fun γ ↦ (hdF γ).comp x hΦdiff
    have hsum : HasFDerivAt
        (fun y ↦ ∑ γ : Fin n, partialDeriv (fun z ↦ Φ z γ) e y * pfaffianComponent ω γ (Φ y))
        (∑ γ : Fin n, fderiv ℝ
          (fun y ↦ partialDeriv (fun z ↦ Φ z γ) e y * pfaffianComponent ω γ (Φ y)) x) x :=
      HasFDerivAt.fun_sum fun γ _ ↦
        ((hdJ γ e).fun_mul (hcomp_diff γ)).hasFDerivAt
    rw [hsum.fderiv, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have hf : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ Φ y γ)) x :=
      ((hΦcoord2 γ).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    rw [fderiv_fun_mul (hdJ γ e) (hcomp_diff γ)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [← partialDeriv_apply (partialDeriv (fun z ↦ Φ z γ) e) d x,
      fderiv_partialDeriv_apply hf e d,
      ← partialDeriv_apply (fun y ↦ pfaffianComponent ω γ (Φ y)) d x, hdFcomp γ d]
    ring
  rw [hterm b c, hterm c b, ← Finset.sum_sub_distrib]
  have hcancel :
      ∑ γ : Fin n,
          ((fderiv ℝ (fderiv ℝ (fun y ↦ Φ y γ)) x
              (EuclideanSpace.single b 1) (EuclideanSpace.single c 1) *
            pfaffianComponent ω γ (Φ x) +
            partialDeriv (fun y ↦ Φ y γ) c x *
              ∑ β : Fin n,
                partialDeriv (fun y ↦ Φ y β) b x *
                  partialDeriv (pfaffianComponent ω γ) β (Φ x)) -
          (fderiv ℝ (fderiv ℝ (fun y ↦ Φ y γ)) x
              (EuclideanSpace.single c 1) (EuclideanSpace.single b 1) *
            pfaffianComponent ω γ (Φ x) +
            partialDeriv (fun y ↦ Φ y γ) b x *
              ∑ β : Fin n,
                partialDeriv (fun y ↦ Φ y β) c x *
                  partialDeriv (pfaffianComponent ω γ) β (Φ x))) =
        ∑ γ : Fin n, ∑ β : Fin n,
          partialDeriv (fun y ↦ Φ y β) b x * partialDeriv (fun y ↦ Φ y γ) c x *
            partialDeriv (pfaffianComponent ω γ) β (Φ x) -
        ∑ γ : Fin n, ∑ β : Fin n,
          partialDeriv (fun y ↦ Φ y γ) b x * partialDeriv (fun y ↦ Φ y β) c x *
            partialDeriv (pfaffianComponent ω γ) β (Φ x) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have hsymm :
        fderiv ℝ (fderiv ℝ (fun y ↦ Φ y γ)) x
            (EuclideanSpace.single b 1) (EuclideanSpace.single c 1) =
          fderiv ℝ (fderiv ℝ (fun y ↦ Φ y γ)) x
            (EuclideanSpace.single c 1) (EuclideanSpace.single b 1) :=
      ((hΦcoord2 γ).isSymmSndFDerivAt (by simp)).eq
        (EuclideanSpace.single b 1) (EuclideanSpace.single c 1)
    rw [hsymm, Finset.mul_sum, Finset.mul_sum]
    ring_nf
  rw [hcancel, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun γ _ ↦ by ring

/-- Exact trilinear Jacobian transformation law for Clairaut's expression under pullback along a
`C²` map `Φ`:
`(Φ^* ℜ)_{abc}(x) = ∑ α β γ, (∂_a Φ_α)(x) (∂_b Φ_β)(x) (∂_c Φ_γ)(x) ℜ_{αβγ}(Φ(x))`. -/
theorem clairautTerm_pullbackPfaffianForm {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffAt ℝ 2 Φ x) (hω : DifferentiableAt ℝ ω (Φ x)) (a b c : Fin n) :
    clairautTerm (pullbackPfaffianForm Φ ω) a b c x =
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
        partialDeriv (fun y ↦ Φ y α) a x * partialDeriv (fun y ↦ Φ y β) b x *
          partialDeriv (fun y ↦ Φ y γ) c x * clairautTerm ω α β γ (Φ x) := by
  have hΦdiff : DifferentiableAt ℝ Φ x := hΦ.differentiableAt (by simp)
  rw [clairautTerm_apply,
    pfaffianComponent_pullbackPfaffianForm ω hΦdiff a,
    pfaffianComponent_pullbackPfaffianForm ω hΦdiff b,
    pfaffianComponent_pullbackPfaffianForm ω hΦdiff c,
    partialDeriv_pullbackPfaffianForm_sub hΦ hω b c,
    partialDeriv_pullbackPfaffianForm_sub hΦ hω c a,
    partialDeriv_pullbackPfaffianForm_sub hΦ hω a b]
  have ht1 :
      (∑ α : Fin n, partialDeriv (fun y ↦ Φ y α) a x * pfaffianComponent ω α (Φ x)) *
          (∑ β : Fin n, ∑ γ : Fin n,
            partialDeriv (fun y ↦ Φ y β) b x * partialDeriv (fun y ↦ Φ y γ) c x *
              (partialDeriv (pfaffianComponent ω γ) β (Φ x) -
                partialDeriv (pfaffianComponent ω β) γ (Φ x))) =
        ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          partialDeriv (fun y ↦ Φ y α) a x * partialDeriv (fun y ↦ Φ y β) b x *
            partialDeriv (fun y ↦ Φ y γ) c x *
            (pfaffianComponent ω α (Φ x) *
              (partialDeriv (pfaffianComponent ω γ) β (Φ x) -
                partialDeriv (pfaffianComponent ω β) γ (Φ x))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ by ring
  have ht2 :
      (∑ β : Fin n, partialDeriv (fun y ↦ Φ y β) b x * pfaffianComponent ω β (Φ x)) *
          (∑ γ : Fin n, ∑ α : Fin n,
            partialDeriv (fun y ↦ Φ y γ) c x * partialDeriv (fun y ↦ Φ y α) a x *
              (partialDeriv (pfaffianComponent ω α) γ (Φ x) -
                partialDeriv (pfaffianComponent ω γ) α (Φ x))) =
        ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          partialDeriv (fun y ↦ Φ y α) a x * partialDeriv (fun y ↦ Φ y β) b x *
            partialDeriv (fun y ↦ Φ y γ) c x *
            (pfaffianComponent ω β (Φ x) *
              (partialDeriv (pfaffianComponent ω α) γ (Φ x) -
                partialDeriv (pfaffianComponent ω γ) α (Φ x))) := by
    rw [Finset.sum_mul]
    trans ∑ β : Fin n, ∑ α : Fin n, ∑ γ : Fin n,
      partialDeriv (fun y ↦ Φ y α) a x * partialDeriv (fun y ↦ Φ y β) b x *
        partialDeriv (fun y ↦ Φ y γ) c x *
        (pfaffianComponent ω β (Φ x) *
          (partialDeriv (pfaffianComponent ω α) γ (Φ x) -
            partialDeriv (pfaffianComponent ω γ) α (Φ x)))
    · refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ by ring
    · exact Finset.sum_comm
  have ht3 :
      (∑ γ : Fin n, partialDeriv (fun y ↦ Φ y γ) c x * pfaffianComponent ω γ (Φ x)) *
          (∑ α : Fin n, ∑ β : Fin n,
            partialDeriv (fun y ↦ Φ y α) a x * partialDeriv (fun y ↦ Φ y β) b x *
              (partialDeriv (pfaffianComponent ω β) α (Φ x) -
                partialDeriv (pfaffianComponent ω α) β (Φ x))) =
        ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          partialDeriv (fun y ↦ Φ y α) a x * partialDeriv (fun y ↦ Φ y β) b x *
            partialDeriv (fun y ↦ Φ y γ) c x *
            (pfaffianComponent ω γ (Φ x) *
              (partialDeriv (pfaffianComponent ω β) α (Φ x) -
                partialDeriv (pfaffianComponent ω α) β (Φ x))) := by
    rw [Finset.sum_mul]
    trans ∑ γ : Fin n, ∑ α : Fin n, ∑ β : Fin n,
      partialDeriv (fun y ↦ Φ y α) a x * partialDeriv (fun y ↦ Φ y β) b x *
        partialDeriv (fun y ↦ Φ y γ) c x *
        (pfaffianComponent ω γ (Φ x) *
          (partialDeriv (pfaffianComponent ω β) α (Φ x) -
            partialDeriv (pfaffianComponent ω α) β (Φ x)))
    · refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm
  rw [ht1, ht2, ht3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [clairautTerm_apply]
  ring

/-- **Forward invariance of `ℜ_{ijk} = 0`**: if all Clairaut terms of `ω` vanish at `Φ(x)` and `Φ`
is `C²` at `x`, then all Clairaut terms of `pullbackPfaffianForm Φ ω` vanish at `x`. -/
theorem clairautTerm_pullbackPfaffianForm_eq_zero {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffAt ℝ 2 Φ x) (hω : DifferentiableAt ℝ ω (Φ x))
    (hR : ∀ α β γ : Fin n, clairautTerm ω α β γ (Φ x) = 0)
    (a b c : Fin n) :
    clairautTerm (pullbackPfaffianForm Φ ω) a b c x = 0 := by
  rw [clairautTerm_pullbackPfaffianForm hΦ hω a b c]
  simp [hR]

private theorem differentiableAt_pullbackPfaffianForm {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffAt ℝ 2 Φ x) (hω : DifferentiableAt ℝ ω (Φ x)) :
    DifferentiableAt ℝ (pullbackPfaffianForm Φ ω) x := by
  have hΦev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Φ y :=
    (hΦ.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hΦdiff : DifferentiableAt ℝ Φ x := hΦ.differentiableAt (by simp)
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ :=
    pfaffianFormOfComponents fun j y ↦
      ∑ i : Fin n, partialDeriv (fun z ↦ Φ z i) j y * pfaffianComponent ω i (Φ y)
  have heq : pullbackPfaffianForm Φ ω =ᶠ[𝓝 x] G := by
    filter_upwards [hΦev] with y hy
    ext v
    rw [oneForm_apply_eq_sum_pfaffianComponent, pfaffianFormOfComponents_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pfaffianComponent_pullbackPfaffianForm ω hy j]
  have hG : DifferentiableAt ℝ G x := by
    dsimp only [G]
    rw [pfaffianFormOfComponents_def]
    refine DifferentiableAt.fun_sum fun j _ ↦ ?_
    refine (?_ : DifferentiableAt ℝ _ x).smul_const (coordOneForm j)
    refine DifferentiableAt.fun_sum fun i _ ↦ ?_
    let pi : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
    let evJ : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
    have hcoord2 : ContDiffAt ℝ 2 (fun z ↦ Φ z i) x :=
      pi.contDiff.contDiffAt.comp x hΦ
    have hdJ : DifferentiableAt ℝ (partialDeriv (fun z ↦ Φ z i) j) x := by
      rw [partialDeriv_def]
      exact evJ.differentiableAt.comp x
        ((hcoord2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
    let evF : (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ℝ
        (fun _ ↦ EuclideanSpace.single i 1)
    have hdFi : DifferentiableAt ℝ (pfaffianComponent ω i) (Φ x) := by
      rw [pfaffianComponent_def]
      exact evF.differentiableAt.comp (Φ x) hω
    exact hdJ.fun_mul (hdFi.comp x hΦdiff)
  exact hG.congr_of_eventuallyEq heq

/-- **Two-way change-of-variables invariance of `ℜ_{ijk} = 0`**: under a `C²` local diffeomorphism
`e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))`, vanishing of
`clairautTerm` for `pullbackPfaffianForm e ω` on `e.source` is equivalent to vanishing of
`clairautTerm` for `ω` on `e.target`. -/
theorem forall_clairautTerm_pullback_eq_zero_iff {n : ℕ}
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    (he : ContDiffOn ℝ 2 e e.source) (hesymm : ContDiffOn ℝ 2 e.symm e.target)
    (hω : DifferentiableOn ℝ ω e.target) :
    (∀ x ∈ e.source, ∀ i j k : Fin n, clairautTerm (pullbackPfaffianForm e ω) i j k x = 0) ↔
      ∀ y ∈ e.target, ∀ i j k : Fin n, clairautTerm ω i j k y = 0 := by
  constructor
  · intro hsrc y hy i j k
    have hx : e.symm y ∈ e.source := e.map_target hy
    have heAt : ContDiffAt ℝ 2 e (e.symm y) := he.contDiffAt (e.open_source.mem_nhds hx)
    have hsymmAt : ContDiffAt ℝ 2 e.symm y := hesymm.contDiffAt (e.open_target.mem_nhds hy)
    have hωAt : DifferentiableAt ℝ ω (e (e.symm y)) := by
      rw [e.right_inv hy]
      exact (hω y hy).differentiableAt (e.open_target.mem_nhds hy)
    have hpullDiff : DifferentiableAt ℝ (pullbackPfaffianForm e ω) (e.symm y) :=
      differentiableAt_pullbackPfaffianForm heAt hωAt
    have hzero := clairautTerm_pullbackPfaffianForm_eq_zero hsymmAt hpullDiff
      (fun α β γ ↦ hsrc (e.symm y) hx α β γ) i j k
    have hid : pullbackPfaffianForm e.symm (pullbackPfaffianForm e ω) =ᶠ[𝓝 y] ω := by
      filter_upwards [e.open_target.mem_nhds hy] with z hz
      ext v
      simp only [pullbackPfaffianForm_apply, e.right_inv hz]
      have hez : DifferentiableAt ℝ e (e.symm z) :=
        (he.contDiffAt (e.open_source.mem_nhds (e.map_target hz))).differentiableAt (by simp)
      have hsz : DifferentiableAt ℝ e.symm z :=
        (hesymm.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)
      have hcompEq : e ∘ e.symm =ᶠ[𝓝 z] id := by
        filter_upwards [e.open_target.mem_nhds hz] with w hw
        exact e.right_inv hw
      have hfderivId : (fderiv ℝ e (e.symm z)).comp (fderiv ℝ e.symm z) =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
        rw [← (hez.hasFDerivAt.comp z hsz.hasFDerivAt).fderiv, hcompEq.fderiv_eq, fderiv_id]
      have hv : fderiv ℝ e (e.symm z) (fderiv ℝ e.symm z (v 0)) = v 0 :=
        DFunLike.congr_fun hfderivId (v 0)
      rw [hv]
      congr 1
      ext m
      rw [Fin.eq_zero m]
    rwa [clairautTerm_congr_of_eventuallyEq hid i j k] at hzero
  · intro htar x hx i j k
    have heAt : ContDiffAt ℝ 2 e x := he.contDiffAt (e.open_source.mem_nhds hx)
    have hωAt : DifferentiableAt ℝ ω (e x) :=
      (hω (e x) (e.map_source hx)).differentiableAt (e.open_target.mem_nhds (e.map_source hx))
    exact clairautTerm_pullbackPfaffianForm_eq_zero heAt hωAt
      (fun α β γ ↦ htar (e x) (e.map_source hx) α β γ) i j k

/-! ### Straightened two-variable quotient reduction and local sufficiency via Frobenius plaques -/

/-- Explicit straightened two-variable quotient reduction: when `F_i` vanishes near `x` and
`F_s = λ ≠ 0` near `x`, vanishing of `clairautTerm ω i k s x` yields `λ ∂_i F_k - F_k ∂_i λ = 0`
and hence `∂_i (F_k / λ) = 0` at `x`. -/
theorem clairautTerm_straightened_quotient_deriv_eq_zero {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {lam : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {i s k : Fin n}
    (hFi : pfaffianComponent ω i =ᶠ[𝓝 x] 0)
    (hFs : pfaffianComponent ω s =ᶠ[𝓝 x] lam)
    (hdFk : DifferentiableAt ℝ (pfaffianComponent ω k) x)
    (hdlam : DifferentiableAt ℝ lam x)
    (hlam0 : lam x ≠ 0)
    (hR : clairautTerm ω i k s x = 0) :
    lam x * partialDeriv (pfaffianComponent ω k) i x -
        pfaffianComponent ω k x * partialDeriv lam i x = 0 ∧
      partialDeriv (fun y ↦ pfaffianComponent ω k y / lam y) i x = 0 := by
  have hFi0 : pfaffianComponent ω i x = 0 := hFi.eq_of_nhds
  have hdFi_k : partialDeriv (pfaffianComponent ω i) k x = 0 := by
    rw [partialDeriv_congr_of_eventuallyEq hFi k, partialDeriv_apply]
    simp
  have hdFi_s : partialDeriv (pfaffianComponent ω i) s x = 0 := by
    rw [partialDeriv_congr_of_eventuallyEq hFi s, partialDeriv_apply]
    simp
  have hFsx : pfaffianComponent ω s x = lam x := hFs.eq_of_nhds
  have hdFs_i : partialDeriv (pfaffianComponent ω s) i x = partialDeriv lam i x :=
    partialDeriv_congr_of_eventuallyEq hFs i
  have hnum :
      lam x * partialDeriv (pfaffianComponent ω k) i x -
        pfaffianComponent ω k x * partialDeriv lam i x = 0 := by
    rw [clairautTerm_apply, hFi0, hdFi_k, hdFi_s, hFsx, hdFs_i] at hR
    linarith
  refine ⟨hnum, ?_⟩
  rw [partialDeriv_div hdFk hdlam hlam0 i]
  have hnum' :
      partialDeriv (pfaffianComponent ω k) i x * lam x -
        pfaffianComponent ω k x * partialDeriv lam i x = 0 := by
    linarith
  rw [hnum', zero_div]

/-- Continuous linear equivalence splitting `EuclideanSpace ℝ (Fin n)` into the hyperplane
`EuclideanSpace ℝ {i : Fin n // i ≠ k}` and the `k`-th coordinate `ℝ`. -/
private noncomputable def coordSplitEquiv {n : ℕ} (k : Fin n) :
    (EuclideanSpace ℝ {i : Fin n // i ≠ k} × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q ↦ WithLp.toLp 2 fun i : Fin n ↦ if h : i = k then q.2 else q.1 ⟨i, h⟩
      map_add' := fun q₁ q₂ ↦ by
        ext i
        by_cases h : i = k <;> simp [h]
      map_smul' := fun c q ↦ by
        ext i
        by_cases h : i = k <;> simp [h]
      invFun := fun z ↦ (WithLp.toLp 2 (fun i : {i : Fin n // i ≠ k} ↦ z i.1), z k)
      left_inv := fun q ↦ by
        ext i
        · simp [i.2]
        · simp
      right_inv := fun z ↦ by
        ext i
        by_cases h : i = k
        · subst h
          simp
        · simp [h] }

private theorem coordSplitEquiv_apply {n : ℕ} (k : Fin n)
    (q : EuclideanSpace ℝ {i : Fin n // i ≠ k} × ℝ) (i : Fin n) :
    coordSplitEquiv k q i = if h : i = k then q.2 else q.1 ⟨i, h⟩ := by
  rfl

private theorem coordSplitEquiv_symm_fst {n : ℕ} (k : Fin n)
    (z : EuclideanSpace ℝ (Fin n)) (i : {i : Fin n // i ≠ k}) :
    (coordSplitEquiv k |>.symm z).1 i = z i.1 := by
  rfl

private theorem coordSplitEquiv_symm_snd {n : ℕ} (k : Fin n)
    (z : EuclideanSpace ℝ (Fin n)) :
    (coordSplitEquiv k |>.symm z).2 = z k := by
  rfl

private theorem coordSplitEquiv_zero_one {n : ℕ} (k : Fin n) :
    coordSplitEquiv k (0, 1) = EuclideanSpace.single k 1 := by
  ext i
  rw [coordSplitEquiv_apply]
  by_cases h : i = k
  · subst h
    simp
  · simp [h]

private theorem coordSplitEquiv_single_left {n : ℕ} (k : Fin n)
    (a : {i : Fin n // i ≠ k}) (c : ℝ) :
    coordSplitEquiv k (EuclideanSpace.single a 1, c) =
      EuclideanSpace.single a.1 1 + c • EuclideanSpace.single k 1 := by
  ext i
  rw [coordSplitEquiv_apply]
  by_cases hik : i = k
  · subst hik
    simp [Ne.symm a.2]
  · by_cases hia : i = a.1
    · subst hia
      simp [hik]
    · have hsub : (⟨i, hik⟩ : {j : Fin n // j ≠ k}) ≠ a :=
        fun heq ↦ hia (congr_arg Subtype.val heq)
      simp [hik, hia, hsub]

private theorem oneForm_apply_coordSplitEquiv {n : ℕ} (k : Fin n)
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hFk : pfaffianComponent ω k z ≠ 0)
    (v' : EuclideanSpace ℝ {i : Fin n // i ≠ k}) (c : ℝ) :
    ω z (fun _ ↦ coordSplitEquiv k (v', c)) =
      pfaffianComponent ω k z *
        (c - ∑ i : {i : Fin n // i ≠ k},
          (-(pfaffianComponent ω i.1 z / pfaffianComponent ω k z)) * v' i) := by
  rw [oneForm_apply_eq_sum_pfaffianComponent]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have herase :
      ∑ i ∈ Finset.univ.erase k, pfaffianComponent ω i z * coordSplitEquiv k (v', c) i =
        ∑ j : {i : Fin n // i ≠ k}, pfaffianComponent ω j.1 z * v' j := by
    refine Finset.sum_bij (fun i hi ↦ ⟨i, Finset.ne_of_mem_erase hi⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ _ a₂ _ h ↦ congr_arg Subtype.val h)
      (fun b _ ↦ ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
      fun i hi ↦ ?_
    have hik : i ≠ k := Finset.ne_of_mem_erase hi
    simp [coordSplitEquiv_apply, hik]
  rw [herase, coordSplitEquiv_apply]
  simp only [↓reduceDIte]
  rw [mul_sub, Finset.mul_sum]
  have hsum :
      ∑ i : {i : Fin n // i ≠ k},
          pfaffianComponent ω k z *
            (-(pfaffianComponent ω i.1 z / pfaffianComponent ω k z) * v' i) =
        -(∑ i : {i : Fin n // i ≠ k}, pfaffianComponent ω i.1 z * v' i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hFk]
  rw [hsum]
  ring

/-- Local Frobenius plaque chart around any point `p ∈ B` for a smooth pointwise non-singular
Pfaffian `1`-form `ω` satisfying `clairautTerm ω i j k = 0` on `B`. -/
theorem exists_frobenius_plaque_chart {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hω : IsPfaffianFormOn ω B) (hns : IsNonsingularOn ω B)
    (hR : ∀ x ∈ B, ∀ i j k : Fin n, clairautTerm ω i j k x = 0)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ B) :
    ∃ (k : Fin n)
      (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
      (a : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
      (μ : EuclideanSpace ℝ (Fin n) → ℝ),
      0 < ρ ∧
      Metric.ball a ρ ⊆ Φ.source ∧
      Φ '' Metric.ball a ρ ⊆ B ∧
      IsOpen (Φ '' Metric.ball a ρ) ∧
      p ∈ Φ '' Metric.ball a ρ ∧
      Φ '' Metric.ball a ρ ⊆ Φ.target ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Φ Φ.source ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Φ.symm Φ.target ∧
      IsIntegratingFactorOn ω μ (fun z ↦ Φ.symm z k) (Φ '' Metric.ball a ρ) := by
  obtain ⟨hBopen, hFsmooth⟩ := isPfaffianFormOn_iff_components.mp hω
  obtain ⟨k, hFkp⟩ := isNonsingularOn_iff_exists_component_ne_zero.mp hns p hp
  let L := coordSplitEquiv k
  let U₀ : Set (EuclideanSpace ℝ (Fin n)) := B ∩ pfaffianComponent ω k ⁻¹' {0}ᶜ
  have hU₀open : IsOpen U₀ :=
    (hFsmooth k).continuousOn.isOpen_inter_preimage hBopen isOpen_compl_singleton
  have hpU₀ : p ∈ U₀ := ⟨hp, hFkp⟩
  let S : Set (EuclideanSpace ℝ {i : Fin n // i ≠ k} × ℝ) := L ⁻¹' U₀
  have hSopen : IsOpen S := hU₀open.preimage L.continuous
  let q₀ := L.symm p
  have hq₀S : q₀ ∈ S := by
    change L (L.symm p) ∈ U₀
    simpa using hpU₀
  let Q : {i : Fin n // i ≠ k} → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i z ↦ -(pfaffianComponent ω i.1 z / pfaffianComponent ω k z)
  let g : {i : Fin n // i ≠ k} → EuclideanSpace ℝ {i : Fin n // i ≠ k} × ℝ → ℝ :=
    fun i q ↦ Q i (L q)
  let f : EuclideanSpace ℝ {i : Fin n // i ≠ k} × ℝ →
      EuclideanSpace ℝ {i : Fin n // i ≠ k} →L[ℝ] ℝ :=
    fun q ↦ ∑ i : {i : Fin n // i ≠ k},
      g i q • (EuclideanSpace.proj i : EuclideanSpace ℝ {i : Fin n // i ≠ k} →L[ℝ] ℝ)
  have hQsmooth : ∀ i : {i : Fin n // i ≠ k}, ContDiffOn ℝ (⊤ : ℕ∞) (Q i) U₀ := fun i ↦
    (((hFsmooth i.1).mono inter_subset_left).div
      ((hFsmooth k).mono inter_subset_left) (fun _ hz ↦ hz.2)).neg
  have hgsmooth : ∀ i : {i : Fin n // i ≠ k}, ContDiffOn ℝ (⊤ : ℕ∞) (g i) S := fun i ↦
    (hQsmooth i).comp L.contDiff.contDiffOn (fun _ hq ↦ hq)
  have hfsmooth : ContDiffOn ℝ ((⊤ : ℕ∞) + 1) f S := by
    change ContDiffOn ℝ (⊤ : ℕ∞) f S
    refine ContDiffOn.sum fun i _ ↦ ?_
    exact (hgsmooth i).smul contDiffOn_const
  have hfrob : ∀ q ∈ S, TauCeti.IsFrobeniusIntegrableAt f q := by
    intro q hq
    rw [TauCeti.isFrobeniusIntegrableAt_iff]
    have hLqU₀ : L q ∈ U₀ := hq
    have hLqB : L q ∈ B := hLqU₀.1
    have hFk0 : pfaffianComponent ω k (L q) ≠ 0 := hLqU₀.2
    have hFd : ∀ m : Fin n, DifferentiableAt ℝ (pfaffianComponent ω m) (L q) := fun m ↦
      ((hFsmooth m).contDiffAt (hBopen.mem_nhds hLqB)).differentiableAt (by simp)
    have hQd : ∀ i : {i : Fin n // i ≠ k}, DifferentiableAt ℝ (Q i) (L q) := fun i ↦
      ((hQsmooth i).contDiffAt (hU₀open.mem_nhds hLqU₀)).differentiableAt (by simp)
    have hgd : ∀ i : {i : Fin n // i ≠ k}, DifferentiableAt ℝ (g i) q := fun i ↦
      (hQd i).comp q L.differentiableAt
    have hfderiv_apply : ∀ (u : EuclideanSpace ℝ {i : Fin n // i ≠ k} × ℝ)
        (b : {i : Fin n // i ≠ k}),
        fderiv ℝ f q u (EuclideanSpace.single b 1) = fderiv ℝ (g b) q u := fun u b ↦ by
      have hsum : HasFDerivAt f
          (∑ i : {i : Fin n // i ≠ k},
            (fderiv ℝ (g i) q).smulRight
              (EuclideanSpace.proj i : EuclideanSpace ℝ {i : Fin n // i ≠ k} →L[ℝ] ℝ)) q :=
        HasFDerivAt.fun_sum fun i _ ↦
          (hgd i).hasFDerivAt.smul_const
            (EuclideanSpace.proj i : EuclideanSpace ℝ {i : Fin n // i ≠ k} →L[ℝ] ℝ)
      rw [hsum.fderiv, FunLike.coe_sum, Finset.sum_apply]
      simp
    have hbasis : ∀ a b : {i : Fin n // i ≠ k},
        fderiv ℝ f q (EuclideanSpace.single a 1, f q (EuclideanSpace.single a 1))
            (EuclideanSpace.single b 1) =
          fderiv ℝ f q (EuclideanSpace.single b 1, f q (EuclideanSpace.single b 1))
            (EuclideanSpace.single a 1) := by
      intro a b
      have hfa : f q (EuclideanSpace.single a 1) = Q a (L q) := by
        simp [f, g]
      have hfb : f q (EuclideanSpace.single b 1) = Q b (L q) := by
        simp [f, g]
      rw [hfa, hfb, hfderiv_apply, hfderiv_apply]
      have hgcomp : ∀ (c d : {i : Fin n // i ≠ k}),
          fderiv ℝ (g d) q (EuclideanSpace.single c 1, Q c (L q)) =
            partialDeriv (Q d) c.1 (L q) + Q c (L q) * partialDeriv (Q d) k (L q) := by
        intro c d
        have hc : fderiv ℝ (g d) q = (fderiv ℝ (Q d) (L q)).comp (L : _ →L[ℝ] _) :=
          ((hQd d).hasFDerivAt.comp q L.hasFDerivAt).fderiv
        rw [hc, ContinuousLinearMap.comp_apply, L.coe_coe,
          coordSplitEquiv_single_left k c (Q c (L q)), map_add, map_smul, smul_eq_mul,
          partialDeriv_apply, partialDeriv_apply]
      have hQpart : ∀ (d : {i : Fin n // i ≠ k}) (m : Fin n),
          partialDeriv (Q d) m (L q) =
            -(partialDeriv (pfaffianComponent ω d.1) m (L q) * pfaffianComponent ω k (L q) -
                pfaffianComponent ω d.1 (L q) * partialDeriv (pfaffianComponent ω k) m (L q)) /
              (pfaffianComponent ω k (L q)) ^ 2 := by
        intro d m
        dsimp only [Q]
        rw [partialDeriv_neg, partialDeriv_div (hFd d.1) (hFd k) hFk0 m]
        ring
      rw [hgcomp a b, hgcomp b a, hQpart b a.1, hQpart b k, hQpart a b.1, hQpart a k]
      dsimp only [Q]
      have hR0 := hR (L q) hLqB a.1 b.1 k
      rw [clairautTerm_apply] at hR0
      field_simp [hFk0]
      linear_combination -pfaffianComponent ω k (L q) * hR0
    intro v w
    let T : EuclideanSpace ℝ {i : Fin n // i ≠ k} →L[ℝ]
        (EuclideanSpace ℝ {i : Fin n // i ≠ k} →L[ℝ] ℝ) :=
      (fderiv ℝ f q).comp ((ContinuousLinearMap.id ℝ _).prod (f q))
    change T v w = T w v
    have hv : v = ∑ a : {i : Fin n // i ≠ k}, v a • EuclideanSpace.single a 1 := by
      ext a
      simp [Pi.single_apply]
    have hw : w = ∑ b : {i : Fin n // i ≠ k}, w b • EuclideanSpace.single b 1 := by
      ext b
      simp [Pi.single_apply]
    rw [hv, hw]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hab : T (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
        T (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) := hbasis a b
    rw [hab]
    ring
  obtain ⟨u, e, hu₀, -, hefun, hesource, heOn, hesymm, hesol⟩ :=
    TauCeti.exists_frobenius_flat_coordinate hfsmooth (hSopen.mem_nhds hq₀S)
      (eventually_of_mem (hSopen.mem_nhds hq₀S) hfrob)
  let Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    L.symm.toHomeomorph.toOpenPartialHomeomorph.trans
      (e.trans L.toHomeomorph.toOpenPartialHomeomorph)
  have hΦapply : ∀ x, Φ x = L (e (L.symm x)) := fun x ↦ rfl
  have hΦsource : Φ.source = L.symm ⁻¹' e.source := by
    ext x
    simp [Φ]
  have hΦtarget : Φ.target = L.symm ⁻¹' e.target := by
    ext z
    simp [Φ]
  have hpΦsource : p ∈ Φ.source := by
    rw [hΦsource]
    exact hesource
  have hΦp : Φ p = p := by
    have hu₀' : u q₀ = q₀.2 := hu₀
    rw [hΦapply, hefun]
    change L (q₀.1, u q₀) = p
    rw [hu₀', Prod.mk.eta]
    exact L.apply_symm_apply p
  have hΦsmooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ Φ.source := by
    have heOn' : ContDiffOn ℝ (⊤ : ℕ∞) e e.source := heOn
    exact L.contDiff.comp_contDiffOn
      (heOn'.comp L.symm.contDiff.contDiffOn (fun x hx ↦ by rwa [hΦsource] at hx))
  have hΦsymm_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ.symm Φ.target := by
    have hesymm' : ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target := hesymm
    exact L.contDiff.comp_contDiffOn
      (hesymm'.comp L.symm.contDiff.contDiffOn (fun z hz ↦ by rwa [hΦtarget] at hz))
  let V : Set (EuclideanSpace ℝ (Fin n)) := Φ.source ∩ Φ ⁻¹' U₀
  have hVopen : IsOpen V := Φ.isOpen_inter_preimage hU₀open
  have hpV : p ∈ V := ⟨hpΦsource, by rw [mem_preimage, hΦp]; exact hpU₀⟩
  obtain ⟨ρ, hρpos, hballV⟩ := Metric.isOpen_iff.mp hVopen p hpV
  have hballSource : Metric.ball p ρ ⊆ Φ.source :=
    Subset.trans hballV inter_subset_left
  have hWsubU₀ : Φ '' Metric.ball p ρ ⊆ U₀ := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hballV hy).2
  have hWsubB : Φ '' Metric.ball p ρ ⊆ B :=
    Subset.trans hWsubU₀ inter_subset_left
  have hWopen : IsOpen (Φ '' Metric.ball p ρ) :=
    Φ.isOpen_image_of_subset_source Metric.isOpen_ball hballSource
  have hpW : p ∈ Φ '' Metric.ball p ρ :=
    ⟨p, Metric.mem_ball_self hρpos, hΦp⟩
  have hWtarget : Φ '' Metric.ball p ρ ⊆ Φ.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact Φ.map_source (hballSource hy)
  let pk : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj k
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ Φ.symm z k
  have hψsmooth_target : ContDiffOn ℝ (⊤ : ℕ∞) ψ Φ.target :=
    pk.contDiff.comp_contDiffOn hΦsymm_smooth
  have hψker : ∀ z ∈ Φ.target, ∀ v' : EuclideanSpace ℝ {i : Fin n // i ≠ k},
      fderiv ℝ ψ z (L (v', f (L.symm z) v')) = 0 := by
    intro z hz v'
    have hLz : L.symm z ∈ e.target := by rwa [hΦtarget] at hz
    let r := e.symm (L.symm z)
    have hr : r ∈ e.source := e.map_target hLz
    have her : e r = L.symm z := e.right_inv hLz
    have hLehr : L (e r) = z := by rw [her, L.apply_symm_apply]
    have hslice_src : ∀ᶠ x' in 𝓝 r.1, (x', r.2) ∈ e.source :=
      (continuousAt_id.prodMk continuousAt_const).eventually (e.open_source.mem_nhds hr)
    have hconst : (fun x' ↦ ψ (L (e (x', r.2)))) =ᶠ[𝓝 r.1] fun _ ↦ r.2 := by
      filter_upwards [hslice_src] with x' hx'
      change L (e.symm (L.symm (L (e (x', r.2))))) k = r.2
      rw [L.symm_apply_apply, e.left_inv hx', ← coordSplitEquiv_symm_snd k, L.symm_apply_apply]
    have hψAt : DifferentiableAt ℝ ψ z :=
      (hψsmooth_target.contDiffAt (Φ.open_target.mem_nhds hz)).differentiableAt (by simp)
    have hcomp : HasFDerivAt (fun x' ↦ ψ (L (e (x', r.2))))
        ((fderiv ℝ ψ z).comp
          ((L : _ →L[ℝ] _).comp ((ContinuousLinearMap.id ℝ _).prod (f (e r))))) r.1 := by
      have heL : HasFDerivAt (fun x' ↦ L (e (x', r.2)))
          ((L : _ →L[ℝ] _).comp ((ContinuousLinearMap.id ℝ _).prod (f (e r)))) r.1 :=
        L.hasFDerivAt.comp r.1 (hesol r hr)
      have hψAt' : HasFDerivAt ψ (fderiv ℝ ψ z) (L (e (r.1, r.2))) := by
        rw [Prod.mk.eta, hLehr]
        exact hψAt.hasFDerivAt
      exact hψAt'.comp r.1 heL
    have hf0 : fderiv ℝ (fun x' ↦ ψ (L (e (x', r.2)))) r.1 v' = 0 := by
      rw [hconst.fderiv_eq]
      simp
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, her] at hf0
    exact hf0
  have hψdecomp : ∀ z ∈ Φ.target, ∀ (v' : EuclideanSpace ℝ {i : Fin n // i ≠ k}) (c : ℝ),
      fderiv ℝ ψ z (L (v', c)) = partialDeriv ψ k z * (c - f (L.symm z) v') := by
    intro z hz v' c
    have hsplit : (v', c) = (v', f (L.symm z) v') + (c - f (L.symm z) v') • (0, (1 : ℝ)) := by
      ext i <;> simp
    rw [hsplit, map_add, map_smul, map_add, map_smul, hψker z hz v', zero_add, smul_eq_mul,
      coordSplitEquiv_zero_one k, partialDeriv_apply, mul_comm]
  have hdψk_ne : ∀ z ∈ Φ '' Metric.ball p ρ, partialDeriv ψ k z ≠ 0 := by
    intro z hz hzero
    have hzT : z ∈ Φ.target := hWtarget hz
    let y := Φ.symm z
    have hySrc : y ∈ Φ.source := Φ.map_target hzT
    have hψΦ : ψ ∘ Φ =ᶠ[𝓝 y] pk := by
      filter_upwards [Φ.open_source.mem_nhds hySrc] with y' hy'
      change Φ.symm (Φ y') k = y' k
      rw [Φ.left_inv hy']
    have hψAt : DifferentiableAt ℝ ψ (Φ y) := by
      rw [Φ.right_inv hzT]
      exact (hψsmooth_target.contDiffAt (Φ.open_target.mem_nhds hzT)).differentiableAt (by simp)
    have hΦAt : DifferentiableAt ℝ Φ y :=
      (hΦsmooth.contDiffAt (Φ.open_source.mem_nhds hySrc)).differentiableAt (by simp)
    have h1 : fderiv ℝ (ψ ∘ Φ) y (EuclideanSpace.single k 1) = 1 := by
      rw [hψΦ.fderiv_eq, pk.fderiv]
      simp [pk]
    rw [(hψAt.hasFDerivAt.comp y hΦAt.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
      Φ.right_inv hzT] at h1
    let w := fderiv ℝ Φ y (EuclideanSpace.single k 1)
    have hw0 : fderiv ℝ ψ z w = 0 := by
      have hLw : w = L ((L.symm w).1, (L.symm w).2) := by simp
      rw [hLw, hψdecomp z hzT (L.symm w).1 (L.symm w).2, hzero, zero_mul]
    linarith
  let μ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ pfaffianComponent ω k z / partialDeriv ψ k z
  have hdψk_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (partialDeriv ψ k) Φ.target := by
    rw [partialDeriv_def]
    let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)
    exact ev.contDiff.comp_contDiffOn
      (hψsmooth_target.fderiv_of_isOpen Φ.open_target
        (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞)))
  have hμsmooth : ContDiffOn ℝ (⊤ : ℕ∞) μ (Φ '' Metric.ball p ρ) :=
    ((hFsmooth k).mono hWsubB).div (hdψk_smooth.mono hWtarget) hdψk_ne
  have hμ_ne : ∀ z ∈ Φ '' Metric.ball p ρ, μ z ≠ 0 := fun z hz ↦
    div_ne_zero (hWsubU₀ hz).2 (hdψk_ne z hz)
  have hωeq : ∀ z ∈ Φ '' Metric.ball p ρ, ω z = μ z • TauCeti.differentialOneForm ℝ ψ z := by
    intro z hz
    ext v
    have hzT : z ∈ Φ.target := hWtarget hz
    have hzU₀ : z ∈ U₀ := hWsubU₀ hz
    have hFk0 : pfaffianComponent ω k z ≠ 0 := hzU₀.2
    have hdψ0 : partialDeriv ψ k z ≠ 0 := hdψk_ne z hz
    have hv0 : v 0 = L ((L.symm (v 0)).1, (L.symm (v 0)).2) := by simp
    have hvfun : v = fun _ ↦ v 0 := by
      ext m
      rw [Fin.eq_zero m]
    rw [hvfun, ContinuousAlternatingMap.smul_apply, TauCeti.differentialOneForm_apply,
      smul_eq_mul, hv0, oneForm_apply_coordSplitEquiv k hFk0, hψdecomp z hzT]
    have hfval : f (L.symm z) (L.symm (v 0)).1 =
        ∑ i : {i : Fin n // i ≠ k},
          (-(pfaffianComponent ω i.1 z / pfaffianComponent ω k z)) * (L.symm (v 0)).1 i := by
      simp [f, g, Q]
    rw [hfval]
    dsimp only [μ]
    field_simp [hdψ0]
  refine ⟨k, Φ, p, ρ, μ, hρpos, hballSource, hWsubB, hWopen, hpW, hWtarget, hΦsmooth,
    hΦsymm_smooth, (isIntegratingFactorOn_iff ω μ ψ (Φ '' Metric.ball p ρ)).mpr
      ⟨hμsmooth, hψsmooth_target.mono hWtarget, hμ_ne, hωeq⟩⟩

/-- **Local sufficiency of Clairaut's condition**: every smooth pointwise non-singular Pfaffian
`1`-form `ω` on an open set `B ⊆ ℝⁿ` satisfying `clairautTerm ω i j k = 0` on `B` is locally
integrable on `B`. -/
theorem locallyIntegrableOn_of_clairautTerm_eq_zero {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hω : IsPfaffianFormOn ω B) (hns : IsNonsingularOn ω B)
    (hR : ∀ x ∈ B, ∀ i j k : Fin n, clairautTerm ω i j k x = 0) :
    IsLocallyIntegrableOn ω B := by
  refine (isLocallyIntegrableOn_iff ω B).mpr ⟨((isPfaffianFormOn_iff ω B).mp hω).1, fun p hp ↦ ?_⟩
  obtain ⟨k, Φ, a, ρ, μ, -, -, hWB, hWopen, hpW, -, -, -, hif⟩ :=
    exists_frobenius_plaque_chart hω hns hR hp
  exact ⟨Φ '' Metric.ball a ρ, hWB, hWopen, hpW,
    (isIntegrableOn_iff ω (Φ '' Metric.ball a ρ)).mpr ⟨hWopen, μ, fun z ↦ Φ.symm z k, hif⟩⟩

/-- **Clairaut–Frobenius local integrability criterion**: for a smooth pointwise non-singular
Pfaffian `1`-form `ω` on an open set `B ⊆ ℝⁿ`, `ω` is locally integrable on `B` if and only if
`clairautTerm ω i j k x = 0` for all `x ∈ B` and all `i, j, k : Fin n`. -/
theorem locallyIntegrableOn_iff_clairautTerm_eq_zero {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hω : IsPfaffianFormOn ω B) (hns : IsNonsingularOn ω B) :
    IsLocallyIntegrableOn ω B ↔ ∀ x ∈ B, ∀ i j k : Fin n, clairautTerm ω i j k x = 0 :=
  ⟨clairautTerm_eq_zero_of_isLocallyIntegrableOn,
    locallyIntegrableOn_of_clairautTerm_eq_zero hω hns⟩

/-! ### Singular-point counterexample under `IsNotIdenticallyNullOn` -/

/-- Every `1`-form on `EuclideanSpace ℝ (Fin 2)` satisfies `clairautTerm ω i j k x = 0` because at
least two of `i, j, k : Fin 2` coincide. -/
theorem clairautTerm_fin_two_eq_zero
    (ω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ)
    (i j k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    clairautTerm ω i j k x = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

/-- The polynomial Pfaffian `1`-form `ω = -x_1 dx_0 + x_0 dx_1` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarRotationForm (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ :=
  (-x 1) • coordOneForm 0 + (x 0) • coordOneForm 1

theorem planarRotationForm_def :
    planarRotationForm = fun x ↦ (-x 1) • coordOneForm 0 + (x 0) • coordOneForm 1 := by
  rfl

@[simp]
theorem planarRotationForm_apply (x : EuclideanSpace ℝ (Fin 2))
    (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) :
    planarRotationForm x v = -x 1 * v 0 0 + x 0 * v 0 1 := by
  simp [planarRotationForm]

/-- Counterexample showing that local sufficiency of Clairaut's condition fails if pointwise
non-singularity (`IsNonsingularOn`) is weakened to `IsNotIdenticallyNullOn`: `planarRotationForm` is
smooth on `ℝ²`, not identically null, and satisfies `clairautTerm = 0` everywhere, yet is not
locally integrable around `0`. -/
theorem counterexample_clairaut_sufficiency_notIdenticallyNull :
    IsPfaffianFormOn planarRotationForm Set.univ ∧
      IsNotIdenticallyNullOn planarRotationForm Set.univ ∧
      (∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
        ∀ i j k : Fin 2, clairautTerm planarRotationForm i j k x = 0) ∧
      ¬ IsLocallyIntegrableOn planarRotationForm Set.univ := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine isPfaffianFormOn_iff_components.mpr ⟨isOpen_univ, fun i ↦ ?_⟩
    fin_cases i
    · change ContDiffOn ℝ (⊤ : ℕ∞) (pfaffianComponent planarRotationForm 0) univ
      have h0 : pfaffianComponent planarRotationForm 0 = fun x ↦ -(p1 x) := by
        ext x
        simp [pfaffianComponent_apply, p1]
      rw [h0]
      exact p1.contDiff.contDiffOn.neg
    · change ContDiffOn ℝ (⊤ : ℕ∞) (pfaffianComponent planarRotationForm 1) univ
      have h1 : pfaffianComponent planarRotationForm 1 = fun x ↦ p0 x := by
        ext x
        simp [pfaffianComponent_apply, p0]
      rw [h1]
      exact p0.contDiff.contDiffOn
  · refine (isNotIdenticallyNullOn_iff planarRotationForm Set.univ).mpr
      ⟨EuclideanSpace.single 0 1, mem_univ _, ?_⟩
    intro hzero
    have hval := DFunLike.congr_fun hzero (fun _ ↦ EuclideanSpace.single 1 1)
    simp at hval
  · intro x _ i j k
    exact clairautTerm_fin_two_eq_zero planarRotationForm i j k x
  · intro hloc
    obtain ⟨_, hcov⟩ := (isLocallyIntegrableOn_iff planarRotationForm Set.univ).mp hloc
    obtain ⟨M, -, hMopen, h0M, hintM⟩ := hcov 0 (mem_univ 0)
    obtain ⟨_, μ, ψ, hif⟩ := (isIntegrableOn_iff planarRotationForm M).mp hintM
    obtain ⟨hμ, hψ, hμ0, -⟩ := (isIntegratingFactorOn_iff planarRotationForm μ ψ M).mp hif
    have hMnhds : M ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 2)) := hMopen.mem_nhds h0M
    have hμAt : ContDiffAt ℝ (⊤ : ℕ∞) μ 0 := hμ.contDiffAt hMnhds
    have hψAt : ContDiffAt ℝ (⊤ : ℕ∞) ψ 0 := hψ.contDiffAt hMnhds
    have hμ0_ne : μ 0 ≠ 0 := hμ0 0 h0M
    have heq0 : ∀ x ∈ M, -x 1 = μ x * partialDeriv ψ 0 x := fun x hx ↦ by
      have hc := hif.pfaffianComponent_eq 0 hx
      simpa [pfaffianComponent_apply] using hc
    have heq1 : ∀ x ∈ M, x 0 = μ x * partialDeriv ψ 1 x := fun x hx ↦ by
      have hc := hif.pfaffianComponent_eq 1 hx
      simpa [pfaffianComponent_apply] using hc
    have hdψ0_zero : partialDeriv ψ 0 0 = 0 := by
      have h0 := heq0 0 h0M
      simp only [PiLp.zero_apply, neg_zero, zero_eq_mul] at h0
      exact h0.resolve_left hμ0_ne
    have hdψ1_zero : partialDeriv ψ 1 0 = 0 := by
      have h1 := heq1 0 h0M
      simp only [PiLp.zero_apply, zero_eq_mul] at h1
      exact h1.resolve_left hμ0_ne
    have hfderivψ : DifferentiableAt ℝ (fderiv ℝ ψ) 0 :=
      (hψAt.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    have hdψ : ∀ i : Fin 2, DifferentiableAt ℝ (partialDeriv ψ i) 0 := fun i ↦ by
      rw [partialDeriv_def]
      let ev : (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
      exact ev.differentiableAt.comp 0 hfderivψ
    have hμd : DifferentiableAt ℝ μ 0 := hμAt.differentiableAt (by simp)
    have hgerms0 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(p1 x)) =ᶠ[𝓝 0]
        fun x ↦ μ x * partialDeriv ψ 0 x :=
      eventually_of_mem hMnhds fun x hx ↦ heq0 x hx
    have hgerms1 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ p0 x) =ᶠ[𝓝 0]
        fun x ↦ μ x * partialDeriv ψ 1 x :=
      eventually_of_mem hMnhds fun x hx ↦ heq1 x hx
    have hlhs0 :
        partialDeriv (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(p1 x)) 1 0 = -1 := by
      rw [partialDeriv_neg, partialDeriv_apply, p1.fderiv]
      simp [p1]
    have hrhs0 :
        partialDeriv (fun x ↦ μ x * partialDeriv ψ 0 x) 1 0 =
          μ 0 * fderiv ℝ (fderiv ℝ ψ) 0
            (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) := by
      rw [partialDeriv_apply, fderiv_fun_mul hμd (hdψ 0)]
      simp only [add_apply, smul_apply, smul_eq_mul, hdψ0_zero,
        ← partialDeriv_apply (partialDeriv ψ 0) 1 0, fderiv_partialDeriv_apply hfderivψ 0 1]
      ring
    have hlhs1 :
        partialDeriv (fun x : EuclideanSpace ℝ (Fin 2) ↦ p0 x) 0 0 = 1 := by
      rw [partialDeriv_apply, p0.fderiv]
      simp [p0]
    have hrhs1 :
        partialDeriv (fun x ↦ μ x * partialDeriv ψ 1 x) 0 0 =
          μ 0 * fderiv ℝ (fderiv ℝ ψ) 0
            (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
      rw [partialDeriv_apply, fderiv_fun_mul hμd (hdψ 1)]
      simp only [add_apply, smul_apply, smul_eq_mul, hdψ1_zero,
        ← partialDeriv_apply (partialDeriv ψ 1) 0 0, fderiv_partialDeriv_apply hfderivψ 1 0]
      ring
    have eqA : -1 =
        μ 0 * fderiv ℝ (fderiv ℝ ψ) 0
          (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) :=
      (hlhs0.symm.trans (partialDeriv_congr_of_eventuallyEq hgerms0 1)).trans hrhs0
    have eqB : 1 =
        μ 0 * fderiv ℝ (fderiv ℝ ψ) 0
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) :=
      (hlhs1.symm.trans (partialDeriv_congr_of_eventuallyEq hgerms1 0)).trans hrhs1
    have hsymm :
        fderiv ℝ (fderiv ℝ ψ) 0 (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) =
          fderiv ℝ (fderiv ℝ ψ) 0 (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) :=
      (hψAt.isSymmSndFDerivAt (by simp)).eq
        (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)
    rw [hsymm] at eqA
    linarith

end Papers.arxiv_2110_08337
