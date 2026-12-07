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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Calculus.DifferentialForm.Exact

import TauCeti.Analysis.Calculus.DifferentialForm.Basic

/-!
# Pfaffian Forms, Integrating Factors, and Clairaut's Quantity on `ℝⁿ`

This module formalizes the foundational definitions for differential `1`-forms (Pfaffian forms),
integrating factors, Clairaut's three-index integrability quantity `ℜ_{ijk}`, surrounding
coordinate lines, and local and global almost-everywhere integrability on open subsets of Euclidean
`n`-space `EuclideanSpace ℝ (Fin n)`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2110.08337».pfaffianComponent`: coordinate component `F_i` of a `1`-form on
  `EuclideanSpace ℝ (Fin n)`.
* `Papers.«arxiv-2110.08337».pfaffianFormOfComponents`: assembly `∑ i, F_i dx_i` of a `1`-form
  from its `n` coordinate component functions.
* `Papers.«arxiv-2110.08337».IsPfaffianFormOn`: smooth (`C^∞`) Pfaffian form on an open subset
  `B ⊆ ℝⁿ`.
* `Papers.«arxiv-2110.08337».IsNonsingularOn` / `IsNotIdenticallyNullOn`: pointwise
  nowhere-vanishing non-singularity on `B` and non-identically-null predicate on `B`.
* `Papers.«arxiv-2110.08337».IsIntegratingFactorOn` / `IsIntegrableOn`: representation
  `δξ = μ dψ` with nowhere-zero `μ` on an open set `A` and integrating factor `μ⁻¹`.
* `Papers.«arxiv-2110.08337».IsLocallyIntegrableOn`: local integrability around every point of an
  open set `B`.
* `Papers.«arxiv-2110.08337».clairautTerm`: Clairaut's three-index quantity `ℜ_{ijk}`.
* `Papers.«arxiv-2110.08337».surroundingLine` / `IsGloballyIntegrableAEOn`: coordinate surrounding
  lines `Π(x_i)` and global integrability outside a Lebesgue null subset of `B`.

## Source correspondence

* `arXiv:2110.08337v3`, Definition 1.1 (`main.tex:67-72`):
  `IsPfaffianFormOn`, `pfaffianComponent`, `pfaffianFormOfComponents`,
  `isPfaffianFormOn_iff_components`.
* `arXiv:2110.08337v3`, Definition 1.2 (`main.tex:80-85`):
  `IsIntegratingFactorOn`, `integratingFactor`, `IsIntegrableOn`, `IsExactOn.isIntegrableOn`.
* `arXiv:2110.08337v3`, Definition 2.1 (`main.tex:115-116`):
  `IsLocallyIntegrableOn`.
* `arXiv:2110.08337v3`, Lemma 1 (`main.tex:215-223`, formula):
  `clairautTerm`.
* `arXiv:2110.08337v3`, Definition 3.1 (`main.tex:514-515`) and Section 3
  (`main.tex:512`): `surroundingLine`, `IsGloballyIntegrableAEOn`.

## Formalization notes

In `arXiv:2110.08337v3` (`main.tex:78`), "non-singular in `B`" is parenthetically glossed as
"not identically null on all `B`" (`IsNotIdenticallyNullOn`) rather than the standard geometric
condition of vanishing at no point of `B` (`IsNonsingularOn`, which the proofs subsequently use at
`main.tex:143`, `main.tex:506`, and `main.tex:536`). Both predicates are formalized here; companion
modules establish the repaired theorems under `IsNonsingularOn` together with polynomial
counterexamples refuting the statements under `IsNotIdenticallyNullOn` alone. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2110_08337

open Set MeasureTheory
open scoped RealInnerProductSpace

/-! ### Coordinate components and assembly of `1`-forms on `ℝⁿ` -/

/-- The `i`-th coordinate component `F_i(x) = ω_x(e_i)` of a differential `1`-form `ω` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def pfaffianComponent {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ω x (fun _ ↦ EuclideanSpace.single i 1)

theorem pfaffianComponent_def {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (i : Fin n) :
    pfaffianComponent ω i = fun x ↦ ω x (fun _ ↦ EuclideanSpace.single i 1) := by
  rfl

@[simp]
theorem pfaffianComponent_apply {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    pfaffianComponent ω i x = ω x (fun _ ↦ EuclideanSpace.single i 1) := by
  rfl

/-- The constant coordinate `1`-form `dx_i` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def coordOneForm {n : ℕ} (i : Fin n) :
    EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin n)) ℝ (0 : Fin 1)
    (EuclideanSpace.proj i)

theorem coordOneForm_def {n : ℕ} (i : Fin n) :
    coordOneForm i =
      ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin n)) ℝ (0 : Fin 1)
        (EuclideanSpace.proj i) := by
  rfl

@[simp]
theorem coordOneForm_apply {n : ℕ} (i : Fin n) (v : Fin 1 → EuclideanSpace ℝ (Fin n)) :
    coordOneForm i v = v 0 i := by
  simp [coordOneForm]

/-- The Pfaffian `1`-form `δξ = ∑ i, F_i(x) dx_i` assembled from `n` scalar component functions
`F : Fin n → EuclideanSpace ℝ (Fin n) → ℝ`. -/
noncomputable def pfaffianFormOfComponents {n : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ :=
  ∑ i : Fin n, F i x • coordOneForm i

theorem pfaffianFormOfComponents_def {n : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) :
    pfaffianFormOfComponents F = fun x ↦ ∑ i : Fin n, F i x • coordOneForm i := by
  rfl

@[simp]
theorem pfaffianFormOfComponents_apply {n : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (v : Fin 1 → EuclideanSpace ℝ (Fin n)) :
    pfaffianFormOfComponents F x v = ∑ i : Fin n, F i x * v 0 i := by
  simp [pfaffianFormOfComponents]

/-- Extracting the `i`-th coordinate component of `pfaffianFormOfComponents F` recovers `F i`. -/
theorem pfaffianComponent_pfaffianFormOfComponents {n : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    pfaffianComponent (pfaffianFormOfComponents F) i x = F i x := by
  simp [pfaffianComponent]

/-- Evaluation of any `1`-form on `EuclideanSpace ℝ (Fin n)` expands in the standard coordinates as
`∑ i, F_i(x) v_i`. -/
theorem oneForm_apply_eq_sum_pfaffianComponent {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (v : Fin 1 → EuclideanSpace ℝ (Fin n)) :
    ω x v = ∑ i : Fin n, pfaffianComponent ω i x * v 0 i := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin n)) ℝ (0 : Fin 1)).symm
      (ω x)
  have hL : ∀ w : Fin 1 → EuclideanSpace ℝ (Fin n), ω x w = L (w 0) := fun w ↦ by
    have h1 := (ContinuousAlternatingMap.ofSubsingleton ℝ
      (EuclideanSpace ℝ (Fin n)) ℝ (0 : Fin 1)).apply_symm_apply (ω x)
    exact (DFunLike.congr_fun h1 w).symm
  have hexp : v 0 = ∑ i : Fin n, (v 0 i) • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hL v, hexp, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, pfaffianComponent_apply, hL]

@[simp]
theorem pfaffianFormOfComponents_pfaffianComponent {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) :
    pfaffianFormOfComponents (pfaffianComponent ω) = ω := by
  ext x v
  rw [pfaffianFormOfComponents_apply, oneForm_apply_eq_sum_pfaffianComponent]

/-- The `i`-th coordinate component of an exact differential `dψ` is `(∂ψ / ∂x_i)`. -/
theorem pfaffianComponent_differentialOneForm {n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    pfaffianComponent (TauCeti.differentialOneForm ℝ ψ) i x =
      fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
  simp [pfaffianComponent, TauCeti.differentialOneForm_apply]

/-- Vector field `x ↦ (F_1(x), ..., F_n(x))` dual to a `1`-form `ω` with respect to the standard
Euclidean inner product. -/
noncomputable def pfaffianVectorField {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ pfaffianComponent ω i x

theorem pfaffianVectorField_def {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) :
    pfaffianVectorField ω = fun x ↦ WithLp.toLp 2 fun i : Fin n ↦ pfaffianComponent ω i x := by
  rfl

@[simp]
theorem pfaffianVectorField_apply {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    pfaffianVectorField ω x i = pfaffianComponent ω i x := by
  rfl

/-- Pairing a `1`-form `ω` with a vector `v` equals the Euclidean inner product with
`pfaffianVectorField ω x`. -/
theorem inner_pfaffianVectorField_eq {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (pfaffianVectorField ω x) v = ω x (fun _ ↦ v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, oneForm_apply_eq_sum_pfaffianComponent]
  simp [dotProduct, mul_comm]

/-- Partial derivative `∂f / ∂x_i` of a scalar function `f : EuclideanSpace ℝ (Fin n) → ℝ` at `x`
along the `i`-th standard basis vector. -/
noncomputable def partialDeriv {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

theorem partialDeriv_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n) :
    partialDeriv f i = fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1) := by
  rfl

@[simp]
theorem partialDeriv_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv f i x = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  rfl

/-! ### Smoothness, exactness, non-singularity, and integrability -/

/-- A `1`-form `ω` is a smooth (`C^∞`) Pfaffian form on `B ⊆ ℝⁿ` if `B` is open and `ω` is smooth
on `B`. -/
def IsPfaffianFormOn {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (B : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen B ∧ ContDiffOn ℝ (⊤ : ℕ∞) ω B

@[simp]
theorem isPfaffianFormOn_iff {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (B : Set (EuclideanSpace ℝ (Fin n))) :
    IsPfaffianFormOn ω B ↔ IsOpen B ∧ ContDiffOn ℝ (⊤ : ℕ∞) ω B := by
  rfl

/-- A `1`-form `ω` is `C^r` on `s` if and only if each coordinate component `pfaffianComponent ω i`
is `C^r` on `s`. -/
theorem contDiffOn_oneForm_iff_components {n : ℕ} {r : WithTop ℕ∞}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} :
    ContDiffOn ℝ r ω s ↔ ∀ i : Fin n, ContDiffOn ℝ r (pfaffianComponent ω i) s := by
  constructor
  · intro hω i
    let ev : (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ℝ
        (fun _ ↦ EuclideanSpace.single i 1)
    exact ev.contDiff.comp_contDiffOn hω
  · intro hF
    rw [← pfaffianFormOfComponents_pfaffianComponent ω]
    refine ContDiffOn.sum fun i _ ↦ ?_
    exact (hF i).smul contDiffOn_const

/-- Coordinate characterization of `IsPfaffianFormOn`: `B` is open and all `n` component functions
`F_i` are `C^∞` on `B`. -/
theorem isPfaffianFormOn_iff_components {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))} :
    IsPfaffianFormOn ω B ↔
      IsOpen B ∧ ∀ i : Fin n, ContDiffOn ℝ (⊤ : ℕ∞) (pfaffianComponent ω i) B := by
  rw [isPfaffianFormOn_iff, contDiffOn_oneForm_iff_components]

/-- Restricting a smooth Pfaffian form to an open subset preserves `IsPfaffianFormOn`. -/
theorem IsPfaffianFormOn.mono_open {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {B A : Set (EuclideanSpace ℝ (Fin n))}
    (hω : IsPfaffianFormOn ω B) (hA : IsOpen A) (hAB : A ⊆ B) :
    IsPfaffianFormOn ω A :=
  ⟨hA, hω.2.mono hAB⟩

/-- A `1`-form `ω` is pointwise non-singular (nowhere-vanishing) on `B` if `ω x ≠ 0` at every
point `x ∈ B`. -/
def IsNonsingularOn {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (B : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ B, ω x ≠ 0

@[simp]
theorem isNonsingularOn_iff {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (B : Set (EuclideanSpace ℝ (Fin n))) :
    IsNonsingularOn ω B ↔ ∀ x ∈ B, ω x ≠ 0 := by
  rfl

/-- Pointwise non-singularity on `B` is equivalent to the existence of a non-zero coordinate
component `F_i(x) ≠ 0` at every `x ∈ B`. -/
theorem isNonsingularOn_iff_exists_component_ne_zero {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))} :
    IsNonsingularOn ω B ↔ ∀ x ∈ B, ∃ i : Fin n, pfaffianComponent ω i x ≠ 0 := by
  refine forall₂_congr fun x _ ↦ ?_
  constructor
  · intro hne
    by_contra! hall
    apply hne
    ext v
    rw [oneForm_apply_eq_sum_pfaffianComponent]
    simp_rw [hall, zero_mul, Finset.sum_const_zero]
    rfl
  · rintro ⟨i, hi⟩ hzero
    exact hi (by simp [pfaffianComponent, hzero])

/-- A `1`-form `ω` is not identically null on `B` if `ω x ≠ 0` for at least one `x ∈ B`. -/
def IsNotIdenticallyNullOn {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (B : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ x ∈ B, ω x ≠ 0

@[simp]
theorem isNotIdenticallyNullOn_iff {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (B : Set (EuclideanSpace ℝ (Fin n))) :
    IsNotIdenticallyNullOn ω B ↔ ∃ x ∈ B, ω x ≠ 0 := by
  rfl

/-- Every nowhere-vanishing `1`-form on a nonempty set `B` is not identically null on `B`. -/
theorem IsNonsingularOn.isNotIdenticallyNullOn {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hns : IsNonsingularOn ω B) (hne : B.Nonempty) :
    IsNotIdenticallyNullOn ω B :=
  let ⟨x, hx⟩ := hne
  ⟨x, hx, hns x hx⟩

/-- A `1`-form `ω` is an exact differential on an open set `A` if `ω = dξ` on `A` for a smooth
function `ξ`. -/
def IsExactOn {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen A ∧ ∃ ξ : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiffOn ℝ (⊤ : ℕ∞) ξ A ∧ ∀ x ∈ A, ω x = TauCeti.differentialOneForm ℝ ξ x

@[simp]
theorem isExactOn_iff {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    IsExactOn ω A ↔
      IsOpen A ∧ ∃ ξ : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) ξ A ∧ ∀ x ∈ A, ω x = TauCeti.differentialOneForm ℝ ξ x := by
  rfl

/-- A `1`-form `ω` on an open set `A` is an inexact differential if it is not exact on `A`. -/
def IsInexactOn {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen A ∧ ¬ IsExactOn ω A

@[simp]
theorem isInexactOn_iff {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    IsInexactOn ω A ↔ IsOpen A ∧ ¬ IsExactOn ω A := by
  rfl

/-- The reciprocal function `μ⁻¹`, called the integrating factor when `δξ = μ dψ` with `μ ≠ 0`. -/
noncomputable def integratingFactor {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (μ x)⁻¹

theorem integratingFactor_def {n : ℕ} (μ : EuclideanSpace ℝ (Fin n) → ℝ) :
    integratingFactor μ = fun x ↦ (μ x)⁻¹ := by
  rfl

@[simp]
theorem integratingFactor_apply {n : ℕ} (μ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    integratingFactor μ x = (μ x)⁻¹ := by
  rfl

/-- Functions `(μ, ψ)` witness integrability `δξ = μ dψ` of `ω` on `A` if `μ` and `ψ` are smooth
on `A`, `μ` vanishes nowhere on `A`, and `ω x = μ x • dψ x` for every `x ∈ A`. -/
def IsIntegratingFactorOn {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (μ ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) μ A ∧ ContDiffOn ℝ (⊤ : ℕ∞) ψ A ∧
    (∀ x ∈ A, μ x ≠ 0) ∧
    ∀ x ∈ A, ω x = μ x • TauCeti.differentialOneForm ℝ ψ x

@[simp]
theorem isIntegratingFactorOn_iff {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (μ ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    IsIntegratingFactorOn ω μ ψ A ↔
      ContDiffOn ℝ (⊤ : ℕ∞) μ A ∧ ContDiffOn ℝ (⊤ : ℕ∞) ψ A ∧
        (∀ x ∈ A, μ x ≠ 0) ∧
        ∀ x ∈ A, ω x = μ x • TauCeti.differentialOneForm ℝ ψ x := by
  rfl

/-- Multiplying `ω` by its integrating factor `μ⁻¹` produces the exact differential `dψ` on `A`. -/
theorem IsIntegratingFactorOn.integratingFactor_smul_eq {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {μ ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsIntegratingFactorOn ω μ ψ A) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ A) :
    integratingFactor μ x • ω x = TauCeti.differentialOneForm ℝ ψ x := by
  rcases h with ⟨_, _, hμ0, hω⟩
  rw [integratingFactor_apply, hω x hx, smul_smul, inv_mul_cancel₀ (hμ0 x hx), one_smul]

/-- Component identity `F_i(x) = μ(x) (∂ψ / ∂x_i)(x)` for an integrating factor pair `(μ, ψ)`. -/
theorem IsIntegratingFactorOn.pfaffianComponent_eq {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {μ ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsIntegratingFactorOn ω μ ψ A) (i : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ A) :
    pfaffianComponent ω i x = μ x * partialDeriv ψ i x := by
  rcases h with ⟨_, _, _, hω⟩
  simp [pfaffianComponent, hω x hx, partialDeriv]

/-- A Pfaffian form `ω` is integrable on an open set `A` if there exist smooth functions `μ` and
`ψ` on `A` with `μ x ≠ 0` and `ω = μ dψ` on `A`. -/
def IsIntegrableOn {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen A ∧ ∃ μ ψ : EuclideanSpace ℝ (Fin n) → ℝ, IsIntegratingFactorOn ω μ ψ A

@[simp]
theorem isIntegrableOn_iff {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    IsIntegrableOn ω A ↔
      IsOpen A ∧ ∃ μ ψ : EuclideanSpace ℝ (Fin n) → ℝ, IsIntegratingFactorOn ω μ ψ A := by
  rfl

/-- Restricting an integrable Pfaffian form to an open subset preserves `IsIntegrableOn`. -/
theorem IsIntegrableOn.mono_open {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {B A : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsIntegrableOn ω B) (hA : IsOpen A) (hAB : A ⊆ B) :
    IsIntegrableOn ω A := by
  rcases h with ⟨_, μ, ψ, hμ, hψ, hμ0, hω⟩
  exact ⟨hA, μ, ψ, hμ.mono hAB, hψ.mono hAB, fun x hx ↦ hμ0 x (hAB hx),
    fun x hx ↦ hω x (hAB hx)⟩

/-- Every exact Pfaffian form `ω = dξ` on an open set `A` is integrable on `A` (with `μ ≡ 1`). -/
theorem IsExactOn.isIntegrableOn {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (h : IsExactOn ω A) :
    IsIntegrableOn ω A := by
  rcases h with ⟨hA, ξ, hξ, hω⟩
  refine ⟨hA, fun _ ↦ 1, ξ, contDiffOn_const, hξ, fun _ _ ↦ one_ne_zero, fun x hx ↦ ?_⟩
  simp [hω x hx]

/-! ### Local integrability, Clairaut's quantity `ℜ_{ijk}`, and global integrability -/

/-- A Pfaffian form `ω` is locally integrable on `B` if `B` is open and every point `p ∈ B` admits
an open neighborhood `M ⊆ B` on which `ω` is integrable. -/
def IsLocallyIntegrableOn {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (B : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen B ∧ ∀ p ∈ B, ∃ M ⊆ B, IsOpen M ∧ p ∈ M ∧ IsIntegrableOn ω M

@[simp]
theorem isLocallyIntegrableOn_iff {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (B : Set (EuclideanSpace ℝ (Fin n))) :
    IsLocallyIntegrableOn ω B ↔
      IsOpen B ∧ ∀ p ∈ B, ∃ M ⊆ B, IsOpen M ∧ p ∈ M ∧ IsIntegrableOn ω M := by
  rfl

/-- Global integrability on an open set `B` implies local integrability on `B`. -/
theorem IsIntegrableOn.isLocallyIntegrableOn {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))} (h : IsIntegrableOn ω B) :
    IsLocallyIntegrableOn ω B :=
  ⟨h.1, fun _ hp ↦ ⟨B, Subset.rfl, h.1, hp, h⟩⟩

/-- Restricting a locally integrable Pfaffian form to an open subset preserves
`IsLocallyIntegrableOn`. -/
theorem IsLocallyIntegrableOn.mono_open {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {B U : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsLocallyIntegrableOn ω B) (hU : IsOpen U) (hUB : U ⊆ B) :
    IsLocallyIntegrableOn ω U := by
  refine ⟨hU, fun p hp ↦ ?_⟩
  obtain ⟨M, hMB, hMo, hpM, hint⟩ := h.2 p (hUB hp)
  exact ⟨M ∩ U, inter_subset_right, hMo.inter hU, ⟨hpM, hp⟩,
    hint.mono_open (hMo.inter hU) inter_subset_left⟩

/-- Clairaut's three-index integrability expression
`ℜ_{ijk} = F_i (∂_j F_k - ∂_k F_j) + F_j (∂_k F_i - ∂_i F_k) + F_k (∂_i F_j - ∂_j F_i)`. -/
noncomputable def clairautTerm {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (i j k : Fin n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  pfaffianComponent ω i x *
      (partialDeriv (pfaffianComponent ω k) j x - partialDeriv (pfaffianComponent ω j) k x) +
    pfaffianComponent ω j x *
      (partialDeriv (pfaffianComponent ω i) k x - partialDeriv (pfaffianComponent ω k) i x) +
    pfaffianComponent ω k x *
      (partialDeriv (pfaffianComponent ω j) i x - partialDeriv (pfaffianComponent ω i) j x)

theorem clairautTerm_def {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (i j k : Fin n) :
    clairautTerm ω i j k = fun x ↦
      pfaffianComponent ω i x *
          (partialDeriv (pfaffianComponent ω k) j x -
            partialDeriv (pfaffianComponent ω j) k x) +
        pfaffianComponent ω j x *
          (partialDeriv (pfaffianComponent ω i) k x -
            partialDeriv (pfaffianComponent ω k) i x) +
        pfaffianComponent ω k x *
          (partialDeriv (pfaffianComponent ω j) i x -
            partialDeriv (pfaffianComponent ω i) j x) := by
  rfl

/-- Pointwise unfolding of `clairautTerm ω i j k x`. -/
theorem clairautTerm_apply {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (i j k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    clairautTerm ω i j k x =
      pfaffianComponent ω i x *
          (partialDeriv (pfaffianComponent ω k) j x -
            partialDeriv (pfaffianComponent ω j) k x) +
        pfaffianComponent ω j x *
          (partialDeriv (pfaffianComponent ω i) k x -
            partialDeriv (pfaffianComponent ω k) i x) +
        pfaffianComponent ω k x *
          (partialDeriv (pfaffianComponent ω j) i x -
            partialDeriv (pfaffianComponent ω i) j x) := by
  rfl

/-- Cyclic permutation invariance `ℜ_{jki} = ℜ_{ijk}` of Clairaut's expression. -/
theorem clairautTerm_cyclic {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (i j k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    clairautTerm ω j k i x = clairautTerm ω i j k x := by
  simp only [clairautTerm_apply]
  ring

/-- Skew-symmetry `ℜ_{jik} = -ℜ_{ijk}` under swapping the first two indices. -/
theorem clairautTerm_swap_ij {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (i j k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    clairautTerm ω j i k x = -clairautTerm ω i j k x := by
  simp only [clairautTerm_apply]
  ring

/-- Skew-symmetry `ℜ_{ikj} = -ℜ_{ijk}` under swapping the last two indices. -/
theorem clairautTerm_swap_jk {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (i j k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    clairautTerm ω i k j x = -clairautTerm ω i j k x := by
  simp only [clairautTerm_apply]
  ring

/-- Skew-symmetry `ℜ_{kji} = -ℜ_{ijk}` under swapping the first and third indices. -/
theorem clairautTerm_swap_ik {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (i j k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    clairautTerm ω k j i x = -clairautTerm ω i j k x := by
  simp only [clairautTerm_apply]
  ring

@[simp]
theorem clairautTerm_self_ij {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (i k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    clairautTerm ω i i k x = 0 := by
  simp only [clairautTerm_apply]
  ring

@[simp]
theorem clairautTerm_self_jk {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    clairautTerm ω i j j x = 0 := by
  simp only [clairautTerm_apply]
  ring

@[simp]
theorem clairautTerm_self_ik {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    clairautTerm ω i j i x = 0 := by
  simp only [clairautTerm_apply]
  ring

/-- Expression of `clairautTerm ω i j k x` in terms of `extDeriv ω x` on standard basis vectors,
showing `ℜ_{ijk} = (ω ∧ dω)(e_i, e_j, e_k)`. -/
theorem clairautTerm_eq_extDeriv {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hω : DifferentiableAt ℝ ω x) (i j k : Fin n) :
    clairautTerm ω i j k x =
      ω x (fun _ ↦ EuclideanSpace.single i 1) *
          extDeriv ω x ![EuclideanSpace.single j 1, EuclideanSpace.single k 1] +
        ω x (fun _ ↦ EuclideanSpace.single j 1) *
          extDeriv ω x ![EuclideanSpace.single k 1, EuclideanSpace.single i 1] +
        ω x (fun _ ↦ EuclideanSpace.single k 1) *
          extDeriv ω x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
  simp only [clairautTerm_apply, pfaffianComponent_apply, partialDeriv_apply,
    TauCeti.extDeriv_apply_pair_of_differentiableAt hω]
  rfl

/-- The surrounding line `Π(x_i)` to a point `p ∈ ℝⁿ` associated with the free coordinate `x_i`,
consisting of all points agreeing with `p` in every coordinate `j ≠ i`. -/
def surroundingLine {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {q | ∀ j : Fin n, j ≠ i → q j = p j}

theorem surroundingLine_def {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    surroundingLine p i = {q | ∀ j : Fin n, j ≠ i → q j = p j} := by
  rfl

@[simp]
theorem mem_surroundingLine_iff {n : ℕ} {p q : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    q ∈ surroundingLine p i ↔ ∀ j : Fin n, j ≠ i → q j = p j := by
  rfl

/-- Every point `p` belongs to its own surrounding line `surroundingLine p i`. -/
theorem self_mem_surroundingLine {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    p ∈ surroundingLine p i :=
  fun _ _ ↦ rfl

/-- Parametrization of the surrounding line `surroundingLine p i` as `{p + s • e_i | s ∈ ℝ}`. -/
theorem mem_surroundingLine_iff_exists_add_smul {n : ℕ}
    {p q : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    q ∈ surroundingLine p i ↔ ∃ s : ℝ, q = p + s • EuclideanSpace.single i (1 : ℝ) := by
  constructor
  · intro h
    refine ⟨q i - p i, ?_⟩
    ext j
    by_cases hji : j = i
    · subst hji
      simp
    · simp [hji, h j hji]
  · rintro ⟨s, rfl⟩ j hji
    simp [hji]

/-- Global almost-everywhere integrability of `ω` on an open set `B ⊆ ℝⁿ`: there exists a Lebesgue
measure-zero subset `Z ⊆ B` such that `ω` is integrable on the open full-measure complement
`B \ Z`. -/
def IsGloballyIntegrableAEOn {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (B : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen B ∧ ∃ Z ⊆ B, volume Z = 0 ∧ IsIntegrableOn ω (B \ Z)

@[simp]
theorem isGloballyIntegrableAEOn_iff {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (B : Set (EuclideanSpace ℝ (Fin n))) :
    IsGloballyIntegrableAEOn ω B ↔
      IsOpen B ∧ ∃ Z ⊆ B, volume Z = 0 ∧ IsIntegrableOn ω (B \ Z) := by
  rfl

/-- Global integrability on `B` implies global almost-everywhere integrability on `B` (`Z = ∅`). -/
theorem IsIntegrableOn.isGloballyIntegrableAEOn {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))} (h : IsIntegrableOn ω B) :
    IsGloballyIntegrableAEOn ω B :=
  ⟨h.1, ∅, empty_subset B, measure_empty, by simpa using h⟩

end Papers.arxiv_2110_08337
