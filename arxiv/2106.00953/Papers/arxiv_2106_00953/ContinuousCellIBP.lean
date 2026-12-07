module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang,
   "Convergence analysis of a Lagrangian numerical scheme in computing effective diffusivity of
   3D time-dependent flows", arXiv:2106.00953 (v1), https://arxiv.org/abs/2106.00953. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00953.Defs
public import TauCeti.Analysis.Fourier.Torus.Smooth

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Periodic Integration by Parts and Uniqueness for `arxiv-2106.00953`

Provides torus-lifting bridges between `SpaceTimeTorus d` and `UnitAddTorus (Fin (d + 1))`,
smoothness closure properties, periodic integration-by-parts identities for $\partial_\tau$,
$\partial_{x_i}$, advection $\mathbf{v} \cdot \nabla_{\mathbf{x}}$, $\Delta_{\mathbf{x}}$,
and the Kolmogorov operator $\mathcal{L}$, together with uniqueness of smooth spatial mean-zero
solutions to $\mathcal{L} u = f$ (`arXiv:2106.00953v1`).

## Main declarations

* `Papers.«arxiv-2106.00953».liftToTorus`, `Papers.«arxiv-2106.00953».dropFromTorus`,
  `Papers.«arxiv-2106.00953».liftToTorus_mem_smoothFunctions`,
  `Papers.«arxiv-2106.00953».isSmoothSpaceTime_dropFromTorus`,
  `Papers.«arxiv-2106.00953».integral_spaceTime_eq`,
  `Papers.«arxiv-2106.00953».mFourierCoeff_lineDeriv_single`,
  `Papers.«arxiv-2106.00953».integral_partialSpace_slice_eq_zero`
* `Papers.«arxiv-2106.00953».integral_partialTau_eq_zero`,
  `Papers.«arxiv-2106.00953».integral_mul_partialTau_eq_zero`,
  `Papers.«arxiv-2106.00953».integral_self_mul_partialTau_eq_zero`,
  `Papers.«arxiv-2106.00953».integral_partialSpace_eq_zero`,
  `Papers.«arxiv-2106.00953».integral_mul_partialSpace_eq_zero`,
  `Papers.«arxiv-2106.00953».integral_mul_advection_add_eq_zero`,
  `Papers.«arxiv-2106.00953».integral_mul_advection_eq_zero`,
  `Papers.«arxiv-2106.00953».integral_mul_laplacianSpace_eq`,
  `Papers.«arxiv-2106.00953».integral_mul_kolmogorovOp`
* `Papers.«arxiv-2106.00953».kolmogorovOp_eq_zero_implies_const`,
  `Papers.«arxiv-2106.00953».kolmogorovOp_inj_of_meanZero`
-/

public section

noncomputable section

open MeasureTheory Complex Filter Set
open scoped ContDiff Real Topology

namespace Papers.arxiv_2106_00953

section TorusBridge

/-- Constant functions on `SpaceTimeTorus d` are $C^\infty$. -/
theorem isSmoothSpaceTime_const {d : ℕ} (c : ℝ) : IsSmoothSpaceTime d (fun _ ↦ c) := by
  rw [isSmoothSpaceTime_iff]; exact contDiff_const

/-- Differences of $C^\infty$ functions on `SpaceTimeTorus d` are $C^\infty$. -/
theorem isSmoothSpaceTime_sub {d : ℕ} {f g : SpaceTimeTorus d → ℝ}
    (hf : IsSmoothSpaceTime d f) (hg : IsSmoothSpaceTime d g) :
    IsSmoothSpaceTime d (fun p ↦ f p - g p) := by
  rw [isSmoothSpaceTime_iff] at hf hg ⊢; exact hf.sub hg

/-- Products of $C^\infty$ functions on `SpaceTimeTorus d` are $C^\infty$. -/
theorem isSmoothSpaceTime_mul {d : ℕ} {f g : SpaceTimeTorus d → ℝ}
    (hf : IsSmoothSpaceTime d f) (hg : IsSmoothSpaceTime d g) :
    IsSmoothSpaceTime d (fun p ↦ f p * g p) := by
  rw [isSmoothSpaceTime_iff] at hf hg ⊢; exact hf.mul hg

/-- Finite sums of $C^\infty$ functions on `SpaceTimeTorus d` are $C^\infty$. -/
theorem isSmoothSpaceTime_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → SpaceTimeTorus d → ℝ} (hf : ∀ i ∈ s, IsSmoothSpaceTime d (f i)) :
    IsSmoothSpaceTime d (fun p ↦ ∑ i ∈ s, f i p) := by
  rw [isSmoothSpaceTime_iff]; exact ContDiff.sum fun i hi ↦ isSmoothSpaceTime_iff.mp (hf i hi)

/-- Any continuous function on `SpaceTimeTorus d` is Haar-integrable. -/
theorem integrable_of_cont_st {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : SpaceTimeTorus d → E} (hf : Continuous f) : Integrable f (volume : Measure _) :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Lift a real function on `SpaceTimeTorus d` to a complex function on
`UnitAddTorus (Fin (d + 1))`. -/
def liftToTorus {d : ℕ} (f : SpaceTimeTorus d → ℝ) : UnitAddTorus (Fin (d + 1)) → ℂ :=
  fun z ↦ (f ((spaceTimeEquiv d).symm z) : ℂ)

/-- Definitional unfolding of `liftToTorus`. -/
theorem liftToTorus_def {d : ℕ} (f : SpaceTimeTorus d → ℝ) :
    liftToTorus f = fun z ↦ (f ((spaceTimeEquiv d).symm z) : ℂ) := by
  rfl

/-- Pointwise evaluation of `liftToTorus`. -/
@[simp] theorem liftToTorus_apply {d : ℕ} (f : SpaceTimeTorus d → ℝ)
    (z : UnitAddTorus (Fin (d + 1))) :
    liftToTorus f z = (f ((spaceTimeEquiv d).symm z) : ℂ) := by
  rfl

/-- Restrict the real part of a complex function on `UnitAddTorus (Fin (d + 1))` back to
`SpaceTimeTorus d`. -/
def dropFromTorus {d : ℕ} (g : UnitAddTorus (Fin (d + 1)) → ℂ) : SpaceTimeTorus d → ℝ :=
  fun p ↦ (g (spaceTimeEquiv d p)).re

/-- Definitional unfolding of `dropFromTorus`. -/
theorem dropFromTorus_def {d : ℕ} (g : UnitAddTorus (Fin (d + 1)) → ℂ) :
    dropFromTorus g = fun p ↦ (g (spaceTimeEquiv d p)).re := by
  rfl

/-- Pointwise evaluation of `dropFromTorus`. -/
@[simp] theorem dropFromTorus_apply {d : ℕ} (g : UnitAddTorus (Fin (d + 1)) → ℂ)
    (p : SpaceTimeTorus d) :
    dropFromTorus g p = (g (spaceTimeEquiv d p)).re := by
  rfl

private def sliceToTorus {d : ℕ} (τ : UnitAddCircle) (f : SpaceTimeTorus d → ℝ) :
    UnitAddTorus (Fin d) → ℂ :=
  fun x ↦ (f (τ, x) : ℂ)

/-- Lifting a smooth function on `SpaceTimeTorus d` yields a member of `smoothFunctions`. -/
theorem liftToTorus_mem_smoothFunctions {d : ℕ} {f : SpaceTimeTorus d → ℝ}
    (hf : IsSmoothSpaceTime d f) :
    liftToTorus f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin (d + 1)) := by
  rw [TauCeti.UnitAddTorus.mem_smoothFunctions]
  have heq : (fun y : Fin (d + 1) → ℝ ↦ liftToTorus f fun k ↦ (y k : UnitAddCircle)) =
      fun y ↦ Complex.ofRealCLM (f (spaceTimeLift ((spaceTimeRealEquiv d).symm y).1
        ((spaceTimeRealEquiv d).symm y).2)) := by
    ext y
    simp only [liftToTorus_apply, spaceTimeEquiv_symm_apply, spaceTimeLift_apply,
      spaceTimeRealEquiv_symm_apply, Complex.ofRealCLM_apply]
    rfl
  rw [heq]
  exact Complex.ofRealCLM.contDiff.comp
    ((isSmoothSpaceTime_iff.mp hf).comp (spaceTimeRealEquiv d).symm.toContinuousLinearMap.contDiff)

/-- The real part on `SpaceTimeTorus d` of a smooth torus function is $C^\infty$. -/
theorem isSmoothSpaceTime_dropFromTorus {d : ℕ} {g : UnitAddTorus (Fin (d + 1)) → ℂ}
    (hg : g ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin (d + 1))) :
    IsSmoothSpaceTime d (dropFromTorus g) := by
  rw [isSmoothSpaceTime_iff]
  have heq : (fun q : ℝ × (Fin d → ℝ) ↦ dropFromTorus g (spaceTimeLift q.1 q.2)) =
      fun q ↦ Complex.reCLM (g fun k ↦ (spaceTimeRealEquiv d q k : UnitAddCircle)) := by
    ext q
    simp only [dropFromTorus_apply, spaceTimeEquiv_apply, spaceTimeLift_apply,
      spaceTimeRealEquiv_apply, Complex.reCLM_apply]
    congr 2
    ext k
    refine Fin.cases rfl (fun _ ↦ rfl) k
  rw [heq]
  exact Complex.reCLM.contDiff.comp ((TauCeti.UnitAddTorus.mem_smoothFunctions.1 hg).comp
    (spaceTimeRealEquiv d).toContinuousLinearMap.contDiff)

private theorem sliceToTorus_mem_smoothFunctions {d : ℕ} (τ : UnitAddCircle)
    {f : SpaceTimeTorus d → ℝ} (hf : IsSmoothSpaceTime d f) :
    sliceToTorus τ f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d) := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective τ
  rw [TauCeti.UnitAddTorus.mem_smoothFunctions]
  have heq : (fun x : Fin d → ℝ ↦ sliceToTorus (t : UnitAddCircle) f
      fun i ↦ (x i : UnitAddCircle)) =
      fun x ↦ Complex.ofRealCLM (f (spaceTimeLift t x)) := by
    ext x; simp [sliceToTorus, spaceTimeLift_apply]
  rw [heq]
  exact Complex.ofRealCLM.contDiff.comp
    ((isSmoothSpaceTime_iff.mp hf).comp (contDiff_const.prodMk contDiff_id))

private def spaceTimeMeasEquiv (d : ℕ) : SpaceTimeTorus d ≃ᵐ UnitAddTorus (Fin (d + 1)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ UnitAddCircle) 0).symm

private theorem spaceTimeMeasEquiv_apply {d : ℕ} (p : SpaceTimeTorus d) :
    spaceTimeMeasEquiv d p = spaceTimeEquiv d p := by
  ext k
  refine Fin.cases (by simp [spaceTimeMeasEquiv, spaceTimeEquiv_apply])
    (fun i ↦ by simp [spaceTimeMeasEquiv, spaceTimeEquiv_apply]) k

/-- Change of variables between Haar integrals on `SpaceTimeTorus d` and
`UnitAddTorus (Fin (d + 1))`. -/
theorem integral_spaceTime_eq {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : UnitAddTorus (Fin (d + 1)) → E) :
    ∫ p : SpaceTimeTorus d, g (spaceTimeEquiv d p) = ∫ z : UnitAddTorus (Fin (d + 1)), g z := by
  have hmp : MeasurePreserving (spaceTimeMeasEquiv d) volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ UnitAddCircle) 0).symm
  simpa only [spaceTimeMeasEquiv_apply] using hmp.integral_comp' g

private theorem step_zero_eq {d : ℕ} (p : SpaceTimeTorus d) (s : ℝ) :
    spaceTimeEquiv d (p.1 + (s : UnitAddCircle), p.2) = spaceTimeEquiv d p +
      fun k ↦ ((s * (Pi.single 0 (1 : ℝ) : Fin (d + 1) → ℝ) k : ℝ) : UnitAddCircle) := by
  ext k
  refine Fin.cases (by simp [spaceTimeEquiv_apply]) (fun j ↦ by simp [spaceTimeEquiv_apply]) k

private theorem step_succ_eq {d : ℕ} (i : Fin d) (p : SpaceTimeTorus d) (s : ℝ) :
    spaceTimeEquiv d (p.1, fun j ↦ p.2 j + if j = i then (s : UnitAddCircle) else 0) =
      spaceTimeEquiv d p + fun k ↦
        ((s * (Pi.single i.succ (1 : ℝ) : Fin (d + 1) → ℝ) k : ℝ) : UnitAddCircle) := by
  ext k
  refine Fin.cases (by simp [spaceTimeEquiv_apply]) (fun j ↦ ?_) k
  by_cases h : j = i <;> simp [spaceTimeEquiv_apply, h]

private theorem hasDerivAt_dropFromTorus_tau {d : ℕ} {g : UnitAddTorus (Fin (d + 1)) → ℂ}
    (hg : g ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin (d + 1))) (p : SpaceTimeTorus d) :
    HasDerivAt (fun s : ℝ ↦ dropFromTorus g (p.1 + (s : UnitAddCircle), p.2))
      (UnitAddTorus.lineDeriv g (Pi.single 0 1) (spaceTimeEquiv d p)).re 0 := by
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
    (UnitAddTorus.hasDerivAt_lineDeriv hg (Pi.single 0 1) (z := spaceTimeEquiv d p))
  have hfn : (Complex.reCLM ∘ fun t : ℝ ↦ g (spaceTimeEquiv d p +
      fun k ↦ ((t * (Pi.single 0 (1 : ℝ) : Fin (d + 1) → ℝ) k : ℝ) : UnitAddCircle))) =
      fun s : ℝ ↦ dropFromTorus g (p.1 + (s : UnitAddCircle), p.2) :=
    funext fun s ↦ by simp only [Function.comp_def, Complex.reCLM_apply, dropFromTorus_apply,
      step_zero_eq p s]
  simpa only [hfn, Complex.reCLM_apply] using hd

private theorem hasDerivAt_dropFromTorus_space {d : ℕ} (i : Fin d)
    {g : UnitAddTorus (Fin (d + 1)) → ℂ}
    (hg : g ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin (d + 1))) (p : SpaceTimeTorus d) :
    HasDerivAt (fun s : ℝ ↦
        dropFromTorus g (p.1, fun j ↦ p.2 j + if j = i then (s : UnitAddCircle) else 0))
      (UnitAddTorus.lineDeriv g (Pi.single i.succ 1) (spaceTimeEquiv d p)).re 0 := by
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
    (UnitAddTorus.hasDerivAt_lineDeriv hg (Pi.single i.succ 1) (z := spaceTimeEquiv d p))
  have hfn : (Complex.reCLM ∘ fun t : ℝ ↦ g (spaceTimeEquiv d p +
      fun k ↦ ((t * (Pi.single i.succ (1 : ℝ) : Fin (d + 1) → ℝ) k : ℝ) : UnitAddCircle))) =
      fun s : ℝ ↦ dropFromTorus g
        (p.1, fun j ↦ p.2 j + if j = i then (s : UnitAddCircle) else 0) :=
    funext fun s ↦ by simp only [Function.comp_def, Complex.reCLM_apply, dropFromTorus_apply,
      step_succ_eq i p s]
  simpa only [hfn, Complex.reCLM_apply] using hd

/-- Temporal derivative of `dropFromTorus g` via `UnitAddTorus.lineDeriv`. -/
theorem partialTau_dropFromTorus {d : ℕ} {g : UnitAddTorus (Fin (d + 1)) → ℂ}
    (hg : g ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin (d + 1))) (p : SpaceTimeTorus d) :
    partialTau (dropFromTorus g) p =
      (UnitAddTorus.lineDeriv g (Pi.single 0 1) (spaceTimeEquiv d p)).re := by
  rw [partialTau_apply, (hasDerivAt_dropFromTorus_tau hg p).deriv]

/-- Spatial derivative of `dropFromTorus g` via `UnitAddTorus.lineDeriv`. -/
theorem partialSpace_dropFromTorus {d : ℕ} (i : Fin d)
    {g : UnitAddTorus (Fin (d + 1)) → ℂ}
    (hg : g ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin (d + 1))) (p : SpaceTimeTorus d) :
    partialSpace i (dropFromTorus g) p =
      (UnitAddTorus.lineDeriv g (Pi.single i.succ 1) (spaceTimeEquiv d p)).re := by
  rw [partialSpace_apply, (hasDerivAt_dropFromTorus_space i hg p).deriv]

private theorem dropFromTorus_liftToTorus {d : ℕ} (f : SpaceTimeTorus d → ℝ) :
    dropFromTorus (liftToTorus f) = f := by
  ext p; simp [dropFromTorus_apply, liftToTorus_apply]

/-- Differentiability along the $\tau$ coordinate for smooth `f` on `SpaceTimeTorus d`. -/
theorem hasDerivAt_lift_tau {d : ℕ} {f : SpaceTimeTorus d → ℝ}
    (hf : IsSmoothSpaceTime d f) (p : SpaceTimeTorus d) :
    HasDerivAt (fun s : ℝ ↦ f (p.1 + (s : UnitAddCircle), p.2)) (partialTau f p) 0 := by
  have hd := hasDerivAt_dropFromTorus_tau (liftToTorus_mem_smoothFunctions hf) p
  rwa [dropFromTorus_liftToTorus,
    ← partialTau_dropFromTorus (liftToTorus_mem_smoothFunctions hf) p,
    dropFromTorus_liftToTorus] at hd

/-- Differentiability along the $x_i$ coordinate for smooth `f` on `SpaceTimeTorus d`. -/
theorem hasDerivAt_lift_space {d : ℕ} (i : Fin d) {f : SpaceTimeTorus d → ℝ}
    (hf : IsSmoothSpaceTime d f) (p : SpaceTimeTorus d) :
    HasDerivAt (fun s : ℝ ↦ f (p.1, fun j ↦ p.2 j + if j = i then (s : UnitAddCircle) else 0))
      (partialSpace i f p) 0 := by
  have hd := hasDerivAt_dropFromTorus_space i (liftToTorus_mem_smoothFunctions hf) p
  rwa [dropFromTorus_liftToTorus,
    ← partialSpace_dropFromTorus i (liftToTorus_mem_smoothFunctions hf) p,
    dropFromTorus_liftToTorus] at hd

private theorem lineDeriv_liftToTorus_im_zero {d : ℕ} {f : SpaceTimeTorus d → ℝ}
    (hf : IsSmoothSpaceTime d f) (w : Fin (d + 1) → ℝ) (z : UnitAddTorus (Fin (d + 1))) :
    (UnitAddTorus.lineDeriv (liftToTorus f) w z).im = 0 := by
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0
    (UnitAddTorus.hasDerivAt_lineDeriv (liftToTorus_mem_smoothFunctions hf) w (z := z))
  have him0 : (Complex.imCLM ∘ fun t : ℝ ↦ liftToTorus f (z +
      fun k ↦ ((t * w k : ℝ) : UnitAddCircle))) = fun _ ↦ 0 := by
    ext s; simp [liftToTorus_apply]
  rw [him0] at him; simpa using him.unique (hasDerivAt_const 0 0)

/-- Temporal directional derivative of `liftToTorus f`. -/
theorem lineDeriv_liftToTorus_zero {d : ℕ} {f : SpaceTimeTorus d → ℝ}
    (hf : IsSmoothSpaceTime d f) (p : SpaceTimeTorus d) :
    UnitAddTorus.lineDeriv (liftToTorus f) (Pi.single 0 1) (spaceTimeEquiv d p) =
      (partialTau f p : ℂ) :=
  Complex.ext
    (by rw [← partialTau_dropFromTorus (liftToTorus_mem_smoothFunctions hf) p,
      dropFromTorus_liftToTorus, Complex.ofReal_re])
    (by simp [lineDeriv_liftToTorus_im_zero hf])

/-- Spatial directional derivative of `liftToTorus f`. -/
theorem lineDeriv_liftToTorus_succ {d : ℕ} (i : Fin d) {f : SpaceTimeTorus d → ℝ}
    (hf : IsSmoothSpaceTime d f) (p : SpaceTimeTorus d) :
    UnitAddTorus.lineDeriv (liftToTorus f) (Pi.single i.succ 1) (spaceTimeEquiv d p) =
      (partialSpace i f p : ℂ) :=
  Complex.ext
    (by rw [← partialSpace_dropFromTorus i (liftToTorus_mem_smoothFunctions hf) p,
      dropFromTorus_liftToTorus, Complex.ofReal_re])
    (by simp [lineDeriv_liftToTorus_im_zero hf])

private theorem lineDeriv_sliceToTorus {d : ℕ} (i : Fin d) (τ : UnitAddCircle)
    {f : SpaceTimeTorus d → ℝ} (hf : IsSmoothSpaceTime d f) (x : UnitAddTorus (Fin d)) :
    UnitAddTorus.lineDeriv (sliceToTorus τ f) (Pi.single i 1) x =
      (partialSpace i f (τ, x) : ℂ) := by
  have hd1 := UnitAddTorus.hasDerivAt_lineDeriv (sliceToTorus_mem_smoothFunctions τ hf)
    (Pi.single i (1 : ℝ) : Fin d → ℝ) (z := x)
  have hd2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_lift_space i hf (τ, x))
  have heq : (fun s : ℝ ↦ sliceToTorus τ f (x +
      fun j ↦ ((s * (Pi.single i (1 : ℝ) : Fin d → ℝ) j : ℝ) : UnitAddCircle))) =
      fun s : ℝ ↦ Complex.ofRealCLM
        (f (τ, fun j ↦ x j + if j = i then (s : UnitAddCircle) else 0)) := by
    ext s; congr 2; ext j; by_cases hj : j = i <;> simp [hj]
  rw [heq] at hd1; simpa using hd1.unique hd2

/-- $\partial_\tau f$ is $C^\infty$ whenever $f$ is $C^\infty$. -/
theorem isSmoothSpaceTime_partialTau {d : ℕ} {f : SpaceTimeTorus d → ℝ}
    (hf : IsSmoothSpaceTime d f) : IsSmoothSpaceTime d (partialTau f) := by
  have h : partialTau f =
      dropFromTorus (UnitAddTorus.lineDeriv (liftToTorus f) (Pi.single 0 1)) :=
    funext fun p ↦ by rw [dropFromTorus_apply, lineDeriv_liftToTorus_zero hf p, Complex.ofReal_re]
  rw [h]; exact isSmoothSpaceTime_dropFromTorus
    (UnitAddTorus.lineDeriv_mem_smoothFunctions (liftToTorus_mem_smoothFunctions hf) _)

/-- $\partial_{x_i} f$ is $C^\infty$ whenever $f$ is $C^\infty$. -/
theorem isSmoothSpaceTime_partialSpace {d : ℕ} (i : Fin d) {f : SpaceTimeTorus d → ℝ}
    (hf : IsSmoothSpaceTime d f) : IsSmoothSpaceTime d (partialSpace i f) := by
  have h : partialSpace i f =
      dropFromTorus (UnitAddTorus.lineDeriv (liftToTorus f) (Pi.single i.succ 1)) :=
    funext fun p ↦ by
      rw [dropFromTorus_apply, lineDeriv_liftToTorus_succ i hf p, Complex.ofReal_re]
  rw [h]; exact isSmoothSpaceTime_dropFromTorus
    (UnitAddTorus.lineDeriv_mem_smoothFunctions (liftToTorus_mem_smoothFunctions hf) _)

/-- $\Delta_{\mathbf{x}} f$ is $C^\infty$ whenever $f$ is $C^\infty$. -/
theorem isSmoothSpaceTime_laplacianSpace {d : ℕ} {f : SpaceTimeTorus d → ℝ}
    (hf : IsSmoothSpaceTime d f) : IsSmoothSpaceTime d (laplacianSpace f) := by
  simp_rw [laplacianSpace_def]
  exact isSmoothSpaceTime_sum Finset.univ fun i _ ↦
    isSmoothSpaceTime_partialSpace i (isSmoothSpaceTime_partialSpace i hf)

/-- Product rule for $\partial_\tau$ on smooth functions. -/
theorem partialTau_mul {d : ℕ} {u w : SpaceTimeTorus d → ℝ}
    (hu : IsSmoothSpaceTime d u) (hw : IsSmoothSpaceTime d w) (p : SpaceTimeTorus d) :
    partialTau (fun q ↦ u q * w q) p = partialTau u p * w p + u p * partialTau w p := by
  have hd := ((hasDerivAt_lift_tau hu p).mul (hasDerivAt_lift_tau hw p)).deriv
  simp only [QuotientAddGroup.mk_zero, add_zero] at hd; rw [partialTau_apply]; exact hd

/-- Product rule for $\partial_{x_i}$ on smooth functions. -/
theorem partialSpace_mul {d : ℕ} (i : Fin d) {u w : SpaceTimeTorus d → ℝ}
    (hu : IsSmoothSpaceTime d u) (hw : IsSmoothSpaceTime d w) (p : SpaceTimeTorus d) :
    partialSpace i (fun q ↦ u q * w q) p =
      partialSpace i u p * w p + u p * partialSpace i w p := by
  have hd := ((hasDerivAt_lift_space i hu p).mul (hasDerivAt_lift_space i hw p)).deriv
  simp only [QuotientAddGroup.mk_zero, ite_self, add_zero] at hd; rw [partialSpace_apply]; exact hd

/-- Difference rule for $\partial_\tau$ on smooth functions. -/
theorem partialTau_sub {d : ℕ} {u w : SpaceTimeTorus d → ℝ}
    (hu : IsSmoothSpaceTime d u) (hw : IsSmoothSpaceTime d w) (p : SpaceTimeTorus d) :
    partialTau (fun q ↦ u q - w q) p = partialTau u p - partialTau w p := by
  rw [partialTau_apply]; exact ((hasDerivAt_lift_tau hu p).sub (hasDerivAt_lift_tau hw p)).deriv

/-- Difference rule for $\partial_{x_i}$ on smooth functions. -/
theorem partialSpace_sub {d : ℕ} (i : Fin d) {u w : SpaceTimeTorus d → ℝ}
    (hu : IsSmoothSpaceTime d u) (hw : IsSmoothSpaceTime d w) (p : SpaceTimeTorus d) :
    partialSpace i (fun q ↦ u q - w q) p = partialSpace i u p - partialSpace i w p := by
  rw [partialSpace_apply]
  exact ((hasDerivAt_lift_space i hu p).sub (hasDerivAt_lift_space i hw p)).deriv

/-- Linearity of $\mathcal{L}$ under subtraction of smooth functions. -/
theorem kolmogorovOp_sub {d : ℕ} (v : GeneralVelocityField d) (σ : ℝ)
    {u w : SpaceTimeTorus d → ℝ} (hu : IsSmoothSpaceTime d u) (hw : IsSmoothSpaceTime d w)
    (p : SpaceTimeTorus d) :
    kolmogorovOp v σ (fun q ↦ u q - w q) p = kolmogorovOp v σ u p - kolmogorovOp v σ w p := by
  have h2 (i : Fin d) : partialSpace i (partialSpace i (fun q ↦ u q - w q)) p =
      partialSpace i (partialSpace i u) p - partialSpace i (partialSpace i w) p := by
    have hfn : partialSpace i (fun q ↦ u q - w q) =
        fun q ↦ partialSpace i u q - partialSpace i w q :=
      funext fun q ↦ partialSpace_sub i hu hw q
    rw [hfn, partialSpace_sub i (isSmoothSpaceTime_partialSpace i hu)
      (isSmoothSpaceTime_partialSpace i hw) p]
  simp only [kolmogorovOp_apply v, laplacianSpace_apply, partialTau_sub hu hw p,
    partialSpace_sub _ hu hw p, h2, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Fourier coefficient of a coordinate directional derivative on `UnitAddTorus (Fin n)`. -/
theorem mFourierCoeff_lineDeriv_single {n : ℕ} {g : UnitAddTorus (Fin n) → ℂ}
    (hg : g ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n)) (k : Fin n) (m : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff (UnitAddTorus.lineDeriv g
      (Pi.single k (1 : ℝ) : Fin n → ℝ)) m =
      (2 * π * I * (m k : ℂ)) * UnitAddTorus.mFourierCoeff g m := by
  rw [UnitAddTorus.mFourierCoeff_lineDeriv hg]
  congr 2
  rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj]) (by simp)]
  simp

/-- Spatial slice integral of $\partial_{x_i} u(\tau, \cdot)$ vanishes for smooth $u$. -/
theorem integral_partialSpace_slice_eq_zero {d : ℕ} (i : Fin d) (τ : UnitAddCircle)
    {u : SpaceTimeTorus d → ℝ} (hu : IsSmoothSpaceTime d u) :
    ∫ x : UnitAddTorus (Fin d), partialSpace i u (τ, x) = 0 := by
  apply Complex.ofReal_injective
  have hint : Integrable (fun x : UnitAddTorus (Fin d) ↦ partialSpace i u (τ, x)) :=
    ((isSmoothSpaceTime_partialSpace i hu).continuous.comp
      (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [Complex.ofReal_zero, ← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hint]
  have hlin : (fun x ↦ Complex.ofRealCLM (partialSpace i u (τ, x))) =
      fun x ↦ UnitAddTorus.lineDeriv (sliceToTorus τ u) (Pi.single i 1) x :=
    funext fun x ↦ (lineDeriv_sliceToTorus i τ hu x).symm
  rw [hlin]
  have hm := mFourierCoeff_lineDeriv_single (sliceToTorus_mem_smoothFunctions τ hu) i 0
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_zero,
    UnitAddTorus.mFourier_zero] at hm
  simpa using hm

end TorusBridge

section IntegrationByParts

/-- The space-time integral of $\partial_\tau u$ vanishes for smooth $u$. -/
theorem integral_partialTau_eq_zero {d : ℕ} {u : SpaceTimeTorus d → ℝ}
    (hu : IsSmoothSpaceTime d u) : ∫ p : SpaceTimeTorus d, partialTau u p = 0 := by
  apply Complex.ofReal_injective
  have hcomm := Complex.ofRealCLM.integral_comp_comm
    (integrable_of_cont_st (isSmoothSpaceTime_partialTau hu).continuous)
  rw [Complex.ofReal_zero, ← Complex.ofRealCLM_apply, ← hcomm]
  have hlin : (fun p : SpaceTimeTorus d ↦ Complex.ofRealCLM (partialTau u p)) =
      fun p ↦ UnitAddTorus.lineDeriv (liftToTorus u) (Pi.single 0 1) (spaceTimeEquiv d p) :=
    funext fun p ↦ (lineDeriv_liftToTorus_zero hu p).symm
  rw [hlin, integral_spaceTime_eq]
  have hm := mFourierCoeff_lineDeriv_single (liftToTorus_mem_smoothFunctions hu) 0 0
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_zero,
    UnitAddTorus.mFourier_zero] at hm
  simpa using hm

/-- Periodic integration by parts in $\tau$:
$\int (u \, \partial_\tau w + w \, \partial_\tau u) = 0$. -/
theorem integral_mul_partialTau_eq_zero {d : ℕ} {u w : SpaceTimeTorus d → ℝ}
    (hu : IsSmoothSpaceTime d u) (hw : IsSmoothSpaceTime d w) :
    ∫ p : SpaceTimeTorus d, (u p * partialTau w p + w p * partialTau u p) = 0 := by
  have h : (fun p ↦ u p * partialTau w p + w p * partialTau u p) =
      partialTau (fun q ↦ u q * w q) := funext fun p ↦ by rw [partialTau_mul hu hw p]; ring
  rw [h]; exact integral_partialTau_eq_zero (isSmoothSpaceTime_mul hu hw)

/-- Self integration by parts in $\tau$: $\int u \, \partial_\tau u = 0$. -/
theorem integral_self_mul_partialTau_eq_zero {d : ℕ} {u : SpaceTimeTorus d → ℝ}
    (hu : IsSmoothSpaceTime d u) : ∫ p : SpaceTimeTorus d, u p * partialTau u p = 0 := by
  have h := integral_mul_partialTau_eq_zero hu hu
  have h2 : (fun p ↦ u p * partialTau u p + u p * partialTau u p) =
      fun p ↦ (2 : ℝ) * (u p * partialTau u p) := funext fun p ↦ by ring
  rw [h2, integral_const_mul] at h; linarith

/-- The space-time integral of $\partial_{x_i} u$ vanishes for smooth $u$. -/
theorem integral_partialSpace_eq_zero {d : ℕ} (i : Fin d) {u : SpaceTimeTorus d → ℝ}
    (hu : IsSmoothSpaceTime d u) : ∫ p : SpaceTimeTorus d, partialSpace i u p = 0 := by
  have hint : Integrable (partialSpace i u) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact integrable_of_cont_st (isSmoothSpaceTime_partialSpace i hu).continuous
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod (partialSpace i u) hint]
  simp_rw [integral_partialSpace_slice_eq_zero i _ hu, integral_zero]

/-- Periodic integration by parts in $x_i$:
$\int (u \, \partial_{x_i} w + w \, \partial_{x_i} u) = 0$. -/
theorem integral_mul_partialSpace_eq_zero {d : ℕ} (i : Fin d) {u w : SpaceTimeTorus d → ℝ}
    (hu : IsSmoothSpaceTime d u) (hw : IsSmoothSpaceTime d w) :
    ∫ p : SpaceTimeTorus d, (u p * partialSpace i w p + w p * partialSpace i u p) = 0 := by
  have h : (fun p ↦ u p * partialSpace i w p + w p * partialSpace i u p) =
      partialSpace i (fun q ↦ u q * w q) := funext fun p ↦ by rw [partialSpace_mul i hu hw p]; ring
  rw [h]; exact integral_partialSpace_eq_zero i (isSmoothSpaceTime_mul hu hw)

/-- Bilinear periodic advection integration by parts for divergence-free $\mathbf{v}$:
$\int (u \, (\mathbf{v} \cdot \nabla_{\mathbf{x}} w) +
w \, (\mathbf{v} \cdot \nabla_{\mathbf{x}} u)) = 0$. -/
theorem integral_mul_advection_add_eq_zero {d : ℕ} (v : GeneralVelocityField d)
    {u w : SpaceTimeTorus d → ℝ} (hu : IsSmoothSpaceTime d u) (hw : IsSmoothSpaceTime d w) :
    ∫ p : SpaceTimeTorus d,
      (u p * (∑ i : Fin d, v.val i p * partialSpace i w p) +
       w p * (∑ i : Fin d, v.val i p * partialSpace i u p)) = 0 := by
  have hint1 (i : Fin d) : Integrable (fun p : SpaceTimeTorus d ↦
      v.val i p * partialSpace i (fun q ↦ u q * w q) p) := integrable_of_cont_st
    ((v.smooth i).continuous.mul
      (isSmoothSpaceTime_partialSpace i (isSmoothSpaceTime_mul hu hw)).continuous)
  have hint2 (i : Fin d) : Integrable (fun p : SpaceTimeTorus d ↦
      (u p * w p) * partialSpace i (v.val i) p) := integrable_of_cont_st
    ((isSmoothSpaceTime_mul hu hw).continuous.mul
      (isSmoothSpaceTime_partialSpace i (v.smooth i)).continuous)
  have htot : (∑ i : Fin d, ∫ p, v.val i p * partialSpace i (fun q ↦ u q * w q) p) +
      (∑ i : Fin d, ∫ p, (u p * w p) * partialSpace i (v.val i) p) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [← integral_add (hint1 i) (hint2 i)]
      exact integral_mul_partialSpace_eq_zero i (v.smooth i) (isSmoothSpaceTime_mul hu hw)
  have hdiv : ∑ i : Fin d, ∫ p, (u p * w p) * partialSpace i (v.val i) p = 0 := by
    rw [← integral_finsetSum _ fun i _ ↦ hint2 i]
    have hpt : (fun p ↦ ∑ i : Fin d, (u p * w p) * partialSpace i (v.val i) p) = fun _ ↦ 0 :=
      funext fun p ↦ by rw [← Finset.mul_sum, v.divZero p, mul_zero]
    rw [hpt, integral_zero]
  rw [hdiv, add_zero, ← integral_finsetSum _ fun i _ ↦ hint1 i] at htot
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun p ↦ ?_)) htot
  simp_rw [partialSpace_mul _ hu hw p, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [add_comm]; congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Advection skew-symmetry: $\int u \, (\mathbf{v} \cdot \nabla_{\mathbf{x}} u) = 0$. -/
theorem integral_mul_advection_eq_zero {d : ℕ} (v : GeneralVelocityField d)
    {u : SpaceTimeTorus d → ℝ} (hu : IsSmoothSpaceTime d u) :
    ∫ p : SpaceTimeTorus d, u p * ∑ i : Fin d, v.val i p * partialSpace i u p = 0 := by
  have h := integral_mul_advection_add_eq_zero v hu hu
  have h2 : (fun p ↦ u p * (∑ i, v.val i p * partialSpace i u p) +
      u p * (∑ i, v.val i p * partialSpace i u p)) =
      fun p ↦ (2 : ℝ) * (u p * ∑ i, v.val i p * partialSpace i u p) := funext fun p ↦ by ring
  rw [h2, integral_const_mul] at h; linarith

/-- Spatial Laplacian integration by parts:
$\int u \, \Delta_{\mathbf{x}} w = -\int \nabla_{\mathbf{x}} u \cdot \nabla_{\mathbf{x}} w$. -/
theorem integral_mul_laplacianSpace_eq {d : ℕ} {u w : SpaceTimeTorus d → ℝ}
    (hu : IsSmoothSpaceTime d u) (hw : IsSmoothSpaceTime d w) :
    ∫ p : SpaceTimeTorus d, u p * laplacianSpace w p =
      -∫ p : SpaceTimeTorus d, ∑ i : Fin d, partialSpace i u p * partialSpace i w p := by
  have hint_uw (i : Fin d) : Integrable (fun p : SpaceTimeTorus d ↦
      u p * partialSpace i (partialSpace i w) p) := integrable_of_cont_st
    (hu.continuous.mul
      (isSmoothSpaceTime_partialSpace i (isSmoothSpaceTime_partialSpace i hw)).continuous)
  have hint_du (i : Fin d) : Integrable (fun p : SpaceTimeTorus d ↦
      partialSpace i u p * partialSpace i w p) := integrable_of_cont_st
    ((isSmoothSpaceTime_partialSpace i hu).continuous.mul
      (isSmoothSpaceTime_partialSpace i hw).continuous)
  have hterm (i : Fin d) :
      ∫ p, u p * partialSpace i (partialSpace i w) p =
        -∫ p, partialSpace i u p * partialSpace i w p := by
    have h0 := integral_mul_partialSpace_eq_zero i hu (isSmoothSpaceTime_partialSpace i hw)
    rw [integral_add (hint_uw i) ((hint_du i).congr (Eventually.of_forall fun p ↦ mul_comm _ _))]
      at h0
    have heq : (∫ p, partialSpace i w p * partialSpace i u p) =
        ∫ p, partialSpace i u p * partialSpace i w p :=
      integral_congr_ae (Eventually.of_forall fun p ↦ mul_comm _ _)
    linarith
  have hL : (fun p ↦ u p * laplacianSpace w p) =
      fun p ↦ ∑ i : Fin d, u p * partialSpace i (partialSpace i w) p :=
    funext fun p ↦ by simp only [laplacianSpace_apply, Finset.mul_sum]
  rw [hL, integral_finsetSum Finset.univ fun i _ ↦ hint_uw i,
    integral_finsetSum Finset.univ fun i _ ↦ hint_du i, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hterm i

/-- Symmetrized energy integration by parts for $\mathcal{L}$:
$\int (u \, \mathcal{L} w + w \, \mathcal{L} u) =
-\sigma^2 \int \nabla_{\mathbf{x}} u \cdot \nabla_{\mathbf{x}} w$. -/
theorem integral_mul_kolmogorovOp {d : ℕ} (v : GeneralVelocityField d) (σ : ℝ)
    {u w : SpaceTimeTorus d → ℝ} (hu : IsSmoothSpaceTime d u) (hw : IsSmoothSpaceTime d w) :
    ∫ p : SpaceTimeTorus d, (u p * kolmogorovOp v σ w p + w p * kolmogorovOp v σ u p) =
      -σ ^ 2 * ∫ p : SpaceTimeTorus d, ∑ i : Fin d, partialSpace i u p * partialSpace i w p := by
  let ft : SpaceTimeTorus d → ℝ := fun p ↦ u p * partialTau w p + w p * partialTau u p
  let fa : SpaceTimeTorus d → ℝ := fun p ↦
    u p * (∑ i, v.val i p * partialSpace i w p) + w p * (∑ i, v.val i p * partialSpace i u p)
  let fl1 : SpaceTimeTorus d → ℝ := fun p ↦ u p * laplacianSpace w p
  let fl2 : SpaceTimeTorus d → ℝ := fun p ↦ w p * laplacianSpace u p
  have hint_t : Integrable ft := integrable_of_cont_st
    ((hu.continuous.mul (isSmoothSpaceTime_partialTau hw).continuous).add
      (hw.continuous.mul (isSmoothSpaceTime_partialTau hu).continuous))
  have hint_a : Integrable fa := integrable_of_cont_st
    ((hu.continuous.mul (continuous_finsetSum _ fun i _ ↦
      (v.smooth i).continuous.mul (isSmoothSpaceTime_partialSpace i hw).continuous)).add
      (hw.continuous.mul (continuous_finsetSum _ fun i _ ↦
        (v.smooth i).continuous.mul (isSmoothSpaceTime_partialSpace i hu).continuous)))
  have hint_l1 : Integrable fl1 :=
    integrable_of_cont_st (hu.continuous.mul (isSmoothSpaceTime_laplacianSpace hw).continuous)
  have hint_l2 : Integrable fl2 :=
    integrable_of_cont_st (hw.continuous.mul (isSmoothSpaceTime_laplacianSpace hu).continuous)
  let fta : SpaceTimeTorus d → ℝ := fun p ↦ ft p + fa p
  let fl : SpaceTimeTorus d → ℝ := fun p ↦ (σ ^ 2 / 2) * (fl1 p + fl2 p)
  have hint_ta : Integrable fta := hint_t.add hint_a
  have hint_l : Integrable fl := (hint_l1.add hint_l2).const_mul (σ ^ 2 / 2)
  have hsplit : (fun p ↦ u p * kolmogorovOp v σ w p + w p * kolmogorovOp v σ u p) =
      fun p ↦ fta p + fl p := by
    ext p; simp only [fta, fl, ft, fa, fl1, fl2, kolmogorovOp_apply]; ring
  rw [hsplit, integral_add hint_ta hint_l]
  simp only [fta, fl]
  rw [integral_add hint_t hint_a, integral_const_mul,
    integral_add hint_l1 hint_l2, integral_mul_partialTau_eq_zero hu hw,
    integral_mul_advection_add_eq_zero v hu hw, integral_mul_laplacianSpace_eq hu hw,
    integral_mul_laplacianSpace_eq hw hu]
  have hsymm : (∫ p, ∑ i : Fin d, partialSpace i w p * partialSpace i u p) =
      ∫ p, ∑ i : Fin d, partialSpace i u p * partialSpace i w p :=
    integral_congr_ae (Eventually.of_forall fun p ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  rw [hsymm]; ring

/-- Kernel of $\mathcal{L}$ on smooth periodic functions: if $\sigma \neq 0$ and
$\mathcal{L} u = 0$, then $u$ is constant. -/
theorem kolmogorovOp_eq_zero_implies_const {d : ℕ} (v : GeneralVelocityField d) {σ : ℝ}
    (hσ : σ ≠ 0) {u : SpaceTimeTorus d → ℝ} (hu : IsSmoothSpaceTime d u)
    (hL : ∀ p, kolmogorovOp v σ u p = 0) : ∃ c : ℝ, ∀ p, u p = c := by
  have he := integral_mul_kolmogorovOp v σ hu hu
  simp only [hL, mul_zero, add_zero, integral_zero] at he
  have hgrad_int : ∫ p : SpaceTimeTorus d, ∑ i : Fin d, partialSpace i u p * partialSpace i u p =
      0 := (mul_eq_zero.mp he.symm).resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 hσ))
  have hcont : Continuous (fun p : SpaceTimeTorus d ↦
      ∑ i : Fin d, partialSpace i u p * partialSpace i u p) :=
    continuous_finsetSum _ fun i _ ↦ (isSmoothSpaceTime_partialSpace i hu).continuous.mul
      (isSmoothSpaceTime_partialSpace i hu).continuous
  have hsymm : ⇑(spaceTimeEquiv d).symm = ⇑(spaceTimeHomeo d).symm :=
    funext fun z ↦ by simp only [spaceTimeEquiv_symm_apply, spaceTimeHomeo_symm_apply]
  have hgrad_zero : ∀ p i, partialSpace i u p = 0 := by
    have hzero : ∀ p : SpaceTimeTorus d,
        ∑ i : Fin d, partialSpace i u p * partialSpace i u p = 0 := by
      intro p; by_contra hne
      let F : UnitAddTorus (Fin (d + 1)) → ℝ := fun z ↦
        ∑ i : Fin d, partialSpace i u ((spaceTimeEquiv d).symm z) *
          partialSpace i u ((spaceTimeEquiv d).symm z)
      have hFc : Continuous F := hcont.comp (hsymm ▸ (spaceTimeHomeo d).symm.continuous)
      have hpos := integral_pos_of_integrable_nonneg_ne_zero (μ := volume)
        (x := spaceTimeEquiv d p) hFc
        (hFc.integrable_of_hasCompactSupport (.of_compactSpace _))
        (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
        (fun hF ↦ hne (by simpa [F] using hF))
      rw [← integral_spaceTime_eq F] at hpos; simp only [F, AddEquiv.symm_apply_apply] at hpos
      linarith
    intro p i
    have hle := Finset.single_le_sum (f := fun j : Fin d ↦ partialSpace j u p * partialSpace j u p)
      (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
    rw [hzero p] at hle; exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg _))
  have hlap_zero : ∀ p, laplacianSpace u p = 0 := fun p ↦ by
    rw [laplacianSpace_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hfun : partialSpace i u = fun _ ↦ 0 := funext fun q ↦ hgrad_zero q i
    rw [hfun, partialSpace_apply]; simp
  have htau_zero : ∀ p, partialTau u p = 0 := fun p ↦ by
    have hp := hL p; rw [kolmogorovOp_apply, hlap_zero p, mul_zero, add_zero] at hp
    have hsum0 : ∑ i : Fin d, v.val i p * partialSpace i u p = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hgrad_zero p i, mul_zero]
    linarith [hp, hsum0]
  let c : ℂ := UnitAddTorus.mFourierCoeff (liftToTorus u) 0
  have hcoeff : ∀ n : Fin (d + 1) → ℤ, UnitAddTorus.mFourierCoeff (liftToTorus u) n =
      UnitAddTorus.mFourierCoeff (fun _ ↦ c) n := fun n ↦ by
    have hc_const : UnitAddTorus.mFourierCoeff (fun _ : UnitAddTorus (Fin (d + 1)) ↦ c) n =
        if n = 0 then c else 0 := by
      have hfn : (fun _ : UnitAddTorus (Fin (d + 1)) ↦ c) = c • ⇑(UnitAddTorus.mFourier 0) :=
        funext fun _ ↦ by simp [UnitAddTorus.mFourier_zero]
      rw [hfn, UnitAddTorus.mFourierCoeff_smul, TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
      by_cases hn : n = 0 <;> simp [hn]
    rw [hc_const]; split_ifs with hn
    · subst hn; rfl
    · obtain ⟨k, hk⟩ := Function.ne_iff.mp hn
      have hd_zero : UnitAddTorus.lineDeriv (liftToTorus u)
          (Pi.single k (1 : ℝ) : Fin (d + 1) → ℝ) = 0 := by
        ext z; obtain ⟨p, rfl⟩ := (spaceTimeEquiv d).surjective z
        refine Fin.cases ?_ (fun i ↦ ?_) k
        · rw [Pi.zero_apply, lineDeriv_liftToTorus_zero hu p, htau_zero p, Complex.ofReal_zero]
        · rw [Pi.zero_apply, lineDeriv_liftToTorus_succ i hu p, hgrad_zero p i, Complex.ofReal_zero]
      have hm := mFourierCoeff_lineDeriv_single (liftToTorus_mem_smoothFunctions hu) k n
      rw [hd_zero, show UnitAddTorus.mFourierCoeff (0 : UnitAddTorus (Fin (d + 1)) → ℂ) n = 0 from
        by simp [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]] at hm
      have hne : (2 * π * I * (n k : ℂ)) ≠ 0 := mul_ne_zero
        (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
          Complex.I_ne_zero) (Int.cast_ne_zero.2 hk)
      exact (mul_eq_zero.mp hm.symm).resolve_left hne
  have heq := TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq (liftToTorus_mem_smoothFunctions hu)
    (TauCeti.UnitAddTorus.mem_smoothFunctions.2 contDiff_const) hcoeff
  refine ⟨c.re, fun p ↦ ?_⟩
  simpa [liftToTorus_apply] using congrArg Complex.re (congrFun heq (spaceTimeEquiv d p))

/-- Injectivity of $\mathcal{L}$ on smooth spatial mean-zero functions for $\sigma \neq 0$. -/
theorem kolmogorovOp_inj_of_meanZero {d : ℕ} (v : GeneralVelocityField d) {σ : ℝ} (hσ : σ ≠ 0)
    {u₁ u₂ : SpaceTimeTorus d → ℝ} (hu₁ : IsSmoothSpaceTime d u₁)
    (hu₂ : IsSmoothSpaceTime d u₂) (hm₁ : IsMeanZeroSpace d u₁) (hm₂ : IsMeanZeroSpace d u₂)
    (hL : ∀ p, kolmogorovOp v σ u₁ p = kolmogorovOp v σ u₂ p) : u₁ = u₂ := by
  have hdiff_s := isSmoothSpaceTime_sub hu₁ hu₂
  have hdiff_L : ∀ p, kolmogorovOp v σ (fun q ↦ u₁ q - u₂ q) p = 0 := fun p ↦ by
    rw [kolmogorovOp_sub v σ hu₁ hu₂ p, hL p, sub_self]
  obtain ⟨c, hc⟩ := kolmogorovOp_eq_zero_implies_const v hσ hdiff_s hdiff_L
  have hc0 : c = 0 := by
    have hi₁ : Integrable (fun x : UnitAddTorus (Fin d) ↦ u₁ (0, x)) :=
      (hu₁.continuous.comp ((continuous_const (y := (0 : UnitAddCircle))).prodMk continuous_id)
        ).integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _)
    have hi₂ : Integrable (fun x : UnitAddTorus (Fin d) ↦ u₂ (0, x)) :=
      (hu₂.continuous.comp ((continuous_const (y := (0 : UnitAddCircle))).prodMk continuous_id)
        ).integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _)
    have hm : ∫ x : UnitAddTorus (Fin d), (u₁ (0, x) - u₂ (0, x)) = 0 := by
      rw [integral_sub hi₁ hi₂, isMeanZeroSpace_iff.mp hm₁ 0,
        isMeanZeroSpace_iff.mp hm₂ 0, sub_zero]
    simp_rw [hc (0, _), integral_const, probReal_univ, one_smul] at hm; exact hm
  ext p; exact sub_eq_zero.mp ((hc p).trans hc0)

end IntegrationByParts

end Papers.arxiv_2106_00953
