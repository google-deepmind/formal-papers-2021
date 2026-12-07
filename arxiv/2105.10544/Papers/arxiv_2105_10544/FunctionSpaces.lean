module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Esquivel, Arun Prakash, Guang Lin,
   "Flow-driven spectral chaos (FSC) method for long-time integration of second-order stochastic
   dynamical systems", arXiv:2105.10544, https://arxiv.org/abs/2105.10544, DOI:
   https://doi.org/10.1016/j.cam.2021.113674. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
public import Mathlib.Analysis.InnerProductSpace.l2Space

import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness

/-!
# Temporal and Random Function Spaces for Second-Order Stochastic Dynamical Systems

Formalizes Sections 2 and 3 of Esquivel, Prakash, and Lin (`arXiv:2105.10544v2`):
temporal space `[0, T]` (`Papers.arxiv_2105_10544.temporalInterval`), temporal function
subalgebras
`C^n([0, T]; ℝ)` (`Papers.arxiv_2105_10544.temporalSubalgebra`,
`Papers.arxiv_2105_10544.temporalDeriv`,
`Papers.arxiv_2105_10544.temporalSpaceZeroAlgEquiv`), pushforward random laws and hypercube
product
measures (`Papers.arxiv_2105_10544.randomHypercube`), random function space `L²(Ξ, μ; ℝ)` with
orthogonal/complete bases and dual functionals (`Papers.arxiv_2105_10544.rfsUnit`,
`Papers.arxiv_2105_10544.IsRandomOrthogonalFamily`,
`Papers.arxiv_2105_10544.IsCompleteRandomBasis`,
`Papers.arxiv_2105_10544.dualModeCLM`), tensor-product realizations
(`Papers.arxiv_2105_10544.evalTensorProcess`), and the second-order stochastic IVP
(`Papers.arxiv_2105_10544.SatisfiesStochasticIVP`) with Legendre and single-degree-of-freedom
oscillator
witnesses.

## Main declarations

* **Temporal space & subalgebras**: `Papers.arxiv_2105_10544.temporalInterval`,
  `Papers.arxiv_2105_10544.temporalInterval_def`,
  `Papers.arxiv_2105_10544.mem_temporalInterval_iff`,
  `Papers.arxiv_2105_10544.isCompact_temporalInterval`,
  `Papers.arxiv_2105_10544.convex_temporalInterval`,
  `Papers.arxiv_2105_10544.uniqueDiffOn_temporalInterval`,
  `Papers.arxiv_2105_10544.nonempty_temporalInterval`,
  `Papers.arxiv_2105_10544.extendIcc`, `Papers.arxiv_2105_10544.extendIcc_def`,
  `Papers.arxiv_2105_10544.extendIcc_coe`, `Papers.arxiv_2105_10544.temporalSubalgebra`,
  `Papers.arxiv_2105_10544.mem_temporalSubalgebra_iff`,
  `Papers.arxiv_2105_10544.mem_temporalSubalgebra_iff_exists_contDiffOn`,
  `Papers.arxiv_2105_10544.temporalSubalgebra_le_of_le`,
  `Papers.arxiv_2105_10544.mkTemporalOfContDiffOn`,
  `Papers.arxiv_2105_10544.temporalSpaceZeroAlgEquiv`, `Papers.arxiv_2105_10544.temporalDeriv`,
  `Papers.arxiv_2105_10544.temporalDeriv_eq_deriv_of_contDiff`,
  `Papers.arxiv_2105_10544.temporalDeriv_mul`,
  `Papers.arxiv_2105_10544.temporalDeriv_algebraMap`,
  `Papers.arxiv_2105_10544.temporalDeriv_one`.
* **Random space & hypercube laws**:
  `Papers.arxiv_2105_10544.isProbabilityMeasure_map_randomVector`,
  `Papers.arxiv_2105_10544.integral_map_randomVector`,
  `Papers.arxiv_2105_10544.memLp_two_map_randomVector_iff`,
  `Papers.arxiv_2105_10544.inner_lp_map_eq_integral_comp`,
  `Papers.arxiv_2105_10544.map_randomVector_eq_pi_iff_iIndepFun`,
  `Papers.arxiv_2105_10544.randomHypercube`,
  `Papers.arxiv_2105_10544.mem_randomHypercube_iff`,
  `Papers.arxiv_2105_10544.ae_mem_randomHypercube_pi_uniformMeasure`.
* **Random function space & bases**: `Papers.arxiv_2105_10544.rfsUnit`,
  `Papers.arxiv_2105_10544.rfsUnit_def`,
  `Papers.arxiv_2105_10544.inner_rfsUnit_self`, `Papers.arxiv_2105_10544.norm_rfsUnit`,
  `Papers.arxiv_2105_10544.inner_rfsUnit_left`,
  `Papers.arxiv_2105_10544.IsRandomOrthogonalFamily`,
  `Papers.arxiv_2105_10544.isRandomOrthogonalFamily_def`,
  `Papers.arxiv_2105_10544.isRandomOrthogonalFamily_iff`,
  `Papers.arxiv_2105_10544.inner_eq_ite_of_isRandomOrthogonalFamily`,
  `Papers.arxiv_2105_10544.integral_eq_zero_of_pos`,
  `Papers.arxiv_2105_10544.linearIndependent_of_isRandomOrthogonalFamily`,
  `Papers.arxiv_2105_10544.IsCompleteRandomBasis`,
  `Papers.arxiv_2105_10544.isCompleteRandomBasis_def`,
  `Papers.arxiv_2105_10544.isCompleteRandomBasis_iff`,
  `Papers.arxiv_2105_10544.isCompleteRandomBasis_of_hilbertBasis`,
  `Papers.arxiv_2105_10544.dualModeCLM`,
  `Papers.arxiv_2105_10544.dualModeCLM_def`, `Papers.arxiv_2105_10544.dualModeCLM_apply`,
  `Papers.arxiv_2105_10544.dualModeCLM_self_of_isRandomOrthogonalFamily`,
  `Papers.arxiv_2105_10544.dualModeCLM_zero_eq_integral`,
  `Papers.arxiv_2105_10544.hasSum_dualModeCLM_smul`,
  `Papers.arxiv_2105_10544.hasSum_norm_sq_of_isCompleteRandomBasis`.
* **Tensor processes, stochastic IVP & witnesses**:
  `Papers.arxiv_2105_10544.extendTemporalProcess`,
  `Papers.arxiv_2105_10544.evalTensorProcess`, `Papers.arxiv_2105_10544.evalTensorProcess_def`,
  `Papers.arxiv_2105_10544.evalTensorProcess_tmul`,
  `Papers.arxiv_2105_10544.continuous_evalTensorProcess`,
  `Papers.arxiv_2105_10544.evalTensorProcess_map_temporalDeriv`,
  `Papers.arxiv_2105_10544.SatisfiesStochasticIVP`,
  `Papers.arxiv_2105_10544.satisfiesStochasticIVP_def`,
  `Papers.arxiv_2105_10544.satisfiesStochasticIVP_iff`,
  `Papers.arxiv_2105_10544.SatisfiesStochasticIVP.acceleration_eq`,
  `Papers.arxiv_2105_10544.stochasticModelInput`,
  `Papers.arxiv_2105_10544.stochasticModelInput_def`,
  `Papers.arxiv_2105_10544.probLegendreLp`,
  `Papers.arxiv_2105_10544.isRandomOrthogonalFamily_probLegendreLp`,
  `Papers.arxiv_2105_10544.isCompleteRandomBasis_probLegendreLp`,
  `Papers.arxiv_2105_10544.sdofFreeResponse`,
  `Papers.arxiv_2105_10544.satisfiesStochasticIVP_sdofFreeResponse`.

## Source correspondence

* `body1.tex`:
  - Section 2:
    `Papers.arxiv_2105_10544.temporalInterval` through
    `Papers.arxiv_2105_10544.evalTensorProcess_map_temporalDeriv` and
    `Papers.arxiv_2105_10544.probLegendreLp`
    through `Papers.arxiv_2105_10544.isCompleteRandomBasis_probLegendreLp`.
  - Section 3:
    `Papers.arxiv_2105_10544.SatisfiesStochasticIVP` through
    `Papers.arxiv_2105_10544.satisfiesStochasticIVP_sdofFreeResponse`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set TauCeti.Probability
open scoped InnerProductSpace TensorProduct

open ProbabilityTheory

namespace Papers.arxiv_2105_10544

/-! ### 1. Temporal Space and Temporal Function Subalgebra `C^n([0, T]; ℝ)` -/

section TemporalSpace

/-- Closed temporal simulation interval `[0, T] ⊆ ℝ`. -/
def temporalInterval (T : ℝ) : Set ℝ := Set.Icc 0 T

theorem temporalInterval_def (T : ℝ) : temporalInterval T = Set.Icc 0 T := rfl

@[simp, grind =]
theorem mem_temporalInterval_iff {T t : ℝ} :
    t ∈ temporalInterval T ↔ 0 ≤ t ∧ t ≤ T := Set.mem_Icc

/-- Compactness of `[0, T]`. -/
theorem isCompact_temporalInterval (T : ℝ) : IsCompact (temporalInterval T) := isCompact_Icc

/-- Convexity of `[0, T]`. -/
theorem convex_temporalInterval (T : ℝ) : Convex ℝ (temporalInterval T) := convex_Icc 0 T

/-- Unique differentiability on `[0, T]` whenever `0 < T`. -/
theorem uniqueDiffOn_temporalInterval {T : ℝ} (hT : 0 < T) :
    UniqueDiffOn ℝ (temporalInterval T) := uniqueDiffOn_Icc hT

/-- Membership of `0` in `[0, T]` for `0 ≤ T`. -/
theorem zero_mem_temporalInterval {T : ℝ} (hT : 0 ≤ T) : (0 : ℝ) ∈ temporalInterval T :=
  Set.left_mem_Icc.mpr hT

/-- Membership of `T` in `[0, T]` for `0 ≤ T`. -/
theorem right_mem_temporalInterval {T : ℝ} (hT : 0 ≤ T) : T ∈ temporalInterval T :=
  Set.right_mem_Icc.mpr hT

/-- Nonemptiness of `[0, T]` for `0 ≤ T`. -/
theorem nonempty_temporalInterval {T : ℝ} (hT : 0 ≤ T) : (temporalInterval T).Nonempty :=
  Set.nonempty_Icc.mpr hT

/-- Zero-extension of a function on `[0, T]` to all of `ℝ`. -/
noncomputable def extendIcc {T : ℝ} (f : temporalInterval T → ℝ) : ℝ → ℝ :=
  fun t ↦ @dite _ (t ∈ temporalInterval T) (Classical.propDecidable _) (fun h ↦ f ⟨t, h⟩)
    (fun _ ↦ 0)

theorem extendIcc_def {T : ℝ} (f : temporalInterval T → ℝ) (t : ℝ)
    [Decidable (t ∈ temporalInterval T)] :
    extendIcc f t = if h : t ∈ temporalInterval T then f ⟨t, h⟩ else 0 := by
  unfold extendIcc; congr

/-- Evaluation of `extendIcc f` at `t ∈ temporalInterval T`. -/
theorem extendIcc_of_mem {T t : ℝ} (f : temporalInterval T → ℝ) (ht : t ∈ temporalInterval T) :
    extendIcc f t = f ⟨t, ht⟩ := by simp [extendIcc, ht]

/-- Evaluation of `extendIcc f` outside `temporalInterval T`. -/
theorem extendIcc_of_notMem {T t : ℝ} (f : temporalInterval T → ℝ)
    (ht : t ∉ temporalInterval T) : extendIcc f t = 0 := by simp [extendIcc, ht]

@[simp, grind =]
theorem extendIcc_coe {T : ℝ} (f : temporalInterval T → ℝ) (x : temporalInterval T) :
    extendIcc f x = f x := extendIcc_of_mem f x.2

@[simp]
theorem domRestrict_extendIcc {T : ℝ} (f : temporalInterval T → ℝ) :
    (temporalInterval T).domRestrict (extendIcc f) = f := by ext x; exact extendIcc_coe f x

/-- The `ℝ`-subalgebra `C^n([0, T]; ℝ)` of functions `temporalInterval T → ℝ` whose zero-extension
`extendIcc f` satisfies `ContDiffOn ℝ n` on `temporalInterval T`. -/
noncomputable def temporalSubalgebra (n : ℕ) (T : ℝ) : Subalgebra ℝ (temporalInterval T → ℝ) where
  carrier := {f | ContDiffOn ℝ n (extendIcc f) (temporalInterval T)}
  mul_mem' {f g} hf hg := (hf.mul hg).congr fun _ ht ↦ by simp [extendIcc_of_mem _ ht]
  one_mem' := (contDiffOn_const (c := (1 : ℝ))).congr fun _ ht ↦ by simp [extendIcc_of_mem _ ht]
  add_mem' {f g} hf hg := (hf.add hg).congr fun _ ht ↦ by simp [extendIcc_of_mem _ ht]
  zero_mem' := (contDiffOn_const (c := (0 : ℝ))).congr fun _ ht ↦ by simp [extendIcc_of_mem _ ht]
  algebraMap_mem' r := (contDiffOn_const (c := r)).congr fun _ ht ↦ by
    simp [extendIcc_of_mem _ ht]

@[simp, grind =]
theorem mem_temporalSubalgebra_iff {n : ℕ} {T : ℝ} {f : temporalInterval T → ℝ} :
    f ∈ temporalSubalgebra n T ↔ ContDiffOn ℝ n (extendIcc f) (temporalInterval T) := by rfl

/-- Membership in `temporalSubalgebra n T` holds iff `f` extends to a `ContDiffOn ℝ n` function on
`temporalInterval T`. -/
theorem mem_temporalSubalgebra_iff_exists_contDiffOn {n : ℕ} {T : ℝ}
    {f : temporalInterval T → ℝ} :
    f ∈ temporalSubalgebra n T ↔
      ∃ g : ℝ → ℝ, ContDiffOn ℝ n g (temporalInterval T) ∧ ∀ x : temporalInterval T, g x = f x := by
  rw [mem_temporalSubalgebra_iff]
  refine ⟨fun hf ↦ ⟨extendIcc f, hf, extendIcc_coe f⟩, ?_⟩
  rintro ⟨g, hg, hgf⟩
  exact hg.congr fun t ht ↦ by rw [extendIcc_of_mem f ht, hgf ⟨t, ht⟩]

/-- Order-antitone inclusion `C^n([0, T]) ≤ C^m([0, T])` for `m ≤ n`. -/
theorem temporalSubalgebra_le_of_le {m n : ℕ} {T : ℝ} (hmn : m ≤ n) :
    temporalSubalgebra n T ≤ temporalSubalgebra m T := fun _ hf ↦ by
  rw [mem_temporalSubalgebra_iff] at hf ⊢; exact hf.of_le (by exact_mod_cast hmn)

/-- Packages a `ContDiffOn ℝ n` function on `ℝ` as an element of `↥(temporalSubalgebra n T)`. -/
noncomputable def mkTemporalOfContDiffOn {n : ℕ} {T : ℝ} (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ n g (temporalInterval T)) : ↥(temporalSubalgebra n T) :=
  ⟨fun x ↦ g x, mem_temporalSubalgebra_iff_exists_contDiffOn.mpr ⟨g, hg, fun _ ↦ rfl⟩⟩

theorem mkTemporalOfContDiffOn_def {n : ℕ} {T : ℝ} (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ n g (temporalInterval T)) :
    (mkTemporalOfContDiffOn g hg : temporalInterval T → ℝ) = fun (x : temporalInterval T) ↦ g x :=
  rfl

@[simp, grind =]
theorem mkTemporalOfContDiffOn_apply {n : ℕ} {T : ℝ} (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ n g (temporalInterval T)) (x : temporalInterval T) :
    (mkTemporalOfContDiffOn g hg : temporalInterval T → ℝ) x = g x := rfl

/-- Characterization of `temporalSubalgebra 0 T` by subspace continuity. -/
theorem mem_temporalSubalgebra_zero_iff {T : ℝ} {f : temporalInterval T → ℝ} :
    f ∈ temporalSubalgebra 0 T ↔ Continuous f := by
  rw [mem_temporalSubalgebra_iff]
  change ContDiffOn ℝ 0 (extendIcc f) (temporalInterval T) ↔ Continuous f
  rw [contDiffOn_zero, continuousOn_iff_continuous_domRestrict, domRestrict_extendIcc]

/-- Every element of `temporalSubalgebra n T` is continuous on `temporalInterval T`. -/
theorem continuous_of_mem_temporalSubalgebra {n : ℕ} {T : ℝ}
    (f : ↥(temporalSubalgebra n T)) : Continuous (f : temporalInterval T → ℝ) :=
  mem_temporalSubalgebra_zero_iff.mp (temporalSubalgebra_le_of_le (Nat.zero_le n) f.2)

/-- Canonical `ℝ`-algebra isomorphism `↥(temporalSubalgebra 0 T) ≃ₐ[ℝ] C(temporalInterval T, ℝ)`. -/
noncomputable def temporalSpaceZeroAlgEquiv (T : ℝ) :
    ↥(temporalSubalgebra 0 T) ≃ₐ[ℝ] C(temporalInterval T, ℝ) where
  toFun f := ⟨f.1, mem_temporalSubalgebra_zero_iff.mp f.2⟩
  invFun g := ⟨g, mem_temporalSubalgebra_zero_iff.mpr g.continuous⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp, grind =]
theorem temporalSpaceZeroAlgEquiv_apply {T : ℝ} (f : ↥(temporalSubalgebra 0 T))
    (x : temporalInterval T) :
    temporalSpaceZeroAlgEquiv T f x = (f : temporalInterval T → ℝ) x := rfl

@[simp, grind =]
theorem temporalSpaceZeroAlgEquiv_symm_apply {T : ℝ} (g : C(temporalInterval T, ℝ))
    (x : temporalInterval T) :
    (temporalSpaceZeroAlgEquiv T |>.symm g : temporalInterval T → ℝ) x = g x := rfl

private lemma differentiableOn_extendIcc {n : ℕ} {T : ℝ} (hT : 0 < T)
    (f : ↥(temporalSubalgebra (n + 1) T)) :
    DifferentiableOn ℝ (extendIcc (f : temporalInterval T → ℝ)) (temporalInterval T) := by
  have hf := mem_temporalSubalgebra_iff.mp f.2
  have h1 : ContDiffOn ℝ 1 (extendIcc (f : temporalInterval T → ℝ)) (temporalInterval T) :=
    hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  exact ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_temporalInterval hT)).mp h1).1

/-- Within-interval time-differentiation linear map `C^{n+1}([0, T]) →ₗ[ℝ] C^n([0, T])` (`0 < T`).
-/
noncomputable def temporalDeriv {n : ℕ} {T : ℝ} (hT : 0 < T) :
    ↥(temporalSubalgebra (n + 1) T) →ₗ[ℝ] ↥(temporalSubalgebra n T) where
  toFun f := mkTemporalOfContDiffOn
    (derivWithin (extendIcc (f : temporalInterval T → ℝ)) (temporalInterval T))
    ((mem_temporalSubalgebra_iff.mp f.2).derivWithin (uniqueDiffOn_temporalInterval hT)
      (by exact_mod_cast le_refl (n + 1)))
  map_add' f g := by
    ext x; simp only [mkTemporalOfContDiffOn_apply, Subalgebra.coe_add, Pi.add_apply]
    have heq : Set.EqOn
        (extendIcc ((f : temporalInterval T → ℝ) + (g : temporalInterval T → ℝ)))
        (extendIcc (f : temporalInterval T → ℝ) + extendIcc (g : temporalInterval T → ℝ))
        (temporalInterval T) := fun _ ht ↦ by simp [extendIcc_of_mem _ ht]
    rw [derivWithin_congr heq (heq x.2), derivWithin_add
      (differentiableOn_extendIcc hT f x x.2) (differentiableOn_extendIcc hT g x x.2)]
  map_smul' c f := by
    ext x
    simp only [mkTemporalOfContDiffOn_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    have heq : Set.EqOn (extendIcc (c • (f : temporalInterval T → ℝ)))
        (c • extendIcc (f : temporalInterval T → ℝ)) (temporalInterval T) :=
      fun _ ht ↦ by simp [extendIcc_of_mem _ ht]
    rw [derivWithin_congr heq (heq x.2),
      derivWithin_const_smul c (differentiableOn_extendIcc hT f x x.2), smul_eq_mul]

theorem temporalDeriv_def {n : ℕ} {T : ℝ} (hT : 0 < T) (f : ↥(temporalSubalgebra (n + 1) T)) :
    (temporalDeriv hT f : temporalInterval T → ℝ) = fun (x : temporalInterval T) ↦
      derivWithin (extendIcc (f : temporalInterval T → ℝ)) (temporalInterval T) x := rfl

@[simp, grind =]
theorem temporalDeriv_apply {n : ℕ} {T : ℝ} (hT : 0 < T)
    (f : ↥(temporalSubalgebra (n + 1) T)) (x : temporalInterval T) :
    (temporalDeriv hT f : temporalInterval T → ℝ) x =
      derivWithin (extendIcc (f : temporalInterval T → ℝ)) (temporalInterval T) x := rfl

/-- Evaluation of `temporalDeriv hT` on `mkTemporalOfContDiffOn g hg`. -/
theorem temporalDeriv_mkTemporalOfContDiffOn_apply {n : ℕ} {T : ℝ} (hT : 0 < T) (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ (n + 1 : ℕ) g (temporalInterval T)) (x : temporalInterval T) :
    (temporalDeriv hT (mkTemporalOfContDiffOn g hg) : temporalInterval T → ℝ) x =
      derivWithin g (temporalInterval T) x := by
  rw [temporalDeriv_apply]
  have heq : Set.EqOn (extendIcc (mkTemporalOfContDiffOn g hg : temporalInterval T → ℝ)) g
      (temporalInterval T) := fun t ht ↦ by rw [extendIcc_of_mem _ ht, mkTemporalOfContDiffOn_apply]
  exact derivWithin_congr heq (heq x.2)

/-- Agreement of `temporalDeriv hT` with `deriv g` when `g : ℝ → ℝ` is globally `C^{n+1}`. -/
theorem temporalDeriv_eq_deriv_of_contDiff {n : ℕ} {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (n + 1 : ℕ) g) (x : temporalInterval T) :
    (temporalDeriv hT (mkTemporalOfContDiffOn g hg.contDiffOn) : temporalInterval T → ℝ) x =
      deriv g x := by
  rw [temporalDeriv_mkTemporalOfContDiffOn_apply hT g hg.contDiffOn x]
  have hdiff : DifferentiableAt ℝ g x :=
    (hg.differentiable (by exact_mod_cast Nat.succ_ne_zero n)).differentiableAt
  exact hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_temporalInterval hT x x.2)

/-- Leibniz product rule for `temporalDeriv hT` in `temporalSubalgebra n T`. -/
theorem temporalDeriv_mul {n : ℕ} {T : ℝ} (hT : 0 < T)
    (f g : ↥(temporalSubalgebra (n + 1) T)) :
    temporalDeriv hT (f * g) =
      temporalDeriv hT f *
          ⟨(g : temporalInterval T → ℝ), temporalSubalgebra_le_of_le (Nat.le_succ n) g.2⟩ +
        ⟨(f : temporalInterval T → ℝ), temporalSubalgebra_le_of_le (Nat.le_succ n) f.2⟩ *
          temporalDeriv hT g := by
  ext x
  simp only [temporalDeriv_apply, Subalgebra.coe_add, Subalgebra.coe_mul, Pi.add_apply,
    Pi.mul_apply]
  have heq : Set.EqOn
      (extendIcc ((f : temporalInterval T → ℝ) * (g : temporalInterval T → ℝ)))
      (fun t ↦ extendIcc (f : temporalInterval T → ℝ) t *
        extendIcc (g : temporalInterval T → ℝ) t)
      (temporalInterval T) := fun _ ht ↦ by simp [extendIcc_of_mem _ ht]
  rw [derivWithin_congr heq (heq x.2), derivWithin_fun_mul (differentiableOn_extendIcc hT f x x.2)
    (differentiableOn_extendIcc hT g x x.2), extendIcc_coe, extendIcc_coe]

@[simp]
theorem temporalDeriv_algebraMap {n : ℕ} {T : ℝ} (hT : 0 < T) (c : ℝ) :
    temporalDeriv (n := n) hT (algebraMap ℝ ↥(temporalSubalgebra (n + 1) T) c) = 0 := by
  ext x; rw [temporalDeriv_apply]
  have heq : Set.EqOn
      (extendIcc ((algebraMap ℝ ↥(temporalSubalgebra (n + 1) T) c :
        ↥(temporalSubalgebra (n + 1) T)) : temporalInterval T → ℝ))
      (Function.const ℝ c) (temporalInterval T) := fun _ ht ↦ by simp [extendIcc_of_mem _ ht]
  rw [derivWithin_congr heq (heq x.2), derivWithin_const]; rfl

@[simp]
theorem temporalDeriv_one {n : ℕ} {T : ℝ} (hT : 0 < T) :
    temporalDeriv (n := n) hT 1 = 0 := by
  simpa only [map_one] using temporalDeriv_algebraMap (n := n) hT 1

end TemporalSpace

/-! ### 2. Pushforward Random Space and Hypercube Product Measure -/

section RandomSpace

/-- Pushforward of a probability measure `P` along a measurable random vector
`ξ : Ω → (Fin d → ℝ)` is a probability measure. -/
theorem isProbabilityMeasure_map_randomVector {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {ξ : Ω → Fin d → ℝ} (hξ : Measurable ξ) :
    IsProbabilityMeasure (P.map ξ) :=
  (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).mpr inferInstance

/-- Change-of-variables expectation identity between `(Fin d → ℝ, P.map ξ)` and `(Ω, P)`. -/
theorem integral_map_randomVector {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d : ℕ} {P : Measure Ω} {ξ : Ω → Fin d → ℝ} (hξ : Measurable ξ)
    {f : (Fin d → ℝ) → E} (hf : AEStronglyMeasurable f (P.map ξ)) :
    ∫ x, f x ∂(P.map ξ) = ∫ ω, f (ξ ω) ∂P := integral_map hξ.aemeasurable hf

/-- Transfer of `L²` membership between `(Fin d → ℝ, P.map ξ)` and `(Ω, P)`. -/
theorem memLp_two_map_randomVector_iff {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {d : ℕ} {P : Measure Ω} {ξ : Ω → Fin d → ℝ} (hξ : Measurable ξ)
    {f : (Fin d → ℝ) → E} (hf : AEStronglyMeasurable f (P.map ξ)) :
    MemLp f 2 (P.map ξ) ↔ MemLp (f ∘ ξ) 2 P := memLp_map_measure_iff hf hξ.aemeasurable

/-- Pullback of the `L²` inner product on `Lp ℝ 2 (P.map ξ)` to an expectation on `(Ω, P)`. -/
theorem inner_lp_map_eq_integral_comp {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    {ξ : Ω → Fin d → ℝ} (hξ : Measurable ξ) (f g : Lp ℝ 2 (P.map ξ)) :
    ⟪f, g⟫_ℝ = ∫ ω, f (ξ ω) * g (ξ ω) ∂P := by
  rw [L2.inner_def,
    integral_map hξ.aemeasurable ((Lp.aestronglyMeasurable f).inner (Lp.aestronglyMeasurable g))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [mul_comm])

/-- Mutual independence of the components `ξ i : Ω → ℝ` holds iff `P.map (fun ω i ↦ ξ i ω)`
factors as `Measure.pi (fun i ↦ P.map (ξ i))`. -/
theorem map_randomVector_eq_pi_iff_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Fin d → Ω → ℝ} (hξ : ∀ i, Measurable (ξ i)) :
    P.map (fun ω i ↦ ξ i ω) = Measure.pi (fun i ↦ P.map (ξ i)) ↔ iIndepFun ξ P :=
  (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hξ i).aemeasurable).symm

/-- Closed `d`-dimensional random hypercube `∏ i : Fin d, [a_i, b_i] ⊆ (Fin d → ℝ)`. -/
def randomHypercube {d : ℕ} (a b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦ Set.Icc (a i) (b i)

theorem randomHypercube_def {d : ℕ} (a b : Fin d → ℝ) :
    randomHypercube a b = Set.univ.pi fun i ↦ Set.Icc (a i) (b i) := rfl

@[simp, grind =]
theorem mem_randomHypercube_iff {d : ℕ} {a b x : Fin d → ℝ} :
    x ∈ randomHypercube a b ↔ ∀ i, a i ≤ x i ∧ x i ≤ b i := by
  simp [randomHypercube_def, Pi.le_def, forall_and]

/-- Almost-everywhere concentration of the product uniform law on `randomHypercube a b`. -/
theorem ae_mem_randomHypercube_pi_uniformMeasure {d : ℕ} (a b : Fin d → ℝ) :
    ∀ᵐ y ∂(Measure.pi fun i : Fin d ↦ uniformMeasure (a i) (b i)), y ∈ randomHypercube a b := by
  have hall : ∀ i : Fin d,
      ∀ᵐ y ∂(Measure.pi fun j : Fin d ↦ uniformMeasure (a j) (b j)), y i ∈ Set.Ioc (a i) (b i) :=
    fun i ↦ (Measure.quasiMeasurePreserving_eval _ i).ae ae_mem_Ioc_uniformMeasure
  rw [← Filter.eventually_all] at hall
  filter_upwards [hall] with y hy
  exact mem_randomHypercube_iff.mpr fun i ↦ ⟨(hy i).1.le, (hy i).2⟩

end RandomSpace

/-! ### 3. Random Function Space `L²(Ξ, μ; ℝ)` and Orthogonal Spectral Bases -/

section RandomFunctionSpace

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- Constant unit random variable `1` as an element of `Lp ℝ 2 μ`. -/
noncomputable def rfsUnit (μ : Measure Ξ) [IsFiniteMeasure μ] : Lp ℝ 2 μ := Lp.const 2 μ (1 : ℝ)

theorem rfsUnit_def (μ : Measure Ξ) [IsFiniteMeasure μ] : rfsUnit μ = Lp.const 2 μ (1 : ℝ) := rfl

/-- Almost-everywhere evaluation of `rfsUnit μ` as the constant `1`. -/
theorem coeFn_rfsUnit (μ : Measure Ξ) [IsFiniteMeasure μ] :
    (rfsUnit μ : Ξ → ℝ) =ᵐ[μ] Function.const Ξ (1 : ℝ) := Lp.coeFn_const 2 μ (1 : ℝ)

/-- Pairing against `rfsUnit μ` computes `∫ x, f x ∂μ`. -/
theorem inner_rfsUnit_left {μ : Measure Ξ} [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) :
    ⟪rfsUnit μ, f⟫_ℝ = ∫ x, f x ∂μ := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_rfsUnit μ] with x hx; simp [hx]

/-- Symmetric pairing against `rfsUnit μ`. -/
theorem inner_rfsUnit_right {μ : Measure Ξ} [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) :
    ⟪f, rfsUnit μ⟫_ℝ = ∫ x, f x ∂μ := by rw [real_inner_comm, inner_rfsUnit_left]

/-- The unit constant mode `rfsUnit μ` has unit self-inner-product under any probability measure. -/
theorem inner_rfsUnit_self (μ : Measure Ξ) [IsProbabilityMeasure μ] :
    ⟪rfsUnit μ, rfsUnit μ⟫_ℝ = 1 := by
  rw [inner_rfsUnit_left, integral_congr_ae (coeFn_rfsUnit μ)]; simp

@[simp]
theorem norm_rfsUnit (μ : Measure Ξ) [IsProbabilityMeasure μ] : ‖rfsUnit μ‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_rfsUnit_self, Real.sqrt_one]

/-- An orthogonal family `Ψ : ℕ → Lp ℝ 2 μ` with unit constant mode `Ψ 0 = rfsUnit μ`,
nonvanishing modes, and pairwise `L²`-orthogonality. -/
def IsRandomOrthogonalFamily {μ : Measure Ξ} [IsFiniteMeasure μ] (Ψ : ℕ → Lp ℝ 2 μ) : Prop :=
  Ψ 0 = rfsUnit μ ∧ (∀ j, Ψ j ≠ 0) ∧ Pairwise (fun i j ↦ ⟪Ψ i, Ψ j⟫_ℝ = 0)

theorem isRandomOrthogonalFamily_def {μ : Measure Ξ} [IsFiniteMeasure μ] (Ψ : ℕ → Lp ℝ 2 μ) :
    IsRandomOrthogonalFamily Ψ =
      (Ψ 0 = rfsUnit μ ∧ (∀ j, Ψ j ≠ 0) ∧ Pairwise (fun i j ↦ ⟪Ψ i, Ψ j⟫_ℝ = 0)) := rfl

@[simp, grind =]
theorem isRandomOrthogonalFamily_iff {μ : Measure Ξ} [IsFiniteMeasure μ] {Ψ : ℕ → Lp ℝ 2 μ} :
    IsRandomOrthogonalFamily Ψ ↔
      Ψ 0 = rfsUnit μ ∧ (∀ j, Ψ j ≠ 0) ∧ Pairwise (fun i j ↦ ⟪Ψ i, Ψ j⟫_ℝ = 0) := Iff.rfl

/-- Strict positivity of `⟪Ψ j, Ψ j⟫_ℝ` for every mode of a random orthogonal family. -/
theorem inner_self_pos_of_isRandomOrthogonalFamily {μ : Measure Ξ} [IsFiniteMeasure μ]
    {Ψ : ℕ → Lp ℝ 2 μ} (hΨ : IsRandomOrthogonalFamily Ψ) (j : ℕ) : 0 < ⟪Ψ j, Ψ j⟫_ℝ :=
  real_inner_self_pos.mpr (hΨ.2.1 j)

/-- Kronecker-delta orthogonality identity `⟪Ψ i, Ψ j⟫_ℝ = δ_{ij} ⟪Ψ i, Ψ i⟫_ℝ`. -/
theorem inner_eq_ite_of_isRandomOrthogonalFamily {μ : Measure Ξ} [IsFiniteMeasure μ]
    {Ψ : ℕ → Lp ℝ 2 μ} (hΨ : IsRandomOrthogonalFamily Ψ) (i j : ℕ) :
    ⟪Ψ i, Ψ j⟫_ℝ = if i = j then ⟪Ψ i, Ψ i⟫_ℝ else 0 := by
  split_ifs with hij; · subst hij; rfl
  · exact hΨ.2.2 hij

/-- Every positive-index basis mode `Ψ j` (`0 < j`) has zero expectation `∫ x, Ψ j x ∂μ = 0`. -/
theorem integral_eq_zero_of_pos {μ : Measure Ξ} [IsFiniteMeasure μ] {Ψ : ℕ → Lp ℝ 2 μ}
    (hΨ : IsRandomOrthogonalFamily Ψ) {j : ℕ} (hj : 0 < j) : ∫ x, Ψ j x ∂μ = 0 := by
  rw [← inner_rfsUnit_left, ← hΨ.1]; exact hΨ.2.2 hj.ne

/-- Every random orthogonal family is `ℝ`-linearly independent in `Lp ℝ 2 μ`. -/
theorem linearIndependent_of_isRandomOrthogonalFamily {μ : Measure Ξ} [IsFiniteMeasure μ]
    {Ψ : ℕ → Lp ℝ 2 μ} (hΨ : IsRandomOrthogonalFamily Ψ) : LinearIndependent ℝ Ψ :=
  linearIndependent_of_ne_zero_of_inner_eq_zero hΨ.2.1 fun _ _ hij ↦ hΨ.2.2 hij

/-- Continuous linear dual coordinate functional `Ψ^i[f] = ⟪Ψ_i, f⟫ / ⟪Ψ_i, Ψ_i⟫` on `Lp ℝ 2 μ`.
-/
noncomputable def dualModeCLM {μ : Measure Ξ} (Ψ : ℕ → Lp ℝ 2 μ) (i : ℕ) : Lp ℝ 2 μ →L[ℝ] ℝ :=
  (⟪Ψ i, Ψ i⟫_ℝ)⁻¹ • innerSL ℝ (Ψ i)

theorem dualModeCLM_def {μ : Measure Ξ} (Ψ : ℕ → Lp ℝ 2 μ) (i : ℕ) :
    dualModeCLM Ψ i = (⟪Ψ i, Ψ i⟫_ℝ)⁻¹ • innerSL ℝ (Ψ i) := rfl

@[simp, grind =]
theorem dualModeCLM_apply {μ : Measure Ξ} (Ψ : ℕ → Lp ℝ 2 μ) (i : ℕ) (f : Lp ℝ 2 μ) :
    dualModeCLM Ψ i f = ⟪Ψ i, f⟫_ℝ / ⟪Ψ i, Ψ i⟫_ℝ := by simp [dualModeCLM_def, div_eq_inv_mul]

/-- Biorthogonality of `dualModeCLM Ψ i` against `Ψ j`. -/
theorem dualModeCLM_self_of_isRandomOrthogonalFamily {μ : Measure Ξ} [IsFiniteMeasure μ]
    {Ψ : ℕ → Lp ℝ 2 μ} (hΨ : IsRandomOrthogonalFamily Ψ) (i j : ℕ) :
    dualModeCLM Ψ i (Ψ j) = if i = j then 1 else 0 := by
  rw [dualModeCLM_apply, inner_eq_ite_of_isRandomOrthogonalFamily hΨ]
  split_ifs with hij
  · exact div_self (inner_self_pos_of_isRandomOrthogonalFamily hΨ i).ne'
  · exact zero_div _

/-- On a probability space, `dualModeCLM Ψ 0` computes the mean `∫ x, f x ∂μ`. -/
theorem dualModeCLM_zero_eq_integral {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {Ψ : ℕ → Lp ℝ 2 μ} (hΨ : IsRandomOrthogonalFamily Ψ) (f : Lp ℝ 2 μ) :
    dualModeCLM Ψ 0 f = ∫ x, f x ∂μ := by
  rw [dualModeCLM_apply, hΨ.1, inner_rfsUnit_self, div_one, inner_rfsUnit_left]

/-- Complete random orthogonal basis `Ψ : ℕ → Lp ℝ 2 μ` in `L²(Ξ, μ; ℝ)`. -/
def IsCompleteRandomBasis {μ : Measure Ξ} [IsFiniteMeasure μ] (Ψ : ℕ → Lp ℝ 2 μ) : Prop :=
  IsRandomOrthogonalFamily Ψ ∧
    Submodule.topologicalClosure (Submodule.span ℝ (Set.range Ψ)) = ⊤

theorem isCompleteRandomBasis_def {μ : Measure Ξ} [IsFiniteMeasure μ] (Ψ : ℕ → Lp ℝ 2 μ) :
    IsCompleteRandomBasis Ψ = (IsRandomOrthogonalFamily Ψ ∧
      Submodule.topologicalClosure (Submodule.span ℝ (Set.range Ψ)) = ⊤) := rfl

@[simp, grind =]
theorem isCompleteRandomBasis_iff {μ : Measure Ξ} [IsFiniteMeasure μ] {Ψ : ℕ → Lp ℝ 2 μ} :
    IsCompleteRandomBasis Ψ ↔ IsRandomOrthogonalFamily Ψ ∧
      Submodule.topologicalClosure (Submodule.span ℝ (Set.range Ψ)) = ⊤ := Iff.rfl

/-- Any `HilbertBasis ℕ ℝ (Lp ℝ 2 μ)` with `b 0 = rfsUnit μ` satisfies `IsCompleteRandomBasis`. -/
theorem isCompleteRandomBasis_of_hilbertBasis {μ : Measure Ξ} [IsFiniteMeasure μ]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (hb0 : b 0 = rfsUnit μ) : IsCompleteRandomBasis b :=
  ⟨⟨hb0, b.orthonormal.ne_zero, fun _ _ hij ↦ b.orthonormal.2 hij⟩, b.dense_span⟩

private lemma orthonormal_normalized {μ : Measure Ξ} [IsFiniteMeasure μ] {Ψ : ℕ → Lp ℝ 2 μ}
    (hΨ : IsRandomOrthogonalFamily Ψ) : Orthonormal ℝ (fun j ↦ (‖Ψ j‖)⁻¹ • Ψ j) := by
  rw [orthonormal_iff_ite]; intro i j
  rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  split_ifs with hij
  · subst hij; have hpos : 0 < ‖Ψ i‖ := norm_pos_iff.mpr (hΨ.2.1 i)
    rw [real_inner_self_eq_norm_sq]; field_simp [hpos.ne']
  · rw [hΨ.2.2 hij, mul_zero, mul_zero]

private lemma span_normalized_eq {μ : Measure Ξ} [IsFiniteMeasure μ] {Ψ : ℕ → Lp ℝ 2 μ}
    (hΨ : IsRandomOrthogonalFamily Ψ) :
    Submodule.span ℝ (Set.range fun j ↦ (‖Ψ j‖)⁻¹ • Ψ j) = Submodule.span ℝ (Set.range Ψ) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨j, rfl⟩; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rintro _ ⟨j, rfl⟩
    have hpos : ‖Ψ j‖ ≠ 0 := norm_ne_zero_iff.mpr (hΨ.2.1 j)
    rw [show Ψ j = ‖Ψ j‖ • ((‖Ψ j‖)⁻¹ • Ψ j) by rw [smul_smul, mul_inv_cancel₀ hpos, one_smul]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private noncomputable def toHilbertBasis {μ : Measure Ξ} [IsFiniteMeasure μ] {Ψ : ℕ → Lp ℝ 2 μ}
    (hΨ : IsCompleteRandomBasis Ψ) : HilbertBasis ℕ ℝ (Lp ℝ 2 μ) :=
  HilbertBasis.mk (orthonormal_normalized hΨ.1) (by rw [span_normalized_eq hΨ.1, hΨ.2])

/-- **Unconditional `L²` Fourier-chaos expansion**: `∑_j dualModeCLM Ψ j f • Ψ j` converges
unconditionally to `f` in `Lp ℝ 2 μ`. -/
theorem hasSum_dualModeCLM_smul {μ : Measure Ξ} [IsFiniteMeasure μ] {Ψ : ℕ → Lp ℝ 2 μ}
    (hΨ : IsCompleteRandomBasis Ψ) (f : Lp ℝ 2 μ) :
    HasSum (fun j ↦ dualModeCLM Ψ j f • Ψ j) f := by
  let b := toHilbertBasis hΨ
  have hb : ⇑b = fun j ↦ (‖Ψ j‖)⁻¹ • Ψ j := HilbertBasis.coe_mk _ _
  refine (b.hasSum_repr f).congr_fun fun j ↦ ?_
  rw [b.repr_apply_apply, hb, inner_smul_left, RCLike.conj_to_real, smul_smul, dualModeCLM_apply,
    real_inner_self_eq_norm_sq]
  have hpos : ‖Ψ j‖ ≠ 0 := norm_ne_zero_iff.mpr (hΨ.1.2.1 j)
  congr 1; field_simp [hpos]

/-- **Parseval norm-square identity**: `∑_j ⟪Ψ_j, Ψ_j⟫_ℝ * (dualModeCLM Ψ j f)^2 = ‖f‖^2`. -/
theorem hasSum_norm_sq_of_isCompleteRandomBasis {μ : Measure Ξ} [IsFiniteMeasure μ]
    {Ψ : ℕ → Lp ℝ 2 μ} (hΨ : IsCompleteRandomBasis Ψ) (f : Lp ℝ 2 μ) :
    HasSum (fun j ↦ ⟪Ψ j, Ψ j⟫_ℝ * (dualModeCLM Ψ j f) ^ 2) (‖f‖ ^ 2) := by
  let b := toHilbertBasis hΨ
  have hb : ⇑b = fun j ↦ (‖Ψ j‖)⁻¹ • Ψ j := HilbertBasis.coe_mk _ _
  have hparseval := b.hasSum_inner_mul_inner f f
  rw [real_inner_self_eq_norm_sq] at hparseval
  refine hparseval.congr_fun fun j ↦ ?_
  rw [hb, inner_smul_right, inner_smul_left, RCLike.conj_to_real, real_inner_comm _ f,
    dualModeCLM_apply, real_inner_self_eq_norm_sq (Ψ j)]
  have hpos : ‖Ψ j‖ ≠ 0 := norm_ne_zero_iff.mpr (hΨ.1.2.1 j)
  field_simp [hpos]

end RandomFunctionSpace

/-! ### 4. Solution Space, Root Space, Stochastic IVP, and Intended-Domain Witnesses -/

section TensorSpacesAndIVP

/-- Zero-extension of a vector-valued temporal trajectory `temporalInterval T → E` to `ℝ → E`. -/
noncomputable def extendTemporalProcess {E : Type*} [Zero E] {T : ℝ}
    (g : temporalInterval T → E) : ℝ → E :=
  fun t ↦ @dite _ (t ∈ temporalInterval T) (Classical.propDecidable _) (fun h ↦ g ⟨t, h⟩)
    (fun _ ↦ 0)

theorem extendTemporalProcess_def {E : Type*} [Zero E] {T : ℝ} (g : temporalInterval T → E)
    (t : ℝ) [Decidable (t ∈ temporalInterval T)] :
    extendTemporalProcess g t = if h : t ∈ temporalInterval T then g ⟨t, h⟩ else 0 := by
  unfold extendTemporalProcess; congr

/-- Evaluation of `extendTemporalProcess g` at `t ∈ temporalInterval T`. -/
theorem extendTemporalProcess_of_mem {E : Type*} [Zero E] {T t : ℝ}
    (g : temporalInterval T → E) (ht : t ∈ temporalInterval T) :
    extendTemporalProcess g t = g ⟨t, ht⟩ := by simp [extendTemporalProcess, ht]

@[simp, grind =]
theorem extendTemporalProcess_coe {E : Type*} [Zero E] {T : ℝ} (g : temporalInterval T → E)
    (x : temporalInterval T) : extendTemporalProcess g x = g x :=
  extendTemporalProcess_of_mem g x.2

/-- Canonical `ℝ`-linear evaluation map realizing an element of
`↥(temporalSubalgebra n T) ⊗[ℝ] Lp ℝ 2 μ` as an `Lp ℝ 2 μ`-valued process on `temporalInterval T`
(`n = 2` gives the solution space; `n = 0` gives the root space). -/
noncomputable def evalTensorProcess {Ξ : Type*} [MeasurableSpace Ξ] (n : ℕ) (T : ℝ)
    (μ : Measure Ξ) :
    (↥(temporalSubalgebra n T) ⊗[ℝ] Lp ℝ 2 μ) →ₗ[ℝ] (temporalInterval T → Lp ℝ 2 μ) :=
  TensorProduct.lift (LinearMap.mk₂ ℝ
    (fun (f : ↥(temporalSubalgebra n T)) (ψ : Lp ℝ 2 μ) (t : temporalInterval T) ↦
      (f : temporalInterval T → ℝ) t • ψ)
    (fun f₁ f₂ ψ ↦ funext fun t ↦ add_smul ((f₁ : temporalInterval T → ℝ) t)
      ((f₂ : temporalInterval T → ℝ) t) ψ)
    (fun c f ψ ↦ funext fun t ↦ mul_smul c ((f : temporalInterval T → ℝ) t) ψ)
    (fun f ψ₁ ψ₂ ↦ funext fun t ↦ smul_add ((f : temporalInterval T → ℝ) t) ψ₁ ψ₂)
    (fun c f ψ ↦ funext fun t ↦ smul_comm ((f : temporalInterval T → ℝ) t) c ψ))

theorem evalTensorProcess_def {Ξ : Type*} [MeasurableSpace Ξ] (n : ℕ) (T : ℝ) (μ : Measure Ξ) :
    evalTensorProcess n T μ = TensorProduct.lift (LinearMap.mk₂ ℝ
      (fun (f : ↥(temporalSubalgebra n T)) (ψ : Lp ℝ 2 μ) (t : temporalInterval T) ↦
        (f : temporalInterval T → ℝ) t • ψ)
      (fun f₁ f₂ ψ ↦ funext fun t ↦ add_smul ((f₁ : temporalInterval T → ℝ) t)
        ((f₂ : temporalInterval T → ℝ) t) ψ)
      (fun c f ψ ↦ funext fun t ↦ mul_smul c ((f : temporalInterval T → ℝ) t) ψ)
      (fun f ψ₁ ψ₂ ↦ funext fun t ↦ smul_add ((f : temporalInterval T → ℝ) t) ψ₁ ψ₂)
      (fun c f ψ ↦ funext fun t ↦ smul_comm ((f : temporalInterval T → ℝ) t) c ψ)) := rfl

@[simp, grind =]
theorem evalTensorProcess_tmul {Ξ : Type*} [MeasurableSpace Ξ] (n : ℕ) (T : ℝ) (μ : Measure Ξ)
    (f : ↥(temporalSubalgebra n T)) (ψ : Lp ℝ 2 μ) (t : temporalInterval T) :
    evalTensorProcess n T μ (f ⊗ₜ[ℝ] ψ) t = (f : temporalInterval T → ℝ) t • ψ := rfl

/-- Every realized tensor process `evalTensorProcess n T μ u` is continuous on `[0, T]`. -/
theorem continuous_evalTensorProcess {Ξ : Type*} [MeasurableSpace Ξ] (n : ℕ) (T : ℝ)
    (μ : Measure Ξ) (u : ↥(temporalSubalgebra n T) ⊗[ℝ] Lp ℝ 2 μ) :
    Continuous (evalTensorProcess n T μ u) := by
  induction u using TensorProduct.inductionOn with
  | tmul f ψ =>
    change Continuous fun t : temporalInterval T ↦ (f : temporalInterval T → ℝ) t • ψ
    exact (continuous_of_mem_temporalSubalgebra f).smul continuous_const
  | add _ _ hx hy => rw [map_add]; exact hx.add hy

private lemma differentiableOn_extendTemporalProcess_evalTensorProcess {Ξ : Type*}
    [MeasurableSpace Ξ] {n : ℕ} {T : ℝ} (hT : 0 < T) (μ : Measure Ξ)
    (u : ↥(temporalSubalgebra (n + 1) T) ⊗[ℝ] Lp ℝ 2 μ) :
    DifferentiableOn ℝ (extendTemporalProcess (evalTensorProcess (n + 1) T μ u))
      (temporalInterval T) := by
  induction u using TensorProduct.inductionOn with
  | tmul f ψ =>
    refine ((differentiableOn_extendIcc hT f).smul_const ψ).congr fun r hr ↦ ?_
    rw [extendTemporalProcess_of_mem _ hr, evalTensorProcess_tmul, extendIcc_of_mem _ hr]
  | add x y hx hy =>
    rw [map_add]
    exact (hx.add hy).congr fun _ hr ↦ by simp [extendTemporalProcess_of_mem _ hr]

/-- **Compatibility of algebraic tensor-product differentiation with Bochner `derivWithin`**. -/
theorem evalTensorProcess_map_temporalDeriv {Ξ : Type*} [MeasurableSpace Ξ] {n : ℕ} {T : ℝ}
    (hT : 0 < T) (μ : Measure Ξ) (u : ↥(temporalSubalgebra (n + 1) T) ⊗[ℝ] Lp ℝ 2 μ)
    (t : temporalInterval T) :
    evalTensorProcess n T μ (TensorProduct.map (temporalDeriv hT) LinearMap.id u) t =
      derivWithin (extendTemporalProcess (evalTensorProcess (n + 1) T μ u))
        (temporalInterval T) t := by
  induction u using TensorProduct.inductionOn with
  | tmul f ψ =>
    simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, evalTensorProcess_tmul,
      temporalDeriv_apply]
    have heq : Set.EqOn (extendTemporalProcess (evalTensorProcess (n + 1) T μ (f ⊗ₜ[ℝ] ψ)))
        (fun r ↦ extendIcc (f : temporalInterval T → ℝ) r • ψ) (temporalInterval T) :=
      fun r hr ↦ by
        dsimp only
        rw [extendTemporalProcess_of_mem _ hr, evalTensorProcess_tmul, extendIcc_of_mem _ hr]
    rw [derivWithin_congr heq (heq t.2),
      derivWithin_smul_const (differentiableOn_extendIcc hT f t t.2) ψ]
  | add x y hx hy =>
    rw [map_add, map_add, Pi.add_apply, hx, hy, map_add]
    have heq : Set.EqOn
        (extendTemporalProcess (evalTensorProcess (n + 1) T μ x + evalTensorProcess (n + 1) T μ y))
        (extendTemporalProcess (evalTensorProcess (n + 1) T μ x) +
          extendTemporalProcess (evalTensorProcess (n + 1) T μ y))
        (temporalInterval T) := fun _ hr ↦ by simp [extendTemporalProcess_of_mem _ hr]
    rw [derivWithin_congr heq (heq t.2),
      derivWithin_add
        (differentiableOn_extendTemporalProcess_evalTensorProcess hT μ x t t.2)
        (differentiableOn_extendTemporalProcess_evalTensorProcess hT μ y t t.2)]

/-- Model input `3`-tuple `x(t, ξ) = (m(t, ξ), F(t, ξ), p(t, ξ))` of the stochastic ODE. -/
def stochasticModelInput {Ξ : Type*} (m F p : ℝ → Ξ → ℝ) (t : ℝ) (xi : Ξ) : Fin 3 → ℝ :=
  ![m t xi, F t xi, p t xi]

theorem stochasticModelInput_def {Ξ : Type*} (m F p : ℝ → Ξ → ℝ) (t : ℝ) (xi : Ξ) :
    stochasticModelInput m F p t xi = ![m t xi, F t xi, p t xi] := rfl

@[simp, grind =]
theorem stochasticModelInput_zero {Ξ : Type*} (m F p : ℝ → Ξ → ℝ) (t : ℝ) (xi : Ξ) :
    stochasticModelInput m F p t xi 0 = m t xi := rfl

@[simp, grind =]
theorem stochasticModelInput_one {Ξ : Type*} (m F p : ℝ → Ξ → ℝ) (t : ℝ) (xi : Ξ) :
    stochasticModelInput m F p t xi 1 = F t xi := rfl

@[simp, grind =]
theorem stochasticModelInput_two {Ξ : Type*} (m F p : ℝ → Ξ → ℝ) (t : ℝ) (xi : Ξ) :
    stochasticModelInput m F p t xi 2 = p t xi := rfl

/-- Non-autonomous second-order stochastic initial-value problem on `[0, T]` (`0 < T`):
`m(t, ξ) ≠ 0` on `[0, T] × Ξ`, and for `μ`-almost every `ξ`, `t ↦ u(t, ξ)` is `C²` on `[0, T]`
with initial conditions `(u₀(ξ), v₀(ξ))` and `m(t, ξ) ü(t, ξ) + F(t, ξ) = p(t, ξ)` on `[0, T]`. -/
def SatisfiesStochasticIVP {Ξ : Type*} [MeasurableSpace Ξ] (T : ℝ) (μ : Measure Ξ)
    (u m F p : ℝ → Ξ → ℝ) (u₀ v₀ : Ξ → ℝ) : Prop :=
  0 < T ∧ (∀ t ∈ temporalInterval T, ∀ xi, m t xi ≠ 0) ∧
    (∀ᵐ xi ∂μ, ContDiffOn ℝ 2 (fun t ↦ u t xi) (temporalInterval T) ∧
      u 0 xi = u₀ xi ∧ derivWithin (fun t ↦ u t xi) (temporalInterval T) 0 = v₀ xi ∧
      ∀ t ∈ temporalInterval T, m t xi *
          derivWithin (fun s ↦ derivWithin (fun r ↦ u r xi) (temporalInterval T) s)
            (temporalInterval T) t + F t xi = p t xi)

theorem satisfiesStochasticIVP_def {Ξ : Type*} [MeasurableSpace Ξ] (T : ℝ) (μ : Measure Ξ)
    (u m F p : ℝ → Ξ → ℝ) (u₀ v₀ : Ξ → ℝ) :
    SatisfiesStochasticIVP T μ u m F p u₀ v₀ =
      (0 < T ∧ (∀ t ∈ temporalInterval T, ∀ xi, m t xi ≠ 0) ∧
        (∀ᵐ xi ∂μ, ContDiffOn ℝ 2 (fun t ↦ u t xi) (temporalInterval T) ∧
          u 0 xi = u₀ xi ∧ derivWithin (fun t ↦ u t xi) (temporalInterval T) 0 = v₀ xi ∧
          ∀ t ∈ temporalInterval T, m t xi *
              derivWithin (fun s ↦ derivWithin (fun r ↦ u r xi) (temporalInterval T) s)
                (temporalInterval T) t + F t xi = p t xi)) := rfl

@[simp, grind =]
theorem satisfiesStochasticIVP_iff {Ξ : Type*} [MeasurableSpace Ξ] {T : ℝ} {μ : Measure Ξ}
    {u m F p : ℝ → Ξ → ℝ} {u₀ v₀ : Ξ → ℝ} :
    SatisfiesStochasticIVP T μ u m F p u₀ v₀ ↔
      0 < T ∧ (∀ t ∈ temporalInterval T, ∀ xi, m t xi ≠ 0) ∧
        (∀ᵐ xi ∂μ, ContDiffOn ℝ 2 (fun t ↦ u t xi) (temporalInterval T) ∧
          u 0 xi = u₀ xi ∧ derivWithin (fun t ↦ u t xi) (temporalInterval T) 0 = v₀ xi ∧
          ∀ t ∈ temporalInterval T, m t xi *
              derivWithin (fun s ↦ derivWithin (fun r ↦ u r xi) (temporalInterval T) s)
                (temporalInterval T) t + F t xi = p t xi) := Iff.rfl

/-- Isolation of within-interval acceleration `(p - F) / m` via `stochasticModelInput`. -/
theorem SatisfiesStochasticIVP.acceleration_eq {Ξ : Type*} [MeasurableSpace Ξ] {T : ℝ}
    {μ : Measure Ξ} {u m F p : ℝ → Ξ → ℝ} {u₀ v₀ : Ξ → ℝ}
    (h : SatisfiesStochasticIVP T μ u m F p u₀ v₀) :
    ∀ᵐ xi ∂μ, ∀ t ∈ temporalInterval T,
      derivWithin (fun s ↦ derivWithin (fun r ↦ u r xi) (temporalInterval T) s)
          (temporalInterval T) t =
        (stochasticModelInput m F p t xi 2 - stochasticModelInput m F p t xi 1) /
          stochasticModelInput m F p t xi 0 := by
  filter_upwards [h.2.2] with xi hxi t ht
  simp only [stochasticModelInput_zero, stochasticModelInput_one, stochasticModelInput_two]
  rw [eq_div_iff (h.2.1 t ht xi)]; linarith [hxi.2.2.2 t ht]

/-- Sufficient criterion for `SatisfiesStochasticIVP` when `t ↦ u t xi` is `μ`-almost everywhere
globally `C²` on `ℝ`. -/
theorem satisfiesStochasticIVP_of_contDiff {Ξ : Type*} [MeasurableSpace Ξ] {T : ℝ} (hT : 0 < T)
    {μ : Measure Ξ} {u m F p : ℝ → Ξ → ℝ} {u₀ v₀ : Ξ → ℝ}
    (hm : ∀ t ∈ temporalInterval T, ∀ xi, m t xi ≠ 0)
    (hae : ∀ᵐ xi ∂μ, ContDiff ℝ 2 (fun t ↦ u t xi) ∧ u 0 xi = u₀ xi ∧
      deriv (fun t ↦ u t xi) 0 = v₀ xi ∧
      ∀ t ∈ temporalInterval T, m t xi * deriv (deriv fun r ↦ u r xi) t + F t xi = p t xi) :
    SatisfiesStochasticIVP T μ u m F p u₀ v₀ := by
  refine ⟨hT, hm, ?_⟩
  have huniq := uniqueDiffOn_temporalInterval hT
  have h0 : (0 : ℝ) ∈ temporalInterval T := zero_mem_temporalInterval hT.le
  filter_upwards [hae] with xi ⟨hcd, hu0, hv0, hode⟩
  have hd1_eq : ∀ s ∈ temporalInterval T,
      derivWithin (fun r ↦ u r xi) (temporalInterval T) s = deriv (fun r ↦ u r xi) s :=
    fun s hs ↦ ((hcd.differentiable (by norm_num)).differentiableAt).hasDerivAt.hasDerivWithinAt
      |>.derivWithin (huniq s hs)
  have hd2_diff : Differentiable ℝ (deriv fun r ↦ u r xi) := by
    have hcd1 : ContDiff ℝ 1 (deriv fun r ↦ u r xi) := by simpa using hcd.iterate_deriv' 1 1
    exact hcd1.differentiable (by norm_num)
  refine ⟨hcd.contDiffOn, hu0, (hd1_eq 0 h0).trans hv0, fun t ht ↦ ?_⟩
  rw [derivWithin_congr hd1_eq (hd1_eq t ht),
    hd2_diff.differentiableAt.hasDerivAt.hasDerivWithinAt.derivWithin (huniq t ht)]
  exact hode t ht

/-- Probability-orthonormal Legendre mode `Polynomial.probLegendreFun a b n` lifted to
`Lp ℝ 2 (uniformMeasure a b)` for `a < b`. -/
noncomputable def probLegendreLp (a b : ℝ) (hab : a < b) (n : ℕ) :
    Lp ℝ 2 (uniformMeasure a b) :=
  MemLp.toLp (Polynomial.probLegendreFun a b n) <| by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (Polynomial.continuous_probLegendreFun a b n).continuousOn
    refine MemLp.of_bound (Polynomial.measurable_probLegendreFun a b n).aestronglyMeasurable
      (C + (b - a)) ?_
    filter_upwards [ae_mem_Ioc_uniformMeasure] with x hx
    exact (hC x (Set.Ioc_subset_Icc_self hx)).trans (le_add_of_nonneg_right (sub_nonneg.mpr hab.le))

/-- Almost-everywhere evaluation of `probLegendreLp a b hab n`. -/
theorem coeFn_probLegendreLp (a b : ℝ) (hab : a < b) (n : ℕ) :
    (probLegendreLp a b hab n : ℝ → ℝ) =ᵐ[uniformMeasure a b] Polynomial.probLegendreFun a b n := by
  rw [probLegendreLp]; exact MemLp.coeFn_toLp _

@[simp]
theorem probLegendreLp_zero (a b : ℝ) (hab : a < b) :
    probLegendreLp a b hab 0 = rfsUnit (uniformMeasure a b) := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_probLegendreLp a b hab 0, coeFn_rfsUnit (uniformMeasure a b)] with x hx1 hx2
  rw [hx1, hx2, Polynomial.probLegendreFun_zero, Function.const_apply]

/-- Orthonormality of `probLegendreLp a b hab` in `Lp ℝ 2 (uniformMeasure a b)`. -/
theorem inner_probLegendreLp (a b : ℝ) (hab : a < b) (m n : ℕ) :
    ⟪probLegendreLp a b hab m, probLegendreLp a b hab n⟫_ℝ = if m = n then 1 else 0 := by
  rw [L2.inner_def]
  have hcongr :
      (fun x ↦ ⟪(probLegendreLp a b hab m : ℝ → ℝ) x,
        (probLegendreLp a b hab n : ℝ → ℝ) x⟫_ℝ) =ᵐ[uniformMeasure a b]
      fun x ↦ Polynomial.probLegendreFun a b m x * Polynomial.probLegendreFun a b n x := by
    filter_upwards [coeFn_probLegendreLp a b hab m, coeFn_probLegendreLp a b hab n] with x hxm hxn
    simp [hxm, hxn, mul_comm]
  rw [integral_congr_ae hcongr, Polynomial.integral_probLegendreFun_mul_uniformMeasure hab m n]

@[simp]
theorem norm_probLegendreLp (a b : ℝ) (hab : a < b) (n : ℕ) :
    ‖probLegendreLp a b hab n‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_probLegendreLp a b hab n n]; simp

/-- **Intended-domain witness**: `probLegendreLp a b hab` forms a
`Papers.arxiv_2105_10544.IsRandomOrthogonalFamily` in `Lp ℝ 2 (uniformMeasure a b)`. -/
theorem isRandomOrthogonalFamily_probLegendreLp (a b : ℝ) (hab : a < b) :
    IsRandomOrthogonalFamily (probLegendreLp a b hab) := by
  refine ⟨probLegendreLp_zero a b hab, fun j hj ↦ ?_, fun i j hij ↦ ?_⟩
  · have hnorm := norm_probLegendreLp a b hab j
    rw [hj, norm_zero] at hnorm; exact zero_ne_one hnorm
  · dsimp; rw [inner_probLegendreLp a b hab i j]; simp [hij]

private lemma exp_moment_uniformMeasure (a b : ℝ) :
    ∃ c : ℝ, 0 < c ∧ Integrable (fun x : ℝ ↦ Real.exp (c * |x|)) (uniformMeasure a b) :=
  ⟨1, one_pos, integrable_uniformMeasure
    ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).continuousOn
      |>.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)⟩

private lemma integrable_pow_mul_probLegendre_mul (a b : ℝ) (m k : ℕ)
    {g : Lp ℝ 2 (uniformMeasure a b)} :
    Integrable (fun x : ℝ ↦ x ^ m * Polynomial.probLegendreFun a b k x * g x)
      (uniformMeasure a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_pow m).mul (Polynomial.continuous_probLegendreFun a b k)).continuousOn
  have hmem : MemLp (fun x : ℝ ↦ x ^ m * Polynomial.probLegendreFun a b k x) 2
      (uniformMeasure a b) := by
    refine MemLp.of_bound
      (((continuous_pow m).mul (Polynomial.continuous_probLegendreFun a b k)).measurable
        |>.aestronglyMeasurable) C ?_
    filter_upwards [ae_mem_Ioc_uniformMeasure] with x hx; exact hC x (Set.Ioc_subset_Icc_self hx)
  simpa only [Pi.mul_def] using hmem.integrable_mul (Lp.memLp g)

/-- **Completeness witness**: `probLegendreLp a b hab` forms a complete random orthogonal basis of
`Lp ℝ 2 (uniformMeasure a b)` for every `a < b`. -/
theorem isCompleteRandomBasis_probLegendreLp (a b : ℝ) (hab : a < b) :
    IsCompleteRandomBasis (probLegendreLp a b hab) := by
  refine ⟨isRandomOrthogonalFamily_probLegendreLp a b hab, ?_⟩
  have horth : (Submodule.span ℝ (Set.range (probLegendreLp a b hab)))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro g hg
    have hbase : ∀ k : ℕ,
        ∫ x, Polynomial.probLegendreFun a b k x * g x ∂uniformMeasure a b = 0 := fun k ↦ by
      have h0 := (Submodule.mem_orthogonal _ _).mp hg _ (Submodule.subset_span ⟨k, rfl⟩)
      rw [L2.inner_def] at h0; rw [← h0]; refine integral_congr_ae ?_
      filter_upwards [coeFn_probLegendreLp a b hab k] with x hx; simp [hx, mul_comm]
    have hind : ∀ m k : ℕ,
        ∫ x, x ^ m * Polynomial.probLegendreFun a b k x * g x ∂uniformMeasure a b = 0 := by
      intro m; induction m with
      | zero => intro k; simpa only [pow_zero, one_mul] using hbase k
      | succ m ihm =>
        intro k
        let t1 : ℝ → ℝ := fun x ↦ if k = 0 then 0 else Polynomial.probLegendreRecCoeff a b (k - 1) *
          (x ^ m * Polynomial.probLegendreFun a b (k - 1) x * g x)
        let t2 : ℝ → ℝ := fun x ↦ ((a + b) / 2) * (x ^ m * Polynomial.probLegendreFun a b k x * g x)
        let t3 : ℝ → ℝ := fun x ↦ Polynomial.probLegendreRecCoeff a b k *
          (x ^ m * Polynomial.probLegendreFun a b (k + 1) x * g x)
        have hrew : (fun x : ℝ ↦ x ^ (m + 1) * Polynomial.probLegendreFun a b k x * g x) =
            fun x ↦ (t1 x + t2 x) + t3 x := by
          ext x; dsimp only [t1, t2, t3]
          have hx : x ^ (m + 1) * Polynomial.probLegendreFun a b k x * g x =
              x ^ m * (x * Polynomial.probLegendreFun a b k x) * g x := by ring
          rw [hx, Polynomial.mul_probLegendreFun hab.ne k x]; split_ifs <;> ring
        have hi1 : Integrable t1 (uniformMeasure a b) := by
          dsimp only [t1]; split_ifs
          · exact integrable_zero _ _ _
          · exact (integrable_pow_mul_probLegendre_mul a b m (k - 1)).const_mul _
        have hi2 : Integrable t2 (uniformMeasure a b) :=
          (integrable_pow_mul_probLegendre_mul a b m k).const_mul _
        have hi3 : Integrable t3 (uniformMeasure a b) :=
          (integrable_pow_mul_probLegendre_mul a b m (k + 1)).const_mul _
        have hi12 : Integrable (fun x ↦ t1 x + t2 x) (uniformMeasure a b) := hi1.add hi2
        rw [hrew, integral_add hi12 hi3, integral_add hi1 hi2]
        have hz1 : ∫ x, t1 x ∂uniformMeasure a b = 0 := by
          dsimp only [t1]; split_ifs; · simp
          · rw [integral_const_mul, ihm (k - 1), mul_zero]
        have hz2 : ∫ x, t2 x ∂uniformMeasure a b = 0 := by
          dsimp only [t2]; rw [integral_const_mul, ihm k, mul_zero]
        have hz3 : ∫ x, t3 x ∂uniformMeasure a b = 0 := by
          dsimp only [t3]; rw [integral_const_mul, ihm (k + 1), mul_zero]
        rw [hz1, hz2, hz3, add_zero, add_zero]
    have hmom : ∀ m : ℕ, ∫ x, (algebraMap ℝ ℝ x) ^ m * g x ∂uniformMeasure a b = 0 := fun m ↦ by
      change ∫ x, x ^ m * g x ∂uniformMeasure a b = 0
      simpa only [Polynomial.probLegendreFun_zero, mul_one] using hind m 0
    exact Lp.eq_zero_iff_ae_eq_zero.mpr
      (TauCeti.ae_eq_zero_of_forall_moment_eq_zero_of_exists_integrable_exp
        (exp_moment_uniformMeasure a b) (Lp.memLp g) hmom)
  have hortho : Orthonormal ℝ (probLegendreLp a b hab) := by
    rw [orthonormal_iff_ite]; exact inner_probLegendreLp a b hab
  let hb := HilbertBasis.mkOfOrthogonalEqBot hortho horth
  have hcoe : ⇑hb = probLegendreLp a b hab := HilbertBasis.coe_mkOfOrthogonalEqBot hortho horth
  simpa only [hcoe] using hb.dense_span

/-- Exact free-vibration displacement response of an undamped stochastic single-degree-of-freedom
oscillator `m₀ ü + ξ u = 0` with random stiffness `ξ`. -/
noncomputable def sdofFreeResponse (m₀ u₀ v₀ t xi : ℝ) : ℝ :=
  u₀ * Real.cos (Real.sqrt (xi / m₀) * t) +
    (v₀ / Real.sqrt (xi / m₀)) * Real.sin (Real.sqrt (xi / m₀) * t)

theorem sdofFreeResponse_def (m₀ u₀ v₀ t xi : ℝ) :
    sdofFreeResponse m₀ u₀ v₀ t xi =
      u₀ * Real.cos (Real.sqrt (xi / m₀) * t) +
        (v₀ / Real.sqrt (xi / m₀)) * Real.sin (Real.sqrt (xi / m₀) * t) := rfl

/-- **Intended-domain witness for `SatisfiesStochasticIVP`**: for `0 < T`, `0 < m₀`, and
`0 < k_a < k_b`, `uniformMeasure k_a k_b` is a probability measure and `sdofFreeResponse m₀ u₀ v₀`
satisfies `m₀ ü + ξ u = 0` on `[0, T]` almost everywhere. -/
theorem satisfiesStochasticIVP_sdofFreeResponse {T m₀ k_a k_b : ℝ} (hT : 0 < T) (hm₀ : 0 < m₀)
    (hka : 0 < k_a) (hkab : k_a < k_b) (u₀ v₀ : ℝ) :
    IsProbabilityMeasure (uniformMeasure k_a k_b) ∧
      SatisfiesStochasticIVP T (uniformMeasure k_a k_b) (sdofFreeResponse m₀ u₀ v₀)
        (fun _ _ ↦ m₀) (fun t xi ↦ xi * sdofFreeResponse m₀ u₀ v₀ t xi) (fun _ _ ↦ 0)
        (fun _ ↦ u₀) (fun _ ↦ v₀) := by
  refine ⟨isProbabilityMeasure_uniformMeasure hkab,
    satisfiesStochasticIVP_of_contDiff hT (fun _ _ _ ↦ hm₀.ne') ?_⟩
  filter_upwards [ae_mem_Ioc_uniformMeasure] with xi hxi
  have hxi_pos : 0 < xi := hka.trans hxi.1
  set ω := Real.sqrt (xi / m₀) with hω_def
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (div_pos hxi_pos hm₀)
  have hω_sq : ω ^ 2 = xi / m₀ := Real.sq_sqrt (div_pos hxi_pos hm₀).le
  have hcd : ContDiff ℝ 2 (fun t ↦ sdofFreeResponse m₀ u₀ v₀ t xi) := by
    unfold sdofFreeResponse; fun_prop
  have hd_lin : ∀ t : ℝ, HasDerivAt (fun s ↦ ω * s) ω t :=
    fun t ↦ by simpa only [mul_one, id_eq] using (hasDerivAt_id t).const_mul ω
  have hd1 : (deriv fun t ↦ sdofFreeResponse m₀ u₀ v₀ t xi) =
      fun t ↦ -(u₀ * ω) * Real.sin (ω * t) + v₀ * Real.cos (ω * t) := by
    ext t
    have hcos : HasDerivAt (fun s ↦ u₀ * Real.cos (ω * s)) (-(u₀ * ω) * Real.sin (ω * t)) t := by
      convert (hd_lin t).cos.const_mul u₀ using 1; ring
    have hsin : HasDerivAt (fun s ↦ (v₀ / ω) * Real.sin (ω * s)) (v₀ * Real.cos (ω * t)) t := by
      convert (hd_lin t).sin.const_mul (v₀ / ω) using 1; field_simp [hω_pos.ne']
    exact (hcos.add hsin).deriv
  have hd2 : deriv (deriv fun t ↦ sdofFreeResponse m₀ u₀ v₀ t xi) =
      fun t ↦ -(ω ^ 2) * sdofFreeResponse m₀ u₀ v₀ t xi := by
    rw [hd1]; ext t
    have h1 : HasDerivAt (fun s ↦ -(u₀ * ω) * Real.sin (ω * s))
        (-(u₀ * ω ^ 2) * Real.cos (ω * t)) t := by
      convert (hd_lin t).sin.const_mul (-(u₀ * ω)) using 1; ring
    have h2 : HasDerivAt (fun s ↦ v₀ * Real.cos (ω * s)) (-(v₀ * ω) * Real.sin (ω * t)) t := by
      convert (hd_lin t).cos.const_mul v₀ using 1; ring
    have hsum : deriv (fun s ↦ -(u₀ * ω) * Real.sin (ω * s) + v₀ * Real.cos (ω * s)) t =
        -(u₀ * ω ^ 2) * Real.cos (ω * t) + -(v₀ * ω) * Real.sin (ω * t) := (h1.add h2).deriv
    rw [hsum, sdofFreeResponse_def, ← hω_def]; field_simp [hω_pos.ne']; ring
  refine ⟨hcd, by simp [sdofFreeResponse_def], by rw [hd1]; simp, fun t _ ↦ ?_⟩
  rw [hd2, hω_sq]; field_simp [hm₀.ne']; ring

end TensorSpacesAndIVP

end Papers.arxiv_2105_10544
