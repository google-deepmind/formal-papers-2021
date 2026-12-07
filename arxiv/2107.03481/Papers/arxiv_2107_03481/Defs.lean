module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Black, Philipp Schulze, Benjamin
   Unger, "Decomposition of flow data via gradient-based transport optimization",
   arXiv:2107.03481 (v1), https://arxiv.org/abs/2107.03481. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.IntervalEmbedding
public import PaperLib.Analysis.Variational.DirectMethod
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Core Definitions for Gradient-Based Transport Optimization

Core function spaces, Sobolev path representatives, transformation-family assumptions,
cost functionals, admissible sets, penalty assumptions, and directional derivatives from Section 2
and Section 3 of Black–Schulze–Unger (`arXiv:2107.03481v2`).

## Main declarations

- `DataSpace`, `CoeffScalarSpace`, `CoeffSpace`, `PathScalarSpace`, `PathSpace`, `ModeSpace`,
  `CombinedSpace`: canonical `L²` and `H¹` spaces forming `𝒵`.
- `coeffCompL`, `coeffComp`, `coeffOfCompsL`, `coeffOfComps`: component extraction and assembly
  for `L²(0, T; ℝʳ)`.
- `pathRep`: continuous `[0, T]` Sobolev representative evaluated pointwise on `ℝ`.
- `TransformationAssumption`, `TransformedModesInL2`, `TransformationDerivAssumption`,
  `PenaltyFunctionalAssumption`: problem assumptions (`ass:Transformation`,
  `ass:transformedModesInL2`, `ass:TransformationDerivative`, `ass:penaltyFunctional`).
- `LocallyOpNormBounded`, `UniformlyOpNormBounded`: local and global operator-norm bounds on
  transformation families.
- `betaMap`, `costFunctional`, `admissibleSet`, `penalizedCost`, `canonicalPenalty`:
  optimization objective, constraint set, and penalty formulations.
- `dirDerivCoeff`, `dirDerivMode`, `dirDerivPath`: directional derivatives of `J`.

## Source correspondence

- Compiled source `BlaSU21c.tex` (`arXiv:2107.03481v2`): Section 2 (`sec:prelim`), Assumption 1
  (`ass:Transformation`) and Assumption 2 (`ass:transformedModesInL2`), equations
  `eqn:combinedSpace`, `eqn:costFunctional`, `eqn:admissibleSet`, `eqn:betaMapping`; Section 3
  (`sec:mainResults`), Assumption 4 (`ass:penaltyFunctional`), Example 1, Assumption 6
  (`ass:TransformationDerivative`), equations `eqn:abstractPenaltyFunction`,
  `eqn:directionalDerivative`.

## Formalization notes

- `LocallyOpNormBounded` is separated cleanly as an explicit predicate for Theorem 3.1 and
  Corollary 1.
-/

public section

namespace Papers.arxiv_2107_03481

open Filter MeasureTheory Set
open scoped Topology

universe u v

private lemma coeFn_finset_sum_lp {E : Type*} [NormedAddCommGroup E] {μ : Measure ℝ}
    {ι : Type*} (s : Finset ι) (g : ι → Lp E 2 μ) :
    ((∑ i ∈ s, g i : Lp E 2 μ) : ℝ → E) =ᵐ[μ] fun t ↦ ∑ i ∈ s, g i t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero E 2 μ
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (g i) (∑ j ∈ s, g j), ih] with t ht hsum
    have ht' : (↑(g i + ∑ j ∈ s, g j) : ℝ → E) t = g i t + (↑(∑ j ∈ s, g j) : ℝ → E) t :=
      ht
    have hsum' : (↑(∑ j ∈ s, g j) : ℝ → E) t = ∑ j ∈ s, g j t := hsum
    exact ht'.trans (congrArg (g i t + ·) hsum')

private lemma norm_convex_combo_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) {x y : E}
    (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ C) :
    ‖a • x + b • y‖ ≤ C := by
  calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
    _ = |a| * ‖x‖ + |b| * ‖y‖ := by simp [norm_smul]
    _ = a * ‖x‖ + b * ‖y‖ := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * C + b * C := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = C := by rw [← add_mul, hab, one_mul]

section Spaces

/-- The space `L²(0, T; X)` of square-integrable `X`-valued functions on `(0, T)`. -/
abbrev DataSpace (X : Type u) [NormedAddCommGroup X] (T : ℝ) : Type u :=
  Lp X 2 (volume.restrict (Ioo 0 T))

/-- The scalar space `L²(0, T)` on `(0, T)`. -/
abbrev CoeffScalarSpace (T : ℝ) : Type :=
  Lp ℝ 2 (volume.restrict (Ioo 0 T))

/-- The coefficient space `L²(0, T; ℝʳ)` on `(0, T)`. -/
abbrev CoeffSpace (r : ℕ) (T : ℝ) : Type :=
  Lp (EuclideanSpace ℝ (Fin r)) 2 (volume.restrict (Ioo 0 T))

/-- The scalar Sobolev space `H¹(0, T)` on `(0, T)`. -/
abbrev PathScalarSpace (T : ℝ) : Type :=
  TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2

/-- The path space `H¹(0, T; ℝʳ)` equipped with the `ℓ²` product norm across `r` paths. -/
abbrev PathSpace (r : ℕ) (T : ℝ) : Type :=
  PiLp 2 (fun _ : Fin r ↦ TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2)

/-- The `r`-fold product `Yʳ` of mode spaces equipped with the `ℓ²` product norm. -/
abbrev ModeSpace (Y : Type v) (r : ℕ) : Type v :=
  PiLp 2 (fun _ : Fin r ↦ Y)

/-- The combined optimization space `𝒵 = L²(0, T; ℝʳ) × H¹(0, T; ℝʳ) × Yʳ`. -/
abbrev CombinedSpace (Y : Type v) (r : ℕ) (T : ℝ) : Type v :=
  CoeffSpace r T × PathSpace r T × ModeSpace Y r

/-- Continuous linear projection extracting the `i`-th coefficient component `α_i ∈ L²(0, T)`
from `α ∈ L²(0, T; ℝʳ)`. -/
noncomputable def coeffCompL (r : ℕ) (T : ℝ) (i : Fin r) :
    CoeffSpace r T →L[ℝ] CoeffScalarSpace T :=
  (EuclideanSpace.proj i).compLpL 2 (volume.restrict (Ioo 0 T))

/-- Unfolded definition of `coeffCompL`. -/
theorem coeffCompL_def (r : ℕ) (T : ℝ) (i : Fin r) :
    coeffCompL r T i = (EuclideanSpace.proj i).compLpL 2 (volume.restrict (Ioo 0 T)) := by
  rfl

/-- The `i`-th coefficient component `α_i ∈ L²(0, T)` of `α ∈ L²(0, T; ℝʳ)`. -/
noncomputable def coeffComp {r : ℕ} {T : ℝ} (α : CoeffSpace r T) (i : Fin r) :
    CoeffScalarSpace T :=
  coeffCompL r T i α

/-- Unfolded definition of `coeffComp`. -/
theorem coeffComp_def {r : ℕ} {T : ℝ} (α : CoeffSpace r T) (i : Fin r) :
    coeffComp α i = coeffCompL r T i α := by
  rfl

@[simp]
theorem coeffCompL_apply (r : ℕ) (T : ℝ) (i : Fin r) (α : CoeffSpace r T) :
    coeffCompL r T i α = coeffComp α i := by
  rfl

@[simp]
theorem coeffComp_zero (r : ℕ) (T : ℝ) (i : Fin r) :
    coeffComp (0 : CoeffSpace r T) i = 0 :=
  map_zero _

@[simp]
theorem coeffComp_add {r : ℕ} {T : ℝ} (α β : CoeffSpace r T) (i : Fin r) :
    coeffComp (α + β) i = coeffComp α i + coeffComp β i :=
  map_add _ α β

@[simp]
theorem coeffComp_sub {r : ℕ} {T : ℝ} (α β : CoeffSpace r T) (i : Fin r) :
    coeffComp (α - β) i = coeffComp α i - coeffComp β i :=
  map_sub _ α β

@[simp]
theorem coeffComp_neg {r : ℕ} {T : ℝ} (α : CoeffSpace r T) (i : Fin r) :
    coeffComp (-α) i = -coeffComp α i :=
  map_neg _ α

@[simp]
theorem coeffComp_smul {r : ℕ} {T : ℝ} (c : ℝ) (α : CoeffSpace r T) (i : Fin r) :
    coeffComp (c • α) i = c • coeffComp α i :=
  map_smul _ c α

/-- Pointwise a.e. formula for `coeffComp α i` on `(0, T)`. -/
theorem coeffComp_apply_ae {r : ℕ} {T : ℝ} (α : CoeffSpace r T) (i : Fin r) :
    (coeffComp α i : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ α t i := by
  have h := (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin r))).coeFn_compLpL
    (p := 2) (μ := volume.restrict (Ioo 0 T)) α
  filter_upwards [h] with t ht
  simpa [coeffComp_def, coeffCompL_def] using ht

/-- Assemble a vector-valued `L²(0, T; ℝʳ)` element from `r` scalar `L²(0, T)` components. -/
noncomputable def coeffOfCompsL (r : ℕ) (T : ℝ) :
    (Fin r → CoeffScalarSpace T) →L[ℝ] CoeffSpace r T :=
  ∑ i : Fin r,
    ((ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL 2
      (volume.restrict (Ioo 0 T))).comp (ContinuousLinearMap.proj i)

/-- Unfolded definition of `coeffOfCompsL`. -/
theorem coeffOfCompsL_def (r : ℕ) (T : ℝ) :
    coeffOfCompsL r T =
      ∑ i : Fin r,
        ((ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL 2
          (volume.restrict (Ioo 0 T))).comp (ContinuousLinearMap.proj i) := by
  rfl

/-- Assemble an `L²(0, T; ℝʳ)` element from a tuple of scalar components. -/
noncomputable def coeffOfComps {r : ℕ} {T : ℝ} (a : Fin r → CoeffScalarSpace T) :
    CoeffSpace r T :=
  coeffOfCompsL r T a

/-- Unfolded definition of `coeffOfComps`. -/
theorem coeffOfComps_def {r : ℕ} {T : ℝ} (a : Fin r → CoeffScalarSpace T) :
    coeffOfComps a = coeffOfCompsL r T a := by
  rfl

@[simp]
theorem coeffOfCompsL_apply {r : ℕ} {T : ℝ} (a : Fin r → CoeffScalarSpace T) :
    coeffOfCompsL r T a = coeffOfComps a := by
  rfl

/-- Pointwise a.e. evaluation of `coeffOfComps a` on `(0, T)`. -/
theorem coeffOfComps_apply_ae {r : ℕ} {T : ℝ} (a : Fin r → CoeffScalarSpace T) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      coeffOfComps a t = (WithLp.equiv 2 (Fin r → ℝ)).symm fun i ↦ a i t := by
  have hsum :
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        coeffOfComps a t =
          ∑ i : Fin r, a i t • (EuclideanSpace.single i (1 : ℝ)) := by
    let g : Fin r → CoeffSpace r T := fun i ↦
      ((ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL 2
        (volume.restrict (Ioo 0 T))) (a i)
    have hcoe_sum := coeFn_finset_sum_lp Finset.univ g
    have hterm :
        ∀ i : Fin r,
          (g i : ℝ → EuclideanSpace ℝ (Fin r)) =ᵐ[volume.restrict (Ioo 0 T)]
            fun t ↦ a i t • (EuclideanSpace.single i (1 : ℝ)) := by
      intro i
      simpa [g] using
        (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))).coeFn_compLpL
          (p := 2) (μ := volume.restrict (Ioo 0 T)) (a i)
    have hterm' : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        ∀ i : Fin r, g i t = a i t • (EuclideanSpace.single i (1 : ℝ)) :=
      ae_all_iff.mpr hterm
    filter_upwards [hcoe_sum, hterm'] with t ht_sum ht_term
    have hcoe : coeffOfComps a = ∑ i : Fin r, g i := by
      simp [coeffOfComps_def, coeffOfCompsL_def, g]
    rw [hcoe, ht_sum]
    exact Finset.sum_congr rfl fun i _ ↦ ht_term i
  filter_upwards [hsum] with t ht
  rw [ht]
  ext j
  simp [EuclideanSpace.single, Pi.single_apply]

@[simp]
theorem coeffComp_coeffOfComps {r : ℕ} {T : ℝ} (a : Fin r → CoeffScalarSpace T) (i : Fin r) :
    coeffComp (coeffOfComps a) i = a i := by
  refine Lp.ext ?_
  filter_upwards [coeffComp_apply_ae (coeffOfComps a) i, coeffOfComps_apply_ae a] with t h1 h2
  rw [h1, h2]
  simp

@[simp]
theorem coeffOfComps_coeffComp {r : ℕ} {T : ℝ} (α : CoeffSpace r T) :
    coeffOfComps (coeffComp α) = α := by
  refine Lp.ext ?_
  have hcomp :
      ∀ i : Fin r, ∀ᵐ t ∂volume.restrict (Ioo 0 T), coeffComp α i t = (α t).ofLp i :=
    fun i ↦ coeffComp_apply_ae α i
  have hcomp' : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ i : Fin r, coeffComp α i t = (α t).ofLp i :=
    ae_all_iff.mpr hcomp
  filter_upwards [coeffOfComps_apply_ae (coeffComp α), hcomp'] with t ht hci
  rw [ht]
  ext j
  simp [hci j]

/-- Squared norm decomposition `‖α‖² = ∑ i, ‖α_i‖²` on `L²(0, T; ℝʳ)`. -/
theorem norm_sq_coeffSpace {r : ℕ} {T : ℝ} (α : CoeffSpace r T) :
    ‖α‖ ^ 2 = ∑ i : Fin r, ‖coeffComp α i‖ ^ 2 := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hα_sq : ‖α‖ ^ 2 = ∫ t, ‖α t‖ ^ 2 ∂μ := by
    have hinner : @inner ℝ (CoeffSpace r T) _ α α = ‖α‖ ^ 2 := real_inner_self_eq_norm_sq α
    rw [← hinner, MeasureTheory.L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    exact real_inner_self_eq_norm_sq (α t)
  have hi_sq : ∀ i : Fin r, ‖coeffComp α i‖ ^ 2 = ∫ t, (α t i) ^ 2 ∂μ := by
    intro i
    have hinner : @inner ℝ (CoeffScalarSpace T) _ (coeffComp α i) (coeffComp α i) =
        ‖coeffComp α i‖ ^ 2 := real_inner_self_eq_norm_sq (coeffComp α i)
    rw [← hinner, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeffComp_apply_ae α i] with t ht
    rw [ht, RCLike.inner_apply, conj_trivial, sq]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin r)), Integrable (fun t ↦ (α t i) ^ 2) μ := by
    intro i _
    have hm : MemLp (fun t ↦ (α t).ofLp i) 2 μ :=
      (Lp.memLp (coeffComp α i)).ae_eq (coeffComp_apply_ae α i)
    exact hm.integrable_sq
  rw [hα_sq]
  simp_rw [hi_sq]
  rw [← MeasureTheory.integral_finsetSum Finset.univ hint]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  exact EuclideanSpace.real_norm_sq_eq (α t)

/-- Component norm bound `‖α_i‖ ≤ ‖α‖` on `L²(0, T; ℝʳ)`. -/
theorem norm_coeffComp_le {r : ℕ} {T : ℝ} (α : CoeffSpace r T) (i : Fin r) :
    ‖coeffComp α i‖ ≤ ‖α‖ := by
  have hsq : ‖coeffComp α i‖ ^ 2 ≤ ‖α‖ ^ 2 := by
    rw [norm_sq_coeffSpace]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖coeffComp α j‖) (Finset.mem_univ i)
  exact le_of_sq_le_sq hsq (norm_nonneg α)

/-- Squared norm decomposition `‖p‖² = ∑ i, ‖p_i‖²` on `H¹(0, T; ℝʳ)`. -/
theorem norm_sq_pathSpace {r : ℕ} {T : ℝ} (p : PathSpace r T) :
    ‖p‖ ^ 2 = ∑ i : Fin r, ‖p i‖ ^ 2 := by
  rw [PiLp.norm_eq_of_L2]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Squared norm decomposition `‖φ‖² = ∑ i, ‖φ_i‖²` on `Yʳ`. -/
theorem norm_sq_modeSpace {Y : Type v} [NormedAddCommGroup Y] {r : ℕ} (φ : ModeSpace Y r) :
    ‖φ‖ ^ 2 = ∑ i : Fin r, ‖φ i‖ ^ 2 := by
  rw [PiLp.norm_eq_of_L2]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Component norm bound `‖p_i‖ ≤ ‖p‖` on `H¹(0, T; ℝʳ)`. -/
theorem norm_path_apply_le {r : ℕ} {T : ℝ} (p : PathSpace r T) (i : Fin r) :
    ‖p i‖ ≤ ‖p‖ :=
  PiLp.norm_apply_le p i

/-- Component norm bound `‖φ_i‖ ≤ ‖φ‖` on `Yʳ`. -/
theorem norm_mode_apply_le {Y : Type v} [NormedAddCommGroup Y] {r : ℕ}
    (φ : ModeSpace Y r) (i : Fin r) :
    ‖φ i‖ ≤ ‖φ‖ :=
  PiLp.norm_apply_le φ i

end Spaces

section PathRepresentative

/-- Canonical continuous representative of a scalar path `p ∈ H¹(0, T)` extended constantly
outside `[0, T]` via `Set.projIcc`. -/
noncomputable def pathRep {T : ℝ} (hT : 0 < T) (p : PathScalarSpace T) (t : ℝ) : ℝ :=
  TauCeti.W1p.intervalRepresentativeL hT p (Set.projIcc 0 T hT.le t)

/-- Unfolded definition of `pathRep`. -/
theorem pathRep_def {T : ℝ} (hT : 0 < T) (p : PathScalarSpace T) (t : ℝ) :
    pathRep hT p t = TauCeti.W1p.intervalRepresentativeL hT p (Set.projIcc 0 T hT.le t) := by
  rfl

@[simp]
theorem pathRep_zero {T : ℝ} (hT : 0 < T) (t : ℝ) :
    pathRep hT (0 : PathScalarSpace T) t = 0 := by
  simp [pathRep_def]

@[simp]
theorem pathRep_add {T : ℝ} (hT : 0 < T) (p q : PathScalarSpace T) (t : ℝ) :
    pathRep hT (p + q) t = pathRep hT p t + pathRep hT q t := by
  simp [pathRep_def]

@[simp]
theorem pathRep_sub {T : ℝ} (hT : 0 < T) (p q : PathScalarSpace T) (t : ℝ) :
    pathRep hT (p - q) t = pathRep hT p t - pathRep hT q t := by
  simp [pathRep_def]

@[simp]
theorem pathRep_neg {T : ℝ} (hT : 0 < T) (p : PathScalarSpace T) (t : ℝ) :
    pathRep hT (-p) t = -pathRep hT p t := by
  simp [pathRep_def]

@[simp]
theorem pathRep_smul {T : ℝ} (hT : 0 < T) (c : ℝ) (p : PathScalarSpace T) (t : ℝ) :
    pathRep hT (c • p) t = c * pathRep hT p t := by
  simp [pathRep_def, smul_eq_mul]

/-- The continuous path representative `pathRep hT p : ℝ → ℝ` is continuous on `ℝ`. -/
theorem continuous_pathRep {T : ℝ} (hT : 0 < T) (p : PathScalarSpace T) :
    Continuous (pathRep hT p) := by
  have heq : pathRep hT p =
      fun t ↦ TauCeti.W1p.intervalRepresentativeL hT p (Set.projIcc 0 T hT.le t) :=
    funext (pathRep_def hT p)
  rw [heq]
  exact (TauCeti.W1p.intervalRepresentativeL hT p).continuous.comp continuous_projIcc

/-- On `(0, T)`, `TauCeti.W1p.value p` agrees almost everywhere with `pathRep hT p`. -/
theorem value_ae_eq_pathRep {T : ℝ} (hT : 0 < T) (p : PathScalarSpace T) :
    TauCeti.W1p.value p =ᵐ[volume.restrict (Ioo 0 T)] pathRep hT p := by
  have heq : pathRep hT p =
      fun t ↦ TauCeti.W1p.intervalRepresentativeL hT p (Set.projIcc 0 T hT.le t) :=
    funext (pathRep_def hT p)
  rw [heq]
  exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL hT p

/-- One-dimensional Sobolev embedding `‖p‖_{L^∞} ≤ C_T ‖p‖_{H¹}` for `pathRep hT p`. -/
theorem abs_pathRep_le {T : ℝ} (hT : 0 < T) (p : PathScalarSpace T) (t : ℝ) :
    |pathRep hT p t| ≤ TauCeti.sobolevIntervalConst T * ‖p‖ := by
  rw [pathRep_def]
  simpa [sub_zero] using
    TauCeti.W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hT p (Set.projIcc 0 T hT.le t)

/-- Evaluation of `pathRep hT p` on `[0, T]` agrees with `intervalRepresentativeL`. -/
theorem pathRep_eq_intervalRepresentativeL {T : ℝ} (hT : 0 < T) (p : PathScalarSpace T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    pathRep hT p t = TauCeti.W1p.intervalRepresentativeL hT p ⟨t, ht⟩ := by
  rw [pathRep_def]
  simp [Set.projIcc_of_mem hT.le ht]

end PathRepresentative

section Assumptions

/-- Invariance of the embedded mode subspace `ι(Y)` and strong path-parameter continuity
`q ↦ T_i(q) (ι φ)` for a transformation operator family `T_i`. -/
structure TransformationAssumption {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} (ι : Y →L[ℝ] X) (T_op : Fin r → ℝ → (X →L[ℝ] X)) : Prop where
  /-- Each operator `T_i(q)` leaves the embedded mode subspace `ι(Y)` invariant. -/
  invariant : ∀ (i : Fin r) (q : ℝ) (φ : Y), T_op i q (ι φ) ∈ Set.range ι
  /-- For each mode `φ ∈ Y`, `q ↦ T_op i q (ι φ)` is continuous `ℝ → X`. -/
  continuous_apply : ∀ (i : Fin r) (φ : Y), Continuous (fun q ↦ T_op i q (ι φ))

/-- Square-integrability in `L²(0, T; X)` of `t ↦ α_i(t) • T_i(p_i(t)) (ι φ_i)` for all
`α_i ∈ L²(0, T)`, `p_i ∈ H¹(0, T)`, and `φ_i ∈ Y`. -/
structure TransformedModesInL2 {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X)) : Prop where
  /-- Square-integrability of `t ↦ α_i(t) • T_i(p_i(t)) (ι φ_i)` on `(0, T)`. -/
  memLp : ∀ (i : Fin r) (a : CoeffScalarSpace T) (p : PathScalarSpace T) (φ : Y),
    MemLp (fun t ↦ a t • T_op i (pathRep hT p t) (ι φ)) 2 (volume.restrict (Ioo 0 T))

/-- Path derivative `(∂ / ∂q)(T_i(q)(ι φ))` in `X`. -/
noncomputable def pathDerivOp {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} (T_op : Fin r → ℝ → (X →L[ℝ] X)) (ι : Y →L[ℝ] X)
    (i : Fin r) (φ : Y) (q : ℝ) : X :=
  deriv (fun s ↦ T_op i s (ι φ)) q

/-- Unfolded definition of `pathDerivOp`. -/
theorem pathDerivOp_def {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} (T_op : Fin r → ℝ → (X →L[ℝ] X)) (ι : Y →L[ℝ] X)
    (i : Fin r) (φ : Y) (q : ℝ) :
    pathDerivOp T_op ι i φ q = deriv (fun s ↦ T_op i s (ι φ)) q := by
  rfl

/-- Continuous differentiability (`C¹`) of `q ↦ T_i(q) (ι φ)` together with square-integrability
in `L²(0, T; X)` of `t ↦ α_i(t) • (∂_q T_i(p_i(t)) (ι φ))`. -/
structure TransformationDerivAssumption {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X)) : Prop where
  /-- `q ↦ T_i(q) (ι φ)` is continuously differentiable (`C¹`) from `ℝ` to `X`. -/
  contDiff : ∀ (i : Fin r) (φ : Y), ContDiff ℝ 1 (fun q ↦ T_op i q (ι φ))
  /-- Square-integrability of `t ↦ α_i(t) • ∂_q(T_i(p_i(t))(ι φ))` on `(0, T)`. -/
  deriv_memLp : ∀ (i : Fin r) (a : CoeffScalarSpace T) (p : PathScalarSpace T) (φ : Y),
    MemLp (fun t ↦ a t • pathDerivOp T_op ι i φ (pathRep hT p t)) 2
      (volume.restrict (Ioo 0 T))

/-- Linearity of `pathDerivOp` in addition of modes under `TransformationDerivAssumption`. -/
theorem pathDerivOp_add {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} {hT : 0 < T} {ι : Y →L[ℝ] X}
    {T_op : Fin r → ℝ → (X →L[ℝ] X)}
    (hD : TransformationDerivAssumption hT ι T_op)
    (i : Fin r) (φ₁ φ₂ : Y) (q : ℝ) :
    pathDerivOp T_op ι i (φ₁ + φ₂) q =
      pathDerivOp T_op ι i φ₁ q + pathDerivOp T_op ι i φ₂ q := by
  have hd1 : DifferentiableAt ℝ (fun s ↦ T_op i s (ι φ₁)) q :=
    ((hD.contDiff i φ₁).differentiable one_ne_zero).differentiableAt
  have hd2 : DifferentiableAt ℝ (fun s ↦ T_op i s (ι φ₂)) q :=
    ((hD.contDiff i φ₂).differentiable one_ne_zero).differentiableAt
  have heq : (fun s ↦ T_op i s (ι (φ₁ + φ₂))) =
      (fun s ↦ T_op i s (ι φ₁)) + (fun s ↦ T_op i s (ι φ₂)) := by
    ext s
    simp only [Pi.add_apply, map_add]
  rw [pathDerivOp_def, heq, deriv_add hd1 hd2, pathDerivOp_def, pathDerivOp_def]

/-- Linearity of `pathDerivOp` in scalar multiplication of modes under
`TransformationDerivAssumption`. -/
theorem pathDerivOp_smul {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} {hT : 0 < T} {ι : Y →L[ℝ] X}
    {T_op : Fin r → ℝ → (X →L[ℝ] X)}
    (hD : TransformationDerivAssumption hT ι T_op)
    (i : Fin r) (c : ℝ) (φ : Y) (q : ℝ) :
    pathDerivOp T_op ι i (c • φ) q = c • pathDerivOp T_op ι i φ q := by
  have hd : DifferentiableAt ℝ (fun s ↦ T_op i s (ι φ)) q :=
    ((hD.contDiff i φ).differentiable one_ne_zero).differentiableAt
  have heq : (fun s ↦ T_op i s (ι (c • φ))) =
      c • (fun s ↦ T_op i s (ι φ)) := by
    ext s
    simp only [Pi.smul_apply, map_smul]
  rw [pathDerivOp_def, heq, deriv_const_smul c hd, pathDerivOp_def]

/-- Linearity of `pathDerivOp` over finite sums under `TransformationDerivAssumption`. -/
theorem pathDerivOp_sum {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} {hT : 0 < T} {ι : Y →L[ℝ] X}
    {T_op : Fin r → ℝ → (X →L[ℝ] X)}
    (hD : TransformationDerivAssumption hT ι T_op)
    {κ : Type*} (s : Finset κ) (i : Fin r) (φ : κ → Y) (q : ℝ) :
    pathDerivOp T_op ι i (∑ k ∈ s, φ k) q = ∑ k ∈ s, pathDerivOp T_op ι i (φ k) q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [pathDerivOp_def]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, pathDerivOp_add hD, ih, Finset.sum_insert ha]

/-- Local uniform operator-norm boundedness of `T_i(q)` on compact parameter intervals `[-R, R]`. -/
def LocallyOpNormBounded {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {r : ℕ} (T_op : Fin r → ℝ → (X →L[ℝ] X)) : Prop :=
  ∀ (i : Fin r) (R : ℝ), ∃ M : ℝ, ∀ q ∈ Icc (-R) R, ‖T_op i q‖ ≤ M

/-- Global uniform operator-norm boundedness `sup_q ‖T_i(q)‖ ≤ M_i` across all `q : ℝ`. -/
def UniformlyOpNormBounded {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {r : ℕ} (T_op : Fin r → ℝ → (X →L[ℝ] X)) : Prop :=
  ∀ i : Fin r, ∃ M : ℝ, ∀ q : ℝ, ‖T_op i q‖ ≤ M

/-- Global uniform operator-norm boundedness implies local uniform operator-norm boundedness. -/
theorem UniformlyOpNormBounded.locallyOpNormBounded {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {r : ℕ} {T_op : Fin r → ℝ → (X →L[ℝ] X)}
    (hU : UniformlyOpNormBounded T_op) :
    LocallyOpNormBounded T_op := by
  intro i _
  obtain ⟨M, hM⟩ := hU i
  exact ⟨M, fun q _ ↦ hM q⟩

end Assumptions

section Objectives

/-- Single summand `α_i T_i(p_i) (ι φ_i)` in `L²(0, T; X)`. -/
noncomputable def betaTerm {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (i : Fin r) (a : CoeffScalarSpace T) (p : PathScalarSpace T) (φ : Y) :
    DataSpace X T :=
  (hL2.memLp i a p φ).toLp (fun t ↦ a t • T_op i (pathRep hT p t) (ι φ))

/-- Unfolded definition of `betaTerm`. -/
theorem betaTerm_def {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (i : Fin r) (a : CoeffScalarSpace T) (p : PathScalarSpace T) (φ : Y) :
    betaTerm hT ι T_op hL2 i a p φ =
      (hL2.memLp i a p φ).toLp (fun t ↦ a t • T_op i (pathRep hT p t) (ι φ)) := by
  rfl

/-- Almost-everywhere evaluation of `betaTerm`. -/
theorem betaTerm_apply_ae {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (i : Fin r) (a : CoeffScalarSpace T) (p : PathScalarSpace T) (φ : Y) :
    (betaTerm hT ι T_op hL2 i a p φ : ℝ → X) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ a t • T_op i (pathRep hT p t) (ι φ) := by
  rw [betaTerm_def]
  exact (hL2.memLp i a p φ).coeFn_toLp

/-- Embedding data `z ∈ L²(0, T; Y)` into `L²(0, T; X)` via `ι`. -/
noncomputable def embedData {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (ι : Y →L[ℝ] X) (T : ℝ) (z : DataSpace Y T) :
    DataSpace X T :=
  ι.compLpL 2 (volume.restrict (Ioo 0 T)) z

/-- Unfolded definition of `embedData`. -/
theorem embedData_def {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (ι : Y →L[ℝ] X) (T : ℝ) (z : DataSpace Y T) :
    embedData ι T z = ι.compLpL 2 (volume.restrict (Ioo 0 T)) z := by
  rfl

/-- Almost-everywhere evaluation of `embedData`. -/
theorem embedData_apply_ae {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (ι : Y →L[ℝ] X) (T : ℝ) (z : DataSpace Y T) :
    (embedData ι T z : ℝ → X) =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ ι (z t) := by
  rw [embedData_def]
  exact ι.coeFn_compLpL z

/-- The reconstruction map `β : 𝒵 → L²(0, T; X)` mapping `(α, p, φ) ↦ ∑ i, α_i T_i(p_i) φ_i`. -/
noncomputable def betaMap {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (w : CombinedSpace Y r T) :
    DataSpace X T :=
  ∑ i : Fin r, betaTerm hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i)

/-- Unfolded definition of `betaMap`. -/
theorem betaMap_def {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (w : CombinedSpace Y r T) :
    betaMap hT ι T_op hL2 w =
      ∑ i : Fin r, betaTerm hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i) := by
  rfl

/-- Almost-everywhere evaluation of `betaMap`. -/
theorem betaMap_apply_ae {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (w : CombinedSpace Y r T) :
    (betaMap hT ι T_op hL2 w : ℝ → X) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ ∑ i : Fin r, coeffComp w.1 i t • T_op i (pathRep hT (w.2.1 i) t) (ι (w.2.2 i)) := by
  let g : Fin r → DataSpace X T :=
    fun i ↦ betaTerm hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i)
  have hsum := coeFn_finset_sum_lp Finset.univ g
  have hterm : ∀ i : Fin r, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      g i t = coeffComp w.1 i t • T_op i (pathRep hT (w.2.1 i) t) (ι (w.2.2 i)) :=
    fun i ↦ betaTerm_apply_ae hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i)
  have hterm' : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ i : Fin r, g i t = coeffComp w.1 i t • T_op i (pathRep hT (w.2.1 i) t) (ι (w.2.2 i)) :=
    ae_all_iff.mpr hterm
  filter_upwards [hsum, hterm'] with t htsum htterm
  rw [betaMap_def]
  have htsum' : ((∑ i : Fin r, g i : DataSpace X T) : ℝ → X) t = ∑ i : Fin r, g i t := htsum
  rw [htsum']
  exact Finset.sum_congr rfl fun i _ ↦ htterm i

/-- The cost functional `J(α, p, φ) = ½ ‖z - β(α, p, φ)‖²_{L²(0, T; X)}`. -/
noncomputable def costFunctional {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (z : DataSpace X T) (w : CombinedSpace Y r T) : ℝ :=
  (1 / 2 : ℝ) * ‖z - betaMap hT ι T_op hL2 w‖ ^ 2

/-- Unfolded definition of `costFunctional`. -/
theorem costFunctional_def {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (z : DataSpace X T) (w : CombinedSpace Y r T) :
    costFunctional hT ι T_op hL2 z w =
      (1 / 2 : ℝ) * ‖z - betaMap hT ι T_op hL2 w‖ ^ 2 := by
  rfl

/-- Nonnegativity of the cost functional `J`. -/
theorem costFunctional_nonneg {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (z : DataSpace X T) (w : CombinedSpace Y r T) :
    0 ≤ costFunctional hT ι T_op hL2 z w := by
  rw [costFunctional_def]
  exact mul_nonneg (by positivity) (sq_nonneg _)

/-- The admissible set `𝒜_C` of norm-bounded coefficients, paths, and modes. -/
def admissibleSet (Y : Type v) [NormedAddCommGroup Y] (r : ℕ) (T C : ℝ) :
    Set (CombinedSpace Y r T) :=
  {w | ∀ i : Fin r, ‖w.2.2 i‖ ≤ C ∧ ‖coeffComp w.1 i‖ ≤ C ∧ ‖w.2.1 i‖ ≤ C}

/-- Membership characterization for `admissibleSet`. -/
@[simp]
theorem mem_admissibleSet_iff {Y : Type v} [NormedAddCommGroup Y] {r : ℕ} {T C : ℝ}
    {w : CombinedSpace Y r T} :
    w ∈ admissibleSet Y r T C ↔
      ∀ i : Fin r, ‖w.2.2 i‖ ≤ C ∧ ‖coeffComp w.1 i‖ ≤ C ∧ ‖w.2.1 i‖ ≤ C := by
  rfl

/-- Zero belongs to `admissibleSet Y r T C` whenever `0 ≤ C`. -/
theorem zero_mem_admissibleSet {Y : Type v} [NormedAddCommGroup Y] {r : ℕ} {T C : ℝ}
    (hC : 0 ≤ C) :
    (0 : CombinedSpace Y r T) ∈ admissibleSet Y r T C := by
  intro i
  simp [hC]

/-- Convexity of `admissibleSet Y r T C`. -/
theorem convex_admissibleSet (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (r : ℕ) (T C : ℝ) :
    Convex ℝ (admissibleSet Y r T C) := by
  intro u hu v hv a b ha hb hab i
  rcases hu i with ⟨hu_m, hu_c, hu_p⟩
  rcases hv i with ⟨hv_m, hv_c, hv_p⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa using norm_convex_combo_le ha hb hab hu_m hv_m
  · simpa using norm_convex_combo_le ha hb hab hu_c hv_c
  · simpa using norm_convex_combo_le ha hb hab hu_p hv_p

/-- Closedness of `admissibleSet Y r T C`. -/
theorem isClosed_admissibleSet (Y : Type v) [NormedAddCommGroup Y]
    (r : ℕ) (T C : ℝ) :
    IsClosed (admissibleSet Y r T C) := by
  have heq : admissibleSet Y r T C = ⋂ i : Fin r,
      ({w : CombinedSpace Y r T | ‖w.2.2 i‖ ≤ C} ∩
        ({w : CombinedSpace Y r T | ‖coeffComp w.1 i‖ ≤ C} ∩
          {w : CombinedSpace Y r T | ‖w.2.1 i‖ ≤ C})) := by
    ext w
    simp [mem_admissibleSet_iff]
  rw [heq]
  refine isClosed_iInter fun i ↦ IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · exact isClosed_le
      ((PiLp.continuous_apply 2 (fun _ : Fin r ↦ Y) i).comp
        (continuous_snd.comp continuous_snd)).norm continuous_const
  · exact isClosed_le
      ((coeffCompL r T i).continuous.comp continuous_fst).norm continuous_const
  · exact isClosed_le
      ((PiLp.continuous_apply 2 (fun _ : Fin r ↦ PathScalarSpace T) i).comp
        (continuous_fst.comp continuous_snd)).norm continuous_const

/-- Squared-norm bound `‖α‖² + ‖p‖² + ‖φ‖² ≤ 3 r C²` on `admissibleSet`. -/
theorem norm_sq_sum_le_of_mem_admissibleSet {Y : Type v} [NormedAddCommGroup Y]
    {r : ℕ} {T C : ℝ} (hC : 0 ≤ C) {w : CombinedSpace Y r T}
    (hw : w ∈ admissibleSet Y r T C) :
    ‖w.1‖ ^ 2 + ‖w.2.1‖ ^ 2 + ‖w.2.2‖ ^ 2 ≤ 3 * (r : ℝ) * C ^ 2 := by
  rw [mem_admissibleSet_iff] at hw
  have hα : ‖w.1‖ ^ 2 ≤ (r : ℝ) * C ^ 2 := by
    rw [norm_sq_coeffSpace]
    calc ∑ i : Fin r, ‖coeffComp w.1 i‖ ^ 2
        ≤ ∑ _ : Fin r, C ^ 2 := Finset.sum_le_sum fun i _ ↦
          sq_le_sq' (by linarith [norm_nonneg (coeffComp w.1 i), hC]) (hw i).2.1
      _ = (r : ℝ) * C ^ 2 := by simp
  have hp : ‖w.2.1‖ ^ 2 ≤ (r : ℝ) * C ^ 2 := by
    rw [norm_sq_pathSpace]
    calc ∑ i : Fin r, ‖w.2.1 i‖ ^ 2
        ≤ ∑ _ : Fin r, C ^ 2 := Finset.sum_le_sum fun i _ ↦
          sq_le_sq' (by linarith [norm_nonneg (w.2.1 i), hC]) (hw i).2.2
      _ = (r : ℝ) * C ^ 2 := by simp
  have hφ : ‖w.2.2‖ ^ 2 ≤ (r : ℝ) * C ^ 2 := by
    rw [norm_sq_modeSpace]
    calc ∑ i : Fin r, ‖w.2.2 i‖ ^ 2
        ≤ ∑ _ : Fin r, C ^ 2 := Finset.sum_le_sum fun i _ ↦
          sq_le_sq' (by linarith [norm_nonneg (w.2.2 i), hC]) (hw i).1
      _ = (r : ℝ) * C ^ 2 := by simp
  linarith

/-- Norm boundedness of `admissibleSet Y r T C`. -/
theorem isBounded_admissibleSet (Y : Type v) [NormedAddCommGroup Y]
    (r : ℕ) (T C : ℝ) :
    Bornology.IsBounded (admissibleSet Y r T C) := by
  by_cases hC : 0 ≤ C
  · refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (3 * (r : ℝ) * C ^ 2), fun w hw ↦ ?_⟩
    have hsum := norm_sq_sum_le_of_mem_admissibleSet hC hw
    have hle : ∀ {a : ℝ}, 0 ≤ a → a ^ 2 ≤ 3 * (r : ℝ) * C ^ 2 →
        a ≤ Real.sqrt (3 * (r : ℝ) * C ^ 2) := fun {a} ha hsq ↦ by
      calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha).symm
        _ ≤ Real.sqrt (3 * (r : ℝ) * C ^ 2) := Real.sqrt_le_sqrt hsq
    have h1 : ‖w.1‖ ≤ Real.sqrt (3 * (r : ℝ) * C ^ 2) :=
      hle (norm_nonneg _) (by linarith [sq_nonneg ‖w.2.1‖, sq_nonneg ‖w.2.2‖])
    have h2 : ‖w.2.1‖ ≤ Real.sqrt (3 * (r : ℝ) * C ^ 2) :=
      hle (norm_nonneg _) (by linarith [sq_nonneg ‖w.1‖, sq_nonneg ‖w.2.2‖])
    have h3 : ‖w.2.2‖ ≤ Real.sqrt (3 * (r : ℝ) * C ^ 2) :=
      hle (norm_nonneg _) (by linarith [sq_nonneg ‖w.1‖, sq_nonneg ‖w.2.1‖])
    exact max_le h1 (max_le h2 h3)
  · refine isBounded_iff_forall_norm_le.mpr ⟨0, fun w hw ↦ ?_⟩
    rw [mem_admissibleSet_iff] at hw
    rcases eq_or_ne r 0 with rfl | hr
    · have h0 : w = 0 := by
        ext
        · have h1 : ‖w.1‖ ^ 2 = 0 := by simp [norm_sq_coeffSpace]
          have h1' : w.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
          simp [h1']
        · have h2 : ‖w.2.1‖ ^ 2 = 0 := by simp [norm_sq_pathSpace]
          have h2' : w.2.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
          simp [h2']
        · have h3 : ‖w.2.2‖ ^ 2 = 0 := by simp [norm_sq_modeSpace]
          have h3' : w.2.2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h3)
          simp [h3']
      simp [h0]
    · exfalso
      have h0 := (hw ⟨0, Nat.pos_of_ne_zero hr⟩).1
      linarith [norm_nonneg (w.2.2 ⟨0, Nat.pos_of_ne_zero hr⟩)]

/-- Continuity, weak sequential lower semicontinuity, nonnegativity, exact vanishing on `𝒜_C`,
and norm coercivity of a penalty functional `Λ_C`. -/
structure PenaltyFunctionalAssumption (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (r : ℕ) (T C : ℝ) (Λ : CombinedSpace Y r T → ℝ) : Prop where
  /-- Strong continuity of `Λ`. -/
  continuous : Continuous Λ
  /-- Weak sequential lower semicontinuity of `Λ` on `𝒵`. -/
  isWeakSeqLsc : TauCeti.IsWeakSeqLowerSemicontinuous (fun w : CombinedSpace Y r T ↦ (Λ w : EReal))
  /-- Nonnegativity of `Λ`. -/
  nonneg : ∀ w : CombinedSpace Y r T, 0 ≤ Λ w
  /-- `Λ w = 0` if and only if `w ∈ 𝒜_C`. -/
  eq_zero_iff : ∀ w : CombinedSpace Y r T, Λ w = 0 ↔ w ∈ admissibleSet Y r T C
  /-- Norm coercivity: `‖w_k‖ → ∞` implies `Λ(w_k) → ∞`. -/
  coercive : ∀ u : ℕ → CombinedSpace Y r T,
    Filter.Tendsto (fun k ↦ ‖u k‖) Filter.atTop Filter.atTop →
      Filter.Tendsto (fun k ↦ Λ (u k)) Filter.atTop Filter.atTop

/-- The penalized objective `J̃_C(α, p, φ, λ) = J(α, p, φ) + λ Λ_C(α, p, φ)`. -/
noncomputable def penalizedCost {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (z : DataSpace X T) (Λ : CombinedSpace Y r T → ℝ)
    (w : CombinedSpace Y r T) (lam : ℝ) : ℝ :=
  costFunctional hT ι T_op hL2 z w + lam * Λ w

/-- Unfolded definition of `penalizedCost`. -/
theorem penalizedCost_def {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (z : DataSpace X T) (Λ : CombinedSpace Y r T → ℝ)
    (w : CombinedSpace Y r T) (lam : ℝ) :
    penalizedCost hT ι T_op hL2 z Λ w lam =
      costFunctional hT ι T_op hL2 z w + lam * Λ w := by
  rfl

/-- Canonical `ℓ¹`-excess penalty functional `Λ_C` over component norms exceeding `C`. -/
noncomputable def canonicalPenalty (Y : Type v) [NormedAddCommGroup Y]
    (r : ℕ) (T C : ℝ) (w : CombinedSpace Y r T) : ℝ :=
  ∑ i : Fin r, max 0 (max (‖coeffComp w.1 i‖) (max (‖w.2.1 i‖) (‖w.2.2 i‖)) - C)

/-- Unfolded definition of `canonicalPenalty`. -/
theorem canonicalPenalty_def (Y : Type v) [NormedAddCommGroup Y]
    (r : ℕ) (T C : ℝ) (w : CombinedSpace Y r T) :
    canonicalPenalty Y r T C w =
      ∑ i : Fin r, max 0 (max (‖coeffComp w.1 i‖) (max (‖w.2.1 i‖) (‖w.2.2 i‖)) - C) := by
  rfl

end Objectives

section DirectionalDerivatives

/-- Partial directional derivative `∂_{α, d} J(α, p, φ)` of `J` with respect to coefficients. -/
noncomputable def dirDerivCoeff {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (z : DataSpace X T) (w : CombinedSpace Y r T) (d : CoeffSpace r T) : ℝ :=
  ∑ i : Fin r,
    @inner ℝ (DataSpace X T) _
      (betaMap hT ι T_op hL2 w - z)
      (betaTerm hT ι T_op hL2 i (coeffComp d i) (w.2.1 i) (w.2.2 i))

/-- Unfolded definition of `dirDerivCoeff`. -/
theorem dirDerivCoeff_def {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (z : DataSpace X T) (w : CombinedSpace Y r T) (d : CoeffSpace r T) :
    dirDerivCoeff hT ι T_op hL2 z w d =
      ∑ i : Fin r,
        @inner ℝ (DataSpace X T) _
          (betaMap hT ι T_op hL2 w - z)
          (betaTerm hT ι T_op hL2 i (coeffComp d i) (w.2.1 i) (w.2.2 i)) := by
  rfl

/-- Partial directional derivative `∂_{φ, h} J(α, p, φ)` of `J` with respect to modes. -/
noncomputable def dirDerivMode {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (z : DataSpace X T) (w : CombinedSpace Y r T) (h : ModeSpace Y r) : ℝ :=
  ∑ i : Fin r,
    @inner ℝ (DataSpace X T) _
      (betaMap hT ι T_op hL2 w - z)
      (betaTerm hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i) (h i))

/-- Unfolded definition of `dirDerivMode`. -/
theorem dirDerivMode_def {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (z : DataSpace X T) (w : CombinedSpace Y r T) (h : ModeSpace Y r) :
    dirDerivMode hT ι T_op hL2 z w h =
      ∑ i : Fin r,
        @inner ℝ (DataSpace X T) _
          (betaMap hT ι T_op hL2 w - z)
          (betaTerm hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i) (h i)) := by
  rfl

private lemma pathDerivTerm_memLp {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) {ι : Y →L[ℝ] X}
    {T_op : Fin r → ℝ → (X →L[ℝ] X)}
    (hD : TransformationDerivAssumption hT ι T_op)
    (i : Fin r) (a : CoeffScalarSpace T) (p : PathScalarSpace T) (φ : Y)
    (g : PathScalarSpace T) :
    MemLp (fun t ↦ pathRep hT g t • (a t • pathDerivOp T_op ι i φ (pathRep hT p t))) 2
      (volume.restrict (Ioo 0 T)) := by
  have hg_top : MemLp (pathRep hT g) ⊤ (volume.restrict (Ioo 0 T)) :=
    memLp_top_of_bound (continuous_pathRep hT g).aestronglyMeasurable
      (TauCeti.sobolevIntervalConst T * ‖g‖)
      (Eventually.of_forall fun t ↦ by
        simpa [Real.norm_eq_abs] using abs_pathRep_le hT g t)
  exact MeasureTheory.MemLp.smul hg_top (hD.deriv_memLp i a p φ)

/-- Single summand `α_i (∂_{p_i} T_i(p_i) φ_i) g_i` in `L²(0, T; X)` for the path derivative. -/
noncomputable def pathDerivTerm {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hD : TransformationDerivAssumption hT ι T_op)
    (i : Fin r) (a : CoeffScalarSpace T) (p : PathScalarSpace T) (φ : Y)
    (g : PathScalarSpace T) :
    DataSpace X T :=
  (pathDerivTerm_memLp hT hD i a p φ g).toLp
    (fun t ↦ pathRep hT g t • (a t • pathDerivOp T_op ι i φ (pathRep hT p t)))

/-- Almost-everywhere evaluation of `pathDerivTerm`. -/
theorem pathDerivTerm_apply_ae {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hD : TransformationDerivAssumption hT ι T_op)
    (i : Fin r) (a : CoeffScalarSpace T) (p : PathScalarSpace T) (φ : Y)
    (g : PathScalarSpace T) :
    (pathDerivTerm hT ι T_op hD i a p φ g : ℝ → X) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ (a t * pathRep hT g t) • pathDerivOp T_op ι i φ (pathRep hT p t) := by
  have hcoe := (pathDerivTerm_memLp hT hD i a p φ g).coeFn_toLp
  filter_upwards [hcoe] with t ht
  have hdef : pathDerivTerm hT ι T_op hD i a p φ g =
      (pathDerivTerm_memLp hT hD i a p φ g).toLp
        (fun t ↦ pathRep hT g t • (a t • pathDerivOp T_op ι i φ (pathRep hT p t))) := by
    rfl
  rw [hdef, ht, smul_smul, mul_comm (pathRep hT g t) (a t)]

/-- Partial directional derivative `∂_{p, g} J(α, p, φ)` of `J` with respect to paths. -/
noncomputable def dirDerivPath {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (hD : TransformationDerivAssumption hT ι T_op)
    (z : DataSpace X T) (w : CombinedSpace Y r T) (g : PathSpace r T) : ℝ :=
  ∑ i : Fin r,
    @inner ℝ (DataSpace X T) _
      (betaMap hT ι T_op hL2 w - z)
      (pathDerivTerm hT ι T_op hD i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i) (g i))

/-- Unfolded definition of `dirDerivPath`. -/
theorem dirDerivPath_def {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (hD : TransformationDerivAssumption hT ι T_op)
    (z : DataSpace X T) (w : CombinedSpace Y r T) (g : PathSpace r T) :
    dirDerivPath hT ι T_op hL2 hD z w g =
      ∑ i : Fin r,
        @inner ℝ (DataSpace X T) _
          (betaMap hT ι T_op hL2 w - z)
          (pathDerivTerm hT ι T_op hD i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i) (g i)) := by
  rfl

end DirectionalDerivatives

end Papers.arxiv_2107_03481
