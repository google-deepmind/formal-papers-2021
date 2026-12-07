module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pertti Mattila, "Parabolic rectifiability,
   tangent planes and tangent measures", arXiv:2103.16401 (v4), https://arxiv.org/abs/2103.16401.
   Original paper copyright (c) 2021 Pertti Mattila, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MetricMeasure.AhlforsRegular
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.MetricSpace.Polish

/-!
# Parabolic Space, Gauge Metric, Dilations, and Hausdorff Densities

This module develops the foundational metric-measure geometry of the parabolic space
$\mathbb{P}^n = \mathbb{R}^n \times \mathbb{R}$ equipped with the parabolic gauge
$\|(x, t)\| = \sqrt{\|x\|^2 + |t|}$, metric $d(p, q) = \|p - q\|$, anisotropic dilations
$\delta_r(x, t) = (r x, r^2 t)$, blow-up maps $T_{a, r}(p) = \delta_{r^{-1}}(p - a)$, comparisons
between Euclidean and parabolic Hausdorff measures, Ahlfors–David regularity, and upper and lower
parabolic $s$-densities.

## Main declarations

* `ParabolicSpace`, `ParabolicEuclidean`, `ParabolicSpace.toEuclidean`,
  `ParabolicSpace.measurableEquivEuclidean`: the parabolic space carrier $\mathbb{P}^n$, its
  canonical Euclidean counterpart $\mathbb{R}^n \times_2 \mathbb{R}$ of dimension $n + 1$, and
  continuous linear and volume-preserving measurable equivalences.
* `ParabolicSpace.homNorm`, `ParabolicSpace.homNorm_add_le`, `ParabolicSpace.instMetricSpace`,
  `ParabolicSpace.instProperSpace`, `ParabolicSpace.instPolishSpace`: the parabolic gauge
  $\|(x, t)\| = \sqrt{\|x\|^2 + |t|}$, subadditivity, parabolic metric agreeing definitionally with
  the product uniformity and bornology, properness, and Polish space structure.
* `ParabolicSpace.dilate`, `ParabolicSpace.dilateHomeomorph`, `ParabolicSpace.map_dilate_volume`,
  `ParabolicSpace.volume_closedBall_eq`, `ParabolicSpace.isAhlforsRegularWith_volume`,
  `ParabolicSpace.hausdorffMeasure_closedBall_pos`,
  `ParabolicSpace.hausdorffMeasure_closedBall_lt_top`, `ParabolicSpace.blowUp`: parabolic dilations,
  Lebesgue Jacobian scaling $r^{-(n+2)}$, Ahlfors $(n + 2)$-regularity of Lebesgue measure,
  positivity and finiteness of $\mathcal{H}^{n+2}(B(0, 1))$, and metric blow-up maps $T_{a, r}$.
## Source correspondence

* `main.tex` (`arXiv:2103.16401v4`):
  * Section 1 (lines 136–158): parabolic gauge $\|(x, t)\| = \sqrt{|x|^2 + |t|}$, metric
    $d(p, q) = \|p - q\|$, dilations $\delta_r(x, t) = (r x, r^2 t)$, and Hausdorff dimension
    $\dim_{\mathrm{H}}(\mathbb{P}^n) = n + 2$ (`ParabolicSpace`, `ParabolicSpace.homNorm`,
    `ParabolicSpace.dilate`, `ParabolicSpace.dimH_univ`).
  * Section 4, blow-up map $T_{a, r}(p) = \delta_{1/r}(p - a)$ (line 454):
    `ParabolicSpace.blowUp`, `ParabolicSpace.blowUp_closedBall`, `ParabolicSpace.blowUp_ball`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_16401

open Bornology Filter Function MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology Uniformity

/-! ### 1. Parabolic Space Carrier and Euclidean Counterpart -/

/-- The parabolic space $\mathbb{P}^n = \mathbb{R}^n \times \mathbb{R}$ with spatial coordinate
`x : EuclideanSpace ℝ (Fin n)` and temporal coordinate `t : ℝ`. -/
@[ext]
structure ParabolicSpace (n : ℕ) where
  /-- Spatial coordinate in $\mathbb{R}^n$. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Temporal coordinate in $\mathbb{R}$. -/
  t : ℝ

/-- The canonical $(n + 1)$-dimensional Euclidean space $\mathbb{R}^n \times_2 \mathbb{R}$
underlying $\mathbb{P}^n$. -/
abbrev ParabolicEuclidean (n : ℕ) : Type := WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)

namespace ParabolicSpace

section Coordinates
variable {n : ℕ}

/-- Underlying coordinate pair `(p.x, p.t)` in `EuclideanSpace ℝ (Fin n) × ℝ`. -/
def toProd (p : ParabolicSpace n) : EuclideanSpace ℝ (Fin n) × ℝ := (p.x, p.t)
/-- Wraps a coordinate pair `(x, t)` as a point of `ParabolicSpace n`. -/
def ofProd (q : EuclideanSpace ℝ (Fin n) × ℝ) : ParabolicSpace n := ⟨q.1, q.2⟩

/-- Explicit unfolding formula for `ParabolicSpace.toProd`. -/
theorem toProd_def (p : ParabolicSpace n) : p.toProd = (p.x, p.t) := rfl
/-- Explicit unfolding formula for `ParabolicSpace.ofProd`. -/
theorem ofProd_def (q : EuclideanSpace ℝ (Fin n) × ℝ) : ofProd q = ⟨q.1, q.2⟩ := rfl

@[simp] theorem toProd_mk (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (⟨x, t⟩ : ParabolicSpace n).toProd = (x, t) := rfl
@[simp] theorem toProd_fst (p : ParabolicSpace n) : p.toProd.1 = p.x := rfl
@[simp] theorem toProd_snd (p : ParabolicSpace n) : p.toProd.2 = p.t := rfl
@[simp] theorem ofProd_x (q : EuclideanSpace ℝ (Fin n) × ℝ) : (ofProd q).x = q.1 := rfl
@[simp] theorem ofProd_t (q : EuclideanSpace ℝ (Fin n) × ℝ) : (ofProd q).t = q.2 := rfl
@[simp, grind =] theorem ofProd_toProd (p : ParabolicSpace n) : ofProd p.toProd = p := rfl
@[simp, grind =] theorem toProd_ofProd (q : EuclideanSpace ℝ (Fin n) × ℝ) :
    (ofProd q).toProd = q := rfl

/-- `toProd` is injective on `ParabolicSpace n`. -/
theorem toProd_injective : Injective (toProd : ParabolicSpace n → _) :=
  fun _ _ h ↦ ParabolicSpace.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- `ofProd` is injective on `EuclideanSpace ℝ (Fin n) × ℝ`. -/
theorem ofProd_injective : Injective (ofProd : EuclideanSpace ℝ (Fin n) × ℝ → ParabolicSpace n) :=
  fun _ _ h ↦ Prod.ext (congrArg ParabolicSpace.x h) (congrArg ParabolicSpace.t h)

@[simp] theorem toProd_inj {p q : ParabolicSpace n} : p.toProd = q.toProd ↔ p = q :=
  toProd_injective.eq_iff
@[simp] theorem ofProd_inj {p q : EuclideanSpace ℝ (Fin n) × ℝ} : ofProd p = ofProd q ↔ p = q :=
  ofProd_injective.eq_iff

private def equivProd : ParabolicSpace n ≃ EuclideanSpace ℝ (Fin n) × ℝ :=
  ⟨toProd, ofProd, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Image under `ofProd` equals preimage under `toProd`. -/
theorem image_ofProd_eq_preimage (s : Set (EuclideanSpace ℝ (Fin n) × ℝ)) :
    ofProd '' s = toProd ⁻¹' s := equivProd.symm.image_eq_preimage_symm s

/-- Origin of `ParabolicSpace n`. -/
noncomputable instance instZero : Zero (ParabolicSpace n) := ⟨⟨0, 0⟩⟩
/-- Componentwise addition on `ParabolicSpace n`. -/
noncomputable instance instAdd : Add (ParabolicSpace n) := ⟨fun p q ↦ ⟨p.x + q.x, p.t + q.t⟩⟩
/-- Componentwise negation on `ParabolicSpace n`. -/
noncomputable instance instNeg : Neg (ParabolicSpace n) := ⟨fun p ↦ ⟨-p.x, -p.t⟩⟩
/-- Componentwise subtraction on `ParabolicSpace n`. -/
noncomputable instance instSub : Sub (ParabolicSpace n) := ⟨fun p q ↦ ⟨p.x - q.x, p.t - q.t⟩⟩
/-- Componentwise natural scalar multiplication on `ParabolicSpace n`. -/
noncomputable instance instSMulNat : SMul ℕ (ParabolicSpace n) := ⟨fun k p ↦ ⟨k • p.x, k • p.t⟩⟩
/-- Componentwise integer scalar multiplication on `ParabolicSpace n`. -/
noncomputable instance instSMulInt : SMul ℤ (ParabolicSpace n) := ⟨fun z p ↦ ⟨z • p.x, z • p.t⟩⟩
/-- Componentwise real scalar multiplication `r • (x, t) = (r • x, r * t)` on `ParabolicSpace n`. -/
noncomputable instance instSMulReal : SMul ℝ (ParabolicSpace n) := ⟨fun r p ↦ ⟨r • p.x, r * p.t⟩⟩

@[simp] theorem zero_x : (0 : ParabolicSpace n).x = 0 := rfl
@[simp] theorem zero_t : (0 : ParabolicSpace n).t = 0 := rfl
@[simp] theorem add_x (p q : ParabolicSpace n) : (p + q).x = p.x + q.x := rfl
@[simp] theorem add_t (p q : ParabolicSpace n) : (p + q).t = p.t + q.t := rfl
@[simp] theorem neg_x (p : ParabolicSpace n) : (-p).x = -p.x := rfl
@[simp] theorem neg_t (p : ParabolicSpace n) : (-p).t = -p.t := rfl
@[simp] theorem sub_x (p q : ParabolicSpace n) : (p - q).x = p.x - q.x := rfl
@[simp] theorem sub_t (p q : ParabolicSpace n) : (p - q).t = p.t - q.t := rfl
@[simp] theorem nsmul_x (k : ℕ) (p : ParabolicSpace n) : (k • p).x = k • p.x := rfl
@[simp] theorem nsmul_t (k : ℕ) (p : ParabolicSpace n) : (k • p).t = k • p.t := rfl
@[simp] theorem zsmul_x (z : ℤ) (p : ParabolicSpace n) : (z • p).x = z • p.x := rfl
@[simp] theorem zsmul_t (z : ℤ) (p : ParabolicSpace n) : (z • p).t = z • p.t := rfl
@[simp] theorem smul_x (r : ℝ) (p : ParabolicSpace n) : (r • p).x = r • p.x := rfl
@[simp] theorem smul_t (r : ℝ) (p : ParabolicSpace n) : (r • p).t = r * p.t := rfl
@[simp] theorem mk_zero_zero : (⟨0, 0⟩ : ParabolicSpace n) = 0 := rfl

/-- Default element of `ParabolicSpace n` is `0`. -/
noncomputable instance instInhabited : Inhabited (ParabolicSpace n) := ⟨0⟩
/-- `ParabolicSpace n` is nontrivial for every `n : ℕ` via its temporal axis. -/
instance instNontrivial : Nontrivial (ParabolicSpace n) :=
  ⟨⟨⟨0, 0⟩, ⟨0, 1⟩, fun h ↦ zero_ne_one (congrArg ParabolicSpace.t h)⟩⟩
/-- Componentwise additive commutative group structure on `ParabolicSpace n`. -/
noncomputable instance instAddCommGroup : AddCommGroup (ParabolicSpace n) :=
  toProd_injective.addCommGroup toProd rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Componentwise real vector space structure on `ParabolicSpace n`. -/
noncomputable instance instModuleReal : Module ℝ (ParabolicSpace n) :=
  toProd_injective.module ℝ ⟨⟨toProd, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)

private noncomputable def linearEquivProd : ParabolicSpace n ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) × ℝ :=
  { equivProd with map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- `ParabolicSpace n` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensional : FiniteDimensional ℝ (ParabolicSpace n) := by
  exact Module.Finite.equiv linearEquivProd.symm
/-- The real vector space dimension of `ParabolicSpace n` is `n + 1`. -/
@[simp] theorem finrank_parabolicSpace (n : ℕ) : finrank ℝ (ParabolicSpace n) = n + 1 := by
  rw [linearEquivProd.finrank_eq, Module.finrank_prod, finrank_euclideanSpace_fin,
    Module.finrank_self]
/-- The real vector space dimension of `ParabolicEuclidean n` is `n + 1`. -/
theorem finrank_parabolicEuclidean (n : ℕ) :
    finrank ℝ (ParabolicEuclidean n) = n + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n) × ℝ)).finrank_eq, Module.finrank_prod,
    finrank_euclideanSpace_fin, Module.finrank_self]
end Coordinates

section TopologyAndMeasure
variable {n : ℕ}

/-- Product topology on `ParabolicSpace n` induced from `EuclideanSpace ℝ (Fin n) × ℝ`. -/
instance instTopologicalSpace : TopologicalSpace (ParabolicSpace n) :=
  TopologicalSpace.induced toProd inferInstance
/-- Product uniformity on `ParabolicSpace n` induced from `EuclideanSpace ℝ (Fin n) × ℝ`. -/
instance instUniformSpace : UniformSpace (ParabolicSpace n) :=
  UniformSpace.comap toProd inferInstance
/-- Product bornology on `ParabolicSpace n` induced from `EuclideanSpace ℝ (Fin n) × ℝ`. -/
instance instBornology : Bornology (ParabolicSpace n) := Bornology.induced toProd

@[fun_prop] theorem continuous_toProd : Continuous (toProd : ParabolicSpace n → _) :=
  continuous_induced_dom
@[fun_prop] theorem continuous_ofProd :
    Continuous (ofProd : EuclideanSpace ℝ (Fin n) × ℝ → ParabolicSpace n) :=
  continuous_induced_rng.2 continuous_id
@[fun_prop] theorem continuous_x : Continuous (ParabolicSpace.x : ParabolicSpace n → _) :=
  continuous_fst.comp continuous_toProd
@[fun_prop] theorem continuous_t : Continuous (ParabolicSpace.t : ParabolicSpace n → ℝ) :=
  continuous_snd.comp continuous_toProd
@[fun_prop] theorem continuous_mk :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (⟨p.1, p.2⟩ : ParabolicSpace n)) :=
  continuous_ofProd

private def homeomorphProd : ParabolicSpace n ≃ₜ EuclideanSpace ℝ (Fin n) × ℝ :=
  ⟨equivProd, continuous_toProd, continuous_ofProd⟩
private def uniformEquivProd : ParabolicSpace n ≃ᵤ EuclideanSpace ℝ (Fin n) × ℝ :=
  ⟨equivProd, uniformContinuous_comap, uniformContinuous_comap' uniformContinuous_id⟩

/-- `ParabolicSpace n` is a $T_2$ space. -/
instance instT2Space : T2Space (ParabolicSpace n) := by exact homeomorphProd.symm.t2Space
/-- `ParabolicSpace n` has a second-countable topology. -/
instance instSecondCountableTopology : SecondCountableTopology (ParabolicSpace n) := by
  exact homeomorphProd.secondCountableTopology
/-- `ParabolicSpace n` is separable. -/
instance instSeparableSpace : SeparableSpace (ParabolicSpace n) := by
  exact homeomorphProd.symm.surjective.denseRange.separableSpace homeomorphProd.symm.continuous
/-- `ParabolicSpace n` is complete with respect to its uniformity. -/
instance instCompleteSpace : CompleteSpace (ParabolicSpace n) := by
  exact uniformEquivProd.completeSpace_iff.2 inferInstance

/-- `ParabolicSpace n` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (ParabolicSpace n) where
  continuous_add := continuous_induced_rng.2
    ((continuous_x.comp continuous_fst).add (continuous_x.comp continuous_snd) |>.prodMk <|
      (continuous_t.comp continuous_fst).add (continuous_t.comp continuous_snd))
  continuous_neg := continuous_induced_rng.2 (continuous_x.neg.prodMk continuous_t.neg)
/-- Scalar multiplication by `ℝ` is jointly continuous on `ParabolicSpace n`. -/
instance instContinuousSMul : ContinuousSMul ℝ (ParabolicSpace n) where
  continuous_smul := continuous_induced_rng.2
    ((continuous_fst.smul (continuous_x.comp continuous_snd)).prodMk
      (continuous_fst.mul (continuous_t.comp continuous_snd)))

@[simp] theorem isBounded_image_toProd_iff {s : Set (ParabolicSpace n)} :
    IsBounded (toProd '' s) ↔ IsBounded s := isBounded_induced.symm

/-- Continuous linear equivalence between `ParabolicSpace n` and `ParabolicEuclidean n`. -/
noncomputable def toEuclidean : ParabolicSpace n ≃L[ℝ] ParabolicEuclidean n where
  toFun p := WithLp.toLp 2 (p.x, p.t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun q := ⟨q.fst, q.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp continuous_toProd
  continuous_invFun :=
    continuous_ofProd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous
/-- Explicit unfolding formula for `ParabolicSpace.toEuclidean`. -/
theorem toEuclidean_def (p : ParabolicSpace n) : toEuclidean p = WithLp.toLp 2 (p.x, p.t) := rfl
@[simp] theorem toEuclidean_fst (p : ParabolicSpace n) : (toEuclidean p).fst = p.x := rfl
@[simp] theorem toEuclidean_snd (p : ParabolicSpace n) : (toEuclidean p).snd = p.t := rfl
@[simp] theorem toEuclidean_symm_x (q : ParabolicEuclidean n) :
    (toEuclidean.symm q).x = q.fst := rfl
@[simp] theorem toEuclidean_symm_t (q : ParabolicEuclidean n) :
    (toEuclidean.symm q).t = q.snd := rfl

/-- Squared Euclidean norm on `ParabolicSpace n` via `toEuclidean`. -/
theorem norm_toEuclidean_sq (p : ParabolicSpace n) :
    ‖toEuclidean p‖ ^ 2 = ‖p.x‖ ^ 2 + p.t ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, toEuclidean_fst, toEuclidean_snd, Real.norm_eq_abs, sq_abs]
/-- Borel measurable space structure on `ParabolicSpace n`, pulled back from the product. -/
instance instMeasurableSpace : MeasurableSpace (ParabolicSpace n) :=
  MeasurableSpace.comap toProd inferInstance
@[fun_prop] theorem measurable_toProd : Measurable (toProd : ParabolicSpace n → _) :=
  comap_measurable toProd
@[fun_prop] theorem measurable_ofProd :
    Measurable (ofProd : EuclideanSpace ℝ (Fin n) × ℝ → ParabolicSpace n) := by
  rintro _ ⟨t, ht, rfl⟩; exact ht
/-- Measurable equivalence between `ParabolicSpace n` and `EuclideanSpace ℝ (Fin n) × ℝ`. -/
def measurableEquivProd : ParabolicSpace n ≃ᵐ EuclideanSpace ℝ (Fin n) × ℝ :=
  ⟨⟨toProd, ofProd, fun _ ↦ rfl, fun _ ↦ rfl⟩, measurable_toProd, measurable_ofProd⟩
@[simp] theorem measurableEquivProd_apply (p : ParabolicSpace n) :
    measurableEquivProd p = p.toProd := rfl
@[simp] theorem measurableEquivProd_symm_apply (q : EuclideanSpace ℝ (Fin n) × ℝ) :
    measurableEquivProd.symm q = ofProd q := rfl
/-- `ParabolicSpace n` is a Borel space. -/
instance instBorelSpace : BorelSpace (ParabolicSpace n) where
  measurable_eq := by
    change MeasurableSpace.comap toProd inferInstance = borel (ParabolicSpace n)
    rw [instTopologicalSpace, borel_comap,
      BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin n) × ℝ)]
/-- Measurable equivalence between `ParabolicSpace n` and `ParabolicEuclidean n`. -/
def measurableEquivEuclidean : ParabolicSpace n ≃ᵐ ParabolicEuclidean n :=
  measurableEquivProd.trans (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin n) × ℝ))
@[simp] theorem measurableEquivEuclidean_apply (p : ParabolicSpace n) :
    measurableEquivEuclidean p = toEuclidean p := rfl
@[simp] theorem measurableEquivEuclidean_symm_apply (q : ParabolicEuclidean n) :
    measurableEquivEuclidean.symm q = toEuclidean.symm q := rfl
@[simp] theorem coe_measurableEquivEuclidean :
    (measurableEquivEuclidean : ParabolicSpace n → ParabolicEuclidean n) = toEuclidean := rfl
/-- Product Lebesgue measure on `ParabolicSpace n`, pushed forward from
`EuclideanSpace ℝ (Fin n) × ℝ`. -/
noncomputable instance instMeasureSpace : MeasureSpace (ParabolicSpace n) where
  volume := Measure.map measurableEquivProd.symm volume
/-- Explicit formula for `volume` on `ParabolicSpace n` on arbitrary subsets. -/
theorem volume_apply (A : Set (ParabolicSpace n)) :
    (volume : Measure (ParabolicSpace n)) A = volume (ofProd ⁻¹' A) :=
  MeasurableEquiv.map_apply measurableEquivProd.symm A
/-- `measurableEquivProd` preserves Lebesgue `volume`. -/
theorem measurePreserving_measurableEquivProd :
    MeasurePreserving (measurableEquivProd : ParabolicSpace n ≃ᵐ _) volume volume := by
  refine ⟨measurableEquivProd.measurable, ?_⟩
  change Measure.map measurableEquivProd (Measure.map measurableEquivProd.symm volume) = volume
  simp
/-- `measurableEquivEuclidean` is volume-preserving between `ParabolicSpace n` and
`ParabolicEuclidean n`. -/
theorem measurePreserving_measurableEquivEuclidean :
    MeasurePreserving (measurableEquivEuclidean : ParabolicSpace n ≃ᵐ ParabolicEuclidean n)
      volume volume :=
  measurePreserving_measurableEquivProd.trans
    (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin n)) ℝ)
/-- `toEuclidean` preserves Lebesgue `volume`. -/
theorem measurePreserving_toEuclidean :
    MeasurePreserving (toEuclidean : ParabolicSpace n → ParabolicEuclidean n) volume volume :=
  measurePreserving_measurableEquivEuclidean
/-- Product evaluation of `volume` on Cartesian boxes in `ParabolicSpace n`. -/
@[simp] theorem volume_preimage_toProd_prod (s : Set (EuclideanSpace ℝ (Fin n))) (u : Set ℝ) :
    (volume : Measure (ParabolicSpace n)) (toProd ⁻¹' (s ×ˢ u)) = volume s * volume u := by
  rw [volume_apply]
  change (volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume : Measure ℝ) (s ×ˢ u) = _
  exact Measure.prod_prod s u
/-- Lebesgue `volume` on `ParabolicSpace n` is $\sigma$-finite. -/
instance instSigmaFiniteVolume : SigmaFinite (volume : Measure (ParabolicSpace n)) :=
  measurableEquivProd.symm.sigmaFinite_map
/-- Lebesgue `volume` on `ParabolicSpace n` is left-translation invariant. -/
instance instIsAddLeftInvariantVolume :
    (volume : Measure (ParabolicSpace n)).IsAddLeftInvariant where
  map_add_left_eq_self p := by
    have hvol : (volume : Measure (ParabolicSpace n)) =
        Measure.map measurableEquivEuclidean.symm volume :=
      (measurePreserving_measurableEquivEuclidean (n := n)).symm.map_eq.symm
    ext A hA
    rw [Measure.map_apply (measurable_const_add p) hA, hvol, MeasurableEquiv.map_apply,
      MeasurableEquiv.map_apply]
    have hpre : measurableEquivEuclidean.symm ⁻¹' ((p + ·) ⁻¹' A) =
        (toEuclidean p + ·) ⁻¹' (measurableEquivEuclidean.symm ⁻¹' A) := by
      ext q
      change p + toEuclidean.symm q ∈ A ↔ toEuclidean.symm (toEuclidean p + q) ∈ A
      rw [map_add, ContinuousLinearEquiv.symm_apply_apply]
    rw [hpre, measure_preimage_add]
/-- Lebesgue `volume` on `ParabolicSpace n` is regular. -/
instance instRegularVolume : (volume : Measure (ParabolicSpace n)).Regular := by
  have heq : (volume : Measure (ParabolicSpace n)) =
      Measure.map toEuclidean.symm.toHomeomorph volume :=
    (measurePreserving_measurableEquivEuclidean (n := n)).symm.map_eq.symm
  rw [heq]; exact Measure.Regular.map toEuclidean.symm.toHomeomorph
/-- Lebesgue `volume` on `ParabolicSpace n` is outer regular. -/
instance instOuterRegularVolume : (volume : Measure (ParabolicSpace n)).OuterRegular :=
  inferInstance
end TopologyAndMeasure

/-! ### 2. Parabolic Gauge and Metric Structure -/

section Metric
variable {n : ℕ}

/-- The parabolic homogeneous gauge $\|(x, t)\| = \sqrt{\|x\|^2 + |t|}$ on $\mathbb{P}^n$. -/
noncomputable def homNorm (p : ParabolicSpace n) : ℝ := √(‖p.x‖ ^ 2 + |p.t|)
/-- Explicit unfolding formula for `ParabolicSpace.homNorm`. -/
theorem homNorm_def (p : ParabolicSpace n) : p.homNorm = √(‖p.x‖ ^ 2 + |p.t|) := rfl
@[simp] theorem homNorm_zero : (0 : ParabolicSpace n).homNorm = 0 := by simp [homNorm_def]
@[simp] theorem homNorm_neg (p : ParabolicSpace n) : (-p).homNorm = p.homNorm := by
  simp [homNorm_def]
/-- `homNorm` is always nonnegative. -/
theorem homNorm_nonneg (p : ParabolicSpace n) : 0 ≤ p.homNorm := Real.sqrt_nonneg _
/-- Square of the parabolic gauge: $\|p\|^2 = \|p.x\|^2 + |p.t|$. -/
@[simp] theorem homNorm_sq (p : ParabolicSpace n) : p.homNorm ^ 2 = ‖p.x‖ ^ 2 + |p.t| :=
  Real.sq_sqrt (by positivity)
/-- `homNorm` vanishes if and only if the point is `0`. -/
@[simp] theorem homNorm_eq_zero {p : ParabolicSpace n} : p.homNorm = 0 ↔ p = 0 := by
  rw [homNorm_def, Real.sqrt_eq_zero (by positivity)]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hx : ‖p.x‖ ^ 2 = 0 := le_antisymm (by linarith [abs_nonneg p.t]) (sq_nonneg _)
  have ht : |p.t| = 0 := le_antisymm (by linarith [sq_nonneg ‖p.x‖]) (abs_nonneg _)
  exact ParabolicSpace.ext (norm_eq_zero.1 (sq_eq_zero_iff.1 hx)) (abs_eq_zero.1 ht)
/-- Strict positivity characterization of `homNorm`. -/
theorem homNorm_pos {p : ParabolicSpace n} : 0 < p.homNorm ↔ p ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (homNorm_nonneg p), ne_comm, Ne, homNorm_eq_zero]
/-- Spatial norm bound $\|p.x\| \le \|p\|$. -/
theorem norm_x_le_homNorm (p : ParabolicSpace n) : ‖p.x‖ ≤ p.homNorm := by
  nth_rw 1 [← Real.sqrt_sq (norm_nonneg p.x)]
  exact Real.sqrt_le_sqrt (by linarith [abs_nonneg p.t])
/-- Temporal square-root bound $\sqrt{|p.t|} \le \|p\|$. -/
theorem sqrt_abs_t_le_homNorm (p : ParabolicSpace n) : √|p.t| ≤ p.homNorm :=
  Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖p.x‖])
/-- Temporal absolute-value bound $|p.t| \le \|p\|^2$. -/
theorem abs_t_le_homNorm_sq (p : ParabolicSpace n) : |p.t| ≤ p.homNorm ^ 2 := by
  rw [homNorm_sq]; linarith [sq_nonneg ‖p.x‖]
/-- Upper $\ell^1$-type bound $\|p\| \le \|p.x\| + \sqrt{|p.t|}$. -/
theorem homNorm_le_add (p : ParabolicSpace n) : p.homNorm ≤ ‖p.x‖ + √|p.t| := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ ‖p.x‖ + √|p.t|), homNorm_def]
  refine Real.sqrt_le_sqrt ?_
  have hprod : 0 ≤ 2 * ‖p.x‖ * √|p.t| := by positivity
  linarith [Real.sq_sqrt (abs_nonneg p.t), show (‖p.x‖ + √|p.t|) ^ 2 =
    ‖p.x‖ ^ 2 + 2 * ‖p.x‖ * √|p.t| + (√|p.t|) ^ 2 by ring]

/-- Subadditivity (triangle inequality) of the parabolic gauge: $\|p + q\| \le \|p\| + \|q\|$. -/
theorem homNorm_add_le (p q : ParabolicSpace n) : (p + q).homNorm ≤ p.homNorm + q.homNorm := by
  rw [← Real.sqrt_sq (add_nonneg (homNorm_nonneg p) (homNorm_nonneg q)), homNorm_def, add_x, add_t]
  refine Real.sqrt_le_sqrt ?_
  have hx : ‖p.x + q.x‖ ^ 2 ≤ (‖p.x‖ + ‖q.x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le p.x q.x) 2
  have hmul : ‖p.x‖ * ‖q.x‖ ≤ p.homNorm * q.homNorm :=
    mul_le_mul (norm_x_le_homNorm p) (norm_x_le_homNorm q) (norm_nonneg _) (homNorm_nonneg _)
  linarith [abs_add_le p.t q.t, homNorm_sq p, homNorm_sq q,
    add_sq ‖p.x‖ ‖q.x‖, add_sq p.homNorm q.homNorm]
/-- Symmetry of `homNorm` on differences. -/
theorem homNorm_sub_comm (p q : ParabolicSpace n) : (p - q).homNorm = (q - p).homNorm := by
  rw [← neg_sub, homNorm_neg]
/-- Parabolic distance $d(p, q) = \|p - q\|$ on `ParabolicSpace n`. -/
noncomputable instance instDist : Dist (ParabolicSpace n) := ⟨fun p q ↦ (p - q).homNorm⟩
/-- Explicit formula for `dist` on `ParabolicSpace n`. -/
theorem dist_eq (p q : ParabolicSpace n) : dist p q = (p - q).homNorm := rfl
@[simp] theorem dist_zero_right (p : ParabolicSpace n) : dist p 0 = p.homNorm := by simp [dist_eq]
@[simp] theorem dist_zero_left (p : ParabolicSpace n) : dist 0 p = p.homNorm := by simp [dist_eq]

private lemma uniformity_dist_eq_prod :
    𝓤 (ParabolicSpace n) =
      ⨅ ε > 0, 𝓟 { q : ParabolicSpace n × ParabolicSpace n | dist q.1 q.2 < ε } := by
  have hbasis_lhs : (𝓤 (ParabolicSpace n)).HasBasis (fun δ : ℝ ↦ 0 < δ)
      (fun δ ↦ { q : ParabolicSpace n × ParabolicSpace n |
        dist q.1.x q.2.x < δ ∧ dist q.1.t q.2.t < δ }) := by
    rw [instUniformSpace, uniformity_comap]
    exact (Metric.uniformity_basis_dist.comap (Prod.map toProd toProd)).congr
      (fun _ ↦ Iff.rfl) fun δ _ ↦ Set.ext fun _ ↦ by simp [Prod.dist_eq, max_lt_iff]
  have hbasis_rhs : (⨅ ε > 0, 𝓟 { q : ParabolicSpace n × ParabolicSpace n |
      dist q.1 q.2 < ε }).HasBasis (fun ε : ℝ ↦ 0 < ε) (fun ε ↦ { q | dist q.1 q.2 < ε }) :=
    Filter.hasBasis_biInf_principal'
      (fun ε₁ hε₁ ε₂ hε₂ ↦ ⟨min ε₁ ε₂, lt_min hε₁ hε₂,
        fun _ h ↦ lt_of_lt_of_le (mem_ofPred.1 h) (min_le_left _ _),
        fun _ h ↦ lt_of_lt_of_le (mem_ofPred.1 h) (min_le_right _ _)⟩) ⟨1, zero_lt_one⟩
  ext s; rw [hbasis_lhs.mem_iff, hbasis_rhs.mem_iff]; constructor
  · rintro ⟨δ, hδ, hs⟩
    refine ⟨min δ (√δ), lt_min hδ (Real.sqrt_pos.2 hδ), fun q hq ↦ hs ⟨?_, ?_⟩⟩
    · rw [dist_eq_norm, ← sub_x]
      exact (norm_x_le_homNorm (q.1 - q.2)).trans_lt
        (lt_of_lt_of_le (mem_ofPred.1 hq) (min_le_left _ _))
    · rw [Real.dist_eq, ← sub_t]
      have hlt : (q.1 - q.2).homNorm < √δ := lt_of_lt_of_le (mem_ofPred.1 hq) (min_le_right _ _)
      exact (abs_t_le_homNorm_sq (q.1 - q.2)).trans_lt
        ((pow_lt_pow_left₀ hlt (homNorm_nonneg _) two_ne_zero).trans_eq (Real.sq_sqrt hδ.le))
  · rintro ⟨ε, hε, hs⟩
    refine ⟨min (ε / 2) ((ε / 2) ^ 2), lt_min (half_pos hε) (pow_pos (half_pos hε) 2),
      fun q ⟨hx, ht⟩ ↦ hs ?_⟩
    rw [dist_eq_norm, ← sub_x] at hx; rw [Real.dist_eq, ← sub_t] at ht
    have hx' : ‖(q.1 - q.2).x‖ < ε / 2 := lt_of_lt_of_le hx (min_le_left _ _)
    have ht' : √|(q.1 - q.2).t| < ε / 2 :=
      (Real.sqrt_lt_sqrt (abs_nonneg _) (lt_of_lt_of_le ht (min_le_right _ _))).trans_eq
        (Real.sqrt_sq (half_pos hε).le)
    change (q.1 - q.2).homNorm < ε; linarith [homNorm_le_add (q.1 - q.2)]

private lemma cobounded_sets_eq_prod :
    (Bornology.cobounded (ParabolicSpace n)).sets =
      { s | ∃ C : ℝ, ∀ p ∈ sᶜ, ∀ q ∈ sᶜ, dist p q ≤ C } := by
  ext s
  change s ∈ Bornology.cobounded (ParabolicSpace n) ↔ ∃ C : ℝ, ∀ p ∈ sᶜ, ∀ q ∈ sᶜ, dist p q ≤ C
  rw [← isCobounded_def, ← isBounded_compl_iff, ← isBounded_image_toProd_iff, Metric.isBounded_iff]
  constructor
  · rintro ⟨C, hC⟩
    let R : ℝ := max 0 C
    refine ⟨R + √R, fun p hp q hq ↦ ?_⟩
    have hprod : dist p.toProd q.toProd ≤ R :=
      (hC (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)).trans (le_max_right 0 C)
    exact (homNorm_le_add (p - q)).trans
      (add_le_add ((le_max_left _ _).trans hprod) (Real.sqrt_le_sqrt ((le_max_right _ _).trans
        hprod)))
  · rintro ⟨C, hC⟩
    let R : ℝ := max 0 C
    refine ⟨max R (R ^ 2), ?_⟩
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have hd : (p - q).homNorm ≤ R := (hC p hp q hq).trans (le_max_right 0 C)
    rw [Prod.dist_eq, max_le_iff]
    exact ⟨((norm_x_le_homNorm (p - q)).trans hd).trans (le_max_left _ _),
      ((abs_t_le_homNorm_sq (p - q)).trans
        (pow_le_pow_left₀ (homNorm_nonneg _) hd 2)).trans (le_max_right _ _)⟩

/-- Pseudometric space structure on `ParabolicSpace n` whose uniformity and bornology agree
definitionally with the product structures. -/
noncomputable instance instPseudoMetricSpace : PseudoMetricSpace (ParabolicSpace n) where
  dist_self p := by simp [dist_eq]
  dist_comm p q := homNorm_sub_comm p q
  dist_triangle p q r := by
    change (p - r).homNorm ≤ (p - q).homNorm + (q - r).homNorm
    rw [show p - r = (p - q) + (q - r) by abel]; exact homNorm_add_le (p - q) (q - r)
  toUniformSpace := inferInstance
  uniformity_dist := by exact uniformity_dist_eq_prod
  toBornology := inferInstance
  cobounded_sets := by exact cobounded_sets_eq_prod
/-- Parabolic metric space structure on `ParabolicSpace n`. -/
noncomputable instance instMetricSpace : MetricSpace (ParabolicSpace n) :=
  MetricSpace.ofT0PseudoMetricSpace (ParabolicSpace n)
@[simp] theorem dist_add_left (a p q : ParabolicSpace n) : dist (a + p) (a + q) = dist p q := by
  simp [dist_eq]
@[simp] theorem dist_add_right (p q a : ParabolicSpace n) : dist (p + a) (q + a) = dist p q := by
  simp [dist_eq]
/-- `homNorm` is continuous on `ParabolicSpace n`. -/
@[fun_prop] theorem continuous_homNorm : Continuous (homNorm : ParabolicSpace n → ℝ) := by
  simpa [dist_zero_right] using (continuous_id.dist continuous_const :
    Continuous fun p : ParabolicSpace n ↦ dist p 0)
/-- Outer Cartesian box inclusion for parabolic closed balls. -/
theorem closedBall_subset_prod (p : ParabolicSpace n) (r : ℝ) :
    closedBall p r ⊆ toProd ⁻¹' (closedBall p.x r ×ˢ closedBall p.t (r ^ 2)) := fun q hq ↦ by
  rw [mem_closedBall, dist_eq] at hq
  exact ⟨by change dist q.x p.x ≤ r; rw [dist_eq_norm, ← sub_x]
            exact (norm_x_le_homNorm (q - p)).trans hq,
    by change dist q.t p.t ≤ r ^ 2; rw [Real.dist_eq, ← sub_t]
       exact (abs_t_le_homNorm_sq (q - p)).trans (pow_le_pow_left₀ (homNorm_nonneg _) hq 2)⟩
/-- Inner Cartesian box inclusion for parabolic closed balls ($r \ge 0$). -/
theorem prod_subset_closedBall (p : ParabolicSpace n) {r : ℝ} (hr : 0 ≤ r) :
    toProd ⁻¹' (closedBall p.x (r / √2) ×ˢ closedBall p.t (r ^ 2 / 2)) ⊆ closedBall p r := by
  rintro q ⟨hx, ht⟩
  rw [mem_closedBall, dist_eq, ← Real.sqrt_sq hr, homNorm_def]
  change dist q.x p.x ≤ r / √2 at hx; change dist q.t p.t ≤ r ^ 2 / 2 at ht
  rw [dist_eq_norm, ← sub_x] at hx; rw [Real.dist_eq, ← sub_t] at ht
  have hx_sq : ‖(q - p).x‖ ^ 2 ≤ r ^ 2 / 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans_eq (by rw [div_pow, Real.sq_sqrt zero_le_two])
  exact Real.sqrt_le_sqrt (by linarith)
/-- `ParabolicSpace n` is a proper metric space: every closed ball is compact. -/
instance instProperSpace : ProperSpace (ParabolicSpace n) where
  isCompact_closedBall p r :=
    ((isCompact_closedBall p.x r).prod (isCompact_closedBall p.t (r ^ 2)) |>.image
      continuous_ofProd).of_isClosed_subset isClosed_closedBall
      (image_ofProd_eq_preimage _ ▸ closedBall_subset_prod p r)
/-- `ParabolicSpace n` is locally compact. -/
instance instLocallyCompactSpace : LocallyCompactSpace (ParabolicSpace n) := inferInstance
/-- `ParabolicSpace n` is a Polish space. -/
instance instPolishSpace : PolishSpace (ParabolicSpace n) := inferInstance
/-- `ParabolicSpace n` has outer approximation of closed sets by bounded continuous functions. -/
instance instHasOuterApproxClosed : HasOuterApproxClosed (ParabolicSpace n) := inferInstance
/-- The extended diameter of `ParabolicSpace n` is infinite. -/
@[simp] theorem ediam_univ (n : ℕ) : ediam (univ : Set (ParabolicSpace n)) = ⊤ := by
  refine eq_top_iff.2 (le_of_forall_lt fun b hb ↦ ?_)
  lift b to ℝ≥0 using hb.ne_top
  let p : ParabolicSpace n := ⟨0, ((b : ℝ) + 1) ^ 2⟩
  have hdist : dist p 0 = (b : ℝ) + 1 := by
    rw [dist_zero_right, homNorm_def]; dsimp [p]
    rw [norm_zero, zero_pow two_ne_zero, zero_add, abs_of_nonneg (sq_nonneg ((b : ℝ) + 1)),
      Real.sqrt_sq (by positivity)]
  calc (b : ℝ≥0∞) < ENNReal.ofReal ((b : ℝ) + 1) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_one _)
    _ = edist p 0 := by rw [edist_dist, hdist]
    _ ≤ ediam (univ : Set (ParabolicSpace n)) := edist_le_ediam_of_mem (mem_univ p) (mem_univ 0)
end Metric

/-! ### 3. Parabolic Dilations, Lebesgue Scaling, and Blow-Up Maps -/

section DilationsAndBlowUp
variable {n : ℕ}

/-- The parabolic dilation $\delta_r(x, t) = (r x, r^2 t)$ on $\mathbb{P}^n$. -/
noncomputable def dilate (r : ℝ) (p : ParabolicSpace n) : ParabolicSpace n :=
  ⟨r • p.x, r ^ 2 * p.t⟩
/-- Explicit unfolding formula for `ParabolicSpace.dilate`. -/
theorem dilate_def (r : ℝ) (p : ParabolicSpace n) : dilate r p = ⟨r • p.x, r ^ 2 * p.t⟩ := rfl
@[simp] theorem dilate_x (r : ℝ) (p : ParabolicSpace n) : (dilate r p).x = r • p.x := rfl
@[simp] theorem dilate_t (r : ℝ) (p : ParabolicSpace n) : (dilate r p).t = r ^ 2 * p.t := rfl
@[simp] theorem dilate_mk (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    dilate r ⟨x, t⟩ = ⟨r • x, r ^ 2 * t⟩ := rfl
@[simp] theorem dilate_one (p : ParabolicSpace n) : dilate 1 p = p := by ext <;> simp
@[simp] theorem dilate_zero (p : ParabolicSpace n) : dilate 0 p = 0 := by ext <;> simp
@[simp] theorem dilate_zero_right (r : ℝ) : dilate r (0 : ParabolicSpace n) = 0 := by ext <;> simp
/-- Multiplicative semigroup law $\delta_{r s} = \delta_r \circ \delta_s$. -/
theorem dilate_mul (r s : ℝ) (p : ParabolicSpace n) :
    dilate (r * s) p = dilate r (dilate s p) := by
  ext
  · simp [mul_smul]
  · simp [mul_pow, mul_assoc]
/-- Additivity of `dilate r` in the point argument. -/
theorem dilate_add (r : ℝ) (p q : ParabolicSpace n) :
    dilate r (p + q) = dilate r p + dilate r q := by ext <;> simp [smul_add, mul_add]
@[simp] theorem dilate_neg (r : ℝ) (p : ParabolicSpace n) :
    dilate r (-p) = -dilate r p := by ext <;> simp
/-- `dilate r` distributes over subtraction. -/
theorem dilate_sub (r : ℝ) (p q : ParabolicSpace n) :
    dilate r (p - q) = dilate r p - dilate r q := by ext <;> simp [smul_sub, mul_sub]
/-- `dilate r` commutes with scalar multiplication by `ℝ`. -/
theorem dilate_smul (r c : ℝ) (p : ParabolicSpace n) :
    dilate r (c • p) = c • dilate r p :=
  ParabolicSpace.ext (smul_comm r c p.x) (by dsimp; ring)
/-- Left-inverse cancellation $\delta_{r^{-1}}(\delta_r p) = p$ for $r \ne 0$. -/
theorem dilate_inv_cancel_left {r : ℝ} (hr : r ≠ 0) (p : ParabolicSpace n) :
    dilate r⁻¹ (dilate r p) = p := by rw [← dilate_mul, inv_mul_cancel₀ hr, dilate_one]
/-- Right-inverse cancellation $\delta_r(\delta_{r^{-1}} p) = p$ for $r \ne 0$. -/
theorem dilate_inv_cancel_right {r : ℝ} (hr : r ≠ 0) (p : ParabolicSpace n) :
    dilate r (dilate r⁻¹ p) = p := by rw [← dilate_mul, mul_inv_cancel₀ hr, dilate_one]
/-- Continuity of `dilate r` for every $r \in \mathbb{R}$. -/
@[fun_prop] theorem continuous_dilate (r : ℝ) : Continuous (dilate r : ParabolicSpace n → _) :=
  continuous_induced_rng.2
    ((continuous_x.const_smul r).prodMk (continuous_const.mul continuous_t))
/-- For $r \ne 0$, the parabolic dilation $\delta_r$ as a homeomorphism of $\mathbb{P}^n$. -/
noncomputable def dilateHomeomorph {r : ℝ} (hr : r ≠ 0) : ParabolicSpace n ≃ₜ ParabolicSpace n :=
  ⟨⟨dilate r, dilate r⁻¹, dilate_inv_cancel_left hr, dilate_inv_cancel_right hr⟩,
    continuous_dilate r, continuous_dilate r⁻¹⟩
@[simp] theorem dilateHomeomorph_apply {r : ℝ} (hr : r ≠ 0) (p : ParabolicSpace n) :
    dilateHomeomorph hr p = dilate r p := rfl
@[simp] theorem dilateHomeomorph_symm_apply {r : ℝ} (hr : r ≠ 0) (p : ParabolicSpace n) :
    (dilateHomeomorph hr).symm p = dilate r⁻¹ p := rfl

private lemma homNorm_dilate_abs (r : ℝ) (p : ParabolicSpace n) :
    (dilate r p).homNorm = |r| * p.homNorm := by
  rw [homNorm_def, dilate_x, dilate_t, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, abs_mul,
    abs_of_nonneg (sq_nonneg r), ← mul_add, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs,
    homNorm_def]
/-- Homogeneity of the parabolic gauge: $\|\delta_r p\| = r \|p\|$ for $r \ge 0$. -/
theorem homNorm_dilate {r : ℝ} (hr : 0 ≤ r) (p : ParabolicSpace n) :
    (dilate r p).homNorm = r * p.homNorm := by rw [homNorm_dilate_abs, abs_of_nonneg hr]
private lemma dist_dilate_abs (r : ℝ) (p q : ParabolicSpace n) :
    dist (dilate r p) (dilate r q) = |r| * dist p q := by
  rw [dist_eq, dist_eq, ← dilate_sub, homNorm_dilate_abs]
/-- Scaling of the parabolic distance for $r \ge 0$: $d(\delta_r p, \delta_r q) = r \, d(p, q)$. -/
theorem dist_dilate {r : ℝ} (hr : 0 ≤ r) (p q : ParabolicSpace n) :
    dist (dilate r p) (dilate r q) = r * dist p q := by rw [dist_dilate_abs, abs_of_nonneg hr]
/-- `dilate r` is Lipschitz with constant `Real.toNNReal |r|`. -/
theorem lipschitzWith_dilate (r : ℝ) :
    LipschitzWith (Real.toNNReal |r|) (dilate r : ParabolicSpace n → ParabolicSpace n) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    rw [Real.coe_toNNReal |r| (abs_nonneg r), dist_dilate_abs]

/-- Image of a closed ball under $\delta_r$ ($r > 0$). -/
theorem image_dilate_closedBall {r : ℝ} (hr : 0 < r) (p : ParabolicSpace n) (ρ : ℝ) :
    dilate r '' closedBall p ρ = closedBall (dilate r p) (r * ρ) := by
  ext q; refine ⟨?_, fun hq ↦ ⟨dilate r⁻¹ q, ?_, dilate_inv_cancel_right hr.ne' q⟩⟩
  · rintro ⟨u, hu, rfl⟩
    exact mem_closedBall.2 ((dist_dilate hr.le u p).trans_le
      (mul_le_mul_of_nonneg_left (mem_closedBall.1 hu) hr.le))
  · rw [mem_closedBall] at hq ⊢
    exact le_of_mul_le_mul_left ((dist_dilate hr.le _ p).symm.trans_le
      ((dilate_inv_cancel_right hr.ne' q).symm ▸ hq)) hr

/-- Image of an open ball under $\delta_r$ ($r > 0$). -/
theorem image_dilate_ball {r : ℝ} (hr : 0 < r) (p : ParabolicSpace n) (ρ : ℝ) :
    dilate r '' ball p ρ = ball (dilate r p) (r * ρ) := by
  ext q; refine ⟨?_, fun hq ↦ ⟨dilate r⁻¹ q, ?_, dilate_inv_cancel_right hr.ne' q⟩⟩
  · rintro ⟨u, hu, rfl⟩
    exact mem_ball.2 ((dist_dilate hr.le u p).trans_lt
      (mul_lt_mul_of_pos_left (mem_ball.1 hu) hr))
  · rw [mem_ball] at hq ⊢
    exact lt_of_mul_lt_mul_left ((dist_dilate hr.le _ p).symm.trans_lt
      ((dilate_inv_cancel_right hr.ne' q).symm ▸ hq)) hr.le

/-- Hausdorff measure scaling under $\delta_r$ ($s \ge 0$, $r > 0$):
$\mathcal{H}^s(\delta_r(A)) = r^s \mathcal{H}^s(A)$. -/
theorem hausdorffMeasure_image_dilate {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r)
    (A : Set (ParabolicSpace n)) :
    μH[s] (dilate r '' A) = ENNReal.ofReal (r ^ s) * μH[s] A := by
  have hle : ∀ {t : ℝ}, 0 < t → ∀ B : Set (ParabolicSpace n),
      μH[s] (dilate t '' B) ≤ ENNReal.ofReal (t ^ s) * μH[s] B := fun {t} ht B ↦ by
    have hlip := (lipschitzWith_dilate (n := n) t).hausdorffMeasure_image_le hs B
    have hcoe : ((Real.toNNReal |t| : ℝ≥0) : ℝ≥0∞) ^ s = ENNReal.ofReal (t ^ s) := by
      rw [abs_of_pos ht, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal t ht.le,
        ENNReal.ofReal_rpow_of_pos ht]
    rwa [hcoe] at hlip
  refine le_antisymm (hle hr A) ?_
  have hinv := hle (inv_pos.2 hr) (dilate r '' A)
  rw [show dilate r⁻¹ '' (dilate r '' A) = A by
    ext p; simp [← image_comp, dilate_inv_cancel_left hr.ne']] at hinv
  calc ENNReal.ofReal (r ^ s) * μH[s] A
      ≤ ENNReal.ofReal (r ^ s) * (ENNReal.ofReal (r⁻¹ ^ s) * μH[s] (dilate r '' A)) := by gcongr
    _ = ENNReal.ofReal ((r * r⁻¹) ^ s) * μH[s] (dilate r '' A) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le s),
          ← Real.mul_rpow hr.le (inv_nonneg.2 hr.le)]
    _ = μH[s] (dilate r '' A) := by
        rw [mul_inv_cancel₀ hr.ne', Real.one_rpow, ENNReal.ofReal_one, one_mul]

/-- Pushforward of Lebesgue `volume` on `ParabolicSpace n` under $\delta_r$ ($r > 0$):
$(\delta_r)_\# \mathrm{volume} = r^{-(n + 2)} \mathrm{volume}$. -/
theorem map_dilate_volume {r : ℝ} (hr : 0 < r) :
    Measure.map (dilate r) (volume : Measure (ParabolicSpace n)) =
      ENNReal.ofReal (r ^ (-(n + 2 : ℝ))) • volume := by
  have hx_map : Measure.map (r • ·) (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      ENNReal.ofReal ((r ^ n)⁻¹) • volume := by
    rw [Measure.map_addHaar_smul volume hr.ne', finrank_euclideanSpace_fin, abs_inv,
      abs_of_pos (pow_pos hr n)]
  have ht_map : Measure.map ((r ^ 2) • ·) (volume : Measure ℝ) =
      ENNReal.ofReal ((r ^ 2)⁻¹) • volume := by
    rw [Measure.map_addHaar_smul volume (pow_pos hr 2).ne', Module.finrank_self, pow_one, abs_inv,
      abs_of_pos (pow_pos hr 2)]
  have hsig_x : SigmaFinite (ENNReal.ofReal ((r ^ n)⁻¹) •
      (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
    hx_map ▸ ((Homeomorph.smul (Units.mk0 r hr.ne')).toMeasurableEquiv.sigmaFinite_map)
  have hsig_t : SigmaFinite (ENNReal.ofReal ((r ^ 2)⁻¹) • (volume : Measure ℝ)) :=
    ht_map ▸ ((Homeomorph.smul (Units.mk0 (r ^ 2) (pow_pos hr 2).ne')).toMeasurableEquiv
      |>.sigmaFinite_map)
  have hprod_smul :
      (ENNReal.ofReal ((r ^ n)⁻¹) • (volume : Measure (EuclideanSpace ℝ (Fin n)))).prod
        (ENNReal.ofReal ((r ^ 2)⁻¹) • (volume : Measure ℝ)) =
      (ENNReal.ofReal ((r ^ n)⁻¹) * ENNReal.ofReal ((r ^ 2)⁻¹)) •
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod volume) :=
    Measure.prod_eq fun s u _ _ ↦ by
      simp only [smul_apply, smul_eq_mul, Measure.prod_prod]; ring
  have hcomp : (dilate r : ParabolicSpace n → ParabolicSpace n) ∘ measurableEquivProd.symm =
      measurableEquivProd.symm ∘ Prod.map (r • ·) ((r ^ 2) • ·) := by
    ext ⟨x, t⟩ <;> simp [dilate_def, smul_eq_mul]
  change Measure.map (dilate r) (Measure.map measurableEquivProd.symm volume) =
    ENNReal.ofReal (r ^ (-(n + 2 : ℝ))) • Measure.map measurableEquivProd.symm volume
  rw [Measure.map_map (continuous_dilate r).measurable measurableEquivProd.symm.measurable, hcomp,
    ← Measure.map_map measurableEquivProd.symm.measurable
      ((measurable_const_smul r).prodMap (measurable_const_smul (r ^ 2))),
    Measure.volume_eq_prod, ← Measure.map_prod_map _ _ (measurable_const_smul r)
      (measurable_const_smul (r ^ 2)), hx_map, ht_map, hprod_smul,
    Measure.map_smul _ measurableEquivProd.symm.measurable.aemeasurable,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [← mul_inv, ← pow_add, ← Real.rpow_natCast r (n + 2), ← Real.rpow_neg hr.le]
  push_cast; rfl

/-- Exact Lebesgue volume scaling of arbitrary subsets under $\delta_r$ ($r > 0$). -/
theorem volume_image_dilate {r : ℝ} (hr : 0 < r) (A : Set (ParabolicSpace n)) :
    (volume : Measure (ParabolicSpace n)) (dilate r '' A) =
      ENNReal.ofReal (r ^ (n + 2)) * volume A := by
  let e : ParabolicSpace n ≃ᵐ ParabolicSpace n := (dilateHomeomorph hr.ne').toMeasurableEquiv
  have hmap : Measure.map e.symm (volume : Measure (ParabolicSpace n)) =
      ENNReal.ofReal (r ^ (n + 2)) • volume := by
    change Measure.map (dilate r⁻¹) volume = _
    rw [map_dilate_volume (inv_pos.2 hr)]; congr 2
    rw [Real.inv_rpow hr.le, Real.rpow_neg hr.le, inv_inv]
    exact_mod_cast Real.rpow_natCast r (n + 2)
  change (volume : Measure (ParabolicSpace n)) (e '' A) = _
  rw [e.image_eq_preimage_symm A, ← MeasurableEquiv.map_apply, hmap, smul_apply, smul_eq_mul]

/-- Exact Lebesgue volume of a parabolic closed ball ($r \ge 0$):
$\mathrm{volume}(B(p, r)) = r^{n + 2} \, \mathrm{volume}(B(0, 1))$. -/
theorem volume_closedBall_eq (p : ParabolicSpace n) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (ParabolicSpace n)) (closedBall p r) =
      ENNReal.ofReal (r ^ (n + 2)) * volume (closedBall (0 : ParabolicSpace n) 1) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [closedBall_zero, zero_pow (by positivity), ENNReal.ofReal_zero, zero_mul]
    have hsub : ({p} : Set (ParabolicSpace n)) ⊆ toProd ⁻¹' ({p.x} ×ˢ {p.t}) :=
      fun q hq ↦ by rw [mem_singleton_iff.1 hq]; exact ⟨rfl, rfl⟩
    exact le_antisymm ((measure_mono hsub).trans_eq
      (by rw [volume_preimage_toProd_prod, Real.volume_singleton, mul_zero])) zero_le
  · have hball : closedBall p r = (p + ·) '' (dilate r '' closedBall 0 1) := by
      rw [image_dilate_closedBall hr_pos 0 1, dilate_zero_right, mul_one]
      ext q; simp [mem_closedBall, dist_eq, neg_add_eq_sub]
    have himg : (p + ·) '' (dilate r '' closedBall 0 1) =
        (-p + ·) ⁻¹' (dilate r '' closedBall 0 1) := by ext q; simp [neg_add_eq_sub]
    rw [hball, himg, measure_preimage_add, volume_image_dilate hr_pos]

/-- The parabolic unit closed ball has strictly positive Lebesgue measure. -/
theorem volume_closedBall_zero_one_pos (n : ℕ) :
    0 < (volume : Measure (ParabolicSpace n)) (closedBall 0 1) := by
  refine lt_of_lt_of_le ?_
    (measure_mono (prod_subset_closedBall (0 : ParabolicSpace n) zero_le_one))
  rw [volume_preimage_toProd_prod, zero_x, zero_t]
  exact ENNReal.mul_pos (measure_closedBall_pos volume _ (by positivity)).ne'
    (measure_closedBall_pos volume (0 : ℝ) (by positivity)).ne'

/-- The parabolic unit closed ball has finite Lebesgue measure. -/
theorem volume_closedBall_zero_one_lt_top (n : ℕ) :
    (volume : Measure (ParabolicSpace n)) (closedBall 0 1) < ⊤ :=
  (isCompact_closedBall (0 : ParabolicSpace n) 1).measure_lt_top

/-- Volume of the parabolic unit closed ball as a positive `ℝ≥0` constant. -/
noncomputable def unitBallVolumeNNReal (n : ℕ) : ℝ≥0 :=
  ((volume : Measure (ParabolicSpace n)) (closedBall 0 1)).toNNReal

/-- Strict positivity of `unitBallVolumeNNReal n`. -/
theorem unitBallVolumeNNReal_pos (n : ℕ) : 0 < unitBallVolumeNNReal n :=
  ENNReal.toNNReal_pos (volume_closedBall_zero_one_pos n).ne'
    (volume_closedBall_zero_one_lt_top n).ne

@[simp] theorem coe_unitBallVolumeNNReal (n : ℕ) :
    (unitBallVolumeNNReal n : ℝ≥0∞) = (volume : Measure (ParabolicSpace n)) (closedBall 0 1) :=
  ENNReal.coe_toNNReal (volume_closedBall_zero_one_lt_top n).ne

/-- Lebesgue `volume` on `ParabolicSpace n` is Ahlfors $(n + 2)$-regular with both lower and upper
constant equal to `unitBallVolumeNNReal n`. -/
theorem isAhlforsRegularWith_volume (n : ℕ) :
    IsAhlforsRegularWith (n + 2 : ℝ) (unitBallVolumeNNReal n) (unitBallVolumeNNReal n)
      (volume : Measure (ParabolicSpace n)) := by
  have heq : ∀ (p : ParabolicSpace n) {r : ℝ}, 0 < r →
      (volume : Measure (ParabolicSpace n)) (closedBall p r) =
        (unitBallVolumeNNReal n : ℝ≥0∞) * ENNReal.ofReal r ^ (n + 2 : ℝ) := fun p {r} hr ↦ by
    have hrpow : (r ^ (n + 2) : ℝ) = r ^ (n + 2 : ℝ) := by
      exact_mod_cast (Real.rpow_natCast r (n + 2)).symm
    rw [volume_closedBall_eq p hr.le, coe_unitBallVolumeNNReal, mul_comm, hrpow,
      ← ENNReal.ofReal_rpow_of_pos hr]
  exact ⟨⟨unitBallVolumeNNReal_pos n, fun p _ hr _ ↦ (heq p hr).symm.le⟩,
    ⟨unitBallVolumeNNReal_pos n, fun p _ hr ↦ (heq p hr).le⟩⟩

/-- Qualitative Ahlfors $(n + 2)$-regularity typeclass instance for `volume` on
`ParabolicSpace n`. -/
instance instIsAhlforsRegularVolume (n : ℕ) :
    IsAhlforsRegular (n + 2 : ℝ) (volume : Measure (ParabolicSpace n)) :=
  (isAhlforsRegularWith_volume n).isAhlforsRegular

/-- The Hausdorff dimension of $\mathbb{P}^n$ is $n + 2$. -/
@[simp] theorem dimH_univ (n : ℕ) : dimH (univ : Set (ParabolicSpace n)) = (n + 2 : ℝ≥0∞) := by
  refine (IsAhlforsRegular.dimH_univ_eq (volume : Measure (ParabolicSpace n))
    (Q := (n + 2 : ℝ)) (by positivity) (Or.inl (by simp))).trans ?_
  rw [ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_two, ENNReal.ofReal_natCast,
    ENNReal.ofReal_ofNat]

/-- Positivity of $\mathcal{H}^{n+2}(B(0, 1))$ in `ParabolicSpace n`. -/
theorem hausdorffMeasure_closedBall_pos (n : ℕ) :
    0 < μH[(n + 2 : ℝ)] (closedBall (0 : ParabolicSpace n) 1) := by
  have hbounds := (isAhlforsRegularWith_volume n).hausdorffMeasure_bounds_of_ediam_pos
    (by positivity) (by simp) (closedBall (0 : ParabolicSpace n) 1)
  by_contra hle
  have hzero : μH[(n + 2 : ℝ)] (closedBall (0 : ParabolicSpace n) 1) = 0 :=
    nonpos_iff_eq_zero.1 (not_lt.1 hle)
  exact (volume_closedBall_zero_one_pos n).not_ge (by simpa [hzero] using hbounds.2)

/-- Finiteness of $\mathcal{H}^{n+2}(B(0, 1))$ in `ParabolicSpace n`. -/
theorem hausdorffMeasure_closedBall_lt_top (n : ℕ) :
    μH[(n + 2 : ℝ)] (closedBall (0 : ParabolicSpace n) 1) < ⊤ := by
  have hbounds := (isAhlforsRegularWith_volume n).hausdorffMeasure_bounds_of_ediam_pos
    (by positivity) (by simp) (closedBall (0 : ParabolicSpace n) 1)
  have hc0 : (2 : ℝ≥0∞) ^ (-(n + 2 : ℝ)) * (unitBallVolumeNNReal n : ℝ≥0∞) ≠ 0 :=
    mul_ne_zero (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne'
      (ENNReal.coe_ne_zero.2 (unitBallVolumeNNReal_pos n).ne')
  by_contra hge
  rw [top_unique (not_lt.1 hge), ENNReal.mul_top hc0] at hbounds
  exact (volume_closedBall_zero_one_lt_top n).not_ge hbounds.1

/-- Combined positivity and finiteness $0 < \mathcal{H}^{n+2}(B(0, 1)) < \infty$. -/
theorem hausdorffMeasure_closedBall_pos_and_lt_top (n : ℕ) :
    0 < μH[(n + 2 : ℝ)] (closedBall (0 : ParabolicSpace n) 1) ∧
      μH[(n + 2 : ℝ)] (closedBall (0 : ParabolicSpace n) 1) < ⊤ :=
  ⟨hausdorffMeasure_closedBall_pos n, hausdorffMeasure_closedBall_lt_top n⟩

/-- Scaling of $s$-dimensional parabolic Hausdorff measure on closed balls ($s \ge 0$, $r > 0$). -/
theorem hausdorffMeasure_closedBall_eq {s : ℝ} (hs : 0 ≤ s) (p : ParabolicSpace n) {r : ℝ}
    (hr : 0 < r) :
    μH[s] (closedBall p r) =
      ENNReal.ofReal (r ^ s) * μH[s] (closedBall (0 : ParabolicSpace n) 1) := by
  have hball : closedBall p r = (p + ·) '' (dilate r '' closedBall 0 1) := by
    rw [image_dilate_closedBall hr 0 1, dilate_zero_right, mul_one]
    ext q; simp [mem_closedBall, dist_eq, neg_add_eq_sub]
  have hiso : Isometry (p + · : ParabolicSpace n → ParabolicSpace n) :=
    Isometry.of_dist_eq fun u v ↦ dist_add_left p u v
  rw [hball, hiso.hausdorffMeasure_image (Or.inl hs), hausdorffMeasure_image_dilate hs hr]

/-- The parabolic blow-up map $T_{a, r}(p) = \delta_{r^{-1}}(p - a)$ centered at $a \in
\mathbb{P}^n$ at scale $r$. -/
noncomputable def blowUp (a : ParabolicSpace n) (r : ℝ) (p : ParabolicSpace n) :
    ParabolicSpace n := dilate r⁻¹ (p - a)
/-- Explicit unfolding formula for `ParabolicSpace.blowUp`. -/
theorem blowUp_def (a : ParabolicSpace n) (r : ℝ) (p : ParabolicSpace n) :
    blowUp a r p = dilate r⁻¹ (p - a) := rfl
@[simp] theorem blowUp_x (a : ParabolicSpace n) (r : ℝ) (p : ParabolicSpace n) :
    (blowUp a r p).x = r⁻¹ • (p.x - a.x) := rfl
@[simp] theorem blowUp_t (a : ParabolicSpace n) (r : ℝ) (p : ParabolicSpace n) :
    (blowUp a r p).t = (r⁻¹) ^ 2 * (p.t - a.t) := rfl
@[simp] theorem blowUp_self (a : ParabolicSpace n) (r : ℝ) : blowUp a r a = 0 := by
  simp [blowUp_def]
@[simp] theorem blowUp_zero_left (r : ℝ) (p : ParabolicSpace n) :
    blowUp 0 r p = dilate r⁻¹ p := by simp [blowUp_def]
/-- At the origin and unit scale, `blowUp 0 1` is the identity on `ParabolicSpace n`. -/
theorem blowUp_zero_one (p : ParabolicSpace n) : blowUp 0 1 p = p := by simp
/-- Right-inverse identity $a + \delta_r(T_{a, r}(p)) = p$ for $r \ne 0$. -/
theorem add_dilate_blowUp {r : ℝ} (hr : r ≠ 0) (a p : ParabolicSpace n) :
    a + dilate r (blowUp a r p) = p := by
  rw [blowUp_def, dilate_inv_cancel_right hr, add_sub_cancel]
/-- Left-inverse identity $T_{a, r}(a + \delta_r q) = q$ for $r \ne 0$. -/
theorem blowUp_add_dilate {r : ℝ} (hr : r ≠ 0) (a q : ParabolicSpace n) :
    blowUp a r (a + dilate r q) = q := by
  rw [blowUp_def, add_sub_cancel_left, dilate_inv_cancel_left hr]
/-- Metric scaling of `blowUp` for $r > 0$: $d(T_{a, r}(p), T_{a, r}(q)) = r^{-1} d(p, q)$. -/
theorem dist_blowUp (a : ParabolicSpace n) {r : ℝ} (hr : 0 < r) (p q : ParabolicSpace n) :
    dist (blowUp a r p) (blowUp a r q) = r⁻¹ * dist p q := by
  rw [blowUp_def, blowUp_def, dist_dilate (inv_nonneg.2 hr.le), dist_eq, dist_eq,
    sub_sub_sub_cancel_right]
/-- Continuity of `blowUp a r` on `ParabolicSpace n` for all $r \in \mathbb{R}$. -/
@[fun_prop] theorem continuous_blowUp (a : ParabolicSpace n) (r : ℝ) : Continuous (blowUp a r) :=
  (continuous_dilate r⁻¹).comp (continuous_id.sub continuous_const)
/-- `blowUp a r` blows up the closed ball $B(a, r)$ ($r > 0$) onto the unit closed ball
$B(0, 1)$. -/
theorem blowUp_closedBall (a : ParabolicSpace n) {r : ℝ} (hr : 0 < r) :
    blowUp a r '' closedBall a r = closedBall (0 : ParabolicSpace n) 1 := by
  ext q; refine ⟨?_, fun hq ↦ ⟨a + dilate r q, ?_, blowUp_add_dilate hr.ne' a q⟩⟩
  · rintro ⟨p, hp, rfl⟩
    rw [mem_closedBall, dist_zero_right, blowUp_def, homNorm_dilate (inv_nonneg.2 hr.le)]
    exact (inv_mul_le_iff₀ hr).2 ((mul_one r).symm ▸ mem_closedBall.1 hp)
  · rw [mem_closedBall, dist_eq, add_sub_cancel_left, homNorm_dilate hr.le]
    simpa [mem_closedBall] using mul_le_mul_of_nonneg_left (mem_closedBall.1 hq) hr.le
/-- `blowUp a r` blows up the open ball $U(a, r)$ ($r > 0$) onto the unit open ball $U(0, 1)$. -/
theorem blowUp_ball (a : ParabolicSpace n) {r : ℝ} (hr : 0 < r) :
    blowUp a r '' ball a r = ball (0 : ParabolicSpace n) 1 := by
  ext q; refine ⟨?_, fun hq ↦ ⟨a + dilate r q, ?_, blowUp_add_dilate hr.ne' a q⟩⟩
  · rintro ⟨p, hp, rfl⟩
    rw [mem_ball, dist_zero_right, blowUp_def, homNorm_dilate (inv_nonneg.2 hr.le)]
    exact (inv_mul_lt_iff₀ hr).2 ((mul_one r).symm ▸ mem_ball.1 hp)
  · rw [mem_ball, dist_eq, add_sub_cancel_left, homNorm_dilate hr.le]
    simpa [mem_ball] using mul_lt_mul_of_pos_left (mem_ball.1 hq) hr
/-- Preimage of a closed ball $B(q, \rho)$ under `blowUp a r` ($r > 0$). -/
theorem preimage_blowUp_closedBall (a : ParabolicSpace n) {r : ℝ} (hr : 0 < r)
    (q : ParabolicSpace n) (ρ : ℝ) :
    blowUp a r ⁻¹' closedBall q ρ = closedBall (a + dilate r q) (r * ρ) := by
  ext p
  rw [mem_preimage, mem_closedBall, mem_closedBall, ← blowUp_add_dilate hr.ne' a q,
    dist_blowUp a hr, blowUp_add_dilate hr.ne', inv_mul_le_iff₀ hr]
end DilationsAndBlowUp

end ParabolicSpace

end Papers.arxiv_2103_16401
