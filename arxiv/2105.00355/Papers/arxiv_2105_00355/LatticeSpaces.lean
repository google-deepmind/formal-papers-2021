module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nelson Faustino, "On fractional
   semidiscrete Dirac operators of L\'evy-Leblond type", arXiv:2105.00355,
   https://arxiv.org/abs/2105.00355, DOI: https://doi.org/10.1002/mana.202100234. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2105_00355.CliffordWitt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Algebra.Module.ZLattice.Summable

/-!
# Scaled Lattice Spaces and Discrete Schwartz Topology

Scaled spatial lattice $h\mathbb{Z}^n \subset \mathbb{R}^n$, weighted Hilbert space
$\ell_2(h\mathbb{Z}^n; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})$ with Clifford pairing
$\langle \cdot, \cdot \rangle_h$, and discrete Schwartz class $\mathcal{S}(h\mathbb{Z}^n; E)$ with
`SeminormFamily` topology and $\ell_2$ density from Sections 2.1, 2.2, and 5.2 of Nelson Faustino,
*On fractional semidiscrete Dirac operators of Lévy-Leblond type* (`arXiv:2105.00355v2`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_00355.latticeSubgroup`, `latticePoint`, `latticeStep`, `latticeEquiv`:
  scaled lattice $h\mathbb{Z}^n \le \mathbb{R}^n$, coordinate steps $h\mathbf{e}_j$, and
  isomorphism $\mathbb{Z}^n \simeq_+ h\mathbb{Z}^n$ for $h > 0$.
* `Papers.arxiv_2105_00355.latticeMeasure`, `L2Lattice`, `lpInner`: weighted counting measure
  $h^n \#$, weighted $\ell_2(h\mathbb{Z}^n; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})$, and
  Clifford pairing $\langle \Phi, \Psi \rangle_h$.
* `Papers.arxiv_2105_00355.SchwartzLattice`, `schwartzLatticeSeminorm`,
  `schwartzLattice_withSeminorms`, `schwartzToL2Lattice`, `denseRange_schwartzToL2Lattice`:
  discrete Schwartz space $\mathcal{S}(h\mathbb{Z}^n; E)$, Fréchet topology, and $\ell_2$ density.

## Source correspondence

* Section 2.1 (`LevyLeblond_Preprint.tex:276-285`): `latticeSubgroup`, `latticePoint`,
  `latticeStep`, `latticeEquiv`.
* Section 2.2 & 5.2 (`LevyLeblond_Preprint.tex:332-338,1037`): `L2Lattice`, `lpInner`,
  `SchwartzLattice`, `schwartzLatticeSeminorm`, `schwartzToL2Lattice`,
  `denseRange_schwartzToL2Lattice`.

## Formalization Notes

None.
-/

public section
open scoped ComplexConjugate Topology ENNReal NNReal
namespace Papers.arxiv_2105_00355

open MeasureTheory Filter

private abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev ClN (n : ℕ) := ClComplex n n

/-! ### 1. Scaled Lattice $h\mathbb{Z}^n \subset \mathbb{R}^n$ -/

/-- Scaled spatial lattice subgroup $h\mathbb{Z}^n \subset \mathbb{R}^n$. -/
def latticeSubgroup (n : ℕ) (h : ℝ) : AddSubgroup (EuclideanSpace ℝ (Fin n)) where
  carrier := {x | ∀ j : Fin n, ∃ k : ℤ, x.ofLp j = h * (k : ℝ)}
  zero_mem' _ := ⟨0, by simp⟩
  add_mem' hx hy j := let ⟨kx, hkx⟩ := hx j; let ⟨ky, hky⟩ := hy j
    ⟨kx + ky, by simp [hkx, hky, Int.cast_add, mul_add]⟩
  neg_mem' hx j := let ⟨kx, hkx⟩ := hx j; ⟨-kx, by simp [hkx, Int.cast_neg, mul_neg]⟩

@[simp, grind =] theorem mem_latticeSubgroup_iff {n : ℕ} {h : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ latticeSubgroup n h ↔ ∀ j : Fin n, ∃ k : ℤ, x.ofLp j = h * (k : ℝ) := by rfl

/-- Lattice point $hk \in h\mathbb{Z}^n$ associated with $k \in \mathbb{Z}^n$. -/
def latticePoint (n : ℕ) (h : ℝ) (k : Fin n → ℤ) : latticeSubgroup n h :=
  ⟨WithLp.toLp 2 (fun j ↦ h * (k j : ℝ)), fun j ↦ ⟨k j, rfl⟩⟩

@[simp, grind =] theorem latticePoint_ofLp (n : ℕ) (h : ℝ) (k : Fin n → ℤ) (j : Fin n) :
    ((latticePoint n h k : EuclideanSpace ℝ (Fin n)).ofLp j) = h * (k j : ℝ) := by rfl

/-- Elementary lattice shift vector $h\mathbf{e}_j \in h\mathbb{Z}^n$ in direction $j$. -/
def latticeStep (n : ℕ) (h : ℝ) (j : Fin n) : latticeSubgroup n h :=
  latticePoint n h (Pi.single j 1)

/-- Unfolding equation for `latticeStep`. -/
theorem latticeStep_def (n : ℕ) (h : ℝ) (j : Fin n) :
    latticeStep n h j = latticePoint n h (Pi.single j 1) := by rfl

@[simp, grind =] theorem latticeStep_ofLp (n : ℕ) (h : ℝ) (j i : Fin n) :
    ((latticeStep n h j : EuclideanSpace ℝ (Fin n)).ofLp i) = if i = j then h else 0 := by
  rw [latticeStep_def, latticePoint_ofLp, Pi.single_apply]; split_ifs <;> simp

private theorem latticePoint_surjective (n : ℕ) (h : ℝ) :
    Function.Surjective (latticePoint n h) := fun x ↦ by
  choose k hk using x.2; refine ⟨k, Subtype.ext (PiLp.ext fun j ↦ ?_)⟩
  change (latticePoint n h k : Rn n).ofLp j = (x : Rn n).ofLp j; rw [latticePoint_ofLp, hk j]

/-- Additive group isomorphism $\mathbb{Z}^n \simeq_+ h\mathbb{Z}^n$ for $h > 0$. -/
noncomputable def latticeEquiv (n : ℕ) {h : ℝ} (hh : 0 < h) :
    (Fin n → ℤ) ≃+ latticeSubgroup n h :=
  AddEquiv.ofBijective
    ({ toFun := latticePoint n h
       map_zero' := Subtype.ext <| PiLp.ext fun _ ↦ by simp [latticePoint]
       map_add' := fun _ _ ↦ Subtype.ext <| PiLp.ext fun _ ↦ by simp [latticePoint, mul_add] } :
      (Fin n → ℤ) →+ latticeSubgroup n h)
    ⟨fun _ _ hk ↦ funext fun j ↦ Int.cast_injective <| mul_left_cancel₀ hh.ne' <|
      congrArg (fun x : latticeSubgroup n h ↦ (x : Rn n).ofLp j) hk,
     latticePoint_surjective n h⟩

@[simp, grind =] theorem latticeEquiv_apply (n : ℕ) {h : ℝ} (hh : 0 < h) (k : Fin n → ℤ) :
    latticeEquiv n hh k = latticePoint n h k := by rfl

/-- Multiplication by $h$ recovers the $j$-th coordinate from `(latticeEquiv n hh).symm`. -/
theorem mul_latticeEquiv_symm (n : ℕ) {h : ℝ} (hh : 0 < h)
    (x : latticeSubgroup n h) (j : Fin n) :
    h * (((latticeEquiv n hh).symm x j : ℤ) : ℝ) = (x : EuclideanSpace ℝ (Fin n)).ofLp j := by
  have h2 := congrArg (fun y : latticeSubgroup n h ↦ (y : Rn n).ofLp j)
    ((latticeEquiv n hh).apply_symm_apply x)
  dsimp only at h2; rwa [latticeEquiv_apply, latticePoint_ofLp] at h2

@[simp, grind =] theorem latticeEquiv_symm_ofLp (n : ℕ) {h : ℝ} (hh : 0 < h)
    (x : latticeSubgroup n h) (j : Fin n) :
    (((latticeEquiv n hh).symm x j : ℤ) : ℝ) = (x : EuclideanSpace ℝ (Fin n)).ofLp j / h := by
  rw [eq_div_iff hh.ne', mul_comm, mul_latticeEquiv_symm]

/-- The scaled lattice $h\mathbb{Z}^n$ is countable for all $n$ and $h$. -/
scoped instance instCountableLatticeSubgroup (n : ℕ) (h : ℝ) : Countable (latticeSubgroup n h) :=
  (latticePoint_surjective n h).countable

/-- The scaled lattice $h\mathbb{Z}^n$ carries the discrete subspace topology for all $h$. -/
scoped instance instDiscreteTopologyLatticeSubgroup (n : ℕ) (h : ℝ) :
    DiscreteTopology (latticeSubgroup n h) := by
  rcases eq_or_ne h 0 with rfl | hh
  · have : Subsingleton (latticeSubgroup n 0) := ⟨fun x y ↦ Subtype.ext <| PiLp.ext fun j ↦ by
      obtain ⟨_, hkx⟩ := x.2 j; obtain ⟨_, hky⟩ := y.2 j
      change (x : Rn n).ofLp j = (y : Rn n).ofLp j; simp [hkx, hky]⟩
    infer_instance
  · rw [discreteTopology_iff_forall_isOpen]; intro S; rw [isOpen_induced_iff]
    refine ⟨⋃ x ∈ S, Metric.ball (x : Rn n) |h|, isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball, ?_⟩
    ext y; simp only [Set.mem_preimage, Set.mem_iUnion, Metric.mem_ball]
    refine ⟨fun ⟨x, hxS, hdist⟩ ↦ ?_, fun hyS ↦ ⟨y, hyS, by simp [abs_pos.mpr hh]⟩⟩
    suffices y = x from this ▸ hxS
    refine Subtype.ext <| PiLp.ext fun j ↦ ?_; change (y : Rn n).ofLp j = (x : Rn n).ofLp j
    obtain ⟨ky, hky⟩ := y.2 j; obtain ⟨kx, hkx⟩ := x.2 j
    have hcoord : |(y : Rn n).ofLp j - (x : Rn n).ofLp j| ≤ dist (y : Rn n) (x : Rn n) := by
      simpa [Real.norm_eq_abs, dist_eq_norm] using PiLp.norm_apply_le ((y : Rn n) - (x : Rn n)) j
    have hlt : |h| * |((ky - kx : ℤ) : ℝ)| < |h| := by
      rw [← abs_mul, show h * ((ky - kx : ℤ) : ℝ) = (y : Rn n).ofLp j - (x : Rn n).ofLp j by
        rw [hky, hkx, Int.cast_sub, mul_sub]]; exact hcoord.trans_lt hdist
    have hk0 : ky - kx = 0 := by
      exact_mod_cast Int.abs_lt_one_iff.mp (by exact_mod_cast (by nlinarith [abs_pos.mpr hh] :
        |((ky - kx : ℤ) : ℝ)| < 1))
    rw [hky, hkx, sub_eq_zero.mp hk0]

/-- Every subset of $h\mathbb{Z}^n$ is measurable in the subspace Borel $\sigma$-algebra. -/
scoped instance instDiscreteMeasurableSpaceLatticeSubgroup (n : ℕ) (h : ℝ) :
    DiscreteMeasurableSpace (latticeSubgroup n h) :=
  have : MeasurableSingletonClass (latticeSubgroup n h) :=
    ⟨fun x ↦ (isClosed_discrete ({x} : Set (latticeSubgroup n h))).measurableSet⟩
  inferInstance

/-! ### 2. Weighted $\ell_2$ Lattice Space and Clifford Pairing `lpInner` -/

private abbrev Lat (n : ℕ) (h : ℝ) := latticeSubgroup n h

/-- Real scalar action on `ClComplex p q` coincides with complex scalar action via coercion. -/
theorem clComplex_real_smul {p q : ℕ} (r : ℝ) (a : ClComplex p q) : r • a = (r : ℂ) • a := by
  simpa [Complex.real_smul] using (smul_assoc r (1 : ℂ) a).symm

/-- Weighted counting measure $h^n \#$ on the lattice $h\mathbb{Z}^n$. -/
noncomputable def latticeMeasure (n : ℕ) (h : ℝ) : Measure (latticeSubgroup n h) :=
  ENNReal.ofReal (h ^ n) • Measure.count

/-- Unfolding equation for `latticeMeasure`. -/
theorem latticeMeasure_def (n : ℕ) (h : ℝ) :
    latticeMeasure n h = ENNReal.ofReal (h ^ n) • Measure.count := by rfl

@[simp, grind =] theorem latticeMeasure_singleton (n : ℕ) (h : ℝ) (x : latticeSubgroup n h) :
    latticeMeasure n h {x} = ENNReal.ofReal (h ^ n) := by
  rw [latticeMeasure_def, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]

/-- Weighted Hilbert space $\ell_2(h\mathbb{Z}^n; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})$. -/
abbrev L2Lattice (n : ℕ) (h : ℝ) : Type := MeasureTheory.Lp (ClComplex n n) 2 (latticeMeasure n h)

/-- Almost-everywhere equality for `latticeMeasure n h` ($h > 0$) is pointwise equality. -/
theorem ae_eq_latticeMeasure_iff {n : ℕ} {h : ℝ} (hh : 0 < h) {E : Type*}
    {f g : latticeSubgroup n h → E} : (f =ᵐ[latticeMeasure n h] g) ↔ ∀ x, f x = g x := by
  rw [Filter.EventuallyEq, ae_iff]
  refine ⟨fun h0 x ↦ by_contra fun hx ↦ ?_, fun hall ↦ ?_⟩
  · have hle := measure_mono (μ := latticeMeasure n h)
      (Set.singleton_subset_iff.mpr (show x ∈ {y | ¬f y = g y} from hx))
    rw [latticeMeasure_singleton, h0, nonpos_iff_eq_zero] at hle
    exact ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hh n) hle
  · rw [show {x : Lat n h | ¬f x = g x} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hx (hall x), measure_empty]

/-- Pointwise extensionality for `L2Lattice n h` when $h > 0$. -/
theorem L2Lattice.ext_iff {n : ℕ} {h : ℝ} (hh : 0 < h) {f g : L2Lattice n h} :
    f = g ↔ ∀ x : latticeSubgroup n h, (f : latticeSubgroup n h → ClComplex n n) x =
      (g : latticeSubgroup n h → ClComplex n n) x := by
  rw [Lp.ext_iff, ae_eq_latticeMeasure_iff hh]

/-- Pointwise evaluation of `MemLp.toLp` on `latticeMeasure n h` when $h > 0$. -/
theorem L2Lattice.coeFn_toLp_apply {n : ℕ} {h : ℝ} (hh : 0 < h)
    {Φ : latticeSubgroup n h → ClComplex n n} (hΦ : MemLp Φ 2 (latticeMeasure n h))
    (x : latticeSubgroup n h) :
    (hΦ.toLp Φ : latticeSubgroup n h → ClComplex n n) x = Φ x :=
  (ae_eq_latticeMeasure_iff hh).mp (MemLp.coeFn_toLp hΦ) x

private theorem integrable_latticeMeasure_iff {n : ℕ} {h : ℝ} (hh : 0 < h) {E : Type*}
    [NormedAddCommGroup E] {Φ : Lat n h → E} :
    Integrable Φ (latticeMeasure n h) ↔ Summable (fun x ↦ ‖Φ x‖) := by
  rw [latticeMeasure_def, integrable_smul_measure
    (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hh n)) ENNReal.ofReal_ne_top, integrable_count_iff]

private theorem integral_latticeMeasure_eq_tsum {n : ℕ} {h : ℝ} (hh : 0 < h) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {Φ : Lat n h → E}
    (hΦ : Summable (fun x ↦ ‖Φ x‖)) :
    ∫ x, Φ x ∂latticeMeasure n h = (h ^ n : ℝ) • ∑' x : Lat n h, Φ x := by
  rw [integral_countable ((integrable_latticeMeasure_iff hh).mpr hΦ),
    ← hΦ.of_norm.tsum_const_smul (h ^ n)]
  congr 1 with x
  rw [measureReal_def, latticeMeasure_singleton, ENNReal.toReal_ofReal (pow_nonneg hh.le n)]

/-- Characterization of `MemLp Φ 2 (latticeMeasure n h)` via square-summability when $h > 0$. -/
theorem memLp_two_latticeMeasure_iff_summable {n : ℕ} {h : ℝ} (hh : 0 < h) {E : Type*}
    [NormedAddCommGroup E] {Φ : latticeSubgroup n h → E} :
    MemLp Φ 2 (latticeMeasure n h) ↔ Summable (fun x : latticeSubgroup n h ↦ ‖Φ x‖ ^ 2) := by
  rw [memLp_two_iff_integrable_sq_norm AEStronglyMeasurable.of_discrete,
    integrable_latticeMeasure_iff hh]
  exact summable_congr fun x ↦ Real.norm_of_nonneg (sq_nonneg _)

/-- Every element of `L2Lattice n h` ($h > 0$) has square-summable pointwise norms. -/
theorem L2Lattice.summable_norm_sq {n : ℕ} {h : ℝ} (hh : 0 < h) (f : L2Lattice n h) :
    Summable (fun x : latticeSubgroup n h ↦
      ‖(f : latticeSubgroup n h → ClComplex n n) x‖ ^ 2) :=
  (memLp_two_latticeMeasure_iff_summable hh).mp (Lp.memLp f)

/-- Right Clifford multiplication as a continuous $\mathbb{C}$-linear map. -/
noncomputable def clMulRightCLM {p q : ℕ} (b : ClComplex p q) :
    ClComplex p q →L[ℂ] ClComplex p q :=
  (LinearMap.mulRight ℂ b).mkContinuousOfExistsBound ⟨Real.sqrt (2 ^ (p + q)) * ‖b‖, fun x ↦ by
    simpa [LinearMap.mulRight_apply, mul_right_comm] using norm_mul_le x b⟩

@[simp, grind =] theorem clMulRightCLM_apply {p q : ℕ} (b x : ClComplex p q) :
    clMulRightCLM b x = x * b := by rfl

/-- Left Clifford multiplication as a continuous $\mathbb{C}$-linear map. -/
noncomputable def clMulLeftCLM {p q : ℕ} (b : ClComplex p q) :
    ClComplex p q →L[ℂ] ClComplex p q :=
  (LinearMap.mulLeft ℂ b).mkContinuousOfExistsBound
    ⟨Real.sqrt (2 ^ (p + q)) * ‖b‖, fun x ↦ norm_mul_le b x⟩

@[simp, grind =] theorem clMulLeftCLM_apply {p q : ℕ} (b x : ClComplex p q) :
    clMulLeftCLM b x = b * x := by rfl

/-- $\dagger$-conjugation as a continuous $\mathbb{R}$-linear equivalence on `ClComplex p q`. -/
noncomputable def dagConjRealCLE (p q : ℕ) : ClComplex p q ≃L[ℝ] ClComplex p q :=
  let lin : ClComplex p q →ₗ[ℝ] ClComplex p q :=
    { toFun := dagConj
      map_add' := map_add dagConj
      map_smul' := fun r a ↦ by
        change dagConj ((r : ℂ) • a) = (r : ℂ) • dagConj a
        rw [dagConj.map_smulₛₗ, Complex.conj_ofReal] }
  let clm : ClComplex p q →L[ℝ] ClComplex p q :=
    lin.mkContinuous 1 fun x ↦ by change ‖dagConj x‖ ≤ 1 * ‖x‖; rw [norm_dagConj, one_mul]
  ContinuousLinearEquiv.equivOfInverse clm clm dagConj_dagConj dagConj_dagConj

@[simp, grind =] theorem dagConjRealCLE_apply (p q : ℕ) (a : ClComplex p q) :
    dagConjRealCLE p q a = dagConj a := by rfl

/-- Clifford-valued sesquilinear form
$\langle \Phi, \Psi \rangle_h = \sum_{x \in h\mathbb{Z}^n} h^n \Phi(x)^\dagger \Psi(x)$. -/
noncomputable def lpInner {n : ℕ} (h : ℝ)
    (Φ Ψ : latticeSubgroup n h → ClComplex n n) : ClComplex n n :=
  ((h ^ n : ℝ) : ℂ) • ∑' x : latticeSubgroup n h, dagConj (Φ x) * Ψ x

/-- Unfolding equation for `lpInner`. -/
theorem lpInner_def {n : ℕ} (h : ℝ) (Φ Ψ : latticeSubgroup n h → ClComplex n n) :
    lpInner h Φ Ψ = ((h ^ n : ℝ) : ℂ) • ∑' x : latticeSubgroup n h, dagConj (Φ x) * Ψ x := by rfl

@[simp, grind =] theorem dagConj_lpInner {n : ℕ} (h : ℝ)
    (Φ Ψ : latticeSubgroup n h → ClComplex n n) : dagConj (lpInner h Φ Ψ) = lpInner h Ψ Φ := by
  rw [lpInner_def, lpInner_def, ← clComplex_real_smul, ← clComplex_real_smul,
    ← dagConjRealCLE_apply, map_smul, (dagConjRealCLE n n).map_tsum]
  exact congrArg _ <| tsum_congr fun x ↦ by
    rw [dagConjRealCLE_apply, dagConj_mul, dagConj_dagConj]

/-- Right Clifford linearity $\langle \Phi, \Psi b \rangle_h = \langle \Phi, \Psi \rangle_h b$. -/
theorem lpInner_mul_right {n : ℕ} (h : ℝ) {Φ Ψ : latticeSubgroup n h → ClComplex n n}
    (hsum : Summable (fun x : latticeSubgroup n h ↦ dagConj (Φ x) * Ψ x)) (b : ClComplex n n) :
    lpInner h Φ (fun x ↦ Ψ x * b) = lpInner h Φ Ψ * b := by
  rw [lpInner_def, lpInner_def, smul_mul_assoc]
  refine congrArg _ <| (tsum_congr fun x ↦ ?_).trans ((clMulRightCLM b).map_tsum hsum).symm
  rw [clMulRightCLM_apply, mul_assoc]

/-- Left Clifford anti-linearity
$\langle \Phi b, \Psi \rangle_h = b^\dagger \langle \Phi, \Psi \rangle_h$. -/
theorem lpInner_mul_left_dagConj {n : ℕ} (h : ℝ) {Φ Ψ : latticeSubgroup n h → ClComplex n n}
    (hsum : Summable (fun x : latticeSubgroup n h ↦ dagConj (Φ x) * Ψ x)) (b : ClComplex n n) :
    lpInner h (fun x ↦ Φ x * b) Ψ = dagConj b * lpInner h Φ Ψ := by
  rw [lpInner_def, lpInner_def, mul_smul_comm]
  refine congrArg _ <| (tsum_congr fun x ↦ ?_).trans
    ((clMulLeftCLM (dagConj b)).map_tsum hsum).symm
  rw [clMulLeftCLM_apply, dagConj_mul, mul_assoc]

/-- Summability of `‖dagConj (f x) * g x‖` for `f, g : L2Lattice n h` ($h > 0$). -/
theorem summable_dagConj_mul_of_L2 {n : ℕ} {h : ℝ} (hh : 0 < h) (f g : L2Lattice n h) :
    Summable (fun x : latticeSubgroup n h ↦
      ‖dagConj ((f : latticeSubgroup n h → ClComplex n n) x) *
        (g : latticeSubgroup n h → ClComplex n n) x‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
    (((L2Lattice.summable_norm_sq hh f).add (L2Lattice.summable_norm_sq hh g)).mul_left
      (Real.sqrt (2 ^ (n + n)) / 2))
  have h1 := norm_mul_le (dagConj ((f : Lat n h → ClN n) x)) ((g : Lat n h → ClN n) x)
  rw [norm_dagConj] at h1
  have h2 := two_mul_le_add_sq ‖(f : Lat n h → ClN n) x‖ ‖(g : Lat n h → ClN n) x‖
  nlinarith [Real.sqrt_nonneg (2 ^ (n + n) : ℝ)]

/-- The scalar part of `lpInner h f g` agrees with the Hilbert inner product on `L2Lattice n h`. -/
theorem scalarPart_lpInner_eq_inner {n : ℕ} {h : ℝ} (hh : 0 < h) (f g : L2Lattice n h) :
    scalarPart (lpInner h f g) = @inner ℂ (L2Lattice n h) _ f g := by
  have hts := scalarPart.toContinuousLinearMap.map_tsum
    (summable_dagConj_mul_of_L2 hh f g).of_norm
  change scalarPart (∑' x, dagConj (f x) * g x) = ∑' x, scalarPart (dagConj (f x) * g x) at hts
  have hsum' : Summable (fun x : Lat n h ↦ ‖@inner ℂ (ClN n) _ (f x) (g x)‖) :=
    (integrable_latticeMeasure_iff hh).mp (L2.integrable_inner (𝕜 := ℂ) f g)
  rw [lpInner_def, map_smul, hts, L2.inner_def,
    integral_latticeMeasure_eq_tsum hh hsum', Complex.real_smul, smul_eq_mul]
  exact congrArg _ <| tsum_congr fun x ↦ (inner_clComplex_eq (f x) (g x)).symm

/-- Squared norm formula on `L2Lattice n h` ($h > 0$). -/
theorem norm_sq_L2Lattice_eq {n : ℕ} {h : ℝ} (hh : 0 < h) (f : L2Lattice n h) :
    ‖f‖ ^ 2 = h ^ n * ∑' x : latticeSubgroup n h,
      ‖(f : latticeSubgroup n h → ClComplex n n) x‖ ^ 2 := by
  have hsum' : Summable (fun x : Lat n h ↦ ‖@inner ℂ (ClN n) _ (f x) (f x)‖) :=
    (integrable_latticeMeasure_iff hh).mp (L2.integrable_inner (𝕜 := ℂ) f f)
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, integral_latticeMeasure_eq_tsum hh hsum']
  change Complex.reCLM ((h ^ n : ℝ) • ∑' x, @inner ℂ (ClN n) _ (f x) (f x)) = _
  rw [Complex.reCLM.map_smul, smul_eq_mul, Complex.reCLM.map_tsum hsum'.of_norm]
  exact congrArg _ <| tsum_congr fun x ↦ (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm

/-! ### 3. Discrete Schwartz Class $\mathcal{S}(h\mathbb{Z}^n; E)$ and `WithSeminorms` Topology -/

/-- Rapid decay predicate on the scaled lattice $h\mathbb{Z}^n$. -/
def IsRapidDecayLattice {n : ℕ} {h : ℝ} {E : Type*} [SeminormedAddCommGroup E]
    (Φ : latticeSubgroup n h → E) : Prop :=
  ∀ M : ℝ, 0 ≤ M → BddAbove (Set.range fun x : latticeSubgroup n h ↦
    (1 + ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) ^ M * ‖Φ x‖)

@[simp, grind =] theorem isRapidDecayLattice_iff {n : ℕ} {h : ℝ} {E : Type*}
    [SeminormedAddCommGroup E] {Φ : latticeSubgroup n h → E} :
    IsRapidDecayLattice Φ ↔ ∀ M : ℝ, 0 ≤ M → BddAbove (Set.range fun x : latticeSubgroup n h ↦
      (1 + ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) ^ M * ‖Φ x‖) := by rfl

/-- Natural-number weight characterization of `IsRapidDecayLattice`. -/
theorem isRapidDecayLattice_iff_nat {n : ℕ} {h : ℝ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : latticeSubgroup n h → E} :
    IsRapidDecayLattice Φ ↔ ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : latticeSubgroup n h, (1 + ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) ^ k * ‖Φ x‖ ≤ C := by
  refine ⟨fun hΦ k ↦ ?_, fun hΦ M hM ↦ ?_⟩
  · obtain ⟨C, hC⟩ := hΦ k (Nat.cast_nonneg k); refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
    simpa [Real.rpow_natCast] using (hC ⟨x, rfl⟩).trans (le_max_left _ _)
  · obtain ⟨k, hk⟩ := exists_nat_ge M; obtain ⟨C, _, hC⟩ := hΦ k; refine ⟨C, ?_⟩
    rintro _ ⟨x, rfl⟩; have hb : 1 ≤ 1 + ‖(x : Rn n)‖ ^ 2 := by nlinarith [sq_nonneg ‖(x : Rn n)‖]
    exact (mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le hb hk).trans_eq (Real.rpow_natCast _ k))
      (norm_nonneg _)).trans (hC x)

/-- Japanese-bracket summability $\sum_{x \in h\mathbb{Z}^n} (1 + \|x\|^2)^{-(n+1)} < \infty$. -/
theorem summable_inv_one_add_norm_sq_pow_lattice {n : ℕ} {h : ℝ} (hh : 0 < h) :
    Summable (fun x : latticeSubgroup n h ↦
      ((1 + ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) ^ (n + 1))⁻¹) := by
  rw [← (latticeEquiv n hh).toEquiv.summable_iff]
  have htau := TauCeti.summable_pi_int_inv_one_add_norm_pow (d := Fin n)
  rw [Fintype.card_fin] at htau
  let c : ℝ := min 1 (h ^ 2); have hc : 0 < c := lt_min zero_lt_one (sq_pos_of_pos hh)
  refine Summable.of_nonneg_of_le (fun _ ↦ inv_nonneg.mpr (by positivity)) (fun k ↦ ?_)
    (htau.mul_left ((2 / c) ^ (n + 1)))
  have hkh : h ^ 2 * ‖k‖ ^ 2 ≤ ‖(latticeEquiv n hh k : Rn n)‖ ^ 2 := by
    by_cases hn0 : n = 0
    · subst hn0; rw [Subsingleton.elim k 0, norm_zero]; simp
    · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn0)
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin n ↦ ‖k i‖₊)
      have hknorm : ‖k‖ = ‖k j‖ := by
        rw [Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
        exact congrArg NNReal.toReal hj
      have hjle : h * ‖k j‖ ≤ ‖(latticeEquiv n hh k : Rn n)‖ := by
        have h1 := PiLp.norm_apply_le (latticeEquiv n hh k : Rn n) j
        change ‖(latticeEquiv n hh k : Rn n).ofLp j‖ ≤ _ at h1
        rwa [latticeEquiv_apply, latticePoint_ofLp, norm_mul, Real.norm_of_nonneg hh.le,
          Int.norm_cast_real] at h1
      rw [hknorm, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hjle 2
  have hbase : c / 2 * (1 + ‖k‖) ≤ 1 + ‖(latticeEquiv n hh k : Rn n)‖ ^ 2 := by
    have h2 : 1 + ‖k‖ ≤ 2 * (1 + ‖k‖ ^ 2) := by nlinarith [norm_nonneg k, sq_nonneg (1 - ‖k‖)]
    have hc_mul : c * ‖k‖ ^ 2 ≤ h ^ 2 * ‖k‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    have h2' := mul_le_mul_of_nonneg_left h2 (div_nonneg hc.le zero_le_two)
    linarith [min_le_left (1 : ℝ) (h ^ 2)]
  refine (inv_anti₀ (pow_pos (mul_pos (half_pos hc) (by positivity)) (n + 1))
    (pow_le_pow_left₀ (mul_nonneg (div_nonneg hc.le zero_le_two) (by positivity)) hbase
      (n + 1))).trans_eq ?_
  rw [mul_pow, mul_inv, ← inv_pow, inv_div]

/-- Weighted $\ell_1$ summability of a rapidly decaying lattice function. -/
theorem IsRapidDecayLattice.summable_weight_mul_norm {n : ℕ} {h : ℝ} {E : Type*}
    [SeminormedAddCommGroup E] {Φ : latticeSubgroup n h → E} (hΦ : IsRapidDecayLattice Φ)
    (hh : 0 < h) (k : ℕ) :
    Summable (fun x : latticeSubgroup n h ↦
      (1 + ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) ^ k * ‖Φ x‖) := by
  obtain ⟨C, _, hC⟩ := (isRapidDecayLattice_iff_nat.mp hΦ) (k + (n + 1))
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_)
    ((summable_inv_one_add_norm_sq_pow_lattice hh).mul_left C)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; have hb := hC x
  rwa [pow_add, mul_assoc, mul_comm ((1 + ‖(x : Rn n)‖ ^ 2) ^ (n + 1)), ← mul_assoc] at hb

/-- $\ell_1$ summability of a rapidly decaying lattice function. -/
theorem IsRapidDecayLattice.summable_norm {n : ℕ} {h : ℝ} {E : Type*}
    [SeminormedAddCommGroup E] {Φ : latticeSubgroup n h → E} (hΦ : IsRapidDecayLattice Φ)
    (hh : 0 < h) : Summable (fun x : latticeSubgroup n h ↦ ‖Φ x‖) := by
  simpa using hΦ.summable_weight_mul_norm hh 0

/-- $\ell_2$ square-summability of a rapidly decaying lattice function. -/
theorem IsRapidDecayLattice.summable_norm_sq {n : ℕ} {h : ℝ} {E : Type*}
    [SeminormedAddCommGroup E] {Φ : latticeSubgroup n h → E} (hΦ : IsRapidDecayLattice Φ)
    (hh : 0 < h) : Summable (fun x : latticeSubgroup n h ↦ ‖Φ x‖ ^ 2) := by
  obtain ⟨C, _, hC⟩ := (isRapidDecayLattice_iff_nat.mp hΦ) 0
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun x ↦ ?_)
    ((hΦ.summable_norm hh).mul_left C)
  rw [sq]; exact mul_le_mul_of_nonneg_right (by simpa using hC x) (norm_nonneg _)

/-- Discrete Schwartz space $\mathcal{S}(h\mathbb{Z}^n; E)$ of rapidly decaying functions. -/
@[ext] structure SchwartzLattice (n : ℕ) (h : ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E] where
  /-- Underlying function on the scaled lattice $h\mathbb{Z}^n$. -/
  toFun : latticeSubgroup n h → E
  /-- Rapid decay along every polynomial weight $(1 + \|x\|^2)^M$. -/
  rapid_decay' : IsRapidDecayLattice toFun

namespace SchwartzLattice
variable {n : ℕ} {h : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

instance instFunLike : FunLike (SchwartzLattice n h E) (latticeSubgroup n h) E where
  coe := toFun; coe_injective := by rintro ⟨⟩ ⟨⟩ hfg; congr

instance instZero : Zero (SchwartzLattice n h E) :=
  ⟨⟨0, isRapidDecayLattice_iff_nat.mpr fun _ ↦ ⟨0, le_rfl, fun _ ↦ by simp⟩⟩⟩

instance instAdd : Add (SchwartzLattice n h E) := ⟨fun Φ Ψ ↦ ⟨Φ.toFun + Ψ.toFun,
  isRapidDecayLattice_iff_nat.mpr fun k ↦ by
    obtain ⟨C₁, h10, h1⟩ := isRapidDecayLattice_iff_nat.mp Φ.2 k
    obtain ⟨C₂, h20, h2⟩ := isRapidDecayLattice_iff_nat.mp Ψ.2 k
    refine ⟨C₁ + C₂, add_nonneg h10 h20, fun x ↦ ?_⟩
    calc (1 + ‖(x : Rn n)‖ ^ 2) ^ k * ‖Φ.toFun x + Ψ.toFun x‖
        ≤ (1 + ‖(x : Rn n)‖ ^ 2) ^ k * (‖Φ.toFun x‖ + ‖Ψ.toFun x‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ = (1 + ‖(x : Rn n)‖ ^ 2) ^ k * ‖Φ.toFun x‖ +
            (1 + ‖(x : Rn n)‖ ^ 2) ^ k * ‖Ψ.toFun x‖ := mul_add _ _ _
      _ ≤ C₁ + C₂ := add_le_add (h1 x) (h2 x)⟩⟩

instance instSMulComplex : SMul ℂ (SchwartzLattice n h E) := ⟨fun z Φ ↦ ⟨z • Φ.toFun,
  isRapidDecayLattice_iff_nat.mpr fun k ↦ by
    obtain ⟨C, hC0, hC⟩ := isRapidDecayLattice_iff_nat.mp Φ.2 k
    refine ⟨‖z‖ * C, mul_nonneg (norm_nonneg z) hC0, fun x ↦ ?_⟩
    rw [Pi.smul_apply, norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg z)⟩⟩

instance instNeg : Neg (SchwartzLattice n h E) := ⟨fun Φ ↦ ⟨-Φ.toFun,
  isRapidDecayLattice_iff_nat.mpr fun k ↦ by
    obtain ⟨C, hC0, hC⟩ := isRapidDecayLattice_iff_nat.mp Φ.2 k
    exact ⟨C, hC0, fun x ↦ by simpa [Pi.neg_apply] using hC x⟩⟩⟩

instance instSub : Sub (SchwartzLattice n h E) :=
  ⟨fun Φ Ψ ↦ ⟨Φ.toFun - Ψ.toFun, by
    rw [sub_eq_add_neg]; exact (Φ + -Ψ).2⟩⟩

instance instSMulNat : SMul ℕ (SchwartzLattice n h E) :=
  ⟨fun m Φ ↦ ⟨m • Φ.toFun, by
    have h1 : m • Φ.toFun = (m : ℂ) • Φ.toFun := funext fun x ↦ (Nat.cast_smul_eq_nsmul ℂ m _).symm
    rw [h1]; exact ((m : ℂ) • Φ).2⟩⟩

instance instSMulInt : SMul ℤ (SchwartzLattice n h E) :=
  ⟨fun m Φ ↦ ⟨m • Φ.toFun, by
    have h1 : m • Φ.toFun = (m : ℂ) • Φ.toFun := funext fun x ↦ (Int.cast_smul_eq_zsmul ℂ m _).symm
    rw [h1]; exact ((m : ℂ) • Φ).2⟩⟩

instance instSMulReal : SMul ℝ (SchwartzLattice n h E) :=
  ⟨fun r Φ ↦ ⟨(r : ℂ) • Φ.toFun, ((r : ℂ) • Φ).2⟩⟩

@[simp, grind =] theorem coe_zero : ⇑(0 : SchwartzLattice n h E) = 0 := by rfl
@[simp, grind =] theorem coe_add (Φ Ψ : SchwartzLattice n h E) : ⇑(Φ + Ψ) = ⇑Φ + ⇑Ψ := by rfl
@[simp, grind =] theorem coe_neg (Φ : SchwartzLattice n h E) : ⇑(-Φ) = -⇑Φ := by rfl
@[simp, grind =] theorem coe_sub (Φ Ψ : SchwartzLattice n h E) : ⇑(Φ - Ψ) = ⇑Φ - ⇑Ψ := by rfl
@[simp, grind =] theorem coe_smul (z : ℂ) (Φ : SchwartzLattice n h E) :
    ⇑(z • Φ) = z • ⇑Φ := by rfl
@[simp, grind =] theorem coe_real_smul (r : ℝ) (Φ : SchwartzLattice n h E) :
    ⇑(r • Φ) = (r : ℂ) • ⇑Φ := by rfl

instance instAddCommGroup : AddCommGroup (SchwartzLattice n h E) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleComplex : Module ℂ (SchwartzLattice n h E) :=
  DFunLike.coe_injective.module ℂ
    (AddMonoidHom.mk' (fun Φ : SchwartzLattice n h E ↦ ⇑Φ) coe_add) coe_smul

instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (SchwartzLattice n h E) where
  smul_assoc r z Φ := DFunLike.ext _ _ fun x ↦ by
    simp only [coe_smul, coe_real_smul, Pi.smul_apply, Complex.real_smul, mul_smul]

noncomputable instance instModuleReal : Module ℝ (SchwartzLattice n h E) :=
  Module.compHom (SchwartzLattice n h E) (algebraMap ℝ ℂ)

instance instSMulCommClassRealComplex : SMulCommClass ℝ ℂ (SchwartzLattice n h E) where
  smul_comm r z Φ := DFunLike.ext _ _ fun x ↦ by
    simp only [coe_smul, coe_real_smul, Pi.smul_apply, smul_smul, mul_comm]
end SchwartzLattice

/-- Pushforward of discrete Schwartz functions along a continuous $\mathbb{C}$-linear map. -/
def ContinuousLinearMap.compSchwartzLattice {n : ℕ} {h : ℝ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : E →L[ℂ] F) : SchwartzLattice n h E →ₗ[ℂ] SchwartzLattice n h F where
  toFun Φ := ⟨fun x ↦ L (Φ x), isRapidDecayLattice_iff_nat.mpr fun k ↦ by
    obtain ⟨C, hC0, hC⟩ := isRapidDecayLattice_iff_nat.mp Φ.2 k
    refine ⟨‖L‖ * C, mul_nonneg (norm_nonneg L) hC0, fun x ↦ ?_⟩
    calc (1 + ‖(x : Rn n)‖ ^ 2) ^ k * ‖L (Φ x)‖
        ≤ (1 + ‖(x : Rn n)‖ ^ 2) ^ k * (‖L‖ * ‖Φ.toFun x‖) :=
          mul_le_mul_of_nonneg_left (L.le_opNorm (Φ x)) (by positivity)
      _ = ‖L‖ * ((1 + ‖(x : Rn n)‖ ^ 2) ^ k * ‖Φ.toFun x‖) := by ring
      _ ≤ ‖L‖ * C := mul_le_mul_of_nonneg_left (hC x) (norm_nonneg L)⟩
  map_add' Φ Ψ := DFunLike.ext _ _ fun x ↦ by
    change L ((Φ + Ψ) x) = L (Φ x) + L (Ψ x); simp
  map_smul' z Φ := by
    rw [RingHom.id_apply]; exact DFunLike.ext _ _ fun x ↦ by
      change L ((z • Φ) x) = z • L (Φ x); simp

@[simp, grind =] theorem ContinuousLinearMap.compSchwartzLattice_apply {n : ℕ} {h : ℝ}
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] (L : E →L[ℂ] F) (Φ : SchwartzLattice n h E) (x : latticeSubgroup n h) :
    ContinuousLinearMap.compSchwartzLattice L Φ x = L (Φ x) := by rfl

/-- Right Clifford multiplication $\Phi \mapsto (x \mapsto \Phi(x) b)$ on `SchwartzLattice`. -/
noncomputable def schwartzMulRight {n p q : ℕ} {h : ℝ}
    (Φ : SchwartzLattice n h (ClComplex p q)) (b : ClComplex p q) :
    SchwartzLattice n h (ClComplex p q) :=
  ContinuousLinearMap.compSchwartzLattice (clMulRightCLM b) Φ

@[simp, grind =] theorem schwartzMulRight_apply {n p q : ℕ} {h : ℝ}
    (Φ : SchwartzLattice n h (ClComplex p q)) (b : ClComplex p q) (x : latticeSubgroup n h) :
    schwartzMulRight Φ b x = Φ x * b := by rfl

/-- Left Clifford multiplication $\Phi \mapsto (x \mapsto b \Phi(x))$ on `SchwartzLattice`. -/
noncomputable def schwartzMulLeft {n p q : ℕ} {h : ℝ}
    (b : ClComplex p q) (Φ : SchwartzLattice n h (ClComplex p q)) :
    SchwartzLattice n h (ClComplex p q) :=
  ContinuousLinearMap.compSchwartzLattice (clMulLeftCLM b) Φ

@[simp, grind =] theorem schwartzMulLeft_apply {n p q : ℕ} {h : ℝ}
    (b : ClComplex p q) (Φ : SchwartzLattice n h (ClComplex p q)) (x : latticeSubgroup n h) :
    schwartzMulLeft b Φ x = b * Φ x := by rfl

/-- Boundedness of the weighted supremum defining the $k$-th Schwartz seminorm. -/
theorem schwartzLattice_range_bddAbove {n : ℕ} {h : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (k : ℕ) (Φ : SchwartzLattice n h E) :
    BddAbove (Set.range fun x : latticeSubgroup n h ↦
      (1 + ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) ^ k * ‖Φ x‖) := by
  obtain ⟨C, _, hC⟩ := isRapidDecayLattice_iff_nat.mp Φ.2 k; exact ⟨C, fun _ ⟨x, hx⟩ ↦ hx ▸ hC x⟩

/-- Family of Schwartz seminorms
$p_k(\Phi) = \sup_{x \in h\mathbb{Z}^n} (1 + \|x\|^2)^k \|\Phi(x)\|$. -/
noncomputable def schwartzLatticeSeminorm (n : ℕ) (h : ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E] : SeminormFamily ℂ (SchwartzLattice n h E) ℕ :=
  fun k ↦
  { toFun := fun Φ ↦ ⨆ x : latticeSubgroup n h,
      (1 + ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) ^ k * ‖Φ x‖
    map_zero' := by
      have h0 : (fun x : Lat n h ↦ (1 + ‖(x : Rn n)‖ ^ 2) ^ k *
          ‖(0 : SchwartzLattice n h E) x‖) = fun _ ↦ 0 := funext fun _ ↦ by simp
      rw [h0, ciSup_const]
    add_le' := fun Φ Ψ ↦ ciSup_le fun x ↦ by
      have h1 : ‖(Φ + Ψ) x‖ ≤ ‖Φ x‖ + ‖Ψ x‖ := norm_add_le (Φ x) (Ψ x)
      exact ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (mul_add _ _ _)).trans
        (add_le_add (le_ciSup (schwartzLattice_range_bddAbove k Φ) x)
          (le_ciSup (schwartzLattice_range_bddAbove k Ψ) x))
    neg' := fun Φ ↦ by
      congr 1; ext x; rw [SchwartzLattice.coe_neg, Pi.neg_apply, norm_neg]
    smul' := fun z Φ ↦ by
      have hz : (fun x : Lat n h ↦ (1 + ‖(x : Rn n)‖ ^ 2) ^ k * ‖(z • Φ) x‖) =
          fun x : Lat n h ↦ ‖z‖ * ((1 + ‖(x : Rn n)‖ ^ 2) ^ k * ‖Φ x‖) := by
        ext x; rw [SchwartzLattice.coe_smul, Pi.smul_apply, norm_smul]; ring
      rw [hz, ← Real.mul_iSup_of_nonneg (norm_nonneg z)] }

@[simp, grind =] theorem schwartzLatticeSeminorm_apply (n : ℕ) (h : ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E] (k : ℕ) (Φ : SchwartzLattice n h E) :
    schwartzLatticeSeminorm n h E k Φ =
      ⨆ x : latticeSubgroup n h, (1 + ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) ^ k * ‖Φ x‖ := by rfl

/-- Monotonicity of `schwartzLatticeSeminorm` in the weight degree $k$. -/
theorem schwartzLatticeSeminorm_mono {n : ℕ} {h : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (Φ : SchwartzLattice n h E) :
    schwartzLatticeSeminorm n h E k₁ Φ ≤ schwartzLatticeSeminorm n h E k₂ Φ :=
  ciSup_le fun x ↦ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by nlinarith [sq_nonneg ‖(x : Rn n)‖]) hk) (norm_nonneg _)).trans
    (le_ciSup (schwartzLattice_range_bddAbove k₂ Φ) x)

namespace SchwartzLattice
section Topology
variable (n : ℕ) (h : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `WithSeminorms` locally convex topology on `SchwartzLattice n h E`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (SchwartzLattice n h E) :=
  (schwartzLatticeSeminorm n h E).moduleFilterBasis.topology

/-- Topological additive group structure on `SchwartzLattice n h E`. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (SchwartzLattice n h E) :=
  (schwartzLatticeSeminorm n h E).addGroupFilterBasis.isTopologicalAddGroup

/-- Continuity of complex scalar multiplication on `SchwartzLattice n h E`. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ (SchwartzLattice n h E) :=
  (schwartzLatticeSeminorm n h E).moduleFilterBasis.continuousSMul
end Topology
end SchwartzLattice

/-- The topology on `SchwartzLattice n h E` is generated by `schwartzLatticeSeminorm n h E`. -/
theorem schwartzLattice_withSeminorms (n : ℕ) (h : ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E] : WithSeminorms (schwartzLatticeSeminorm n h E) :=
  ⟨rfl⟩

/-- Point-mass delta sequence $\delta_{x_0} \otimes a \in \mathcal{S}(h\mathbb{Z}^n; E)$. -/
noncomputable def schwartzSingle (n : ℕ) (h : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (x₀ : latticeSubgroup n h) (a : E) :
    SchwartzLattice n h E where
  toFun := fun x ↦ @ite _ (x = x₀) (Classical.propDecidable _) a 0
  rapid_decay' := isRapidDecayLattice_iff_nat.mpr fun k ↦
    ⟨(1 + ‖(x₀ : Rn n)‖ ^ 2) ^ k * ‖a‖, by positivity, fun x ↦ by
      by_cases hx : x = x₀; · subst hx; simp
      · simp only [hx, ↓reduceIte, norm_zero, mul_zero]; positivity⟩

@[simp, grind =] theorem schwartzSingle_apply (n : ℕ) (h : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (x₀ x : latticeSubgroup n h) (a : E) :
    schwartzSingle n h x₀ a x = @ite _ (x = x₀) (Classical.propDecidable _) a 0 := by rfl

/-- Seminorm evaluation of `schwartzLatticeSeminorm` on a point-mass `schwartzSingle`. -/
theorem schwartzLatticeSeminorm_schwartzSingle (n : ℕ) (h : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (k : ℕ) (x₀ : latticeSubgroup n h) (a : E) :
    schwartzLatticeSeminorm n h E k (schwartzSingle n h x₀ a) =
      (1 + ‖(x₀ : EuclideanSpace ℝ (Fin n))‖ ^ 2) ^ k * ‖a‖ := by
  refine le_antisymm (ciSup_le fun x ↦ ?_) ?_
  · by_cases hx : x = x₀; · subst hx; simp
    · simp only [schwartzSingle_apply, hx, ↓reduceIte, norm_zero, mul_zero]; positivity
  · simpa [schwartzSingle_apply] using
      le_ciSup (schwartzLattice_range_bddAbove k (schwartzSingle n h x₀ a)) x₀

private theorem sum_schwartzSingle_apply {n : ℕ} {h : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (s : Finset (Lat n h)) (f : Lat n h → E)
    (x : Lat n h) : (∑ y ∈ s, schwartzSingle n h y (f y)) x =
      @ite _ (x ∈ s) (Classical.propDecidable _) (f x) 0 := by
  classical
  let ev : SchwartzLattice n h E →+ E := AddMonoidHom.mk' (fun Φ ↦ Φ x) fun _ _ ↦ rfl
  change ev (∑ y ∈ s, schwartzSingle n h y (f y)) = _
  rw [map_sum ev]; dsimp [ev]
  by_cases hxs : x ∈ s
  · rw [Finset.sum_eq_single x (fun y _ hyx ↦ by simp [schwartzSingle_apply, hyx.symm])
      (fun hnot ↦ absurd hxs hnot)]; simp [hxs]
  · rw [Finset.sum_eq_zero fun y hys ↦ by
      have hne : x ≠ y := fun hxy ↦ hxs (hxy ▸ hys); simp [schwartzSingle_apply, hne]]; simp [hxs]

/-- Finite point-mass sums converge to $\Phi$ in the `WithSeminorms` topology when $h > 0$. -/
theorem tendsto_finset_sum_schwartzSingle {n : ℕ} {h : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (hh : 0 < h) (Φ : SchwartzLattice n h E) :
    Tendsto (fun s : Finset (latticeSubgroup n h) ↦
      ∑ x ∈ s, schwartzSingle n h x (Φ x)) atTop (𝓝 Φ) := by
  classical
  rw [(schwartzLattice_withSeminorms n h E).tendsto_nhds_atTop]; intro k ε hε
  have hfin : {x : Lat n h | ε / 2 ≤ (1 + ‖(x : Rn n)‖ ^ 2) ^ k * ‖Φ x‖}.Finite :=
    (Filter.mem_cofinite.mp ((Φ.2.summable_weight_mul_norm hh k).tendsto_cofinite_zero
      (Iio_mem_nhds (half_pos hε)))).subset fun x hx (hlt : _ < ε / 2) ↦ not_lt_of_ge hx hlt
  refine ⟨hfin.toFinset, fun s hs ↦ lt_of_le_of_lt (ciSup_le fun x ↦ ?_) (half_lt_self hε)⟩
  rw [SchwartzLattice.coe_sub, Pi.sub_apply, sum_schwartzSingle_apply]
  by_cases hxs : x ∈ s
  · simp only [hxs, ↓reduceIte, sub_self, norm_zero, mul_zero]; linarith
  · simp only [hxs, ↓reduceIte, zero_sub, norm_neg]
    by_contra! hge; exact hxs (hs (hfin.mem_toFinset.mpr hge.le))

private theorem SchwartzLattice.memLp_two {n : ℕ} {h : ℝ} (hh : 0 < h)
    (Φ : SchwartzLattice n h (ClN n)) : MemLp (⇑Φ) 2 (latticeMeasure n h) :=
  (memLp_two_latticeMeasure_iff_summable hh).mpr (Φ.2.summable_norm_sq hh)

private noncomputable def schwartzToL2Lin (n : ℕ) {h : ℝ} (hh : 0 < h) :
    SchwartzLattice n h (ClN n) →ₗ[ℂ] L2Lattice n h where
  toFun Φ := (Φ.memLp_two hh).toLp Φ
  map_add' Φ Ψ := (L2Lattice.ext_iff hh).mpr fun x ↦ by
    have h1 := L2Lattice.coeFn_toLp_apply hh ((Φ + Ψ).memLp_two hh) x
    have h2 := (ae_eq_latticeMeasure_iff hh).mp
      (Lp.coeFn_add ((Φ.memLp_two hh).toLp Φ) ((Ψ.memLp_two hh).toLp Ψ)) x
    rw [h1, h2, Pi.add_apply, L2Lattice.coeFn_toLp_apply hh (Φ.memLp_two hh) x,
      L2Lattice.coeFn_toLp_apply hh (Ψ.memLp_two hh) x]; rfl
  map_smul' z Φ := by
    rw [RingHom.id_apply, L2Lattice.ext_iff hh]; intro x
    have h1 := L2Lattice.coeFn_toLp_apply hh ((z • Φ).memLp_two hh) x
    have h2 := (ae_eq_latticeMeasure_iff hh).mp (Lp.coeFn_smul z ((Φ.memLp_two hh).toLp Φ)) x
    rw [h1, h2, Pi.smul_apply, L2Lattice.coeFn_toLp_apply hh (Φ.memLp_two hh) x]; rfl

/-- Continuous linear embedding
$\mathcal{S}(h\mathbb{Z}^n; \mathbb{C}\otimes\mathcal{C}\ell_{n,n})
\hookrightarrow \ell_2(h\mathbb{Z}^n; \mathbb{C}\otimes\mathcal{C}\ell_{n,n})$ for $h > 0$. -/
noncomputable def schwartzToL2Lattice (n : ℕ) {h : ℝ} (hh : 0 < h) :
    SchwartzLattice n h (ClComplex n n) →L[ℂ] L2Lattice n h := by
  let S : ℝ := ∑' x : Lat n h, ((1 + ‖(x : Rn n)‖ ^ 2) ^ (n + 1))⁻¹
  refine ContinuousLinearMap.mk (schwartzToL2Lin n hh)
    ((schwartzLattice_withSeminorms n h (ClN n)).continuous_normedSpace_rng
      (L2Lattice n h) (schwartzToL2Lin n hh)
      ⟨{n + 1}, ⟨Real.sqrt (h ^ n * S), Real.sqrt_nonneg _⟩, fun Φ ↦ ?_⟩)
  simp only [Seminorm.comp_apply, coe_normSeminorm, Finset.sup_singleton]
  set pΦ := schwartzLatticeSeminorm n h (ClN n) (n + 1) Φ; have hpΦ : 0 ≤ pΦ := apply_nonneg _ Φ
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hpΦ)).mp ?_
  rw [norm_sq_L2Lattice_eq hh (schwartzToL2Lin n hh Φ), mul_pow,
    Real.sq_sqrt (mul_nonneg (pow_nonneg hh.le n)
      (tsum_nonneg fun _ ↦ inv_nonneg.mpr (by positivity))), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Summable.tsum_le_tsum (fun x ↦ ?_)
    (L2Lattice.summable_norm_sq hh (schwartzToL2Lin n hh Φ))
    ((summable_inv_one_add_norm_sq_pow_lattice hh).mul_left (pΦ ^ 2))).trans_eq
    (by rw [tsum_mul_left, mul_comm])) (pow_nonneg hh.le n)
  have hev : (schwartzToL2Lin n hh Φ : Lat n h → ClN n) x = Φ x :=
    L2Lattice.coeFn_toLp_apply hh (Φ.memLp_two hh) x
  rw [hev]
  have hle0 : ‖Φ x‖ ≤ schwartzLatticeSeminorm n h (ClN n) 0 Φ := by
    simpa using le_ciSup (schwartzLattice_range_bddAbove 0 Φ) x
  have hle1 : ‖Φ x‖ ≤ pΦ := hle0.trans (schwartzLatticeSeminorm_mono (Nat.zero_le _) Φ)
  have hle2 : ‖Φ x‖ ≤ pΦ * ((1 + ‖(x : Rn n)‖ ^ 2) ^ (n + 1))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀' (by positivity)]
    exact le_ciSup (schwartzLattice_range_bddAbove (n + 1) Φ) x
  simpa [sq, mul_assoc] using mul_le_mul hle1 hle2 (norm_nonneg _) hpΦ

@[simp, grind =] theorem schwartzToL2Lattice_apply (n : ℕ) {h : ℝ} (hh : 0 < h)
    (Φ : SchwartzLattice n h (ClComplex n n)) (x : latticeSubgroup n h) :
    (schwartzToL2Lattice n hh Φ : latticeSubgroup n h → ClComplex n n) x = Φ x :=
  L2Lattice.coeFn_toLp_apply hh (Φ.memLp_two hh) x

/-- Injectivity of `schwartzToL2Lattice` when $h > 0$. -/
theorem schwartzToL2Lattice_injective (n : ℕ) {h : ℝ} (hh : 0 < h) :
    Function.Injective (schwartzToL2Lattice n hh) := fun _ _ hfg ↦
  DFunLike.ext _ _ fun x ↦ by
    have hx := (L2Lattice.ext_iff hh).mp hfg x
    rwa [schwartzToL2Lattice_apply, schwartzToL2Lattice_apply] at hx

/-- $\mathcal{S}(h\mathbb{Z}^n; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})$ is dense in
$\ell_2(h\mathbb{Z}^n; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})$ for $h > 0$. -/
theorem denseRange_schwartzToL2Lattice (n : ℕ) {h : ℝ} (hh : 0 < h) :
    DenseRange (schwartzToL2Lattice n hh) := by
  classical
  rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]; intro f
  rw [Metric.mem_closure_iff]; intro ε hε
  have hhn : 0 < h ^ n := pow_pos hh n
  obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp (L2Lattice.summable_norm_sq hh f).hasSum
    (ε ^ 2 / (2 * h ^ n)) (by positivity)
  let Φ : SchwartzLattice n h (ClN n) := ∑ x ∈ s, schwartzSingle n h x ((f : Lat n h → ClN n) x)
  let err : L2Lattice n h := f - schwartzToL2Lattice n hh Φ
  refine ⟨schwartzToL2Lattice n hh Φ, ⟨Φ, rfl⟩, ?_⟩; rw [dist_eq_norm]
  have hdiff_pt (x : Lat n h) : ‖(err : Lat n h → ClN n) x‖ ^ 2 =
      @ite _ (x ∈ s) (Classical.propDecidable _) 0 (‖(f : Lat n h → ClN n) x‖ ^ 2) := by
    have hsub : (err : Lat n h → ClN n) x =
        (f : Lat n h → ClN n) x - (schwartzToL2Lattice n hh Φ : Lat n h → ClN n) x :=
      (ae_eq_latticeMeasure_iff hh).mp (Lp.coeFn_sub f (schwartzToL2Lattice n hh Φ)) x
    rw [hsub, schwartzToL2Lattice_apply, sum_schwartzSingle_apply]; split_ifs <;> simp
  have htail_eq : (∑ x ∈ s, ‖(f : Lat n h → ClN n) x‖ ^ 2) +
      (∑' x : Lat n h, ‖(err : Lat n h → ClN n) x‖ ^ 2) =
      ∑' x : Lat n h, ‖(f : Lat n h → ClN n) x‖ ^ 2 := by
    let g1 : Lat n h → ℝ := fun x ↦ @ite _ (x ∈ s)
      (Classical.propDecidable _) (‖(f : Lat n h → ClN n) x‖ ^ 2) 0
    have hsum1 : Summable g1 := summable_of_ne_finset_zero (s := s) fun x hx ↦ by simp [g1, hx]
    have hfin1 : ∑ x ∈ s, ‖(f : Lat n h → ClN n) x‖ ^ 2 = ∑' x : Lat n h, g1 x :=
      (Finset.sum_congr rfl fun x hx ↦ by simp [g1, hx]).trans
        (tsum_eq_sum (f := g1) (s := s) fun x hx ↦ by simp [g1, hx]).symm
    rw [hfin1, ← hsum1.tsum_add (L2Lattice.summable_norm_sq hh err)]
    exact tsum_congr fun x ↦ by dsimp [g1]; rw [hdiff_pt x]; split_ifs <;> simp
  have htail_lt : ∑' x : Lat n h, ‖(err : Lat n h → ClN n) x‖ ^ 2 < ε ^ 2 / (2 * h ^ n) := by
    have hdist := hs s le_rfl
    rw [Real.dist_eq, abs_sub_comm] at hdist
    have hsub : (∑' x : Lat n h, ‖(f : Lat n h → ClN n) x‖ ^ 2) -
        (∑ x ∈ s, ‖(f : Lat n h → ClN n) x‖ ^ 2) < ε ^ 2 / (2 * h ^ n) :=
      (le_abs_self _).trans_lt hdist
    linarith [htail_eq]
  have hnorm_sq : ‖err‖ ^ 2 < ε ^ 2 := by
    rw [norm_sq_L2Lattice_eq hh err]
    have hmul := mul_lt_mul_of_pos_left htail_lt hhn
    rw [show h ^ n * (ε ^ 2 / (2 * h ^ n)) = ε ^ 2 / 2 by field_simp [hhn.ne']] at hmul
    linarith [sq_pos_of_pos hε]
  nlinarith [norm_nonneg err]

end Papers.arxiv_2105_00355
