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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Papers.arxiv_2105_00355.TemperedDistributions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Brillouin Zone, Momentum Carriers, and Fractional Multiplier Definitions

Brillouin zone $Q_h = (-\pi/h, \pi/h]^n \subset \mathbb{R}^n$, momentum Hilbert space
$L_2(Q_h; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})$ with Clifford pairing
$\langle \cdot, \cdot \rangle_{Q_h}$, smooth periodic test functions $C^\infty(Q_h; E)$, discrete
Fourier and inverse discrete Fourier transforms, discrete convolution, Laplacian and Dirac Fourier
symbols $d_h(\xi)^2$ and $\mathbf{z}_h(\xi)$ with algebraic factorization $\mathbf{z}_h(\xi)^2 =
d_h(\xi)^2$, and fractional multiplier operators $(-\Delta_h)^\sigma$ and
$\exp(-t e^{i\theta}(-\Delta_h)^\alpha)$ from Sections 2.2, 3.2, and 4.1--4.3 of Nelson Faustino,
*On fractional semidiscrete Dirac operators of Lévy-Leblond type* (`arXiv:2105.00355v2`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_00355.brillouinZone`, `L2Brillouin`, `qhInner`, `SmoothPeriodicBrillouin`:
  Brillouin zone $Q_h$, $L_2(Q_h; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})$, Clifford pairing
  $\langle \mathbf{f}, \mathbf{g} \rangle_{Q_h}$, and smooth periodic test functions
  $C^\infty(Q_h; E)$.
* `Papers.arxiv_2105_00355.discreteFourier`, `discreteFourierInv`, `tildeConj`, `discreteConv`:
  discrete Fourier transform $\mathcal{F}_h$, inverse $\mathcal{F}_h^{-1}$, $\widetilde{\Phi}$, and
  discrete convolution $\star_h$.
* `Papers.arxiv_2105_00355.laplacianSymbol`, `diracSymbolSpatial`, `diracSymbol`,
  `diracSymbolSpatial_sq`, `diracSymbol_sq`: Fourier symbols $d_h(\xi)^2$ and $\mathbf{z}_h(\xi)$
  and symbol factorization $\mathbf{z}_h(\xi)^2 = d_h(\xi)^2$.
* `Papers.arxiv_2105_00355.fractionalLaplacian`, `fractionalSemigroup`: fractional discrete
  Laplacian $(-\Delta_h)^\sigma$ and analytic semigroup $\exp(-t e^{i\theta}(-\Delta_h)^\alpha)$.

## Source correspondence

* Section 2.2 (`LevyLeblond_Preprint.tex:349-393`): `brillouinZone`, `L2Brillouin`, `qhInner`,
  `SmoothPeriodicBrillouin`, `discreteFourier`, `discreteFourierInv`, `tildeConj`, `discreteConv`.
* Section 3.2 & 4.1--4.3 (`LevyLeblond_Preprint.tex:458-506,710-786`): `laplacianSymbol`,
  `diracSymbolSpatial`, `diracSymbol`, `diracSymbolSpatial_sq`, `diracSymbol_sq`,
  `fractionalLaplacian`, `fractionalSemigroup`.

## Formalization Notes

None.
-/

public section
open scoped ComplexConjugate Topology ENNReal NNReal ContDiff
namespace Papers.arxiv_2105_00355

open MeasureTheory Filter

private abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev ClN (n : ℕ) := ClComplex n n
private abbrev Lat (n : ℕ) (h : ℝ) := latticeSubgroup n h

/-! ### 1. Brillouin Zone $Q_h$, Momentum $L_2$, and Smooth Periodic Functions -/

/-- Brillouin zone $Q_h = (-\pi/h, \pi/h]^n \subset \mathbb{R}^n$. -/
def brillouinZone (n : ℕ) (h : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {ξ | ∀ j : Fin n, ξ.ofLp j ∈ Set.Ioc (-(Real.pi / h)) (Real.pi / h)}

@[simp, grind =] theorem mem_brillouinZone_iff {n : ℕ} {h : ℝ} {ξ : EuclideanSpace ℝ (Fin n)} :
    ξ ∈ brillouinZone n h ↔ ∀ j : Fin n, ξ.ofLp j ∈ Set.Ioc (-(Real.pi / h)) (Real.pi / h) := by
  rfl

/-- Measurability of the Brillouin zone $Q_h$ in $\mathbb{R}^n$. -/
theorem measurableSet_brillouinZone (n : ℕ) (h : ℝ) : MeasurableSet (brillouinZone n h) := by
  rw [show brillouinZone n h = ⋂ j : Fin n, (fun ξ : Rn n ↦ ξ.ofLp j) ⁻¹'
      Set.Ioc (-(Real.pi / h)) (Real.pi / h) by ext ξ; simp]
  exact MeasurableSet.iInter fun j ↦
    measurableSet_Ioc.preimage (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).measurable

/-- Momentum space $L_2(Q_h; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})$. -/
abbrev L2Brillouin (n : ℕ) (h : ℝ) : Type :=
  MeasureTheory.Lp (ClComplex n n) 2 (MeasureTheory.volume.restrict (brillouinZone n h))

/-- Brillouin-zone sesquilinear pairing
$\langle \mathbf{f}, \mathbf{g} \rangle_{Q_h} = \int_{Q_h} \mathbf{f}(\xi)^\dagger \mathbf{g}(\xi)
\, d\xi$. -/
noncomputable def qhInner {n : ℕ} (h : ℝ)
    (f g : EuclideanSpace ℝ (Fin n) → ClComplex n n) : ClComplex n n :=
  ∫ ξ in brillouinZone n h, dagConj (f ξ) * g ξ

/-- Unfolding equation for `qhInner`. -/
theorem qhInner_def {n : ℕ} (h : ℝ) (f g : EuclideanSpace ℝ (Fin n) → ClComplex n n) :
    qhInner h f g = ∫ ξ in brillouinZone n h, dagConj (f ξ) * g ξ := by rfl

/-- The scalar part of `qhInner h f g` agrees with the Hilbert inner product on `L2Brillouin`. -/
theorem scalarPart_qhInner_eq_inner {n : ℕ} (h : ℝ) (f g : L2Brillouin n h) :
    scalarPart (qhInner h f g) = @inner ℂ (L2Brillouin n h) _ f g := by
  let spR : ClN n →L[ℝ] ℂ := scalarPart.toContinuousLinearMap.restrictScalars ℝ
  have hint : Integrable (fun ξ ↦ dagConj (f ξ) * g ξ)
      (MeasureTheory.volume.restrict (brillouinZone n h)) := by
    refine ((memLp_one_iff_integrable.mp ((Lp.memLp f).norm.mul (Lp.memLp g).norm)).const_mul
      (Real.sqrt (2 ^ (n + n)))).mono'
      (by simpa [Pi.mul_def] using
        (((dagConjRealCLE n n).continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable f)).mul (Lp.aestronglyMeasurable g)))
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    have h1 := norm_mul_le (dagConj (f ξ)) (g ξ)
    rw [norm_dagConj, mul_assoc] at h1; dsimp only [Pi.mul_apply]; exact h1
  rw [qhInner_def]; change spR (∫ ξ in brillouinZone n h, dagConj (f ξ) * g ξ) = _
  rw [← spR.integral_comp_comm hint, L2.inner_def]
  exact setIntegral_congr_fun (measurableSet_brillouinZone n h) fun ξ _ ↦
    (inner_clComplex_eq (f ξ) (g ξ)).symm

/-- Space $C^\infty(Q_h; E)$ of smooth $\frac{2\pi}{h}\mathbb{Z}^n$-periodic test functions. -/
@[ext] structure SmoothPeriodicBrillouin (n : ℕ) (h : ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] where
  /-- Underlying function $\mathbb{R}^n \to E$. -/
  toFun : EuclideanSpace ℝ (Fin n) → E
  /-- $C^\infty$ smoothness on $\mathbb{R}^n$. -/
  smooth' : ContDiff ℝ ∞ toFun
  /-- $\frac{2\pi}{h}\mathbb{Z}^n$-periodicity. -/
  periodic' : ∀ (k : Fin n → ℤ) (ξ : EuclideanSpace ℝ (Fin n)),
    toFun (ξ + WithLp.toLp 2 (fun j ↦ (2 * Real.pi / h) * (k j : ℝ))) = toFun ξ

namespace SmoothPeriodicBrillouin
variable {n : ℕ} {h : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]

instance instFunLike : FunLike (SmoothPeriodicBrillouin n h E) (EuclideanSpace ℝ (Fin n)) E where
  coe := toFun; coe_injective := by rintro ⟨⟩ ⟨⟩ hfg; congr

instance instZero : Zero (SmoothPeriodicBrillouin n h E) := ⟨⟨0, contDiff_const, fun _ _ ↦ rfl⟩⟩

instance instAdd : Add (SmoothPeriodicBrillouin n h E) :=
  ⟨fun f g ↦ ⟨f.toFun + g.toFun, f.2.add g.2, fun k ξ ↦ by simp [f.3, g.3]⟩⟩

instance instNeg : Neg (SmoothPeriodicBrillouin n h E) :=
  ⟨fun f ↦ ⟨-f.toFun, f.2.neg, fun k ξ ↦ by simp [f.3]⟩⟩

instance instSub : Sub (SmoothPeriodicBrillouin n h E) :=
  ⟨fun f g ↦ ⟨f.toFun - g.toFun, f.2.sub g.2, fun k ξ ↦ by simp [f.3, g.3]⟩⟩

instance instSMulReal : SMul ℝ (SmoothPeriodicBrillouin n h E) :=
  ⟨fun r f ↦ ⟨r • f.toFun, f.2.const_smul r, fun k ξ ↦ by simp [f.3]⟩⟩

instance instSMulNat : SMul ℕ (SmoothPeriodicBrillouin n h E) :=
  ⟨fun m f ↦ ⟨m • f.toFun, by
    have h1 : m • f.toFun = (m : ℝ) • f.toFun := funext fun x ↦ (Nat.cast_smul_eq_nsmul ℝ m _).symm
    rw [h1]; exact ((m : ℝ) • f).2, fun k ξ ↦ by simp [f.3]⟩⟩

instance instSMulInt : SMul ℤ (SmoothPeriodicBrillouin n h E) :=
  ⟨fun m f ↦ ⟨m • f.toFun, by
    have h1 : m • f.toFun = (m : ℝ) • f.toFun := funext fun x ↦ (Int.cast_smul_eq_zsmul ℝ m _).symm
    rw [h1]; exact ((m : ℝ) • f).2, fun k ξ ↦ by simp [f.3]⟩⟩

instance instSMulComplex [IsScalarTower ℝ ℂ E] : SMul ℂ (SmoothPeriodicBrillouin n h E) :=
  ⟨fun z f ↦ ⟨z • f.toFun, by
    have h1 : z • f.toFun =
        fun ξ ↦ ((z • ContinuousLinearMap.id ℂ E).restrictScalars ℝ) (f.toFun ξ) := by
      ext; simp
    rw [h1]; exact ((z • ContinuousLinearMap.id ℂ E).restrictScalars ℝ).contDiff.comp f.2,
    fun k ξ ↦ by simp [f.3]⟩⟩

@[simp, grind =] theorem coe_zero : ⇑(0 : SmoothPeriodicBrillouin n h E) = 0 := by rfl
@[simp, grind =] theorem coe_add (f g : SmoothPeriodicBrillouin n h E) :
    ⇑(f + g) = ⇑f + ⇑g := by rfl
@[simp, grind =] theorem coe_neg (f : SmoothPeriodicBrillouin n h E) : ⇑(-f) = -⇑f := by rfl
@[simp, grind =] theorem coe_sub (f g : SmoothPeriodicBrillouin n h E) :
    ⇑(f - g) = ⇑f - ⇑g := by rfl
@[simp, grind =] theorem coe_real_smul (r : ℝ) (f : SmoothPeriodicBrillouin n h E) :
    ⇑(r • f) = r • ⇑f := by rfl
@[simp, grind =] theorem coe_smul [IsScalarTower ℝ ℂ E] (z : ℂ)
    (f : SmoothPeriodicBrillouin n h E) : ⇑(z • f) = z • ⇑f := by rfl

instance instAddCommGroup : AddCommGroup (SmoothPeriodicBrillouin n h E) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleReal : Module ℝ (SmoothPeriodicBrillouin n h E) :=
  DFunLike.coe_injective.module ℝ
    (AddMonoidHom.mk' (fun f : SmoothPeriodicBrillouin n h E ↦ ⇑f) coe_add) coe_real_smul

instance instModuleComplex [IsScalarTower ℝ ℂ E] : Module ℂ (SmoothPeriodicBrillouin n h E) :=
  DFunLike.coe_injective.module ℂ
    (AddMonoidHom.mk' (fun f : SmoothPeriodicBrillouin n h E ↦ ⇑f) coe_add) coe_smul
end SmoothPeriodicBrillouin

/-! ### 2. Discrete Fourier Transform, Inverse, and Discrete Convolution -/

section FourierOps
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Periodic extension of the discrete Fourier transform on $h\mathbb{Z}^n$. -/
noncomputable def discreteFourierPeriodic (h : ℝ) (Φ : latticeSubgroup n h → E)
    (ξ : EuclideanSpace ℝ (Fin n)) : E :=
  ((h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) • ∑' x : latticeSubgroup n h,
    Complex.exp (Complex.I * (@inner ℝ _ _ (x : EuclideanSpace ℝ (Fin n)) ξ : ℂ)) • Φ x

/-- Unfolding equation for `discreteFourierPeriodic`. -/
theorem discreteFourierPeriodic_def (h : ℝ) (Φ : latticeSubgroup n h → E)
    (ξ : EuclideanSpace ℝ (Fin n)) : discreteFourierPeriodic h Φ ξ =
      ((h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) • ∑' x : latticeSubgroup n h,
        Complex.exp (Complex.I * (@inner ℝ _ _ (x : EuclideanSpace ℝ (Fin n)) ξ : ℂ)) • Φ x := by
  rfl

/-- Discrete Fourier transform $\mathcal{F}_h \Phi$ supported on the Brillouin zone $Q_h$. -/
noncomputable def discreteFourier (h : ℝ) (Φ : latticeSubgroup n h → E)
    (ξ : EuclideanSpace ℝ (Fin n)) : E :=
  @ite _ (ξ ∈ brillouinZone n h) (Classical.propDecidable _) (discreteFourierPeriodic h Φ ξ) 0

/-- Unfolding equation for `discreteFourier`. -/
theorem discreteFourier_def (h : ℝ) (Φ : latticeSubgroup n h → E) (ξ : EuclideanSpace ℝ (Fin n)) :
    discreteFourier h Φ ξ = @ite _ (ξ ∈ brillouinZone n h) (Classical.propDecidable _)
      (discreteFourierPeriodic h Φ ξ) 0 := by rfl

@[simp, grind =] theorem discreteFourier_of_mem {h : ℝ} (Φ : latticeSubgroup n h → E)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ brillouinZone n h) :
    discreteFourier h Φ ξ = discreteFourierPeriodic h Φ ξ := by simp [discreteFourier_def, hξ]

@[simp, grind =] theorem discreteFourier_of_notMem {h : ℝ} (Φ : latticeSubgroup n h → E)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∉ brillouinZone n h) :
    discreteFourier h Φ ξ = 0 := by simp [discreteFourier_def, hξ]
end FourierOps

section Symbols
variable {n : ℕ}

/-- Discrete Laplacian symbol
$d_h(\xi)^2 = \sum_{j=1}^n \frac{4}{h^2} \sin^2(h\xi_j/2)$. -/
noncomputable def laplacianSymbol (h : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin n, (4 / h ^ 2) * Real.sin (h * ξ.ofLp j / 2) ^ 2

/-- Unfolding equation for `laplacianSymbol`. -/
theorem laplacianSymbol_def (h : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    laplacianSymbol h ξ = ∑ j : Fin n, (4 / h ^ 2) * Real.sin (h * ξ.ofLp j / 2) ^ 2 := by rfl

@[simp, grind =] theorem laplacianSymbol_apply (h : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    laplacianSymbol h ξ = ∑ j : Fin n, (4 / h ^ 2) * Real.sin (h * ξ.ofLp j / 2) ^ 2 := by rfl

/-- Nonnegativity $0 \le d_h(\xi)^2$. -/
theorem laplacianSymbol_nonneg (h : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : 0 ≤ laplacianSymbol h ξ :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (sq_nonneg _)

/-- Uniform upper bound $d_h(\xi)^2 \le 4n / h^2$. -/
theorem laplacianSymbol_le (h : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    laplacianSymbol h ξ ≤ 4 * (n : ℝ) / h ^ 2 := by
  calc laplacianSymbol h ξ ≤ ∑ _j : Fin n, (4 / h ^ 2) * 1 := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (Real.sin_sq_le_one _) (by positivity)
    _ = 4 * (n : ℝ) / h ^ 2 := by simp; ring

/-- Cosine identity $d_h(\xi)^2 = \sum_{j=1}^n \frac{2}{h^2}(1 - \cos(h\xi_j))$. -/
theorem laplacianSymbol_eq_sum_one_sub_cos (h : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    laplacianSymbol h ξ = ∑ j : Fin n, (2 / h ^ 2) * (1 - Real.cos (h * ξ.ofLp j)) := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsq : Real.sin (h * ξ.ofLp j / 2) ^ 2 = (1 - Real.cos (h * ξ.ofLp j)) / 2 := by
    rw [Real.sin_sq_eq_half_sub, two_mul, add_halves]; ring
  rw [hsq]; ring

/-- Jordan lower bound $\frac{4}{\pi^2} \|\xi\|^2 \le d_h(\xi)^2$ on the Brillouin zone $Q_h$. -/
theorem jordan_bound_laplacianSymbol {h : ℝ} (hh : 0 < h)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ brillouinZone n h) :
    (4 / Real.pi ^ 2) * ‖ξ‖ ^ 2 ≤ laplacianSymbol h ξ := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, laplacianSymbol_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hmem := mem_brillouinZone_iff.mp hξ j
  have habs : |h * ξ.ofLp j / 2| ≤ Real.pi / 2 := by
    rw [abs_le]; constructor <;> [nlinarith [hmem.1, mul_div_cancel₀ Real.pi hh.ne'];
      nlinarith [hmem.2, mul_div_cancel₀ Real.pi hh.ne']]
  have hsq := pow_le_pow_left₀ (by positivity) (Real.mul_abs_le_abs_sin habs) 2
  rw [mul_pow, sq_abs, sq_abs, show (2 / Real.pi) ^ 2 * (h * ξ.ofLp j / 2) ^ 2 =
    (h ^ 2 / 4) * ((4 / Real.pi ^ 2) * (ξ.ofLp j) ^ 2) by ring] at hsq
  calc (4 / Real.pi ^ 2) * (ξ.ofLp j) ^ 2
      = (4 / h ^ 2) * ((h ^ 2 / 4) * ((4 / Real.pi ^ 2) * (ξ.ofLp j) ^ 2)) := by
          field_simp [hh.ne']
    _ ≤ (4 / h ^ 2) * Real.sin (h * ξ.ofLp j / 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)

/-- Strict positivity $0 < d_h(\xi)^2$ for $\xi \in Q_h \setminus \{0\}$. -/
theorem laplacianSymbol_pos_of_mem_brillouinZone_ne_zero {h : ℝ} (hh : 0 < h)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ brillouinZone n h) (hne : ξ ≠ 0) :
    0 < laplacianSymbol h ξ :=
  lt_of_lt_of_le (mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hne)))
    (jordan_bound_laplacianSymbol hh hξ)

/-- Spatial discrete Dirac symbol $\mathbf{z}_h(\xi)$ in
$\mathbb{C} \otimes \mathcal{C}\ell_{n,n}$. -/
noncomputable def diracSymbolSpatial (h : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ClComplex n n :=
  ∑ j : Fin n, (-Complex.I * (Real.sin (h * ξ.ofLp j) / h : ℂ)) • eSpatialNeg n j +
    ∑ j : Fin n, ((1 - Real.cos (h * ξ.ofLp j)) / h : ℂ) • eSpatialPos n j

/-- Unfolding equation for `diracSymbolSpatial`. -/
theorem diracSymbolSpatial_def (h : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    diracSymbolSpatial h ξ =
      ∑ j : Fin n, (-Complex.I * (Real.sin (h * ξ.ofLp j) / h : ℂ)) • eSpatialNeg n j +
        ∑ j : Fin n, ((1 - Real.cos (h * ξ.ofLp j)) / h : ℂ) • eSpatialPos n j := by rfl

/-- Full discrete Dirac symbol $\mathbf{z}_h(\xi)$ embedded in
$\mathbb{C} \otimes \mathcal{C}\ell_{n+1,n+1}$. -/
noncomputable def diracSymbol (h : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ClComplex (n + 1) (n + 1) := embedSpatial n (diracSymbolSpatial h ξ)

/-- Unfolding equation for `diracSymbol`. -/
theorem diracSymbol_def (h : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    diracSymbol h ξ = embedSpatial n (diracSymbolSpatial h ξ) := by rfl

private theorem sum_smul_anticomm_sq (v : Fin n → ClN n) (c : ℂ)
    (hv : ∀ j k, v j * v k + v k * v j = if j = k then c • (1 : ClN n) else 0) (a : Fin n → ℂ) :
    (∑ j : Fin n, a j • v j) * (∑ j : Fin n, a j • v j) =
      algebraMap ℂ (ClN n) (∑ j : Fin n, (c / 2) * a j ^ 2) := by
  classical
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  have h2 : (2 : ℂ) • (∑ j : Fin n, ∑ k : Fin n, (a j * a k) • (v j * v k)) =
      ∑ j : Fin n, ∑ k : Fin n, (a j * a k) • (v j * v k + v k * v j) := by
    rw [two_smul]; conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_comm (a k) (a j), ← smul_add]
  have heval : (2 : ℂ) • (∑ j : Fin n, ∑ k : Fin n, (a j * a k) • (v j * v k)) =
      (2 : ℂ) • ∑ j : Fin n, ((c / 2) * a j ^ 2) • (1 : ClN n) := by
    rw [h2]; simp_rw [hv, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj.symm]) (by simp)]
    simp only [↓reduceIte, ← sq, smul_smul]; congr 1; ring
  rw [smul_right_injective (ClN n) (by norm_num : (2 : ℂ) ≠ 0) heval,
    ← Finset.sum_smul, Algebra.algebraMap_eq_smul_one]

/-- Algebraic symbol factorization $\mathbf{z}_h(\xi)^2 = d_h(\xi)^2$ in
$\mathbb{C} \otimes \mathcal{C}\ell_{n,n}$. -/
theorem diracSymbolSpatial_sq (h : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    diracSymbolSpatial h ξ * diracSymbolSpatial h ξ =
      algebraMap ℝ (ClComplex n n) (laplacianSymbol h ξ) := by
  let a : Fin n → ℂ := fun j ↦ -Complex.I * (Real.sin (h * ξ.ofLp j) / h : ℂ)
  let b : Fin n → ℂ := fun j ↦ ((1 - Real.cos (h * ξ.ofLp j)) / h : ℂ)
  have hcross : (∑ j, a j • eSpatialNeg n j) * (∑ j, b j • eSpatialPos n j) +
      (∑ j, b j • eSpatialPos n j) * (∑ j, a j • eSpatialNeg n j) = 0 := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun k j ↦ (b k • eSpatialPos n k) * (a j • eSpatialNeg n j)),
      ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun k _ ↦ by
        rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
          mul_comm (b k) (a j), ← smul_add, eSpatialNeg_mul_eSpatialPos_add, smul_zero]
  have hneg : ∀ j k : Fin n,
      eSpatialNeg n j * eSpatialNeg n k + eSpatialNeg n k * eSpatialNeg n j =
      if j = k then (-2 : ℂ) • (1 : ClN n) else 0 := fun j k ↦ by
    rw [eSpatialNeg_anticomm]; split_ifs <;> simp [Algebra.smul_def, map_neg, map_ofNat]
  have hpos : ∀ j k : Fin n,
      eSpatialPos n j * eSpatialPos n k + eSpatialPos n k * eSpatialPos n j =
      if j = k then (2 : ℂ) • (1 : ClN n) else 0 := fun j k ↦ by
    rw [eSpatialPos_anticomm]; split_ifs <;> simp [Algebra.smul_def, map_ofNat]
  rw [diracSymbolSpatial_def, add_mul, mul_add, mul_add, add_assoc,
    ← add_assoc (_ * _) (_ * _) (_ * _),
    hcross, zero_add, sum_smul_anticomm_sq (eSpatialNeg n) (-2) hneg a,
    sum_smul_anticomm_sq (eSpatialPos n) 2 hpos b, ← map_add, laplacianSymbol_eq_sum_one_sub_cos,
    IsScalarTower.algebraMap_apply ℝ ℂ (ClN n), Complex.coe_algebraMap, Complex.ofReal_sum]
  congr 1; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [a, b]
  have hsc : (Real.sin (h * ξ.ofLp j) : ℂ) ^ 2 + (Real.cos (h * ξ.ofLp j) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (h * ξ.ofLp j)
  simp only [div_eq_mul_inv, neg_mul, mul_pow, neg_sq, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
  rw [Complex.I_sq]; linear_combination ((h : ℂ)⁻¹ ^ 2) * hsc

/-- Algebraic symbol factorization $\mathbf{z}_h(\xi)^2 = d_h(\xi)^2$ in
$\mathbb{C} \otimes \mathcal{C}\ell_{n+1,n+1}$. -/
theorem diracSymbol_sq (h : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    diracSymbol h ξ * diracSymbol h ξ =
      algebraMap ℝ (ClComplex (n + 1) (n + 1)) (laplacianSymbol h ξ) := by
  rw [diracSymbol_def, ← map_mul, diracSymbolSpatial_sq,
    IsScalarTower.algebraMap_apply ℝ ℂ (ClN n),
    IsScalarTower.algebraMap_apply ℝ ℂ (ClComplex (n + 1) (n + 1)), AlgHom.commutes]
end Symbols

section FourierInvOps
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]

/-- Inverse discrete Fourier transform $\widehat{g}_h = \mathcal{F}_h^{-1} g$. -/
noncomputable def discreteFourierInv (h : ℝ) (g : EuclideanSpace ℝ (Fin n) → E)
    (x : latticeSubgroup n h) : E :=
  (((2 * Real.pi) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) • ∫ ξ in brillouinZone n h,
    Complex.exp (-Complex.I * (@inner ℝ _ _ (x : EuclideanSpace ℝ (Fin n)) ξ : ℂ)) • g ξ

/-- Unfolding equation for `discreteFourierInv`. -/
theorem discreteFourierInv_def (h : ℝ) (g : EuclideanSpace ℝ (Fin n) → E)
    (x : latticeSubgroup n h) : discreteFourierInv h g x =
      (((2 * Real.pi) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) • ∫ ξ in brillouinZone n h,
        Complex.exp (-Complex.I * (@inner ℝ _ _ (x : EuclideanSpace ℝ (Fin n)) ξ : ℂ)) • g ξ := by
  rfl

@[simp, grind =] theorem discreteFourierInv_apply (h : ℝ) (g : EuclideanSpace ℝ (Fin n) → E)
    (x : latticeSubgroup n h) : discreteFourierInv h g x =
      (((2 * Real.pi) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) • ∫ ξ in brillouinZone n h,
        Complex.exp (-Complex.I * (@inner ℝ _ _ (x : EuclideanSpace ℝ (Fin n)) ξ : ℂ)) • g ξ := by
  rfl

/-- Fractional discrete Laplacian $(-\Delta_h)^\sigma \Phi$. -/
noncomputable def fractionalLaplacian (h σ : ℝ) (Φ : latticeSubgroup n h → E)
    (x : latticeSubgroup n h) : E :=
  discreteFourierInv h (fun ξ ↦ ((laplacianSymbol h ξ ^ σ : ℝ) : ℂ) • discreteFourier h Φ ξ) x

/-- Unfolding equation for `fractionalLaplacian`. -/
theorem fractionalLaplacian_def (h σ : ℝ) (Φ : latticeSubgroup n h → E)
    (x : latticeSubgroup n h) : fractionalLaplacian h σ Φ x = discreteFourierInv h
      (fun ξ ↦ ((laplacianSymbol h ξ ^ σ : ℝ) : ℂ) • discreteFourier h Φ ξ) x := by rfl

@[simp, grind =] theorem fractionalLaplacian_apply (h σ : ℝ) (Φ : latticeSubgroup n h → E)
    (x : latticeSubgroup n h) : fractionalLaplacian h σ Φ x = discreteFourierInv h
      (fun ξ ↦ ((laplacianSymbol h ξ ^ σ : ℝ) : ℂ) • discreteFourier h Φ ξ) x := by rfl

/-- Fractional semidiscrete analytic semigroup $\exp(-t e^{i\theta}(-\Delta_h)^\alpha)\Phi$. -/
noncomputable def fractionalSemigroup (h α θ t : ℝ) (Φ : latticeSubgroup n h → E)
    (x : latticeSubgroup n h) : E :=
  discreteFourierInv h (fun ξ ↦
    Complex.exp (-(t : ℂ) * Complex.exp (Complex.I * θ) * (laplacianSymbol h ξ ^ α : ℝ)) •
      discreteFourier h Φ ξ) x

/-- Unfolding equation for `fractionalSemigroup`. -/
theorem fractionalSemigroup_def (h α θ t : ℝ) (Φ : latticeSubgroup n h → E)
    (x : latticeSubgroup n h) : fractionalSemigroup h α θ t Φ x = discreteFourierInv h (fun ξ ↦
      Complex.exp (-(t : ℂ) * Complex.exp (Complex.I * θ) * (laplacianSymbol h ξ ^ α : ℝ)) •
        discreteFourier h Φ ξ) x := by rfl

@[simp, grind =] theorem fractionalSemigroup_apply (h α θ t : ℝ) (Φ : latticeSubgroup n h → E)
    (x : latticeSubgroup n h) : fractionalSemigroup h α θ t Φ x = discreteFourierInv h (fun ξ ↦
      Complex.exp (-(t : ℂ) * Complex.exp (Complex.I * θ) * (laplacianSymbol h ξ ^ α : ℝ)) •
        discreteFourier h Φ ξ) x := by rfl
end FourierInvOps

/-- Dagger-reflection involution $\widetilde{\Phi}(x) = [\Phi(-x)]^\dagger$. -/
noncomputable def tildeConj {n p q : ℕ} {h : ℝ} (Φ : latticeSubgroup n h → ClComplex p q)
    (x : latticeSubgroup n h) : ClComplex p q := dagConj (Φ (-x))

/-- Unfolding equation for `tildeConj`. -/
theorem tildeConj_def {n p q : ℕ} {h : ℝ} (Φ : latticeSubgroup n h → ClComplex p q)
    (x : latticeSubgroup n h) : tildeConj Φ x = dagConj (Φ (-x)) := by rfl

@[simp, grind =] theorem tildeConj_apply {n p q : ℕ} {h : ℝ}
    (Φ : latticeSubgroup n h → ClComplex p q) (x : latticeSubgroup n h) :
    tildeConj Φ x = dagConj (Φ (-x)) := by rfl

/-- Discrete convolution
$(\Psi \star_h \Phi)(x) = \sum_{y \in h\mathbb{Z}^n} h^n \Phi(y) \Psi(x - y)$. -/
noncomputable def discreteConv {n p q : ℕ} (h : ℝ)
    (Ψ Φ : latticeSubgroup n h → ClComplex p q) (x : latticeSubgroup n h) : ClComplex p q :=
  (h ^ n : ℝ) • ∑' y : latticeSubgroup n h, Φ y * Ψ (x - y)

/-- Unfolding equation for `discreteConv`. -/
theorem discreteConv_def {n p q : ℕ} (h : ℝ) (Ψ Φ : latticeSubgroup n h → ClComplex p q)
    (x : latticeSubgroup n h) :
    discreteConv h Ψ Φ x = (h ^ n : ℝ) • ∑' y : latticeSubgroup n h, Φ y * Ψ (x - y) := by rfl

@[simp, grind =] theorem discreteConv_apply {n p q : ℕ} (h : ℝ)
    (Ψ Φ : latticeSubgroup n h → ClComplex p q) (x : latticeSubgroup n h) :
    discreteConv h Ψ Φ x = (h ^ n : ℝ) • ∑' y : latticeSubgroup n h, Φ y * Ψ (x - y) := by rfl

/-- Commutation of a continuous $\mathbb{C}$-linear map with `discreteFourier`. -/
theorem ContinuousLinearMap.comp_discreteFourier {n : ℕ} {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →L[ℂ] F)
    (h : ℝ) (Φ : latticeSubgroup n h → E) (ξ : EuclideanSpace ℝ (Fin n))
    (hsum : Summable (fun x : latticeSubgroup n h ↦
      Complex.exp (Complex.I * (@inner ℝ _ _ (x : EuclideanSpace ℝ (Fin n)) ξ : ℂ)) • Φ x)) :
    L (discreteFourier h Φ ξ) = discreteFourier h (fun x ↦ L (Φ x)) ξ := by
  classical
  by_cases hξ : ξ ∈ brillouinZone n h
  · rw [discreteFourier_of_mem Φ hξ, discreteFourier_of_mem _ hξ, discreteFourierPeriodic_def,
      discreteFourierPeriodic_def, L.map_smul, L.map_tsum hsum]
    congr 2; ext x; rw [L.map_smul]
  · rw [discreteFourier_of_notMem Φ hξ, discreteFourier_of_notMem _ hξ, L.map_zero]

section CompCLM
variable {n : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Commutation of a continuous $\mathbb{C}$-linear map with `discreteFourierInv`. -/
theorem ContinuousLinearMap.comp_discreteFourierInv (L : E →L[ℂ] F) (h : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → E) (x : latticeSubgroup n h)
    (hint : IntegrableOn (fun ξ ↦
      Complex.exp (-Complex.I * (@inner ℝ _ _ (x : EuclideanSpace ℝ (Fin n)) ξ : ℂ)) • g ξ)
      (brillouinZone n h)) :
    L (discreteFourierInv h g x) = discreteFourierInv h (fun ξ ↦ L (g ξ)) x := by
  rw [discreteFourierInv_def, discreteFourierInv_def, L.map_smul]
  congr 1; change (L.restrictScalars ℝ) (∫ ξ in brillouinZone n h, _) = _
  rw [← (L.restrictScalars ℝ).integral_comp_comm hint]
  refine setIntegral_congr_fun (measurableSet_brillouinZone n h) fun ξ _ ↦ ?_
  change L (_ • g ξ) = _; exact L.map_smul _ _

private theorem comp_fourierMultiplier (L : E →L[ℂ] F) (h : ℝ)
    (m : EuclideanSpace ℝ (Fin n) → ℂ) (Φ : Lat n h → E) (x : Lat n h)
    (hsum : ∀ ξ ∈ brillouinZone n h, Summable (fun y : Lat n h ↦
      Complex.exp (Complex.I * (@inner ℝ _ _ (y : Rn n) ξ : ℂ)) • Φ y))
    (hint : IntegrableOn (fun ξ ↦
      Complex.exp (-Complex.I * (@inner ℝ _ _ (x : Rn n) ξ : ℂ)) •
        (m ξ • discreteFourier h Φ ξ)) (brillouinZone n h)) :
    L (discreteFourierInv h (fun ξ ↦ m ξ • discreteFourier h Φ ξ) x) =
      discreteFourierInv h (fun ξ ↦ m ξ • discreteFourier h (fun y ↦ L (Φ y)) ξ) x := by
  rw [ContinuousLinearMap.comp_discreteFourierInv L h _ x hint]
  refine congrArg (fun u ↦ discreteFourierInv h u x) (funext fun ξ ↦ ?_)
  by_cases hξ : ξ ∈ brillouinZone n h
  · rw [L.map_smul, ContinuousLinearMap.comp_discreteFourier L h Φ ξ (hsum ξ hξ)]
  · simp [discreteFourier_of_notMem, hξ]

/-- Commutation of a continuous $\mathbb{C}$-linear map with `fractionalLaplacian`. -/
theorem ContinuousLinearMap.comp_fractionalLaplacian (L : E →L[ℂ] F) (h σ : ℝ)
    (Φ : latticeSubgroup n h → E) (x : latticeSubgroup n h)
    (hsum : ∀ ξ ∈ brillouinZone n h, Summable (fun y : latticeSubgroup n h ↦
      Complex.exp (Complex.I * (@inner ℝ _ _ (y : EuclideanSpace ℝ (Fin n)) ξ : ℂ)) • Φ y))
    (hint : IntegrableOn (fun ξ ↦
      Complex.exp (-Complex.I * (@inner ℝ _ _ (x : EuclideanSpace ℝ (Fin n)) ξ : ℂ)) •
        (((laplacianSymbol h ξ ^ σ : ℝ) : ℂ) • discreteFourier h Φ ξ)) (brillouinZone n h)) :
    L (fractionalLaplacian h σ Φ x) = fractionalLaplacian h σ (fun y ↦ L (Φ y)) x :=
  comp_fourierMultiplier L h _ Φ x hsum hint

/-- Commutation of a continuous $\mathbb{C}$-linear map with `fractionalSemigroup`. -/
theorem ContinuousLinearMap.comp_fractionalSemigroup (L : E →L[ℂ] F) (h α θ t : ℝ)
    (Φ : latticeSubgroup n h → E) (x : latticeSubgroup n h)
    (hsum : ∀ ξ ∈ brillouinZone n h, Summable (fun y : latticeSubgroup n h ↦
      Complex.exp (Complex.I * (@inner ℝ _ _ (y : EuclideanSpace ℝ (Fin n)) ξ : ℂ)) • Φ y))
    (hint : IntegrableOn (fun ξ ↦
      Complex.exp (-Complex.I * (@inner ℝ _ _ (x : EuclideanSpace ℝ (Fin n)) ξ : ℂ)) •
        (Complex.exp (-(t : ℂ) * Complex.exp (Complex.I * θ) * (laplacianSymbol h ξ ^ α : ℝ)) •
          discreteFourier h Φ ξ)) (brillouinZone n h)) :
    L (fractionalSemigroup h α θ t Φ x) = fractionalSemigroup h α θ t (fun y ↦ L (Φ y)) x :=
  comp_fourierMultiplier L h _ Φ x hsum hint
end CompCLM

end Papers.arxiv_2105_00355
