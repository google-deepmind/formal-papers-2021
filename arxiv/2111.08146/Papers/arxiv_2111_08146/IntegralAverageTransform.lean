module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Galvis, Freddy Hernández-Romero,
   Francisco Gómez, "A note on averaging prediction accuracy, Green's functions and other
   kernels", arXiv:2111.08146 (v2), https://arxiv.org/abs/2111.08146. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Potential
public import TauCeti.Analysis.PDE.GreenFunction.HalfSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.ContDiff.Translation
import TauCeti.Analysis.Calculus.RadialPrimitive
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Group.Integral

/-!
# The Integral Average Transform and Fundamental Solutions of the Laplace Equation

Formalization of Section 3 of J. Galvis, F. Hernández-Romero, and F. Gómez,
*"A note on averaging prediction accuracy, Green's functions and other kernels"*,
arXiv:2111.08146v2, under standard Lean axioms.

## Main declarations

* `integralAverageTransform`, `iatKernel`, `integralAverageTransform_eq_integral_iatKernel`,
  `kernelLevelRegion`, `kernelLevelWeight`, `integral_kernelLevelWeight_eq_kernel`: the integral
  average transform, its two-variable kernel, Fubini equivalence, and inverse level-set formula.
* `truncatedLaplaceKernel`, `laplaceTruncConst`, `laplaceFundamentalSol`,
  `truncatedLaplaceKernel_eq_add_laplaceFundamentalSol`, `poissonBallIAT`,
  `laplacian_poissonBallIAT`, `laplacian_truncatedPoissonBallIAT_two`: ball-average kernels and
  Poisson solutions $-\Delta u = f$ on $\mathbb{R}^n$ ($n \ge 3$ and truncated $n = 2$).
* `mean_value_poisson_ball`, `halfSpaceCutBallIAT`, `oddHalfSpaceExt`, `halfSpaceExtIAT`,
  `laplacian_halfSpaceCutBallIAT`, `laplacian_halfSpaceExtIAT`,
  `laplacian_halfSpaceCutBallIAT_two`, `laplacian_halfSpaceExtIAT_two`: generalized mean value
  property and Dirichlet Poisson solutions on $\mathbb{R}^n_+$ ($n \ge 3$ and $n = 2$).

## Source correspondence

* Theorem 3.1 & inverse kernel (`main.tex:435-494`): `integralAverageTransform`, `iatKernel`,
  `integralAverageTransform_eq_integral_iatKernel`, `sublevelRegion`,
  `integral_kernelLevelWeight_eq_kernel`.
* Section 3.1, Theorem 3.2 & Remark 3 (`main.tex:513-629`): `truncatedLaplaceKernel_two_eq`,
  `truncatedLaplaceKernel_ge_three_eq`, `truncatedLaplaceKernel_eq_add_laplaceFundamentalSol`,
  `laplacian_poissonBallIAT`, `laplacian_truncatedPoissonBallIAT_two`.
* Theorems 3.3, 3.4, 3.5 & Remark 4 (`main.tex:636-787`): `mean_value_poisson_ball`,
  `halfSpaceCutBallIAT_eq_halfSpaceExtIAT`, `laplacian_halfSpaceExtIAT`,
  `laplacian_halfSpaceCutBallIAT`, `halfSpaceCutBallIAT_eq_zero_of_mem_halfSpaceBoundary`,
  `halfSpaceExtIAT_two_eq_integral_sub`, `laplacian_halfSpaceExtIAT_two`,
  `laplacian_halfSpaceCutBallIAT_two`.
-/

public section

namespace Papers.arxiv_2111_08146

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Convolution RealInnerProductSpace

private abbrev E (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-! ### General Integral Average Transform -/

/-- The integral average transform of $f : \mathbb{R}^n \to \mathbb{R}$ with respect to regions
$B(s, \mathbf{x}) \subset \mathbb{R}^n$ and weight $\lambda(s, \mathbf{x})$. -/
noncomputable def integralAverageTransform {n : ℕ}
    (B : ℝ → EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)))
    (lam : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ s : ℝ, (lam s x / volume.real (B s x)) * ∫ y in B s x, f y
/-- Defining formula for `integralAverageTransform`. -/
theorem integralAverageTransform_def {n : ℕ}
    (B : ℝ → EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)))
    (lam : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    integralAverageTransform B lam f x =
      ∫ s : ℝ, (lam s x / volume.real (B s x)) * ∫ y in B s x, f y := by rfl
/-- The integral average transform written in terms of $\fint_{B_{s, \mathbf{x}}} f$. -/
theorem integralAverageTransform_eq_integral_setAverage {n : ℕ}
    (B : ℝ → EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)))
    (lam : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    integralAverageTransform B lam f x = ∫ s : ℝ, lam s x * (⨍ y in B s x, f y) := by
  rw [integralAverageTransform_def]; exact integral_congr_ae (ae_of_all _ fun s ↦ by
    dsimp only; rw [setAverage_eq, smul_eq_mul, div_eq_mul_inv, mul_assoc])
/-- The two-variable kernel associated with an integral average transform: $K(\mathbf{y},
\mathbf{x}) = \int_{\mathbb{R}} (\lambda(s, \mathbf{x}) / |B_{s, \mathbf{x}}|) \mathbf{1}_{B_{s,
\mathbf{x}}}(\mathbf{y})\,ds$. -/
noncomputable def iatKernel {n : ℕ}
    (B : ℝ → EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)))
    (lam : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (y x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ s : ℝ, (lam s x / volume.real (B s x)) * (B s x).indicator (fun _ ↦ (1 : ℝ)) y
/-- Defining formula for `iatKernel`. -/
theorem iatKernel_def {n : ℕ} (B : ℝ → EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)))
    (lam : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (y x : EuclideanSpace ℝ (Fin n)) :
    iatKernel B lam y x =
      ∫ s : ℝ, (lam s x / volume.real (B s x)) * (B s x).indicator (fun _ ↦ (1 : ℝ)) y := by rfl
/-- Equivalence between the integral average transform and integration against its associated
kernel $K(\mathbf{y}, \mathbf{x})$. -/
theorem integralAverageTransform_eq_integral_iatKernel {n : ℕ}
    (B : ℝ → EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)))
    (lam : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hB : ∀ s, MeasurableSet (B s x)) (hint : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      (lam p.1 x / volume.real (B p.1 x)) * (B p.1 x).indicator f p.2) (volume.prod volume)) :
    integralAverageTransform B lam f x = ∫ y, f y * iatKernel B lam y x := by
  rw [integralAverageTransform_def]
  have h1 : (∫ s : ℝ, (lam s x / volume.real (B s x)) * ∫ y in B s x, f y) =
      ∫ s : ℝ, ∫ y : E n, (lam s x / volume.real (B s x)) * (B s x).indicator f y :=
    integral_congr_ae (ae_of_all _ fun s ↦ by
      dsimp only; rw [← integral_indicator (hB s), ← integral_const_mul])
  rw [h1, integral_integral_swap hint]; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only; rw [iatKernel_def, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun s ↦ by
    dsimp only; by_cases hy : y ∈ B s x <;> simp [hy, mul_comm])
/-- The sublevel-set region $B_{s, \mathbf{x}} = \psi_{\mathbf{x}}^{-1}((-\infty, s))$. -/
def sublevelRegion {n : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) := (ψ x) ⁻¹' Set.Iio s
/-- Defining formula for `sublevelRegion`. -/
theorem sublevelRegion_def {n : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) : sublevelRegion ψ s x = (ψ x) ⁻¹' Set.Iio s := by rfl
/-- Membership in `sublevelRegion ψ s x` is characterized by $\psi_{\mathbf{x}}(\mathbf{y}) <
s$. -/
@[simp, grind =]
theorem mem_sublevelRegion {n : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (s : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : y ∈ sublevelRegion ψ s x ↔ ψ x y < s := Iff.rfl
/-- The superlevel region $B_{s, \mathbf{x}} = \{\mathbf{z} \in \mathbb{R}^n : s^{-1/q} <
K(\mathbf{z}, \mathbf{x})\}$. -/
noncomputable def kernelLevelRegion {n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (q s : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | s ^ (-(1 / q)) < K z x}
/-- Defining formula for `kernelLevelRegion`. -/
theorem kernelLevelRegion_def {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (q s : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    kernelLevelRegion K q s x = {z | s ^ (-(1 / q)) < K z x} := by rfl
/-- Membership in `kernelLevelRegion K q s x`. -/
@[simp, grind =]
theorem mem_kernelLevelRegion {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (q s : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    y ∈ kernelLevelRegion K q s x ↔ s ^ (-(1 / q)) < K y x := Iff.rfl
/-- The weight $\lambda(s, \mathbf{x}) = \frac{1}{q s^{1/q + 1}} |B_{s, \mathbf{x}}|$ for $s >
0$ (and $0$ otherwise) used to recover a positive kernel $K$ from superlevel averages. -/
noncomputable def kernelLevelWeight {n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (q s : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if 0 < s then (1 / (q * s ^ (1 / q + 1))) * volume.real (kernelLevelRegion K q s x) else 0
/-- Defining formula for `kernelLevelWeight`. -/
theorem kernelLevelWeight_def {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (q s : ℝ) (x : EuclideanSpace ℝ (Fin n)) : kernelLevelWeight K q s x =
      if 0 < s then (1 / (q * s ^ (1 / q + 1))) * volume.real (kernelLevelRegion K q s x)
      else 0 := by rfl
/-- For positive `s`, `q`, and $K(\mathbf{y}, \mathbf{x})$, $s^{-1/q} < K(\mathbf{y},
\mathbf{x}) \iff K(\mathbf{y}, \mathbf{x})^{-q} < s$. -/
theorem mem_kernelLevelRegion_iff_rpow_neg_lt {n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    {q s : ℝ} {x y : EuclideanSpace ℝ (Fin n)} (hq : 0 < q) (hs : 0 < s) (hK : 0 < K y x) :
    y ∈ kernelLevelRegion K q s x ↔ (K y x) ^ (-q) < s := by
  rw [mem_kernelLevelRegion]; have hqneg : -q < 0 := neg_lt_zero.mpr hq
  have hinvneg : -(1 / q) < 0 := neg_lt_zero.mpr (one_div_pos.mpr hq)
  constructor <;> intro h
  · have h1 := Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hs _) h hqneg
    rwa [← Real.rpow_mul hs.le, neg_mul_neg, one_div_mul_cancel hq.ne', Real.rpow_one] at h1
  · have h1 := Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hK _) h hinvneg
    rwa [← Real.rpow_mul hK.le, neg_mul_neg, mul_one_div_cancel hq.ne', Real.rpow_one] at h1
/-- Evaluating $\int_{a}^{\infty} \frac{1}{q s^{1/q + 1}}\,ds = a^{-1/q}$ for $a, q > 0$. -/
theorem integral_Ioi_one_div_mul_rpow_one_div_add_one {q a : ℝ} (hq : 0 < q) (ha : 0 < a) :
    ∫ s in Set.Ioi a, 1 / (q * s ^ (1 / q + 1)) = a ^ (-(1 / q)) := by
  let g : ℝ → ℝ := fun s ↦ -(s ^ (-(1 / q)))
  let g' : ℝ → ℝ := fun s ↦ 1 / (q * s ^ (1 / q + 1))
  have hderiv : ∀ s ∈ Set.Ici a, HasDerivAt g (g' s) s := fun s hs ↦ by
    have hspos : 0 < s := ha.trans_le hs
    refine (Real.hasDerivAt_rpow_const (p := -(1 / q)) (Or.inl hspos.ne')).neg.congr_deriv ?_
    dsimp [g']; rw [show -(1 / q) - 1 = -(1 / q + 1) by ring, Real.rpow_neg hspos.le]; ring
  have hg'pos : ∀ s ∈ Set.Ioi a, 0 ≤ g' s := fun s hs ↦ by
    have : 0 < s := ha.trans hs; dsimp [g']; positivity
  have hlim : Tendsto g atTop (𝓝 0) := by
    simpa [g] using (tendsto_rpow_neg_atTop (one_div_pos.mpr hq)).neg
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg'pos hlim
  dsimp [g, g'] at hint; linarith
/-- Representing a positive kernel $K(\mathbf{y}, \mathbf{x}) > 0$ as the associated kernel of
an integral average transform over `kernelLevelRegion K q s x` with `kernelLevelWeight K q s x`. -/
theorem integral_kernelLevelWeight_eq_kernel {n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    {q : ℝ} {x y : EuclideanSpace ℝ (Fin n)} (hq : 0 < q) (hK : 0 < K y x)
    (hvol : ∀ s, (K y x) ^ (-q) < s → 0 < volume.real (kernelLevelRegion K q s x)) :
    (∫ s in Set.Ioi (0 : ℝ), (kernelLevelWeight K q s x / volume.real (kernelLevelRegion K q s x)) *
        (kernelLevelRegion K q s x).indicator (fun _ ↦ (1 : ℝ)) y) = K y x := by
  have ha : 0 < (K y x) ^ (-q) := Real.rpow_pos_of_pos hK _
  have hsub : Set.Ioi (0 : ℝ) ∩ Set.Ioi ((K y x) ^ (-q)) = Set.Ioi ((K y x) ^ (-q)) :=
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi ha.le)
  have hcongr : (∫ s in Set.Ioi (0 : ℝ),
        (kernelLevelWeight K q s x / volume.real (kernelLevelRegion K q s x)) *
          (kernelLevelRegion K q s x).indicator (fun _ ↦ (1 : ℝ)) y) =
      ∫ s in Set.Ioi ((K y x) ^ (-q)), 1 / (q * s ^ (1 / q + 1)) := by
    rw [← hsub, ← setIntegral_indicator measurableSet_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hspos : 0 < s := hs; by_cases hsy : (K y x) ^ (-q) < s
    · have hv : volume.real (kernelLevelRegion K q s x) ≠ 0 := (hvol s hsy).ne'
      have hmem : y ∈ kernelLevelRegion K q s x :=
        (mem_kernelLevelRegion_iff_rpow_neg_lt K hq hspos hK).mpr hsy
      have hmemI : s ∈ Set.Ioi ((K y x) ^ (-q)) := hsy
      simp [kernelLevelWeight, hspos, hmem, hmemI, mul_div_cancel_right₀ _ hv]
    · have hnotmem : y ∉ kernelLevelRegion K q s x := by
        rwa [mem_kernelLevelRegion_iff_rpow_neg_lt K hq hspos hK]
      have hnotmemI : s ∉ Set.Ioi ((K y x) ^ (-q)) := hsy; simp [hnotmem, hnotmemI]
  rw [hcongr, integral_Ioi_one_div_mul_rpow_one_div_add_one hq ha,
    ← Real.rpow_mul hK.le, neg_mul_neg, mul_one_div_cancel hq.ne', Real.rpow_one]

/-! ### Section 3.1: Fundamental Solution of the Laplace Equation as an IAT -/

/-- The radial ball weight $\lambda(s) = s / n$ for $s \ge 0$ and $n \ge 2$ (and $0$ otherwise). -/
noncomputable def laplaceWeight (n : ℕ) (s : ℝ) : ℝ :=
  if 0 ≤ s ∧ 2 ≤ n then s / (n : ℝ) else 0
/-- Defining formula for `laplaceWeight`. -/
theorem laplaceWeight_def (n : ℕ) (s : ℝ) :
    laplaceWeight n s = if 0 ≤ s ∧ 2 ≤ n then s / (n : ℝ) else 0 := by rfl
/-- Evaluation of `laplaceWeight` for $s \ge 0$ and $n \ge 2$. -/
@[simp] theorem laplaceWeight_of_nonneg {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (hn : 2 ≤ n) :
    laplaceWeight n s = s / (n : ℝ) := by simp [laplaceWeight, hs, hn]
/-- Volume of a Euclidean ball of positive radius $s$ in $\mathbb{R}^n$: $|B_s(\mathbf{x})| =
\omega_n s^n$. -/
theorem volume_real_ball_eq_unitBall_mul_pow {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {s : ℝ} (hs : 0 < s) : volume.real (Metric.ball x s) =
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) * s ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : Metric.ball x s = Metric.ball (0 : E 0) 1 := by
      ext y; simp [Subsingleton.elim y x, Subsingleton.elim x 0, hs]
    simp [h1]
  · have : Nontrivial (E n) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin] using hn)
    rw [measureReal_def, Measure.addHaar_ball volume x hs.le, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hs.le n), ← measureReal_def, mul_comm]
/-- For $n \ge 2$ and $s > 0$, $\lambda(s) / |B_s(\mathbf{x})| = 1 / (n \omega_n s^{n-1})$. -/
theorem laplaceWeight_div_volume_real_ball {n : ℕ} (hn : 2 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) :
    laplaceWeight n s / volume.real (Metric.ball x s) =
      1 / ((n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) * s ^ (n - 1)) := by
  rw [laplaceWeight_of_nonneg hs.le hn, volume_real_ball_eq_unitBall_mul_pow x hs]
  have hs0 : s ≠ 0 := hs.ne'
  have hpow : s ^ n = s ^ (n - 1) * s := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [hpow]; field_simp
/-- The truncated ball-average kernel on $(0, R)$: $K_R(\mathbf{y}, \mathbf{x}) = \int_0^R
\frac{1}{n \omega_n s^{n-1}} \mathbf{1}_{B_s(\mathbf{x})}(\mathbf{y})\,ds$. -/
noncomputable def truncatedLaplaceKernel (n : ℕ) (R : ℝ) (y x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ s in Set.Ioo (0 : ℝ) R, (1 / ((n : ℝ) * volume.real (Metric.ball (0 : E n) 1) * s ^ (n - 1))) *
      (Metric.ball x s).indicator (fun _ ↦ (1 : ℝ)) y
/-- Defining formula for `truncatedLaplaceKernel`. -/
theorem truncatedLaplaceKernel_def (n : ℕ) (R : ℝ) (y x : EuclideanSpace ℝ (Fin n)) :
    truncatedLaplaceKernel n R y x = ∫ s in Set.Ioo (0 : ℝ) R,
        (1 / ((n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          s ^ (n - 1))) * (Metric.ball x s).indicator (fun _ ↦ (1 : ℝ)) y := by rfl
/-- The truncation constant $C_n(R)$ in $K_R(\mathbf{y}, \mathbf{x}) = C_n(R) + G(\mathbf{y},
\mathbf{x})$. -/
noncomputable def laplaceTruncConst (n : ℕ) (R : ℝ) : ℝ :=
  if n = 2 then (1 / (2 * Real.pi)) * Real.log R
  else (1 / ((n : ℝ) * (2 - (n : ℝ)) * volume.real (Metric.ball (0 : E n) 1))) * R ^ (2 - (n : ℝ))
/-- Defining formula for `laplaceTruncConst`. -/
theorem laplaceTruncConst_def (n : ℕ) (R : ℝ) : laplaceTruncConst n R =
      if n = 2 then (1 / (2 * Real.pi)) * Real.log R else (1 / ((n : ℝ) * (2 - (n : ℝ)) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))) * R ^ (2 - (n : ℝ)) := by rfl
/-- The fundamental solution $G(\mathbf{y}, \mathbf{x})$ of $-\Delta$ on $\mathbb{R}^n$. -/
noncomputable def laplaceFundamentalSol (n : ℕ) (y x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if n = 2 then -(1 / (2 * Real.pi)) * Real.log ‖x - y‖
  else TauCeti.newtonianKernel n (x - y)
/-- Defining formula for `laplaceFundamentalSol`. -/
theorem laplaceFundamentalSol_def (n : ℕ) (y x : EuclideanSpace ℝ (Fin n)) :
    laplaceFundamentalSol n y x = if n = 2 then -(1 / (2 * Real.pi)) * Real.log ‖x - y‖
      else TauCeti.newtonianKernel n (x - y) := by rfl
/-- For $n \ge 3$, `laplaceFundamentalSol n y x = TauCeti.newtonianKernel n (x - y)`. -/
@[simp]
theorem laplaceFundamentalSol_of_ge_three {n : ℕ} (hn : 3 ≤ n) (y x : EuclideanSpace ℝ (Fin n)) :
    laplaceFundamentalSol n y x = TauCeti.newtonianKernel n (x - y) := by
  have hne : n ≠ 2 := (by omega); simp [laplaceFundamentalSol, hne]
/-- Reduction of the truncated kernel integral to $(\|\mathbf{x} - \mathbf{y}\|, R)$. -/
theorem truncatedLaplaceKernel_eq_setIntegral_Ioo (n : ℕ) (R : ℝ) (y x : EuclideanSpace ℝ (Fin n)) :
    truncatedLaplaceKernel n R y x = ∫ s in Set.Ioo ‖x - y‖ R,
        1 / ((n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          s ^ (n - 1)) := by
  rw [truncatedLaplaceKernel_def]
  have hset : Set.Ioo (0 : ℝ) R ∩ Set.Ioi ‖x - y‖ = Set.Ioo ‖x - y‖ R := by
    ext s; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]
    exact ⟨fun ⟨⟨_, hsR⟩, hxy⟩ ↦ ⟨hxy, hsR⟩,
      fun ⟨hxy, hsR⟩ ↦ ⟨⟨(norm_nonneg (x - y)).trans_lt hxy, hsR⟩, hxy⟩⟩
  rw [← hset, ← setIntegral_indicator measurableSet_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  have hmem : y ∈ Metric.ball x s ↔ s ∈ Set.Ioi ‖x - y‖ := by
    rw [Metric.mem_ball, dist_comm, dist_eq_norm, Set.mem_Ioi]
  by_cases hy : y ∈ Metric.ball x s
  · simp [hy, hmem.mp hy]
  · have hsI : s ∉ Set.Ioi ‖x - y‖ := fun h ↦ hy (hmem.mpr h); simp [hy, hsI]
/-- Explicit logarithmic formula for the two-dimensional truncated kernel: $K_R(\mathbf{y},
\mathbf{x}) = \frac{1}{2\pi} \log(R / \|\mathbf{x} - \mathbf{y}\|)$. -/
theorem truncatedLaplaceKernel_two_eq {R : ℝ} {y x : EuclideanSpace ℝ (Fin 2)}
    (hxy : x ≠ y) (hR : ‖x - y‖ < R) :
    truncatedLaplaceKernel 2 R y x = (1 / (2 * Real.pi)) * Real.log (R / ‖x - y‖) := by
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hRpos : 0 < R := hnorm.trans hR
  have hvol : volume.real (Metric.ball (0 : E 2) 1) = Real.pi := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal Real.pi_nonneg]
  rw [truncatedLaplaceKernel_eq_setIntegral_Ioo, hvol]
  have hcongr : (∫ s in Set.Ioo ‖x - y‖ R, 1 / (((2 : ℕ) : ℝ) * Real.pi * s ^ (2 - 1))) =
      (1 / (2 * Real.pi)) * ∫ s in Set.Ioo ‖x - y‖ R, s⁻¹ := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by norm_num; ring
  rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR.le, integral_inv_of_pos hnorm hRpos]
/-- Explicit power formula for the truncated kernel in dimension $n \ge 3$: $K_R(\mathbf{y},
\mathbf{x}) = \frac{1}{n(2-n)\omega_n} (R^{2-n} - \|\mathbf{x} - \mathbf{y}\|^{2-n})$. -/
theorem truncatedLaplaceKernel_ge_three_eq {n : ℕ} (hn : 3 ≤ n) {R : ℝ}
    {y x : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) (hR : ‖x - y‖ < R) :
    truncatedLaplaceKernel n R y x = (1 / ((n : ℝ) * (2 - (n : ℝ)) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))) *
        (R ^ (2 - (n : ℝ)) - ‖x - y‖ ^ (2 - (n : ℝ))) := by
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hRpos : 0 < R := hnorm.trans hR; have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set v1 := volume.real (Metric.ball (0 : E n) 1)
  have hv1 : v1 ≠ 0 := (TauCeti.volume_real_unitBall_pos n).ne'
  have hn0 : (n : ℝ) ≠ 0 := (by linarith); have hn2 : 2 - (n : ℝ) ≠ 0 := by linarith
  rw [truncatedLaplaceKernel_eq_setIntegral_Ioo]
  have hcongr : (∫ s in Set.Ioo ‖x - y‖ R, 1 / ((n : ℝ) * v1 * s ^ (n - 1))) =
      (1 / ((n : ℝ) * v1)) * ∫ s in Set.Ioo ‖x - y‖ R, s ^ (1 - (n : ℝ)) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hspos : 0 < s := hnorm.trans hs.1; have hpow : (s ^ (n - 1))⁻¹ = s ^ (1 - (n : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hspos.le]
      congr 1; rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    rw [one_div, mul_inv_rev, hpow]; ring
  rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le]
  have hrpow := integral_rpow (a := ‖x - y‖) (b := R) (r := 1 - (n : ℝ))
    (Or.inr ⟨by linarith, notMem_uIcc_of_lt hnorm hRpos⟩)
  rw [show 1 - (n : ℝ) + 1 = 2 - (n : ℝ) by ring] at hrpow
  rw [hrpow]; field_simp
/-- Decomposition $K_R(\mathbf{y}, \mathbf{x}) = C_n(R) + G(\mathbf{y}, \mathbf{x})$ for $n \ge
2$, $\mathbf{x} \ne \mathbf{y}$, and $\|\mathbf{x} - \mathbf{y}\| < R$. -/
theorem truncatedLaplaceKernel_eq_add_laplaceFundamentalSol {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    {y x : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) (hR : ‖x - y‖ < R) :
    truncatedLaplaceKernel n R y x = laplaceTruncConst n R + laplaceFundamentalSol n y x := by
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hRpos : 0 < R := hnorm.trans hR; rcases (by omega : n = 2 ∨ 3 ≤ n) with rfl | hn3
  · rw [truncatedLaplaceKernel_two_eq hxy hR, laplaceTruncConst_def, laplaceFundamentalSol_def]
    simp only [↓reduceIte]; rw [Real.log_div hRpos.ne' hnorm.ne']; ring
  · have hne : n ≠ 2 := (by omega); have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hv1 : volume.real (Metric.ball (0 : E n) 1) ≠ 0 := (TauCeti.volume_real_unitBall_pos n).ne'
    have hn0 : (n : ℝ) ≠ 0 := (by linarith); have hn2 : 2 - (n : ℝ) ≠ 0 := by linarith
    have hn2' : (n : ℝ) - 2 ≠ 0 := by linarith
    rw [truncatedLaplaceKernel_ge_three_eq hn3 hxy hR, laplaceTruncConst_def,
      laplaceFundamentalSol_of_ge_three hn3, TauCeti.newtonianKernel_def]
    simp only [hne, ↓reduceIte]; field_simp; ring
/-- In dimension $n \ge 3$, the untruncated ball-average kernel on $(0, \infty)$ equals
$G_n(\mathbf{x} - \mathbf{y})$ for all $\mathbf{x} \ne \mathbf{y}$. -/
theorem integral_Ioi_ball_indicator_eq_newtonianKernel {n : ℕ} (hn : 3 ≤ n)
    {y x : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) : (∫ s in Set.Ioi (0 : ℝ),
      (1 / ((n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        s ^ (n - 1))) * (Metric.ball x s).indicator (fun _ ↦ (1 : ℝ)) y) =
      TauCeti.newtonianKernel n (x - y) := by
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hnℝ : (3 : ℝ) ≤ n := (by exact_mod_cast hn); set v1 := volume.real (Metric.ball (0 : E n) 1)
  have hset : Set.Ioi (0 : ℝ) ∩ Set.Ioi ‖x - y‖ = Set.Ioi ‖x - y‖ :=
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hnorm.le)
  have hcongr : (∫ s in Set.Ioi (0 : ℝ),
        (1 / ((n : ℝ) * v1 * s ^ (n - 1))) * (Metric.ball x s).indicator (fun _ ↦ (1 : ℝ)) y) =
      ((n : ℝ) * ((n : ℝ) - 2) * v1)⁻¹ * ∫ s in Set.Ioi ‖x - y‖,
          1 / ((1 / ((n : ℝ) - 2)) * s ^ (1 / (1 / ((n : ℝ) - 2)) + 1)) := by
    rw [← hset, ← setIntegral_indicator measurableSet_Ioi, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    have hmem : y ∈ Metric.ball x s ↔ s ∈ Set.Ioi ‖x - y‖ := by
      rw [Metric.mem_ball, dist_comm, dist_eq_norm, Set.mem_Ioi]
    by_cases hy : y ∈ Metric.ball x s
    · have hsI : s ∈ Set.Ioi ‖x - y‖ := hmem.mp hy
      have hpow : s ^ (1 / (1 / ((n : ℝ) - 2)) + 1) = s ^ (n - 1) := by
        rw [one_div_one_div, show (n : ℝ) - 2 + 1 = ((n - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub (by omega), Nat.cast_one]; ring, Real.rpow_natCast]
      have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
      simp only [hy, hsI, indicator_of_mem, mul_one, hpow]; field_simp
    · have hsI : s ∉ Set.Ioi ‖x - y‖ := fun h ↦ hy (hmem.mpr h); simp [hy, hsI]
  have hq : 0 < 1 / ((n : ℝ) - 2) := one_div_pos.mpr (by linarith)
  rw [hcongr, integral_Ioi_one_div_mul_rpow_one_div_add_one hq hnorm,
    one_div_one_div, show -((n : ℝ) - 2) = 2 - (n : ℝ) by ring, TauCeti.newtonianKernel_def]

/-! ### Theorem 3.2, Remark 3, and Theorem 3.3 (Green's Identity and Poisson's Equation) -/

/-- The ball integral average transform on $\mathbb{R}^n$: $u(\mathbf{x}) = \int_0^{\infty}
\frac{s}{n} \fint_{B_s(\mathbf{x})} f(\mathbf{y})\,d\mathbf{y}\,ds$. -/
noncomputable def poissonBallIAT {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ s in Set.Ioi (0 : ℝ), (s / (n : ℝ)) * (⨍ y in Metric.ball x s, f y)
/-- Defining formula for `poissonBallIAT`. -/
theorem poissonBallIAT_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : poissonBallIAT f x =
      ∫ s in Set.Ioi (0 : ℝ), (s / (n : ℝ)) * (⨍ y in Metric.ball x s, f y) := by rfl
/-- The truncated ball integral average transform on $(0, R)$: $u_R(\mathbf{x}) = \int_0^R
\frac{s}{n} \fint_{B_s(\mathbf{x})} f(\mathbf{y})\,d\mathbf{y}\,ds$. -/
noncomputable def truncatedPoissonBallIAT {n : ℕ} (R : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ s in Set.Ioo (0 : ℝ) R, (s / (n : ℝ)) * (⨍ y in Metric.ball x s, f y)
/-- Defining formula for `truncatedPoissonBallIAT`. -/
theorem truncatedPoissonBallIAT_def {n : ℕ} (R : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    truncatedPoissonBallIAT R f x =
      ∫ s in Set.Ioo (0 : ℝ) R, (s / (n : ℝ)) * (⨍ y in Metric.ball x s, f y) := by rfl
/-- Product integrability of the ball-average kernel integrand on $(0, R) \times
B_R(\mathbf{x}_0)$ for $f$ continuous on $\overline{B_R(\mathbf{x}_0)}$. -/
private lemma integrable_prod_ball_truncatedLaplace {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    {f : E n → ℝ} {x₀ : E n} (hf : ContinuousOn f (Metric.closedBall x₀ R)) : Integrable
      (Function.uncurry fun (s : ℝ) (y : E n) ↦
        (1 / ((n : ℝ) * volume.real (Metric.ball (0 : E n) 1) * s ^ (n - 1))) *
          (Metric.ball x₀ s).indicator (fun y ↦ (Metric.ball x₀ R).indicator f y) y)
      ((volume.restrict (Set.Ioo (0 : ℝ) R)).prod (volume.restrict (Metric.ball x₀ R))) := by
  let v1 := volume.real (Metric.ball (0 : E n) 1)
  set μ := volume.restrict (Set.Ioo (0 : ℝ) R); set ν := volume.restrict (Metric.ball x₀ R)
  have hv1 : 0 < v1 := TauCeti.volume_real_unitBall_pos n; have hnpos : (0 : ℝ) < n := by positivity
  obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hf
  set M := max C 0; have hM0 : 0 ≤ M := le_max_right C 0
  have hMf : ∀ y ∈ Metric.ball x₀ R, ‖f y‖ ≤ M := fun y hy ↦
    (hC y (ball_subset_closedBall hy)).trans (le_max_left C 0)
  have hf_meas : AEStronglyMeasurable ((Metric.ball x₀ R).indicator f) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr
      ((hf.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
  have hopen : IsOpen {p : ℝ × E n | dist p.2 x₀ < p.1} :=
    isOpen_lt (continuous_snd.dist continuous_const) continuous_fst
  let F : ℝ × E n → ℝ := Function.uncurry fun s y ↦ (1 / ((n : ℝ) * v1 * s ^ (n - 1))) *
      (Metric.ball x₀ s).indicator (fun y ↦ (Metric.ball x₀ R).indicator f y) y
  have hF_eq : F = fun p : ℝ × E n ↦ (1 / ((n : ℝ) * v1 * p.1 ^ (n - 1))) *
        {q : ℝ × E n | dist q.2 x₀ < q.1}.indicator
          (fun q ↦ (Metric.ball x₀ R).indicator f q.2) p := by
    funext p; dsimp only [F, Function.uncurry]; by_cases hp : dist p.2 x₀ < p.1
    · have hp1 : p.2 ∈ Metric.ball x₀ p.1 := hp
      have hp2 : p ∈ {q : ℝ × E n | dist q.2 x₀ < q.1} := hp; simp [hp1, hp2]
    · have hp1 : p.2 ∉ Metric.ball x₀ p.1 := hp
      have hp2 : p ∉ {q : ℝ × E n | dist q.2 x₀ < q.1} := hp; simp [hp1, hp2]
  have hF_meas : AEStronglyMeasurable F (μ.prod ν) := by
    rw [hF_eq]
    have h1 : Measurable fun p : ℝ × E n ↦ 1 / ((n : ℝ) * v1 * p.1 ^ (n - 1)) := by fun_prop
    exact h1.aestronglyMeasurable.mul
      (((hf_meas.mono_measure Measure.restrict_le_self).comp_snd).indicator hopen.measurableSet)
  rw [integrable_prod_iff hF_meas]
  have hslice : ∀ s ∈ Set.Ioo (0 : ℝ) R, Integrable (fun y ↦ F (s, y)) ν ∧
      ‖∫ y, ‖F (s, y)‖ ∂ν‖ ≤ (M / (n : ℝ)) * R := fun s hs ↦ by
    have hspos : 0 < s := hs.1; have hcpos : 0 < 1 / ((n : ℝ) * v1 * s ^ (n - 1)) := by positivity
    have hmeas_y : AEStronglyMeasurable (fun y ↦ F (s, y)) ν := by
      dsimp [F]; exact aestronglyMeasurable_const.mul
        ((hf_meas.mono_measure Measure.restrict_le_self).indicator measurableSet_ball)
    have hbound_y : ∀ y, ‖F (s, y)‖ ≤ (1 / ((n : ℝ) * v1 * s ^ (n - 1))) * M *
        (Metric.ball x₀ s).indicator (fun _ ↦ (1 : ℝ)) y := fun y ↦ by
      dsimp only [F, Function.uncurry]; rw [norm_mul, Real.norm_of_nonneg hcpos.le]
      by_cases hys : y ∈ Metric.ball x₀ s
      · have hyR : y ∈ Metric.ball x₀ R := ball_subset_ball hs.2.le hys
        simp only [hys, hyR, indicator_of_mem, mul_one]
        exact mul_le_mul_of_nonneg_left (hMf y hyR) hcpos.le
      · simp [hys]
    have hint_dom : Integrable (fun y ↦ (1 / ((n : ℝ) * v1 * s ^ (n - 1))) * M *
        (Metric.ball x₀ s).indicator (fun _ ↦ (1 : ℝ)) y) ν :=
      ((integrableOn_const (measure_ball_lt_top.ne)).integrable_indicator
        measurableSet_ball).const_mul _
    have hint_y : Integrable (fun y ↦ F (s, y)) ν := hint_dom.mono' hmeas_y (ae_of_all _ hbound_y)
    refine ⟨hint_y, ?_⟩; rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hMn : 0 ≤ M / (n : ℝ) := by positivity
    calc ∫ y, ‖F (s, y)‖ ∂ν
        ≤ ∫ y, (1 / ((n : ℝ) * v1 * s ^ (n - 1))) * M *
            (Metric.ball x₀ s).indicator (fun _ ↦ (1 : ℝ)) y ∂ν :=
          integral_mono hint_y.norm hint_dom hbound_y
      _ = (1 / ((n : ℝ) * v1 * s ^ (n - 1))) * M * (v1 * s ^ n) := by
          rw [integral_const_mul, integral_indicator measurableSet_ball, setIntegral_const,
            smul_eq_mul, mul_one, measureReal_restrict_apply measurableSet_ball,
            Set.inter_eq_left.mpr (ball_subset_ball hs.2.le),
            volume_real_ball_eq_unitBall_mul_pow x₀ hspos]
      _ = (M / (n : ℝ)) * s := by
          have hpow : s ^ n = s ^ (n - 1) * s := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          rw [hpow]; have hs0 : s ≠ 0 := hspos.ne'; have hv10 : v1 ≠ 0 := hv1.ne'
          have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'; field_simp
      _ ≤ (M / (n : ℝ)) * R := mul_le_mul_of_nonneg_left hs.2.le hMn
  refine ⟨(ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs ↦ (hslice s hs).1), ?_⟩
  refine (integrableOn_const (C := (M / (n : ℝ)) * R) measure_Ioo_lt_top.ne).mono'
    hF_meas.norm.integral_prod_right' ?_
  exact (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs ↦ (hslice s hs).2)
/-- Fubini identity equating $\int_{B_R(\mathbf{x}_0)} f(\mathbf{y}) K_R(\mathbf{y},
\mathbf{x}_0)$ with `truncatedPoissonBallIAT R f x₀`. -/
theorem setIntegral_mul_truncatedLaplaceKernel_eq_truncatedPoissonBallIAT {n : ℕ} (hn : 2 ≤ n)
    {R : ℝ} (_hR : 0 < R) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hf : ContinuousOn f (Metric.closedBall x₀ R)) :
    (∫ y in Metric.ball x₀ R, f y * truncatedLaplaceKernel n R y x₀) =
      truncatedPoissonBallIAT R f x₀ := by
  let v1 := volume.real (Metric.ball (0 : E n) 1)
  have hswap := (integral_integral_swap (integrable_prod_ball_truncatedLaplace hn hf)).symm
  have hLHS :
      (∫ y in Metric.ball x₀ R, ∫ s in Set.Ioo (0 : ℝ) R, (1 / ((n : ℝ) * v1 * s ^ (n - 1))) *
          (Metric.ball x₀ s).indicator (fun y ↦ (Metric.ball x₀ R).indicator f y) y) =
      ∫ y in Metric.ball x₀ R, f y * truncatedLaplaceKernel n R y x₀ := by
    refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
    rw [truncatedLaplaceKernel_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
      by_cases hys : y ∈ Metric.ball x₀ s <;> simp [v1, hys, hy, mul_comm]
  have hRHS :
      (∫ s in Set.Ioo (0 : ℝ) R, ∫ y in Metric.ball x₀ R, (1 / ((n : ℝ) * v1 * s ^ (n - 1))) *
          (Metric.ball x₀ s).indicator (fun y ↦ (Metric.ball x₀ R).indicator f y) y) =
      truncatedPoissonBallIAT R f x₀ := by
    rw [truncatedPoissonBallIAT_def]; refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [integral_const_mul, integral_indicator measurableSet_ball,
      Measure.restrict_restrict measurableSet_ball,
      Set.inter_eq_left.mpr (ball_subset_ball hs.2.le),
      setIntegral_congr_fun measurableSet_ball fun y hy ↦
        indicator_of_mem (ball_subset_ball hs.2.le hy) f,
      setAverage_eq, smul_eq_mul, ← mul_assoc, ← laplaceWeight_div_volume_real_ball hn x₀ hs.1,
      laplaceWeight_of_nonneg hs.1.le hn, div_eq_mul_inv]
  rw [← hLHS, hswap, hRHS]
/-- For a continuous function $f$ whose support is contained in $B_R(\mathbf{x})$,
$u_R(\mathbf{x}) = C_n(R) \int_{\mathbb{R}^n} f(\mathbf{y})\,d\mathbf{y} + \int_{\mathbb{R}^n}
f(\mathbf{y}) G(\mathbf{y}, \mathbf{x})\,d\mathbf{y}$. -/
theorem truncatedPoissonBallIAT_eq_add {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hsupp : Function.support f ⊆ Metric.ball x R) :
    truncatedPoissonBallIAT R f x =
      laplaceTruncConst n R * (∫ y, f y) + ∫ y, f y * laplaceFundamentalSol n y x := by
  have hnt : Nontrivial (E n) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hc : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x R)
      (hsupp.trans ball_subset_closedBall)
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hc
  have hfc : ContinuousOn f (Metric.closedBall x R) := hf.continuousOn
  rw [← setIntegral_mul_truncatedLaplaceKernel_eq_truncatedPoissonBallIAT hn hR hfc]
  have hfull : (∫ y in Metric.ball x R, f y * truncatedLaplaceKernel n R y x) =
      ∫ y, (Metric.ball x R).indicator (fun y ↦ f y * truncatedLaplaceKernel n R y x) y :=
    (integral_indicator measurableSet_ball).symm
  have hint_prod := (integrable_prod_ball_truncatedLaplace hn hfc).integral_prod_right
  have hint_K : Integrable
      (fun y ↦ (Metric.ball x R).indicator (fun y ↦ f y * truncatedLaplaceKernel n R y x) y) := by
    rw [integrable_indicator_iff measurableSet_ball]
    refine hint_prod.congr (ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦ ?_)
    dsimp only [Function.uncurry]; rw [truncatedLaplaceKernel_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
      by_cases hys : y ∈ Metric.ball x s <;> simp [hys, hy, mul_comm]
  have hae : (fun y ↦ (Metric.ball x R).indicator (fun y ↦ f y * truncatedLaplaceKernel n R y x) y)
        =ᵐ[volume]
      fun y ↦ laplaceTruncConst n R * f y + f y * laplaceFundamentalSol n y x := by
    filter_upwards [volume.ae_ne x] with y hy
    by_cases hyB : y ∈ Metric.ball x R
    · have hnorm : ‖x - y‖ < R := by simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using hyB
      rw [indicator_of_mem hyB,
        truncatedLaplaceKernel_eq_add_laplaceFundamentalSol hn (Ne.symm hy) hnorm]; ring
    · simp [hyB, Function.notMem_support.mp fun h ↦ hyB (hsupp h)]
  have hint_G : Integrable (fun y ↦ f y * laplaceFundamentalSol n y x) :=
    ((hint_K.congr hae).sub (hfi.const_mul (laplaceTruncConst n R))).congr
      (ae_of_all _ fun y ↦ by dsimp only [Pi.sub_apply]; ring)
  rw [hfull, integral_congr_ae hae, integral_add (hfi.const_mul _) hint_G, integral_const_mul]
/-- Continuity on $(0, R)$ of $s \mapsto (s / n) \fint_{B_s(\mathbf{x}_0)} f$ for $f$ continuous
on $\overline{B_R(\mathbf{x}_0)}$. -/
private lemma continuousOn_Ioo_ball_average {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    {f : E n → ℝ} {x₀ : E n} (hf : ContinuousOn f (Metric.closedBall x₀ R)) :
    ContinuousOn (fun s : ℝ ↦ (s / (n : ℝ)) * (⨍ y in Metric.ball x₀ s, f y)) (Set.Ioo 0 R) := by
  have hnt : Nontrivial (E n) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  set v1 := volume.real (Metric.ball (0 : E n) 1)
  have hv1 : 0 < v1 := TauCeti.volume_real_unitBall_pos n
  let Ψ : ℝ → ℝ := fun t ↦ t ^ (n - 1) * ∫ θ : Metric.sphere (0 : E n) 1,
    f (x₀ + t • (θ : E n)) ∂volume.toSphere
  have hf_shift : ContinuousOn (fun y ↦ f (y + x₀)) (Metric.closedBall (0 : E n) R) :=
    hf.comp (continuousOn_id.add continuousOn_const) fun y hy ↦ by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  have hΨ_cont : ContinuousOn Ψ (Set.Icc 0 R) :=
    (continuousOn_pow (n - 1)).mul (by simpa [add_comm] using hf_shift.integral_toSphere_smul)
  have hH_cont : ContinuousOn (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, Ψ t) (Set.Ioo 0 R) := by
    rcases le_or_gt R 0 with hR0 | hR0
    · simp [Set.Ioo_eq_empty hR0.not_gt]
    have hΨ_int : IntegrableOn Ψ (Set.uIcc 0 R) := by
      rw [Set.uIcc_of_le hR0.le]; exact hΨ_cont.integrableOn_Icc
    exact (intervalIntegral.continuousOn_primitive_interval hΨ_int).mono
      (Set.Ioo_subset_Icc_self.trans (by rw [Set.uIcc_of_le hR0.le]))
  have hg_eq : Set.EqOn (fun s : ℝ ↦ (s / (n : ℝ)) * (⨍ y in Metric.ball x₀ s, f y))
      (fun s : ℝ ↦ (1 / ((n : ℝ) * v1 * s ^ (n - 1))) * ∫ t in (0 : ℝ)..s, Ψ t)
      (Set.Ioo 0 R) := fun s hs ↦ by
    have hspos : 0 < s := hs.1; dsimp only [Ψ]; rw [setAverage_eq, smul_eq_mul, ← mul_assoc,
      ← laplaceWeight_div_volume_real_ball hn x₀ hspos, laplaceWeight_of_nonneg hspos.le hn,
      div_eq_mul_inv, TauCeti.setIntegral_ball_eq_setIntegral_ball_zero_add]
    have hf_int : IntegrableOn (fun y ↦ f (y + x₀)) (Metric.ball (0 : E n) s) :=
      (hf_shift.integrableOn_compact (isCompact_closedBall _ _)).mono_set
        ((ball_subset_ball hs.2.le).trans ball_subset_closedBall)
    rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hf_int,
      finrank_euclideanSpace_fin, intervalIntegral.integral_of_le hspos.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by simp [add_comm]
  refine (ContinuousOn.mul ?_ hH_cont).congr hg_eq
  refine continuousOn_const.div (continuousOn_const.mul (continuousOn_pow (n - 1))) fun s hs ↦ ?_
  have : 0 < s := hs.1; positivity
/-- Uniform bound on $(s / n) \fint_{B_s(\mathbf{x}_0)} f$ when $\|f\| \le M$ on
$B_s(\mathbf{x}_0)$. -/
private lemma norm_mul_setAverage_ball_le {n : ℕ} (hn : 2 ≤ n)
    {f : E n → ℝ} {x₀ : E n} {s M : ℝ} (hs : 0 < s) (hf_int : IntegrableOn f (Metric.ball x₀ s))
    (hfM : ∀ y ∈ Metric.ball x₀ s, ‖f y‖ ≤ M) :
    ‖(s / (n : ℝ)) * (⨍ y in Metric.ball x₀ s, f y)‖ ≤ (M / (n : ℝ)) * s := by
  have hvol_pos : 0 < volume.real (Metric.ball x₀ s) := by
    rw [volume_real_ball_eq_unitBall_mul_pow x₀ hs]
    have : 0 < volume.real (Metric.ball (0 : E n) 1) := TauCeti.volume_real_unitBall_pos n
    positivity
  rw [setAverage_eq, smul_eq_mul, norm_mul, norm_mul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
  have hball : ‖∫ y in Metric.ball x₀ s, f y‖ ≤ M * volume.real (Metric.ball x₀ s) :=
    (norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_on hf_int.norm (integrableOn_const measure_ball_lt_top.ne)
        measurableSet_ball hfM).trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_comm]))
  calc (s / (n : ℝ)) * ((volume.real (Metric.ball x₀ s))⁻¹ * ‖∫ y in Metric.ball x₀ s, f y‖)
      ≤ (s / (n : ℝ)) * ((volume.real (Metric.ball x₀ s))⁻¹ *
          (M * volume.real (Metric.ball x₀ s))) := by gcongr
    _ = (M / (n : ℝ)) * s := by
        have hv : volume.real (Metric.ball x₀ s) ≠ 0 := hvol_pos.ne'; field_simp
/-- Integrability of $s \mapsto (s / n) \fint_{B_s(\mathbf{x})} f$ on $(0, R)$ for $n \ge 2$ and
continuous compactly supported $f$. -/
theorem integrableOn_Ioo_ball_average {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin n)) :
    IntegrableOn (fun s : ℝ ↦ (s / (n : ℝ)) * (⨍ y in Metric.ball x s, f y)) (Set.Ioo 0 R) := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hc
  refine (integrableOn_const (C := (C / (n : ℝ)) * max R 0) measure_Ioo_lt_top.ne).mono'
    ((continuousOn_Ioo_ball_average hn hf.continuousOn).aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs ↦ ?_))
  have hCn : 0 ≤ C / (n : ℝ) := div_nonneg ((norm_nonneg (f 0)).trans (hC 0)) (Nat.cast_nonneg n)
  exact (norm_mul_setAverage_ball_le hn hs.1 hfi.integrableOn fun y _ ↦ hC y).trans
    (mul_le_mul_of_nonneg_left (hs.2.le.trans (le_max_left R 0)) hCn)
/-- Integrability of $s \mapsto (s / n) \fint_{B_s(\mathbf{x})} f$ on $(0, \infty)$ for $n \ge
3$ and continuous compactly supported $f$. -/
theorem integrableOn_Ioi_poissonBallIAT {n : ℕ} (hn : 3 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin n)) :
    IntegrableOn (fun s : ℝ ↦ (s / (n : ℝ)) * (⨍ y in Metric.ball x s, f y)) (Set.Ioi 0) := by
  set v1 := volume.real (Metric.ball (0 : E n) 1)
  have hv1 : 0 < v1 := TauCeti.volume_real_unitBall_pos n; have hn2 : 2 ≤ n := by omega
  have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hc
  let g : ℝ → ℝ := fun s ↦ (s / (n : ℝ)) * (⨍ y in Metric.ball x s, f y)
  have hg_cont : ContinuousOn g (Set.Ioi 0) := fun s (hs : 0 < s) ↦
    ((continuousOn_Ioo_ball_average hn2 (R := s + 1) (x₀ := x) hf.continuousOn).continuousAt
      (Ioo_mem_nhds hs (lt_add_one s))).continuousWithinAt
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 ∪ Set.Ici (1 : ℝ) := by
    ext s; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
    exact ⟨fun hs ↦ (lt_or_ge s 1).imp (fun h1 ↦ ⟨hs, h1⟩) id,
      fun h ↦ h.elim And.left (fun h1 ↦ by linarith)⟩
  rw [hsplit, integrableOn_union]
  constructor
  · obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf
    have hC0 : 0 ≤ C := (norm_nonneg (f 0)).trans (hC 0)
    refine (integrableOn_const (C := C / (n : ℝ)) measure_Ioo_lt_top.ne).mono'
      ((hg_cont.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs ↦ ?_)
    have hCn : 0 ≤ C / (n : ℝ) := by positivity
    exact (norm_mul_setAverage_ball_le hn2 hs.1 hfi.integrableOn
      fun y _ ↦ hC y).trans ((mul_le_mul_of_nonneg_left hs.2.le hCn).trans_eq (mul_one _))
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    let q : ℝ := 1 / ((n : ℝ) - 2); have hq : 0 < q := one_div_pos.mpr (by linarith)
    have hint_pow : IntegrableOn (fun s : ℝ ↦ 1 / (q * s ^ (1 / q + 1))) (Set.Ioi 1) := by
      let G : ℝ → ℝ := fun s ↦ -(s ^ (-(1 / q)))
      have hderiv : ∀ s ∈ Set.Ici (1 : ℝ), HasDerivAt G (1 / (q * s ^ (1 / q + 1))) s :=
        fun s hs ↦ by
          have hspos : 0 < s := zero_lt_one.trans_le hs
          refine (Real.hasDerivAt_rpow_const (p := -(1 / q)) (Or.inl hspos.ne')).neg.congr_deriv ?_
          rw [show -(1 / q) - 1 = -(1 / q + 1) by ring, Real.rpow_neg hspos.le]; ring
      exact integrableOn_Ioi_deriv_of_nonneg' hderiv
        (fun s hs ↦ by have : 0 < s := zero_lt_one.trans hs; positivity)
        (by simpa [G] using (tendsto_rpow_neg_atTop (one_div_pos.mpr hq)).neg)
    set K := (∫ y, ‖f y‖) / ((n : ℝ) * v1) * q; refine (hint_pow.const_mul K).mono'
      ((hg_cont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s (hs : 1 < s) ↦ ?_)
    have hspos : 0 < s := zero_lt_one.trans hs
    have hrew : (s / (n : ℝ)) * (⨍ y in Metric.ball x s, f y) =
        (1 / ((n : ℝ) * v1 * s ^ (n - 1))) * ∫ y in Metric.ball x s, f y := by
      rw [setAverage_eq, smul_eq_mul, ← mul_assoc, ← div_eq_mul_inv,
        ← laplaceWeight_of_nonneg hspos.le hn2, laplaceWeight_div_volume_real_ball hn2 x hspos]
    rw [hrew, norm_mul, Real.norm_of_nonneg (by positivity)]
    have hpow : s ^ (1 / q + 1) = s ^ (n - 1) := by
      dsimp [q]; rw [one_div_one_div, show (n : ℝ) - 2 + 1 = ((n - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; ring, Real.rpow_natCast]
    dsimp only [K]; rw [hpow]; have hint_le : ‖∫ y in Metric.ball x s, f y‖ ≤ ∫ y, ‖f y‖ :=
      (norm_integral_le_integral_norm f).trans
        (setIntegral_le_integral hfi.norm (ae_of_all _ fun _ ↦ norm_nonneg _))
    calc (1 / ((n : ℝ) * v1 * s ^ (n - 1))) * ‖∫ y in Metric.ball x s, f y‖
        ≤ (1 / ((n : ℝ) * v1 * s ^ (n - 1))) * ∫ y, ‖f y‖ := by gcongr
      _ = (∫ y, ‖f y‖) / ((n : ℝ) * v1) * q * (1 / (q * s ^ (n - 1))) := by
          have hq0 : q ≠ 0 := hq.ne'; field_simp
/-- Convergence $u_R(\mathbf{x}) \to u(\mathbf{x})$ as $R \to \infty$ for $n \ge 3$. -/
theorem tendsto_truncatedPoissonBallIAT {n : ℕ} (hn : 3 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun R ↦ truncatedPoissonBallIAT R f x) atTop (𝓝 (poissonBallIAT f x)) := by
  refine (intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_Ioi_poissonBallIAT hn hf hc x) tendsto_id).congr' ?_
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with R (hR : 0 ≤ R)
  dsimp only [id_eq]
  rw [intervalIntegral.integral_of_le hR, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    truncatedPoissonBallIAT_def]
/-- In dimension $n \ge 3$, `poissonBallIAT f` coincides with `TauCeti.newtonianKernel n ⋆ f`. -/
theorem poissonBallIAT_eq_newtonianKernel_convolution {n : ℕ} (hn : 3 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin n)) : poissonBallIAT f x = (TauCeti.newtonianKernel n ⋆ f) x := by
  have hn2 : 2 ≤ n := (by omega); have hne2 : n ≠ 2 := by omega
  have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨R₀, hR₀⟩ := hc.isCompact.isBounded.subset_ball x
  have h1 := tendsto_truncatedPoissonBallIAT hn hf hc x; have h2 : Tendsto
      (fun R : ℝ ↦ laplaceTruncConst n R * (∫ y, f y) + (TauCeti.newtonianKernel n ⋆ f) x)
      atTop (𝓝 (0 * (∫ y, f y) + (TauCeti.newtonianKernel n ⋆ f) x)) := by
    refine (Tendsto.mul_const (∫ y, f y) ?_).add tendsto_const_nhds
    have hrpow : Tendsto (fun R : ℝ ↦ R ^ (2 - (n : ℝ))) atTop (𝓝 0) := by
      simpa [show -((n : ℝ) - 2) = 2 - (n : ℝ) by ring] using
        tendsto_rpow_neg_atTop (y := (n : ℝ) - 2) (by linarith)
    have hconst : laplaceTruncConst n = fun R : ℝ ↦ (1 / ((n : ℝ) * (2 - (n : ℝ)) *
          volume.real (Metric.ball (0 : E n) 1))) * R ^ (2 - (n : ℝ)) := by
      funext R; simp [laplaceTruncConst_def, hne2]
    rw [hconst]; simpa using hrpow.const_mul _
  rw [zero_mul, zero_add] at h2; refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [Ioi_mem_atTop (max R₀ 1)] with R hR
  have hRpos : 0 < R := (lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)).trans hR
  have hsuppR : Function.support f ⊆ Metric.ball x R :=
    (subset_tsupport f).trans (hR₀.trans (ball_subset_ball ((le_max_left R₀ 1).trans hR.le)))
  rw [truncatedPoissonBallIAT_eq_add hn2 hRpos hf hsuppR, convolution_lsmul_swap]; congr 1
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    dsimp only; rw [laplaceFundamentalSol_of_ge_three hn, smul_eq_mul, mul_comm])
/-- In dimension $n \ge 3$, for $f \in C^2_c(\mathbb{R}^n)$, $u = \mathrm{poissonBallIAT}(f)$
solves Poisson's equation $-\Delta u = f$ on $\mathbb{R}^n$. -/
theorem laplacian_poissonBallIAT {n : ℕ} (hn : 3 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    -Δ (poissonBallIAT f) = f := by
  have heq : poissonBallIAT f = TauCeti.newtonianKernel n ⋆ f :=
    funext (poissonBallIAT_eq_newtonianKernel_convolution hn hf.continuous hc)
  rw [heq, TauCeti.laplacian_newtonianKernel_convolution (by omega) (by omega) hf hc, neg_neg]
/-- Pointwise form of `laplacian_poissonBallIAT`: $-\Delta (\mathrm{poissonBallIAT}\
f)(\mathbf{x}) = f(\mathbf{x})$ for all $\mathbf{x} \in \mathbb{R}^n$ when $n \ge 3$. -/
theorem neg_laplacian_poissonBallIAT_apply {n : ℕ} (hn : 3 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin n)) : -Δ (poissonBallIAT f) x = f x :=
  congrFun (laplacian_poissonBallIAT hn hf hc) x
/-- In dimension $n = 2$, if $\mathrm{supp}(f) \subset B_{R_0}(\mathbf{0})$ and $R_0 +
\|\mathbf{x}\| + \varepsilon \le R$, then on $B_{\varepsilon}(\mathbf{x})$ $u_R(\mathbf{z}) =
C_2(R) \int_{\mathbb{R}^2} f + \int_{\mathbb{R}^2} f(\mathbf{y}) G_2(\mathbf{y},
\mathbf{z})\,d\mathbf{y}$. -/
theorem truncatedPoissonBallIAT_two_eq_on_ball
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)} {R₀ ε R : ℝ}
    (hf : Continuous f) (hsupp : Function.support f ⊆ Metric.ball 0 R₀)
    (hR₀ : 0 < R₀) (hε : 0 < ε) (hR : R₀ + ‖x‖ + ε ≤ R)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ Metric.ball x ε) : truncatedPoissonBallIAT R f z =
      laplaceTruncConst 2 R * (∫ y, f y) + ∫ y, f y * laplaceFundamentalSol 2 y z := by
  have hRpos : 0 < R := by linarith [norm_nonneg x]
  have hsupp_z : Function.support f ⊆ Metric.ball z R := fun y hy ↦ by
    have hy0 : ‖y‖ < R₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hsupp hy
    have hzx : ‖z - x‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    rw [Metric.mem_ball, dist_eq_norm]; have htri : ‖y - z‖ ≤ ‖y‖ + ‖x‖ + ‖z - x‖ := by
      calc ‖y - z‖ = ‖y - x - (z - x)‖ := by congr 1; abel
        _ ≤ ‖y - x‖ + ‖z - x‖ := norm_sub_le _ _
        _ ≤ (‖y‖ + ‖x‖) + ‖z - x‖ := by gcongr; exact norm_sub_le y x
    linarith
  exact truncatedPoissonBallIAT_eq_add le_rfl hRpos hf hsupp_z
/-- In dimension $n = 2$, if $f \in C^2_c(\mathbb{R}^2)$ has support in $B_{R_0}(\mathbf{0})$
and $R_0 + \|\mathbf{x}\| + \varepsilon \le R$ with $R_0, \varepsilon > 0$, then $-\Delta
u_R(\mathbf{x}) = f(\mathbf{x})$. -/
theorem laplacian_truncatedPoissonBallIAT_two
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)} {R₀ ε R : ℝ}
    (hf : ContDiff ℝ 2 f) (hsupp : Function.support f ⊆ Metric.ball 0 R₀)
    (hR₀ : 0 < R₀) (hε : 0 < ε) (hR : R₀ + ‖x‖ + ε ≤ R) :
    -Δ (truncatedPoissonBallIAT R f) x = f x := by
  let e : ℂ ≃ₗᵢ[ℝ] E 2 := Complex.orthonormalBasisOneI.repr
  have hmp : MeasurePreserving e volume volume :=
    Complex.orthonormalBasisOneI.measurePreserving_repr
  let g : ℂ → ℝ := f ∘ e; have hg : ContDiff ℝ 2 g := hf.comp e.contDiff
  have hcf : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R₀)
      (hsupp.trans ball_subset_closedBall)
  have hcg : HasCompactSupport g := hcf.comp_homeomorph e.toHomeomorph
  have hconv_eq : ∀ z : E 2, (∫ y, f y * laplaceFundamentalSol 2 y z) =
        (TauCeti.planarNewtonianKernel ⋆ g) (e.symm z) := fun z ↦ by
    rw [← hmp.integral_comp e.toHomeomorph.measurableEmbedding
      (fun y ↦ f y * laplaceFundamentalSol 2 y z), convolution_lsmul_swap]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp [g, laplaceFundamentalSol]; rw [TauCeti.planarNewtonianKernel_def]
    have hnorm : ‖z - e w‖ = ‖e.symm z - w‖ := by
      rw [← e.norm_map (e.symm z - w), map_sub, e.apply_symm_apply]
    rw [hnorm]; ring
  have hnhds : truncatedPoissonBallIAT R f =ᶠ[𝓝 x] ((fun _ ↦ laplaceTruncConst 2 R * (∫ y, f y)) +
        fun z ↦ (TauCeti.planarNewtonianKernel ⋆ g) (e.symm z)) := by
    filter_upwards [Metric.ball_mem_nhds x hε] with z hz
    dsimp only [Pi.add_apply]
    rw [truncatedPoissonBallIAT_two_eq_on_ball hf.continuous hsupp hR₀ hε hR hz, hconv_eq z]
  have hpot : ContDiff ℝ 2 (fun z ↦ (TauCeti.planarNewtonianKernel ⋆ g) (e.symm z)) :=
    (TauCeti.contDiff_planarNewtonianKernel_convolution hg hcg).comp e.symm.contDiff
  rw [(laplacian_congr_nhds hnhds).eq_of_nhds,
    contDiffAt_const.laplacian_add hpot.contDiffAt, laplacian_const, Pi.zero_apply, zero_add]
  have hcomp := congrFun
    (TauCeti.laplacian_comp_linearIsometryEquiv_right e.symm (TauCeti.planarNewtonianKernel ⋆ g)) x
  change -Δ ((TauCeti.planarNewtonianKernel ⋆ g) ∘ e.symm) x = f x
  rw [hcomp, TauCeti.laplacian_planarNewtonianKernel_convolution hg hcg]; simp [g]

/-! ### Theorem 3.3: Generalized Mean Value Property -/

open scoped Distributions in
/-- Origin-centered form of the generalized mean value property for $-\Delta u = f$ on
$B_R(\mathbf{0})$. -/
private lemma mean_value_poisson_ball_zero {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R)
    {u f : E n → ℝ}
    (hu : ContDiffOn ℝ 2 u (Metric.ball 0 R)) (huc : ContinuousOn u (Metric.closedBall 0 R))
    (hfc : ContinuousOn f (Metric.closedBall 0 R))
    (hΔ : ∀ x ∈ Metric.ball (0 : E n) R, -Δ u x = f x) : u 0 = (⨍ θ : Metric.sphere (0 : E n) 1,
        u (R • (θ : E n)) ∂volume.toSphere) + ∫ s in Set.Ioo (0 : ℝ) R,
        (s / (n : ℝ)) * (⨍ y in Metric.ball (0 : E n) s, f y) := by
  have hnt : Nontrivial (E n) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let v1 := volume.real (Metric.ball (0 : E n) 1)
  have hv1 : 0 < v1 := TauCeti.volume_real_unitBall_pos n
  set S := (volume : Measure (E n)).toSphere.real Set.univ; have hS_eq : S = (n : ℝ) * v1 := by
    dsimp [S, v1]; rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
  have hS_pos : 0 < S := by rw [hS_eq]; positivity
  let Φ : ℝ → ℝ := fun s ↦ ∫ θ : Metric.sphere (0 : E n) 1, u (s • (θ : E n)) ∂volume.toSphere
  have hΦc : ContinuousOn Φ (Set.Icc 0 R) := huc.integral_toSphere_smul
  let g : ℝ → ℝ := fun s ↦ (s / (n : ℝ)) * (⨍ y in Metric.ball (0 : E n) s, f y)
  have hg_cont : ContinuousOn g (Set.Ioo 0 R) := continuousOn_Ioo_ball_average hn hfc
  obtain ⟨Cf, hCf⟩ := (isCompact_closedBall (0 : E n) R).exists_bound_of_continuousOn hfc
  set M := max Cf 0; have hM0 : 0 ≤ M := le_max_right Cf 0
  have hMf : ∀ y ∈ Metric.ball (0 : E n) R, ‖f y‖ ≤ M := fun y hy ↦
    (hCf y (ball_subset_closedBall hy)).trans (le_max_left Cf 0)
  have hg_int_Ioo : IntegrableOn g (Set.Ioo 0 R) := by
    refine (integrableOn_const (C := (M / (n : ℝ)) * R) measure_Ioo_lt_top.ne).mono'
      (hg_cont.aestronglyMeasurable measurableSet_Ioo) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs ↦ ?_)
    have hfi_s : IntegrableOn f (Metric.ball 0 s) :=
      (hfc.integrableOn_compact (isCompact_closedBall _ _)).mono_set
        ((ball_subset_ball hs.2.le).trans ball_subset_closedBall)
    have hMn : 0 ≤ M / (n : ℝ) := (by positivity); exact (norm_mul_setAverage_ball_le hn hs.1 hfi_s
      fun y hy ↦ hMf y (ball_subset_ball hs.2.le hy)).trans (mul_le_mul_of_nonneg_left hs.2.le hMn)
  have hg_int_uIcc : IntegrableOn g (Set.uIcc 0 R) := by
    rw [Set.uIcc_of_le hR.le, integrableOn_Icc_iff_integrableOn_Ioo]; exact hg_int_Ioo
  let G : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, g t
  have hGc : ContinuousOn G (Set.Icc 0 R) := by
    have := intervalIntegral.continuousOn_primitive_interval hg_int_uIcc
    rwa [Set.uIcc_of_le hR.le] at this
  have hG_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) R, HasDerivAt G (g s) s := fun s hs ↦
    intervalIntegral.integral_hasDerivAt_right
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1.le).mpr
        (hg_int_Ioo.mono_set (Set.Ioo_subset_Ioo_right hs.2.le)))
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        hg_int_Ioo.aestronglyMeasurable (isOpen_Ioo.mem_nhds hs))
      (hg_cont.continuousAt (isOpen_Ioo.mem_nhds hs))
  obtain ⟨c, hc⟩ := ((hΦc.add (continuousOn_const.mul hGc)).mono Ioo_subset_Icc_self)
      |>.exists_eqOn_const_Ioo_of_integral_deriv_smul_eq_zero fun ψ hψ hψs ↦ by
        obtain ⟨R', hR'0, hR'R, ρ, hρ, hρ0, -, hψρ⟩ := TauCeti.exists_contDiff_eq_pow_mul_deriv
            (Module.finrank ℝ (E n)) hR hψ hψs
        rw [finrank_euclideanSpace_fin] at hψρ
        have hσ : ContDiff ℝ ∞ (deriv ρ) := (contDiff_infty_iff_deriv.1 hρ).2
        set Ω : Opens (E n) := ⟨Metric.ball 0 R, isOpen_ball⟩
        have hχ_supp : tsupport (fun x : E n ↦ ρ (‖x‖ ^ 2)) ⊆ Metric.closedBall 0 R' := by
          refine (closure_mono fun x hx ↦ ?_).trans closure_ball_subset_closedBall
          rw [Function.mem_support] at hx; rw [mem_ball_zero_iff]; by_contra! h
          exact hx (hρ0 _ (pow_le_pow_left₀ hR'0.le h 2))
        let χ : 𝓓(Ω, ℝ) := ⟨fun x ↦ ρ (‖x‖ ^ 2), hρ.comp (contDiff_norm_sq ℝ),
          (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hχ_supp,
          hχ_supp.trans (closedBall_subset_ball hR'R)⟩
        have hχ : (χ : E n → ℝ) = fun x ↦ ρ (‖x‖ ^ 2) := rfl
        have hΔχ : Δ (χ : E n → ℝ) = fun x ↦
            4 * ‖x‖ ^ 2 * deriv (deriv ρ) (‖x‖ ^ 2) + 2 * (n : ℝ) * deriv ρ (‖x‖ ^ 2) := by
          funext x; rw [hχ, (hρ.of_le (by simp)).laplacian_comp_norm_sq, finrank_euclideanSpace_fin]
        have hu' : ContDiffOn ℝ 2 u Ω := hu
        have hgreen := (hu'.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) χ).symm
        have hΔcont : Continuous (Δ (χ : E n → ℝ)) :=
          ((hρ.comp (contDiff_norm_sq ℝ)).of_le (by simp)).continuous_laplacian
        have hf_cont : Continuous fun x ↦ Δ (χ : E n → ℝ) x • u x :=
          (hΔcont.continuousOn.smul hu'.continuousOn).continuous_of_tsupport_subset Ω.isOpen
            ((tsupport_smul_subset_left _ _).trans
              ((TauCeti.tsupport_laplacian_subset _).trans χ.tsupport_subset))
        have hf_supp : HasCompactSupport fun x ↦ Δ (χ : E n → ℝ) x • u x :=
          (HasCompactSupport.intro χ.hasCompactSupport fun x hx ↦
            image_eq_zero_of_notMem_tsupport fun h ↦
              hx (TauCeti.tsupport_laplacian_subset _ h)).smul_right
        rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _
          (hf_cont.integrable_of_hasCompactSupport hf_supp), finrank_euclideanSpace_fin] at hgreen
        have hinner : ∀ s ∈ Set.Ioi (0 : ℝ), s ^ (n - 1) • ∫ θ : Metric.sphere (0 : E n) 1,
              Δ (χ : E n → ℝ) (s • (θ : E n)) • u (s • (θ : E n)) ∂volume.toSphere =
            (2 * deriv ψ s) • Φ s := fun s (hs : 0 < s) ↦ by
          have hnorm : ∀ θ : Metric.sphere (0 : E n) 1, ‖s • (θ : E n)‖ = s := fun θ ↦ by
            rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.le]
          dsimp [Φ]; simp_rw [hΔχ, hnorm]
          rw [integral_const_mul, ← mul_assoc, TauCeti.pow_mul_add_eq_two_mul_deriv (by omega)
              (hσ.differentiable (by simp) (s ^ 2)) hψρ hs]
        have hcompl0 : ∀ s ∉ Set.Ioi (0 : ℝ), (2 * deriv ψ s) • Φ s = 0 := fun s hs ↦ by
          simp [image_eq_zero_of_notMem_tsupport fun h ↦ hs (hψs (tsupport_deriv_subset h)).1]
        rw [setIntegral_congr_fun measurableSet_Ioi hinner,
          setIntegral_eq_integral_of_forall_compl_eq_zero hcompl0] at hgreen
        simp_rw [mul_smul] at hgreen; rw [MeasureTheory.integral_smul] at hgreen
        let w : ℝ → ℝ := fun s ↦ s * deriv ρ (s ^ 2)
        have hw_cont : Continuous w := continuous_id.mul (hσ.continuous.comp (continuous_pow 2))
        have hw_eq : ∀ s > 0, w s = ψ s / s ^ (n - 1) := fun s hs ↦ by
          dsimp [w]
          have hpow : s ^ n = s ^ (n - 1) * s := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          rw [hψρ s hs, hpow]; have hs0 : s ≠ 0 := hs.ne'; field_simp
        have hχf : (∫ x, (χ : E n → ℝ) x • Δ u x) =
            -∫ y in Metric.ball (0 : E n) R, ρ (‖y‖ ^ 2) * f y := by
          rw [← integral_neg, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            simp [χ.zero_on_compl hx]]
          refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
          have hχx : (χ : E n → ℝ) x = ρ (‖x‖ ^ 2) := rfl; rw [smul_eq_mul, hχx, ← hΔ x hx]; ring
        let Ψ : ℝ → ℝ := fun t ↦
          t ^ (n - 1) * ∫ θ : Metric.sphere (0 : E n) 1, f (t • (θ : E n)) ∂volume.toSphere
        have hΨ_cont : ContinuousOn Ψ (Set.Icc 0 R) :=
          (continuousOn_pow (n - 1)).mul hfc.integral_toSphere_smul
        let H : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, Ψ t
        have hΨ_int_uIcc : IntegrableOn Ψ (Set.uIcc 0 R) := by
          rw [Set.uIcc_of_le hR.le]; exact hΨ_cont.integrableOn_Icc
        have hHc : ContinuousOn H (Set.Icc 0 R) := by
          have := intervalIntegral.continuousOn_primitive_interval hΨ_int_uIcc
          rwa [Set.uIcc_of_le hR.le] at this
        have hH_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) R, HasDerivAt H (Ψ s) s := fun s hs ↦
          intervalIntegral.integral_hasDerivAt_right
            ((hΨ_cont.mono (Set.Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
            (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
              ((hΨ_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
              (isOpen_Ioo.mem_nhds hs))
            ((hΨ_cont.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds hs))
        have hball_f : (∫ y in Metric.ball (0 : E n) R, ρ (‖y‖ ^ 2) * f y) =
            ∫ s in (0 : ℝ)..R, ρ (s ^ 2) * Ψ s := by
          have hfi_R : IntegrableOn (fun y : E n ↦ ρ (‖y‖ ^ 2) * f y) (Metric.ball 0 R) :=
            (((hρ.continuous.comp (continuous_norm.pow 2)).continuousOn.mul
              hfc).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
          rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hfi_R,
            finrank_euclideanSpace_fin, intervalIntegral.integral_of_le hR.le,
            MeasureTheory.integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
          dsimp only [Ψ]
          have hnorm : ∀ θ : Metric.sphere (0 : E n) 1, ‖s • (θ : E n)‖ = s := fun θ ↦ by
            rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.1.le]
          simp_rw [hnorm, smul_eq_mul]; rw [integral_const_mul]; ring
        have hint_wH : IntervalIntegrable (fun s ↦ 2 * w s * H s) volume 0 R :=
          ((hw_cont.const_mul 2).continuousOn.mul hHc).intervalIntegrable_of_Icc hR.le
        have hint_ρΨ : IntervalIntegrable (fun s ↦ ρ (s ^ 2) * Ψ s) volume 0 R :=
          ((hρ.continuous.comp (continuous_pow 2)).continuousOn.mul
            hΨ_cont).intervalIntegrable_of_Icc hR.le
        have hftc1 : (∫ s in (0 : ℝ)..R, 2 * w s * H s) +
            (∫ s in (0 : ℝ)..R, ρ (s ^ 2) * Ψ s) = 0 := by
          rw [← intervalIntegral.integral_add hint_wH hint_ρΨ]
          have hcont1 : ContinuousOn (fun s ↦ ρ (s ^ 2) * H s) (Set.Icc 0 R) :=
            (hρ.continuous.comp (continuous_pow 2)).continuousOn.mul hHc
          have hderiv1 : ∀ s ∈ Set.Ioo (0 : ℝ) R,
              HasDerivAt (fun t ↦ ρ (t ^ 2) * H t) (2 * w s * H s + ρ (s ^ 2) * Ψ s) s :=
            fun s hs ↦ (((hρ.differentiable (by simp) (s ^ 2)).hasDerivAt.comp s
              (hasDerivAt_pow 2 s)).mul (hH_deriv s hs)).congr_deriv (by dsimp [w]; ring)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hcont1 hderiv1
            (hint_wH.add hint_ρΨ)]
          have hρR : ρ (R ^ 2) = 0 := hρ0 (R ^ 2) (pow_le_pow_left₀ hR'0.le hR'R.le 2)
          have hH0 : H 0 = 0 := intervalIntegral.integral_same; simp [hρR, hH0]
        have hwH_eq_on : Set.EqOn (fun s ↦ 2 * w s * H s)
            (fun s ↦ 2 * ψ s * (S * g s)) (Set.Ioo 0 R) := fun s hs ↦ by
          dsimp [g]; rw [hw_eq s hs.1, hS_eq, setAverage_eq, smul_eq_mul,
            volume_real_ball_eq_unitBall_mul_pow 0 hs.1]
          have hfi_s : IntegrableOn f (Metric.ball 0 s) :=
            (hfc.integrableOn_compact (isCompact_closedBall _ _)).mono_set
              ((ball_subset_ball hs.2.le).trans ball_subset_closedBall)
          have hHs : ∫ y in Metric.ball (0 : E n) s, f y = H s := by
            dsimp [H, Ψ]; rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hfi_s,
              finrank_euclideanSpace_fin, intervalIntegral.integral_of_le hs.1.le,
              MeasureTheory.integral_Ioc_eq_integral_Ioo]
            exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by simp
          have hpow : s ^ n = s ^ (n - 1) * s := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          rw [hHs, hpow]; have hs0 : s ≠ 0 := hs.1.ne'; have hv10 : v1 ≠ 0 := hv1.ne'
          have hn0 : (n : ℝ) ≠ 0 := (by positivity); dsimp only [v1] at hv10 ⊢; field_simp
        have hwH_eq : (∫ s in (0 : ℝ)..R, 2 * w s * H s) = ∫ s in (0 : ℝ)..R, 2 * ψ s * (S * g s) :=
          intervalIntegral.integral_congr_Ioo_of_le hR.le hwH_eq_on
        have hint_ψ'G : IntervalIntegrable (fun s ↦ 2 * deriv ψ s * (S * G s)) volume 0 R :=
          (((continuous_const.mul (hψ.continuous_deriv (by simp))).continuousOn).mul
            (continuousOn_const.mul hGc)).intervalIntegrable_of_Icc hR.le
        have hint_ψg : IntervalIntegrable (fun s ↦ 2 * ψ s * (S * g s)) volume 0 R := by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le]
          exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).mp hint_wH).congr_fun
            hwH_eq_on measurableSet_Ioo
        have hftc2 : (∫ s in (0 : ℝ)..R, 2 * deriv ψ s * (S * G s)) +
            (∫ s in (0 : ℝ)..R, 2 * w s * H s) = 0 := by
          rw [hwH_eq, ← intervalIntegral.integral_add hint_ψ'G hint_ψg]
          have hcont2 : ContinuousOn (fun s ↦ 2 * ψ s * (S * G s)) (Set.Icc 0 R) :=
            ((continuous_const.mul hψ.continuous).continuousOn).mul (continuousOn_const.mul hGc)
          have hderiv2 : ∀ s ∈ Set.Ioo (0 : ℝ) R, HasDerivAt (fun t ↦ 2 * ψ t * (S * G t))
                (2 * deriv ψ s * (S * G s) + 2 * ψ s * (S * g s)) s := fun s hs ↦
            ((hψ.differentiable (by simp) s).hasDerivAt.const_mul 2).mul
              ((hG_deriv s hs).const_mul S)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hcont2 hderiv2
            (hint_ψ'G.add hint_ψg)]
          have hψ0 : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hψs h).1.ne rfl
          have hψR : ψ R = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hψs h).2.ne rfl
          simp [hψ0, hψR]
        have hfull_G : (∫ s in (0 : ℝ)..R, 2 * deriv ψ s * (S * G s)) =
            (2 : ℝ) • ∫ s, deriv ψ s • (S * G s) := by
          rw [intervalIntegral.integral_of_le hR.le,
            setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
              have : deriv ψ s = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
                hs (Ioo_subset_Ioc_self (hψs (tsupport_deriv_subset h)))
              simp [this], smul_eq_mul, ← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun s ↦ by dsimp only; rw [smul_eq_mul]; ring)
        have hsum : (2 : ℝ) • (∫ s, deriv ψ s • Φ s) +
            (2 : ℝ) • (∫ s, deriv ψ s • (S * G s)) = 0 := by
          rw [← hgreen, hχf, hball_f, ← hfull_G]; linarith
        have hint_Φ : Integrable fun s ↦ deriv ψ s • Φ s :=
          (((hψ.continuous_deriv (by simp)).continuousOn.smul
            hΦc).integrableOn_compact isCompact_Icc).integrable_of_forall_notMem_eq_zero
            fun s hs ↦ by
              have : deriv ψ s = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
                hs (Ioo_subset_Icc_self (hψs (tsupport_deriv_subset h)))
              simp [this]
        have hint_G : Integrable fun s ↦ deriv ψ s • (S * G s) :=
          (((hψ.continuous_deriv (by simp)).continuousOn.smul
            (continuousOn_const.mul hGc)).integrableOn_compact
            isCompact_Icc).integrable_of_forall_notMem_eq_zero fun s hs ↦ by
              have : deriv ψ s = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
                hs (Ioo_subset_Icc_self (hψs (tsupport_deriv_subset h)))
              simp [this]
        have hcomb : (∫ s, deriv ψ s • (Φ s + S * G s)) =
            (∫ s, deriv ψ s • Φ s) + ∫ s, deriv ψ s • (S * G s) := by
          rw [← integral_add hint_Φ hint_G]
          exact integral_congr_ae (ae_of_all _ fun s ↦ by dsimp only; rw [smul_add])
        rw [← smul_add, ← hcomb] at hsum; exact (smul_eq_zero.mp hsum).resolve_left two_ne_zero
  have hIcc : Set.EqOn (fun s ↦ Φ s + S * G s) (fun _ ↦ c) (Set.Icc 0 R) :=
    hc.of_subset_closure (hΦc.add (continuousOn_const.mul hGc)) continuousOn_const
      Ioo_subset_Icc_self (by rw [closure_Ioo hR.ne])
  have h0R : Φ 0 + S * G 0 = Φ R + S * G R :=
    (hIcc ⟨le_rfl, hR.le⟩).trans (hIcc ⟨hR.le, le_rfl⟩).symm
  have hΦ0 : Φ 0 = S * u 0 := by dsimp [Φ, S]; simp [integral_const]
  have hG0 : G 0 = 0 := intervalIntegral.integral_same; have hGR : G R = ∫ s in Set.Ioo (0 : ℝ) R,
      (s / (n : ℝ)) * (⨍ y in Metric.ball (0 : E n) s, f y) := by
    change (∫ t in (0 : ℝ)..R, g t) = _
    rw [intervalIntegral.integral_of_le hR.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hΦR : (⨍ θ : Metric.sphere (0 : E n) 1, u (R • (θ : E n)) ∂volume.toSphere) = S⁻¹ * Φ R := by
    have : NeZero (volume : Measure (E n)).toSphere := ⟨volume.toSphere_ne_zero⟩
    rw [average_eq, smul_eq_mul]
  rw [hΦ0, hG0, mul_zero, add_zero] at h0R; rw [hΦR, ← hGR]; have hS0 : S ≠ 0 := hS_pos.ne'
  calc u 0 = S⁻¹ * (S * u 0) := by field_simp
    _ = S⁻¹ * (Φ R + S * G R) := by rw [h0R]
    _ = S⁻¹ * Φ R + G R := by field_simp
/-- **Generalized Mean Value Property** (`ContDiffOn` version): if $u \in C^2(B_R(\mathbf{x}_0))
\cap C(\overline{B_R(\mathbf{x}_0)})$ and $f \in C(\overline{B_R(\mathbf{x}_0)})$ satisfy
$-\Delta u = f$ in $B_R(\mathbf{x}_0)$ with $n \ge 2$ and $R > 0$, then $u(\mathbf{x}_0) =
\fint_{\partial B_R(\mathbf{x}_0)} u + \int_0^R \frac{s}{n} \fint_{B_s(\mathbf{x}_0)} f$. -/
theorem mean_value_poisson_ball_of_contDiffOn {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R)
    {u f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffOn ℝ 2 u (Metric.ball x₀ R)) (huc : ContinuousOn u (Metric.closedBall x₀ R))
    (hfc : ContinuousOn f (Metric.closedBall x₀ R)) (hΔ : ∀ x ∈ Metric.ball x₀ R, -Δ u x = f x) :
    u x₀ = (⨍ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        u (x₀ + R • (θ : EuclideanSpace ℝ (Fin n))) ∂volume.toSphere) +
      ∫ s in Set.Ioo (0 : ℝ) R, (s / (n : ℝ)) * (⨍ y in Metric.ball x₀ s, f y) := by
  have hu0 : ContDiffOn ℝ 2 (fun y ↦ u (y + x₀)) (Metric.ball 0 R) := by
    simpa [sub_self] using hu.comp_add_right_ball x₀
  have huc0 : ContinuousOn (fun y ↦ u (y + x₀)) (Metric.closedBall 0 R) :=
    huc.comp (continuousOn_id.add continuousOn_const) fun y hy ↦ by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  have hfc0 : ContinuousOn (fun y ↦ f (y + x₀)) (Metric.closedBall 0 R) :=
    hfc.comp (continuousOn_id.add continuousOn_const) fun y hy ↦ by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  have hΔ0 : ∀ y ∈ Metric.ball (0 : E n) R, -Δ (fun z ↦ u (z + x₀)) y = f (y + x₀) := fun y hy ↦ by
    rw [TauCeti.laplacian_comp_add_right]
    exact hΔ (y + x₀) (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
  have h := mean_value_poisson_ball_zero hn hR hu0 huc0 hfc0 hΔ0
  rw [zero_add] at h; rw [h]; congr 1
  · simp [add_comm]
  · refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [setAverage_eq, setAverage_eq, Measure.addHaar_real_ball_center volume x₀ s,
      TauCeti.setIntegral_ball_eq_setIntegral_ball_zero_add (x₀ := x₀)]
/-- **Generalized Mean Value Property** (`ContDiff` version): if $u \in C^2(\mathbb{R}^n)$ and
$-\Delta u = f$ in $B_R(\mathbf{x}_0)$ with $n \ge 2$ and $R > 0$, then $u(\mathbf{x}_0) =
\fint_{\partial B_R(\mathbf{x}_0)} u + \int_0^R \frac{s}{n} \fint_{B_s(\mathbf{x}_0)} f$. -/
theorem mean_value_poisson_ball {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R)
    {u f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiff ℝ 2 u) (hΔ : ∀ x ∈ Metric.ball x₀ R, -Δ u x = f x) :
    u x₀ = (⨍ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        u (x₀ + R • (θ : EuclideanSpace ℝ (Fin n))) ∂volume.toSphere) +
      ∫ s in Set.Ioo (0 : ℝ) R, (s / (n : ℝ)) * (⨍ y in Metric.ball x₀ s, f y) := by
  have h := mean_value_poisson_ball_of_contDiffOn hn hR (x₀ := x₀) (f := fun x ↦ -Δ u x)
    hu.contDiffOn hu.continuous.continuousOn hu.continuous_laplacian.neg.continuousOn
    (fun _ _ ↦ rfl)
  rw [h]; congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  congr 1; rw [setAverage_eq, setAverage_eq]; congr 1
  exact setIntegral_congr_fun measurableSet_ball fun y hy ↦ hΔ y (ball_subset_ball hs.2.le hy)

/-! ### Theorem 3.4, Remark 4, and Theorem 3.5: Half-Space Poisson Problem -/

/-- The open upper half-space $\mathbb{R}^n_+ = \{\mathbf{z} \in \mathbb{R}^n : z_n > 0\}$. -/
def halfSpacePos (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∀ h : 1 ≤ n, 0 < z ⟨n - 1, Nat.sub_lt h zero_lt_one⟩}
/-- Defining formula for `halfSpacePos`. -/
theorem halfSpacePos_def (n : ℕ) :
    halfSpacePos n = {z | ∀ h : 1 ≤ n, 0 < z ⟨n - 1, Nat.sub_lt h zero_lt_one⟩} := by rfl
/-- Membership in `halfSpacePos n` for $n \ge 1$. -/
@[simp, grind =] theorem mem_halfSpacePos_iff {n : ℕ} (hn : 1 ≤ n) (z : EuclideanSpace ℝ (Fin n)) :
    z ∈ halfSpacePos n ↔ 0 < z ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := ⟨fun h ↦ h hn, fun h _ ↦ h⟩
/-- The upper half-space `halfSpacePos n` is open in $\mathbb{R}^n$. -/
theorem isOpen_halfSpacePos (n : ℕ) : IsOpen (halfSpacePos n) := by
  by_cases hn : 1 ≤ n
  · have hset : halfSpacePos n =
        {z : E n | 0 < z ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩} := by
      ext z; exact mem_halfSpacePos_iff hn z
    rw [hset]; exact isOpen_lt continuous_const (PiLp.continuous_apply 2 _ _)
  · have hset : halfSpacePos n = Set.univ := by ext z; simp [halfSpacePos, hn]
    rw [hset]; exact isOpen_univ
/-- The boundary hyperplane $\partial \mathbb{R}^n_+ = \{\mathbf{z} \in \mathbb{R}^n : z_n =
0\}$. -/
def halfSpaceBoundary (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∀ h : 1 ≤ n, z ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ = 0}
/-- Defining formula for `halfSpaceBoundary`. -/
theorem halfSpaceBoundary_def (n : ℕ) :
    halfSpaceBoundary n = {z | ∀ h : 1 ≤ n, z ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ = 0} := by rfl
/-- Membership in `halfSpaceBoundary n` for $n \ge 1$. -/
@[simp, grind =]
theorem mem_halfSpaceBoundary_iff {n : ℕ} (hn : 1 ≤ n) (z : EuclideanSpace ℝ (Fin n)) :
    z ∈ halfSpaceBoundary n ↔ z ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0 :=
  ⟨fun h ↦ h hn, fun h _ ↦ h⟩
/-- Reflection across $\partial \mathbb{R}^n_+$: $\mathbf{x} \mapsto \mathbf{x} - 2 x_n
\mathbf{e}_n$. -/
noncomputable def reflectLast (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if h : 1 ≤ n then
    x - (2 * x ⟨n - 1, Nat.sub_lt h zero_lt_one⟩) •
      EuclideanSpace.single ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ (1 : ℝ)
  else x
/-- Defining formula for `reflectLast`. -/
theorem reflectLast_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : reflectLast n x = if h : 1 ≤ n then
        x - (2 * x ⟨n - 1, Nat.sub_lt h zero_lt_one⟩) •
          EuclideanSpace.single ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ (1 : ℝ) else x := by rfl
/-- The reflection `reflectLast n` as a linear isometric equivalence of $\mathbb{R}^n$. -/
noncomputable def reflectLastEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  if h : 1 ≤ n then
    (ℝ ∙ EuclideanSpace.single ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ (1 : ℝ))ᗮ.reflection
  else LinearIsometryEquiv.refl ℝ (E n)
private lemma norm_euclideanSpace_single_one {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  have h : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]; simp
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h
/-- `reflectLastEquiv n` evaluates to `reflectLast n`. -/
@[simp, grind =] theorem reflectLastEquiv_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    reflectLastEquiv n x = reflectLast n x := by
  dsimp [reflectLastEquiv, reflectLast]
  split_ifs with h
  · let i : Fin n := ⟨n - 1, Nat.sub_lt h zero_lt_one⟩
    rw [TauCeti.reflection_orthogonal_singleton_apply (norm_euclideanSpace_single_one i),
      EuclideanSpace.inner_single_left]; simp [i]
  · rfl
/-- Coercion of `reflectLastEquiv n` to a function is `reflectLast n`. -/
@[simp] theorem coe_reflectLastEquiv (n : ℕ) :
    (reflectLastEquiv n : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = reflectLast n :=
  funext (reflectLastEquiv_apply n)
/-- `reflectLast n` is an involution. -/
@[simp] theorem reflectLast_reflectLast (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    reflectLast n (reflectLast n x) = x := by
  rw [← reflectLastEquiv_apply, ← reflectLastEquiv_apply]; dsimp [reflectLastEquiv]
  split_ifs with h
  · exact Submodule.reflection_reflection _ x
  · rfl
/-- `reflectLastEquiv n` is its own inverse. -/
@[simp] theorem reflectLastEquiv_symm (n : ℕ) : (reflectLastEquiv n).symm = reflectLastEquiv n :=
  DFunLike.ext _ _ fun x ↦ (reflectLastEquiv n).injective (by simp)
/-- The last coordinate of `reflectLast n x` is negated. -/
@[simp] theorem reflectLast_apply_last {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    reflectLast n x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = -x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  dsimp [reflectLast]; split_ifs; let i : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have h1 : (EuclideanSpace.single i (1 : ℝ)) i = 1 := by
    have h2 := EuclideanSpace.inner_single_left i (1 : ℝ) (EuclideanSpace.single i (1 : ℝ))
    rw [real_inner_self_eq_norm_sq, norm_euclideanSpace_single_one] at h2
    linarith [show (starRingEnd ℝ) 1 * (EuclideanSpace.single i (1 : ℝ)).ofLp i =
      (EuclideanSpace.single i (1 : ℝ)) i by simp]
  change x i - (2 * x i) * (EuclideanSpace.single i (1 : ℝ)) i = -x i; rw [h1]; ring
/-- `reflectLast n` fixes every point on $\partial \mathbb{R}^n_+$. -/
theorem reflectLast_eq_self_of_mem_halfSpaceBoundary {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ halfSpaceBoundary n) : reflectLast n x = x := by
  dsimp [reflectLast]; split_ifs with h
  · rw [hx h, mul_zero, zero_smul, sub_zero]
  · rfl
/-- `reflectLast n` maps $\mathbb{R}^n_+$ into its complement. -/
theorem reflectLast_notMem_halfSpacePos_of_mem {n : ℕ} (hn : 1 ≤ n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ halfSpacePos n) :
    reflectLast n y ∉ halfSpacePos n := by
  rw [mem_halfSpacePos_iff hn, reflectLast_apply_last hn]
  have hypos : 0 < y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := (mem_halfSpacePos_iff hn y).mp hy
  linarith
/-- `reflectLast n` preserves Lebesgue measure on $\mathbb{R}^n$. -/
theorem measurePreserving_reflectLast (n : ℕ) :
    MeasurePreserving (reflectLast n) volume volume := by
  rw [← coe_reflectLastEquiv]; exact (reflectLastEquiv n).measurePreserving
/-- `reflectLast n` is a measurable embedding. -/
theorem measurableEmbedding_reflectLast (n : ℕ) : MeasurableEmbedding (reflectLast n) := by
  rw [← coe_reflectLastEquiv]; exact (reflectLastEquiv n).toHomeomorph.measurableEmbedding
/-- Preimage of a ball under `reflectLast n` is the ball centered at the reflected point. -/
@[simp] theorem preimage_reflectLast_ball (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    reflectLast n ⁻¹' Metric.ball x s = Metric.ball (reflectLast n x) s := by
  rw [← coe_reflectLastEquiv, (reflectLastEquiv n).preimage_ball,
    reflectLastEquiv_symm, reflectLastEquiv_apply]
/-- Squared-distance identity: $\|\mathbf{y} - (\mathbf{x} - 2 x_n \mathbf{e}_n)\|^2 =
\|\mathbf{y} - \mathbf{x}\|^2 + 4 x_n y_n$. -/
theorem norm_sub_reflectLast_sq {n : ℕ} (hn : 1 ≤ n) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖y - reflectLast n x‖ ^ 2 = ‖y - x‖ ^ 2 +
      4 * x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ * y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  set i : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have href : reflectLast n x = (ℝ ∙ EuclideanSpace.single i (1 : ℝ))ᗮ.reflection x := by
    rw [← reflectLastEquiv_apply]; simp [reflectLastEquiv, hn, i]
  rw [href, TauCeti.norm_sub_reflection_orthogonal_singleton_sq (norm_euclideanSpace_single_one i),
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]; simp
/-- For $\mathbf{x} \in \overline{\mathbb{R}^n_+}$ and $\mathbf{y} \in \mathbb{R}^n_+$,
$\|\mathbf{y} - \mathbf{x}\| \le \|\mathbf{y} - (\mathbf{x} - 2 x_n \mathbf{e}_n)\|$. -/
theorem norm_sub_le_norm_sub_reflectLast {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ halfSpacePos n ∪ halfSpaceBoundary n) (hy : y ∈ halfSpacePos n) :
    ‖y - x‖ ≤ ‖y - reflectLast n x‖ := by
  by_cases hn : 1 ≤ n
  · set i : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    have hx_nonneg : 0 ≤ x i := hx.elim (fun h ↦ ((mem_halfSpacePos_iff hn x).mp h).le)
        (fun h ↦ ((mem_halfSpaceBoundary_iff hn x).mp h).symm.le)
    have hy_pos : 0 < y i := (mem_halfSpacePos_iff hn y).mp hy
    have hsq : ‖y - x‖ ^ 2 ≤ ‖y - reflectLast n x‖ ^ 2 := by
      rw [norm_sub_reflectLast_sq hn x y]; have : 0 ≤ 4 * x i * y i := by positivity
      linarith
    exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
  · have href : reflectLast n x = x := (by simp [reflectLast, hn]); rw [href]
/-- For $\mathbf{x} \in \overline{\mathbb{R}^n_+}$, $B_s(\mathbf{x} - 2 x_n \mathbf{e}_n) \cap
\mathbb{R}^n_+ \subseteq B_s(\mathbf{x})$. -/
theorem ball_reflectLast_inter_halfSpacePos_subset_ball {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ halfSpacePos n ∪ halfSpaceBoundary n) (s : ℝ) :
    Metric.ball (reflectLast n x) s ∩ halfSpacePos n ⊆ Metric.ball x s := fun _ ⟨hyB, hyP⟩ ↦ by
  rw [Metric.mem_ball, dist_eq_norm] at hyB ⊢
  exact (norm_sub_le_norm_sub_reflectLast hx hyP).trans_lt hyB
/-- When $\mathrm{supp}(f) \subseteq \mathbb{R}^n_+$ and $\mathbf{x} \in
\overline{\mathbb{R}^n_+}$, the difference of ball indicators of $f$ equals the cut-ball
indicator on $B_s(\mathbf{x}) \setminus B_s(\mathbf{x} - 2 x_n \mathbf{e}_n)$. -/
theorem indicator_ball_sub_indicator_ball_reflectLast {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hsupp : Function.support f ⊆ halfSpacePos n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ halfSpacePos n ∪ halfSpaceBoundary n)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    (Metric.ball x s).indicator f y - (Metric.ball (reflectLast n x) s).indicator f y =
      (Metric.ball x s).indicator
        ((Metric.ball x s \ Metric.ball (reflectLast n x) s).indicator f) y := by
  by_cases hfy : f y = 0
  · by_cases h1 : y ∈ Metric.ball x s <;>
      by_cases h2 : y ∈ Metric.ball (reflectLast n x) s <;> simp [h1, h2, hfy]
  · have hyP : y ∈ halfSpacePos n := hsupp hfy; by_cases hyR : y ∈ Metric.ball (reflectLast n x) s
    · simp [hyR, ball_reflectLast_inter_halfSpacePos_subset_ball hx s ⟨hyR, hyP⟩]
    · by_cases hyB : y ∈ Metric.ball x s <;> simp [hyR, hyB]
/-- When $\mathrm{supp}(f) \subseteq \mathbb{R}^n_+$ and $\mathbf{x} \in
\overline{\mathbb{R}^n_+}$, the difference of ball averages equals the ball average of the cut
function $f \mathbf{1}_{B_s(\mathbf{x}) \setminus B_s(\mathbf{x} - 2 x_n \mathbf{e}_n)}$. -/
theorem setAverage_ball_sub_setAverage_ball_reflectLast {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Integrable f)
    (hsupp : Function.support f ⊆ halfSpacePos n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ halfSpacePos n ∪ halfSpaceBoundary n) (s : ℝ) :
    (⨍ y in Metric.ball x s, f y) - (⨍ y in Metric.ball (reflectLast n x) s, f y) =
      ⨍ y in Metric.ball x s,
        (Metric.ball x s \ Metric.ball (reflectLast n x) s).indicator f y := by
  rw [setAverage_eq, setAverage_eq, setAverage_eq,
    Measure.addHaar_real_ball_center volume (reflectLast n x) s,
    Measure.addHaar_real_ball_center volume x s, ← smul_sub,
    ← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
    ← integral_indicator measurableSet_ball,
    ← integral_sub (hf.indicator measurableSet_ball) (hf.indicator measurableSet_ball)]
  congr 1
  exact integral_congr_ae (ae_of_all _ (indicator_ball_sub_indicator_ball_reflectLast hsupp hx s))
/-- The half-space cut-ball integral average transform: $u(\mathbf{x}) = \int_0^{\infty}
\frac{s}{n} \fint_{B_s(\mathbf{x})} f(\mathbf{y}) \mathbf{1}_{B_s(\mathbf{x}) \setminus
B_s(\mathbf{x} - 2 x_n \mathbf{e}_n)} (\mathbf{y})\,d\mathbf{y}\,ds$. -/
noncomputable def halfSpaceCutBallIAT {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ s in Set.Ioi (0 : ℝ), (s / (n : ℝ)) * (⨍ y in Metric.ball x s,
      (Metric.ball x s \ Metric.ball (reflectLast n x) s).indicator f y)
/-- Defining formula for `halfSpaceCutBallIAT`. -/
theorem halfSpaceCutBallIAT_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : halfSpaceCutBallIAT f x =
      ∫ s in Set.Ioi (0 : ℝ), (s / (n : ℝ)) * (⨍ y in Metric.ball x s,
          (Metric.ball x s \ Metric.ball (reflectLast n x) s).indicator f y) := by rfl
/-- The odd reflection extension $Ef : \mathbb{R}^n \to \mathbb{R}$ across $\partial
\mathbb{R}^n_+$. -/
noncomputable def oddHalfSpaceExt {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  have _ := Classical.propDecidable
  if y ∈ halfSpacePos n then f y
  else if y ∈ halfSpaceBoundary n then 0
  else -f (reflectLast n y)
/-- Defining formula for `oddHalfSpaceExt`. -/
theorem oddHalfSpaceExt_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) : oddHalfSpaceExt f y =
      (have _ := Classical.propDecidable
      if y ∈ halfSpacePos n then f y
      else if y ∈ halfSpaceBoundary n then 0 else -f (reflectLast n y)) := by rfl
/-- On $\mathbb{R}^n_+$, `oddHalfSpaceExt f` agrees with $f$. -/
@[simp] theorem oddHalfSpaceExt_of_mem_halfSpacePos {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ halfSpacePos n) :
    oddHalfSpaceExt f y = f y := by simp [oddHalfSpaceExt, hy]
/-- On $\partial \mathbb{R}^n_+$ (for $n \ge 1$), `oddHalfSpaceExt f` vanishes. -/
@[simp] theorem oddHalfSpaceExt_of_mem_halfSpaceBoundary {n : ℕ} (hn : 1 ≤ n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ halfSpaceBoundary n) : oddHalfSpaceExt f y = 0 := by
  have hnot : y ∉ halfSpacePos n := by
    rw [mem_halfSpacePos_iff hn, (mem_halfSpaceBoundary_iff hn y).mp hy]; exact lt_irrefl 0
  simp [oddHalfSpaceExt, hnot, hy]
/-- When $\mathrm{supp}(f) \subseteq \mathbb{R}^n_+$ and $n \ge 1$, $Ef(\mathbf{y}) =
f(\mathbf{y}) - f(\mathbf{y} - 2 y_n \mathbf{e}_n)$. -/
theorem oddHalfSpaceExt_eq_sub_comp_reflectLast {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hsupp : Function.support f ⊆ halfSpacePos n)
    (y : EuclideanSpace ℝ (Fin n)) : oddHalfSpaceExt f y = f y - f (reflectLast n y) := by
  by_cases hyP : y ∈ halfSpacePos n
  · have h0 : f (reflectLast n y) = 0 := Function.notMem_support.mp fun h ↦
      reflectLast_notMem_halfSpacePos_of_mem hn hyP (hsupp h)
    simp [oddHalfSpaceExt, hyP, h0]
  · have hfy : f y = 0 := Function.notMem_support.mp fun h ↦ hyP (hsupp h)
    by_cases hyB : y ∈ halfSpaceBoundary n
    · rw [reflectLast_eq_self_of_mem_halfSpaceBoundary hyB, hfy]; simp [oddHalfSpaceExt, hyP, hyB]
    · simp [oddHalfSpaceExt, hyP, hyB, hfy]
/-- Smoothness of `oddHalfSpaceExt f` when $f$ is $C^k$ and supported in $\mathbb{R}^n_+$. -/
theorem contDiff_oddHalfSpaceExt {n : ℕ} {k : WithTop ℕ∞} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ k f)
    (hsupp : Function.support f ⊆ halfSpacePos n) : ContDiff ℝ k (oddHalfSpaceExt f) := by
  have heq : oddHalfSpaceExt f = fun y ↦ f y - f (reflectLastEquiv n y) := funext fun y ↦ by
    rw [oddHalfSpaceExt_eq_sub_comp_reflectLast hn hsupp y, reflectLastEquiv_apply]
  rw [heq]; exact hf.sub (hf.comp (reflectLastEquiv n).contDiff)
/-- Compact support of `oddHalfSpaceExt f` when $f$ has compact support in $\mathbb{R}^n_+$. -/
theorem hasCompactSupport_oddHalfSpaceExt {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hc : HasCompactSupport f)
    (hsupp : Function.support f ⊆ halfSpacePos n) : HasCompactSupport (oddHalfSpaceExt f) := by
  have heq : oddHalfSpaceExt f = fun y ↦ f y - f (reflectLastEquiv n y) := funext fun y ↦ by
    rw [oddHalfSpaceExt_eq_sub_comp_reflectLast hn hsupp y, reflectLastEquiv_apply]
  rw [heq]; exact hc.sub (hc.comp_homeomorph (reflectLastEquiv n).toHomeomorph)
/-- Integral of $y \mapsto f(\mathbf{y} - 2 y_n \mathbf{e}_n)$ over $B_s(\mathbf{x})$ equals the
integral of $f$ over $B_s(\mathbf{x} - 2 x_n \mathbf{e}_n)$. -/
theorem setIntegral_comp_reflectLast_ball (n : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    (∫ y in Metric.ball x s, f (reflectLast n y)) =
      ∫ y in Metric.ball (reflectLast n x) s, f y := by
  have h := (measurePreserving_reflectLast n).setIntegral_preimage_emb
    (measurableEmbedding_reflectLast n) f (Metric.ball (reflectLast n x) s)
  simpa [preimage_reflectLast_ball, reflectLast_reflectLast] using h
/-- For $\mathrm{supp}(f) \subseteq \mathbb{R}^n_+$, the integral of `oddHalfSpaceExt f` over
$B_s(\mathbf{x})$ is the difference of the integrals of $f$ over $B_s(\mathbf{x})$ and
$B_s(\mathbf{x} - 2 x_n \mathbf{e}_n)$. -/
theorem setIntegral_oddHalfSpaceExt_ball {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Integrable f)
    (hsupp : Function.support f ⊆ halfSpacePos n) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    (∫ y in Metric.ball x s, oddHalfSpaceExt f y) =
      (∫ y in Metric.ball x s, f y) - ∫ y in Metric.ball (reflectLast n x) s, f y := by
  have heq : oddHalfSpaceExt f = fun y ↦ f y - f (reflectLast n y) :=
    funext (oddHalfSpaceExt_eq_sub_comp_reflectLast hn hsupp)
  have hf_ref : Integrable fun y ↦ f (reflectLast n y) :=
    ((measurePreserving_reflectLast n).integrable_comp_emb
      (measurableEmbedding_reflectLast n)).mpr hf
  rw [heq, integral_sub hf.integrableOn hf_ref.integrableOn, setIntegral_comp_reflectLast_ball]
/-- For every boundary point $\mathbf{x} \in \partial \mathbb{R}^n_+$, $\int_{B_s(\mathbf{x})}
Ef(\mathbf{y})\,d\mathbf{y} = 0$. -/
theorem setIntegral_oddHalfSpaceExt_eq_zero_of_mem_halfSpaceBoundary {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Integrable f)
    (hsupp : Function.support f ⊆ halfSpacePos n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ halfSpaceBoundary n) (s : ℝ) :
    (∫ y in Metric.ball x s, oddHalfSpaceExt f y) = 0 := by
  rw [setIntegral_oddHalfSpaceExt_ball hn hf hsupp x s,
    reflectLast_eq_self_of_mem_halfSpaceBoundary hx, sub_self]
/-- The ball average of `oddHalfSpaceExt f` over $B_s(\mathbf{x})$ is the difference of the ball
averages of $f$ over $B_s(\mathbf{x})$ and $B_s(\mathbf{x} - 2 x_n \mathbf{e}_n)$. -/
theorem setAverage_oddHalfSpaceExt_eq {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Integrable f)
    (hsupp : Function.support f ⊆ halfSpacePos n) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    (⨍ y in Metric.ball x s, oddHalfSpaceExt f y) =
      (⨍ y in Metric.ball x s, f y) - ⨍ y in Metric.ball (reflectLast n x) s, f y := by
  rw [setAverage_eq, setAverage_eq, setAverage_eq,
    Measure.addHaar_real_ball_center volume (reflectLast n x) s,
    Measure.addHaar_real_ball_center volume x s, ← smul_sub,
    setIntegral_oddHalfSpaceExt_ball hn hf hsupp x s]
/-- The half-space odd-extension integral average transform: $u(\mathbf{x}) = \int_0^{\infty}
\frac{s}{n} \fint_{B_s(\mathbf{x})} Ef(\mathbf{y})\,d\mathbf{y}\,ds$. -/
noncomputable def halfSpaceExtIAT {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  poissonBallIAT (oddHalfSpaceExt f) x
/-- Defining formula for `halfSpaceExtIAT`. -/
theorem halfSpaceExtIAT_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    halfSpaceExtIAT f x = poissonBallIAT (oddHalfSpaceExt f) x := by rfl
/-- For $\mathrm{supp}(f) \subseteq \mathbb{R}^n_+$ and $\mathbf{x} \in
\overline{\mathbb{R}^n_+}$, `halfSpaceCutBallIAT f x = halfSpaceExtIAT f x`. -/
theorem halfSpaceCutBallIAT_eq_halfSpaceExtIAT {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Integrable f)
    (hsupp : Function.support f ⊆ halfSpacePos n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ halfSpacePos n ∪ halfSpaceBoundary n) :
    halfSpaceCutBallIAT f x = halfSpaceExtIAT f x := by
  rw [halfSpaceCutBallIAT_def, halfSpaceExtIAT_def, poissonBallIAT_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [setAverage_oddHalfSpaceExt_eq hn hf hsupp x s,
    setAverage_ball_sub_setAverage_ball_reflectLast hf hsupp hx s]
/-- **Dirichlet Poisson problem on the upper half-space via odd extension**: for $n \ge 3$ and
$f \in C^2_c(\mathbb{R}^n)$ with $\mathrm{supp}(f) \subseteq \mathbb{R}^n_+$, $u =
\mathrm{halfSpaceExtIAT}(f)$ satisfies $-\Delta u = f$ in $\mathbb{R}^n_+$. -/
theorem laplacian_halfSpaceExtIAT {n : ℕ} (hn : 3 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hsupp : Function.support f ⊆ halfSpacePos n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ halfSpacePos n) : -Δ (halfSpaceExtIAT f) x = f x := by
  have hn1 : 1 ≤ n := by omega
  have hEf : ContDiff ℝ 2 (oddHalfSpaceExt f) := contDiff_oddHalfSpaceExt hn1 hf hsupp
  have hcEf : HasCompactSupport (oddHalfSpaceExt f) :=
    hasCompactSupport_oddHalfSpaceExt hn1 hc hsupp
  have heq : halfSpaceExtIAT f = poissonBallIAT (oddHalfSpaceExt f) := rfl
  rw [heq, neg_laplacian_poissonBallIAT_apply hn hEf hcEf x,
    oddHalfSpaceExt_of_mem_halfSpacePos f hx]
/-- **Boundary condition for `halfSpaceExtIAT`**: on $\partial \mathbb{R}^n_+$,
$\mathrm{halfSpaceExtIAT}(f) = 0$. -/
theorem halfSpaceExtIAT_eq_zero_of_mem_halfSpaceBoundary {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Integrable f)
    (hsupp : Function.support f ⊆ halfSpacePos n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ halfSpaceBoundary n) : halfSpaceExtIAT f x = 0 := by
  have h0 : ∀ s ∈ Set.Ioi (0 : ℝ),
      (s / (n : ℝ)) * (⨍ y in Metric.ball x s, oddHalfSpaceExt f y) = 0 := fun s _ ↦ by
    rw [setAverage_eq,
      setIntegral_oddHalfSpaceExt_eq_zero_of_mem_halfSpaceBoundary hn hf hsupp hx s,
      smul_zero, mul_zero]
  rw [halfSpaceExtIAT_def, poissonBallIAT_def, setIntegral_congr_fun measurableSet_Ioi h0]; simp
/-- **Dirichlet Poisson problem on the upper half-space via cut-ball averages**: for $n \ge 3$
and $f \in C^2_c(\mathbb{R}^n)$ with $\mathrm{supp}(f) \subseteq \mathbb{R}^n_+$, $u =
\mathrm{halfSpaceCutBallIAT}(f)$ satisfies $-\Delta u = f$ in $\mathbb{R}^n_+$. -/
theorem laplacian_halfSpaceCutBallIAT {n : ℕ} (hn : 3 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hsupp : Function.support f ⊆ halfSpacePos n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ halfSpacePos n) :
    -Δ (halfSpaceCutBallIAT f) x = f x := by
  have hn1 : 1 ≤ n := by omega
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hc
  have hnhds : halfSpaceCutBallIAT f =ᶠ[𝓝 x] halfSpaceExtIAT f := by
    filter_upwards [(isOpen_halfSpacePos n).mem_nhds hx] with z hz
    exact halfSpaceCutBallIAT_eq_halfSpaceExtIAT hn1 hfi hsupp (Or.inl hz)
  rw [(laplacian_congr_nhds hnhds).eq_of_nhds, laplacian_halfSpaceExtIAT hn hf hc hsupp hx]
/-- **Boundary condition for `halfSpaceCutBallIAT`**: on $\partial \mathbb{R}^n_+$,
$\mathrm{halfSpaceCutBallIAT}(f) = 0$. -/
theorem halfSpaceCutBallIAT_eq_zero_of_mem_halfSpaceBoundary {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Integrable f)
    (hsupp : Function.support f ⊆ halfSpacePos n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ halfSpaceBoundary n) :
    halfSpaceCutBallIAT f x = 0 := by
  rw [halfSpaceCutBallIAT_eq_halfSpaceExtIAT hn hf hsupp (Or.inr hx),
    halfSpaceExtIAT_eq_zero_of_mem_halfSpaceBoundary hn hf hsupp hx]
/-- Cancellation of the truncation constant $C_n(R)$ in the method-of-images difference of
fundamental solutions: $G(\mathbf{y}, \mathbf{x}) - G(\mathbf{y}, \mathbf{x} - 2 x_n
\mathbf{e}_n) = K_R(\mathbf{y}, \mathbf{x}) - K_R(\mathbf{y}, \mathbf{x} - 2 x_n \mathbf{e}_n)$. -/
theorem laplaceFundamentalSol_sub_reflectLast_eq_truncatedLaplaceKernel_sub {n : ℕ} (hn : 2 ≤ n)
    {R : ℝ} {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) (hxy' : reflectLast n x ≠ y)
    (hR : ‖x - y‖ < R) (hR' : ‖reflectLast n x - y‖ < R) :
    laplaceFundamentalSol n y x - laplaceFundamentalSol n y (reflectLast n x) =
      truncatedLaplaceKernel n R y x - truncatedLaplaceKernel n R y (reflectLast n x) := by
  rw [truncatedLaplaceKernel_eq_add_laplaceFundamentalSol hn hxy hR,
    truncatedLaplaceKernel_eq_add_laplaceFundamentalSol hn hxy' hR']
  ring

end Papers.arxiv_2111_08146
