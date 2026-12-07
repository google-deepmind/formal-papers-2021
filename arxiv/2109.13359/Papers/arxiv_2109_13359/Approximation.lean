module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nathan Gaby, Fumin Zhang, and Xiaojing Ye,
"Lyapunov-Net: A Deep Neural Network Architecture for Lyapunov Function Approximation",
arXiv:2109.13359 (v2), https://arxiv.org/abs/2109.13359. Original paper copyright (c) 2021
Nathan Gaby, Fumin Zhang, and Xiaojing Ye, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2109_13359/README.md.
-/

public import PaperLib.Analysis.Calculus.VectorCalculus.Operators
public import PaperLib.Analysis.Sobolev.EuclidBoxSobolev
public import PaperLib.NumericalAnalysis.NeuralNetwork.UniformApproximation
public import Papers.arxiv_2109_13359.RepuNetworks

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Papers.arxiv_2109_13359.PolyApprox

/-!
# Universal `W^{1,∞}` RePU Approximation and Lyapunov-Net Density

This module formalizes Section III-C (Lemmas 1 and 2, lines 337–439) of Gaby, Zhang, and Ye,
*"Lyapunov-Net: A Deep Neural Network Architecture for Lyapunov Function Approximation"*
(`arXiv:2109.13359v2`):

1. **Symmetric unit hypercube `Ω = [-1, 1]^d`, coordinate partial derivatives, and `W^{1,∞}`
   Sobolev norms**: `unitSymmCube` (instantiated as `NeuralNetwork.closedCube d 1`),
   `coordPartialDeriv` (instantiated as `EuclideanSpace.coordPartialDeriv`), operator-norm bounds
   between `coordPartialDeriv` and `fderiv`, `w1InftyENormOn` (which on `C^1` functions agrees
   with the distributional weak-derivative `W^{1,∞}` norm), and `memSobolevBall_one_of_contDiffOn`
   connecting `C^1` uniform bounds to `MeasureTheory.MemSobolevBall 1`.
2. **Universal `W^{1,∞}(Ω)` approximation for bounded-weight RePU networks** (Lemma 1,
   ``, lines 382–393): both the explicit non-`C^1` counterexample
   `absFirstCoord` (`memSobolevBall_absFirstCoord`,
   `not_exists_contDiff_memSobolevBall_approx_absFirstCoord`,
   `not_exists_repu_annChain_memSobolevBall_approx_absFirstCoord`, and the `w1InftyENormOn`
   counterparts) and the repaired `C^1` approximation theorems
   `exists_bounded_repu_annChain_w1Infty_approx_of_contDiffOn` and
   `exists_bounded_repu_annChain_w1Infty_approx` (including `MeasureTheory.MemSobolevBall 1`).
3. **Sign-definite parameter subsets and density of bounded-weight RePU Lyapunov-Nets in `𝒮` on
   `Ω_δ`** (Lemma 2, ``, lines 396–439): `lyapunovTargetSpace` (`𝒮`, for
   `gbar` that is `C^1` on an open neighborhood of `Ω`), `positiveBranchParamSet`,
   `signDefiniteParamSet`, and
   `exists_bounded_repu_lyapunovNet_w1Infty_approx_on_puncturedDomain` (including
   `MeasureTheory.MemSobolevBall 1`).

## Source correspondence

From `lyapunov_net.tex`:
- Section III-C preamble (lines 337–341): `unitSymmCube`, `coordPartialDeriv`, `w1InftyENormOn`,
  `memSobolevBall_one_of_contDiffOn`.
- Section III-C, Lemma 1 (``, lines 382–393):
  `absFirstCoord`, `w1InftyENormOn_absFirstCoord_le`, `memSobolevBall_absFirstCoord`,
  `not_exists_repu_annChain_w1InftyENormOn_approx_absFirstCoord`,
  `not_exists_contDiff_memSobolevBall_approx_absFirstCoord`,
  `not_exists_repu_annChain_memSobolevBall_approx_absFirstCoord`,
  `exists_bounded_repu_annChain_w1Infty_approx_of_contDiffOn`,
  `exists_bounded_repu_annChain_w1Infty_approx`.
- Section III-C, Lemma 2 (``, lines 396–439): `lyapunovTargetSpace`,
  `positiveBranchParamSet`, `signDefiniteParamSet`,
  `exists_bounded_repu_lyapunovNet_w1Infty_approx_on_puncturedDomain`.

## Formalization Notes

See `Papers/arxiv_2109_13359/README.md` (`## Formalization Notes`) for the regularity hypothesis
note in Lemma 1 (``, lines 382–393) and the near-origin smoothness note in the
proof of Lemma 2 (``, lines 401–402).
-/

public section

namespace Papers.arxiv_2109_13359

open NeuralNetwork

noncomputable section

/-! ### 1. Cube Domain `Ω = [-1, 1]^d`, Coordinate Partial Derivatives, and `W^{1,∞}` Norm -/

section DomainAndSobolevNorm

private lemma euclid_single_apply {d : ℕ} (i : Fin d) (a : ℝ) (j : Fin d) :
    (EuclideanSpace.single i a) j = if j = i then a else 0 := by
  simp [EuclideanSpace.single]

private lemma norm_euclid_single_one {d : ℕ} (i : Fin d) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp

private lemma abs_coord_le_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |v i| ≤ ‖v‖ := by
  rw [← Real.sqrt_sq (abs_nonneg (v i)), EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  have hsum : (v i) ^ 2 ≤ ∑ j : Fin d, ‖v j‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using
      Finset.single_le_sum (f := fun j : Fin d ↦ ‖v j‖ ^ 2)
        (fun j _ ↦ sq_nonneg ‖v j‖) (Finset.mem_univ i)
  linarith [sq_abs (v i)]

/-- The symmetric unit hypercube domain `Ω = [-1, 1]^d ⊆ EuclideanSpace ℝ (Fin d)`,
instantiated as `NeuralNetwork.closedCube d 1`. -/
abbrev unitSymmCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  NeuralNetwork.closedCube d 1

lemma unitSymmCube_def (d : ℕ) :
    unitSymmCube d = {x | ∀ i : Fin d, x i ∈ Set.Icc (-1) 1} :=
  NeuralNetwork.closedCube_def d 1

theorem mem_unitSymmCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitSymmCube d ↔ ∀ i : Fin d, x i ∈ Set.Icc (-1) 1 :=
  NeuralNetwork.mem_closedCube_iff

theorem zero_mem_unitSymmCube (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ unitSymmCube d := by
  rw [mem_unitSymmCube_iff]
  exact fun _ ↦ ⟨by simp, by simp⟩

/-- The unit hypercube `Ω = [-1, 1]^d` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_unitSymmCube (d : ℕ) : IsCompact (unitSymmCube d) := by
  have heq : unitSymmCube d =
      (WithLp.toLp 2) '' Set.Icc (fun _ : Fin d ↦ (-1 : ℝ)) (fun _ ↦ 1) := by
    ext x; rw [mem_unitSymmCube_iff]; constructor
    · intro hx; exact ⟨x.ofLp, ⟨fun i ↦ (hx i).1, fun i ↦ (hx i).2⟩, rfl⟩
    · rintro ⟨y, ⟨hy₁, hy₂⟩, rfl⟩ i; exact ⟨hy₁ i, hy₂ i⟩
  rw [heq]; exact isCompact_Icc.image (PiLp.continuous_toLp 2 _)

/-- The unit hypercube `Ω = [-1, 1]^d` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_unitSymmCube (d : ℕ) : IsClosed (unitSymmCube d) :=
  (isCompact_unitSymmCube d).isClosed

/-- The unit hypercube `Ω = [-1, 1]^d` is Borel measurable. -/
theorem measurableSet_unitSymmCube (d : ℕ) : MeasurableSet (unitSymmCube d) :=
  (isClosed_unitSymmCube d).measurableSet

/-- For any measurable domain `Ω` and radius `δ`, the punctured domain `Ω_δ = Ω \ B(0; δ)` is
measurable. -/
theorem measurableSet_puncturedDomain {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (δ : ℝ) : MeasurableSet (puncturedDomain Ω δ) := by
  rw [puncturedDomain_def]
  exact hΩ.diff Metric.isOpen_ball.measurableSet

/-- Every point `x ∈ [-1, 1]^d` has Euclidean norm at most `√d`. -/
theorem norm_le_sqrt_of_mem_unitSymmCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitSymmCube d) : ‖x‖ ≤ Real.sqrt d := by
  rw [mem_unitSymmCube_iff] at hx
  rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin d, ‖x i‖ ^ 2
      ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        have hi : |x i| ≤ 1 := abs_le.mpr (hx i)
        rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (x i)]
    _ = d := by simp

/-- Every point `x ∈ [-1, 1]^d` has `ℓ∞` norm `‖x.ofLp‖ ≤ 1`. -/
theorem norm_ofLp_le_one_of_mem_unitSymmCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitSymmCube d) : ‖x.ofLp‖ ≤ 1 := by
  rw [mem_unitSymmCube_iff] at hx
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs]
  exact abs_le.mpr (hx i)

/-- Coordinate partial derivative `D_i g(x) = fderiv ℝ g x (e_i)` along the `i`-th standard
Euclidean basis vector `e_i = EuclideanSpace.single i 1`, instantiated as
`EuclideanSpace.coordPartialDeriv`. -/
abbrev coordPartialDeriv {d : ℕ} (i : Fin d)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  EuclideanSpace.coordPartialDeriv i g x

lemma coordPartialDeriv_def {d : ℕ} (i : Fin d)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    coordPartialDeriv i g x = fderiv ℝ g x (EuclideanSpace.single i 1) :=
  EuclideanSpace.coordPartialDeriv_def i g x

lemma coordPartialDeriv_apply {d : ℕ} (i : Fin d)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    coordPartialDeriv i g x = fderiv ℝ g x (EuclideanSpace.single i 1) :=
  EuclideanSpace.coordPartialDeriv_def i g x

/-- Linearity of `coordPartialDeriv` on differences of functions differentiable at `x`. -/
theorem coordPartialDeriv_sub {d : ℕ} (i : Fin d)
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hg₁ : DifferentiableAt ℝ g₁ x) (hg₂ : DifferentiableAt ℝ g₂ x) :
    coordPartialDeriv i (g₁ - g₂) x =
      coordPartialDeriv i g₁ x - coordPartialDeriv i g₂ x := by
  simp [coordPartialDeriv_def, fderiv_sub hg₁ hg₂]

/-- Every coordinate partial derivative has magnitude bounded by the operator norm of the Fréchet
derivative: `|D_i g(x)| ≤ ‖fderiv ℝ g x‖`. -/
theorem abs_coordPartialDeriv_le_norm_fderiv {d : ℕ} (i : Fin d)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |coordPartialDeriv i g x| ≤ ‖fderiv ℝ g x‖ := by
  have hle := (fderiv ℝ g x).le_opNorm (EuclideanSpace.single i (1 : ℝ))
  simpa [coordPartialDeriv_def, Real.norm_eq_abs, norm_euclid_single_one] using hle

/-- Coordinate expansion of `fderiv ℝ g x v`:
`fderiv ℝ g x v = ∑ i : Fin d, coordPartialDeriv i g x * v i`. -/
theorem fderiv_apply_eq_sum_coordPartialDeriv {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ g x v = ∑ i : Fin d, coordPartialDeriv i g x * v i := by
  simpa [orbitalDeriv_def, coordPartialDeriv_def] using
    orbitalDeriv_eq_sum_coord g (fun _ ↦ v) x

/-- Cauchy–Schwarz bound: if `|D_i g(x)| ≤ ε` for all `i : Fin d` (`0 ≤ ε`), then
`|fderiv ℝ g x v| ≤ ε * √d * ‖v‖` for every vector `v : EuclideanSpace ℝ (Fin d)`. -/
theorem abs_fderiv_apply_le_sqrt_mul_of_coordPartialDeriv_le {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hε : 0 ≤ ε) (hD : ∀ i : Fin d, |coordPartialDeriv i g x| ≤ ε)
    (v : EuclideanSpace ℝ (Fin d)) :
    |fderiv ℝ g x v| ≤ ε * Real.sqrt d * ‖v‖ := by
  rw [fderiv_apply_eq_sum_coordPartialDeriv]
  have htri : |∑ i : Fin d, coordPartialDeriv i g x * v i| ≤
      ∑ i : Fin d, |coordPartialDeriv i g x| * |v i| :=
    (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ abs_mul _ _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin d ↦ |coordPartialDeriv i g x|) (fun i : Fin d ↦ |v i|)
  have hsum_D : ∑ i : Fin d, |coordPartialDeriv i g x| ^ 2 ≤ (ε * Real.sqrt d) ^ 2 := by
    calc ∑ i : Fin d, |coordPartialDeriv i g x| ^ 2
        ≤ ∑ _i : Fin d, ε ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          nlinarith [hD i, abs_nonneg (coordPartialDeriv i g x)]
      _ = (d : ℝ) * ε ^ 2 := by simp
      _ = (ε * Real.sqrt d) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), mul_comm]
  have hsum_v : ∑ i : Fin d, |v i| ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ sq_abs (v i)
  have hsq : (∑ i : Fin d, |coordPartialDeriv i g x| * |v i|) ^ 2 ≤
      (ε * Real.sqrt d * ‖v‖) ^ 2 := by
    calc (∑ i : Fin d, |coordPartialDeriv i g x| * |v i|) ^ 2
        ≤ (∑ i : Fin d, |coordPartialDeriv i g x| ^ 2) * (∑ i : Fin d, |v i| ^ 2) := hcs
      _ ≤ (ε * Real.sqrt d) ^ 2 * ‖v‖ ^ 2 := by
          rw [hsum_v]; exact mul_le_mul_of_nonneg_right hsum_D (sq_nonneg ‖v‖)
      _ = (ε * Real.sqrt d * ‖v‖) ^ 2 := by ring
  exact htri.trans (le_of_sq_le_sq hsq (by positivity))

/-- Operator-norm bound: if `|D_i g(x)| ≤ ε` for all `i : Fin d` (`0 ≤ ε`), then
`‖fderiv ℝ g x‖ ≤ ε * √d`. -/
theorem norm_fderiv_le_sqrt_mul_of_coordPartialDeriv_le {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hε : 0 ≤ ε) (hD : ∀ i : Fin d, |coordPartialDeriv i g x| ≤ ε) :
    ‖fderiv ℝ g x‖ ≤ ε * Real.sqrt d := by
  refine (fderiv ℝ g x).opNorm_le_bound (by positivity) fun v ↦ ?_
  simpa [Real.norm_eq_abs] using abs_fderiv_apply_le_sqrt_mul_of_coordPartialDeriv_le hε hD v

/-- The extended-real `W^{1,∞}(S)` classical-derivative seminorm
`max (\esssup_{x ∈ S} |g(x)|, max_{1 ≤ i ≤ d} \esssup_{x ∈ S} |D_i g(x)|)` on a subset
`S ⊆ EuclideanSpace ℝ (Fin d)`. On `C^1` functions this agrees with the distributional
weak-derivative `W^{1,∞}` norm characterized by `MeasureTheory.MemSobolevBall 1`. -/
def w1InftyENormOn {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : ENNReal :=
  max (MeasureTheory.eLpNormEssSup g (MeasureTheory.volume.restrict S))
    (Finset.univ.sup fun i : Fin d ↦
      MeasureTheory.eLpNormEssSup (coordPartialDeriv i g) (MeasureTheory.volume.restrict S))

lemma w1InftyENormOn_def {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    w1InftyENormOn S g =
      max (MeasureTheory.eLpNormEssSup g (MeasureTheory.volume.restrict S))
        (Finset.univ.sup fun i : Fin d ↦
          MeasureTheory.eLpNormEssSup (coordPartialDeriv i g)
            (MeasureTheory.volume.restrict S)) := by rfl

/-- When `g` and its coordinate partial derivatives are `AEStronglyMeasurable` on `S`,
`w1InftyENormOn S g` agrees with the `eLpNorm · ⊤` formulation. -/
theorem w1InftyENormOn_eq_eLpNorm_top {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : MeasureTheory.AEStronglyMeasurable g (MeasureTheory.volume.restrict S))
    (hD : ∀ i : Fin d,
      MeasureTheory.AEStronglyMeasurable (coordPartialDeriv i g)
        (MeasureTheory.volume.restrict S)) :
    w1InftyENormOn S g =
      max (MeasureTheory.eLpNorm g ⊤ (MeasureTheory.volume.restrict S))
        (Finset.univ.sup fun i : Fin d ↦
          MeasureTheory.eLpNorm (coordPartialDeriv i g) ⊤
            (MeasureTheory.volume.restrict S)) := by
  rw [w1InftyENormOn_def, MeasureTheory.eLpNorm_exponent_top hg]
  congr 1; refine Finset.sup_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.eLpNorm_exponent_top (hD i)]

/-- Pointwise bounds `|g(x)| ≤ ε` and `|D_i g(x)| ≤ ε` on a measurable set `S` imply
`w1InftyENormOn S g ≤ ENNReal.ofReal ε`. -/
theorem w1InftyENormOn_le_of_forall_le {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ}
    (hS : MeasurableSet S) (hg : ∀ x ∈ S, |g x| ≤ ε)
    (hD : ∀ i : Fin d, ∀ x ∈ S, |coordPartialDeriv i g x| ≤ ε) :
    w1InftyENormOn S g ≤ ENNReal.ofReal ε := by
  rw [w1InftyENormOn_def]; refine max_le ?_ (Finset.sup_le fun i _ ↦ ?_)
  · refine MeasureTheory.eLpNormEssSup_le_of_ae_bound ?_
    exact MeasureTheory.ae_restrict_of_forall_mem hS fun x hx ↦ by
      simpa [Real.norm_eq_abs] using hg x hx
  · refine MeasureTheory.eLpNormEssSup_le_of_ae_bound ?_
    exact MeasureTheory.ae_restrict_of_forall_mem hS fun x hx ↦ by
      simpa [Real.norm_eq_abs] using hD i x hx

private lemma multiIndex_le_one_cases {d : ℕ} {α : Fin d → ℕ} (hα : ∑ i, α i ≤ 1) :
    α = 0 ∨ ∃ j : Fin d, α = Pi.single j 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hα with h0 | h1
  · left; ext i
    have hi : α i ≤ ∑ k : Fin d, α k :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    change α i = 0; omega
  · right
    have hne : ∃ j : Fin d, α j ≠ 0 := by
      by_contra hall; push Not at hall
      have : ∑ i, α i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
      omega
    obtain ⟨j, hj⟩ := hne
    refine ⟨j, ?_⟩
    ext k
    by_cases hkj : k = j
    · subst hkj
      have hle : α k ≤ ∑ i, α i :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
      simp only [Pi.single_eq_same]; omega
    · simp only [Pi.single_eq_of_ne hkj]
      have hpair : α k + α j ≤ ∑ i, α i := by
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := α)
          (Finset.subset_univ ({k, j} : Finset _)) (fun _ _ _ ↦ Nat.zero_le _)
        rwa [Finset.sum_pair hkj] at hsum
      omega

private lemma fin_foldr_comp_eq_id {α : Type*} :
    ∀ (n : ℕ) (f : Fin n → α → α), (∀ i, f i = id) →
      Fin.foldr n (fun i acc ↦ f i ∘ acc) id = id
  | 0, _, _ => rfl
  | n + 1, f, hf => by
      rw [Fin.foldr_succ, hf 0, fin_foldr_comp_eq_id n (fun i ↦ f i.succ) (fun i ↦ hf i.succ)]
      rfl

private lemma fin_foldr_comp_single {α : Type*} :
    ∀ (n : ℕ) (j : Fin n) (f : Fin n → α → α), (∀ i, i ≠ j → f i = id) →
      Fin.foldr n (fun i acc ↦ f i ∘ acc) id = f j
  | 0, j, _, _ => Fin.elim0 j
  | n + 1, j, f, hf => by
      rw [Fin.foldr_succ]
      induction j using Fin.cases with
      | zero =>
          rw [fin_foldr_comp_eq_id n (fun i ↦ f i.succ) fun i ↦ hf i.succ (Fin.succ_ne_zero i)]
          rfl
      | succ k =>
          rw [hf 0 (Fin.succ_ne_zero k).symm,
            fin_foldr_comp_single n k (fun i ↦ f i.succ) fun i hik ↦
              hf i.succ (fun h ↦ hik (Fin.succ_injective _ h))]
          rfl

private lemma euclidMultiIndexDeriv_single_one {d : ℕ} (j : Fin d)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    MeasureTheory.euclidMultiIndexDeriv (Pi.single j 1) φ =
      MeasureTheory.euclidCoordDeriv j φ := by
  rw [MeasureTheory.euclidMultiIndexDeriv_def]
  have hfold := fin_foldr_comp_single d j
    (fun i ↦ (MeasureTheory.euclidCoordDeriv i)^[(Pi.single j 1 : Fin d → ℕ) i]) fun i hij ↦ by
      simp [Pi.single_eq_of_ne hij]
  simpa using congrFun hfold φ

private lemma coordPartialDeriv_eq_euclidCoordDeriv {d : ℕ} (i : Fin d)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    coordPartialDeriv i g x = MeasureTheory.euclidCoordDeriv i g x := by
  rw [coordPartialDeriv_def, MeasureTheory.euclidCoordDeriv_apply]

/-- If `g` is `C^1` on a set `U ⊇ S` containing a measurable set `S`, and satisfies pointwise
bounds `|g x| ≤ ε` and `|coordPartialDeriv i g x| ≤ ε` on `S` (`0 ≤ ε`), then `g` lies in the
distributional weak-derivative Sobolev ball `MeasureTheory.MemSobolevBall 1 ε S g`. -/
theorem memSobolevBall_one_of_contDiffOn {d : ℕ}
    {U S : Set (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ}
    (hSU : S ⊆ U) (hS : MeasurableSet S) (hg : ContDiffOn ℝ 1 g U) (hε : 0 ≤ ε)
    (hval : ∀ x ∈ S, |g x| ≤ ε)
    (hD : ∀ i : Fin d, ∀ x ∈ S, |coordPartialDeriv i g x| ≤ ε) :
    MeasureTheory.MemSobolevBall 1 ε S g := by
  refine MeasureTheory.memSobolevBall_of_contDiffOn hε
    ((hg.continuousOn.mono hSU).aestronglyMeasurable hS)
    (MeasureTheory.ae_restrict_of_forall_mem hS hval)
    (hg.mono (interior_subset.trans hSU)) ?_
  intro x hx α hα
  rcases multiIndex_le_one_cases hα with rfl | ⟨j, rfl⟩
  · rw [MeasureTheory.euclidMultiIndexDeriv_zero]
    exact hval x (interior_subset hx)
  · rw [euclidMultiIndexDeriv_single_one, ← coordPartialDeriv_eq_euclidCoordDeriv]
    exact hD j x (interior_subset hx)

end DomainAndSobolevNorm

/-! ### 2. Universal `W^{1,∞}(Ω)` Approximation for RePU Networks and Counterexample -/

section RePUApproximation

/-- Scaled absolute first-coordinate function `x ↦ c * |x_0|` (`d ≥ 1`), used as a counterexample
showing that a non-`C^1` function in `W^{1,∞}(Ω)` cannot be approximated in `W^{1,∞}(Ω)` by `C^1`
functions or RePU networks. -/
def absFirstCoord {d : ℕ} (hd : 0 < d) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  c * |x ⟨0, hd⟩|

lemma absFirstCoord_def {d : ℕ} (hd : 0 < d) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    absFirstCoord hd c x = c * |x ⟨0, hd⟩| := by rfl

@[simp, grind =]
lemma absFirstCoord_apply {d : ℕ} (hd : 0 < d) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    absFirstCoord hd c x = c * |x ⟨0, hd⟩| := by rfl

private lemma hasFDerivAt_absFirstCoord_of_pos {d : ℕ} (hd : 0 < d) (c : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : 0 < x ⟨0, hd⟩) :
    HasFDerivAt (absFirstCoord hd c) (c • EuclideanSpace.proj (𝕜 := ℝ) ⟨0, hd⟩) x := by
  let i₀ : Fin d := ⟨0, hd⟩
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := c • EuclideanSpace.proj i₀
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin d) | 0 < y i₀} :=
    isOpen_lt continuous_const (EuclideanSpace.proj i₀).continuous
  have hev : (fun y : EuclideanSpace ℝ (Fin d) ↦ L y) =ᶠ[nhds x] absFirstCoord hd c := by
    filter_upwards [hopen.mem_nhds hx] with y hy; simp [L, i₀, abs_of_pos hy]
  exact L.hasFDerivAt.congr_of_eventuallyEq hev.symm

private lemma hasFDerivAt_absFirstCoord_of_neg {d : ℕ} (hd : 0 < d) (c : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ⟨0, hd⟩ < 0) :
    HasFDerivAt (absFirstCoord hd c) ((-c) • EuclideanSpace.proj (𝕜 := ℝ) ⟨0, hd⟩) x := by
  let i₀ : Fin d := ⟨0, hd⟩
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := (-c) • EuclideanSpace.proj i₀
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin d) | y i₀ < 0} :=
    isOpen_lt (EuclideanSpace.proj i₀).continuous continuous_const
  have hev : (fun y : EuclideanSpace ℝ (Fin d) ↦ L y) =ᶠ[nhds x] absFirstCoord hd c := by
    filter_upwards [hopen.mem_nhds hx] with y hy; simp [L, i₀, abs_of_neg hy]
  exact L.hasFDerivAt.congr_of_eventuallyEq hev.symm

/-- On `x ⟨0, hd⟩ > 0`, `absFirstCoord hd c` has first partial derivative `+c`. -/
theorem coordPartialDeriv_absFirstCoord_of_pos {d : ℕ} (hd : 0 < d) (c : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : 0 < x ⟨0, hd⟩) :
    coordPartialDeriv ⟨0, hd⟩ (absFirstCoord hd c) x = c := by
  rw [coordPartialDeriv_def, (hasFDerivAt_absFirstCoord_of_pos hd c hx).fderiv]; simp

/-- On `x ⟨0, hd⟩ < 0`, `absFirstCoord hd c` has first partial derivative `-c`. -/
theorem coordPartialDeriv_absFirstCoord_of_neg {d : ℕ} (hd : 0 < d) (c : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ⟨0, hd⟩ < 0) :
    coordPartialDeriv ⟨0, hd⟩ (absFirstCoord hd c) x = -c := by
  rw [coordPartialDeriv_def, (hasFDerivAt_absFirstCoord_of_neg hd c hx).fderiv]; simp

/-- For `0 ≤ c`, `absFirstCoord hd c` is `c`-Lipschitz on `EuclideanSpace ℝ (Fin d)`. -/
theorem lipschitzWith_absFirstCoord {d : ℕ} (hd : 0 < d) {c : ℝ} (hc : 0 ≤ c) :
    LipschitzWith (Real.toNNReal c) (absFirstCoord hd c) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal c hc, Real.dist_eq, absFirstCoord_def, absFirstCoord_def, ← mul_sub,
    abs_mul, abs_of_nonneg hc, dist_eq_norm]
  exact mul_le_mul_of_nonneg_left
    ((abs_abs_sub_abs_le_abs_sub _ _).trans (abs_coord_le_norm (x - y) ⟨0, hd⟩)) hc

/-- For `0 ≤ c ≤ B`, `absFirstCoord hd c` satisfies
`w1InftyENormOn (unitSymmCube d) (absFirstCoord hd c) ≤ ENNReal.ofReal B`. -/
theorem w1InftyENormOn_absFirstCoord_le {d : ℕ} (hd : 0 < d) {c B : ℝ}
    (hc : 0 ≤ c) (hcB : c ≤ B) :
    w1InftyENormOn (unitSymmCube d) (absFirstCoord hd c) ≤ ENNReal.ofReal B := by
  refine w1InftyENormOn_le_of_forall_le (measurableSet_unitSymmCube d)
    (fun x hx ↦ ?_) (fun i x _ ↦ ?_)
  · rw [mem_unitSymmCube_iff] at hx
    rw [absFirstCoord_def, abs_mul, abs_of_nonneg hc, abs_abs]
    have hx0 : |x ⟨0, hd⟩| ≤ 1 := abs_le.mpr (hx ⟨0, hd⟩)
    nlinarith
  · refine (abs_coordPartialDeriv_le_norm_fderiv i (absFirstCoord hd c) x).trans ?_
    have hlip := norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_absFirstCoord hd hc) (x₀ := x)
    rw [Real.coe_toNNReal c hc] at hlip; exact hlip.trans hcB

private def absFirstCoordWeakDeriv {d : ℕ} (hd : 0 < d) (c : ℝ) (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if j = ⟨0, hd⟩ then (if 0 < x ⟨0, hd⟩ then c else -c) else 0

private lemma abs_absFirstCoordWeakDeriv_le {d : ℕ} (hd : 0 < d) (c : ℝ) (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    |absFirstCoordWeakDeriv hd c j x| ≤ |c| := by
  dsimp [absFirstCoordWeakDeriv]
  split_ifs <;> simp

private lemma measurable_absFirstCoordWeakDeriv {d : ℕ} (hd : 0 < d) (c : ℝ) (j : Fin d) :
    Measurable (absFirstCoordWeakDeriv hd c j) := by
  by_cases hj : j = ⟨0, hd⟩
  · have heq : absFirstCoordWeakDeriv hd c j =
        fun x : EuclideanSpace ℝ (Fin d) ↦ if 0 < x ⟨0, hd⟩ then c else -c := by
      ext x; simp [absFirstCoordWeakDeriv, hj]
    rw [heq]
    exact Measurable.ite
      (isOpen_lt continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, hd⟩ : Fin d)).continuous).measurableSet
      measurable_const measurable_const
  · have heq : absFirstCoordWeakDeriv hd c j = fun _ ↦ (0 : ℝ) := by
      ext x; simp [absFirstCoordWeakDeriv, hj]
    rw [heq]
    exact measurable_const

private lemma ae_coord_ne_zero {d : ℕ} (i₀ : Fin d) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂MeasureTheory.volume, x i₀ ≠ 0 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) i₀).toLinearMap
  have hS_ne_top : S ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single i₀ (1 : ℝ) ∈ S := by rw [htop]; trivial
    have h0 : (EuclideanSpace.single i₀ (1 : ℝ)) i₀ = 0 := hmem
    simp at h0
  have hvol : MeasureTheory.volume (S : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
    MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume S hS_ne_top
  have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂MeasureTheory.volume,
      x ∉ (S : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [MeasureTheory.ae_iff]
    simpa [Set.compl_ofPred] using hvol
  exact hae.mono fun x hx ↦ hx

private lemma hasMultiIndexWeakDerivOn_absFirstCoord_single {d : ℕ} (hd : 0 < d) (c : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) (j : Fin d) :
    MeasureTheory.HasMultiIndexWeakDerivOn U (Pi.single j 1)
      (absFirstCoord hd c) (absFirstCoordWeakDeriv hd c j) := by
  let i₀ : Fin d := ⟨0, hd⟩
  have hf_cont : Continuous (absFirstCoord hd c) :=
    continuous_const.mul (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) i₀).continuous)
  have hw_loc : MeasureTheory.LocallyIntegrable (absFirstCoordWeakDeriv hd c j)
      MeasureTheory.volume := by
    intro x
    refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one, ?_⟩
    exact (MeasureTheory.integrableOn_const (C := |c|)
      (hs := MeasureTheory.measure_closedBall_lt_top.ne)).mono'
      (measurable_absFirstCoordWeakDeriv hd c j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        simpa [Real.norm_eq_abs] using abs_absFirstCoordWeakDeriv_le hd c j y)
  refine ⟨hf_cont.locallyIntegrable.locallyIntegrableOn U, hw_loc.locallyIntegrableOn U,
    fun φ hφ_cs hφ_cd hφ_sub ↦ ?_⟩
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε_le (n : ℕ) : ε n ≤ 1 := by
    dsimp [ε]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hε_tendsto : Filter.Tendsto ε Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun n x ↦ c * Real.sqrt ((x i₀) ^ 2 + (ε n) ^ 2)
  have hf_cd (n : ℕ) : ContDiff ℝ (1 : ℕ) (f n) :=
    contDiff_const.mul
      ((((EuclideanSpace.proj (𝕜 := ℝ) i₀).contDiff.pow 2).add contDiff_const).sqrt fun x ↦ by
        have hpos : 0 < (x i₀) ^ 2 + (ε n) ^ 2 := by positivity
        exact hpos.ne')
  have hf_deriv (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
      MeasureTheory.euclidCoordDeriv j (f n) x =
        if j = i₀ then c * (x i₀ / Real.sqrt ((x i₀) ^ 2 + (ε n) ^ 2)) else 0 := by
    have hpos : 0 < (x i₀) ^ 2 + (ε n) ^ 2 := by positivity
    have h1d : HasDerivAt (fun t : ℝ ↦ c * Real.sqrt (t ^ 2 + (ε n) ^ 2))
        (c * (x i₀ / Real.sqrt ((x i₀) ^ 2 + (ε n) ^ 2))) (x i₀) := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + (ε n) ^ 2) (2 * x i₀) (x i₀) := by
        simpa using ((hasDerivAt_pow 2 (x i₀)).add_const ((ε n) ^ 2))
      have hrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + (ε n) ^ 2))
          (1 / (2 * Real.sqrt ((x i₀) ^ 2 + (ε n) ^ 2)) * (2 * x i₀)) (x i₀) :=
        HasDerivAt.comp (x i₀) (Real.hasDerivAt_sqrt hpos.ne') hsq
      refine (hrt.const_mul c).congr_deriv ?_
      have hsne : Real.sqrt ((x i₀) ^ 2 + (ε n) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hsne]
    have hfd : HasFDerivAt (f n)
        ((c * (x i₀ / Real.sqrt ((x i₀) ^ 2 + (ε n) ^ 2))) •
          EuclideanSpace.proj (𝕜 := ℝ) i₀) x := by
      simpa [Function.comp_def, f, EuclideanSpace.proj] using
        h1d.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) i₀).hasFDerivAt
    rw [MeasureTheory.euclidCoordDeriv_apply, hfd.fderiv]
    by_cases hj : j = i₀
    · simp [hj]
    · have hne : i₀ ≠ j := Ne.symm hj
      simp [hj, hne]
  have hwd_n (n : ℕ) :
      (∫ x in U, f n x * MeasureTheory.euclidMultiIndexDeriv (Pi.single j 1) φ x) =
        (-1 : ℝ) ^ (∑ i : Fin d, (Pi.single j 1 : Fin d → ℕ) i) *
          ∫ x in U, MeasureTheory.euclidCoordDeriv j (f n) x * φ x := by
    have hsum : ∑ i : Fin d, (Pi.single j 1 : Fin d → ℕ) i = 1 := by simp
    have hcd : ContDiff ℝ (∑ i : Fin d, (Pi.single j 1 : Fin d → ℕ) i : ℕ) (f n) := by
      rw [hsum]; exact hf_cd n
    have h := (MeasureTheory.hasMultiIndexWeakDerivOn_of_contDiff U (Pi.single j 1) hcd).2.2
      φ hφ_cs hφ_cd hφ_sub
    rw [euclidMultiIndexDeriv_single_one j (f n)] at h
    exact h
  have hφ_α_cont : Continuous (MeasureTheory.euclidMultiIndexDeriv (Pi.single j 1) φ) := by
    have hsum : ∑ i : Fin d, (Pi.single j 1 : Fin d → ℕ) i = 1 := by simp
    have h1 : ContDiff ℝ (0 + (∑ i : Fin d, (Pi.single j 1 : Fin d → ℕ) i : ℕ)) φ := by
      rw [hsum]; simpa using contDiff_infty.mp hφ_cd 1
    exact (MeasureTheory.contDiff_euclidMultiIndexDeriv (Pi.single j 1) (n := 0) h1).continuous
  have hφ_α_cs : HasCompactSupport (MeasureTheory.euclidMultiIndexDeriv (Pi.single j 1) φ) :=
    MeasureTheory.hasCompactSupport_euclidMultiIndexDeriv (Pi.single j 1) hφ_cs
  have hbound_lhs_int : MeasureTheory.Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        |c| * (|x i₀| + 1) * |MeasureTheory.euclidMultiIndexDeriv (Pi.single j 1) φ x|)
      (MeasureTheory.volume.restrict U) := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
        |c| * (|x i₀| + 1) * |MeasureTheory.euclidMultiIndexDeriv (Pi.single j 1) φ x|) :=
      (continuous_const.mul
        ((continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) i₀).continuous).add
          continuous_const)).mul (continuous_abs.comp hφ_α_cont)
    have hcs : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin d) ↦
        |c| * (|x i₀| + 1) * |MeasureTheory.euclidMultiIndexDeriv (Pi.single j 1) φ x|) :=
      (hφ_α_cs.norm).mul_left
    exact (hcont.integrable_of_hasCompactSupport hcs).integrableOn
  have hlhs_tendsto : Filter.Tendsto
      (fun n ↦ ∫ x in U, f n x * MeasureTheory.euclidMultiIndexDeriv (Pi.single j 1) φ x)
      Filter.atTop
      (nhds (∫ x in U,
        absFirstCoord hd c x * MeasureTheory.euclidMultiIndexDeriv (Pi.single j 1) φ x)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun x ↦ |c| * (|x i₀| + 1) * |MeasureTheory.euclidMultiIndexDeriv (Pi.single j 1) φ x|)
      (fun n ↦ ((hf_cd n).continuous.mul hφ_α_cont).aestronglyMeasurable)
      hbound_lhs_int
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      dsimp [f]
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
      refine (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
      have hε1 : (ε n) ^ 2 ≤ 1 := by nlinarith [hε_pos n, hε_le n]
      nlinarith [sq_abs (x i₀), abs_nonneg (x i₀)]
    · refine Filter.Tendsto.mul_const _ ?_
      have hsq : Filter.Tendsto (fun n ↦ (x i₀) ^ 2 + (ε n) ^ 2) Filter.atTop
          (nhds ((x i₀) ^ 2 + 0 ^ 2)) :=
        tendsto_const_nhds.add (hε_tendsto.pow 2)
      have hrt : Filter.Tendsto (fun n ↦ Real.sqrt ((x i₀) ^ 2 + (ε n) ^ 2)) Filter.atTop
          (nhds |x i₀|) := by
        simpa [Real.sqrt_sq_eq_abs] using hsq.sqrt
      simpa [f, absFirstCoord_def, i₀] using hrt.const_mul c
  have hbound_rhs_int : MeasureTheory.Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ |c| * |φ x|)
      (MeasureTheory.volume.restrict U) := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ |c| * |φ x|) :=
      continuous_const.mul (continuous_abs.comp hφ_cd.continuous)
    exact (hcont.integrable_of_hasCompactSupport hφ_cs.norm.mul_left).integrableOn
  have hrhs_tendsto : Filter.Tendsto
      (fun n ↦ ∫ x in U, MeasureTheory.euclidCoordDeriv j (f n) x * φ x)
      Filter.atTop
      (nhds (∫ x in U, absFirstCoordWeakDeriv hd c j x * φ x)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun x ↦ |c| * |φ x|)
      (fun n ↦ ((MeasureTheory.contDiff_euclidCoordDeriv j (n := 0)
        (by simpa using hf_cd n)).continuous.mul hφ_cd.continuous).aestronglyMeasurable)
      hbound_rhs_int
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      ((MeasureTheory.ae_restrict_of_ae (ae_coord_ne_zero i₀)).mono fun x hx ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, hf_deriv]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      by_cases hj : j = i₀
      · simp only [hj, ↓reduceIte, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hpos : 0 < Real.sqrt ((x i₀) ^ 2 + (ε n) ^ 2) := Real.sqrt_pos.mpr (by positivity)
        have hle : |x i₀| ≤ Real.sqrt ((x i₀) ^ 2 + (ε n) ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (ε n)])
        have hdiv : |x i₀| / Real.sqrt ((x i₀) ^ 2 + (ε n) ^ 2) ≤ 1 :=
          (div_le_one hpos).mpr hle
        nlinarith [abs_nonneg c]
      · simp [hj]
    · refine Filter.Tendsto.mul_const _ ?_
      simp only [hf_deriv, absFirstCoordWeakDeriv]
      by_cases hj : j = i₀
      · simp only [hj, ↓reduceIte]
        have hsq : Filter.Tendsto (fun n ↦ (x i₀) ^ 2 + (ε n) ^ 2) Filter.atTop
            (nhds ((x i₀) ^ 2 + 0 ^ 2)) :=
          tendsto_const_nhds.add (hε_tendsto.pow 2)
        have hrt : Filter.Tendsto (fun n ↦ Real.sqrt ((x i₀) ^ 2 + (ε n) ^ 2)) Filter.atTop
            (nhds |x i₀|) := by
          simpa [Real.sqrt_sq_eq_abs] using hsq.sqrt
        have hdiv : Filter.Tendsto
            (fun n ↦ c * (x i₀ / Real.sqrt ((x i₀) ^ 2 + (ε n) ^ 2)))
            Filter.atTop (nhds (c * (x i₀ / |x i₀|))) :=
          (tendsto_const_nhds.div hrt (abs_ne_zero.mpr hx)).const_mul c
        have hlim : c * (x i₀ / |x i₀|) = if 0 < x ⟨0, hd⟩ then c else -c := by
          by_cases hpos : 0 < x i₀
          · simp [i₀, hpos, abs_of_pos hpos, div_self hpos.ne']
          · have hneg : x i₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hx
            have hdiv_neg : x i₀ / |x i₀| = -1 := by
              rw [abs_of_neg hneg, div_neg, div_self hneg.ne]
            simp [i₀, hpos, hdiv_neg]
        simpa [hlim, i₀] using hdiv
      · simp [hj, i₀]
  have hrhs_scaled := hrhs_tendsto.const_mul
    ((-1 : ℝ) ^ (∑ i : Fin d, (Pi.single j 1 : Fin d → ℕ) i))
  exact tendsto_nhds_unique hlhs_tendsto (hrhs_scaled.congr fun n ↦ (hwd_n n).symm)

/-- For `0 ≤ c ≤ B`, `absFirstCoord hd c` belongs to the genuine distributional weak-derivative
Sobolev ball `MeasureTheory.MemSobolevBall 1 B (unitSymmCube d)`. -/
theorem memSobolevBall_absFirstCoord {d : ℕ} (hd : 0 < d) {c B : ℝ}
    (hc : 0 ≤ c) (hcB : c ≤ B) :
    MeasureTheory.MemSobolevBall 1 B (unitSymmCube d) (absFirstCoord hd c) := by
  have hB : 0 ≤ B := hc.trans hcB
  have hval : ∀ x ∈ unitSymmCube d, |absFirstCoord hd c x| ≤ B := fun x hx ↦ by
    rw [mem_unitSymmCube_iff] at hx
    rw [absFirstCoord_def, abs_mul, abs_of_nonneg hc, abs_abs]
    have hx0 : |x ⟨0, hd⟩| ≤ 1 := abs_le.mpr (hx ⟨0, hd⟩)
    nlinarith
  refine ⟨hB, (lipschitzWith_absFirstCoord hd hc).continuous.aestronglyMeasurable,
    MeasureTheory.ae_restrict_of_forall_mem (measurableSet_unitSymmCube d) hval, fun α hα ↦ ?_⟩
  rcases multiIndex_le_one_cases hα with rfl | ⟨j, rfl⟩
  · refine ⟨absFirstCoord hd c,
      MeasureTheory.hasMultiIndexWeakDerivOn_zero
        ((lipschitzWith_absFirstCoord hd hc).continuous.locallyIntegrable.locallyIntegrableOn _),
      MeasureTheory.ae_restrict_of_forall_mem measurableSet_interior fun x hx ↦
        hval x (interior_subset hx)⟩
  · refine ⟨absFirstCoordWeakDeriv hd c j,
      hasMultiIndexWeakDerivOn_absFirstCoord_single hd c (interior (unitSymmCube d)) j,
      Filter.Eventually.of_forall fun x ↦ ?_⟩
    exact (abs_absFirstCoordWeakDeriv_le hd c j x).trans (by rwa [abs_of_nonneg hc])

private lemma scale_basis_mem_unitSymmCube {d : ℕ} (i : Fin d) {t : ℝ} (ht : |t| ≤ 1) :
    t • (EuclideanSpace.single i (1 : ℝ)) ∈ unitSymmCube d := by
  rw [mem_unitSymmCube_iff]
  intro j; rw [abs_le] at ht
  simp only [PiLp.smul_apply, euclid_single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs
  · exact ⟨ht.1, ht.2⟩
  · exact ⟨by norm_num, by norm_num⟩

/-- No `C^1` function `φ : EuclideanSpace ℝ (Fin d) → ℝ` can approximate the first partial
derivative of `absFirstCoord hd c` within `ε < c` on `{x ∈ [-1, 1]^d | x_0 ≠ 0}`. -/
theorem not_exists_contDiff_coordPartialDeriv_approx_absFirstCoord {d : ℕ} (hd : 0 < d)
    {c ε : ℝ} (hε : ε < c) :
    ¬ ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ 1 φ ∧
        ∀ x ∈ unitSymmCube d, x ⟨0, hd⟩ ≠ 0 →
          |coordPartialDeriv ⟨0, hd⟩ φ x -
            coordPartialDeriv ⟨0, hd⟩ (absFirstCoord hd c) x| ≤ ε := by
  rintro ⟨φ, hφ, happrox⟩
  let i₀ : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  have hcont : Continuous (coordPartialDeriv i₀ φ) := by
    have heq : coordPartialDeriv i₀ φ = fun x ↦ (fderiv ℝ φ x) e₀ :=
      funext fun x ↦ coordPartialDeriv_def i₀ φ x
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ e₀).continuous.comp (hφ.continuous_fderiv one_ne_zero)
  let η : ℝ := (c - ε) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt η hη
  let t : ℝ := min (1 / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ_pos)
  have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have ht_lt_δ : t < δ := (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have he₀_norm : ‖e₀‖ = 1 := norm_euclid_single_one i₀
  let x_pos : EuclideanSpace ℝ (Fin d) := t • e₀
  let x_neg : EuclideanSpace ℝ (Fin d) := (-t) • e₀
  have hx_pos_mem : x_pos ∈ unitSymmCube d :=
    scale_basis_mem_unitSymmCube i₀ (by rwa [abs_of_pos ht_pos])
  have hx_neg_mem : x_neg ∈ unitSymmCube d :=
    scale_basis_mem_unitSymmCube i₀ (by rwa [abs_neg, abs_of_pos ht_pos])
  have hx_pos_coord : x_pos i₀ = t := by simp [x_pos, e₀]
  have hx_neg_coord : x_neg i₀ = -t := by simp [x_neg, e₀]
  have hpos_approx : |coordPartialDeriv i₀ φ x_pos - c| ≤ ε := by
    have h1 := happrox x_pos hx_pos_mem (by rw [hx_pos_coord]; exact ht_pos.ne')
    rwa [coordPartialDeriv_absFirstCoord_of_pos hd c (by rw [hx_pos_coord]; exact ht_pos)] at h1
  have hneg_approx : |coordPartialDeriv i₀ φ x_neg - (-c)| ≤ ε := by
    have h1 := happrox x_neg hx_neg_mem (by rw [hx_neg_coord]; exact neg_ne_zero.mpr ht_pos.ne')
    rwa [coordPartialDeriv_absFirstCoord_of_neg hd c
      (by rw [hx_neg_coord]; exact neg_lt_zero.mpr ht_pos)] at h1
  have hdist_pos : dist x_pos 0 < δ := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, he₀_norm, mul_one]
    exact ht_lt_δ
  have hdist_neg : dist x_neg 0 < δ := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos, he₀_norm, mul_one]
    exact ht_lt_δ
  have hcont_pos : |coordPartialDeriv i₀ φ x_pos - coordPartialDeriv i₀ φ 0| < η := by
    simpa [Real.dist_eq] using hδ hdist_pos
  have hcont_neg : |coordPartialDeriv i₀ φ x_neg - coordPartialDeriv i₀ φ 0| < η := by
    simpa [Real.dist_eq] using hδ hdist_neg
  rw [abs_le] at hpos_approx hneg_approx; rw [abs_lt] at hcont_pos hcont_neg
  dsimp [η] at hcont_pos hcont_neg; linarith

/-- Corollary for RePU neural networks: no RePU network `annScalarRealize c₀ repu2 θ` can
approximate the first partial derivative of `absFirstCoord hd c` within `ε < c` on
`{x ∈ [-1, 1]^d | x_0 ≠ 0}`. -/
theorem not_exists_repu_annChain_coordPartialDeriv_approx_absFirstCoord {d : ℕ} (hd : 0 < d)
    {c ε : ℝ} (hε : ε < c) :
    ¬ ∃ (c₀ : ANNChain d 1) (θ : Fin c₀.paramCount → ℝ),
      ∀ x ∈ unitSymmCube d, x ⟨0, hd⟩ ≠ 0 →
        |coordPartialDeriv ⟨0, hd⟩ (annScalarRealize c₀ repu2 θ) x -
          coordPartialDeriv ⟨0, hd⟩ (absFirstCoord hd c) x| ≤ ε := by
  rintro ⟨c₀, θ, happrox⟩
  exact not_exists_contDiff_coordPartialDeriv_approx_absFirstCoord hd hε
    ⟨annScalarRealize c₀ repu2 θ, contDiff_annScalarRealize_repu2 c₀ θ, happrox⟩

private lemma ball_shift_basis_props {d : ℕ} (i₀ : Fin d) {r δ s : ℝ}
    (hr_pos : 0 < r) (hr_le : r ≤ 1 / 2) (hr_lt_δ : r < δ) (hs : |s| = r / 2)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.ball (s • EuclideanSpace.single i₀ (1 : ℝ)) (r / 2)) :
    x ∈ unitSymmCube d ∧ |x i₀ - s| < r / 2 ∧ dist x 0 < δ := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hnorm_x : ‖x‖ < r := by
    calc ‖x‖ = ‖(x - s • e₀) + s • e₀‖ := by abel_nf
      _ ≤ ‖x - s • e₀‖ + ‖s • e₀‖ := norm_add_le _ _
      _ < r / 2 + r / 2 := by
          rw [norm_smul, Real.norm_eq_abs, hs, norm_euclid_single_one, mul_one]; linarith
      _ = r := add_halves r
  have hmem : x ∈ unitSymmCube d := by
    rw [mem_unitSymmCube_iff]
    exact fun j ↦ abs_le.mp (by linarith [abs_coord_le_norm x j])
  have hcoord : |x i₀ - s| < r / 2 := by
    have hj := abs_coord_le_norm (x - s • e₀) i₀
    have hsimp : (x - s • e₀) i₀ = x i₀ - s := by simp [e₀]
    rw [hsimp] at hj; exact hj.trans_lt hx
  refine ⟨hmem, hcoord, ?_⟩
  rw [dist_zero_right]; exact hnorm_x.trans hr_lt_δ

/-- Measure-theoretic Sobolev counterexample: for `0 < c` and `ε < c`, no `C^1` function
`φ : EuclideanSpace ℝ (Fin d) → ℝ` satisfies
`w1InftyENormOn (unitSymmCube d) (φ - absFirstCoord hd c) ≤ ENNReal.ofReal ε`. -/
theorem not_exists_contDiff_w1InftyENormOn_approx_absFirstCoord {d : ℕ} (hd : 0 < d)
    {c ε : ℝ} (hc : 0 < c) (hε : ε < c) :
    ¬ ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ 1 φ ∧
        w1InftyENormOn (unitSymmCube d) (φ - absFirstCoord hd c) ≤ ENNReal.ofReal ε := by
  rintro ⟨φ, hφ, hw1⟩
  let ε' : ℝ := max ε 0
  have hε'_nonneg : 0 ≤ ε' := le_max_right ε 0
  have hε'_lt : ε' < c := max_lt hε hc
  let i₀ : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  have hD_le : MeasureTheory.eLpNormEssSup (coordPartialDeriv i₀ (φ - absFirstCoord hd c))
      (MeasureTheory.volume.restrict (unitSymmCube d)) ≤ ENNReal.ofReal ε' := by
    refine (Finset.le_sup (f := fun i : Fin d ↦
      MeasureTheory.eLpNormEssSup (coordPartialDeriv i (φ - absFirstCoord hd c))
        (MeasureTheory.volume.restrict (unitSymmCube d))) (Finset.mem_univ i₀)).trans ?_
    rw [w1InftyENormOn_def] at hw1
    exact (le_max_right _ _).trans (hw1.trans (ENNReal.ofReal_le_ofReal (le_max_left ε 0)))
  have hae' : ∀ᵐ x ∂MeasureTheory.volume, x ∈ unitSymmCube d →
      ‖coordPartialDeriv i₀ (φ - absFirstCoord hd c) x‖ₑ ≤ ENNReal.ofReal ε' :=
    MeasureTheory.ae_imp_of_ae_restrict
      ((ENNReal.ae_le_essSup _).mono fun x hx ↦ hx.trans hD_le)
  have hcont : Continuous (coordPartialDeriv i₀ φ) := by
    have heq : coordPartialDeriv i₀ φ = fun x ↦ (fderiv ℝ φ x) e₀ :=
      funext fun x ↦ coordPartialDeriv_def i₀ φ x
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ e₀).continuous.comp (hφ.continuous_fderiv one_ne_zero)
  let η : ℝ := (c - ε') / 2
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt η hη
  let r : ℝ := min (1 / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hδ_pos)
  have hr_le : r ≤ 1 / 2 := min_le_left _ _
  have hr_lt_δ : r < δ := (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  let U_pos : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball ((r / 2) • e₀) (r / 2)
  let U_neg : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball ((-(r / 2)) • e₀) (r / 2)
  obtain ⟨x_pos, hx_pos_ae, hx_pos_U⟩ :
      ∃ x, (x ∈ unitSymmCube d →
        ‖coordPartialDeriv i₀ (φ - absFirstCoord hd c) x‖ₑ ≤ ENNReal.ofReal ε') ∧ x ∈ U_pos :=
    (hae'.and_frequently (MeasureTheory.frequently_ae_mem_iff.mpr
      (Metric.isOpen_ball.measure_pos MeasureTheory.volume
        (Metric.nonempty_ball.mpr (half_pos hr_pos))).ne')).exists
  obtain ⟨x_neg, hx_neg_ae, hx_neg_U⟩ :
      ∃ x, (x ∈ unitSymmCube d →
        ‖coordPartialDeriv i₀ (φ - absFirstCoord hd c) x‖ₑ ≤ ENNReal.ofReal ε') ∧ x ∈ U_neg :=
    (hae'.and_frequently (MeasureTheory.frequently_ae_mem_iff.mpr
      (Metric.isOpen_ball.measure_pos MeasureTheory.volume
        (Metric.nonempty_ball.mpr (half_pos hr_pos))).ne')).exists
  obtain ⟨hx_pos_mem, hcoord_pos, hx_pos_dist⟩ :=
    ball_shift_basis_props i₀ hr_pos hr_le hr_lt_δ (abs_of_pos (half_pos hr_pos)) hx_pos_U
  obtain ⟨hx_neg_mem, hcoord_neg, hx_neg_dist⟩ :=
    ball_shift_basis_props i₀ hr_pos hr_le hr_lt_δ
      (by rw [abs_neg, abs_of_pos (half_pos hr_pos)]) hx_neg_U
  have hx_pos_coord : 0 < x_pos i₀ := by linarith [(abs_lt.mp hcoord_pos).1]
  have hx_neg_coord : x_neg i₀ < 0 := by linarith [(abs_lt.mp hcoord_neg).2]
  have hbound_pos := hx_pos_ae hx_pos_mem
  have hbound_neg := hx_neg_ae hx_neg_mem
  have hreal_pos : |coordPartialDeriv i₀ φ x_pos - c| ≤ ε' := by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hε'_nonneg,
      coordPartialDeriv_sub i₀ (hφ.differentiable one_ne_zero x_pos)
        (hasFDerivAt_absFirstCoord_of_pos hd c hx_pos_coord).differentiableAt,
      coordPartialDeriv_absFirstCoord_of_pos hd c hx_pos_coord] at hbound_pos
    exact hbound_pos
  have hreal_neg : |coordPartialDeriv i₀ φ x_neg - (-c)| ≤ ε' := by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hε'_nonneg,
      coordPartialDeriv_sub i₀ (hφ.differentiable one_ne_zero x_neg)
        (hasFDerivAt_absFirstCoord_of_neg hd c hx_neg_coord).differentiableAt,
      coordPartialDeriv_absFirstCoord_of_neg hd c hx_neg_coord] at hbound_neg
    exact hbound_neg
  have hcont_pos : |coordPartialDeriv i₀ φ x_pos - coordPartialDeriv i₀ φ 0| < η := by
    simpa [Real.dist_eq] using hδ hx_pos_dist
  have hcont_neg : |coordPartialDeriv i₀ φ x_neg - coordPartialDeriv i₀ φ 0| < η := by
    simpa [Real.dist_eq] using hδ hx_neg_dist
  rw [abs_le] at hreal_pos hreal_neg; rw [abs_lt] at hcont_pos hcont_neg
  dsimp [η] at hcont_pos hcont_neg; linarith

/-- Corollary for RePU neural networks: for `0 < c` and `ε < c`, no RePU network
`annScalarRealize c₀ repu2 θ` satisfies
`w1InftyENormOn (unitSymmCube d) (annScalarRealize c₀ repu2 θ - absFirstCoord hd c) ≤
ENNReal.ofReal ε`. -/
theorem not_exists_repu_annChain_w1InftyENormOn_approx_absFirstCoord {d : ℕ} (hd : 0 < d)
    {c ε : ℝ} (hc : 0 < c) (hε : ε < c) :
    ¬ ∃ (c₀ : ANNChain d 1) (θ : Fin c₀.paramCount → ℝ),
      w1InftyENormOn (unitSymmCube d)
        (annScalarRealize c₀ repu2 θ - absFirstCoord hd c) ≤ ENNReal.ofReal ε := by
  rintro ⟨c₀, θ, hw1⟩
  exact not_exists_contDiff_w1InftyENormOn_approx_absFirstCoord hd hc hε
    ⟨annScalarRealize c₀ repu2 θ, contDiff_annScalarRealize_repu2 c₀ θ, hw1⟩

/-- Genuine distributional `W^{1,∞}` Sobolev counterexample: for `0 < c` and `ε < c`, no `C^1`
function `φ : EuclideanSpace ℝ (Fin d) → ℝ` satisfies
`MeasureTheory.MemSobolevBall 1 ε (unitSymmCube d) (φ - absFirstCoord hd c)`. -/
theorem not_exists_contDiff_memSobolevBall_approx_absFirstCoord {d : ℕ} (hd : 0 < d)
    {c ε : ℝ} (hc : 0 < c) (hε : ε < c) :
    ¬ ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ 1 φ ∧
        MeasureTheory.MemSobolevBall 1 ε (unitSymmCube d) (φ - absFirstCoord hd c) := by
  rintro ⟨φ, hφ, hmem⟩
  let i₀ : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  let α : Fin d → ℕ := Pi.single i₀ 1
  have hα_sum : ∑ i : Fin d, α i = 1 := by simp [α]
  obtain ⟨w, hwd_w, hwb⟩ := hmem.2.2.2 α (by rw [hα_sum])
  have hwd_φ : MeasureTheory.HasMultiIndexWeakDerivOn (interior (unitSymmCube d)) α φ
      (MeasureTheory.euclidMultiIndexDeriv α φ) :=
    MeasureTheory.hasMultiIndexWeakDerivOn_of_contDiff _ α (by rw [hα_sum]; exact hφ)
  have hwd_abs : MeasureTheory.HasMultiIndexWeakDerivOn (interior (unitSymmCube d)) α
      (absFirstCoord hd c) (absFirstCoordWeakDeriv hd c i₀) :=
    hasMultiIndexWeakDerivOn_absFirstCoord_single hd c (interior (unitSymmCube d)) i₀
  have hae_eq : w =ᵐ[MeasureTheory.volume.restrict (interior (unitSymmCube d))]
      (MeasureTheory.euclidMultiIndexDeriv α φ - absFirstCoordWeakDeriv hd c i₀) :=
    hwd_w.ae_eq isOpen_interior (hwd_φ.sub hwd_abs)
  have hae' : ∀ᵐ x ∂MeasureTheory.volume, x ∈ interior (unitSymmCube d) →
      |coordPartialDeriv i₀ φ x - absFirstCoordWeakDeriv hd c i₀ x| ≤ ε := by
    refine MeasureTheory.ae_imp_of_ae_restrict ?_
    filter_upwards [hae_eq, hwb] with x hxeq hxb
    rw [hxeq] at hxb
    simpa [α, euclidMultiIndexDeriv_single_one, coordPartialDeriv_eq_euclidCoordDeriv] using hxb
  have hcont : Continuous (coordPartialDeriv i₀ φ) := by
    have heq : coordPartialDeriv i₀ φ = fun x ↦ (fderiv ℝ φ x) e₀ :=
      funext fun x ↦ coordPartialDeriv_def i₀ φ x
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ e₀).continuous.comp (hφ.continuous_fderiv one_ne_zero)
  let η : ℝ := (c - max ε 0) / 2
  have hη : 0 < η := by dsimp [η]; linarith [max_lt hε hc]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt η hη
  let r : ℝ := min (1 / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hδ_pos)
  have hr_le : r ≤ 1 / 2 := min_le_left _ _
  have hr_lt_δ : r < δ := (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  let U_pos : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball ((r / 2) • e₀) (r / 2)
  let U_neg : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball ((-(r / 2)) • e₀) (r / 2)
  have hU_pos_sub : U_pos ⊆ interior (unitSymmCube d) :=
    interior_maximal
      (fun x hx ↦ (ball_shift_basis_props i₀ hr_pos hr_le hr_lt_δ
        (abs_of_pos (half_pos hr_pos)) hx).1)
      Metric.isOpen_ball
  have hU_neg_sub : U_neg ⊆ interior (unitSymmCube d) :=
    interior_maximal
      (fun x hx ↦ (ball_shift_basis_props i₀ hr_pos hr_le hr_lt_δ
        (by rw [abs_neg, abs_of_pos (half_pos hr_pos)]) hx).1)
      Metric.isOpen_ball
  obtain ⟨x_pos, hx_pos_ae, hx_pos_U⟩ :
      ∃ x, (x ∈ interior (unitSymmCube d) →
        |coordPartialDeriv i₀ φ x - absFirstCoordWeakDeriv hd c i₀ x| ≤ ε) ∧ x ∈ U_pos :=
    (hae'.and_frequently (MeasureTheory.frequently_ae_mem_iff.mpr
      (Metric.isOpen_ball.measure_pos MeasureTheory.volume
        (Metric.nonempty_ball.mpr (half_pos hr_pos))).ne')).exists
  obtain ⟨x_neg, hx_neg_ae, hx_neg_U⟩ :
      ∃ x, (x ∈ interior (unitSymmCube d) →
        |coordPartialDeriv i₀ φ x - absFirstCoordWeakDeriv hd c i₀ x| ≤ ε) ∧ x ∈ U_neg :=
    (hae'.and_frequently (MeasureTheory.frequently_ae_mem_iff.mpr
      (Metric.isOpen_ball.measure_pos MeasureTheory.volume
        (Metric.nonempty_ball.mpr (half_pos hr_pos))).ne')).exists
  obtain ⟨_, hcoord_pos, hx_pos_dist⟩ :=
    ball_shift_basis_props i₀ hr_pos hr_le hr_lt_δ (abs_of_pos (half_pos hr_pos)) hx_pos_U
  obtain ⟨_, hcoord_neg, hx_neg_dist⟩ :=
    ball_shift_basis_props i₀ hr_pos hr_le hr_lt_δ
      (by rw [abs_neg, abs_of_pos (half_pos hr_pos)]) hx_neg_U
  have hx_pos_coord : 0 < x_pos i₀ := by linarith [(abs_lt.mp hcoord_pos).1]
  have hx_neg_coord : x_neg i₀ < 0 := by linarith [(abs_lt.mp hcoord_neg).2]
  have hreal_pos : |coordPartialDeriv i₀ φ x_pos - c| ≤ ε := by
    have h1 := hx_pos_ae (hU_pos_sub hx_pos_U)
    simpa [absFirstCoordWeakDeriv, i₀, hx_pos_coord] using h1
  have hreal_neg : |coordPartialDeriv i₀ φ x_neg - (-c)| ≤ ε := by
    have h1 := hx_neg_ae (hU_neg_sub hx_neg_U)
    simpa [absFirstCoordWeakDeriv, i₀, not_lt.mpr hx_neg_coord.le] using h1
  have hcont_pos : |coordPartialDeriv i₀ φ x_pos - coordPartialDeriv i₀ φ 0| < η := by
    simpa [Real.dist_eq] using hδ hx_pos_dist
  have hcont_neg : |coordPartialDeriv i₀ φ x_neg - coordPartialDeriv i₀ φ 0| < η := by
    simpa [Real.dist_eq] using hδ hx_neg_dist
  rw [abs_le] at hreal_pos hreal_neg; rw [abs_lt] at hcont_pos hcont_neg
  dsimp [η] at hcont_pos hcont_neg; linarith [le_max_left ε 0]

/-- Corollary for RePU neural networks: for `0 < c` and `ε < c`, no RePU network
`annScalarRealize c₀ repu2 θ` satisfies
`MeasureTheory.MemSobolevBall 1 ε (unitSymmCube d)
  (annScalarRealize c₀ repu2 θ - absFirstCoord hd c)`. -/
theorem not_exists_repu_annChain_memSobolevBall_approx_absFirstCoord {d : ℕ} (hd : 0 < d)
    {c ε : ℝ} (hc : 0 < c) (hε : ε < c) :
    ¬ ∃ (c₀ : ANNChain d 1) (θ : Fin c₀.paramCount → ℝ),
      MeasureTheory.MemSobolevBall 1 ε (unitSymmCube d)
        (annScalarRealize c₀ repu2 θ - absFirstCoord hd c) := by
  rintro ⟨c₀, θ, hmem⟩
  exact not_exists_contDiff_memSobolevBall_approx_absFirstCoord hd hc hε
    ⟨annScalarRealize c₀ repu2 θ, contDiff_annScalarRealize_repu2 c₀ θ, hmem⟩

/-- **Repaired Universal `W^{1,∞}(Ω)` Approximation for Bounded-Weight RePU Networks
(Open-Neighborhood `C^1` Version, Lemma 1, ``)**:
for any open neighborhood `U ⊇ unitSymmCube d`, any `g : EuclideanSpace ℝ (Fin d) → ℝ` with
`ContDiffOn ℝ 1 g U`, and any `0 < ε`, there exist a network architecture `c₀ : ANNChain d 1` and
a bounded parameter vector `θ ∈ boundedParamSet c₀.paramCount` (`θ ∈ [-1, 1]^m`) such that
`φ_θ = annScalarRealize c₀ repu2 θ` approximates `g` within `ε` uniformly in value, Fréchet
derivative, coordinate partial derivatives, `w1InftyENormOn (unitSymmCube d)`, and the
distributional Sobolev ball `MeasureTheory.MemSobolevBall 1 ε (unitSymmCube d)`. -/
theorem exists_bounded_repu_annChain_w1Infty_approx_of_contDiffOn {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hKU : unitSymmCube d ⊆ U)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiffOn ℝ 1 g U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c₀ : ANNChain d 1) (θ : Fin c₀.paramCount → ℝ),
      θ ∈ boundedParamSet c₀.paramCount ∧
        (∀ x ∈ unitSymmCube d, |annScalarRealize c₀ repu2 θ x - g x| ≤ ε) ∧
        (∀ x ∈ unitSymmCube d,
          ‖fderiv ℝ (annScalarRealize c₀ repu2 θ) x - fderiv ℝ g x‖ ≤ ε) ∧
        (∀ i : Fin d, ∀ x ∈ unitSymmCube d,
          |coordPartialDeriv i (annScalarRealize c₀ repu2 θ) x - coordPartialDeriv i g x| ≤ ε) ∧
        w1InftyENormOn (unitSymmCube d) (annScalarRealize c₀ repu2 θ - g) ≤ ENNReal.ofReal ε ∧
        MeasureTheory.MemSobolevBall 1 ε (unitSymmCube d)
          (annScalarRealize c₀ repu2 θ - g) := by
  obtain ⟨p, hp⟩ := exists_mvPolynomial_iteratedFDeriv_sub_lt_of_contDiffOn
    (k := 1) hU (isCompact_unitSymmCube d) hKU hg hε
  obtain ⟨c₀, θ, hθ_bdd, hθ_eq⟩ := exists_bounded_repu_annChain_eq_mvPolynomial p
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp p - g y) =
      annScalarRealize c₀ repu2 θ - g := funext fun y ↦ congrArg (· - g y) (hθ_eq y).symm
  have hval : ∀ x ∈ unitSymmCube d, |annScalarRealize c₀ repu2 θ x - g x| ≤ ε := by
    intro x hx; have h0 := hp 0 (Nat.zero_le 1) x hx
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, ← hθ_eq x] at h0; exact h0.le
  have hfderiv_sub : ∀ x ∈ unitSymmCube d,
      ‖fderiv ℝ (annScalarRealize c₀ repu2 θ - g) x‖ ≤ ε := by
    intro x hx; have h1 := hp 1 le_rfl x hx
    rw [hfun, norm_iteratedFDeriv_one] at h1; exact h1.le
  have hg_diff : ∀ x ∈ unitSymmCube d, DifferentiableAt ℝ g x := fun x hx ↦
    (hg.contDiffAt (hU.mem_nhds (hKU hx))).differentiableAt one_ne_zero
  have hfderiv : ∀ x ∈ unitSymmCube d,
      ‖fderiv ℝ (annScalarRealize c₀ repu2 θ) x - fderiv ℝ g x‖ ≤ ε := by
    intro x hx
    rw [← fderiv_sub (differentiable_annScalarRealize_repu2 c₀ θ x) (hg_diff x hx)]
    exact hfderiv_sub x hx
  have hcoord_sub : ∀ i : Fin d, ∀ x ∈ unitSymmCube d,
      |coordPartialDeriv i (annScalarRealize c₀ repu2 θ - g) x| ≤ ε := fun i x hx ↦
    (abs_coordPartialDeriv_le_norm_fderiv i _ x).trans (hfderiv_sub x hx)
  have hcoord : ∀ i : Fin d, ∀ x ∈ unitSymmCube d,
      |coordPartialDeriv i (annScalarRealize c₀ repu2 θ) x - coordPartialDeriv i g x| ≤ ε := by
    intro i x hx
    rw [← coordPartialDeriv_sub i (differentiable_annScalarRealize_repu2 c₀ θ x) (hg_diff x hx)]
    exact hcoord_sub i x hx
  have hsob : MeasureTheory.MemSobolevBall 1 ε (unitSymmCube d)
      (annScalarRealize c₀ repu2 θ - g) :=
    memSobolevBall_one_of_contDiffOn hKU (measurableSet_unitSymmCube d)
      ((contDiff_annScalarRealize_repu2 c₀ θ).contDiffOn.sub hg) hε.le hval hcoord_sub
  exact ⟨c₀, θ, hθ_bdd, hval, hfderiv, hcoord,
    w1InftyENormOn_le_of_forall_le (measurableSet_unitSymmCube d) hval hcoord_sub, hsob⟩

/-- **Repaired Universal `W^{1,∞}(Ω)` Approximation for Bounded-Weight RePU Networks
(Global `C^1` Version, Lemma 1, ``)**:
for any `g : EuclideanSpace ℝ (Fin d) → ℝ` with `ContDiff ℝ 1 g` and any `0 < ε`, there exist a
network architecture `c₀ : ANNChain d 1` and a bounded parameter vector
`θ ∈ boundedParamSet c₀.paramCount` (`θ ∈ [-1, 1]^m`) such that
`φ_θ = annScalarRealize c₀ repu2 θ` approximates `g` within `ε` on `Ω = [-1, 1]^d` in value,
Fréchet derivative, coordinate partial derivatives, `w1InftyENormOn (unitSymmCube d)`, and the
distributional Sobolev ball `MeasureTheory.MemSobolevBall 1 ε (unitSymmCube d)`. -/
theorem exists_bounded_repu_annChain_w1Infty_approx {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 1 g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c₀ : ANNChain d 1) (θ : Fin c₀.paramCount → ℝ),
      θ ∈ boundedParamSet c₀.paramCount ∧
        (∀ x ∈ unitSymmCube d, |annScalarRealize c₀ repu2 θ x - g x| ≤ ε) ∧
        (∀ x ∈ unitSymmCube d,
          ‖fderiv ℝ (annScalarRealize c₀ repu2 θ) x - fderiv ℝ g x‖ ≤ ε) ∧
        (∀ i : Fin d, ∀ x ∈ unitSymmCube d,
          |coordPartialDeriv i (annScalarRealize c₀ repu2 θ) x - coordPartialDeriv i g x| ≤ ε) ∧
        w1InftyENormOn (unitSymmCube d) (annScalarRealize c₀ repu2 θ - g) ≤ ENNReal.ofReal ε ∧
        MeasureTheory.MemSobolevBall 1 ε (unitSymmCube d)
          (annScalarRealize c₀ repu2 θ - g) :=
  exists_bounded_repu_annChain_w1Infty_approx_of_contDiffOn
    isOpen_univ (Set.subset_univ _) hg.contDiffOn hε

end RePUApproximation

/-! ### 3. Sign-Definite Parameter Subsets and Density of Lyapunov-Nets in `𝒮` on `Ω_δ` -/

section LyapunovNetDensity

/-- The positive-branch bounded parameter subset `Θ_+^δ(c₀) ⊆ [-1, 1]^m` consisting of bounded
parameters `θ` whose base RePU network satisfies `φ_θ(0) < φ_θ(x)` for all `x ∈ Ω_δ`. On this
set, the absolute-value term `|φ_θ(x) - φ_θ(0)|` stays strictly on its positive branch on `Ω_δ`,
avoiding the kink `{φ_θ(x) = φ_θ(0)}`. -/
def positiveBranchParamSet {d : ℕ} (c₀ : ANNChain d 1) (δ : ℝ) :
    Set (Fin c₀.paramCount → ℝ) :=
  {θ ∈ boundedParamSet c₀.paramCount |
    ∀ x ∈ puncturedDomain (unitSymmCube d) δ,
      annScalarRealize c₀ repu2 θ 0 < annScalarRealize c₀ repu2 θ x}

lemma positiveBranchParamSet_def {d : ℕ} (c₀ : ANNChain d 1) (δ : ℝ) :
    positiveBranchParamSet c₀ δ =
      {θ ∈ boundedParamSet c₀.paramCount |
        ∀ x ∈ puncturedDomain (unitSymmCube d) δ,
          annScalarRealize c₀ repu2 θ 0 < annScalarRealize c₀ repu2 θ x} := by rfl

@[simp, grind =]
theorem mem_positiveBranchParamSet_iff {d : ℕ} {c₀ : ANNChain d 1} {δ : ℝ}
    {θ : Fin c₀.paramCount → ℝ} :
    θ ∈ positiveBranchParamSet c₀ δ ↔
      θ ∈ boundedParamSet c₀.paramCount ∧
        ∀ x ∈ puncturedDomain (unitSymmCube d) δ,
          annScalarRealize c₀ repu2 θ 0 < annScalarRealize c₀ repu2 θ x := by rfl

/-- The sign-definite bounded parameter subset `Θ_±^δ(c₀) ⊆ [-1, 1]^m` consisting of bounded
parameters `θ` for which `φ_θ(x) - φ_θ(0)` maintains a single strict sign throughout `Ω_δ`.
This is the sharp kink-free domain on which `DV_θ(·) · f(·)` is uniformly `M`-Lipschitz on `Ω_δ`
(see `Certification.lean`). -/
def signDefiniteParamSet {d : ℕ} (c₀ : ANNChain d 1) (δ : ℝ) :
    Set (Fin c₀.paramCount → ℝ) :=
  {θ ∈ boundedParamSet c₀.paramCount |
    (∀ x ∈ puncturedDomain (unitSymmCube d) δ,
      annScalarRealize c₀ repu2 θ 0 < annScalarRealize c₀ repu2 θ x) ∨
    (∀ x ∈ puncturedDomain (unitSymmCube d) δ,
      annScalarRealize c₀ repu2 θ x < annScalarRealize c₀ repu2 θ 0)}

lemma signDefiniteParamSet_def {d : ℕ} (c₀ : ANNChain d 1) (δ : ℝ) :
    signDefiniteParamSet c₀ δ =
      {θ ∈ boundedParamSet c₀.paramCount |
        (∀ x ∈ puncturedDomain (unitSymmCube d) δ,
          annScalarRealize c₀ repu2 θ 0 < annScalarRealize c₀ repu2 θ x) ∨
        (∀ x ∈ puncturedDomain (unitSymmCube d) δ,
          annScalarRealize c₀ repu2 θ x < annScalarRealize c₀ repu2 θ 0)} := by rfl

@[simp, grind =]
theorem mem_signDefiniteParamSet_iff {d : ℕ} {c₀ : ANNChain d 1} {δ : ℝ}
    {θ : Fin c₀.paramCount → ℝ} :
    θ ∈ signDefiniteParamSet c₀ δ ↔
      θ ∈ boundedParamSet c₀.paramCount ∧
        ((∀ x ∈ puncturedDomain (unitSymmCube d) δ,
            annScalarRealize c₀ repu2 θ 0 < annScalarRealize c₀ repu2 θ x) ∨
          (∀ x ∈ puncturedDomain (unitSymmCube d) δ,
            annScalarRealize c₀ repu2 θ x < annScalarRealize c₀ repu2 θ 0)) := by rfl

theorem positiveBranchParamSet_subset_signDefiniteParamSet {d : ℕ} (c₀ : ANNChain d 1) (δ : ℝ) :
    positiveBranchParamSet c₀ δ ⊆ signDefiniteParamSet c₀ δ :=
  fun _ h ↦ ⟨h.1, Or.inl h.2⟩

theorem signDefiniteParamSet_subset_boundedParamSet {d : ℕ} (c₀ : ANNChain d 1) (δ : ℝ) :
    signDefiniteParamSet c₀ δ ⊆ boundedParamSet c₀.paramCount :=
  fun _ h ↦ h.1

/-- The target function space `𝒮` of Lyapunov-like candidate functions on `Ω = [-1, 1]^d`
(Section III-C, Lemma 2, line 397): functions `h` admitting an open neighborhood `U ⊇ Ω` and a
`C^1` function `gbar` on `U` with `gbar 0 = 0`, `0 ≤ gbar x` on `Ω`, and
`h(x) = gbar(x) + α * ‖x‖` on `U`. -/
def lyapunovTargetSpace (d : ℕ) (α : ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {h | ∃ (gbar : EuclideanSpace ℝ (Fin d) → ℝ) (U : Set (EuclideanSpace ℝ (Fin d))),
    IsOpen U ∧ unitSymmCube d ⊆ U ∧ ContDiffOn ℝ 1 gbar U ∧
      gbar 0 = 0 ∧ (∀ x ∈ unitSymmCube d, 0 ≤ gbar x) ∧
      ∀ x ∈ U, h x = gbar x + α * ‖x‖}

lemma lyapunovTargetSpace_def (d : ℕ) (α : ℝ) :
    lyapunovTargetSpace d α =
      {h | ∃ (gbar : EuclideanSpace ℝ (Fin d) → ℝ) (U : Set (EuclideanSpace ℝ (Fin d))),
        IsOpen U ∧ unitSymmCube d ⊆ U ∧ ContDiffOn ℝ 1 gbar U ∧
          gbar 0 = 0 ∧ (∀ x ∈ unitSymmCube d, 0 ≤ gbar x) ∧
          ∀ x ∈ U, h x = gbar x + α * ‖x‖} := by rfl

@[simp, grind =]
theorem mem_lyapunovTargetSpace_iff {d : ℕ} {α : ℝ} {h : EuclideanSpace ℝ (Fin d) → ℝ} :
    h ∈ lyapunovTargetSpace d α ↔
      ∃ (gbar : EuclideanSpace ℝ (Fin d) → ℝ) (U : Set (EuclideanSpace ℝ (Fin d))),
        IsOpen U ∧ unitSymmCube d ⊆ U ∧ ContDiffOn ℝ 1 gbar U ∧
          gbar 0 = 0 ∧ (∀ x ∈ unitSymmCube d, 0 ≤ gbar x) ∧
          ∀ x ∈ U, h x = gbar x + α * ‖x‖ := by rfl

/-- Any globally `C^1` nonnegative function `gbar` vanishing at `0` defines an element
`x ↦ gbar x + α * ‖x‖` of `lyapunovTargetSpace d α`. -/
theorem mem_lyapunovTargetSpace_of_contDiff {d : ℕ} {α : ℝ}
    {gbar h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hgbar_cd : ContDiff ℝ 1 gbar) (hgbar_zero : gbar 0 = 0)
    (hgbar_nonneg : ∀ x ∈ unitSymmCube d, 0 ≤ gbar x)
    (hh : ∀ x, h x = gbar x + α * ‖x‖) :
    h ∈ lyapunovTargetSpace d α := by
  rw [mem_lyapunovTargetSpace_iff]
  exact ⟨gbar, Set.univ, isOpen_univ, Set.subset_univ _, hgbar_cd.contDiffOn,
    hgbar_zero, hgbar_nonneg, fun x _ ↦ hh x⟩

/-- Non-vacuity witness: `x ↦ α * ‖x‖` belongs to `lyapunovTargetSpace d α` (with `gbar = 0`). -/
theorem norm_mul_mem_lyapunovTargetSpace (d : ℕ) (α : ℝ) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ α * ‖x‖) ∈ lyapunovTargetSpace d α :=
  mem_lyapunovTargetSpace_of_contDiff contDiff_const rfl (fun _ _ ↦ le_rfl) fun x ↦ by simp

/-- Refined Lemma 2 construction also recording `HasHalfBoundedLastLayer (annChainOfParams c₀ θ)`,
used to combine approximating networks in parallel with bounded weights. -/
theorem exists_halfBounded_repu_lyapunovNet_w1Infty_approx_on_puncturedDomain {d : ℕ}
    {δ αbar α : ℝ} (hδ : 0 < δ) (hαbar : 0 < αbar) (hα : αbar < α)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : h ∈ lyapunovTargetSpace d α)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (c₀ : ANNChain d 1) (θ : Fin c₀.paramCount → ℝ),
      θ ∈ positiveBranchParamSet c₀ δ ∧
        HasHalfBoundedLastLayer (annChainOfParams c₀ θ) ∧
        IsPositiveDefiniteOn (unitSymmCube d) (annLyapunovNet c₀ repu2 αbar θ) ∧
        (∀ x ∈ puncturedDomain (unitSymmCube d) δ,
          |annLyapunovNet c₀ repu2 αbar θ x - h x| ≤ ε) ∧
        (∀ x ∈ puncturedDomain (unitSymmCube d) δ,
          ‖fderiv ℝ (annLyapunovNet c₀ repu2 αbar θ) x - fderiv ℝ h x‖ ≤ ε) ∧
        (∀ i : Fin d, ∀ x ∈ puncturedDomain (unitSymmCube d) δ,
          |coordPartialDeriv i (annLyapunovNet c₀ repu2 αbar θ) x -
            coordPartialDeriv i h x| ≤ ε) ∧
        w1InftyENormOn (puncturedDomain (unitSymmCube d) δ)
          (annLyapunovNet c₀ repu2 αbar θ - h) ≤ ENNReal.ofReal ε ∧
        MeasureTheory.MemSobolevBall 1 ε (puncturedDomain (unitSymmCube d) δ)
          (annLyapunovNet c₀ repu2 αbar θ - h) := by
  rw [mem_lyapunovTargetSpace_iff] at hh
  obtain ⟨gbar, U₀, hU₀_open, hcube_sub, hgbar_cd, hgbar_zero, hgbar_nonneg, hh_eq⟩ := hh
  let U₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 (δ / 3)
  let U₂ : Set (EuclideanSpace ℝ (Fin d)) := {x | 2 * δ / 3 < ‖x‖}
  let U : Set (EuclideanSpace ℝ (Fin d)) := U₀ ∩ (U₁ ∪ U₂)
  let K : Set (EuclideanSpace ℝ (Fin d)) := {0} ∪ puncturedDomain (unitSymmCube d) δ
  let g_smooth : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ if ‖x‖ < δ / 2 then gbar x else gbar x + (α - αbar) * ‖x‖
  have hU : IsOpen U :=
    hU₀_open.inter (Metric.isOpen_ball.union (isOpen_lt continuous_const continuous_norm))
  have hK : IsCompact K := by
    dsimp [K]
    rw [puncturedDomain_def]
    exact isCompact_singleton.union ((isCompact_unitSymmCube d).diff Metric.isOpen_ball)
  have hKU : K ⊆ U := by
    rintro x (rfl | hx)
    · refine ⟨hcube_sub (zero_mem_unitSymmCube d), Or.inl ?_⟩
      rw [Metric.mem_ball, dist_self]; linarith
    · refine ⟨hcube_sub (puncturedDomain_subset _ _ hx), Or.inr ?_⟩
      have hnorm : δ ≤ ‖x‖ := (mem_puncturedDomain_iff.mp hx).2
      change 2 * δ / 3 < ‖x‖; linarith
  have hg_smooth_cd : ContDiffOn ℝ 1 g_smooth U := by
    intro x ⟨hxU₀, hx₁₂⟩
    have hgbar_at : ContDiffAt ℝ 1 gbar x := hgbar_cd.contDiffAt (hU₀_open.mem_nhds hxU₀)
    rcases hx₁₂ with hx₁ | hx₂
    · have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (δ / 2) ∈ nhds x := by
        refine Metric.isOpen_ball.mem_nhds ?_; rw [Metric.mem_ball] at hx₁ ⊢; linarith
      have hev : gbar =ᶠ[nhds x] g_smooth := by
        filter_upwards [hball] with y hy
        rw [Metric.mem_ball, dist_zero_right] at hy; simp [g_smooth, hy]
      exact (hgbar_at.congr_of_eventuallyEq hev.symm).contDiffWithinAt
    · have hopen : {y : EuclideanSpace ℝ (Fin d) | δ / 2 < ‖y‖} ∈ nhds x := by
        refine (isOpen_lt continuous_const continuous_norm).mem_nhds ?_
        change 2 * δ / 3 < ‖x‖ at hx₂; change δ / 2 < ‖x‖; linarith
      have hev : (fun y ↦ gbar y + (α - αbar) * ‖y‖) =ᶠ[nhds x] g_smooth := by
        filter_upwards [hopen] with y hy
        have hnot : ¬ (‖y‖ < δ / 2) := not_lt.mpr (le_of_lt hy); simp [g_smooth, hnot]
      have hx_ne : x ≠ 0 := by
        change 2 * δ / 3 < ‖x‖ at hx₂; exact norm_pos_iff.mp (by linarith)
      have hcd_rhs : ContDiffAt ℝ 1 (fun y ↦ gbar y + (α - αbar) * ‖y‖) x :=
        hgbar_at.add (contDiffAt_const.mul (contDiffAt_id.norm ℝ hx_ne))
      exact (hcd_rhs.congr_of_eventuallyEq hev.symm).contDiffWithinAt
  let a : ℝ := (α - αbar) * δ
  have ha_pos : 0 < a := mul_pos (sub_pos.mpr hα) hδ
  let η : ℝ := min (a / 2) (ε / 2)
  have hη_pos : 0 < η := lt_min (half_pos ha_pos) (half_pos hε)
  have hη_le_a : η ≤ a / 2 := min_le_left _ _
  have hη_le_ε : η ≤ ε / 2 := min_le_right _ _
  obtain ⟨p, hp⟩ := exists_mvPolynomial_iteratedFDeriv_sub_lt_of_contDiffOn
    (k := 1) hU hK hKU hg_smooth_cd hη_pos
  let c₀ : ANNChain d 1 := toBoundedChain (mvPolyRepuChain p)
  let θ : Fin c₀.paramCount → ℝ := annChainToParams c₀
  have hθ_bdd : θ ∈ boundedParamSet c₀.paramCount :=
    annChainToParams_toBoundedChain_mem_boundedParamSet (mvPolyRepuChain p)
  have hθ_half : HasHalfBoundedLastLayer (annChainOfParams c₀ θ) := by
    rw [ofParams_annChainToParams]
    exact hasHalfBoundedLastLayer_toBoundedChain (mvPolyRepuChain p)
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := annScalarRealize c₀ repu2 θ
  have hφ_eq (y : EuclideanSpace ℝ (Fin d)) : φ y = MvPolynomial.eval y.ofLp p := by
    dsimp [φ, c₀, θ]
    rw [annScalarRealize_apply, ofParams_annChainToParams, realize_toBoundedChain,
      realize_mvPolyRepuChain]
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp p - g_smooth y) =
      fun y ↦ φ y - g_smooth y := funext fun y ↦ congrArg (· - g_smooth y) (hφ_eq y).symm
  have hφ0_lt : |φ 0| < η := by
    have h0 := hp 0 (Nat.zero_le 1) 0 (Or.inl rfl)
    have hg0 : g_smooth 0 = 0 := by
      have hhalf : (0 : ℝ) < δ / 2 := half_pos hδ; simp [g_smooth, hhalf, hgbar_zero]
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, ← hφ_eq 0, hg0, sub_zero] at h0; exact h0
  have hφ_sub_lt : ∀ x ∈ puncturedDomain (unitSymmCube d) δ, |φ x - g_smooth x| < η := by
    intro x hx; have h0 := hp 0 (Nat.zero_le 1) x (Or.inr hx)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, ← hφ_eq x] at h0; exact h0
  have hg_smooth_on : ∀ x ∈ puncturedDomain (unitSymmCube d) δ,
      g_smooth x = gbar x + (α - αbar) * ‖x‖ ∧ a ≤ g_smooth x := by
    intro x hx; obtain ⟨hx_cube, hx_norm⟩ := mem_puncturedDomain_iff.mp hx
    have hnot : ¬ (‖x‖ < δ / 2) := not_lt.mpr (by linarith)
    have heq : g_smooth x = gbar x + (α - αbar) * ‖x‖ := by simp [g_smooth, hnot]
    refine ⟨heq, ?_⟩; rw [heq]
    have h1 : 0 ≤ gbar x := hgbar_nonneg x hx_cube
    have h2 : a ≤ (α - αbar) * ‖x‖ := mul_le_mul_of_nonneg_left hx_norm (sub_nonneg.mpr hα.le)
    linarith
  have hφ_gt : ∀ x ∈ puncturedDomain (unitSymmCube d) δ, φ 0 < φ x := by
    intro x hx
    have h0 : |φ 0| < a / 2 := hφ0_lt.trans_le hη_le_a
    have hx_sub : |φ x - g_smooth x| < a / 2 := (hφ_sub_lt x hx).trans_le hη_le_a
    have ha_le : a ≤ g_smooth x := (hg_smooth_on x hx).2
    rw [abs_lt] at h0 hx_sub; linarith
  have hθ_posBranch : θ ∈ positiveBranchParamSet c₀ δ :=
    mem_positiveBranchParamSet_iff.mpr ⟨hθ_bdd, hφ_gt⟩
  have hval : ∀ x ∈ puncturedDomain (unitSymmCube d) δ,
      |annLyapunovNet c₀ repu2 αbar θ x - h x| ≤ ε := by
    intro x hx
    have hgt : 0 < φ x - φ 0 := sub_pos.mpr (hφ_gt x hx)
    have hgs : g_smooth x = gbar x + (α - αbar) * ‖x‖ := (hg_smooth_on x hx).1
    have hxU₀ : x ∈ U₀ := hcube_sub (puncturedDomain_subset _ _ hx)
    have hrewrite : annLyapunovNet c₀ repu2 αbar θ x - h x = (φ x - g_smooth x) - φ 0 := by
      rw [annLyapunovNet_apply, hh_eq x hxU₀]
      change |φ x - φ 0| + αbar * ‖x‖ - (gbar x + α * ‖x‖) = (φ x - g_smooth x) - φ 0
      rw [abs_of_pos hgt, hgs]; ring
    rw [hrewrite]
    have h1 : |φ x - g_smooth x| < ε / 2 := (hφ_sub_lt x hx).trans_le hη_le_ε
    have h2 : |φ 0| < ε / 2 := hφ0_lt.trans_le hη_le_ε
    linarith [abs_sub (φ x - g_smooth x) (φ 0)]
  have hev_sub_of_mem : ∀ x ∈ puncturedDomain (unitSymmCube d) δ,
      (annLyapunovNet c₀ repu2 αbar θ - h) =ᶠ[nhds x] fun y ↦ (φ y - g_smooth y) - φ 0 := by
    intro x hx
    have hx_norm : δ ≤ ‖x‖ := (mem_puncturedDomain_iff.mp hx).2
    have hxU₀ : x ∈ U₀ := hcube_sub (puncturedDomain_subset _ _ hx)
    have hφ_diff : Differentiable ℝ φ := differentiable_annScalarRealize_repu2 c₀ θ
    have hev_gt : ∀ᶠ y in nhds x, φ 0 < φ y :=
      (hφ_diff x).continuousAt.eventually (isOpen_Ioi.mem_nhds (hφ_gt x hx))
    have hev_norm : ∀ᶠ y in nhds x, δ / 2 < ‖y‖ :=
      ((isOpen_lt continuous_const continuous_norm).mem_nhds (by linarith : δ / 2 < ‖x‖))
    have hev_U₀ : ∀ᶠ y in nhds x, y ∈ U₀ := hU₀_open.mem_nhds hxU₀
    filter_upwards [hev_gt, hev_norm, hev_U₀] with y hy_gt hy_norm hyU₀
    have hnot : ¬ (‖y‖ < δ / 2) := not_lt.mpr hy_norm.le
    simp only [Pi.sub_apply, annLyapunovNet_apply, hh_eq y hyU₀]
    change |φ y - φ 0| + αbar * ‖y‖ - (gbar y + α * ‖y‖) = (φ y - g_smooth y) - φ 0
    rw [abs_of_pos (sub_pos.mpr hy_gt)]; simp only [g_smooth, hnot, ↓reduceIte]; ring
  have hfderiv_diff : ∀ x ∈ puncturedDomain (unitSymmCube d) δ,
      fderiv ℝ (annLyapunovNet c₀ repu2 αbar θ - h) x =
        fderiv ℝ (annLyapunovNet c₀ repu2 αbar θ) x - fderiv ℝ h x ∧
      ‖fderiv ℝ (annLyapunovNet c₀ repu2 αbar θ - h) x‖ ≤ ε := by
    intro x hx
    have hx_ne : x ≠ 0 := ne_zero_of_mem_puncturedDomain hδ hx
    have hxU₀ : x ∈ U₀ := hcube_sub (puncturedDomain_subset _ _ hx)
    have hφ_diff : Differentiable ℝ φ := differentiable_annScalarRealize_repu2 c₀ θ
    have hev_U₀ : ∀ᶠ y in nhds x, y ∈ U₀ := hU₀_open.mem_nhds hxU₀
    have hev_sub := hev_sub_of_mem x hx
    have hV_diff : DifferentiableAt ℝ (annLyapunovNet c₀ repu2 αbar θ) x := by
      have heqV : annLyapunovNet c₀ repu2 αbar θ = lyapunovNet φ αbar :=
        funext fun y ↦ annLyapunovNet_def c₀ repu2 αbar θ y
      rw [heqV]
      exact (hasFDerivAt_lyapunovNet_of_gt (hφ_diff x) hx_ne (hφ_gt x hx)).differentiableAt
    have hh_ev : (fun y ↦ gbar y + α * ‖y‖) =ᶠ[nhds x] h := by
      filter_upwards [hev_U₀] with y hyU₀ using (hh_eq y hyU₀).symm
    have hh_diff : DifferentiableAt ℝ h x := by
      have hgb : DifferentiableAt ℝ gbar x :=
        (hgbar_cd.contDiffAt (hU₀_open.mem_nhds hxU₀)).differentiableAt one_ne_zero
      exact (hgb.add ((differentiableAt_id.norm ℝ hx_ne).const_mul α)).congr_of_eventuallyEq
        hh_ev.symm
    have hfderiv_eq1 : fderiv ℝ (annLyapunovNet c₀ repu2 αbar θ - h) x =
        fderiv ℝ (annLyapunovNet c₀ repu2 αbar θ) x - fderiv ℝ h x := fderiv_sub hV_diff hh_diff
    have hfderiv_eq2 : fderiv ℝ (annLyapunovNet c₀ repu2 αbar θ - h) x =
        fderiv ℝ (fun y ↦ φ y - g_smooth y) x := by
      rw [hev_sub.fderiv_eq, fderiv_sub_const]
    have h1 := hp 1 le_rfl x (Or.inr hx)
    rw [hfun, norm_iteratedFDeriv_one] at h1
    refine ⟨hfderiv_eq1, ?_⟩; rw [hfderiv_eq2]; linarith [h1.le, hη_le_ε]
  have hfderiv : ∀ x ∈ puncturedDomain (unitSymmCube d) δ,
      ‖fderiv ℝ (annLyapunovNet c₀ repu2 αbar θ) x - fderiv ℝ h x‖ ≤ ε := by
    intro x hx; rw [← (hfderiv_diff x hx).1]; exact (hfderiv_diff x hx).2
  have hcoord_sub : ∀ i : Fin d, ∀ x ∈ puncturedDomain (unitSymmCube d) δ,
      |coordPartialDeriv i (annLyapunovNet c₀ repu2 αbar θ - h) x| ≤ ε := fun i x hx ↦
    (abs_coordPartialDeriv_le_norm_fderiv i _ x).trans (hfderiv_diff x hx).2
  have hcoord : ∀ i : Fin d, ∀ x ∈ puncturedDomain (unitSymmCube d) δ,
      |coordPartialDeriv i (annLyapunovNet c₀ repu2 αbar θ) x -
        coordPartialDeriv i h x| ≤ ε := by
    intro i x hx
    have hsub_eq : coordPartialDeriv i (annLyapunovNet c₀ repu2 αbar θ - h) x =
        coordPartialDeriv i (annLyapunovNet c₀ repu2 αbar θ) x - coordPartialDeriv i h x := by
      rw [coordPartialDeriv_def, coordPartialDeriv_def, coordPartialDeriv_def,
        (hfderiv_diff x hx).1, sub_apply]
    rw [← hsub_eq]; exact hcoord_sub i x hx
  have hcd_sub : ContDiffOn ℝ 1 (annLyapunovNet c₀ repu2 αbar θ - h)
      (puncturedDomain (unitSymmCube d) δ) := by
    intro x hx
    have hcd_rhs : ContDiffAt ℝ 1 (fun y ↦ (φ y - g_smooth y) - φ 0) x :=
      (((contDiff_annScalarRealize_repu2 c₀ θ).contDiffAt).sub
        (hg_smooth_cd.contDiffAt (hU.mem_nhds (hKU (Or.inr hx))))).sub contDiffAt_const
    exact (hcd_rhs.congr_of_eventuallyEq (hev_sub_of_mem x hx)).contDiffWithinAt
  have hsob : MeasureTheory.MemSobolevBall 1 ε (puncturedDomain (unitSymmCube d) δ)
      (annLyapunovNet c₀ repu2 αbar θ - h) :=
    memSobolevBall_one_of_contDiffOn (Set.Subset.refl _)
      (measurableSet_puncturedDomain (measurableSet_unitSymmCube d) δ) hcd_sub hε.le hval hcoord_sub
  exact ⟨c₀, θ, hθ_posBranch, hθ_half,
    isPositiveDefiniteOn_annLyapunovNet (unitSymmCube d) c₀ repu2 hαbar θ,
    hval, hfderiv, hcoord, w1InftyENormOn_le_of_forall_le
      (measurableSet_puncturedDomain (measurableSet_unitSymmCube d) δ) hval hcoord_sub, hsob⟩

/-- **Density of Bounded-Weight RePU Lyapunov-Nets in `𝒮` on `Ω_δ`
(Lemma 2, ``)**:
for any `0 < δ`, `0 < αbar`, `αbar < α`, target function `h ∈ lyapunovTargetSpace d α`, and
`0 < ε`, there exist a RePU network architecture `c₀ : ANNChain d 1` and positive-branch bounded
parameters `θ ∈ positiveBranchParamSet c₀ δ` (`θ ∈ [-1, 1]^m` with `φ_θ(0) < φ_θ(x)` on `Ω_δ`)
such that `V_θ = annLyapunovNet c₀ repu2 αbar θ` is positive definite on `Ω = [-1, 1]^d` and
approximates `h` within `ε` on `Ω_δ = puncturedDomain (unitSymmCube d) δ` in value, Fréchet
derivative, coordinate partial derivatives, `w1InftyENormOn (puncturedDomain (unitSymmCube d) δ)`,
and the distributional Sobolev ball
`MeasureTheory.MemSobolevBall 1 ε (puncturedDomain (unitSymmCube d) δ)`. -/
theorem exists_bounded_repu_lyapunovNet_w1Infty_approx_on_puncturedDomain {d : ℕ}
    {δ αbar α : ℝ} (hδ : 0 < δ) (hαbar : 0 < αbar) (hα : αbar < α)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : h ∈ lyapunovTargetSpace d α)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (c₀ : ANNChain d 1) (θ : Fin c₀.paramCount → ℝ),
      θ ∈ positiveBranchParamSet c₀ δ ∧
        IsPositiveDefiniteOn (unitSymmCube d) (annLyapunovNet c₀ repu2 αbar θ) ∧
        (∀ x ∈ puncturedDomain (unitSymmCube d) δ,
          |annLyapunovNet c₀ repu2 αbar θ x - h x| ≤ ε) ∧
        (∀ x ∈ puncturedDomain (unitSymmCube d) δ,
          ‖fderiv ℝ (annLyapunovNet c₀ repu2 αbar θ) x - fderiv ℝ h x‖ ≤ ε) ∧
        (∀ i : Fin d, ∀ x ∈ puncturedDomain (unitSymmCube d) δ,
          |coordPartialDeriv i (annLyapunovNet c₀ repu2 αbar θ) x -
            coordPartialDeriv i h x| ≤ ε) ∧
        w1InftyENormOn (puncturedDomain (unitSymmCube d) δ)
          (annLyapunovNet c₀ repu2 αbar θ - h) ≤ ENNReal.ofReal ε ∧
        MeasureTheory.MemSobolevBall 1 ε (puncturedDomain (unitSymmCube d) δ)
          (annLyapunovNet c₀ repu2 αbar θ - h) := by
  obtain ⟨c₀, θ, hpos, _, hpd, hval, hfd, hcd, hw1, hsob⟩ :=
    exists_halfBounded_repu_lyapunovNet_w1Infty_approx_on_puncturedDomain hδ hαbar hα hh hε
  exact ⟨c₀, θ, hpos, hpd, hval, hfd, hcd, hw1, hsob⟩

end LyapunovNetDensity

end

end Papers.arxiv_2109_13359
