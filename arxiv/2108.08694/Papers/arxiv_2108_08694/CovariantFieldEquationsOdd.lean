module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Syahreza Fadhilla, Bobby Eka Gunara,
   Ardian Nata Atmaja, "BPS Skyrmions of Generalized Skyrme Model In Higher Dimensions",
   arXiv:2108.08694 (v3), https://arxiv.org/abs/2108.08694. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.PolysphericalCoordinates
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Papers.arxiv_2108_08694.CovariantFieldEquations
public import Papers.arxiv_2108_08694.HedgehogAnsatz
public import Papers.arxiv_2108_08694.OddPolysphericalChart
public import Papers.arxiv_2108_08694.RadialFieldEquations
public import Papers.arxiv_2108_08694.SkyrmeModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
import Papers.arxiv_2108_08694.PolysphericalLaplacian

/-!
# Odd-Dimensional Covariant Euler–Lagrange Reduction (`d = 2N + 1`)

Derivation of the odd-dimensional (`d = 2N + 1`, for all `N : ℕ` including `N = 0`) radial and
first-submodel angular Euler–Lagrange reductions directly from the full Cartesian
sphere-constrained operator `covariantProjectedEL` on the regular patch `oddChartDomain`
(`arXiv:2108.08694v3`, Appendix B.1):

- **Coordinate Jacobian and inverse metric**: `skyrmeJacobian_hedgehogOddParam`,
  `oddCoordMetricDiag_inv_eq`, and `odd_patch_nhds_props`.
- **Radial (`c = 0`) Euler–Lagrange reduction**: `covariantProjectedEL_hedgehogOdd_zero` for
  arbitrary `1 ≤ n ≤ 2 * N + 1`.
- **First submodel (`n = 2 * N + 1`, `α = 2 * γd / (2 * N)!`)**:
  `covariantProjectedEL_firstSubmodel_odd_zero`, `covariantProjectedEL_firstSubmodel_odd_succ`,
  and `covariantProjectedEL_firstSubmodel_odd_iff`.
-/

public section

noncomputable section

open Finset Set
open scoped ContDiff Matrix Topology InnerProductSpace

namespace Papers.arxiv_2108_08694

open Geometry.Polyspherical

/-! ### 1. Odd Hedgehog Coordinate Jacobian, Inverse Metric, and Neighborhood Properties -/

/-- The coordinate Jacobian of `hedgehogOddParam N ξ w` matches `hedgehogJacobianOdd`. -/
theorem skyrmeJacobian_hedgehogOddParam {N : ℕ} {ξ : ℝ → ℝ} (w : Fin N → ℤ)
    {u : EuclideanSpace ℝ (Fin (2 * N + 1))} (hξ : ContDiffAt ℝ 2 ξ (u 0)) :
    skyrmeJacobian (hedgehogOddParam N ξ w) u =
      hedgehogJacobianOdd N ξ w (u 0) (fun a ↦ u ⟨a.val + 1, by omega⟩)
        (fun i ↦ u ⟨i.val + (N + 1), by omega⟩) := by
  have hdiff : DifferentiableAt ℝ (hedgehogOddParam N ξ w) u :=
    (contDiffAt_hedgehogOddParam w hξ).differentiableAt (by decide)
  ext b k
  rw [skyrmeJacobian_apply, fderiv_single_eq_deriv_of_diff hdiff k, hedgehogJacobianOdd_apply,
    hedgehogFieldOddTangent_def]
  have hk := k.isLt
  by_cases h0 : k.val = 0
  · obtain rfl : k = 0 := Fin.ext h0
    simp only [Fin.val_zero, ↓reduceDIte]
    refine congrArg (fun z : EuclideanSpace ℝ (Fin (2 * N + 2)) ↦ z.ofLp b)
      (congrArg (fun f : ℝ → EuclideanSpace ℝ (Fin (2 * N + 2)) ↦ deriv f (u 0))
        (funext fun t ↦ ?_))
    rw [hedgehogOddParam_def]; dsimp only; rw [Function.update_self]; congr 1
  · by_cases hlt : k.val < N + 1
    · simp only [h0, hlt, ↓reduceDIte]
      set a₀ : Fin N := ⟨k.val - 1, by omega⟩
      have hka : k = ⟨a₀.val + 1, by omega⟩ := Fin.ext (by dsimp [a₀]; omega)
      rw [congrArg u hka]
      refine congrArg (fun z : EuclideanSpace ℝ (Fin (2 * N + 2)) ↦ z.ofLp b)
        (congrArg (fun f : ℝ → EuclideanSpace ℝ (Fin (2 * N + 2)) ↦
          deriv f (u ⟨a₀.val + 1, by omega⟩)) (funext fun t ↦ ?_))
      rw [hedgehogOddParam_def]; dsimp only
      rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega)),
        show (⟨k.val - 1, by omega⟩ : Fin N) = a₀ from rfl]
      refine congrArg₂ (hedgehogFieldOdd N ξ w _) (funext fun a ↦ ?_) (funext fun i ↦ ?_)
      · by_cases ha : a = a₀
        · subst ha; rw [← hka, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (by intro h; exact ha (Fin.ext (by
              have hv := congrArg Fin.val (h.trans hka); dsimp at hv; omega))),
            Function.update_of_ne ha]
      · rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
    · simp only [h0, hlt, ↓reduceDIte]
      set i₀ : Fin N := ⟨k.val - (N + 1), by omega⟩
      have hki : k = ⟨i₀.val + (N + 1), by omega⟩ := Fin.ext (by dsimp [i₀]; omega)
      rw [congrArg u hki]
      refine congrArg (fun z : EuclideanSpace ℝ (Fin (2 * N + 2)) ↦ z.ofLp b)
        (congrArg (fun f : ℝ → EuclideanSpace ℝ (Fin (2 * N + 2)) ↦
          deriv f (u ⟨i₀.val + (N + 1), by omega⟩)) (funext fun t ↦ ?_))
      rw [hedgehogOddParam_def]; dsimp only
      rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega)),
        show (⟨k.val - (N + 1), by omega⟩ : Fin N) = i₀ from rfl]
      refine congrArg₂ (hedgehogFieldOdd N ξ w _) (funext fun a ↦ ?_) (funext fun i ↦ ?_)
      · rw [Function.update_of_ne (Fin.ne_of_val_ne (by have := a.isLt; dsimp; omega))]
      · by_cases hi : i = i₀
        · subst hi; rw [← hki, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (by intro h; exact hi (Fin.ext (by
              have hv := congrArg Fin.val (h.trans hki); dsimp at hv; omega))),
            Function.update_of_ne hi]

/-- Explicit inverse diagonal metric coefficients for
`Geometry.Polyspherical.polysphericalMetricOddDiag N r θ`. -/
theorem oddCoordMetricDiag_inv_eq {N : ℕ} (r : ℝ) (θ : Fin N → ℝ) (k : Fin (2 * N + 1)) :
    (Geometry.Polyspherical.polysphericalMetricOddDiag N r θ k)⁻¹ =
      (if h0 : k.val = 0 then 1
       else if h : k.val < N + 1 then
         r ^ 2 * ∏ c : Fin N with c.val < k.val - 1, Real.sin (θ c) ^ 2
       else have := k.isLt; r ^ 2 *
         polysphericalCosineOdd N θ (⟨k.val - (N + 1), by omega⟩ : Fin N).succ ^ 2)⁻¹ := by
  have hk := k.isLt
  by_cases h0 : k.val = 0
  · rw [show k = 0 from Fin.ext h0,
      Geometry.Polyspherical.polysphericalMetricOddDiag_apply_zero]
    simp
  · by_cases hlt : k.val < N + 1
    · set a : Fin N := ⟨k.val - 1, by omega⟩
      rw [show k = ⟨a.val + 1, by omega⟩ from Fin.ext (by dsimp [a]; omega),
        Geometry.Polyspherical.polysphericalMetricOddDiag_apply_polar]
      have ha_lt : a.val + 1 < N + 1 := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, ha_lt,
        Nat.add_sub_cancel]
    · set i : Fin N := ⟨k.val - (N + 1), by omega⟩
      rw [show k = ⟨i.val + (N + 1), by omega⟩ from Fin.ext (by dsimp [i]; omega),
        Geometry.Polyspherical.polysphericalMetricOddDiag_apply_azim]
      have hne0 : i.val + (N + 1) ≠ 0 := by omega
      have hnlt : ¬ i.val + (N + 1) < N + 1 := by omega
      simp only [hne0, hnlt, ↓reduceDIte, Nat.add_sub_cancel]

private lemma oddPatch_sin_cos_pos {N : ℕ} {θ₀ : Fin N → ℝ}
    (hθ₀0 : ∀ h0 : 0 < N, θ₀ ⟨0, h0⟩ ∈ Set.Ioo 0 Real.pi)
    (hθ₀s : ∀ b : Fin (N - 1), θ₀ ⟨b.val + 1, by omega⟩ ∈ Set.Ioo 0 (Real.pi / 2)) :
    (∀ a : Fin N, 0 < Real.sin (θ₀ a)) ∧ (∀ a : Fin N, a.val ≠ 0 → 0 < Real.cos (θ₀ a)) := by
  refine ⟨fun a ↦ ?_, fun a _ ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos a.val with ha0 | hapos
    · have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) a.isLt
      rw [show a = ⟨0, hN⟩ from Fin.ext ha0]
      exact Real.sin_pos_of_pos_of_lt_pi (hθ₀0 hN).1 (hθ₀0 hN).2
    · set b : Fin (N - 1) := ⟨a.val - 1, by have := a.isLt; omega⟩
      rw [show a = ⟨b.val + 1, by omega⟩ from Fin.ext (by dsimp [b]; omega)]
      exact Real.sin_pos_of_pos_of_lt_pi (hθ₀s b).1 (by linarith [(hθ₀s b).2, Real.pi_pos])
  · set b : Fin (N - 1) := ⟨a.val - 1, by have := a.isLt; omega⟩
    rw [show a = ⟨b.val + 1, by omega⟩ from Fin.ext (by dsimp [b]; omega)]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [(hθ₀s b).1, Real.pi_pos], (hθ₀s b).2⟩

/-- Neighborhood regularity of the odd-dimensional coordinate patch around `u₀`: positivity
of `r`, nonvanishing of all `sin θ_a` and `cos θ_a` for `a ≥ 1`, angular intervals, and local
`C²` of `ξ`. -/
theorem odd_patch_nhds_props {N : ℕ} {ξ : ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin (2 * N + 1))} (hr₀ : 0 < u₀ 0)
    (hθ₀0 : ∀ hN : 0 < N, u₀ ⟨1, by omega⟩ ∈ Set.Ioo 0 Real.pi)
    (hθ₀s : ∀ b : Fin (N - 1), u₀ ⟨b.val + 2, by omega⟩ ∈ Set.Ioo 0 (Real.pi / 2))
    (hξ : ContDiffAt ℝ 2 ξ (u₀ 0)) :
    ∀ᶠ v in 𝓝 u₀, 0 < v 0 ∧
      (∀ a : Fin N, Real.sin (v ⟨a.val + 1, by omega⟩) ≠ 0) ∧
      (∀ a : Fin N, a.val ≠ 0 → Real.cos (v ⟨a.val + 1, by omega⟩) ≠ 0) ∧
      (∀ hN : 0 < N, v ⟨1, by omega⟩ ∈ Set.Ioo 0 Real.pi) ∧
      (∀ b : Fin (N - 1), v ⟨b.val + 2, by omega⟩ ∈ Set.Ioo 0 (Real.pi / 2)) ∧
      ContDiffAt ℝ 2 ξ (v 0) := by
  have hc0 : ContinuousAt (fun v : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦ v 0) u₀ :=
    (EuclideanSpace.proj (0 : Fin (2 * N + 1)) :
      EuclideanSpace ℝ (Fin (2 * N + 1)) →L[ℝ] ℝ).continuous.continuousAt
  have hr_ev : ∀ᶠ v in 𝓝 u₀, 0 < v 0 := hc0.eventually (isOpen_Ioi.mem_nhds hr₀)
  have hθ0_ev : ∀ᶠ v in 𝓝 u₀, ∀ hN : 0 < N, v ⟨1, by omega⟩ ∈ Set.Ioo 0 Real.pi := by
    by_cases hN : 0 < N
    · have hmem : ∀ᶠ v in 𝓝 u₀, v ⟨1, by omega⟩ ∈ Set.Ioo 0 Real.pi :=
        ((EuclideanSpace.proj (⟨1, by omega⟩ : Fin (2 * N + 1)) :
          EuclideanSpace ℝ (Fin (2 * N + 1)) →L[ℝ] ℝ).continuous.continuousAt).eventually
          (isOpen_Ioo.mem_nhds (hθ₀0 hN))
      filter_upwards [hmem] with v hv _ using hv
    · exact Filter.Eventually.of_forall fun _ hN' ↦ absurd hN' hN
  have hθs_ev : ∀ᶠ v in 𝓝 u₀, ∀ b : Fin (N - 1),
      v ⟨b.val + 2, by omega⟩ ∈ Set.Ioo 0 (Real.pi / 2) := by
    rw [Filter.eventually_all]; intro b
    exact ((EuclideanSpace.proj (⟨b.val + 2, by omega⟩ : Fin (2 * N + 1)) :
      EuclideanSpace ℝ (Fin (2 * N + 1)) →L[ℝ] ℝ).continuous.continuousAt).eventually
      (isOpen_Ioo.mem_nhds (hθ₀s b))
  have hξ_ev : ∀ᶠ v in 𝓝 u₀, ContDiffAt ℝ 2 ξ (v 0) :=
    hc0.eventually (hξ.eventually (by decide))
  filter_upwards [hr_ev, hθ0_ev, hθs_ev, hξ_ev] with v hvr hvθ0 hvθs hvξ
  have hsc := oddPatch_sin_cos_pos (θ₀ := fun a : Fin N ↦ v ⟨a.val + 1, by omega⟩)
    (fun hN ↦ hvθ0 hN) (fun b ↦ hvθs b)
  exact ⟨hvr, fun a ↦ (hsc.1 a).ne', fun a ha0 ↦ (hsc.2 a ha0).ne', hvθ0, hvθs, hvξ⟩

/-! ### 2. Analytic Helpers, Patch Vectors, and Bridge Setup -/

private abbrev oddPatchVec {N : ℕ} (r₀ : ℝ) (θ₀ φ₀ : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin (2 * N + 1)) :=
  WithLp.toLp 2 fun k ↦
    if h0 : k.val = 0 then r₀
    else if h : k.val < N + 1 then θ₀ ⟨k.val - 1, by omega⟩
    else φ₀ ⟨k.val - (N + 1), by omega⟩

private lemma oddPatchVec_zero {N : ℕ} (r₀ : ℝ) (θ₀ φ₀ : Fin N → ℝ) :
    oddPatchVec r₀ θ₀ φ₀ 0 = r₀ := by
  simp only [Fin.val_zero, ↓reduceDIte]

private lemma oddPatchVec_polar {N : ℕ} (r₀ : ℝ) (θ₀ φ₀ : Fin N → ℝ) (a : Fin N) :
    oddPatchVec r₀ θ₀ φ₀ ⟨a.val + 1, by omega⟩ = θ₀ a := by
  have ha := a.isLt; dsimp only; split_ifs <;> first | contradiction | omega | rfl

private lemma oddPatchVec_azim {N : ℕ} (r₀ : ℝ) (θ₀ φ₀ : Fin N → ℝ) (i : Fin N) :
    oddPatchVec r₀ θ₀ φ₀ ⟨i.val + (N + 1), by omega⟩ = φ₀ i := by
  have hi := i.isLt; dsimp only
  split_ifs <;> first | contradiction | omega | (congr 1; exact Fin.ext (by simp))

private def oddSlice {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (k : Fin d) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Function.update u.ofLp k t)

private lemma oddSlice_self {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    oddSlice u k (u k) = u := by
  ext m; dsimp only [oddSlice]; by_cases hm : m = k <;> simp [hm]

private lemma differentiable_oddSlice {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    Differentiable ℝ (oddSlice u k) := by
  have hcurve : oddSlice u k = fun t ↦ u + (t - u k) • EuclideanSpace.single k 1 := by
    ext t m; dsimp only [oddSlice]; by_cases hm : m = k <;> simp [hm]
  rw [hcurve]; exact ((differentiable_id.sub_const _).smul_const _).const_add _

private lemma oddSlice_patch_zero {N : ℕ} (r₀ : ℝ) (θ₀ φ₀ : Fin N → ℝ) (t : ℝ) :
    oddSlice (oddPatchVec r₀ θ₀ φ₀) 0 t 0 = t ∧
    (fun a : Fin N ↦ oddSlice (oddPatchVec r₀ θ₀ φ₀) 0 t ⟨a.val + 1, by omega⟩) = θ₀ ∧
    (fun i : Fin N ↦ oddSlice (oddPatchVec r₀ θ₀ φ₀) 0 t ⟨i.val + (N + 1), by omega⟩) = φ₀ := by
  refine ⟨by simp [oddSlice], funext fun a ↦ ?_, funext fun i ↦ ?_⟩
  · rw [oddSlice, WithLp.ofLp_toLp, Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega)),
      oddPatchVec_polar]
  · rw [oddSlice, WithLp.ofLp_toLp, Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega)),
      oddPatchVec_azim]

private lemma oddSlice_patch_polar {N : ℕ} (r₀ : ℝ) (θ₀ φ₀ : Fin N → ℝ) (a₀ : Fin N) (t : ℝ) :
    oddSlice (oddPatchVec r₀ θ₀ φ₀) ⟨a₀.val + 1, by omega⟩ t 0 = r₀ ∧
    (fun a : Fin N ↦ oddSlice (oddPatchVec r₀ θ₀ φ₀) ⟨a₀.val + 1, by omega⟩ t
      ⟨a.val + 1, by omega⟩) = Function.update θ₀ a₀ t ∧
    (fun i : Fin N ↦ oddSlice (oddPatchVec r₀ θ₀ φ₀) ⟨a₀.val + 1, by omega⟩ t
      ⟨i.val + (N + 1), by omega⟩) = φ₀ := by
  refine ⟨?_, funext fun a ↦ ?_, funext fun i ↦ ?_⟩
  · rw [oddSlice, WithLp.ofLp_toLp, Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega)),
      oddPatchVec_zero]
  · rw [oddSlice, WithLp.ofLp_toLp]; by_cases ha : a = a₀
    · subst ha; simp
    · rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega)), Function.update_of_ne ha,
        oddPatchVec_polar]
  · rw [oddSlice, WithLp.ofLp_toLp, Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega)),
      oddPatchVec_azim]

private lemma oddSlice_patch_azim {N : ℕ} (r₀ : ℝ) (θ₀ φ₀ : Fin N → ℝ) (i₀ : Fin N) (ψ : ℝ) :
    oddSlice (oddPatchVec r₀ θ₀ φ₀) ⟨i₀.val + (N + 1), by omega⟩ ψ 0 = r₀ ∧
    (fun a : Fin N ↦ oddSlice (oddPatchVec r₀ θ₀ φ₀) ⟨i₀.val + (N + 1), by omega⟩ ψ
      ⟨a.val + 1, by omega⟩) = θ₀ ∧
    (fun i : Fin N ↦ oddSlice (oddPatchVec r₀ θ₀ φ₀) ⟨i₀.val + (N + 1), by omega⟩ ψ
      ⟨i.val + (N + 1), by omega⟩) = Function.update φ₀ i₀ ψ := by
  refine ⟨?_, funext fun a ↦ ?_, funext fun i ↦ ?_⟩
  · rw [oddSlice, WithLp.ofLp_toLp, Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega)),
      oddPatchVec_zero]
  · rw [oddSlice, WithLp.ofLp_toLp, Function.update_of_ne (Fin.ne_of_val_ne (by
      have := a.isLt; dsimp; omega)), oddPatchVec_polar]
  · rw [oddSlice, WithLp.ofLp_toLp]; by_cases hi : i = i₀
    · subst hi; simp
    · rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega)), Function.update_of_ne hi,
        oddPatchVec_azim]

private lemma differentiable_hedgehogUnitVecOdd_slice {N : ℕ} (w : Fin N → ℤ)
    (u : EuclideanSpace ℝ (Fin (2 * N + 1))) (k : Fin (2 * N + 1)) :
    Differentiable ℝ (fun s : ℝ ↦ hedgehogUnitVecOdd N w
      (fun a ↦ oddSlice u k s ⟨a.val + 1, by omega⟩)
      (fun i ↦ oddSlice u k s ⟨i.val + (N + 1), by omega⟩)) :=
  ((contDiff_hedgehogUnitVecOdd_param N w).differentiable (by simp)).comp
    (differentiable_oddSlice u k)

private def oddMetricG {N : ℕ} (v : EuclideanSpace ℝ (Fin (2 * N + 1)))
    (k : Fin (2 * N + 1)) : ℝ :=
  Geometry.Polyspherical.polysphericalMetricOddDiag N (v 0) (fun a ↦ v ⟨a.val + 1, by omega⟩) k

private def oddMetricAngularFactor {N : ℕ} (θ₀ : Fin N → ℝ) : ℝ :=
  ∏ b : Fin N,
    (Real.cos (θ₀ b) ^ (2 * (if b.val = 0 then 0 else 1)) *
      Real.sin (θ₀ b) ^ (2 * (2 * N - 2 * b.val - 1)))

private lemma differentiableAt_skyrmeJacobian_entry_at' {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1))}
    {v : EuclideanSpace ℝ (Fin d)} (hF : ContDiffAt ℝ 2 F v)
    (b : Fin (d + 1)) (i : Fin d) :
    DifferentiableAt ℝ (fun w ↦ skyrmeJacobian F w b i) v := by
  have hvi := ((hF.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const (EuclideanSpace.single i 1))
  rw [show (fun w ↦ skyrmeJacobian F w b i) = fun w ↦ (EuclideanSpace.proj b :
      EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ) (fderiv ℝ F w (EuclideanSpace.single i 1)) by
    ext w; rw [skyrmeJacobian_apply]; rfl]
  exact (EuclideanSpace.proj b : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).differentiableAt.comp
    v hvi

private lemma differentiableAt_coordTangentMatrix_entry' {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d)} (hΦ : ContDiffAt ℝ 2 Φ v) (j k : Fin d) :
    DifferentiableAt ℝ (fun w ↦ coordTangentMatrix Φ w j k) v := by
  have hvi := ((hΦ.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const (EuclideanSpace.single k 1))
  let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  have heq : (fun w ↦ coordTangentMatrix Φ w j k) = fun w ↦ pj (fderiv ℝ Φ w
      (EuclideanSpace.single k 1)) := funext fun w ↦ by rw [coordTangentMatrix_apply]; rfl
  rw [heq]; exact pj.differentiableAt.comp v hvi

private lemma differentiableAt_finset_prod'' {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) (f : ι → E → ℝ) (x : E)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).fun_mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma deriv_apply_euclideanSpace {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d))
    {t : ℝ} (hf : DifferentiableAt ℝ f t) (b : Fin d) :
    deriv f t b = deriv (fun s ↦ f s b) t :=
  ((EuclideanSpace.proj b : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
    hf.hasDerivAt).deriv.symm

private lemma differentiableAt_oddMetricG_at {N : ℕ} (u₀ : EuclideanSpace ℝ (Fin (2 * N + 1)))
    (l : Fin (2 * N + 1)) : DifferentiableAt ℝ (fun v ↦ oddMetricG v l) u₀ := by
  have hv_ev : (fun v ↦ oddMetricG v l) =ᶠ[𝓝 u₀]
      fun v ↦ ∑ j : Fin (2 * N + 1), coordTangentMatrix (oddCoordMap N) v j l ^ 2 := by
    refine Filter.Eventually.of_forall fun v ↦ ?_
    have h := congrFun (congrFun (transpose_mul_coordTangentMatrix_oddCoordMap v) l) l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply_eq] at h
    dsimp only [oddMetricG]; rw [← h]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hcoord : ∀ j, DifferentiableAt ℝ
      (fun v ↦ coordTangentMatrix (oddCoordMap N) v j l) u₀ := fun j ↦
    differentiableAt_coordTangentMatrix_entry'
      (((contDiff_oddCoordMap N).of_le (by simp)).contDiffAt (x := u₀)) j l
  exact (DifferentiableAt.fun_sum fun j _ ↦ (hcoord j).pow 2).congr_of_eventuallyEq hv_ev

private lemma differentiableAt_skyrmeCofactorH_odd_diag {N n : ℕ} (hn1 : 1 ≤ n)
    (hnd : n ≤ 2 * N + 1) (ξ : ℝ → ℝ) (w : Fin N → ℤ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hξ : ContDiffAt ℝ 2 ξ r₀) (k : Fin (2 * N + 1)) :
    DifferentiableAt ℝ (fun r ↦ skyrmeCofactorH n (2 * N + 1) (Matrix.diagonal
      (hedgehogStrainEigenvaluesOdd N w (deriv ξ r) (Real.sin (ξ r) / r))) k k) r₀ := by
  have hsin_r : DifferentiableAt ℝ (fun r ↦ Real.sin (ξ r)) r₀ :=
    Real.differentiableAt_sin.comp r₀ (hξ.differentiableAt (by decide))
  have hdξ_r : DifferentiableAt ℝ (deriv ξ) r₀ := by
    rw [show deriv ξ = fun t : ℝ ↦ fderiv ℝ ξ t 1 from
      funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
    exact ((hξ.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const 1)
  simp only [skyrmeCofactorH_diagonal hn1 hnd, ↓reduceIte, MvPolynomial.esymm, map_sum, map_prod,
    MvPolynomial.eval_X]
  refine (DifferentiableAt.fun_sum fun S _ ↦ differentiableAt_finset_prod'' S _ r₀
    fun j _ ↦ ?_).const_mul _
  by_cases hj : j = k
  · subst hj; simp_rw [Function.update_self]; exact differentiableAt_const 0
  · simp_rw [Function.update_of_ne hj, hedgehogStrainEigenvaluesOdd_apply]
    have hs_diff : DifferentiableAt ℝ (fun t : ℝ ↦ Real.sin (ξ t) / t) r₀ :=
      hsin_r.div differentiableAt_id hr₀.ne'
    split_ifs
    · exact hdξ_r.pow 2
    · exact hs_diff.pow 2
    · exact (hs_diff.pow 2).const_mul _

private lemma odd_patch_bridge_apply {N n : ℕ} (hn1 : 1 ≤ n) (hnd : n ≤ 2 * N + 1)
    (γ₀ α : ℝ) (W : ℝ → ℝ) (ξ : ℝ → ℝ) (w : Fin N → ℤ) {r₀ : ℝ} (θ₀ φ₀ : Fin N → ℝ)
    (hr₀ : 0 < r₀) (hθ₀0 : ∀ h0 : 0 < N, θ₀ ⟨0, h0⟩ ∈ Set.Ioo 0 Real.pi)
    (hθ₀s : ∀ b : Fin (N - 1), θ₀ ⟨b.val + 1, by omega⟩ ∈ Set.Ioo 0 (Real.pi / 2))
    (hξ : ContDiffAt ℝ 2 ξ r₀) (c : Fin (2 * N + 2)) :
    let u₀ := oddPatchVec r₀ θ₀ φ₀
    let x₀ := oddCoordMap N u₀
    let lam : ℝ → Fin (2 * N + 1) → ℝ :=
      fun r ↦ hedgehogStrainEigenvaluesOdd N w (deriv ξ r) (Real.sin (ξ r) / r)
    let H_diag : Fin (2 * N + 1) → ℝ → ℝ :=
      fun k r ↦ skyrmeCofactorH n (2 * N + 1) (Matrix.diagonal (lam r)) k k
    let dV : Fin (2 * N + 2) → ℝ := fun b ↦
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (2 * N + 2)) ↦ W (z 0))
        (hedgehogOddParam N ξ w u₀) (EuclideanSpace.single b 1)
    covariantProjectedEL (2 * N + 1) n γ₀ α W (hedgehogChartOdd N ξ w φ₀) x₀ c =
      α * ((Real.sqrt (∏ l : Fin (2 * N + 1), oddMetricG u₀ l))⁻¹ *
          ∑ k : Fin (2 * N + 1), deriv (fun t : ℝ ↦
            Real.sqrt (∏ l : Fin (2 * N + 1), oddMetricG (oddSlice u₀ k t) l) *
            ((oddMetricG (oddSlice u₀ k t) k)⁻¹ *
              skyrmeJacobian (hedgehogOddParam N ξ w) (oddSlice u₀ k t) c k *
              H_diag k ((oddSlice u₀ k t) 0))) (u₀ k) +
        hedgehogOddParam N ξ w u₀ c * (Nat.factorial n : ℝ) *
          (Nat.factorial (2 * N + 1 - n) : ℝ) *
          (MvPolynomial.esymm (Fin (2 * N + 1)) ℝ n).eval (lam r₀)) -
      γ₀ * (dV c - hedgehogOddParam N ξ w u₀ c *
        ∑ b : Fin (2 * N + 2), hedgehogOddParam N ξ w u₀ b * dV b) := by
  intro u₀ x₀ lam H_diag dV
  have hu0 : u₀ 0 = r₀ := oddPatchVec_zero r₀ θ₀ φ₀
  have hθ0_u₀ : ∀ hN : 0 < N, u₀ ⟨1, by omega⟩ ∈ Set.Ioo 0 Real.pi := fun hN ↦ by
    change oddPatchVec r₀ θ₀ φ₀ ⟨(⟨0, hN⟩ : Fin N).val + 1, by omega⟩ ∈ Set.Ioo 0 Real.pi
    rw [oddPatchVec_polar]; exact hθ₀0 hN
  have hθs_u₀ : ∀ b : Fin (N - 1), u₀ ⟨b.val + 2, by omega⟩ ∈ Set.Ioo 0 (Real.pi / 2) :=
    fun b ↦ by
      change oddPatchVec r₀ θ₀ φ₀ ⟨(⟨b.val + 1, by omega⟩ : Fin N).val + 1, by omega⟩ ∈
        Set.Ioo 0 (Real.pi / 2)
      rw [oddPatchVec_polar]; exact hθ₀s b
  have hnhds_u₀ := odd_patch_nhds_props (hu0 ▸ hr₀) hθ0_u₀ hθs_u₀ (hu0 ▸ hξ)
  obtain ⟨hx₀_mem, hx₀_inv⟩ := oddChart_oddCoordMap (φ₀ := φ₀) hr₀ hθ₀0 hθ₀s
  have hinv_nhds : ∀ᶠ y in 𝓝 x₀, oddCoordMap N (oddChart N φ₀ y) = y := by
    filter_upwards [(isOpen_oddChartDomain N φ₀).mem_nhds hx₀_mem] with y hy
    exact oddCoordMap_oddChart φ₀ hy
  have hΨ_nhds : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ 2 (oddChart N φ₀) y := by
    filter_upwards [(isOpen_oddChartDomain N φ₀).mem_nhds hx₀_mem] with y hy
    exact contDiffAt_oddChart φ₀ hy 2
  have hF_nhds_u₀ : ∀ᶠ v in 𝓝 u₀, ContDiffAt ℝ 2 (hedgehogOddParam N ξ w) v := by
    filter_upwards [hnhds_u₀] with v ⟨_, _, _, _, _, hvξ⟩
    exact contDiffAt_hedgehogOddParam w hvξ
  have hg_pos_u₀ : ∀ᶠ v in 𝓝 u₀, ∀ l, 0 < oddMetricG v l := by
    filter_upwards [hnhds_u₀] with v ⟨hvr, hsin, hcos, _, _, _⟩ l
    exact Geometry.Polyspherical.polysphericalMetricOddDiag_pos hvr.ne' hsin hcos l
  have hbr := covariantProjectedEL_chart_bridge (d := 2 * N + 1) (n := n) hn1
    (Φ := oddCoordMap N) (Ψ := oddChart N φ₀) (F := hedgehogOddParam N ξ w) (g := oddMetricG)
    W γ₀ α (x₀ := x₀) hinv_nhds (((contDiff_oddCoordMap N).of_le (by simp)).contDiffAt)
    hΨ_nhds (hx₀_inv ▸ hF_nhds_u₀) (hedgehogOddParam_norm_sq N ξ w)
    (Filter.Eventually.of_forall fun v ↦ transpose_mul_coordTangentMatrix_oddCoordMap v)
    (hx₀_inv ▸ hg_pos_u₀) c
  dsimp only at hbr; rw [hx₀_inv] at hbr
  change covariantProjectedEL (2 * N + 1) n γ₀ α W (hedgehogChartOdd N ξ w φ₀) x₀ c = _
  rw [show hedgehogChartOdd N ξ w φ₀ = hedgehogOddParam N ξ w ∘ oddChart N φ₀ from
    funext (hedgehogChartOdd_def N ξ w φ₀), hbr]
  let gInv : EuclideanSpace ℝ (Fin (2 * N + 1)) → Fin (2 * N + 1) → ℝ :=
    fun v k ↦ (oddMetricG v k)⁻¹
  let D_w : EuclideanSpace ℝ (Fin (2 * N + 1)) →
      Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ :=
    fun v ↦ metricStrainTensor (skyrmeJacobian (hedgehogOddParam N ξ w) v) (gInv v)
  let H_w : EuclideanSpace ℝ (Fin (2 * N + 1)) →
      Fin (2 * N + 1) → Fin (2 * N + 1) → ℝ :=
    fun v ↦ skyrmeCofactorH n (2 * N + 1) (D_w v)
  let V : EuclideanSpace ℝ (Fin (2 * N + 1)) → Fin (2 * N + 1) → ℝ := fun v k ↦
    Real.sqrt (gInv v k) * ∑ m : Fin (2 * N + 1),
      skyrmeJacobian (hedgehogOddParam N ξ w) v c m * Real.sqrt (gInv v m) * H_w v m k
  have hD_nhds : ∀ᶠ v in 𝓝 u₀, D_w v = Matrix.diagonal (lam (v 0)) := by
    filter_upwards [hnhds_u₀] with v ⟨hvr, hsin, hcos, _, _, hvξ⟩
    dsimp only [D_w, lam]
    rw [skyrmeJacobian_hedgehogOddParam w hvξ]
    exact metricStrainTensor_hedgehogJacobianOdd_of_inv _
      (fun k ↦ (oddCoordMetricDiag_inv_eq _ _ k).trans (by split_ifs <;> rfl))
      hvr.ne' hsin hcos (hvξ.differentiableAt (by decide))
  have hV_nhds : ∀ᶠ v in 𝓝 u₀, ∀ k : Fin (2 * N + 1),
      V v k = gInv v k * skyrmeJacobian (hedgehogOddParam N ξ w) v c k * H_diag k (v 0) := by
    filter_upwards [hD_nhds, hg_pos_u₀] with v hvD hvpos k
    have hH_off : ∀ m : Fin (2 * N + 1), m ≠ k → H_w v m k = 0 := fun m hm ↦ by
      dsimp only [H_w]; rw [hvD]; exact skyrmeCofactorH_diagonal_ne n (2 * N + 1) _ hm
    have hHk : H_w v k k = H_diag k (v 0) := by dsimp only [H_w, H_diag]; rw [hvD]
    dsimp only [V]
    rw [Finset.sum_eq_single k (fun m _ hm ↦ by rw [hH_off m hm, mul_zero])
      (fun h ↦ (h (Finset.mem_univ k)).elim), hHk]
    have hsq : Real.sqrt (gInv v k) * Real.sqrt (gInv v k) = gInv v k :=
      Real.mul_self_sqrt (inv_pos.mpr (hvpos k)).le
    rw [show Real.sqrt (gInv v k) * (skyrmeJacobian (hedgehogOddParam N ξ w) v c k *
        Real.sqrt (gInv v k) * H_diag k (v 0)) = (Real.sqrt (gInv v k) * Real.sqrt (gInv v k)) *
        skyrmeJacobian (hedgehogOddParam N ξ w) v c k * H_diag k (v 0) by ring, hsq]
  have hP_pos : 0 < ∏ l : Fin (2 * N + 1), oddMetricG u₀ l :=
    Finset.prod_pos fun l _ ↦ hg_pos_u₀.self_of_nhds l
  have hP_diff : DifferentiableAt ℝ (fun v ↦ ∏ l : Fin (2 * N + 1), oddMetricG v l) u₀ :=
    differentiableAt_finset_prod'' Finset.univ (fun l v ↦ oddMetricG v l) u₀ fun l _ ↦
      differentiableAt_oddMetricG_at u₀ l
  have hS_diff : DifferentiableAt ℝ
      (fun v ↦ Real.sqrt (∏ l : Fin (2 * N + 1), oddMetricG v l)) u₀ :=
    (Real.hasDerivAt_sqrt hP_pos.ne').differentiableAt.comp u₀ hP_diff
  have hproj0 : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦ v 0) u₀ :=
    (EuclideanSpace.proj (0 : Fin (2 * N + 1)) :
      EuclideanSpace ℝ (Fin (2 * N + 1)) →L[ℝ] ℝ).differentiableAt
  have hderiv_k : ∀ k : Fin (2 * N + 1),
      fderiv ℝ (fun v ↦ Real.sqrt (∏ l : Fin (2 * N + 1), oddMetricG v l) * V v k) u₀
        (EuclideanSpace.single k 1) =
      deriv (fun t : ℝ ↦ Real.sqrt (∏ l : Fin (2 * N + 1), oddMetricG (oddSlice u₀ k t) l) *
        (gInv (oddSlice u₀ k t) k *
          skyrmeJacobian (hedgehogOddParam N ξ w) (oddSlice u₀ k t) c k *
          H_diag k ((oddSlice u₀ k t) 0))) (u₀ k) := fun k ↦ by
    have hgInv_diff : DifferentiableAt ℝ (fun v ↦ gInv v k) u₀ :=
      (differentiableAt_oddMetricG_at u₀ k).inv (hg_pos_u₀.self_of_nhds k).ne'
    have hJ_diff : DifferentiableAt ℝ
        (fun v ↦ skyrmeJacobian (hedgehogOddParam N ξ w) v c k) u₀ :=
      differentiableAt_skyrmeJacobian_entry_at' (contDiffAt_hedgehogOddParam w (hu0 ▸ hξ)) c k
    have hH_r : DifferentiableAt ℝ (H_diag k) (u₀ 0) := by
      rw [hu0]; exact differentiableAt_skyrmeCofactorH_odd_diag hn1 hnd ξ w hr₀ hξ k
    have hH_diff : DifferentiableAt ℝ (fun v ↦ H_diag k (v 0)) u₀ :=
      DifferentiableAt.comp (g := H_diag k) u₀ hH_r hproj0
    have hV_diff : DifferentiableAt ℝ (fun v ↦ V v k) u₀ :=
      ((hgInv_diff.fun_mul hJ_diff).fun_mul hH_diff).congr_of_eventuallyEq
        (by filter_upwards [hV_nhds] with v hv; exact hv k)
    rw [fderiv_single_eq_deriv_of_diff (hS_diff.fun_mul hV_diff) k]
    have hev : (fun t : ℝ ↦ Real.sqrt (∏ l : Fin (2 * N + 1), oddMetricG (oddSlice u₀ k t) l) *
          V (oddSlice u₀ k t) k) =ᶠ[𝓝 (u₀ k)]
        fun t : ℝ ↦ Real.sqrt (∏ l : Fin (2 * N + 1), oddMetricG (oddSlice u₀ k t) l) *
          (gInv (oddSlice u₀ k t) k *
            skyrmeJacobian (hedgehogOddParam N ξ w) (oddSlice u₀ k t) c k *
            H_diag k ((oddSlice u₀ k t) 0)) := by
      filter_upwards [(differentiable_oddSlice u₀ k).continuous.continuousAt.eventually
        ((oddSlice_self u₀ k).symm ▸ hV_nhds)] with t ht
      rw [ht k]
    exact hev.deriv_eq
  have hHD : (∑ k : Fin (2 * N + 1), ∑ m : Fin (2 * N + 1), H_w u₀ m k * D_w u₀ m k) =
      (Nat.factorial n : ℝ) * (Nat.factorial (2 * N + 1 - n) : ℝ) *
        (MvPolynomial.esymm (Fin (2 * N + 1)) ℝ n).eval (lam r₀) := by
    have hu₀D : D_w u₀ = Matrix.diagonal (lam r₀) := by
      simpa [lam, hu0] using hD_nhds.self_of_nhds
    have hsum_k : (∑ k : Fin (2 * N + 1), ∑ m : Fin (2 * N + 1), H_w u₀ m k * D_w u₀ m k) =
        ∑ k : Fin (2 * N + 1),
          lam r₀ k * skyrmeCofactorH n (2 * N + 1) (Matrix.diagonal (lam r₀)) k k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k (fun m _ hm ↦ by simp [hu₀D, hm])
        (fun h ↦ (h (Finset.mem_univ k)).elim)]
      simp only [H_w, hu₀D, Matrix.diagonal_apply_eq]; ring
    rw [hsum_k, sum_diag_skyrmeCofactorH hn1 hnd (lam r₀)]
  rw [Finset.sum_congr rfl fun k _ ↦ hderiv_k k, hHD]
  dsimp only [u₀, oddPatchVec, gInv, dV]; simp only [mul_assoc]

private lemma radial_slice_factor_eventuallyEq {N : ℕ} {r₀ : ℝ} (θ₀ φ₀ : Fin N → ℝ)
    (hr₀ : 0 < r₀) (hθ₀0 : ∀ h0 : 0 < N, θ₀ ⟨0, h0⟩ ∈ Set.Ioo 0 Real.pi)
    (hθ₀s : ∀ b : Fin (N - 1), θ₀ ⟨b.val + 1, by omega⟩ ∈ Set.Ioo 0 (Real.pi / 2)) :
    let u₀ := oddPatchVec r₀ θ₀ φ₀
    0 < oddMetricAngularFactor θ₀ ∧
      Real.sqrt (∏ l : Fin (2 * N + 1), oddMetricG u₀ l) =
        Real.sqrt (oddMetricAngularFactor θ₀) * r₀ ^ (2 * N) ∧
      (fun t : ℝ ↦ Real.sqrt (∏ l : Fin (2 * N + 1),
          oddMetricG (oddSlice u₀ 0 t) l)) =ᶠ[𝓝 r₀]
        fun t : ℝ ↦ Real.sqrt (oddMetricAngularFactor θ₀) * t ^ (2 * N) := by
  intro u₀
  have hsc := oddPatch_sin_cos_pos hθ₀0 hθ₀s
  have hCθ_pos : 0 < oddMetricAngularFactor θ₀ := by
    refine Finset.prod_pos fun b _ ↦ mul_pos ?_ (pow_pos (hsc.1 b) _)
    by_cases hb0 : b.val = 0
    · simp [hb0]
    · simp only [hb0, ↓reduceIte, mul_one]; exact sq_pos_of_ne_zero (hsc.2 b hb0).ne'
  have hP_slice : ∀ t : ℝ, (∏ l : Fin (2 * N + 1), oddMetricG (oddSlice u₀ 0 t) l) =
      oddMetricAngularFactor θ₀ * (t ^ (2 * N)) ^ 2 := fun t ↦ by
    obtain ⟨h0, hθ, _⟩ := oddSlice_patch_zero r₀ θ₀ φ₀ t
    dsimp only [oddMetricG]; rw [h0, hθ, prod_oddCoordMetricDiag, ← pow_mul,
      show 2 * (2 * N) = (2 * N) * 2 by ring, mul_comm (oddMetricAngularFactor θ₀) _]; rfl
  have hpull : (fun t : ℝ ↦ Real.sqrt (∏ l : Fin (2 * N + 1),
      oddMetricG (oddSlice u₀ 0 t) l)) =ᶠ[𝓝 r₀]
      fun t : ℝ ↦ Real.sqrt (oddMetricAngularFactor θ₀) * t ^ (2 * N) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr₀] with t (ht : 0 < t)
    rw [hP_slice t, Real.sqrt_mul hCθ_pos.le, Real.sqrt_sq (pow_nonneg ht.le _)]
  have hS_u₀ : Real.sqrt (∏ l : Fin (2 * N + 1), oddMetricG u₀ l) =
      Real.sqrt (oddMetricAngularFactor θ₀) * r₀ ^ (2 * N) := by
    have h1 := hpull.eq_of_nhds
    conv_lhs at h1 => rw [← oddPatchVec_zero r₀ θ₀ φ₀, oddSlice_self]
    exact h1
  exact ⟨hCθ_pos, hS_u₀, hpull⟩

/-! ### 3. Radial (`c = 0`) Odd Euler–Lagrange Reduction -/

/-- Radial (`c = 0`) reduction of `covariantProjectedEL` on the odd-dimensional regular patch
`d = 2 * N + 1` for arbitrary `1 ≤ n ≤ 2 * N + 1`. -/
theorem covariantProjectedEL_hedgehogOdd_zero {N n : ℕ}
    (hn1 : 1 ≤ n) (hnd : n ≤ 2 * N + 1) (γ₀ α : ℝ) (W : ℝ → ℝ) (ξ : ℝ → ℝ)
    (w : Fin N → ℤ) {r₀ : ℝ} {θ₀ : Fin N → ℝ} (φ₀ : Fin N → ℝ)
    (hr₀ : 0 < r₀) (hθ₀0 : ∀ h0 : 0 < N, θ₀ ⟨0, h0⟩ ∈ Set.Ioo 0 Real.pi)
    (hθ₀s : ∀ b : Fin (N - 1), θ₀ ⟨b.val + 1, by omega⟩ ∈ Set.Ioo 0 (Real.pi / 2))
    (hξ : ContDiffAt ℝ 2 ξ r₀) (hW : DifferentiableAt ℝ W (Real.cos (ξ r₀))) :
    let u₀ : EuclideanSpace ℝ (Fin (2 * N + 1)) := WithLp.toLp 2 fun k ↦
      if h0 : k.val = 0 then r₀ else if h : k.val < N + 1 then θ₀ ⟨k.val - 1, by omega⟩
      else φ₀ ⟨k.val - (N + 1), by omega⟩
    let x₀ := oddCoordMap N u₀
    let H0 : ℝ → ℝ := fun r ↦ skyrmeCofactorH n (2 * N + 1)
      (Matrix.diagonal (hedgehogStrainEigenvaluesOdd N w (deriv ξ r) (Real.sin (ξ r) / r)))
      0 0
    let lam₀ := hedgehogStrainEigenvaluesOdd N w (deriv ξ r₀) (Real.sin (ξ r₀) / r₀)
    covariantProjectedEL (2 * N + 1) n γ₀ α W (hedgehogChartOdd N ξ w φ₀) x₀ 0 =
      α * (-(1 / r₀ ^ (2 * N)) *
          deriv (fun t : ℝ ↦ t ^ (2 * N) * Real.sin (ξ t) * deriv ξ t * H0 t) r₀ +
        Real.cos (ξ r₀) * (Nat.factorial n : ℝ) * (Nat.factorial (2 * N + 1 - n) : ℝ) *
          (MvPolynomial.esymm (Fin (2 * N + 1)) ℝ n).eval lam₀) -
      γ₀ * (deriv W (Real.cos (ξ r₀)) * Real.sin (ξ r₀) ^ 2) := by
  intro u₀ x₀ H0 lam₀
  have hbr := odd_patch_bridge_apply hn1 hnd γ₀ α W ξ w θ₀ φ₀ hr₀ hθ₀0 hθ₀s hξ 0
  dsimp only at hbr; change _ = _ at hbr ⊢; rw [hbr]
  have hu0 : u₀ 0 = r₀ := oddPatchVec_zero r₀ θ₀ φ₀
  have hzero_k : ∀ k : Fin (2 * N + 1), k ≠ 0 →
      deriv (fun t : ℝ ↦ Real.sqrt (∏ l : Fin (2 * N + 1), oddMetricG (oddSlice u₀ k t) l) *
        ((oddMetricG (oddSlice u₀ k t) k)⁻¹ *
          skyrmeJacobian (hedgehogOddParam N ξ w) (oddSlice u₀ k t) 0 k *
          skyrmeCofactorH n (2 * N + 1) (Matrix.diagonal (hedgehogStrainEigenvaluesOdd N w
            (deriv ξ ((oddSlice u₀ k t) 0))
            (Real.sin (ξ ((oddSlice u₀ k t) 0)) / (oddSlice u₀ k t) 0))) k k)) (u₀ k) = 0 := by
    intro k hk
    have hkval : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
    have hslice_zero : (fun t : ℝ ↦
        Real.sqrt (∏ l : Fin (2 * N + 1), oddMetricG (oddSlice u₀ k t) l) *
          ((oddMetricG (oddSlice u₀ k t) k)⁻¹ *
            skyrmeJacobian (hedgehogOddParam N ξ w) (oddSlice u₀ k t) 0 k *
            skyrmeCofactorH n (2 * N + 1) (Matrix.diagonal (hedgehogStrainEigenvaluesOdd N w
              (deriv ξ ((oddSlice u₀ k t) 0))
              (Real.sin (ξ ((oddSlice u₀ k t) 0)) / (oddSlice u₀ k t) 0))) k k)) =
        fun _ ↦ (0 : ℝ) := by
      ext t
      have h0_upd : (oddSlice u₀ k t) 0 = r₀ := by
        rw [oddSlice, WithLp.ofLp_toLp, Function.update_of_ne (Fin.ne_of_val_ne hkval).symm, hu0]
      have hJ : skyrmeJacobian (hedgehogOddParam N ξ w) (oddSlice u₀ k t) 0 k = 0 := by
        rw [skyrmeJacobian_hedgehogOddParam w (h0_upd.symm ▸ hξ), hedgehogJacobianOdd_apply,
          hedgehogFieldOddTangent_pos _ _ _ _ _ hkval, WithLp.ofLp_toLp, Fin.cons_zero]
      rw [hJ, mul_zero, zero_mul, mul_zero]
    rw [hslice_zero, deriv_const]
  rw [Finset.sum_eq_single (0 : Fin (2 * N + 1)) (fun k _ hk ↦ hzero_k k hk)
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  obtain ⟨hCθ_pos, hS_u₀, hpull⟩ := radial_slice_factor_eventuallyEq θ₀ φ₀ hr₀ hθ₀0 hθ₀s
  have hξ_ev : ∀ᶠ t in 𝓝 r₀, ContDiffAt ℝ 2 ξ t := hξ.eventually (by decide)
  have hslice_prod : (fun t : ℝ ↦
        Real.sqrt (∏ l : Fin (2 * N + 1), oddMetricG (oddSlice u₀ 0 t) l) *
        ((oddMetricG (oddSlice u₀ 0 t) 0)⁻¹ *
          skyrmeJacobian (hedgehogOddParam N ξ w) (oddSlice u₀ 0 t) 0 0 *
          skyrmeCofactorH n (2 * N + 1) (Matrix.diagonal (hedgehogStrainEigenvaluesOdd N w
            (deriv ξ ((oddSlice u₀ 0 t) 0))
            (Real.sin (ξ ((oddSlice u₀ 0 t) 0)) / (oddSlice u₀ 0 t) 0))) 0 0)) =ᶠ[𝓝 r₀]
      fun t : ℝ ↦ -(Real.sqrt (oddMetricAngularFactor θ₀) *
        (t ^ (2 * N) * Real.sin (ξ t) * deriv ξ t * H0 t)) := by
    filter_upwards [hpull, hξ_ev] with t ht_sqrt htξ
    obtain ⟨ht0, hθ_upd, hφ_upd⟩ := oddSlice_patch_zero r₀ θ₀ φ₀ t
    rw [ht_sqrt, skyrmeJacobian_hedgehogOddParam w (ht0.symm ▸ htξ), ht0, hθ_upd, hφ_upd]
    rw [oddMetricG, ht0, Geometry.Polyspherical.polysphericalMetricOddDiag_apply_zero,
      inv_one, one_mul, hedgehogJacobianOdd_apply,
      hedgehogFieldOddTangent_zero w (htξ.differentiableAt (by decide)) θ₀ φ₀ rfl,
      WithLp.ofLp_toLp, Fin.cons_zero]
    dsimp only [H0]; ring
  have hderiv_eq : (Real.sqrt (∏ l : Fin (2 * N + 1), oddMetricG u₀ l))⁻¹ *
      deriv (fun t : ℝ ↦ Real.sqrt (∏ l : Fin (2 * N + 1), oddMetricG (oddSlice u₀ 0 t) l) *
        ((oddMetricG (oddSlice u₀ 0 t) 0)⁻¹ *
          skyrmeJacobian (hedgehogOddParam N ξ w) (oddSlice u₀ 0 t) 0 0 *
          skyrmeCofactorH n (2 * N + 1) (Matrix.diagonal (hedgehogStrainEigenvaluesOdd N w
            (deriv ξ ((oddSlice u₀ 0 t) 0))
            (Real.sin (ξ ((oddSlice u₀ 0 t) 0)) / (oddSlice u₀ 0 t) 0))) 0 0)) (u₀ 0) =
      -(1 / r₀ ^ (2 * N)) *
        deriv (fun t : ℝ ↦ t ^ (2 * N) * Real.sin (ξ t) * deriv ξ t * H0 t) r₀ := by
    rw [hu0, hS_u₀, hslice_prod.deriv_eq, deriv.fun_neg, deriv_const_mul_field]
    have hCne : Real.sqrt (oddMetricAngularFactor θ₀) ≠ 0 := (Real.sqrt_pos.mpr hCθ_pos).ne'
    field_simp [hCne, pow_ne_zero (2 * N) hr₀.ne']
  have hF0 : hedgehogOddParam N ξ w u₀ 0 = Real.cos (ξ r₀) := by
    simp [hedgehogOddParam_apply_zero, hu0]
  have hpot : (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (2 * N + 2)) ↦ W (z 0))
        (hedgehogOddParam N ξ w u₀) (EuclideanSpace.single 0 1) -
        hedgehogOddParam N ξ w u₀ 0 * ∑ b : Fin (2 * N + 2),
          hedgehogOddParam N ξ w u₀ b *
            fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (2 * N + 2)) ↦ W (z 0))
              (hedgehogOddParam N ξ w u₀) (EuclideanSpace.single b 1)) =
      deriv W (Real.cos (ξ r₀)) * Real.sin (ξ r₀) ^ 2 := by
    have hW' : DifferentiableAt ℝ W (hedgehogOddParam N ξ w u₀ 0) := hF0 ▸ hW
    rw [radialPotential_fderiv_apply W hW' 0, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      radialPotential_projection_sum W hW', hF0]
    linear_combination -deriv W (Real.cos (ξ r₀)) * Real.sin_sq_add_cos_sq (ξ r₀)
  rw [hderiv_eq, hpot, hF0]

/-! ### 4. First Submodel Odd Reduction (`n = 2 * N + 1`, `α = 2 * γd / (2 * N)!`) -/

private def oddUnitIndex (N : ℕ) (b : Fin (2 * N + 1)) : Fin (N + 1) :=
  if h0 : b.val = 0 then 0
  else have := b.isLt; (⟨(b.val - 1) / 2, by omega⟩ : Fin N).succ

private def oddUnitAzimFactor (N : ℕ) (w : Fin N → ℤ) (φ : Fin N → ℝ)
    (b : Fin (2 * N + 1)) : ℝ :=
  if h0 : b.val = 0 then 1
  else
    have := b.isLt
    let i : Fin N := ⟨(b.val - 1) / 2, by omega⟩
    if (b.val - 1) % 2 = 0 then Real.cos ((w i : ℝ) * φ i) else Real.sin ((w i : ℝ) * φ i)

private lemma hedgehogUnitVecOdd_apply_eq (N : ℕ) (w : Fin N → ℤ) (θ φ : Fin N → ℝ)
    (b : Fin (2 * N + 1)) :
    hedgehogUnitVecOdd N w θ φ b =
      hypersphericalDirection N θ (oddUnitIndex N b) * oddUnitAzimFactor N w φ b := by
  rw [hedgehogUnitVecOdd_def]
  have hb := b.isLt
  by_cases hb0 : b.val = 0
  · rw [show b = 0 from Fin.ext hb0, polysphericalOdd_apply_zero, one_mul,
      polysphericalCosineOdd_def]
    simp [oddUnitIndex, oddUnitAzimFactor]
  · simp only [oddUnitIndex, oddUnitAzimFactor, hb0, ↓reduceDIte]
    set i : Fin N := ⟨(b.val - 1) / 2, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one (b.val - 1) with hpar | hpar
    · conv_lhs => rw [show b = ⟨2 * i.val + 1, by omega⟩ from Fin.ext (by dsimp [i]; omega)]
      rw [polysphericalOdd_apply_even, one_mul, polysphericalCosineOdd_def, hpar]; simp
    · conv_lhs => rw [show b = ⟨2 * i.val + 2, by omega⟩ from Fin.ext (by dsimp [i]; omega)]
      rw [polysphericalOdd_apply_odd, one_mul, polysphericalCosineOdd_def, hpar]; simp

private lemma prod_fin_two_mul_add_one {N : ℕ} (f : Fin (2 * N + 1) → ℝ) :
    (∏ j : Fin (2 * N + 1), f j) =
      f 0 * (∏ a : Fin N, f ⟨a.val + 1, by omega⟩) *
        (∏ i : Fin N, f ⟨i.val + (N + 1), by omega⟩) := by
  let e : Fin (2 * N + 1) ≃ Fin ((N + 1) + N) := finCongr (by omega)
  have he := Fintype.prod_equiv e f (fun k ↦ f ⟨k.val, by omega⟩) fun _ ↦ rfl
  rw [he, Fin.prod_univ_add, Fin.prod_univ_succ]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl rfl)
    (Finset.prod_congr rfl fun i _ ↦ congrArg f (Fin.ext (by dsimp; omega)))

private lemma sum_fin_two_mul_add_one {N : ℕ} (f : Fin (2 * N + 1) → ℝ) :
    (∑ j : Fin (2 * N + 1), f j) =
      f 0 + (∑ a : Fin N, f ⟨a.val + 1, by omega⟩) +
        (∑ i : Fin N, f ⟨i.val + (N + 1), by omega⟩) := by
  let e : Fin (2 * N + 1) ≃ Fin ((N + 1) + N) := finCongr (by omega)
  have he := Fintype.sum_equiv e f (fun k ↦ f ⟨k.val, by omega⟩) fun _ ↦ rfl
  rw [he, Fin.sum_univ_add, Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl rfl)
    (Finset.sum_congr rfl fun i _ ↦ congrArg f (Fin.ext (by dsimp; omega)))

private lemma prod_erase_eq_prod_update_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) (k : ι) :
    (∏ j ∈ Finset.univ.erase k, f j) = ∏ j : ι, Function.update f k 1 j := by
  rw [← Finset.mul_prod_erase Finset.univ (Function.update f k 1) (Finset.mem_univ k),
    Function.update_self, one_mul]
  exact Finset.prod_congr rfl fun j hj ↦
    (Function.update_of_ne (Finset.mem_erase.mp hj).1 1 f).symm

private lemma skyrmeCofactorH_top_odd_formulas {N : ℕ} (w : Fin N → ℤ) (xiDeriv sinDivR : ℝ) :
    let lam := hedgehogStrainEigenvaluesOdd N w xiDeriv sinDivR
    let H := fun k : Fin (2 * N + 1) ↦
      skyrmeCofactorH (2 * N + 1) (2 * N + 1) (Matrix.diagonal lam) k k
    let B : ℝ := ∏ j : Fin N, (w j : ℝ)
    (H 0 = (Nat.factorial (2 * N) : ℝ) * B ^ 2 * sinDivR ^ (2 * (2 * N))) ∧
    ((MvPolynomial.esymm (Fin (2 * N + 1)) ℝ (2 * N + 1)).eval lam =
      xiDeriv ^ 2 * B ^ 2 * sinDivR ^ (2 * (2 * N))) ∧
    (∀ a : Fin N, H ⟨a.val + 1, by omega⟩ =
      (Nat.factorial (2 * N) : ℝ) * xiDeriv ^ 2 * B ^ 2 * sinDivR ^ (2 * (2 * N - 1))) ∧
    (∀ i : Fin N, (w i : ℝ) ^ 2 * H ⟨i.val + (N + 1), by omega⟩ =
      (Nat.factorial (2 * N) : ℝ) * xiDeriv ^ 2 * B ^ 2 * sinDivR ^ (2 * (2 * N - 1))) := by
  intro lam H B
  have hB2 : (∏ j : Fin N, (w j : ℝ) ^ 2) = B ^ 2 := by dsimp only [B]; rw [Finset.prod_pow]
  have hlam0 : lam 0 = xiDeriv ^ 2 := by simp [lam]
  have hlam_pol : ∀ a : Fin N, lam ⟨a.val + 1, by omega⟩ = sinDivR ^ 2 := fun a ↦ by
    have ha := a.isLt; simp [lam, show a.val + 1 < N + 1 by omega]
  have hlam_az : ∀ i : Fin N, lam ⟨i.val + (N + 1), by omega⟩ = (w i : ℝ) ^ 2 * sinDivR ^ 2 :=
    fun i ↦ by have hi := i.isLt; simp [lam, show ¬ i.val + (N + 1) < N + 1 by omega]
  have h_upd_pol : ∀ (k : Fin (2 * N + 1)), (∀ a : Fin N, k.val ≠ a.val + 1) →
      (∏ a : Fin N, Function.update lam k 1 ⟨a.val + 1, by omega⟩) = sinDivR ^ (2 * N) :=
    fun k hk ↦ by
      have heq : (∏ a : Fin N, Function.update lam k 1 ⟨a.val + 1, by omega⟩) =
          ∏ _ : Fin N, sinDivR ^ 2 := Finset.prod_congr rfl fun a _ ↦ by
        rw [Function.update_of_ne (Fin.ne_of_val_ne (Ne.symm (hk a))), hlam_pol]
      rw [heq, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have h_upd_az : ∀ (k : Fin (2 * N + 1)), (∀ i : Fin N, k.val ≠ i.val + (N + 1)) →
      (∏ i : Fin N, Function.update lam k 1 ⟨i.val + (N + 1), by omega⟩) =
        B ^ 2 * sinDivR ^ (2 * N) := fun k hk ↦ by
    have heq : (∏ i : Fin N, Function.update lam k 1 ⟨i.val + (N + 1), by omega⟩) =
        ∏ i : Fin N, ((w i : ℝ) ^ 2 * sinDivR ^ 2) := Finset.prod_congr rfl fun i _ ↦ by
      rw [Function.update_of_ne (Fin.ne_of_val_ne (Ne.symm (hk i))), hlam_az]
    rw [heq, Finset.prod_mul_distrib, hB2, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul]
  have hH_formula : ∀ k : Fin (2 * N + 1),
      H k = (Nat.factorial (2 * N) : ℝ) * ∏ j : Fin (2 * N + 1), Function.update lam k 1 j :=
    fun k ↦ by
      dsimp only [H]
      rw [skyrmeCofactorH_diagonal (by omega) le_rfl lam k k,
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Nat.sub_self, Nat.factorial_zero,
        Nat.cast_one, mul_one, esymm_pred_update_zero, prod_erase_eq_prod_update_one,
        show 2 * N + 1 - 1 = 2 * N by omega]
  have h0 : H 0 = (Nat.factorial (2 * N) : ℝ) * B ^ 2 * sinDivR ^ (2 * (2 * N)) := by
    rw [hH_formula 0, prod_fin_two_mul_add_one, Function.update_self, one_mul,
      h_upd_pol 0 (fun a ↦ by dsimp; omega), h_upd_az 0 (fun i ↦ by dsimp; omega),
      show 2 * (2 * N) = 2 * N + 2 * N by omega, pow_add]; ring
  have he : (MvPolynomial.esymm (Fin (2 * N + 1)) ℝ (2 * N + 1)).eval lam =
      xiDeriv ^ 2 * B ^ 2 * sinDivR ^ (2 * (2 * N)) := by
    have hpow : (Finset.univ : Finset (Fin (2 * N + 1))).powersetCard (2 * N + 1) =
        {Finset.univ} := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.powersetCard_self (Finset.univ : Finset (Fin (2 * N + 1)))
    rw [MvPolynomial.esymm, map_sum, hpow, Finset.sum_singleton, map_prod]
    simp_rw [MvPolynomial.eval_X]
    rw [prod_fin_two_mul_add_one, hlam0]
    simp_rw [hlam_pol, hlam_az, Finset.prod_mul_distrib, hB2, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul]
    rw [show 2 * (2 * N) = 2 * N + 2 * N by omega, pow_add]; ring
  have hpol : ∀ a : Fin N, H ⟨a.val + 1, by omega⟩ =
      (Nat.factorial (2 * N) : ℝ) * xiDeriv ^ 2 * B ^ 2 * sinDivR ^ (2 * (2 * N - 1)) := by
    intro a
    have hN : 1 ≤ N := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) a.isLt)
    let k : Fin (2 * N + 1) := ⟨a.val + 1, by omega⟩
    rw [hH_formula k, prod_fin_two_mul_add_one,
      Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [k]; omega)), hlam0,
      h_upd_az k (fun i ↦ by have := a.isLt; dsimp [k]; omega)]
    have hp1 : (∏ a' : Fin N, Function.update lam k 1 ⟨a'.val + 1, by omega⟩) =
        sinDivR ^ (2 * (N - 1)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
        show (⟨a.val + 1, by omega⟩ : Fin (2 * N + 1)) = k from rfl,
        Function.update_self, one_mul]
      have hconst : (∏ a' ∈ Finset.univ.erase a,
            Function.update lam k 1 ⟨a'.val + 1, by omega⟩) =
          ∏ _ ∈ Finset.univ.erase a, sinDivR ^ 2 := Finset.prod_congr rfl fun a' ha' ↦ by
        rw [Function.update_of_ne (fun h ↦ (Finset.mem_erase.mp ha').1
          (Fin.ext (by have hv := congrArg Fin.val h; dsimp [k] at hv; omega))), hlam_pol]
      rw [hconst, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin, ← pow_mul]
    rw [hp1, show xiDeriv ^ 2 * sinDivR ^ (2 * (N - 1)) * (B ^ 2 * sinDivR ^ (2 * N)) =
        xiDeriv ^ 2 * B ^ 2 * (sinDivR ^ (2 * (N - 1)) * sinDivR ^ (2 * N)) by ring,
      ← pow_add, show 2 * (N - 1) + 2 * N = 2 * (2 * N - 1) by omega]; ring
  have haz : ∀ i : Fin N, (w i : ℝ) ^ 2 * H ⟨i.val + (N + 1), by omega⟩ =
      (Nat.factorial (2 * N) : ℝ) * xiDeriv ^ 2 * B ^ 2 * sinDivR ^ (2 * (2 * N - 1)) := by
    intro i
    have hN : 1 ≤ N := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
    let k : Fin (2 * N + 1) := ⟨i.val + (N + 1), by omega⟩
    rw [hH_formula k, prod_fin_two_mul_add_one,
      Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [k]; omega)), hlam0,
      h_upd_pol k (fun a ↦ by have := a.isLt; dsimp [k]; omega)]
    have hp2 : (∏ i' : Fin N, Function.update lam k 1 ⟨i'.val + (N + 1), by omega⟩) =
        (∏ i' ∈ Finset.univ.erase i, (w i' : ℝ) ^ 2) * sinDivR ^ (2 * (N - 1)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        show (⟨i.val + (N + 1), by omega⟩ : Fin (2 * N + 1)) = k from rfl,
        Function.update_self, one_mul]
      have hmul : (∏ i' ∈ Finset.univ.erase i,
            Function.update lam k 1 ⟨i'.val + (N + 1), by omega⟩) =
          ∏ i' ∈ Finset.univ.erase i, ((w i' : ℝ) ^ 2 * sinDivR ^ 2) :=
        Finset.prod_congr rfl fun i' hi' ↦ by
          rw [Function.update_of_ne (fun h ↦ (Finset.mem_erase.mp hi').1
            (Fin.ext (by have hv := congrArg Fin.val h; dsimp [k] at hv; omega))), hlam_az]
      rw [hmul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem
        (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, ← pow_mul]
    rw [hp2]
    have hB_erase : (w i : ℝ) ^ 2 * (∏ i' ∈ Finset.univ.erase i, (w i' : ℝ) ^ 2) = B ^ 2 := by
      rw [← hB2, Finset.mul_prod_erase Finset.univ (fun j : Fin N ↦ (w j : ℝ) ^ 2)
        (Finset.mem_univ i)]
    rw [show (w i : ℝ) ^ 2 * ((Nat.factorial (2 * N) : ℝ) * (xiDeriv ^ 2 * sinDivR ^ (2 * N) *
          ((∏ i' ∈ Finset.univ.erase i, (w i' : ℝ) ^ 2) * sinDivR ^ (2 * (N - 1))))) =
        (Nat.factorial (2 * N) : ℝ) * xiDeriv ^ 2 *
          ((w i : ℝ) ^ 2 * (∏ i' ∈ Finset.univ.erase i, (w i' : ℝ) ^ 2)) *
          (sinDivR ^ (2 * N) * sinDivR ^ (2 * (N - 1))) by ring,
      hB_erase, ← pow_add, show 2 * N + 2 * (N - 1) = 2 * (2 * N - 1) by omega]
  exact ⟨h0, he, hpol, haz⟩

/-- Reduction of the radial (`c = 0`) covariant Euler–Lagrange equation for the first BPS Skyrme
submodel in odd spatial dimension `2 * N + 1` (`n = 2 * N + 1`, `α = 2 * γd / (2 * N)!`) to
`firstSubmodelRadialEL`. -/
theorem covariantProjectedEL_firstSubmodel_odd_zero {N : ℕ}
    (γ₀ γd : ℝ) (W : ℝ → ℝ) (ξ : ℝ → ℝ)
    (w : Fin N → ℤ) {r₀ : ℝ} {θ₀ : Fin N → ℝ} (φ₀ : Fin N → ℝ)
    (hr₀ : 0 < r₀) (hθ₀0 : ∀ h0 : 0 < N, θ₀ ⟨0, h0⟩ ∈ Set.Ioo 0 Real.pi)
    (hθ₀s : ∀ b : Fin (N - 1), θ₀ ⟨b.val + 1, by omega⟩ ∈ Set.Ioo 0 (Real.pi / 2))
    (hξ : ContDiffAt ℝ 2 ξ r₀) (hW : DifferentiableAt ℝ W (Real.cos (ξ r₀))) :
    let u₀ : EuclideanSpace ℝ (Fin (2 * N + 1)) := WithLp.toLp 2 fun k ↦
      if h0 : k.val = 0 then r₀ else if h : k.val < N + 1 then θ₀ ⟨k.val - 1, by omega⟩
      else φ₀ ⟨k.val - (N + 1), by omega⟩
    let x₀ := oddCoordMap N u₀
    covariantProjectedEL (2 * N + 1) (2 * N + 1) γ₀
        (2 * γd / (Nat.factorial (2 * N) : ℝ)) W (hedgehogChartOdd N ξ w φ₀) x₀ 0 =
      firstSubmodelRadialEL (2 * N + 1) (∏ j : Fin N, (w j : ℝ)) γ₀ γd
        (fun θ ↦ W (Real.cos θ)) ξ r₀ := by
  intro u₀ x₀
  have hel := covariantProjectedEL_hedgehogOdd_zero (N := N) (n := 2 * N + 1) (by omega) le_rfl
    γ₀ (2 * γd / (Nat.factorial (2 * N) : ℝ)) W ξ w φ₀ hr₀ hθ₀0 hθ₀s hξ hW
  dsimp only at hel; rw [hel, firstSubmodelRadialEL_def]
  have hH0 : ∀ r : ℝ, skyrmeCofactorH (2 * N + 1) (2 * N + 1) (Matrix.diagonal
        (hedgehogStrainEigenvaluesOdd N w (deriv ξ r) (Real.sin (ξ r) / r))) 0 0 =
      (Nat.factorial (2 * N) : ℝ) * (∏ j : Fin N, (w j : ℝ)) ^ 2 *
        (Real.sin (ξ r) / r) ^ (2 * (2 * N)) :=
    fun r ↦ (skyrmeCofactorH_top_odd_formulas w (deriv ξ r) (Real.sin (ξ r) / r)).1
  have he : (MvPolynomial.esymm (Fin (2 * N + 1)) ℝ (2 * N + 1)).eval
        (hedgehogStrainEigenvaluesOdd N w (deriv ξ r₀) (Real.sin (ξ r₀) / r₀)) =
      deriv ξ r₀ ^ 2 * (∏ j : Fin N, (w j : ℝ)) ^ 2 *
        (Real.sin (ξ r₀) / r₀) ^ (2 * (2 * N)) :=
    (skyrmeCofactorH_top_odd_formulas w (deriv ξ r₀) (Real.sin (ξ r₀) / r₀)).2.1
  have hV : deriv (fun θ ↦ W (Real.cos θ)) (ξ r₀) =
      deriv W (Real.cos (ξ r₀)) * (-Real.sin (ξ r₀)) :=
    (hW.hasDerivAt.comp (ξ r₀) (Real.hasDerivAt_cos (ξ r₀))).deriv
  simp_rw [hH0]; rw [he, hV, show 2 * N + 1 - 1 = 2 * N by omega, Nat.sub_self,
    Nat.factorial_zero, Nat.cast_one]
  ring

private lemma polar_slice_deriv_odd {N : ℕ} {n : ℕ} (ξ : ℝ → ℝ) (w : Fin N → ℤ)
    {r₀ : ℝ} (θ₀ φ₀ : Fin N → ℝ) (hr₀ : 0 < r₀)
    (hsin : ∀ a : Fin N, Real.sin (θ₀ a) ≠ 0)
    (hcos : ∀ a : Fin N, a.val ≠ 0 → Real.cos (θ₀ a) ≠ 0)
    (hθ₀0 : ∀ h0 : 0 < N, θ₀ ⟨0, h0⟩ ∈ Set.Ioo 0 Real.pi)
    (hθ₀s : ∀ b : Fin (N - 1), θ₀ ⟨b.val + 1, by omega⟩ ∈ Set.Ioo 0 (Real.pi / 2))
    (hξ : ContDiffAt ℝ 2 ξ r₀) (H_pol : ℝ)
    (hH_eq : ∀ a : Fin N, skyrmeCofactorH n (2 * N + 1) (Matrix.diagonal
        (hedgehogStrainEigenvaluesOdd N w (deriv ξ r₀) (Real.sin (ξ r₀) / r₀)))
        ⟨a.val + 1, by omega⟩ ⟨a.val + 1, by omega⟩ = H_pol)
    (b : Fin (2 * N + 1)) (a₀ : Fin N) :
    let u₀ := oddPatchVec r₀ θ₀ φ₀
    let k : Fin (2 * N + 1) := ⟨a₀.val + 1, by omega⟩
    let κ : ℕ := 2 * N - 2 * a₀.val - 1
    let e : ℕ := if a₀.val = 0 then 0 else 1
    let gPolar : ℝ := ∏ d : Fin N with d.val < a₀.val, Real.sin (θ₀ d) ^ 2
    (Real.sqrt (∏ l : Fin (2 * N + 1), oddMetricG u₀ l))⁻¹ *
        deriv (fun t : ℝ ↦ Real.sqrt (∏ l : Fin (2 * N + 1), oddMetricG (oddSlice u₀ k t) l) *
          ((oddMetricG (oddSlice u₀ k t) k)⁻¹ *
            skyrmeJacobian (hedgehogOddParam N ξ w) (oddSlice u₀ k t) b.succ k *
            skyrmeCofactorH n (2 * N + 1) (Matrix.diagonal (hedgehogStrainEigenvaluesOdd N w
              (deriv ξ ((oddSlice u₀ k t) 0))
              (Real.sin (ξ ((oddSlice u₀ k t) 0)) / (oddSlice u₀ k t) 0))) k k)) (u₀ k) =
      Real.sin (ξ r₀) * H_pol / r₀ ^ 2 * oddUnitAzimFactor N w φ₀ b *
        ((gPolar)⁻¹ * (Real.cos (θ₀ a₀) ^ e * Real.sin (θ₀ a₀) ^ κ)⁻¹ *
          deriv (fun t : ℝ ↦ (Real.cos t ^ e * Real.sin t ^ κ) *
            deriv (fun s : ℝ ↦ hypersphericalDirection N (Function.update θ₀ a₀ s)
              (oddUnitIndex N b)) t) (θ₀ a₀)) := by
  intro u₀ k κ e gPolar
  have ha₀_lt := a₀.isLt
  have huk : u₀ k = θ₀ a₀ := oddPatchVec_polar r₀ θ₀ φ₀ a₀
  let eFn : Fin N → ℕ := fun c ↦ if c.val = 0 then 0 else 1
  let kFn : Fin N → ℕ := fun c ↦ 2 * N - 2 * c.val - 1
  let C_rest : ℝ := r₀ ^ (2 * (2 * N)) * ∏ d ∈ Finset.univ.erase a₀,
    (Real.cos (θ₀ d) ^ (2 * eFn d) * Real.sin (θ₀ d) ^ (2 * kFn d))
  have hsc := oddPatch_sin_cos_pos hθ₀0 hθ₀s
  have hC_pos : 0 < C_rest := by
    refine mul_pos (pow_pos hr₀ _) (Finset.prod_pos fun d _ ↦ mul_pos ?_ (pow_pos (hsc.1 d) _))
    by_cases hd0 : d.val = 0
    · simp [eFn, hd0]
    · simp only [eFn, hd0, ↓reduceIte, mul_one]; exact sq_pos_of_ne_zero (hcos d hd0)
  have hP_slice : ∀ t : ℝ,
      (∏ l : Fin (2 * N + 1), oddMetricG (oddSlice u₀ k t) l) =
        C_rest * (Real.cos t ^ (2 * e) * Real.sin t ^ (2 * κ)) := fun t ↦ by
    obtain ⟨h0_upd, hθ_upd, _⟩ := oddSlice_patch_polar r₀ θ₀ φ₀ a₀ t
    dsimp only [oddMetricG]; rw [h0_upd, hθ_upd, prod_oddCoordMetricDiag]
    rw [← Finset.mul_prod_erase Finset.univ (fun b : Fin N ↦
        Real.cos (Function.update θ₀ a₀ t b) ^ (2 * eFn b) *
          Real.sin (Function.update θ₀ a₀ t b) ^ (2 * kFn b)) (Finset.mem_univ a₀),
      Function.update_self]
    have hprod_rest : (∏ d ∈ Finset.univ.erase a₀,
          Real.cos (Function.update θ₀ a₀ t d) ^ (2 * eFn d) *
            Real.sin (Function.update θ₀ a₀ t d) ^ (2 * kFn d)) =
        ∏ d ∈ Finset.univ.erase a₀,
          Real.cos (θ₀ d) ^ (2 * eFn d) * Real.sin (θ₀ d) ^ (2 * kFn d) :=
      Finset.prod_congr rfl fun d hd ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hd).1]
    rw [hprod_rest]; dsimp only [C_rest, e, κ, eFn, kFn]; ring
  let aFun : ℝ → ℝ := if a₀.val = 0 then fun _ ↦ 1 else Real.cos
  have haFun_cont : ContinuousAt aFun (θ₀ a₀) := by
    by_cases h0 : a₀.val = 0
    · simp only [aFun, h0, ↓reduceIte]; exact continuousAt_const
    · simp only [aFun, h0, ↓reduceIte]; exact Real.continuous_cos.continuousAt
  have haFun_ne : aFun (θ₀ a₀) ≠ 0 := by
    by_cases h0 : a₀.val = 0
    · simp only [aFun, h0, ↓reduceIte]; exact one_ne_zero
    · simp only [aFun, h0, ↓reduceIte]; exact hcos a₀ h0
  have haFun_pow : ∀ (m : ℕ) (t : ℝ), aFun t ^ (m * e) = Real.cos t ^ (m * e) := fun m t ↦ by
    by_cases h0 : a₀.val = 0
    · simp only [e, h0, ↓reduceIte, mul_zero, pow_zero]
    · simp only [aFun, h0, ↓reduceIte]
  obtain ⟨c₀, hc₀, hpull⟩ := sqrt_const_mul_pow_even_eventuallyEq hC_pos haFun_cont
    Real.continuous_sin.continuousAt haFun_ne (hsin a₀) (e := e) (k := κ)
  have hf_eq : (fun t : ℝ ↦
        Real.sqrt (∏ l : Fin (2 * N + 1), oddMetricG (oddSlice u₀ k t) l)) =ᶠ[𝓝 (θ₀ a₀)]
      fun t : ℝ ↦ c₀ * (Real.cos t ^ e * Real.sin t ^ κ) := by
    filter_upwards [hpull] with t ht
    rw [hP_slice t, ← haFun_pow 2 t, ht,
      show aFun t ^ e = Real.cos t ^ e by simpa only [one_mul] using haFun_pow 1 t]
  have hslice_eq : ∀ t : ℝ,
      ((oddMetricG (oddSlice u₀ k t) k)⁻¹ *
        skyrmeJacobian (hedgehogOddParam N ξ w) (oddSlice u₀ k t) b.succ k *
        skyrmeCofactorH n (2 * N + 1) (Matrix.diagonal (hedgehogStrainEigenvaluesOdd N w
          (deriv ξ ((oddSlice u₀ k t) 0))
          (Real.sin (ξ ((oddSlice u₀ k t) 0)) / (oddSlice u₀ k t) 0))) k k) =
      (Real.sin (ξ r₀) * H_pol / r₀ ^ 2 * oddUnitAzimFactor N w φ₀ b * (gPolar)⁻¹) *
        deriv (fun s : ℝ ↦ hypersphericalDirection N (Function.update θ₀ a₀ s)
          (oddUnitIndex N b)) t := fun t ↦ by
    obtain ⟨h0_upd, hθ_upd, hφ_upd⟩ := oddSlice_patch_polar r₀ θ₀ φ₀ a₀ t
    have hg_k : oddMetricG (oddSlice u₀ k t) k = r₀ ^ 2 * gPolar := by
      dsimp only [oddMetricG, k]
      rw [h0_upd, hθ_upd, Geometry.Polyspherical.polysphericalMetricOddDiag_apply_polar]
      congr 1; refine Finset.prod_congr rfl fun c hc ↦ ?_
      rw [Function.update_of_ne (Fin.ne_of_val_ne (Finset.mem_filter.mp hc).2.ne)]
    have hdiff_unit : DifferentiableAt ℝ
        (fun s ↦ hedgehogUnitVecOdd N w (Function.update θ₀ a₀ s) φ₀) t := by
      have heq : (fun s ↦ hedgehogUnitVecOdd N w (Function.update θ₀ a₀ s) φ₀) =
          fun s ↦ hedgehogUnitVecOdd N w (fun a ↦ oddSlice u₀ k s ⟨a.val + 1, by omega⟩)
            (fun i ↦ oddSlice u₀ k s ⟨i.val + (N + 1), by omega⟩) :=
        funext fun s ↦ by
          obtain ⟨_, hθ_s, hφ_s⟩ := oddSlice_patch_polar r₀ θ₀ φ₀ a₀ s; rw [hθ_s, hφ_s]
      rw [heq]; exact differentiable_hedgehogUnitVecOdd_slice w u₀ k t
    have hJ : skyrmeJacobian (hedgehogOddParam N ξ w) (oddSlice u₀ k t) b.succ k =
        Real.sin (ξ r₀) * oddUnitAzimFactor N w φ₀ b *
          deriv (fun s ↦ hypersphericalDirection N (Function.update θ₀ a₀ s)
            (oddUnitIndex N b)) t := by
      rw [skyrmeJacobian_hedgehogOddParam w (h0_upd.symm ▸ hξ), h0_upd, hθ_upd, hφ_upd,
        hedgehogJacobianOdd_apply, hedgehogFieldOddTangent_pos _ _ _ _ _ (by dsimp [k]; omega),
        WithLp.ofLp_toLp, Fin.cons_succ, hedgehogUnitVecOddTangent_def]
      have hk_eq : (⟨k.val - 1, by dsimp [k]; omega⟩ : Fin N) = a₀ := Fin.ext rfl
      simp only [show k.val ≠ 0 by dsimp [k]; omega, show k.val < N + 1 by dsimp [k]; omega,
        ↓reduceDIte, hk_eq, Function.update_self]
      have hupd_eq : (fun s ↦ hedgehogUnitVecOdd N w
            (Function.update (Function.update θ₀ a₀ t) a₀ s) φ₀) =
          fun s ↦ hedgehogUnitVecOdd N w (Function.update θ₀ a₀ s) φ₀ :=
        funext fun s ↦ congrArg (fun θ ↦ hedgehogUnitVecOdd N w θ φ₀)
          (funext fun a ↦ by by_cases ha : a = a₀ <;> simp [ha])
      rw [hupd_eq, deriv_apply_euclideanSpace _ hdiff_unit b]
      have hcomp : (fun s ↦ hedgehogUnitVecOdd N w (Function.update θ₀ a₀ s) φ₀ b) =
          fun s ↦ hypersphericalDirection N (Function.update θ₀ a₀ s) (oddUnitIndex N b) *
            oddUnitAzimFactor N w φ₀ b := funext fun s ↦ hedgehogUnitVecOdd_apply_eq N w _ φ₀ b
      rw [hcomp, deriv_mul_const_field]; ring
    rw [hg_k, h0_upd, hH_eq a₀, hJ, mul_inv]; ring
  rw [huk]
  have hinv_deriv := inv_mul_deriv_mul_eventuallyEq (X := fun t ↦
      (oddMetricG (oddSlice u₀ k t) k)⁻¹ *
        skyrmeJacobian (hedgehogOddParam N ξ w) (oddSlice u₀ k t) b.succ k *
        skyrmeCofactorH n (2 * N + 1) (Matrix.diagonal (hedgehogStrainEigenvaluesOdd N w
          (deriv ξ ((oddSlice u₀ k t) 0))
          (Real.sin (ξ ((oddSlice u₀ k t) 0)) / (oddSlice u₀ k t) 0))) k k) hc₀ hf_eq
  rw [show oddSlice u₀ k (θ₀ a₀) = u₀ by rw [← huk]; exact oddSlice_self u₀ k] at hinv_deriv
  rw [hinv_deriv]; simp_rw [hslice_eq]
  have hmul_c : (fun t : ℝ ↦ (Real.cos t ^ e * Real.sin t ^ κ) *
        ((Real.sin (ξ r₀) * H_pol / r₀ ^ 2 * oddUnitAzimFactor N w φ₀ b * (gPolar)⁻¹) *
          deriv (fun s : ℝ ↦ hypersphericalDirection N (Function.update θ₀ a₀ s)
            (oddUnitIndex N b)) t)) =
      fun t : ℝ ↦ (Real.sin (ξ r₀) * H_pol / r₀ ^ 2 * oddUnitAzimFactor N w φ₀ b * (gPolar)⁻¹) *
        ((Real.cos t ^ e * Real.sin t ^ κ) *
          deriv (fun s : ℝ ↦ hypersphericalDirection N (Function.update θ₀ a₀ s)
            (oddUnitIndex N b)) t) := funext fun t ↦ by ring
  rw [hmul_c, deriv_const_mul_field]; ring

private lemma azim_slice_deriv_odd {N : ℕ} {n : ℕ} (ξ : ℝ → ℝ) (w : Fin N → ℤ)
    {r₀ : ℝ} (θ₀ φ₀ : Fin N → ℝ) (hr₀ : 0 < r₀)
    (hsin : ∀ a : Fin N, Real.sin (θ₀ a) ≠ 0)
    (hcos : ∀ a : Fin N, a.val ≠ 0 → Real.cos (θ₀ a) ≠ 0)
    (hξ : ContDiffAt ℝ 2 ξ r₀) (b : Fin (2 * N + 1)) (i₀ : Fin N) :
    let u₀ := oddPatchVec r₀ θ₀ φ₀
    let k : Fin (2 * N + 1) := ⟨i₀.val + (N + 1), by omega⟩
    let H_az := skyrmeCofactorH n (2 * N + 1) (Matrix.diagonal (hedgehogStrainEigenvaluesOdd N w
      (deriv ξ r₀) (Real.sin (ξ r₀) / r₀))) k k
    (Real.sqrt (∏ l : Fin (2 * N + 1), oddMetricG u₀ l))⁻¹ *
        deriv (fun ψ : ℝ ↦ Real.sqrt (∏ l : Fin (2 * N + 1), oddMetricG (oddSlice u₀ k ψ) l) *
          ((oddMetricG (oddSlice u₀ k ψ) k)⁻¹ *
            skyrmeJacobian (hedgehogOddParam N ξ w) (oddSlice u₀ k ψ) b.succ k *
            skyrmeCofactorH n (2 * N + 1) (Matrix.diagonal (hedgehogStrainEigenvaluesOdd N w
              (deriv ξ ((oddSlice u₀ k ψ) 0))
              (Real.sin (ξ ((oddSlice u₀ k ψ) 0)) / (oddSlice u₀ k ψ) 0))) k k)) (u₀ k) =
      if h0 : b.val = 0 then 0
      else
        have := b.isLt
        if (⟨(b.val - 1) / 2, by omega⟩ : Fin N) = i₀ then
          Real.sin (ξ r₀) * H_az / r₀ ^ 2 *
            (-((w i₀ : ℝ) ^ 2) / polysphericalCosineOdd N θ₀ i₀.succ ^ 2) *
            hedgehogUnitVecOdd N w θ₀ φ₀ b
        else 0 := by
  intro u₀ k H_az
  have hi₀_lt := i₀.isLt
  have huk : u₀ k = φ₀ i₀ := oddPatchVec_azim r₀ θ₀ φ₀ i₀
  have hP_pos : 0 < ∏ l : Fin (2 * N + 1), oddMetricG u₀ l := by
    refine Finset.prod_pos fun l _ ↦ ?_
    dsimp only [oddMetricG]; rw [oddPatchVec_zero]
    rw [show (fun a : Fin N ↦ u₀ ⟨a.val + 1, by omega⟩) = θ₀ from
      funext (oddPatchVec_polar r₀ θ₀ φ₀)]
    exact Geometry.Polyspherical.polysphericalMetricOddDiag_pos hr₀.ne' hsin hcos l
  have hS_ne : Real.sqrt (∏ l : Fin (2 * N + 1), oddMetricG u₀ l) ≠ 0 :=
    (Real.sqrt_pos.mpr hP_pos).ne'
  have hsqrt_const : ∀ ψ : ℝ,
      Real.sqrt (∏ l : Fin (2 * N + 1), oddMetricG (oddSlice u₀ k ψ) l) =
      Real.sqrt (∏ l : Fin (2 * N + 1), oddMetricG u₀ l) := fun ψ ↦ by
    obtain ⟨h0, hθ, _⟩ := oddSlice_patch_azim r₀ θ₀ φ₀ i₀ ψ
    dsimp only [oddMetricG]; rw [h0, hθ, oddPatchVec_zero]
    rw [show (fun a : Fin N ↦ u₀ ⟨a.val + 1, by omega⟩) = θ₀ from
      funext (oddPatchVec_polar r₀ θ₀ φ₀)]
  have hg_const : ∀ ψ : ℝ, oddMetricG (oddSlice u₀ k ψ) k =
      r₀ ^ 2 * polysphericalCosineOdd N θ₀ i₀.succ ^ 2 := fun ψ ↦ by
    obtain ⟨h0, hθ, _⟩ := oddSlice_patch_azim r₀ θ₀ φ₀ i₀ ψ
    dsimp only [oddMetricG, k]
    rw [h0, hθ, Geometry.Polyspherical.polysphericalMetricOddDiag_apply_azim]
  have hJ_formula : ∀ ψ : ℝ,
      skyrmeJacobian (hedgehogOddParam N ξ w) (oddSlice u₀ k ψ) b.succ k =
      Real.sin (ξ r₀) * deriv (fun s ↦ hedgehogUnitVecOdd N w θ₀
        (Function.update φ₀ i₀ s) b) ψ := fun ψ ↦ by
    obtain ⟨h0, hθ, hφ⟩ := oddSlice_patch_azim r₀ θ₀ φ₀ i₀ ψ
    have hdiff_unit : DifferentiableAt ℝ
        (fun s ↦ hedgehogUnitVecOdd N w θ₀ (Function.update φ₀ i₀ s)) ψ := by
      have heq : (fun s ↦ hedgehogUnitVecOdd N w θ₀ (Function.update φ₀ i₀ s)) =
          fun s ↦ hedgehogUnitVecOdd N w (fun a ↦ oddSlice u₀ k s ⟨a.val + 1, by omega⟩)
            (fun i ↦ oddSlice u₀ k s ⟨i.val + (N + 1), by omega⟩) :=
        funext fun s ↦ by
          obtain ⟨_, hθ_s, hφ_s⟩ := oddSlice_patch_azim r₀ θ₀ φ₀ i₀ s; rw [hθ_s, hφ_s]
      rw [heq]; exact differentiable_hedgehogUnitVecOdd_slice w u₀ k ψ
    rw [skyrmeJacobian_hedgehogOddParam w (h0.symm ▸ hξ), h0, hθ, hφ, hedgehogJacobianOdd_apply,
      hedgehogFieldOddTangent_pos _ _ _ _ _ (by dsimp [k]; omega), WithLp.ofLp_toLp,
      Fin.cons_succ, hedgehogUnitVecOddTangent_def]
    have hnk : ¬ k.val < N + 1 := by dsimp [k]; omega
    have hk_eq : (⟨k.val - (N + 1), by dsimp [k]; omega⟩ : Fin N) = i₀ :=
      Fin.ext (by dsimp [k]; omega)
    simp only [show k.val ≠ 0 by dsimp [k]; omega, hnk, ↓reduceDIte, hk_eq, Function.update_self]
    have hupd_eq : (fun s ↦ hedgehogUnitVecOdd N w θ₀
          (Function.update (Function.update φ₀ i₀ ψ) i₀ s)) =
        fun s ↦ hedgehogUnitVecOdd N w θ₀ (Function.update φ₀ i₀ s) :=
      funext fun s ↦ congrArg (fun φ ↦ hedgehogUnitVecOdd N w θ₀ φ)
        (funext fun i ↦ by by_cases hi : i = i₀ <;> simp [hi])
    rw [hupd_eq, deriv_apply_euclideanSpace _ hdiff_unit b]
  simp_rw [hsqrt_const, hg_const, hJ_formula]
  have hfun_eq : (fun ψ : ℝ ↦ Real.sqrt (∏ l : Fin (2 * N + 1), oddMetricG u₀ l) *
        ((r₀ ^ 2 * polysphericalCosineOdd N θ₀ i₀.succ ^ 2)⁻¹ *
          (Real.sin (ξ r₀) * deriv (fun s ↦ hedgehogUnitVecOdd N w θ₀
            (Function.update φ₀ i₀ s) b) ψ) *
          skyrmeCofactorH n (2 * N + 1) (Matrix.diagonal (hedgehogStrainEigenvaluesOdd N w
            (deriv ξ ((oddSlice u₀ k ψ) 0))
            (Real.sin (ξ ((oddSlice u₀ k ψ) 0)) / (oddSlice u₀ k ψ) 0))) k k)) =
      fun ψ : ℝ ↦ Real.sqrt (∏ l : Fin (2 * N + 1), oddMetricG u₀ l) *
        (Real.sin (ξ r₀) * H_az / (r₀ ^ 2 * polysphericalCosineOdd N θ₀ i₀.succ ^ 2)) *
        deriv (fun s ↦ hedgehogUnitVecOdd N w θ₀ (Function.update φ₀ i₀ s) b) ψ := by
    ext ψ; rw [(oddSlice_patch_azim r₀ θ₀ φ₀ i₀ ψ).1]; dsimp only [H_az]; ring
  rw [hfun_eq, deriv_const_mul_field, huk]
  have hcancel : (Real.sqrt (∏ l : Fin (2 * N + 1), oddMetricG u₀ l))⁻¹ *
      (Real.sqrt (∏ l : Fin (2 * N + 1), oddMetricG u₀ l) *
        (Real.sin (ξ r₀) * H_az / (r₀ ^ 2 * polysphericalCosineOdd N θ₀ i₀.succ ^ 2)) *
        deriv (fun ψ ↦ deriv (fun s ↦ hedgehogUnitVecOdd N w θ₀
          (Function.update φ₀ i₀ s) b) ψ) (φ₀ i₀)) =
      Real.sin (ξ r₀) * H_az / (r₀ ^ 2 * polysphericalCosineOdd N θ₀ i₀.succ ^ 2) *
        deriv (fun ψ ↦ deriv (fun s ↦ hedgehogUnitVecOdd N w θ₀
          (Function.update φ₀ i₀ s) b) ψ) (φ₀ i₀) := by field_simp [hS_ne]
  rw [hcancel]
  by_cases hb0 : b.val = 0
  · simp only [hb0, ↓reduceDIte]
    have hconst : (fun ψ : ℝ ↦ deriv (fun s ↦ hedgehogUnitVecOdd N w θ₀
          (Function.update φ₀ i₀ s) b) ψ) = fun _ ↦ (0 : ℝ) := funext fun ψ ↦ by
      have hs : (fun s ↦ hedgehogUnitVecOdd N w θ₀ (Function.update φ₀ i₀ s) b) =
          fun _ ↦ hypersphericalDirection N θ₀ 0 := funext fun s ↦ by
        simp [hedgehogUnitVecOdd_apply_eq, oddUnitIndex, oddUnitAzimFactor, hb0]
      rw [hs, deriv_const]
    rw [hconst, deriv_const, mul_zero]
  · simp only [hb0, ↓reduceDIte]
    have hblt := b.isLt; set j₀ : Fin N := ⟨(b.val - 1) / 2, by omega⟩
    by_cases hij : j₀ = i₀
    · simp only [hij, ↓reduceIte]
      have hsub : ∀ s : ℝ, hedgehogUnitVecOdd N w θ₀ (Function.update φ₀ i₀ s) b =
          polysphericalCosineOdd N θ₀ i₀.succ *
            (if (b.val - 1) % 2 = 0 then Real.cos ((w i₀ : ℝ) * s)
             else Real.sin ((w i₀ : ℝ) * s)) := fun s ↦ by
        rw [hedgehogUnitVecOdd_apply_eq, polysphericalCosineOdd_def]
        simp only [oddUnitIndex, oddUnitAzimFactor, hb0, ↓reduceDIte]
        rw [show (⟨(b.val - 1) / 2, by omega⟩ : Fin N) = j₀ from rfl, hij, Function.update_self]
      simp_rw [hsub]
      by_cases hpar : (b.val - 1) % 2 = 0
      · simp only [hpar, ↓reduceIte]
        have hd1 : ∀ ψ : ℝ,
            deriv (fun s ↦ polysphericalCosineOdd N θ₀ i₀.succ * Real.cos ((w i₀ : ℝ) * s)) ψ =
              -(w i₀ : ℝ) * polysphericalCosineOdd N θ₀ i₀.succ * Real.sin ((w i₀ : ℝ) * ψ) :=
          fun ψ ↦ by
            have h : HasDerivAt (fun s ↦ polysphericalCosineOdd N θ₀ i₀.succ *
                Real.cos ((w i₀ : ℝ) * s)) (-(w i₀ : ℝ) * polysphericalCosineOdd N θ₀ i₀.succ *
                Real.sin ((w i₀ : ℝ) * ψ)) ψ :=
              (((Real.hasDerivAt_cos ((w i₀ : ℝ) * ψ)).comp ψ
                (by simpa using (hasDerivAt_id ψ).const_mul (w i₀ : ℝ))).const_mul
                (polysphericalCosineOdd N θ₀ i₀.succ)).congr_deriv (by ring)
            exact h.deriv
        simp_rw [hd1]
        have hd2 : HasDerivAt (fun ψ ↦ -(w i₀ : ℝ) * polysphericalCosineOdd N θ₀ i₀.succ *
              Real.sin ((w i₀ : ℝ) * ψ))
            (-(w i₀ : ℝ) ^ 2 * (polysphericalCosineOdd N θ₀ i₀.succ *
              Real.cos ((w i₀ : ℝ) * φ₀ i₀))) (φ₀ i₀) :=
          (((Real.hasDerivAt_sin ((w i₀ : ℝ) * φ₀ i₀)).comp (φ₀ i₀)
            (by simpa using (hasDerivAt_id (φ₀ i₀)).const_mul (w i₀ : ℝ))).const_mul
            (-(w i₀ : ℝ) * polysphericalCosineOdd N θ₀ i₀.succ)).congr_deriv (by ring)
        have hb_eq := hsub (φ₀ i₀)
        simp only [hpar, ↓reduceIte, Function.update_eq_self] at hb_eq
        rw [hd2.deriv, ← hb_eq]; ring
      · simp only [hpar, ↓reduceIte]
        have hd1 : ∀ ψ : ℝ,
            deriv (fun s ↦ polysphericalCosineOdd N θ₀ i₀.succ * Real.sin ((w i₀ : ℝ) * s)) ψ =
              (w i₀ : ℝ) * polysphericalCosineOdd N θ₀ i₀.succ * Real.cos ((w i₀ : ℝ) * ψ) :=
          fun ψ ↦ by
            have h : HasDerivAt (fun s ↦ polysphericalCosineOdd N θ₀ i₀.succ *
                Real.sin ((w i₀ : ℝ) * s)) ((w i₀ : ℝ) * polysphericalCosineOdd N θ₀ i₀.succ *
                Real.cos ((w i₀ : ℝ) * ψ)) ψ :=
              (((Real.hasDerivAt_sin ((w i₀ : ℝ) * ψ)).comp ψ
                (by simpa using (hasDerivAt_id ψ).const_mul (w i₀ : ℝ))).const_mul
                (polysphericalCosineOdd N θ₀ i₀.succ)).congr_deriv (by ring)
            exact h.deriv
        simp_rw [hd1]
        have hd2 : HasDerivAt (fun ψ ↦ (w i₀ : ℝ) * polysphericalCosineOdd N θ₀ i₀.succ *
              Real.cos ((w i₀ : ℝ) * ψ))
            (-(w i₀ : ℝ) ^ 2 * (polysphericalCosineOdd N θ₀ i₀.succ *
              Real.sin ((w i₀ : ℝ) * φ₀ i₀))) (φ₀ i₀) :=
          (((Real.hasDerivAt_cos ((w i₀ : ℝ) * φ₀ i₀)).comp (φ₀ i₀)
            (by simpa using (hasDerivAt_id (φ₀ i₀)).const_mul (w i₀ : ℝ))).const_mul
            ((w i₀ : ℝ) * polysphericalCosineOdd N θ₀ i₀.succ)).congr_deriv (by ring)
        have hb_eq := hsub (φ₀ i₀)
        simp only [hpar, ↓reduceIte, Function.update_eq_self] at hb_eq
        rw [hd2.deriv, ← hb_eq]; ring
    · simp only [hij, ↓reduceIte]
      have hconst : (fun ψ : ℝ ↦ deriv (fun s ↦ hedgehogUnitVecOdd N w θ₀
            (Function.update φ₀ i₀ s) b) ψ) = fun _ ↦ (0 : ℝ) := funext fun ψ ↦ by
        have hs : (fun s ↦ hedgehogUnitVecOdd N w θ₀ (Function.update φ₀ i₀ s) b) =
            fun _ ↦ hedgehogUnitVecOdd N w θ₀ φ₀ b := funext fun s ↦ by
          simp only [hedgehogUnitVecOdd_apply_eq, oddUnitAzimFactor, hb0, ↓reduceDIte]
          congr 1; simp only [show (⟨(b.val - 1) / 2, by omega⟩ : Fin N) = j₀ from rfl,
            Function.update_of_ne hij]
        rw [hs, deriv_const]
      rw [hconst, deriv_const, mul_zero]

private lemma odd_firstSubmodel_div_full {N : ℕ} (ξ : ℝ → ℝ) (w : Fin N → ℤ)
    {r₀ : ℝ} (θ₀ φ₀ : Fin N → ℝ) (hr₀ : 0 < r₀)
    (hθ₀0 : ∀ h0 : 0 < N, θ₀ ⟨0, h0⟩ ∈ Set.Ioo 0 Real.pi)
    (hθ₀s : ∀ b : Fin (N - 1), θ₀ ⟨b.val + 1, by omega⟩ ∈ Set.Ioo 0 (Real.pi / 2))
    (hξ : ContDiffAt ℝ 2 ξ r₀) (b : Fin (2 * N + 1)) :
    let u := oddPatchVec r₀ θ₀ φ₀
    let lam : ℝ → Fin (2 * N + 1) → ℝ :=
      fun r ↦ hedgehogStrainEigenvaluesOdd N w (deriv ξ r) (Real.sin (ξ r) / r)
    let H_diag : Fin (2 * N + 1) → ℝ → ℝ := fun k r ↦
      skyrmeCofactorH (2 * N + 1) (2 * N + 1) (Matrix.diagonal (lam r)) k k
    let H_pol : ℝ := (Nat.factorial (2 * N) : ℝ) * deriv ξ r₀ ^ 2 *
      (∏ j : Fin N, (w j : ℝ)) ^ 2 * (Real.sin (ξ r₀) / r₀) ^ (2 * (2 * N - 1))
    (Real.sqrt (∏ l : Fin (2 * N + 1), oddMetricG u l))⁻¹ *
        ∑ k : Fin (2 * N + 1), deriv (fun t : ℝ ↦
          Real.sqrt (∏ l : Fin (2 * N + 1), oddMetricG (oddSlice u k t) l) *
          ((oddMetricG (oddSlice u k t) k)⁻¹ *
            skyrmeJacobian (hedgehogOddParam N ξ w) (oddSlice u k t) b.succ k *
            H_diag k ((oddSlice u k t) 0))) (u k) =
      hedgehogUnitVecOdd N w θ₀ φ₀ b * (1 / r₀ ^ (2 * N)) *
        deriv (fun t : ℝ ↦ t ^ (2 * N) * Real.cos (ξ t) * deriv ξ t * H_diag 0 t) r₀ +
      (if 1 ≤ N then Real.sin (ξ r₀) * H_pol / r₀ ^ 2 *
        (-(2 * (N : ℝ)) * hedgehogUnitVecOdd N w θ₀ φ₀ b) else 0) := by
  intro u lam H_diag H_pol
  have hu0 : u 0 = r₀ := oddPatchVec_zero r₀ θ₀ φ₀
  obtain ⟨hCθ_pos, hS_u₀, hpull0⟩ := radial_slice_factor_eventuallyEq θ₀ φ₀ hr₀ hθ₀0 hθ₀s
  have hξ_ev : ∀ᶠ t in 𝓝 r₀, ContDiffAt ℝ 2 ξ t := hξ.eventually (by decide)
  have hrad : (Real.sqrt (∏ l : Fin (2 * N + 1), oddMetricG u l))⁻¹ *
      deriv (fun t : ℝ ↦ Real.sqrt (∏ l : Fin (2 * N + 1), oddMetricG (oddSlice u 0 t) l) *
        ((oddMetricG (oddSlice u 0 t) 0)⁻¹ *
          skyrmeJacobian (hedgehogOddParam N ξ w) (oddSlice u 0 t) b.succ 0 *
          H_diag 0 ((oddSlice u 0 t) 0))) (u 0) =
      hedgehogUnitVecOdd N w θ₀ φ₀ b * (1 / r₀ ^ (2 * N)) *
        deriv (fun t : ℝ ↦ t ^ (2 * N) * Real.cos (ξ t) * deriv ξ t * H_diag 0 t) r₀ := by
    have hprod_ev : (fun t : ℝ ↦
          Real.sqrt (∏ l : Fin (2 * N + 1), oddMetricG (oddSlice u 0 t) l) *
            ((oddMetricG (oddSlice u 0 t) 0)⁻¹ *
              skyrmeJacobian (hedgehogOddParam N ξ w) (oddSlice u 0 t) b.succ 0 *
              H_diag 0 ((oddSlice u 0 t) 0))) =ᶠ[𝓝 r₀]
        fun t : ℝ ↦
          (Real.sqrt (oddMetricAngularFactor θ₀) * hedgehogUnitVecOdd N w θ₀ φ₀ b) *
            (t ^ (2 * N) * Real.cos (ξ t) * deriv ξ t * H_diag 0 t) := by
      filter_upwards [hpull0, hξ_ev] with t ht_sqrt htξ
      obtain ⟨ht0, hθ_upd, hφ_upd⟩ := oddSlice_patch_zero r₀ θ₀ φ₀ t
      rw [ht_sqrt, skyrmeJacobian_hedgehogOddParam w (ht0.symm ▸ htξ), ht0, hθ_upd, hφ_upd]
      rw [oddMetricG, ht0, Geometry.Polyspherical.polysphericalMetricOddDiag_apply_zero,
        inv_one, one_mul, hedgehogJacobianOdd_apply,
        hedgehogFieldOddTangent_zero w (htξ.differentiableAt (by decide)) θ₀ φ₀ rfl,
        WithLp.ofLp_toLp, Fin.cons_succ]
      ring
    rw [hu0, hS_u₀, hprod_ev.deriv_eq, deriv_const_mul_field]
    have hCne : Real.sqrt (oddMetricAngularFactor θ₀) ≠ 0 := (Real.sqrt_pos.mpr hCθ_pos).ne'
    field_simp [hCne, pow_ne_zero (2 * N) hr₀.ne']
  rw [sum_fin_two_mul_add_one, mul_add, mul_add, hrad]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · simp only [Nat.succ_le_of_lt hN, ↓reduceIte]
    have hsc := oddPatch_sin_cos_pos hθ₀0 hθ₀s
    have hsin_θ : ∀ a : Fin N, Real.sin (θ₀ a) ≠ 0 := fun a ↦ (hsc.1 a).ne'
    have hcos_θ : ∀ a : Fin N, a.val ≠ 0 → Real.cos (θ₀ a) ≠ 0 := fun a ha0 ↦ (hsc.2 a ha0).ne'
    have hforms := skyrmeCofactorH_top_odd_formulas w (deriv ξ r₀) (Real.sin (ξ r₀) / r₀)
    have hpol_sum : (Real.sqrt (∏ l : Fin (2 * N + 1), oddMetricG u l))⁻¹ *
        ∑ a₀ : Fin N, deriv (fun t : ℝ ↦ Real.sqrt (∏ l : Fin (2 * N + 1),
            oddMetricG (oddSlice u ⟨a₀.val + 1, by omega⟩ t) l) *
          ((oddMetricG (oddSlice u ⟨a₀.val + 1, by omega⟩ t) ⟨a₀.val + 1, by omega⟩)⁻¹ *
            skyrmeJacobian (hedgehogOddParam N ξ w) (oddSlice u ⟨a₀.val + 1, by omega⟩ t)
              b.succ ⟨a₀.val + 1, by omega⟩ *
            H_diag ⟨a₀.val + 1, by omega⟩
              ((oddSlice u ⟨a₀.val + 1, by omega⟩ t) 0))) (u ⟨a₀.val + 1, by omega⟩) =
        if b.val = 0 then
          Real.sin (ξ r₀) * H_pol / r₀ ^ 2 * (-(2 * (N : ℝ)) * hedgehogUnitVecOdd N w θ₀ φ₀ b)
        else
          let i₀ : Fin N := ⟨(b.val - 1) / 2, by omega⟩
          Real.sin (ξ r₀) * H_pol / r₀ ^ 2 *
            ((1 / polysphericalCosineOdd N θ₀ i₀.succ ^ 2 - 2 * (N : ℝ)) *
              hedgehogUnitVecOdd N w θ₀ φ₀ b) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun a₀ _ ↦ (by
        have h := polar_slice_deriv_odd (n := 2 * N + 1) ξ w θ₀ φ₀ hr₀ hsin_θ hcos_θ
          hθ₀0 hθ₀s hξ H_pol (fun a ↦ by simpa [lam, H_pol] using hforms.2.2.1 a) b a₀
        dsimp only at h; exact h), ← Finset.mul_sum]
      by_cases hb0 : b.val = 0
      · simp only [hb0, ↓reduceIte]
        have hidx : oddUnitIndex N b = 0 := by simp [oddUnitIndex, hb0]
        have hazf : oddUnitAzimFactor N w φ₀ b = 1 := by simp [oddUnitAzimFactor, hb0]
        rw [hidx, polysphericalPolarLaplacian_odd_zero N θ₀ hsin_θ hcos_θ, hazf, mul_one,
          hedgehogUnitVecOdd_apply_eq N w θ₀ φ₀ b, hidx, hazf, mul_one]
      · simp only [hb0, ↓reduceIte]
        set i₀ : Fin N := ⟨(b.val - 1) / 2, by omega⟩
        have hidx : oddUnitIndex N b = i₀.succ := by simp [oddUnitIndex, hb0, i₀]
        rw [hidx, polysphericalPolarLaplacian_odd_succ θ₀ hsin_θ hcos_θ i₀]
        have hvec : hedgehogUnitVecOdd N w θ₀ φ₀ b =
            hypersphericalDirection N θ₀ i₀.succ * oddUnitAzimFactor N w φ₀ b := by
          rw [hedgehogUnitVecOdd_apply_eq, hidx]
        rw [hvec, polysphericalCosineOdd_def]; ring
    have haz_sum : (Real.sqrt (∏ l : Fin (2 * N + 1), oddMetricG u l))⁻¹ *
        ∑ i₀ : Fin N, deriv (fun ψ : ℝ ↦ Real.sqrt (∏ l : Fin (2 * N + 1),
            oddMetricG (oddSlice u ⟨i₀.val + (N + 1), by omega⟩ ψ) l) *
          ((oddMetricG (oddSlice u ⟨i₀.val + (N + 1), by omega⟩ ψ)
              ⟨i₀.val + (N + 1), by omega⟩)⁻¹ *
            skyrmeJacobian (hedgehogOddParam N ξ w)
              (oddSlice u ⟨i₀.val + (N + 1), by omega⟩ ψ) b.succ ⟨i₀.val + (N + 1), by omega⟩ *
            H_diag ⟨i₀.val + (N + 1), by omega⟩
              ((oddSlice u ⟨i₀.val + (N + 1), by omega⟩ ψ) 0)))
          (u ⟨i₀.val + (N + 1), by omega⟩) =
        if b.val = 0 then 0
        else
          let i₀ : Fin N := ⟨(b.val - 1) / 2, by omega⟩
          Real.sin (ξ r₀) * H_pol / r₀ ^ 2 *
            (-(1 / polysphericalCosineOdd N θ₀ i₀.succ ^ 2)) *
            hedgehogUnitVecOdd N w θ₀ φ₀ b := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun i₀ _ ↦ (by
        have h := azim_slice_deriv_odd (n := 2 * N + 1) ξ w θ₀ φ₀ hr₀ hsin_θ hcos_θ hξ b i₀
        dsimp only at h; exact h)]
      by_cases hb0 : b.val = 0
      · simp [hb0]
      · simp only [hb0, ↓reduceDIte, ↓reduceIte]
        set i₀ : Fin N := ⟨(b.val - 1) / 2, by omega⟩
        rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [hj.symm])
          (fun h ↦ (h (Finset.mem_univ i₀)).elim)]
        simp only [↓reduceIte]
        have hwH : (w i₀ : ℝ) ^ 2 * H_diag ⟨i₀.val + (N + 1), by omega⟩ r₀ = H_pol := by
          simpa [H_diag, H_pol, lam] using hforms.2.2.2 i₀
        rw [show Real.sin (ξ r₀) * H_diag ⟨i₀.val + (N + 1), by omega⟩ r₀ / r₀ ^ 2 *
              (-((w i₀ : ℝ) ^ 2) / polysphericalCosineOdd N θ₀ i₀.succ ^ 2) *
              hedgehogUnitVecOdd N w θ₀ φ₀ b =
            Real.sin (ξ r₀) * ((w i₀ : ℝ) ^ 2 * H_diag ⟨i₀.val + (N + 1), by omega⟩ r₀) /
              r₀ ^ 2 * (-(1 / polysphericalCosineOdd N θ₀ i₀.succ ^ 2)) *
              hedgehogUnitVecOdd N w θ₀ φ₀ b by ring, hwH]
    rw [add_assoc, hpol_sum, haz_sum]
    by_cases hb0 : b.val = 0
    · simp [hb0]
    · simp only [hb0, ↓reduceIte]; ring

/-- Angular-radial separation identity for the first BPS Skyrme submodel in odd spatial dimension
`2 * N + 1` (`n = 2 * N + 1`, `α = 2 * γd / (2 * N)!`):
`sin(ξ r₀) * EL_{b.succ} + cos(ξ r₀) * n_b * EL_radial = 0` for all `b : Fin (2 * N + 1)`. -/
theorem covariantProjectedEL_firstSubmodel_odd_succ {N : ℕ}
    (γ₀ γd : ℝ) (W : ℝ → ℝ) (ξ : ℝ → ℝ)
    (w : Fin N → ℤ) {r₀ : ℝ} {θ₀ : Fin N → ℝ} (φ₀ : Fin N → ℝ)
    (hr₀ : 0 < r₀) (hθ₀0 : ∀ h0 : 0 < N, θ₀ ⟨0, h0⟩ ∈ Set.Ioo 0 Real.pi)
    (hθ₀s : ∀ b : Fin (N - 1), θ₀ ⟨b.val + 1, by omega⟩ ∈ Set.Ioo 0 (Real.pi / 2))
    (hξ : ContDiffAt ℝ 2 ξ r₀) (hW : DifferentiableAt ℝ W (Real.cos (ξ r₀)))
    (b : Fin (2 * N + 1)) :
    let u₀ : EuclideanSpace ℝ (Fin (2 * N + 1)) := WithLp.toLp 2 fun k ↦
      if h0 : k.val = 0 then r₀ else if h : k.val < N + 1 then θ₀ ⟨k.val - 1, by omega⟩
      else φ₀ ⟨k.val - (N + 1), by omega⟩
    let x₀ := oddCoordMap N u₀
    Real.sin (ξ r₀) * covariantProjectedEL (2 * N + 1) (2 * N + 1) γ₀
        (2 * γd / (Nat.factorial (2 * N) : ℝ)) W (hedgehogChartOdd N ξ w φ₀) x₀ b.succ +
      Real.cos (ξ r₀) * hedgehogUnitVecOdd N w θ₀ φ₀ b *
        firstSubmodelRadialEL (2 * N + 1) (∏ j : Fin N, (w j : ℝ)) γ₀ γd
          (fun θ ↦ W (Real.cos θ)) ξ r₀ = 0 := by
  intro u₀ x₀
  let α : ℝ := 2 * γd / (Nat.factorial (2 * N) : ℝ)
  let B : ℝ := ∏ j : Fin N, (w j : ℝ)
  let lam : ℝ → Fin (2 * N + 1) → ℝ :=
    fun r ↦ hedgehogStrainEigenvaluesOdd N w (deriv ξ r) (Real.sin (ξ r) / r)
  let H_diag : Fin (2 * N + 1) → ℝ → ℝ :=
    fun k r ↦ skyrmeCofactorH (2 * N + 1) (2 * N + 1) (Matrix.diagonal (lam r)) k k
  have hu0 : u₀ 0 = r₀ := oddPatchVec_zero r₀ θ₀ φ₀
  have hel0 := covariantProjectedEL_hedgehogOdd_zero (N := N) (n := 2 * N + 1) (by omega) le_rfl
    γ₀ α W ξ w φ₀ hr₀ hθ₀0 hθ₀s hξ hW
  have helb := odd_patch_bridge_apply (N := N) (n := 2 * N + 1) (by omega) le_rfl
    γ₀ α W ξ w θ₀ φ₀ hr₀ hθ₀0 hθ₀s hξ b.succ
  have hEL_rad : covariantProjectedEL (2 * N + 1) (2 * N + 1) γ₀ α W
      (hedgehogChartOdd N ξ w φ₀) x₀ 0 =
      firstSubmodelRadialEL (2 * N + 1) B γ₀ γd (fun θ ↦ W (Real.cos θ)) ξ r₀ :=
    covariantProjectedEL_firstSubmodel_odd_zero γ₀ γd W ξ w φ₀ hr₀ hθ₀0 hθ₀s hξ hW
  dsimp only at hel0 helb hEL_rad; change _ = _ at helb ⊢
  rw [← hEL_rad, hel0, helb]
  have hF_succ : hedgehogOddParam N ξ w u₀ b.succ =
      Real.sin (ξ r₀) * hedgehogUnitVecOdd N w θ₀ φ₀ b := by
    rw [hedgehogOddParam_apply_succ, hu0,
      show (fun a : Fin N ↦ u₀ ⟨a.val + 1, by omega⟩) = θ₀ from
        funext (oddPatchVec_polar r₀ θ₀ φ₀),
      show (fun i : Fin N ↦ u₀ ⟨i.val + (N + 1), by omega⟩) = φ₀ from
        funext (oddPatchVec_azim r₀ θ₀ φ₀)]
  have hF0 : hedgehogOddParam N ξ w u₀ 0 = Real.cos (ξ r₀) := by
    rw [hedgehogOddParam_apply_zero, hu0]
  have hW' : DifferentiableAt ℝ W (hedgehogOddParam N ξ w u₀ 0) := hF0 ▸ hW
  have hpot_b : (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (2 * N + 2)) ↦ W (z 0))
        (hedgehogOddParam N ξ w u₀) (EuclideanSpace.single b.succ 1) -
        hedgehogOddParam N ξ w u₀ b.succ * ∑ a : Fin (2 * N + 2),
          hedgehogOddParam N ξ w u₀ a *
            fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (2 * N + 2)) ↦ W (z 0))
              (hedgehogOddParam N ξ w u₀) (EuclideanSpace.single a 1)) =
      -Real.sin (ξ r₀) * hedgehogUnitVecOdd N w θ₀ φ₀ b *
        Real.cos (ξ r₀) * deriv W (Real.cos (ξ r₀)) := by
    rw [radialPotential_fderiv_apply W hW' b.succ,
      ite_eq_right_iff.mpr (fun h ↦ (Fin.succ_ne_zero b h).elim),
      radialPotential_projection_sum W hW', hF0, hF_succ]; ring
  have hdiv := odd_firstSubmodel_div_full ξ w θ₀ φ₀ hr₀ hθ₀0 hθ₀s hξ b
  dsimp only at hdiv
  rw [hpot_b, hF_succ, hdiv]
  have hM_diff : DifferentiableAt ℝ (fun t : ℝ ↦ t ^ (2 * N) * deriv ξ t * H_diag 0 t) r₀ := by
    have hdξ_r : DifferentiableAt ℝ (deriv ξ) r₀ := by
      rw [show deriv ξ = fun t : ℝ ↦ fderiv ℝ ξ t 1 from
        funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
      exact ((hξ.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const 1)
    exact ((differentiableAt_id.pow (2 * N)).fun_mul hdξ_r).fun_mul
      (differentiableAt_skyrmeCofactorH_odd_diag (by omega) le_rfl ξ w hr₀ hξ 0)
  have hξ_d : DifferentiableAt ℝ ξ r₀ := hξ.differentiableAt (by decide)
  have hd_sin : deriv (fun t : ℝ ↦ t ^ (2 * N) * Real.sin (ξ t) * deriv ξ t * H_diag 0 t) r₀ =
      (Real.cos (ξ r₀) * deriv ξ r₀) * (r₀ ^ (2 * N) * deriv ξ r₀ * H_diag 0 r₀) +
        Real.sin (ξ r₀) * deriv (fun t : ℝ ↦ t ^ (2 * N) * deriv ξ t * H_diag 0 t) r₀ := by
    have hfn : (fun t : ℝ ↦ t ^ (2 * N) * Real.sin (ξ t) * deriv ξ t * H_diag 0 t) =
        fun t ↦ Real.sin (ξ t) * (t ^ (2 * N) * deriv ξ t * H_diag 0 t) := funext fun t ↦ by ring
    have hsin_d : HasDerivAt (fun t ↦ Real.sin (ξ t)) (Real.cos (ξ r₀) * deriv ξ r₀) r₀ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (ξ r₀)).comp r₀ hξ_d.hasDerivAt
    rw [hfn, (hsin_d.fun_mul hM_diff.hasDerivAt).deriv]
  have hd_cos : deriv (fun t : ℝ ↦ t ^ (2 * N) * Real.cos (ξ t) * deriv ξ t * H_diag 0 t) r₀ =
      (-Real.sin (ξ r₀) * deriv ξ r₀) * (r₀ ^ (2 * N) * deriv ξ r₀ * H_diag 0 r₀) +
        Real.cos (ξ r₀) * deriv (fun t : ℝ ↦ t ^ (2 * N) * deriv ξ t * H_diag 0 t) r₀ := by
    have hfn : (fun t : ℝ ↦ t ^ (2 * N) * Real.cos (ξ t) * deriv ξ t * H_diag 0 t) =
        fun t ↦ Real.cos (ξ t) * (t ^ (2 * N) * deriv ξ t * H_diag 0 t) := funext fun t ↦ by ring
    have hcos_d : HasDerivAt (fun t ↦ Real.cos (ξ t)) (-Real.sin (ξ r₀) * deriv ξ r₀) r₀ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (ξ r₀)).comp r₀ hξ_d.hasDerivAt
    rw [hfn, (hcos_d.fun_mul hM_diff.hasDerivAt).deriv]
  have hforms := skyrmeCofactorH_top_odd_formulas w (deriv ξ r₀) (Real.sin (ξ r₀) / r₀)
  have hH0 : H_diag 0 r₀ = (Nat.factorial (2 * N) : ℝ) * B ^ 2 *
      (Real.sin (ξ r₀) / r₀) ^ (2 * (2 * N)) := by simpa [H_diag, lam, B] using hforms.1
  have he0 : (MvPolynomial.esymm (Fin (2 * N + 1)) ℝ (2 * N + 1)).eval (lam r₀) =
      deriv ξ r₀ ^ 2 * B ^ 2 * (Real.sin (ξ r₀) / r₀) ^ (2 * (2 * N)) := by
    simpa [lam, B] using hforms.2.1
  have hfac : (Nat.factorial (2 * N + 1) : ℝ) =
      (2 * (N : ℝ) + 1) * (Nat.factorial (2 * N) : ℝ) := by
    exact_mod_cast (by rw [Nat.factorial_succ]; push_cast; ring :
      (Nat.factorial (2 * N + 1) : ℝ) = (2 * (N : ℝ) + 1) * (Nat.factorial (2 * N) : ℝ))
  have hrne : r₀ ^ (2 * N) ≠ 0 := pow_ne_zero (2 * N) hr₀.ne'
  rw [hd_sin, hd_cos, hH0, he0, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, hfac]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hB0 : B = 1 := Finset.prod_empty
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), hB0]
    simp only [pow_zero, Nat.cast_zero, mul_zero, zero_add, add_zero, div_one,
      Nat.factorial_zero, Nat.cast_one, mul_one]
    ring
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.succ_le_of_lt hN) h)]
    have hdiv0 : ∀ a c1 c2 d : ℝ,
        (1 / r₀ ^ (2 * N)) * (a * (r₀ ^ (2 * N) * c1 * c2) + d) =
          a * c1 * c2 + (1 / r₀ ^ (2 * N)) * d :=
      fun a c1 c2 d ↦ by field_simp [hrne]
    have hs_pow : (Real.sin (ξ r₀) / r₀) ^ (2 * (2 * N)) =
        Real.sin (ξ r₀) ^ 2 * (1 / r₀ ^ 2) * (Real.sin (ξ r₀) / r₀) ^ (2 * (2 * N - 1)) := by
      rw [show (Real.sin (ξ r₀) / r₀) ^ (2 * (2 * N)) =
          (Real.sin (ξ r₀) / r₀) ^ 2 * (Real.sin (ξ r₀) / r₀) ^ (2 * (2 * N - 1)) by
        rw [← pow_add, show 2 + 2 * (2 * N - 1) = 2 * (2 * N) by omega], div_pow]
      ring
    have hB_eq : (∏ j : Fin N, (w j : ℝ)) = B := rfl
    rw [mul_assoc (hedgehogUnitVecOdd N w θ₀ φ₀ b) (1 / r₀ ^ (2 * N)),
      neg_mul (1 / r₀ ^ (2 * N)), hdiv0, hdiv0, hB_eq, hs_pow]
    linear_combination 2 * (N : ℝ) * α * hedgehogUnitVecOdd N w θ₀ φ₀ b *
      (Nat.factorial (2 * N) : ℝ) * deriv ξ r₀ ^ 2 * B ^ 2 *
      (Real.sin (ξ r₀) ^ 2 * (1 / r₀ ^ 2) * (Real.sin (ξ r₀) / r₀) ^ (2 * (2 * N - 1))) *
      Real.sin_sq_add_cos_sq (ξ r₀)

/-- Equivalence between the full odd-dimensional covariant sphere-constrained Euler–Lagrange
system (`∀ c, covariantProjectedEL ... c = 0`) and the radial equation
`firstSubmodelRadialEL = 0` when `sin (ξ r₀) ≠ 0`. -/
theorem covariantProjectedEL_firstSubmodel_odd_iff {N : ℕ}
    (γ₀ γd : ℝ) (W : ℝ → ℝ) (ξ : ℝ → ℝ)
    (w : Fin N → ℤ) {r₀ : ℝ} {θ₀ : Fin N → ℝ} (φ₀ : Fin N → ℝ)
    (hr₀ : 0 < r₀) (hθ₀0 : ∀ h0 : 0 < N, θ₀ ⟨0, h0⟩ ∈ Set.Ioo 0 Real.pi)
    (hθ₀s : ∀ b : Fin (N - 1), θ₀ ⟨b.val + 1, by omega⟩ ∈ Set.Ioo 0 (Real.pi / 2))
    (hξ : ContDiffAt ℝ 2 ξ r₀) (hW : DifferentiableAt ℝ W (Real.cos (ξ r₀)))
    (hsin : Real.sin (ξ r₀) ≠ 0) :
    let u₀ : EuclideanSpace ℝ (Fin (2 * N + 1)) := WithLp.toLp 2 fun k ↦
      if h0 : k.val = 0 then r₀ else if h : k.val < N + 1 then θ₀ ⟨k.val - 1, by omega⟩
      else φ₀ ⟨k.val - (N + 1), by omega⟩
    let x₀ := oddCoordMap N u₀
    (∀ c : Fin (2 * N + 2), covariantProjectedEL (2 * N + 1) (2 * N + 1) γ₀
        (2 * γd / (Nat.factorial (2 * N) : ℝ)) W (hedgehogChartOdd N ξ w φ₀) x₀ c = 0) ↔
      firstSubmodelRadialEL (2 * N + 1) (∏ j : Fin N, (w j : ℝ)) γ₀ γd
        (fun θ ↦ W (Real.cos θ)) ξ r₀ = 0 := by
  intro u₀ x₀
  have h0 := covariantProjectedEL_firstSubmodel_odd_zero γ₀ γd W ξ w φ₀ hr₀ hθ₀0 hθ₀s hξ hW
  dsimp only at h0
  constructor
  · intro hc; rw [← h0]; exact hc 0
  · intro hrad c
    refine Fin.cases ?_ (fun b ↦ ?_) c
    · rw [h0]; exact hrad
    · have hsucc := covariantProjectedEL_firstSubmodel_odd_succ γ₀ γd W ξ w φ₀ hr₀ hθ₀0 hθ₀s hξ hW
        b
      dsimp only at hsucc; rw [hrad, mul_zero, add_zero] at hsucc
      exact (mul_eq_zero.mp hsucc).resolve_left hsin

end Papers.arxiv_2108_08694
