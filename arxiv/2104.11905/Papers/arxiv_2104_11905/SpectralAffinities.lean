module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Garbaczewski, Vladimir A.
   Stephanovich, "Superharmonic double-well systems with zero-energy ground states: Relevance
   for diffusive relaxation scenarios", arXiv:2104.11905 (v3), https://arxiv.org/abs/2104.11905,
   DOI: https://doi.org/10.5506/APhysPolB.53.3-A2. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11905.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2104_11905.RectangularDoubleWell
import Papers.arxiv_2104_11905.SmoluchowskiTransform
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Affinities, Neumann/Dirichlet Laplacians, and the Neumann Cut (`arXiv:2104.11905v3`)

This module formalizes Section IV of Piotr Garbaczewski and Vladimir A. Stephanovich,
*Superharmonic double-well systems with zero-energy ground states: Relevance for diffusive
relaxation scenarios* (`arXiv:2104.11905v3`), proved entirely under standard Lean axioms:

1. **Affine box relocation, `π² / 2` spectral conversion, and rescaled monomial potentials**
   (Section IV.A, Eq. (28), Tables I–II):
   bijective affine mapping between `[-1, 1]` and `[0, π]` contracting the central barrier by
   `2 / π`, energy doubling from `D = 1/2` to `D = 1`, exact `π² / 2` spectral conversion
   preserving Dirichlet boundary conditions and the zero-energy ground state, and rescaling of
   the monomial confining potential `U(x / L)` on `[-L, L]` to `L = π / 2`.
2. **Neumann Laplacian `-Δ_𝒩` on `[-L, L]`** (Remark 1, Eqs. (29)–(30)):
   exact eigenpairs, reflecting boundary conditions, diffusion-equation eigenmodes, exact
   `L²([-L, L])`-orthonormality for all `m, n : ℕ`, and specialization to `[-1, 1]`.
3. **Dirichlet Laplacian `-Δ_𝒟` on `[-L, L]`** (Remark 2):
   exact eigenpairs, Dirichlet boundary conditions, strict positivity of the spectrum, and
   exact `L²([-L, L])`-orthonormality for all `1 ≤ m, n`.
4. **Zero-energy sensitivity and parameter detuning** (Section IV.B):
   exact derivative of `rectWellBarrierHeight` and its divergence as `a → π⁻`, together with
   verification that `(a = 2.77, V₀ = 35.56)` lies strictly below the sharp zero-energy curve.
5. **Neumann cut on `[-1 + 2 Δ, 1 - 2 Δ]`** (Section IV.C, Fig. 12, Table V):
   sharp half-width bounds and strict spectral ordering for `κ = m` and `κ = m²` (`m ≥ 4`),
   strict monotonicity in `m` for `κ = m` (including the Table V hierarchy `m = 94, 98, 104`),
   exact correspondence with the Neumann spectrum on the central barrier, and spectral
   convergence to the Neumann Laplacian on `[-1, 1]` as `m → ∞`.
-/

public section

namespace Papers.arxiv_2104_11905

open Filter MeasureTheory Real Set Topology

/-! ### Private calculus, integration, and elementary bound helpers -/

private lemma hasDerivAt_affine_comp {ψ : ℝ → ℝ} {c d x : ℝ}
    (hψ : DifferentiableAt ℝ ψ (c * (x + d))) :
    HasDerivAt (fun z ↦ ψ (c * (z + d))) (c * deriv ψ (c * (x + d))) x := by
  have hlin : HasDerivAt (fun z : ℝ ↦ c * (z + d)) c x := by
    simpa using ((hasDerivAt_id' x).add_const d).const_mul c
  have hcomp : HasDerivAt (fun z ↦ ψ (c * (z + d))) (deriv ψ (c * (x + d)) * c) x :=
    hψ.hasDerivAt.comp x hlin
  rwa [mul_comm] at hcomp

private lemma deriv_deriv_affine_comp {ψ : ℝ → ℝ} {c d x : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ (c * (x + d))) :
    deriv (deriv (fun z ↦ ψ (c * (z + d)))) x = c ^ 2 * deriv (deriv ψ) (c * (x + d)) := by
  have hcont : Continuous (fun z : ℝ ↦ c * (z + d)) := by fun_prop
  have hψ_ev : ∀ᶠ y in 𝓝 (c * (x + d)), ContDiffAt ℝ 2 ψ y :=
    hψ.eventually (by decide)
  have hdiff_ev : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ ψ (c * (z + d)) := by
    filter_upwards [hcont.continuousAt.preimage_mem_nhds hψ_ev] with z hz
    have hz' : ContDiffAt ℝ 2 ψ (c * (z + d)) := hz
    exact hz'.differentiableAt (by decide)
  have hd1 : deriv (fun z ↦ ψ (c * (z + d))) =ᶠ[𝓝 x] fun z ↦ c * deriv ψ (c * (z + d)) := by
    filter_upwards [hdiff_ev] with z hz
    exact (hasDerivAt_affine_comp hz).deriv
  have hψ'1 : DifferentiableAt ℝ (deriv ψ) (c * (x + d)) := by
    have hf : DifferentiableAt ℝ (fderiv ℝ ψ) (c * (x + d)) :=
      (hψ.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
    have happly : DifferentiableAt ℝ (fun w ↦ fderiv ℝ ψ w (1 : ℝ)) (c * (x + d)) :=
      hf.clm_apply (differentiableAt_const (1 : ℝ))
    exact happly
  rw [hd1.deriv_eq]
  have hd2 : HasDerivAt (fun z ↦ c * deriv ψ (c * (z + d)))
      (c * (c * deriv (deriv ψ) (c * (x + d)))) x :=
    (hasDerivAt_affine_comp hψ'1).const_mul c
  rw [hd2.deriv]
  ring

private lemma hasDerivAt_cos_affine (A ω c x : ℝ) :
    HasDerivAt (fun y ↦ A * Real.cos (ω * (y + c))) (-A * ω * Real.sin (ω * (x + c))) x := by
  convert ((((hasDerivAt_id' x).add_const c).const_mul ω).cos).const_mul A using 1
  ring

private lemma hasDerivAt_sin_affine (A ω c x : ℝ) :
    HasDerivAt (fun y ↦ A * Real.sin (ω * (y + c))) (A * ω * Real.cos (ω * (x + c))) x := by
  convert ((((hasDerivAt_id' x).add_const c).const_mul ω).sin).const_mul A using 1
  ring

private lemma intervalIntegral_cos_int_mul_pi {L : ℝ} (hL : 0 < L) {k : ℤ} (hk : k ≠ 0) :
    ∫ x in (-L)..L, Real.cos ((k : ℝ) * Real.pi / (2 * L) * (x + L)) = 0 := by
  set ω : ℝ := (k : ℝ) * Real.pi / (2 * L)
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hω : ω ≠ 0 := div_ne_zero (mul_ne_zero hkR Real.pi_pos.ne') (by positivity)
  have hderiv : ∀ x ∈ uIcc (-L) L,
      HasDerivAt (fun y ↦ (1 / ω) * Real.sin (ω * (y + L))) (Real.cos (ω * (x + L))) x := by
    intro x _
    convert hasDerivAt_sin_affine (1 / ω) ω L x using 1
    field_simp [hω]
  have hint : IntervalIntegrable (fun x ↦ Real.cos (ω * (x + L))) volume (-L) L :=
    Continuous.intervalIntegrable (by fun_prop) (-L) L
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hargR : ω * (L + L) = (k : ℝ) * Real.pi := by
    simp only [ω]; field_simp [hL.ne']; ring
  have hargL : ω * (-L + L) = 0 := by ring
  rw [hargR, hargL, Real.sin_int_mul_pi, Real.sin_zero]
  ring

private lemma intervalIntegral_cos_pm_cos {L : ℝ} (hL : 0 < L) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (s : ℝ) :
    ∫ x in (-L)..L, (1 / (2 * L)) *
        (Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi / (2 * L) * (x + L)) +
          s * Real.cos ((((m + n : ℕ) : ℤ) : ℝ) * Real.pi / (2 * L) * (x + L))) =
      if m = n then 1 else 0 := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) (-L) L)
      (Continuous.intervalIntegrable (by fun_prop) (-L) L),
    intervalIntegral.integral_const_mul,
    intervalIntegral_cos_int_mul_pi hL (by omega : ((m + n : ℕ) : ℤ) ≠ 0), mul_zero, add_zero]
  by_cases hmn : m = n
  · subst hmn
    simp only [sub_self, Int.cast_zero, zero_mul, zero_div, Real.cos_zero, ↓reduceIte]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hL.ne']
    ring
  · have hdiff_ne : (m : ℤ) - (n : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn)
    rw [intervalIntegral_cos_int_mul_pi hL hdiff_ne, mul_zero]
    simp [hmn]

private lemma sq_lt_two_pow_mul_sub_two : ∀ {m : ℕ}, 4 ≤ m → m ^ 2 < 2 ^ m * (m - 2) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : (k + 1) ^ 2 < 2 * k ^ 2 := by nlinarith
    have hsub1 : 2 ^ (k + 1) * (k - 2) ≤ 2 ^ (k + 1) * (k + 1 - 2) :=
      Nat.mul_le_mul_left _ (by omega)
    calc (k + 1) ^ 2 < 2 * k ^ 2 := hstep
      _ < 2 * (2 ^ k * (k - 2)) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2 ^ (k + 1) * (k - 2) := by rw [pow_succ']; ring
      _ ≤ 2 ^ (k + 1) * (k + 1 - 2) := hsub1

private lemma minLocation_pos_of_ge_three {m : ℕ} (hm : 3 ≤ m) {κ : ℝ} (hκ : 0 < κ) :
    0 < minLocation m κ := by
  rw [minLocation_def]
  have hnum : (0 : ℝ) < (m : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  exact Real.rpow_pos_of_pos (div_pos hnum hκ) _

private lemma minLocation_lt_one_of_sub_lt {m : ℕ} (hm : 3 ≤ m) {κ : ℝ}
    (hκ : (m : ℝ) - 2 < κ) : minLocation m κ < 1 := by
  rw [minLocation_def]
  have hnum : (0 : ℝ) < (m : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hκ0 : 0 < κ := hnum.trans hκ
  have hbase_lt : ((m : ℝ) - 2) / κ < 1 := (div_lt_one hκ0).mpr hκ
  exact Real.rpow_lt_one (div_pos hnum hκ0).le hbase_lt (by positivity)

private lemma neumannCutHalfWidth_eq_two_mul_sub_one {m : ℕ} (hm : 3 ≤ m) {κ : ℝ}
    (hκ : (m : ℝ) - 2 < κ) :
    neumannCutHalfWidth m κ = 2 * minLocation m κ - 1 := by
  have hlt : minLocation m κ < 1 := minLocation_lt_one_of_sub_lt hm hκ
  rw [neumannCutHalfWidth_def, boundaryDistance_def, abs_of_pos (by linarith)]
  ring

private lemma neumannEigenvalue_strictAntiOn {n : ℕ} (hn : 1 ≤ n) :
    StrictAntiOn (fun L : ℝ ↦ neumannEigenvalue L n) (Ioi 0) := by
  intro L₁ hL₁ L₂ hL₂ hlt
  dsimp only
  rw [neumannEigenvalue_def, neumannEigenvalue_def]
  have hL1 : 0 < L₁ := mem_Ioi.mp hL₁
  have hL2 : 0 < L₂ := mem_Ioi.mp hL₂
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hdiv : Real.pi / (2 * L₂) < Real.pi / (2 * L₁) :=
    div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
  have hsq : (Real.pi / (2 * L₂)) ^ 2 < (Real.pi / (2 * L₁)) ^ 2 :=
    sq_lt_sq' (by linarith [div_pos Real.pi_pos (by positivity : (0 : ℝ) < 2 * L₂)]) hdiv
  exact mul_lt_mul_of_pos_left hsq hn_pos

private lemma tendsto_log_div_self_nat :
    Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
  have hupper : Tendsto (fun m : ℕ ↦ 2 / Real.sqrt (m : ℝ)) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ)) atTop atTop :=
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨(max b 0) ^ 2, fun x hx ↦
        calc b ≤ max b 0 := le_max_left _ _
          _ = Real.sqrt ((max b 0) ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
          _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx⟩).comp tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hsqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact div_nonneg (Real.log_nonneg hm1) (by linarith)
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hlog_sq : Real.log (m : ℝ) = 2 * Real.log (Real.sqrt (m : ℝ)) := by
      have hsq : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
      conv_lhs => rw [← hsq]
      rw [Real.log_pow]
      ring
    have hle : Real.log (Real.sqrt (m : ℝ)) ≤ Real.sqrt (m : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
    rw [hlog_sq, div_le_div_iff₀ hm_pos hsqrt_pos]
    have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    nlinarith

/-! ### Part 1: Affine box relocation, `π² / 2` spectral conversion, and rescaled monomials -/

/-- The affine map `y(x) = (π / 2) (x + 1)` sends `-1 ↦ 0`, `0 ↦ π / 2`, and `1 ↦ π`,
relocating the centered box `[-1, 1]` to the shifted box `[0, π]`. -/
theorem affineBoxMap_endpoints :
    (Real.pi / 2) * ((-1 : ℝ) + 1) = 0 ∧
      (Real.pi / 2) * ((0 : ℝ) + 1) = Real.pi / 2 ∧
      (Real.pi / 2) * ((1 : ℝ) + 1) = Real.pi := by
  refine ⟨by ring, by ring, by ring⟩

/-- Membership equivalence for the affine relocation `y(x) = (π / 2) (x + 1)` between
`[-1, 1]` and `[0, π]`. -/
theorem affineBoxMap_mem_Icc_iff (x : ℝ) :
    x ∈ Icc (-1 : ℝ) 1 ↔ (Real.pi / 2) * (x + 1) ∈ Icc 0 Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  simp only [mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith

/-- Image of the unit box `[-1, 1]` under `x ↦ (π / 2) (x + 1)` is `[0, π]`. -/
theorem affineBoxMap_image_Icc :
    (fun x : ℝ ↦ (Real.pi / 2) * (x + 1)) '' Icc (-1 : ℝ) 1 = Icc 0 Real.pi := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (affineBoxMap_mem_Icc_iff x).mp hx
  · intro hy
    refine ⟨2 * y / Real.pi - 1, ?_, ?_⟩
    · rw [affineBoxMap_mem_Icc_iff]
      have h : (Real.pi / 2) * (2 * y / Real.pi - 1 + 1) = y := by
        field_simp [Real.pi_pos.ne']; ring
      rwa [h]
    · field_simp [Real.pi_pos.ne']; ring

/-- Membership equivalence for the barrier plateau under `y(x) = (π / 2) (x + 1)`:
`[-a / π, a / π]` (width `2 a / π`) corresponds to `[(π - a) / 2, (π + a) / 2]` (width `a`). -/
theorem affineBoxMap_barrier_mem_Icc_iff (a x : ℝ) :
    x ∈ Icc (-a / Real.pi) (a / Real.pi) ↔
      (Real.pi / 2) * (x + 1) ∈ Icc ((Real.pi - a) / 2) ((Real.pi + a) / 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  simp only [mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩
  · have h1' : -a ≤ x * Real.pi := (div_le_iff₀ hpi).mp h1
    have h2' : x * Real.pi ≤ a := (le_div_iff₀ hpi).mp h2
    constructor <;> nlinarith
  · constructor
    · rw [div_le_iff₀ hpi]; nlinarith
    · rw [le_div_iff₀ hpi]; nlinarith

/-- Image of the contracted barrier interval `[-a / π, a / π]` under `x ↦ (π / 2) (x + 1)` is
the barrier `[(π - a) / 2, (π + a) / 2]`. -/
theorem affineBoxMap_image_barrier (a : ℝ) :
    (fun x : ℝ ↦ (Real.pi / 2) * (x + 1)) '' Icc (-a / Real.pi) (a / Real.pi) =
      Icc ((Real.pi - a) / 2) ((Real.pi + a) / 2) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (affineBoxMap_barrier_mem_Icc_iff a x).mp hx
  · intro hy
    refine ⟨2 * y / Real.pi - 1, ?_, ?_⟩
    · rw [affineBoxMap_barrier_mem_Icc_iff]
      have h : (Real.pi / 2) * (2 * y / Real.pi - 1 + 1) = y := by
        field_simp [Real.pi_pos.ne']; ring
      rwa [h]
    · field_simp [Real.pi_pos.ne']; ring

/-- Explicit piecewise formula for the relocated rectangular double-well potential on `[-1, 1]`,
showing the central plateau `[-a / π, a / π]` of contracted width `2 a / π`. -/
theorem rectWellRescaled_eq_ite (a V₀ x : ℝ) :
    rectWellRescaled a V₀ x = if -a / Real.pi ≤ x ∧ x ≤ a / Real.pi then V₀ else 0 := by
  rw [rectWellRescaled_apply, rectWellPotential_apply]
  have hiff : (-a / Real.pi ≤ x ∧ x ≤ a / Real.pi) ↔
      ((Real.pi - a) / 2 ≤ (Real.pi / 2) * (x + 1) ∧
        (Real.pi / 2) * (x + 1) ≤ (Real.pi + a) / 2) :=
    affineBoxMap_barrier_mem_Icc_iff a x
  exact if_congr hiff.symm rfl rfl

/-- Doubling the `D = 1 / 2` renormalized Schrödinger operator yields the `D = 1` operator
`-Δ + 2 (V - V₀)`. -/
theorem two_mul_schrodingerOp_half (V ψ : ℝ → ℝ) (V₀ y : ℝ) :
    2 * schrodingerOp (1 / 2) (fun z ↦ V z - V₀) ψ y =
      schrodingerOp 1 (fun z ↦ 2 * (V z - V₀)) ψ y := by
  rw [schrodingerOp_apply, schrodingerOp_apply]
  ring

/-- General `π² / 2` spectral conversion between the `[0, π], D = 1 / 2` Schrödinger operator
and the relocated `[-1, 1], D = 1` operator under `y = (π / 2) (x + 1)`, requiring only local
`C²` regularity of `ψ` at `(π / 2) (x + 1)`. -/
theorem schrodingerOp_affine_conversion {ψ : ℝ → ℝ} {x : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ ((Real.pi / 2) * (x + 1))) (V : ℝ → ℝ) (V₀ : ℝ) :
    schrodingerOp 1 (fun z ↦ (Real.pi ^ 2 / 2) * (V ((Real.pi / 2) * (z + 1)) - V₀))
        (fun z ↦ ψ ((Real.pi / 2) * (z + 1))) x =
      (Real.pi ^ 2 / 2) *
        schrodingerOp (1 / 2) (fun y ↦ V y - V₀) ψ ((Real.pi / 2) * (x + 1)) := by
  rw [schrodingerOp_apply, schrodingerOp_apply, deriv_deriv_affine_comp hψ]
  ring

/-- Exact `π² / 2` spectral conversion for the rectangular double-well potential between
`[0, π], D = 1 / 2` and `[-1, 1], D = 1`, requiring only local `C²` regularity at
`(π / 2) (x + 1)`. -/
theorem schrodingerOp_rectWellRescaled_conversion {ψ : ℝ → ℝ} {x : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ ((Real.pi / 2) * (x + 1))) (a V₀ : ℝ) :
    schrodingerOp 1 (fun z ↦ (Real.pi ^ 2 / 2) * (rectWellRescaled a V₀ z - V₀))
        (fun z ↦ ψ ((Real.pi / 2) * (z + 1))) x =
      (Real.pi ^ 2 / 2) *
        schrodingerOp (1 / 2) (fun y ↦ rectWellPotential a V₀ y - V₀) ψ
          ((Real.pi / 2) * (x + 1)) := by
  have hV : (fun z ↦ (Real.pi ^ 2 / 2) * (rectWellRescaled a V₀ z - V₀)) =
      fun z ↦ (Real.pi ^ 2 / 2) * (rectWellPotential a V₀ ((Real.pi / 2) * (z + 1)) - V₀) := by
    funext z
    rw [rectWellRescaled_apply]
  rw [hV]
  exact schrodingerOp_affine_conversion hψ (rectWellPotential a V₀) V₀

private lemma affineBoxMap_mem_open_regions_iff (a x : ℝ) :
    (Real.pi / 2) * (x + 1) ∈
        Ioo 0 ((Real.pi - a) / 2) ∪ Ioo ((Real.pi - a) / 2) ((Real.pi + a) / 2) ∪
          Ioo ((Real.pi + a) / 2) Real.pi ↔
      x ∈ Ioo (-1) (-a / Real.pi) ∪ Ioo (-a / Real.pi) (a / Real.pi) ∪ Ioo (a / Real.pi) 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hL : (-1 < x ∧ x < -a / Real.pi) ↔
      (0 < (Real.pi / 2) * (x + 1) ∧ (Real.pi / 2) * (x + 1) < (Real.pi - a) / 2) := by
    constructor <;> intro ⟨h1, h2⟩
    · refine ⟨by nlinarith, ?_⟩
      have hmul : x * Real.pi < -a := (lt_div_iff₀ hpi).mp h2
      linarith
    · refine ⟨by nlinarith, (lt_div_iff₀ hpi).mpr ?_⟩
      linarith
  have hM : (-a / Real.pi < x ∧ x < a / Real.pi) ↔
      ((Real.pi - a) / 2 < (Real.pi / 2) * (x + 1) ∧
        (Real.pi / 2) * (x + 1) < (Real.pi + a) / 2) := by
    constructor <;> intro ⟨h1, h2⟩
    · have hm1 : -a < x * Real.pi := (div_lt_iff₀ hpi).mp h1
      have hm2 : x * Real.pi < a := (lt_div_iff₀ hpi).mp h2
      exact ⟨by linarith, by linarith⟩
    · exact ⟨(div_lt_iff₀ hpi).mpr (by linarith), (lt_div_iff₀ hpi).mpr (by linarith)⟩
  have hR : (a / Real.pi < x ∧ x < 1) ↔
      ((Real.pi + a) / 2 < (Real.pi / 2) * (x + 1) ∧ (Real.pi / 2) * (x + 1) < Real.pi) := by
    constructor <;> intro ⟨h1, h2⟩
    · have hm1 : a < x * Real.pi := (div_lt_iff₀ hpi).mp h1
      exact ⟨by linarith, by nlinarith⟩
    · exact ⟨(div_lt_iff₀ hpi).mpr (by linarith), by nlinarith⟩
  simp only [mem_union, mem_Ioo]
  tauto

/-- Piecewise spectral equivalence under the `[0, π], D = 1 / 2` to `[-1, 1], D = 1` conversion:
for any function `ψ` that is `C²` on the three open subintervals
`(0, (π - a) / 2) ∪ ((π - a) / 2, (π + a) / 2) ∪ ((π + a) / 2, π)`, `E` is an eigenvalue of
`Ĥ_rect` on those open subintervals if and only if `(π² / 2) (E - V₀)` is an eigenvalue of the
converted operator on `(-1, -a / π) ∪ (-a / π, a / π) ∪ (a / π, 1)`, preserving global `C¹`
regularity, Dirichlet boundary conditions, and the zero-energy ground-state condition `E = V₀`. -/
theorem rectWell_eigen_iff_rescaled {ψ : ℝ → ℝ} {a : ℝ} (V₀ E : ℝ)
    (hψ : ∀ y ∈ Ioo 0 ((Real.pi - a) / 2) ∪ Ioo ((Real.pi - a) / 2) ((Real.pi + a) / 2) ∪
        Ioo ((Real.pi + a) / 2) Real.pi, ContDiffAt ℝ 2 ψ y) :
    ((∀ y ∈ Ioo 0 ((Real.pi - a) / 2) ∪ Ioo ((Real.pi - a) / 2) ((Real.pi + a) / 2) ∪
          Ioo ((Real.pi + a) / 2) Real.pi,
        schrodingerOp (1 / 2) (rectWellPotential a V₀) ψ y = E * ψ y) ↔
      (∀ x ∈ Ioo (-1) (-a / Real.pi) ∪ Ioo (-a / Real.pi) (a / Real.pi) ∪
            Ioo (a / Real.pi) 1,
        schrodingerOp 1 (fun z ↦ (Real.pi ^ 2 / 2) * (rectWellRescaled a V₀ z - V₀))
          (fun z ↦ ψ ((Real.pi / 2) * (z + 1))) x =
        ((Real.pi ^ 2 / 2) * (E - V₀)) * ψ ((Real.pi / 2) * (x + 1)))) ∧
      (ContDiff ℝ 1 ψ ↔ ContDiff ℝ 1 (fun z ↦ ψ ((Real.pi / 2) * (z + 1)))) ∧
      ((ψ 0 = 0 ∧ ψ Real.pi = 0) ↔
        (ψ ((Real.pi / 2) * ((-1 : ℝ) + 1)) = 0 ∧
          ψ ((Real.pi / 2) * ((1 : ℝ) + 1)) = 0)) ∧
      (E = V₀ ↔ (Real.pi ^ 2 / 2) * (E - V₀) = 0) := by
  have hpi2 : Real.pi ^ 2 / 2 ≠ 0 := by positivity
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro h x hx
    have hy_mem := (affineBoxMap_mem_open_regions_iff a x).mpr hx
    rw [schrodingerOp_rectWellRescaled_conversion (hψ _ hy_mem) a V₀]
    have hy := h ((Real.pi / 2) * (x + 1)) hy_mem
    rw [schrodingerOp_apply] at hy ⊢
    linear_combination (Real.pi ^ 2 / 2) * hy
  · intro h y hy
    set x := 2 * y / Real.pi - 1
    have hxy : (Real.pi / 2) * (x + 1) = y := by
      simp only [x]
      field_simp [Real.pi_pos.ne']
      ring
    have hx_mem : x ∈ Ioo (-1) (-a / Real.pi) ∪ Ioo (-a / Real.pi) (a / Real.pi) ∪
        Ioo (a / Real.pi) 1 :=
      (affineBoxMap_mem_open_regions_iff a x).mp (by rwa [hxy])
    have hx := h x hx_mem
    have hψy : ContDiffAt ℝ 2 ψ ((Real.pi / 2) * (x + 1)) := by rw [hxy]; exact hψ y hy
    rw [schrodingerOp_rectWellRescaled_conversion hψy a V₀, hxy] at hx
    have hsub : schrodingerOp (1 / 2) (fun z ↦ rectWellPotential a V₀ z - V₀) ψ y =
        (E - V₀) * ψ y := by
      apply mul_left_cancel₀ hpi2
      linarith
    rw [schrodingerOp_apply] at hsub ⊢
    linarith
  · intro hcd
    exact hcd.comp (contDiff_const.mul (contDiff_id.add contDiff_const))
  · intro hcd
    have hinv : ψ = fun y ↦ (fun z ↦ ψ ((Real.pi / 2) * (z + 1))) (2 * y / Real.pi - 1) := by
      funext y
      congr 1
      field_simp [Real.pi_pos.ne']
      ring
    rw [hinv]
    exact hcd.comp (((contDiff_const.mul contDiff_id).div_const Real.pi).sub contDiff_const)
  · rw [affineBoxMap_endpoints.1, affineBoxMap_endpoints.2.2]
  · rw [mul_eq_zero, or_iff_right hpi2, sub_eq_zero]

/-- Wiring Section III.B to Section IV.A: for every `0 < a < π` and amplitude `β`, the relocated
zero-energy ground state `ψs(x) = rectWellGroundState a β ((π / 2) (x + 1))` on `[-1, 1]` is
globally `C¹`, satisfies Dirichlet boundary conditions at `±1`, and solves the converted
zero-energy Schrödinger equation on `(-1, -a / π) ∪ (-a / π, a / π) ∪ (a / π, 1)`. -/
theorem rectWellGroundState_rescaled_solves_eq {a : ℝ} (ha0 : 0 < a) (hapi : a < Real.pi)
    (β : ℝ) :
    let ψs : ℝ → ℝ := fun z ↦ rectWellGroundState a β ((Real.pi / 2) * (z + 1))
    ContDiff ℝ 1 ψs ∧
      (ψs (-1) = 0 ∧ ψs 1 = 0) ∧
      ∀ x ∈ Ioo (-1) (-a / Real.pi) ∪ Ioo (-a / Real.pi) (a / Real.pi) ∪
          Ioo (a / Real.pi) 1,
        schrodingerOp 1
          (fun z ↦ (Real.pi ^ 2 / 2) *
            (rectWellRescaled a (rectWellBarrierHeight a) z - rectWellBarrierHeight a))
          ψs x = 0 := by
  have hC2 : ∀ y ∈ Ioo 0 ((Real.pi - a) / 2) ∪ Ioo ((Real.pi - a) / 2) ((Real.pi + a) / 2) ∪
      Ioo ((Real.pi + a) / 2) Real.pi, ContDiffAt ℝ 2 (rectWellGroundState a β) y := by
    intro y hy
    rcases hy with (hyL | hyM) | hyR
    · have hev : rectWellGroundState a β =ᶠ[𝓝 y]
          fun z ↦ β * Real.sin (Real.pi * z / (Real.pi - a)) := by
        filter_upwards [Iio_mem_nhds hyL.2] with z hz
        simp [rectWellGroundState_apply, mem_Iio.mp hz]
      exact (ContDiff.contDiffAt (by fun_prop)).congr_of_eventuallyEq hev
    · have hev : rectWellGroundState a β =ᶠ[𝓝 y] fun _ ↦ β := by
        filter_upwards [Ioo_mem_nhds hyM.1 hyM.2] with z hz
        simp [rectWellGroundState_apply, not_lt.mpr hz.1.le, hz.2.le]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hev : rectWellGroundState a β =ᶠ[𝓝 y]
          fun z ↦ β * Real.sin (Real.pi * (Real.pi - z) / (Real.pi - a)) := by
        filter_upwards [Ioi_mem_nhds hyR.1] with z hz
        have hz' : (Real.pi + a) / 2 < z := mem_Ioi.mp hz
        simp [rectWellGroundState_apply, show ¬ z < (Real.pi - a) / 2 by linarith,
          not_le.mpr hz']
      exact (ContDiff.contDiffAt (by fun_prop)).congr_of_eventuallyEq hev
  have heqv := rectWell_eigen_iff_rescaled (rectWellBarrierHeight a) (rectWellBarrierHeight a) hC2
  have hode : ∀ y ∈ Ioo 0 ((Real.pi - a) / 2) ∪ Ioo ((Real.pi - a) / 2) ((Real.pi + a) / 2) ∪
      Ioo ((Real.pi + a) / 2) Real.pi,
      schrodingerOp (1 / 2) (rectWellPotential a (rectWellBarrierHeight a))
        (rectWellGroundState a β) y =
      rectWellBarrierHeight a * rectWellGroundState a β y := by
    intro y hy
    have h0 := rectWellGroundState_solves_renormalized_eq (β := β) ha0 hapi hy
    rw [schrodingerOp_apply] at h0 ⊢
    linarith
  refine ⟨heqv.2.1.mp (rectWellGroundState_contDiff_one ha0 hapi β),
    heqv.2.2.1.mp (rectWellGroundState_dirichlet ha0 hapi β), fun x hx ↦ ?_⟩
  have hres := heqv.1.mp hode x hx
  simpa [sub_self, mul_zero, zero_mul] using hres

/-- Scaling law for the Feynman–Kac potential of the box-rescaled monomial confining potential
`U_L(x) = U(x / L)` on `[-L, L]`. -/
theorem feynmanKacPotential_monomial_rescaled {m : ℕ} (hm : 2 ≤ m) {L : ℝ} (hL : L ≠ 0)
    (κ x : ℝ) :
    feynmanKacPotential 1 (fun y ↦ monomialPotential m κ (y / L)) x =
      superharmonicPotential m κ (x / L) / L ^ 2 := by
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hderiv1 : deriv (fun y ↦ monomialPotential m κ (y / L)) =
      fun y ↦ (κ / L) * (y / L) ^ (m - 1) := by
    funext y
    have hfn : (fun z ↦ monomialPotential m κ (z / L)) =
        fun z ↦ (κ / (m : ℝ)) * (z / L) ^ m := by
      funext z; exact monomialPotential_apply m κ (z / L)
    rw [hfn]
    have hdiv : HasDerivAt (fun z : ℝ ↦ z / L) (1 / L) y := (hasDerivAt_id' y).div_const L
    have hpow : HasDerivAt (fun z : ℝ ↦ (z / L) ^ m)
        ((m : ℝ) * (y / L) ^ (m - 1) * (1 / L)) y := by
      convert hdiv.pow m using 1
    rw [(hpow.const_mul (κ / (m : ℝ))).deriv]
    field_simp [hm_ne, hL]
  have hderiv2 : deriv (fun y ↦ -deriv (fun z ↦ monomialPotential m κ (z / L)) y) x =
      -(κ * ((m : ℝ) - 1) / L ^ 2) * (x / L) ^ (m - 2) := by
    rw [hderiv1]
    have hdiv : HasDerivAt (fun z : ℝ ↦ z / L) (1 / L) x := (hasDerivAt_id' x).div_const L
    have hpow : HasDerivAt (fun z : ℝ ↦ (z / L) ^ (m - 1))
        (((m - 1 : ℕ) : ℝ) * (x / L) ^ (m - 1 - 1) * (1 / L)) x := by
      convert hdiv.pow (m - 1) using 1
    have hneg : HasDerivAt (fun y : ℝ ↦ -((κ / L) * (y / L) ^ (m - 1)))
        (-((κ / L) * (((m - 1 : ℕ) : ℝ) * (x / L) ^ (m - 1 - 1) * (1 / L)))) x :=
      (hpow.const_mul (κ / L)).neg
    rw [hneg.deriv, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hsub : m - 1 - 1 = m - 2 := by omega
    rw [hsub]
    field_simp [hL]
  rw [feynmanKacPotential_apply, superharmonicPotential_apply, hderiv2, hderiv1]
  have hexp : ((x / L) ^ (m - 1)) ^ 2 = (x / L) ^ (m - 2) * (x / L) ^ m := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hsq : (-((κ / L) * (x / L) ^ (m - 1))) ^ 2 =
      (κ / L) ^ 2 * ((x / L) ^ (m - 2) * (x / L) ^ m) := by
    rw [← hexp]
    ring
  rw [hsq]
  field_simp [hL]
  ring

/-- For `L > 0`, the box-rescaled superharmonic potential attains its global minimum at
`|x| = L * minLocation m κ`, with rescaled boundary distance `L * boundaryDistance m κ`. -/
theorem rescaled_superharmonic_minLocation {m : ℕ} (heven : Even m) (hm : 4 ≤ m)
    {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L) (x : ℝ) :
    superharmonicPotential m κ (L * minLocation m κ / L) / L ^ 2 ≤
        superharmonicPotential m κ (x / L) / L ^ 2 ∧
      (superharmonicPotential m κ (x / L) / L ^ 2 =
          superharmonicPotential m κ (L * minLocation m κ / L) / L ^ 2 ↔
        |x| = L * minLocation m κ) ∧
      |L - L * minLocation m κ| = L * boundaryDistance m κ := by
  have hmin := superharmonicPotential_minLocation_le heven hm hκ (x / L)
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
  have hcancel : L * minLocation m κ / L = minLocation m κ := mul_div_cancel_left₀ _ hL.ne'
  rw [hcancel]
  refine ⟨div_le_div_of_nonneg_right hmin.1 hL2.le, ?_, ?_⟩
  · rw [div_left_inj₀ hL2.ne', hmin.2.1, abs_div, abs_of_pos hL, div_eq_iff hL.ne', mul_comm]
  · rw [boundaryDistance_def, show L - L * minLocation m κ = L * (1 - minLocation m κ) by ring,
      abs_mul, abs_of_pos hL]

/-- For the rescaling `L = π / 2`, the fitted barrier width `a = π - 4 ((π / 2) Δ)` equals
`π * neumannCutHalfWidth m κ`. -/
theorem fitted_barrier_width_eq_pi_mul_neumannCutHalfWidth (m : ℕ) (κ : ℝ) :
    Real.pi - 4 * ((Real.pi / 2) * boundaryDistance m κ) =
      Real.pi * neumannCutHalfWidth m κ := by
  rw [neumannCutHalfWidth_def]
  ring

/-! ### Part 2: Neumann Laplacian `-Δ_𝒩` on `[-L, L]` (Remark 1, Eqs. (29)–(30)) -/

/-- Exact eigenvalue equation `-Δ_𝒩 ψ_n = E_n ψ_n` for the Neumann Laplacian on `[-L, L]`. -/
theorem neumannEigenfunction_ode (L : ℝ) (n : ℕ) (x : ℝ) :
    schrodingerOp 1 (fun _ ↦ 0) (neumannEigenfunction L n) x =
      neumannEigenvalue L n * neumannEigenfunction L n x := by
  by_cases hn : n = 0
  · subst hn
    have hfun : neumannEigenfunction L 0 = fun _ ↦ 1 / Real.sqrt (2 * L) := by
      funext y; simp [neumannEigenfunction_apply]
    rw [schrodingerOp_apply, neumannEigenvalue_def, hfun, deriv_const', deriv_const']
    ring
  · set ω : ℝ := (n : ℝ) * Real.pi / (2 * L)
    set A : ℝ := 1 / Real.sqrt L
    have hfun : neumannEigenfunction L n = fun y ↦ A * Real.cos (ω * (y + L)) := by
      funext y; simp [neumannEigenfunction_apply, hn, A, ω]
    have hd1 : deriv (neumannEigenfunction L n) = fun y ↦ -A * ω * Real.sin (ω * (y + L)) := by
      funext y
      rw [hfun]
      exact (hasDerivAt_cos_affine A ω L y).deriv
    have hd2 : deriv (deriv (neumannEigenfunction L n)) x =
        -A * ω ^ 2 * Real.cos (ω * (x + L)) := by
      rw [hd1]
      rw [(hasDerivAt_sin_affine (-A * ω) ω L x).deriv]
      ring
    rw [schrodingerOp_apply, hd2, hfun, neumannEigenvalue_def]
    simp only [ω]
    ring

/-- Reflecting (Neumann) boundary conditions `ψ_n'(-L) = 0 = ψ_n'(L)` for all `n : ℕ`. -/
theorem neumannEigenfunction_bc {L : ℝ} (hL : 0 < L) (n : ℕ) :
    deriv (neumannEigenfunction L n) (-L) = 0 ∧ deriv (neumannEigenfunction L n) L = 0 := by
  by_cases hn : n = 0
  · subst hn
    have hfun : neumannEigenfunction L 0 = fun _ ↦ 1 / Real.sqrt (2 * L) := by
      funext y; simp [neumannEigenfunction_apply]
    rw [hfun, deriv_const']
    exact ⟨rfl, rfl⟩
  · set ω : ℝ := (n : ℝ) * Real.pi / (2 * L)
    set A : ℝ := 1 / Real.sqrt L
    have hfun : neumannEigenfunction L n = fun y ↦ A * Real.cos (ω * (y + L)) := by
      funext y; simp [neumannEigenfunction_apply, hn, A, ω]
    have hd1 : ∀ x, deriv (neumannEigenfunction L n) x = -A * ω * Real.sin (ω * (x + L)) := by
      intro x
      rw [hfun]
      exact (hasDerivAt_cos_affine A ω L x).deriv
    constructor
    · rw [hd1 (-L), neg_add_cancel, mul_zero, Real.sin_zero, mul_zero]
    · rw [hd1 L]
      have harg : ω * (L + L) = (n : ℝ) * Real.pi := by
        simp only [ω]; field_simp [hL.ne']; ring
      rw [harg, Real.sin_nat_mul_pi, mul_zero]

/-- Each Neumann eigenmode `Ψ_n(x, t) = exp (-E_n t) ψ_n(x)` solves the one-dimensional
diffusion equation `∂_t Ψ = ∂_{xx} Ψ` with reflecting boundary conditions at `±L`. -/
theorem neumannDiffusionMode_pde_and_bc {L : ℝ} (hL : 0 < L) (n : ℕ) (x t : ℝ) :
    deriv (fun s ↦ Real.exp (-neumannEigenvalue L n * s) * neumannEigenfunction L n x) t =
        deriv (deriv (fun y ↦ Real.exp (-neumannEigenvalue L n * t) *
          neumannEigenfunction L n y)) x ∧
      deriv (fun y ↦ Real.exp (-neumannEigenvalue L n * t) *
        neumannEigenfunction L n y) (-L) = 0 ∧
      deriv (fun y ↦ Real.exp (-neumannEigenvalue L n * t) *
        neumannEigenfunction L n y) L = 0 := by
  set c := Real.exp (-neumannEigenvalue L n * t)
  have hexp : HasDerivAt (fun s ↦ Real.exp (-neumannEigenvalue L n * s))
      (Real.exp (-neumannEigenvalue L n * t) * (-neumannEigenvalue L n)) t := by
    have h1 : HasDerivAt (fun s ↦ -neumannEigenvalue L n * s) (-neumannEigenvalue L n) t := by
      simpa using (hasDerivAt_id t).const_mul (-neumannEigenvalue L n)
    exact h1.exp
  have hdt : deriv (fun s ↦ Real.exp (-neumannEigenvalue L n * s) * neumannEigenfunction L n x) t =
      c * (-neumannEigenvalue L n * neumannEigenfunction L n x) := by
    rw [(hexp.mul_const (neumannEigenfunction L n x)).deriv]
    ring
  have hdx1 : deriv (fun y ↦ c * neumannEigenfunction L n y) =
      fun y ↦ c * deriv (neumannEigenfunction L n) y := by
    funext y
    exact deriv_const_mul_field c
  have hdx2 : deriv (deriv (fun y ↦ c * neumannEigenfunction L n y)) x =
      c * deriv (deriv (neumannEigenfunction L n)) x := by
    rw [hdx1, deriv_const_mul_field c]
  have hode := neumannEigenfunction_ode L n x
  rw [schrodingerOp_apply] at hode
  have hbc := neumannEigenfunction_bc hL n
  refine ⟨?_, ?_, ?_⟩
  · rw [hdt, hdx2]
    linear_combination c * hode
  · simp only [hdx1, hbc.1, mul_zero]
  · simp only [hdx1, hbc.2, mul_zero]

/-- Exact `L²([-L, L])`-orthonormality of the Neumann Laplacian eigenfunctions for all
`m, n : ℕ`. -/
theorem neumannEigenfunction_orthonormal {L : ℝ} (hL : 0 < L) (m n : ℕ) :
    ∫ x in (-L)..L, neumannEigenfunction L m x * neumannEigenfunction L n x =
      if m = n then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    by_cases hn : n = 0
    · subst hn
      simp only [neumannEigenfunction_apply, ↓reduceIte]
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hrt : Real.sqrt (2 * L) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hsq : Real.sqrt (2 * L) ^ 2 = 2 * L := Real.sq_sqrt (by positivity)
      calc (L - -L) * (1 / Real.sqrt (2 * L) * (1 / Real.sqrt (2 * L)))
          = (2 * L) / Real.sqrt (2 * L) ^ 2 := by ring
        _ = (2 * L) / (2 * L) := by rw [hsq]
        _ = 1 := div_self (by positivity)
    · simp only [neumannEigenfunction_apply, ↓reduceIte, hn, Ne.symm hn]
      have hfn : (fun x ↦ 1 / Real.sqrt (2 * L) *
          (1 / Real.sqrt L * Real.cos ((n : ℝ) * Real.pi / (2 * L) * (x + L)))) =
          fun x ↦ (1 / Real.sqrt (2 * L) * (1 / Real.sqrt L)) *
            Real.cos (((n : ℤ) : ℝ) * Real.pi / (2 * L) * (x + L)) := by
        funext x; simp only [Int.cast_natCast]; ring
      rw [hfn, intervalIntegral.integral_const_mul,
        intervalIntegral_cos_int_mul_pi hL (Int.natCast_ne_zero.mpr hn), mul_zero]
  · by_cases hn : n = 0
    · subst hn
      simp only [neumannEigenfunction_apply, hm, ↓reduceIte]
      have hfn : (fun x ↦ 1 / Real.sqrt L * Real.cos ((m : ℝ) * Real.pi / (2 * L) * (x + L)) *
          (1 / Real.sqrt (2 * L))) =
          fun x ↦ (1 / Real.sqrt L * (1 / Real.sqrt (2 * L))) *
            Real.cos (((m : ℤ) : ℝ) * Real.pi / (2 * L) * (x + L)) := by
        funext x; simp only [Int.cast_natCast]; ring
      rw [hfn, intervalIntegral.integral_const_mul,
        intervalIntegral_cos_int_mul_pi hL (Int.natCast_ne_zero.mpr hm), mul_zero]
    · simp only [neumannEigenfunction_apply, hm, hn, ↓reduceIte]
      have hprod : ∀ x : ℝ,
          1 / Real.sqrt L * Real.cos ((m : ℝ) * Real.pi / (2 * L) * (x + L)) *
            (1 / Real.sqrt L * Real.cos ((n : ℝ) * Real.pi / (2 * L) * (x + L))) =
          (1 / (2 * L)) *
            (Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi / (2 * L) * (x + L)) +
              1 * Real.cos ((((m + n : ℕ) : ℤ) : ℝ) * Real.pi / (2 * L) * (x + L))) := by
        intro x
        have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL.le
        have hadd := Real.cos_add ((m : ℝ) * Real.pi / (2 * L) * (x + L))
          ((n : ℝ) * Real.pi / (2 * L) * (x + L))
        have hsub := Real.cos_sub ((m : ℝ) * Real.pi / (2 * L) * (x + L))
          ((n : ℝ) * Real.pi / (2 * L) * (x + L))
        have h1 : (m : ℝ) * Real.pi / (2 * L) * (x + L) -
            (n : ℝ) * Real.pi / (2 * L) * (x + L) =
            (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi / (2 * L) * (x + L) := by
          push_cast; ring
        have h2 : (m : ℝ) * Real.pi / (2 * L) * (x + L) +
            (n : ℝ) * Real.pi / (2 * L) * (x + L) =
            (((m + n : ℕ) : ℤ) : ℝ) * Real.pi / (2 * L) * (x + L) := by
          push_cast; ring
        rw [h1] at hsub
        rw [h2] at hadd
        have hA : Real.cos ((m : ℝ) * Real.pi / (2 * L) * (x + L)) *
            Real.cos ((n : ℝ) * Real.pi / (2 * L) * (x + L)) =
            (Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi / (2 * L) * (x + L)) +
              Real.cos ((((m + n : ℕ) : ℤ) : ℝ) * Real.pi / (2 * L) * (x + L))) / 2 := by
          linarith
        calc 1 / Real.sqrt L * Real.cos ((m : ℝ) * Real.pi / (2 * L) * (x + L)) *
              (1 / Real.sqrt L * Real.cos ((n : ℝ) * Real.pi / (2 * L) * (x + L)))
            = (1 / (Real.sqrt L * Real.sqrt L)) *
                (Real.cos ((m : ℝ) * Real.pi / (2 * L) * (x + L)) *
                  Real.cos ((n : ℝ) * Real.pi / (2 * L) * (x + L))) := by ring
          _ = (1 / L) *
                ((Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi / (2 * L) * (x + L)) +
                  Real.cos ((((m + n : ℕ) : ℤ) : ℝ) * Real.pi / (2 * L) * (x + L))) / 2) := by
              rw [hsq, hA]
          _ = (1 / (2 * L)) *
                (Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi / (2 * L) * (x + L)) +
                  1 * Real.cos ((((m + n : ℕ) : ℤ) : ℝ) * Real.pi / (2 * L) * (x + L))) := by ring
      simp_rw [hprod]
      exact intervalIntegral_cos_pm_cos hL (Nat.one_le_iff_ne_zero.mpr hm)
        (Nat.one_le_iff_ne_zero.mpr hn) 1

/-- Specialization of the Neumann Laplacian spectrum to the unit interval `[-1, 1]`. -/
theorem neumannEigenvalue_one_spec :
    neumannEigenvalue 1 0 = 0 ∧
      neumannEigenvalue 1 1 = Real.pi ^ 2 / 4 ∧
      ∀ n : ℕ, neumannEigenvalue 1 n = (n : ℝ) ^ 2 * neumannEigenvalue 1 1 := by
  refine ⟨?_, ?_, fun n ↦ ?_⟩
  · simp [neumannEigenvalue_def]
  · rw [neumannEigenvalue_def]; ring
  · rw [neumannEigenvalue_def, neumannEigenvalue_def]; ring

/-! ### Part 3: Dirichlet Laplacian `-Δ_𝒟` on `[-L, L]` (Remark 2) -/

/-- Exact eigenvalue equation `-Δ_𝒟 ψ_n = E_n ψ_n` for the Dirichlet Laplacian on `[-L, L]`. -/
theorem dirichletEigenfunction_ode (L : ℝ) (n : ℕ) (x : ℝ) :
    schrodingerOp 1 (fun _ ↦ 0) (dirichletEigenfunction L n) x =
      dirichletEigenvalue L n * dirichletEigenfunction L n x := by
  set ω : ℝ := (n : ℝ) * Real.pi / (2 * L)
  set A : ℝ := 1 / Real.sqrt L
  have hfun : dirichletEigenfunction L n = fun y ↦ A * Real.sin (ω * (y + L)) := by
    funext y; simp [dirichletEigenfunction_apply, A, ω]
  have hd1 : deriv (dirichletEigenfunction L n) = fun y ↦ A * ω * Real.cos (ω * (y + L)) := by
    funext y
    rw [hfun]
    exact (hasDerivAt_sin_affine A ω L y).deriv
  have hd2 : deriv (deriv (dirichletEigenfunction L n)) x =
      -A * ω ^ 2 * Real.sin (ω * (x + L)) := by
    rw [hd1]
    rw [(hasDerivAt_cos_affine (A * ω) ω L x).deriv]
    ring
  rw [schrodingerOp_apply, hd2, hfun, dirichletEigenvalue_def]
  simp only [ω]
  ring

/-- Dirichlet boundary conditions `ψ_n(-L) = 0 = ψ_n(L)` on `[-L, L]`. -/
theorem dirichletEigenfunction_bc {L : ℝ} (hL : 0 < L) (n : ℕ) :
    dirichletEigenfunction L n (-L) = 0 ∧ dirichletEigenfunction L n L = 0 := by
  constructor
  · simp [dirichletEigenfunction_apply]
  · rw [dirichletEigenfunction_apply]
    have harg : (n : ℝ) * Real.pi / (2 * L) * (L + L) = (n : ℝ) * Real.pi := by
      field_simp [hL.ne']; ring
    rw [harg, Real.sin_nat_mul_pi, mul_zero]

/-- Strict positivity of the Dirichlet Laplacian spectrum on `[-L, L]` for `n ≥ 1`. -/
theorem dirichletEigenvalue_pos {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) :
    0 < dirichletEigenvalue L n := by
  rw [dirichletEigenvalue_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn' : (0 : ℝ) < (n : ℝ) := by positivity
  positivity

/-- Exact `L²([-L, L])`-orthonormality of the Dirichlet Laplacian eigenfunctions for all
`m, n ≥ 1`. -/
theorem dirichletEigenfunction_orthonormal {L : ℝ} (hL : 0 < L) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∫ x in (-L)..L, dirichletEigenfunction L m x * dirichletEigenfunction L n x =
      if m = n then 1 else 0 := by
  simp only [dirichletEigenfunction_apply]
  have hprod : ∀ x : ℝ,
      1 / Real.sqrt L * Real.sin ((m : ℝ) * Real.pi / (2 * L) * (x + L)) *
        (1 / Real.sqrt L * Real.sin ((n : ℝ) * Real.pi / (2 * L) * (x + L))) =
      (1 / (2 * L)) *
        (Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi / (2 * L) * (x + L)) +
          (-1) * Real.cos ((((m + n : ℕ) : ℤ) : ℝ) * Real.pi / (2 * L) * (x + L))) := by
    intro x
    have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL.le
    have hadd := Real.cos_add ((m : ℝ) * Real.pi / (2 * L) * (x + L))
      ((n : ℝ) * Real.pi / (2 * L) * (x + L))
    have hsub := Real.cos_sub ((m : ℝ) * Real.pi / (2 * L) * (x + L))
      ((n : ℝ) * Real.pi / (2 * L) * (x + L))
    have h1 : (m : ℝ) * Real.pi / (2 * L) * (x + L) -
        (n : ℝ) * Real.pi / (2 * L) * (x + L) =
        (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi / (2 * L) * (x + L) := by
      push_cast; ring
    have h2 : (m : ℝ) * Real.pi / (2 * L) * (x + L) +
        (n : ℝ) * Real.pi / (2 * L) * (x + L) =
        (((m + n : ℕ) : ℤ) : ℝ) * Real.pi / (2 * L) * (x + L) := by
      push_cast; ring
    rw [h1] at hsub
    rw [h2] at hadd
    have hA : Real.sin ((m : ℝ) * Real.pi / (2 * L) * (x + L)) *
        Real.sin ((n : ℝ) * Real.pi / (2 * L) * (x + L)) =
        (Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi / (2 * L) * (x + L)) -
          Real.cos ((((m + n : ℕ) : ℤ) : ℝ) * Real.pi / (2 * L) * (x + L))) / 2 := by
      linarith
    calc 1 / Real.sqrt L * Real.sin ((m : ℝ) * Real.pi / (2 * L) * (x + L)) *
          (1 / Real.sqrt L * Real.sin ((n : ℝ) * Real.pi / (2 * L) * (x + L)))
        = (1 / (Real.sqrt L * Real.sqrt L)) *
            (Real.sin ((m : ℝ) * Real.pi / (2 * L) * (x + L)) *
              Real.sin ((n : ℝ) * Real.pi / (2 * L) * (x + L))) := by ring
      _ = (1 / L) *
            ((Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi / (2 * L) * (x + L)) -
              Real.cos ((((m + n : ℕ) : ℤ) : ℝ) * Real.pi / (2 * L) * (x + L))) / 2) := by
          rw [hsq, hA]
      _ = (1 / (2 * L)) *
            (Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi / (2 * L) * (x + L)) +
              (-1) * Real.cos ((((m + n : ℕ) : ℤ) : ℝ) * Real.pi / (2 * L) * (x + L))) := by ring
  simp_rw [hprod]
  exact intervalIntegral_cos_pm_cos hL hm hn (-1)

/-! ### Part 4: Zero-energy sensitivity and parameter detuning (Section IV.B) -/

/-- Exact derivative of the zero-energy barrier height curve `V₀(a) = π² / (2 (π - a)²)`
for `a < π`. -/
theorem hasDerivAt_rectWellBarrierHeight {a : ℝ} (hapi : a < Real.pi) :
    HasDerivAt rectWellBarrierHeight (Real.pi ^ 2 / (Real.pi - a) ^ 3) a := by
  have hpa : Real.pi - a ≠ 0 := sub_ne_zero.mpr hapi.ne'
  have hfn : rectWellBarrierHeight = fun x ↦ Real.pi ^ 2 / (2 * (Real.pi - x) ^ 2) :=
    funext rectWellBarrierHeight_def
  rw [hfn]
  have hsub : HasDerivAt (fun x : ℝ ↦ Real.pi - x) (-1) a := (hasDerivAt_id' a).const_sub Real.pi
  have hden : HasDerivAt (fun x : ℝ ↦ 2 * (Real.pi - x) ^ 2)
      (2 * (2 * (Real.pi - a) * (-1))) a := by
    simpa using (hsub.pow 2).const_mul (2 : ℝ)
  have hinv := hden.inv (by positivity : 2 * (Real.pi - a) ^ 2 ≠ 0)
  have hmul : HasDerivAt (fun x : ℝ ↦ Real.pi ^ 2 * (2 * (Real.pi - x) ^ 2)⁻¹)
      (Real.pi ^ 2 * (-(2 * (2 * (Real.pi - a) * (-1))) / (2 * (Real.pi - a) ^ 2) ^ 2)) a :=
    hinv.const_mul (Real.pi ^ 2)
  convert hmul using 1
  · funext x; ring
  · field_simp [hpa]

/-- The sensitivity `V₀'(a)` diverges to `+∞` as `a → π⁻`. -/
theorem tendsto_deriv_rectWellBarrierHeight_nhdsWithin_pi :
    Tendsto (deriv rectWellBarrierHeight) (𝓝[<] Real.pi) atTop := by
  have hsub : Tendsto (fun a : ℝ ↦ Real.pi - a) (𝓝[<] Real.pi) (𝓝 0) := by
    have h0 : Tendsto (fun a : ℝ ↦ Real.pi - a) (𝓝 Real.pi) (𝓝 (Real.pi - Real.pi)) :=
      tendsto_const_nhds.sub tendsto_id
    simpa using h0.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun a : ℝ ↦ (Real.pi - a) ^ 3) (𝓝[<] Real.pi) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using hsub.pow 3, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with a ha
    have hpa : 0 < Real.pi - a := sub_pos.mpr (mem_Iio.mp ha)
    exact mem_Ioi.mpr (by positivity)
  have hmul : Tendsto (fun a : ℝ ↦ Real.pi ^ 2 / (Real.pi - a) ^ 3) (𝓝[<] Real.pi) atTop := by
    simpa [div_eq_mul_inv] using
      Filter.Tendsto.const_mul_atTop (sq_pos_of_pos Real.pi_pos)
        (tendsto_inv_nhdsGT_zero.comp hden)
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (hasDerivAt_rectWellBarrierHeight (mem_Iio.mp ha)).deriv.symm

/-- Exact verification that the parameter pair `(a = 2.77, V₀ = 35.56)` does not lie on the
sharp zero-energy curve: `35.56 < V₀(2.77)`. -/
theorem rectWellBarrierHeight_277_gt :
    (35.56 : ℝ) < rectWellBarrierHeight 2.77 := by
  rw [rectWellBarrierHeight_def]
  have hlo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hhi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpa : 0 < Real.pi - 2.77 := by linarith
  have hden : 0 < 2 * (Real.pi - 2.77) ^ 2 := by positivity
  rw [lt_div_iff₀ hden]
  have hnum : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hgap : (Real.pi - 2.77) ^ 2 < (3.1416 - 2.77) ^ 2 := by nlinarith
  nlinarith

/-- Consequently, the exact zero-energy barrier width for `V₀ = 35.56` is strictly smaller
than `2.77`. -/
theorem rectWellBarrierWidth_3556_lt :
    rectWellBarrierWidth 35.56 < (2.77 : ℝ) := by
  have hmem : rectWellBarrierWidth 35.56 ∈ Ioo 0 Real.pi :=
    rectWellBarrierWidth_mem_Ioo (by norm_num)
  have h277 : (2.77 : ℝ) ∈ Ioo 0 Real.pi := ⟨by norm_num, by linarith [Real.pi_gt_d4]⟩
  have hV : (35.56 : ℝ) = rectWellBarrierHeight (rectWellBarrierWidth 35.56) :=
    (rectWellBarrierWidth_iff_height hmem.2 (by norm_num)).mp rfl
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [← heq] at hV
    linarith [rectWellBarrierHeight_277_gt]
  · have hmono := strictMonoOn_rectWellBarrierHeight h277 hmem hlt
    linarith [rectWellBarrierHeight_277_gt]

/-! ### Part 5: Neumann cut on `[-1 + 2 Δ, 1 - 2 Δ]` (Section IV.C, Fig. 12, Table V) -/

/-- For all `m ≥ 4`, the contracted Neumann-cut half-widths satisfy the strict ordering
`0 < L_cut(m, m²) < L_cut(m, m) < 1`. -/
theorem neumannCutHalfWidth_bounds {m : ℕ} (hm : 4 ≤ m) :
    0 < neumannCutHalfWidth m ((m : ℝ) ^ 2) ∧
      neumannCutHalfWidth m ((m : ℝ) ^ 2) < neumannCutHalfWidth m (m : ℝ) ∧
      neumannCutHalfWidth m (m : ℝ) < 1 := by
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by linarith
  have hκ1 : (m : ℝ) - 2 < (m : ℝ) := by linarith
  have hκ2 : (m : ℝ) - 2 < (m : ℝ) ^ 2 := by nlinarith
  rw [neumannCutHalfWidth_eq_two_mul_sub_one (by omega) hκ2,
    neumannCutHalfWidth_eq_two_mul_sub_one (by omega) hκ1]
  have hgt_half : (1 / 2 : ℝ) < minLocation m ((m : ℝ) ^ 2) := by
    have hnat : (m : ℝ) ^ 2 < 2 ^ m * ((m : ℝ) - 2) := by
      have h := sq_lt_two_pow_mul_sub_two hm
      have hcast : ((m ^ 2 : ℕ) : ℝ) < ((2 ^ m * (m - 2) : ℕ) : ℝ) := by exact_mod_cast h
      rwa [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_ofNat] at hcast
    have hpow_lt : ((1 / 2 : ℝ) ^ m) < ((m : ℝ) - 2) / (m : ℝ) ^ 2 := by
      rw [one_div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hmin_pow : (minLocation m ((m : ℝ) ^ 2)) ^ m = ((m : ℝ) - 2) / (m : ℝ) ^ 2 := by
      rw [minLocation_def, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ ((m : ℝ) - 2) / (m : ℝ) ^ 2),
        one_div_mul_cancel hm_pos.ne', Real.rpow_one]
    have hmin_pos : 0 < minLocation m ((m : ℝ) ^ 2) :=
      minLocation_pos_of_ge_three (by omega) (by positivity)
    by_contra hle
    push Not at hle
    have hpow_le : (minLocation m ((m : ℝ) ^ 2)) ^ m ≤ (1 / 2 : ℝ) ^ m :=
      pow_le_pow_left₀ hmin_pos.le hle m
    linarith
  have hmid : minLocation m ((m : ℝ) ^ 2) < minLocation m (m : ℝ) := by
    rw [minLocation_def, minLocation_def]
    refine Real.rpow_lt_rpow (by positivity) ?_ (by positivity)
    exact div_lt_div_of_pos_left hm2_pos hm_pos (by nlinarith)
  have hlt1 : minLocation m (m : ℝ) < 1 := minLocation_lt_one_of_sub_lt (by omega) hκ1
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Strict spectral ordering between the full Neumann Laplacian on `[-1, 1]`, the `κ = m`
Neumann cut, and the `κ = m²` Neumann cut for all `m ≥ 4` and `n ≥ 1`. -/
theorem neumannCutEigenvalue_ordering {m n : ℕ} (hm : 4 ≤ m) (hn : 1 ≤ n) :
    neumannEigenvalue 1 n < neumannCutEigenvalue m (m : ℝ) n ∧
      neumannCutEigenvalue m (m : ℝ) n < neumannCutEigenvalue m ((m : ℝ) ^ 2) n := by
  rcases neumannCutHalfWidth_bounds hm with ⟨h0, h12, h21⟩
  have hanti := neumannEigenvalue_strictAntiOn hn
  rw [neumannCutEigenvalue_def, neumannCutEigenvalue_def]
  exact ⟨hanti (h0.trans h12) (by norm_num : (1 : ℝ) ∈ Ioi 0) h21,
    hanti h0 (h0.trans h12) h12⟩

/-- Strict monotonicity in `m` of the `κ = m` Neumann-cut eigenvalues: for `4 ≤ m₁ < m₂` and
`n ≥ 1`, increasing `m` strictly lowers every positive Neumann-cut eigenvalue. -/
theorem neumannCutEigenvalue_strictAnti_diag {m₁ m₂ n : ℕ} (hm₁ : 4 ≤ m₁)
    (hlt : m₁ < m₂) (hn : 1 ≤ n) :
    neumannCutEigenvalue m₂ (m₂ : ℝ) n < neumannCutEigenvalue m₁ (m₁ : ℝ) n := by
  let g : ℝ → ℝ := fun x ↦ (1 / x) * Real.log (1 - 2 / x)
  have hg_deriv : ∀ x ∈ Ioi (2 : ℝ),
      HasDerivAt g ((1 / x ^ 2) * (2 / (x - 2) - Real.log (1 - 2 / x))) x := by
    intro x hx
    have hx2 : (2 : ℝ) < x := mem_Ioi.mp hx
    have hx0 : x ≠ 0 := by linarith
    have hx_sub : x - 2 ≠ 0 := by linarith
    have h12 : 1 - 2 / x ≠ 0 := by
      have : 0 < 1 - 2 / x := by
        rw [sub_pos, div_lt_one (by linarith)]
        exact hx2
      exact this.ne'
    have hd1 : HasDerivAt (fun y : ℝ ↦ 1 / y) (-(1 / x ^ 2)) x := by
      simpa [one_div] using (hasDerivAt_inv hx0)
    have hd2 : HasDerivAt (fun y : ℝ ↦ 1 - 2 / y) (2 / x ^ 2) x := by
      have hinv := (hasDerivAt_inv hx0).const_mul (2 : ℝ)
      convert hinv.const_sub 1 using 1
      · funext y; ring
      · ring
    have hdlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 - 2 / y)) ((2 / x ^ 2) / (1 - 2 / x)) x :=
      hd2.log h12
    convert hd1.mul hdlog using 1
    field_simp [hx0, hx_sub, h12]
    ring
  have hg_mono : StrictMonoOn g (Ioi (2 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 2) ?_ fun x hx ↦ ?_
    · exact continuousOn_of_forall_continuousAt fun x hx ↦ (hg_deriv x hx).continuousAt
    · rw [interior_Ioi] at hx
      rw [(hg_deriv x hx).deriv]
      have hx2 : (2 : ℝ) < x := mem_Ioi.mp hx
      have hfrac_pos : 0 < 1 - 2 / x := by
        rw [sub_pos, div_lt_one (by linarith)]
        exact hx2
      have hfrac_lt : 1 - 2 / x < 1 := by
        have : 0 < 2 / x := by positivity
        linarith
      have hlog_neg : Real.log (1 - 2 / x) < 0 := Real.log_neg hfrac_pos hfrac_lt
      have hterm_pos : 0 < 2 / (x - 2) := by
        have : 0 < x - 2 := by linarith
        positivity
      exact mul_pos (by positivity) (by linarith)
  have hmin_eq : ∀ {m : ℕ}, 4 ≤ m → minLocation m (m : ℝ) = Real.exp (g (m : ℝ)) := by
    intro m hm
    have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm0 : (m : ℝ) ≠ 0 := by linarith
    have hbase : ((m : ℝ) - 2) / (m : ℝ) = 1 - 2 / (m : ℝ) := by field_simp [hm0]
    have hpos : 0 < 1 - 2 / (m : ℝ) := by
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    rw [minLocation_def, hbase, Real.rpow_def_of_pos hpos]
    simp only [g]
    ring_nf
  have hmin_lt : minLocation m₁ (m₁ : ℝ) < minLocation m₂ (m₂ : ℝ) := by
    rw [hmin_eq hm₁, hmin_eq (by omega)]
    apply Real.exp_lt_exp.mpr
    have hm1_gt : (2 : ℝ) < (m₁ : ℝ) := by
      have : (4 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm₁
      linarith
    have hm2_gt : (2 : ℝ) < (m₂ : ℝ) := by
      have : (4 : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast (by omega : 4 ≤ m₂)
      linarith
    exact hg_mono hm1_gt hm2_gt (by exact_mod_cast hlt)
  have hL_lt : neumannCutHalfWidth m₁ (m₁ : ℝ) < neumannCutHalfWidth m₂ (m₂ : ℝ) := by
    have h1 : (m₁ : ℝ) - 2 < (m₁ : ℝ) := by linarith
    have h2 : (m₂ : ℝ) - 2 < (m₂ : ℝ) := by linarith
    rw [neumannCutHalfWidth_eq_two_mul_sub_one (by omega) h1,
      neumannCutHalfWidth_eq_two_mul_sub_one (by omega) h2]
    linarith
  have hL1_pos : 0 < neumannCutHalfWidth m₁ (m₁ : ℝ) := by
    rcases neumannCutHalfWidth_bounds hm₁ with ⟨h0, h12, _⟩
    exact h0.trans h12
  rw [neumannCutEigenvalue_def, neumannCutEigenvalue_def]
  exact neumannEigenvalue_strictAntiOn hn hL1_pos (hL1_pos.trans hL_lt) hL_lt

/-- Exact hierarchy of positive Neumann-cut eigenvalues at `m = 94, 98, 104` for `κ = m`
above the unit-interval Neumann spectrum. -/
theorem neumannCutEigenvalue_tableV_ordering {n : ℕ} (hn : 1 ≤ n) :
    neumannEigenvalue 1 n < neumannCutEigenvalue 104 104 n ∧
      neumannCutEigenvalue 104 104 n < neumannCutEigenvalue 98 98 n ∧
      neumannCutEigenvalue 98 98 n < neumannCutEigenvalue 94 94 n := by
  refine ⟨?_, ?_, ?_⟩
  · exact (neumannCutEigenvalue_ordering (m := 104) (by decide) hn).1
  · exact neumannCutEigenvalue_strictAnti_diag (m₁ := 98) (m₂ := 104) (by decide) (by decide) hn
  · exact neumannCutEigenvalue_strictAnti_diag (m₁ := 94) (m₂ := 98) (by decide) (by decide) hn

/-- Exact barrier-Neumann correspondence: the cosine modes on the central barrier
`[(π - a) / 2, (π + a) / 2]` satisfy the `D = 1 / 2` eigenvalue equation with Neumann
boundary conditions at the barrier endpoints, and converting the eigenvalue by `π² / 2` at
`a = π * neumannCutHalfWidth m κ` recovers `neumannCutEigenvalue m κ n`. -/
theorem barrier_neumann_correspondence {a : ℝ} (ha : 0 < a) (m n : ℕ) (κ y : ℝ) :
    let φ : ℝ → ℝ := fun z ↦ Real.cos ((n : ℝ) * Real.pi / a * (z - (Real.pi - a) / 2))
    (schrodingerOp (1 / 2) (fun _ ↦ 0) φ y = ((1 / 2) * neumannEigenvalue (a / 2) n) * φ y ∧
        deriv φ ((Real.pi - a) / 2) = 0 ∧
        deriv φ ((Real.pi + a) / 2) = 0) ∧
      (Real.pi ^ 2 / 2) *
          ((1 / 2) * neumannEigenvalue ((Real.pi * neumannCutHalfWidth m κ) / 2) n) =
        neumannCutEigenvalue m κ n := by
  intro φ
  constructor
  · set ω : ℝ := (n : ℝ) * Real.pi / a
    set c : ℝ := -((Real.pi - a) / 2)
    have hφ : φ = fun z ↦ 1 * Real.cos (ω * (z + c)) := by
      funext z
      simp only [φ, ω, c]
      ring_nf
    have hd1 : deriv φ = fun z ↦ -1 * ω * Real.sin (ω * (z + c)) := by
      funext z
      rw [hφ]
      exact (hasDerivAt_cos_affine 1 ω c z).deriv
    have hd2 : deriv (deriv φ) y = -1 * ω ^ 2 * Real.cos (ω * (y + c)) := by
      rw [hd1]
      rw [(hasDerivAt_sin_affine (-1 * ω) ω c y).deriv]
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [schrodingerOp_apply, hd2, hφ, neumannEigenvalue_def]
      simp only [ω]
      field_simp [ha.ne']
      ring
    · rw [hd1]
      dsimp only
      have harg : ω * ((Real.pi - a) / 2 + c) = 0 := by simp only [c]; ring
      rw [harg, Real.sin_zero, mul_zero]
    · rw [hd1]
      dsimp only
      have harg : ω * ((Real.pi + a) / 2 + c) = (n : ℝ) * Real.pi := by
        simp only [ω, c]
        field_simp [ha.ne']
        ring
      rw [harg, Real.sin_nat_mul_pi, mul_zero]
  · rw [neumannCutEigenvalue_def, neumannEigenvalue_def, neumannEigenvalue_def]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    by_cases hL : neumannCutHalfWidth m κ = 0
    · simp [hL]
    · field_simp [hpi, hL]

private lemma tendsto_neumannCutEigenvalue_of_minLocation_tendsto_one
    {κ : ℕ → ℝ} (hmin : Tendsto (fun m : ℕ ↦ minLocation m (κ m)) atTop (𝓝 1)) (n : ℕ) :
    Tendsto (fun m : ℕ ↦ neumannCutEigenvalue m (κ m) n) atTop (𝓝 (neumannEigenvalue 1 n)) := by
  have hdist : Tendsto (fun m : ℕ ↦ boundaryDistance m (κ m)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun m : ℕ ↦ |1 - minLocation m (κ m)|) atTop (𝓝 |1 - 1|) :=
      (tendsto_const_nhds.sub hmin).abs
    simpa [boundaryDistance_def] using hsub
  have hhalf : Tendsto (fun m : ℕ ↦ neumannCutHalfWidth m (κ m)) atTop (𝓝 1) := by
    have h : Tendsto (fun m : ℕ ↦ 1 - 2 * boundaryDistance m (κ m)) atTop (𝓝 (1 - 2 * 0)) :=
      tendsto_const_nhds.sub (hdist.const_mul 2)
    simpa [neumannCutHalfWidth_def] using h
  have hden : Tendsto (fun m : ℕ ↦ 2 * neumannCutHalfWidth m (κ m)) atTop (𝓝 (2 * 1)) :=
    hhalf.const_mul 2
  have hdiv : Tendsto (fun m : ℕ ↦ Real.pi / (2 * neumannCutHalfWidth m (κ m))) atTop
      (𝓝 (Real.pi / (2 * 1))) :=
    tendsto_const_nhds.div hden (by norm_num)
  have hsq : Tendsto (fun m : ℕ ↦ (n : ℝ) ^ 2 * (Real.pi / (2 * neumannCutHalfWidth m (κ m))) ^ 2)
      atTop (𝓝 ((n : ℝ) ^ 2 * (Real.pi / (2 * 1)) ^ 2)) :=
    (hdiv.pow 2).const_mul ((n : ℝ) ^ 2)
  simpa [neumannCutEigenvalue_def, neumannEigenvalue_def] using hsq

/-- Spectral convergence of the `κ = m` Neumann-cut eigenvalues to the Neumann Laplacian
spectrum on `[-1, 1]` as `m → ∞`. -/
theorem tendsto_neumannCutEigenvalue_diag (n : ℕ) :
    Tendsto (fun m : ℕ ↦ neumannCutEigenvalue m (m : ℝ) n) atTop (𝓝 (neumannEigenvalue 1 n)) := by
  apply tendsto_neumannCutEigenvalue_of_minLocation_tendsto_one
  have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2div : Tendsto (fun m : ℕ ↦ (2 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hbase : Tendsto (fun m : ℕ ↦ 1 - (2 : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub h2div
  have hlog : Tendsto (fun m : ℕ ↦ Real.log (1 - (2 : ℝ) / (m : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hbase
  have hprod : Tendsto (fun m : ℕ ↦ ((1 : ℝ) / (m : ℝ)) * Real.log (1 - (2 : ℝ) / (m : ℝ)))
      atTop (𝓝 0) := by
    simpa using hinv.mul hlog
  have hexp : Tendsto (fun m : ℕ ↦ Real.exp (((1 : ℝ) / (m : ℝ)) *
      Real.log (1 - (2 : ℝ) / (m : ℝ)))) atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hprod
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with m hm
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have hpos : 0 < 1 - (2 : ℝ) / (m : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hdiv_eq : ((m : ℝ) - 2) / (m : ℝ) = 1 - (2 : ℝ) / (m : ℝ) := by field_simp [hm0]
  rw [minLocation_def, hdiv_eq, Real.rpow_def_of_pos hpos]
  ring_nf

/-- Spectral convergence of the `κ = m²` Neumann-cut eigenvalues to the Neumann Laplacian
spectrum on `[-1, 1]` as `m → ∞`. -/
theorem tendsto_neumannCutEigenvalue_sq (n : ℕ) :
    Tendsto (fun m : ℕ ↦ neumannCutEigenvalue m ((m : ℝ) ^ 2) n) atTop
      (𝓝 (neumannEigenvalue 1 n)) := by
  apply tendsto_neumannCutEigenvalue_of_minLocation_tendsto_one
  have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2div : Tendsto (fun m : ℕ ↦ (2 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hbase : Tendsto (fun m : ℕ ↦ 1 - (2 : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub h2div
  have hlog1 : Tendsto (fun m : ℕ ↦ Real.log (1 - (2 : ℝ) / (m : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hbase
  have harg : Tendsto (fun m : ℕ ↦
      ((1 : ℝ) / (m : ℝ)) * Real.log (1 - (2 : ℝ) / (m : ℝ)) - Real.log (m : ℝ) / (m : ℝ))
      atTop (𝓝 0) := by
    simpa using (hinv.mul hlog1).sub tendsto_log_div_self_nat
  have hexp : Tendsto (fun m : ℕ ↦ Real.exp (
      ((1 : ℝ) / (m : ℝ)) * Real.log (1 - (2 : ℝ) / (m : ℝ)) - Real.log (m : ℝ) / (m : ℝ)))
      atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp harg
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with m hm
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have h12_pos : 0 < 1 - (2 : ℝ) / (m : ℝ) := by
    rw [sub_pos, div_lt_one hm_pos]; linarith
  have hdiv_eq : ((m : ℝ) - 2) / (m : ℝ) ^ 2 = (1 - (2 : ℝ) / (m : ℝ)) / (m : ℝ) := by
    field_simp [hm_pos.ne']
  rw [minLocation_def, hdiv_eq, Real.rpow_def_of_pos (div_pos h12_pos hm_pos),
    Real.log_div h12_pos.ne' hm_pos.ne']
  congr 1
  ring

end Papers.arxiv_2104_11905
