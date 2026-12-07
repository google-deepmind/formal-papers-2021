/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Analysis.Wave.HelmholtzEigenfunction
public import Papers.arxiv_2102_01137.BesselWeight

/-!
# Spatial Weight `φ(x)` and Space-Time Test Weight `ψ(x, t)` for Einstein–de Sitter Waves

Formalization of the radial Helmholtz spatial weight `φ(x)`, the separated space-time test
weight `ψ(x, t) = φ(x) ρ(t)`, and the generalized Yordanov–Zhang `L^r` spatial-ball estimate.

## Main declarations

* `Papers.arxiv_2102_01137.sphereArea`: total surface area `|S^{N - 1}|` of the unit sphere in
  `ℝ^N`.
* `Papers.arxiv_2102_01137.spatialWeight`: the unnormalized spherical exponential average `φ(x)`,
  identified with `sphereArea N * TauCeti.sphericalHelmholtz N x`, together with positivity,
  value at the origin (`Papers.arxiv_2102_01137.spatialWeight_zero`), two-sided exponential
  bounds, `C^∞` smoothness, and `Δ φ = φ`.
* `Papers.arxiv_2102_01137.spaceTimeWeight`: the separated space-time weight
  `ψ(x, t) := φ(x) ρ(t)` together with positivity, `C^∞` smoothness on `ℝ^N × (0, ∞)`,
  continuity of its time-clamped form on `ℝ^N × ℝ`, the adjoint space-time PDE
  `ψ_{tt} - t^{-2k} Δ_x ψ - ∂_t ((μ / t) ψ) = 0`, and local integrability.
* `Papers.arxiv_2102_01137.exists_integral_closedBall_spaceTimeWeight_rpow_le`,
  `Papers.arxiv_2102_01137.exists_integral_closedBall_spaceTimeWeight_le`,
  `Papers.arxiv_2102_01137.setIntegral_closedBall_spaceTimeWeight_pos`: the generalized
  `L^r` (`0 < r`) and `L^1` (`r = 1`) cone-ball integral bounds and positivity for `ψ(x, t)` on
  `closedBall 0 (φ_k(t) + R)` for all `0 < t`.

## Source correspondence

* `arXiv:2102.01137v2`:
  - `\eqref{test11}`: `Papers.arxiv_2102_01137.spatialWeight`
  - `\eqref{lambda-eq}`: `Papers.arxiv_2102_01137.pde_spaceTimeWeight`
  - ``, `\eqref{psi}`:
    `Papers.arxiv_2102_01137.exists_integral_closedBall_spaceTimeWeight_rpow_le`,
    `Papers.arxiv_2102_01137.exists_integral_closedBall_spaceTimeWeight_le`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_01137

open MeasureTheory Set Filter TopologicalSpace Metric Laplacian InnerProductSpace
open scoped RealInnerProductSpace Topology

/-! ### Unit sphere surface area `|S^{N-1}|` -/

/-- Total surface area `|S^{N - 1}|` of the unit sphere in `ℝ^N`. -/
def sphereArea (N : ℕ) : ℝ :=
  (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere.real Set.univ

/-- Definitional unfolding of `sphereArea`. -/
theorem sphereArea_def (N : ℕ) :
    sphereArea N = (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere.real Set.univ := by
  rfl

/-- Exact surface area formula `sphereArea N = 2 π^{N / 2} / Γ(N / 2)`. -/
theorem sphereArea_eq (N : ℕ) :
    sphereArea N = 2 * Real.pi ^ ((N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2) := by
  rw [sphereArea_def, Measure.real, TauCeti.toSphere_volume_apply_univ,
    finrank_euclideanSpace_fin]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Real.Gamma_zero]
  · have hΓ : 0 < Real.Gamma ((N : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    exact ENNReal.toReal_ofReal (by positivity)

/-- In dimension `N = 0`, the unit sphere is empty and `sphereArea 0 = 0`. -/
@[simp]
theorem sphereArea_dim_zero : sphereArea 0 = 0 := by
  simp [sphereArea_eq, Real.Gamma_zero]

/-- Positivity `0 < sphereArea N` for `1 ≤ N`. -/
theorem sphereArea_pos {N : ℕ} (hN : 1 ≤ N) : 0 < sphereArea N := by
  rw [sphereArea_eq]
  have hΓ : 0 < Real.Gamma ((N : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Nonnegativity `0 ≤ sphereArea N` in every dimension. -/
theorem sphereArea_nonneg (N : ℕ) : 0 ≤ sphereArea N :=
  measureReal_nonneg

/-- In dimension `N = 1`, `sphereArea 1 = 2`. -/
@[simp]
theorem sphereArea_one : sphereArea 1 = 2 := by
  rw [sphereArea_eq]
  have hsq : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  norm_num [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
  field_simp [hsq]

/-! ### Spatial weight `φ(x)` -/

/-- Spatial weight `φ(x)`: `e^{x₀} + e^{-x₀}` for `N = 1`, and
`∫_{S^{N-1}} exp ⟪x, ω⟫ dω` for `N ≥ 2` (`0` for `N = 0`). -/
def spatialWeight (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  if h : N = 1 then Real.exp (x ⟨0, by omega⟩) + Real.exp (-(x ⟨0, by omega⟩))
  else ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
    Real.exp ⟪x, (ω : EuclideanSpace ℝ (Fin N))⟫_ℝ
      ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere

/-- Definitional unfolding of `spatialWeight`. -/
theorem spatialWeight_def (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    spatialWeight N x =
      if h : N = 1 then Real.exp (x ⟨0, by omega⟩) + Real.exp (-(x ⟨0, by omega⟩))
      else ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        Real.exp ⟪x, (ω : EuclideanSpace ℝ (Fin N))⟫_ℝ
          ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere := by
  rfl

/-- In dimension `N = 0`, `spatialWeight 0` vanishes identically. -/
@[simp]
theorem spatialWeight_dim_zero (x : EuclideanSpace ℝ (Fin 0)) : spatialWeight 0 x = 0 := by
  have hempty : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
    ⟨fun ω ↦ by
      simpa [Subsingleton.elim (ω : EuclideanSpace ℝ (Fin 0)) 0] using norm_eq_of_mem_sphere ω⟩
  rw [spatialWeight_def, dite_eq_right (fun h ↦ (Nat.zero_ne_one h).elim)]
  exact integral_of_isEmpty

/-- In dimension `N = 1`, `spatialWeight 1 x = exp (x 0) + exp (-x 0)`. -/
theorem spatialWeight_dim_one (x : EuclideanSpace ℝ (Fin 1)) :
    spatialWeight 1 x = Real.exp (x 0) + Real.exp (-x 0) := by
  simp [spatialWeight_def]

/-- Integral representation of `spatialWeight` for `N ≥ 2`. -/
theorem spatialWeight_of_two_le {N : ℕ} (hN : 2 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    spatialWeight N x =
      ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        Real.exp ⟪x, (ω : EuclideanSpace ℝ (Fin N))⟫_ℝ
          ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere := by
  have hne : N ≠ 1 := by omega
  simp [spatialWeight_def, hne]

/-- Uniform identification `spatialWeight N x = sphereArea N * TauCeti.sphericalHelmholtz N x`
valid for every dimension `N : ℕ`. -/
theorem spatialWeight_eq_sphereArea_mul_sphericalHelmholtz (N : ℕ)
    (x : EuclideanSpace ℝ (Fin N)) :
    spatialWeight N x = sphereArea N * TauCeti.sphericalHelmholtz N x := by
  rcases Nat.lt_trichotomy N 1 with hN0 | rfl | hN2
  · obtain rfl : N = 0 := by omega
    simp [TauCeti.sphericalHelmholtz_dim_zero]
  · rw [spatialWeight_dim_one, sphereArea_one,
      TauCeti.sphericalHelmholtz_dim_one_eq_add_exp_div_two]
    ring
  · rw [spatialWeight_of_two_le hN2, TauCeti.sphericalHelmholtz_eq_integral, ← sphereArea_def,
      ← mul_assoc, mul_inv_cancel₀ (sphereArea_pos (by omega)).ne', one_mul]

/-- Value of `spatialWeight` at the origin: `spatialWeight N 0 = sphereArea N`. -/
theorem spatialWeight_zero (N : ℕ) : spatialWeight N 0 = sphereArea N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [spatialWeight_eq_sphereArea_mul_sphericalHelmholtz, TauCeti.sphericalHelmholtz_zero hN,
      mul_one]

/-- Positivity `0 < spatialWeight N x` for `1 ≤ N`. -/
theorem spatialWeight_pos {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    0 < spatialWeight N x := by
  rw [spatialWeight_eq_sphereArea_mul_sphericalHelmholtz]
  exact mul_pos (sphereArea_pos hN) (TauCeti.sphericalHelmholtz_pos hN x)

/-- Nonnegativity `0 ≤ spatialWeight N x` in every dimension. -/
theorem spatialWeight_nonneg (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    0 ≤ spatialWeight N x := by
  rw [spatialWeight_eq_sphereArea_mul_sphericalHelmholtz]
  exact mul_nonneg (sphereArea_nonneg N) (TauCeti.sphericalHelmholtz_nonneg N x)

/-- Global lower bound `sphereArea N ≤ spatialWeight N x` for `1 ≤ N`. -/
theorem sphereArea_le_spatialWeight {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    sphereArea N ≤ spatialWeight N x := by
  rw [spatialWeight_eq_sphereArea_mul_sphericalHelmholtz]
  exact le_mul_of_one_le_right (sphereArea_nonneg N) (TauCeti.one_le_sphericalHelmholtz hN x)

/-- Global exponential upper bound `spatialWeight N x ≤ sphereArea N * exp ‖x‖`. -/
theorem spatialWeight_le_sphereArea_mul_exp (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    spatialWeight N x ≤ sphereArea N * Real.exp ‖x‖ := by
  rw [spatialWeight_eq_sphereArea_mul_sphericalHelmholtz]
  exact mul_le_mul_of_nonneg_left (TauCeti.sphericalHelmholtz_le_exp_norm N x)
    (sphereArea_nonneg N)

/-- `spatialWeight N` is smooth of every order `n : WithTop ℕ∞`. -/
theorem contDiff_spatialWeight (N : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (spatialWeight N) := by
  have hfn : spatialWeight N = fun x ↦ sphereArea N * TauCeti.sphericalHelmholtz N x :=
    funext (spatialWeight_eq_sphereArea_mul_sphericalHelmholtz N)
  rw [hfn]
  exact contDiff_const.mul (TauCeti.contDiff_sphericalHelmholtz N)

/-- Continuity of `spatialWeight N` on `ℝ^N`. -/
theorem continuous_spatialWeight (N : ℕ) : Continuous (spatialWeight N) :=
  (contDiff_spatialWeight N (n := 0)).continuous

/-- Modified Helmholtz eigenfunction identity `Δ (spatialWeight N) x = spatialWeight N x`. -/
theorem laplacian_spatialWeight (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    Δ (spatialWeight N) x = spatialWeight N x := by
  have hfn : spatialWeight N = sphereArea N • TauCeti.sphericalHelmholtz N := by
    ext y
    exact spatialWeight_eq_sphereArea_mul_sphericalHelmholtz N y
  rw [hfn, laplacian_smul (sphereArea N)
      ((TauCeti.contDiff_sphericalHelmholtz N (n := 2)).contDiffAt),
    TauCeti.laplacian_sphericalHelmholtz]
  rfl

/-! ### Space-time test weight `ψ(x, t) = φ(x) ρ(t)` -/

/-- Space-time test weight `ψ(x, t) := φ(x) ρ(t)`. -/
def spaceTimeWeight (N : ℕ) (k μ : ℝ) (q : EuclideanSpace ℝ (Fin N) × ℝ) : ℝ :=
  spatialWeight N q.1 * besselWeight k μ q.2

/-- Definitional unfolding of `spaceTimeWeight`. -/
theorem spaceTimeWeight_def (N : ℕ) (k μ : ℝ) (q : EuclideanSpace ℝ (Fin N) × ℝ) :
    spaceTimeWeight N k μ q = spatialWeight N q.1 * besselWeight k μ q.2 := by
  rfl

/-- Positivity `0 < spaceTimeWeight N k μ q` for `1 ≤ N`, `k < 1`, and `0 < q.2`. -/
theorem spaceTimeWeight_pos {N : ℕ} (hN : 1 ≤ N) {k μ : ℝ} (hk : k < 1)
    {q : EuclideanSpace ℝ (Fin N) × ℝ} (hq : 0 < q.2) :
    0 < spaceTimeWeight N k μ q := by
  rw [spaceTimeWeight_def]
  exact mul_pos (spatialWeight_pos hN q.1) (besselWeight_pos hk hq)

/-- Nonnegativity `0 ≤ spaceTimeWeight N k μ q` for `k < 1` and `0 < q.2`. -/
theorem spaceTimeWeight_nonneg {N : ℕ} {k μ : ℝ} (hk : k < 1)
    {q : EuclideanSpace ℝ (Fin N) × ℝ} (hq : 0 < q.2) :
    0 ≤ spaceTimeWeight N k μ q := by
  rw [spaceTimeWeight_def]
  exact mul_nonneg (spatialWeight_nonneg N q.1) (besselWeight_pos hk hq).le

section SpaceTimeWeight

open scoped ContDiff

/-- `C^∞` smoothness of `spaceTimeWeight N k μ` on `ℝ^N × (0, ∞)`. -/
theorem contDiffOn_spaceTimeWeight {N : ℕ} {k μ : ℝ} (hk : k < 1) :
    ContDiffOn ℝ ∞ (spaceTimeWeight N k μ) {q : EuclideanSpace ℝ (Fin N) × ℝ | 0 < q.2} := by
  have hfn : spaceTimeWeight N k μ = fun q ↦ spatialWeight N q.1 * besselWeight k μ q.2 :=
    funext (spaceTimeWeight_def N k μ)
  rw [hfn]
  have h1 : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin N) × ℝ ↦ spatialWeight N q.1)
      {q : EuclideanSpace ℝ (Fin N) × ℝ | 0 < q.2} :=
    ((contDiff_spatialWeight N).comp contDiff_fst).contDiffOn
  have h2 : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin N) × ℝ ↦ besselWeight k μ q.2)
      {q : EuclideanSpace ℝ (Fin N) × ℝ | 0 < q.2} :=
    (contDiffOn_besselWeight_Ioi hk).comp contDiff_snd.contDiffOn (fun _ hq ↦ hq)
  exact h1.mul h2

end SpaceTimeWeight

/-- Global continuity of the time-clamped weight `(x, t) ↦ φ(x) ρ(max 1 t)` on `ℝ^N × ℝ`. -/
theorem continuous_spaceTimeWeight_clamp {N : ℕ} {k μ : ℝ} (hk : k < 1) :
    Continuous (fun q : EuclideanSpace ℝ (Fin N) × ℝ ↦
      spatialWeight N q.1 * besselWeight k μ (max 1 q.2)) := by
  have h1 : Continuous (fun q : EuclideanSpace ℝ (Fin N) × ℝ ↦ spatialWeight N q.1) :=
    (continuous_spatialWeight N).comp continuous_fst
  have h2 : Continuous (fun q : EuclideanSpace ℝ (Fin N) × ℝ ↦ besselWeight k μ (max 1 q.2)) :=
    (continuousOn_besselWeight_Ioi hk).comp_continuous (continuous_const.max continuous_snd)
      fun q ↦ zero_lt_one.trans_le (le_max_left 1 q.2)
  exact h1.mul h2

/-- **Adjoint space-time PDE**:
`∂_t² ψ(x, t) - t^{-2k} Δ_x ψ(x, t) - ∂_t ((μ / t) ψ(x, t)) = 0` for `k < 1` and `0 < t`. -/
theorem pde_spaceTimeWeight {N : ℕ} {k μ : ℝ} (hk : k < 1)
    (x : EuclideanSpace ℝ (Fin N)) {t : ℝ} (ht : 0 < t) :
    timeDeriv (timeDeriv (spaceTimeWeight N k μ)) (x, t) -
      t ^ (-2 * k) * spatialLaplacian (spaceTimeWeight N k μ) (x, t) -
      timeDeriv (fun q ↦ (μ / q.2) * spaceTimeWeight N k μ q) (x, t) = 0 := by
  have hfn : spaceTimeWeight N k μ = fun q ↦ spatialWeight N q.1 * besselWeight k μ q.2 :=
    funext (spaceTimeWeight_def N k μ)
  have ht1 : timeDeriv (spaceTimeWeight N k μ) =
      fun q ↦ spatialWeight N q.1 * deriv (besselWeight k μ) q.2 := by
    ext q
    rw [hfn, timeDeriv_mul_fst_snd]
  have ht2 : timeDeriv (timeDeriv (spaceTimeWeight N k μ)) (x, t) =
      spatialWeight N x * deriv (deriv (besselWeight k μ)) t := by
    rw [ht1, timeDeriv_mul_fst_snd]
  have hlap : spatialLaplacian (spaceTimeWeight N k μ) (x, t) =
      besselWeight k μ t * spatialWeight N x := by
    rw [hfn, spatialLaplacian_mul_fst_snd (besselWeight k μ)
      ((contDiff_spatialWeight N (n := 2)).contDiffAt) t, laplacian_spatialWeight]
  have hdam : timeDeriv (fun q ↦ (μ / q.2) * spaceTimeWeight N k μ q) (x, t) =
      spatialWeight N x * deriv (fun s ↦ (μ / s) * besselWeight k μ s) t := by
    have hmul : (fun q : EuclideanSpace ℝ (Fin N) × ℝ ↦ (μ / q.2) * spaceTimeWeight N k μ q) =
        fun q ↦ spatialWeight N q.1 * ((μ / q.2) * besselWeight k μ q.2) := by
      ext q
      rw [spaceTimeWeight_def]
      ring
    rw [hmul]
    exact timeDeriv_mul_fst_snd (spatialWeight N) (fun s ↦ (μ / s) * besselWeight k μ s) x t
  rw [ht2, hlap, hdam]
  have hode := ode_besselWeight (μ := μ) hk ht
  calc spatialWeight N x * deriv (deriv (besselWeight k μ)) t -
        t ^ (-2 * k) * (besselWeight k μ t * spatialWeight N x) -
        spatialWeight N x * deriv (fun s ↦ (μ / s) * besselWeight k μ s) t
      = spatialWeight N x * (deriv (deriv (besselWeight k μ)) t -
          t ^ (-2 * k) * besselWeight k μ t -
          deriv (fun s ↦ (μ / s) * besselWeight k μ s) t) := by ring
    _ = 0 := by rw [hode, mul_zero]

/-! ### Local integrability and `L²`-pairing integrability -/

/-- Local integrability of `(spatialWeight N) ^ r` on any closed ball `closedBall 0 R`. -/
theorem integrableOn_spatialWeight_rpow {N : ℕ} (r R : ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦ (spatialWeight N x) ^ r)
      (closedBall 0 R) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hfn : (fun x : EuclideanSpace ℝ (Fin 0) ↦ (spatialWeight 0 x) ^ r) =
        fun _ ↦ (0 : ℝ) ^ r := by
      ext x
      rw [spatialWeight_dim_zero]
    rw [hfn]
    exact continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  · have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ (spatialWeight N x) ^ r) :=
      (continuous_spatialWeight N).rpow_const fun x ↦ Or.inl (spatialWeight_pos hN x).ne'
    exact hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)

/-- Local integrability of `x ↦ (spaceTimeWeight N k μ (x, t)) ^ r` on any closed ball
`closedBall 0 R`. -/
theorem integrableOn_spaceTimeWeight_rpow {N : ℕ} (k μ t r R : ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦ (spaceTimeWeight N k μ (x, t)) ^ r)
      (closedBall 0 R) := by
  have hfn : (fun x : EuclideanSpace ℝ (Fin N) ↦ (spaceTimeWeight N k μ (x, t)) ^ r) =
      fun x ↦ (spatialWeight N x * besselWeight k μ t) ^ r := by
    ext x
    rw [spaceTimeWeight_def]
  rw [hfn]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp_rw [spatialWeight_dim_zero, zero_mul]
    exact continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  · by_cases hb : besselWeight k μ t = 0
    · simp_rw [hb, mul_zero]
      exact continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
    · have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦
          (spatialWeight N x * besselWeight k μ t) ^ r) :=
        ((continuous_spatialWeight N).mul continuous_const).rpow_const fun x ↦
          Or.inl (mul_ne_zero (spatialWeight_pos hN x).ne' hb)
      exact hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)

/-- Spatial integrability of `f * spatialWeight N` when `f ∈ L²(ℝ^N)` vanishes a.e. outside
`closedBall 0 R`. -/
theorem integrable_mul_spatialWeight_of_memLp {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : MemLp f 2 (volume : Measure (EuclideanSpace ℝ (Fin N))))
    {R : ℝ} (hsupp : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), R < ‖x‖ → f x = 0) :
    Integrable (fun x ↦ f x * spatialWeight N x) := by
  let K : Set (EuclideanSpace ℝ (Fin N)) := closedBall 0 R
  have hf_int : IntegrableOn f K :=
    (hf.locallyIntegrable (by norm_num : (1 : ENNReal) ≤ 2)).integrableOn_isCompact
      (isCompact_closedBall 0 R)
  have hbd : ∃ M : ℝ, ∀ x ∈ K, ‖spatialWeight N x‖ ≤ M := by
    by_cases hne : K.Nonempty
    · obtain ⟨x0, _, hx0⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) R).exists_isMaxOn
        hne (continuous_spatialWeight N).norm.continuousOn
      exact ⟨‖spatialWeight N x0‖, fun x hx ↦ hx0 hx⟩
    · exact ⟨0, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩
  obtain ⟨M, hM⟩ := hbd
  have hmul : IntegrableOn (fun x ↦ f x * spatialWeight N x) K := by
    have hw : Integrable (fun x ↦ spatialWeight N x * f x) (volume.restrict K) :=
      hf_int.integrable.bdd_mul (continuous_spatialWeight N).aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with x hx
            exact hM x hx)
    exact hw.congr (by filter_upwards with x; rw [mul_comm])
  refine ((integrable_indicator_iff isClosed_closedBall.measurableSet).mpr hmul).congr ?_
  filter_upwards [hsupp] with x hx
  by_cases hxK : x ∈ K
  · rw [indicator_of_mem hxK]
  · have hlt : R < ‖x‖ := by simpa [K, mem_closedBall_zero_iff, not_le] using hxK
    rw [indicator_of_notMem hxK, hx hlt, zero_mul]

/-- Spatial integrability of `f * spaceTimeWeight N k μ (·, t)` when `f ∈ L²(ℝ^N)` vanishes a.e.
outside `closedBall 0 R`. -/
theorem integrable_mul_spaceTimeWeight_of_memLp {N : ℕ} {k μ t : ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : MemLp f 2 (volume : Measure (EuclideanSpace ℝ (Fin N))))
    {R : ℝ} (hsupp : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), R < ‖x‖ → f x = 0) :
    Integrable (fun x ↦ f x * spaceTimeWeight N k μ (x, t)) := by
  have hfn : (fun x : EuclideanSpace ℝ (Fin N) ↦ f x * spaceTimeWeight N k μ (x, t)) =
      fun x ↦ (f x * spatialWeight N x) * besselWeight k μ t := by
    ext x
    rw [spaceTimeWeight_def]
    ring
  rw [hfn]
  exact (integrable_mul_spatialWeight_of_memLp hf hsupp).mul_const (besselWeight k μ t)

/-! ### Cone-ball `L^r` estimate for `ψ(x, t)` -/

/-- **Cone-ball `L^r` spatial weight bound**, valid for all `0 < r` and `0 < t`:
for `1 ≤ N`, `k < 1`, `0 ≤ R`, and `0 < r`, there exists `C > 0` (independent of `t`) such that
`∫_{closedBall 0 (φ_k(t) + R)} ψ(x, t)^r dx ≤ C ρ(t)^r e^{r φ_k(t)} (1 + φ_k(t))^{(2 - r)(N - 1)/2}`
for all `0 < t`. -/
theorem exists_integral_closedBall_spaceTimeWeight_rpow_le {N : ℕ} (hN : 1 ≤ N)
    {k μ R r : ℝ} (hk : k < 1) (hR : 0 ≤ R) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
      ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) (scaleFun k t + R),
        (spaceTimeWeight N k μ (x, t)) ^ r ≤
        C * (besselWeight k μ t) ^ r * Real.exp (r * scaleFun k t) *
          (1 + scaleFun k t) ^ ((2 - r) * ((N : ℝ) - 1) / 2) := by
  have hN0 : 0 < N := hN
  obtain ⟨C₀, hC₀, hYZ⟩ :=
    TauCeti.exists_integral_closedBall_sphericalHelmholtzScaled_rpow_le_scaleInvariant hN0 hr
  set e : ℝ := (2 - r) * ((N : ℝ) - 1) / 2
  set M_R : ℝ := max 1 ((1 + R) ^ e)
  have hM_R_pos : 0 < M_R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hS_pos : 0 < sphereArea N := sphereArea_pos hN
  refine ⟨(sphereArea N) ^ r * C₀ * Real.exp (r * R) * M_R, by positivity, fun t ht ↦ ?_⟩
  set φ : ℝ := scaleFun k t
  set S : ℝ := φ + R
  have hφ_pos : 0 < φ := scaleFun_pos hk ht
  have hS_nn : 0 ≤ S := by dsimp [S]; linarith
  have hρ_pos : 0 < besselWeight k μ t := besselWeight_pos hk ht
  have hpt : (fun x : EuclideanSpace ℝ (Fin N) ↦ (spaceTimeWeight N k μ (x, t)) ^ r) =
      fun x ↦ ((sphereArea N) ^ r * (besselWeight k μ t) ^ r) *
        (TauCeti.sphericalHelmholtzScaled N 1 x) ^ r := by
    ext x
    rw [spaceTimeWeight_def, spatialWeight_eq_sphereArea_mul_sphericalHelmholtz,
      ← TauCeti.sphericalHelmholtzScaled_one N x,
      Real.mul_rpow (mul_nonneg hS_pos.le (TauCeti.sphericalHelmholtzScaled_nonneg N 1 x))
        hρ_pos.le,
      Real.mul_rpow hS_pos.le (TauCeti.sphericalHelmholtzScaled_nonneg N 1 x)]
    ring
  have hpull : ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) S,
        (spaceTimeWeight N k μ (x, t)) ^ r =
      ((sphereArea N) ^ r * (besselWeight k μ t) ^ r) *
        ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) S,
          (TauCeti.sphericalHelmholtzScaled N 1 x) ^ r := by
    rw [hpt, integral_const_mul]
  have hball := hYZ (lam := 1) (R := S) one_pos hS_nn
  rw [inv_one, mul_one, one_mul, mul_one] at hball
  have h1S : 0 < 1 + S := by linarith
  have h1φ : 0 < 1 + φ := by linarith
  have hS_pow : S ^ (N - 1) ≤ (1 + S) ^ ((N : ℝ) - 1) := by
    calc S ^ (N - 1) ≤ (1 + S) ^ (N - 1) := pow_le_pow_left₀ hS_nn (by linarith) _
      _ = (1 + S) ^ ((N : ℝ) - 1) := by
          rw [← Real.rpow_natCast, Nat.cast_sub hN, Nat.cast_one]
  have hcombine : (1 + S) ^ ((N : ℝ) - 1) * (1 + S) ^ (-((N : ℝ) - 1) / 2 * r) =
      (1 + S) ^ e := by
    rw [← Real.rpow_add h1S]
    congr 1
    dsimp [e]
    ring
  have hcomp_R : (1 + S) ^ e ≤ M_R * (1 + φ) ^ e := by
    rcases le_or_gt 0 e with he | he
    · have hle : 1 + S ≤ (1 + R) * (1 + φ) := by
        dsimp [S]
        nlinarith [hR, hφ_pos]
      calc (1 + S) ^ e ≤ ((1 + R) * (1 + φ)) ^ e :=
            Real.rpow_le_rpow h1S.le hle he
        _ = (1 + R) ^ e * (1 + φ) ^ e := Real.mul_rpow (by linarith) h1φ.le
        _ ≤ M_R * (1 + φ) ^ e := by
            gcongr
            exact le_max_right _ _
    · have hle : 1 + φ ≤ 1 + S := by dsimp [S]; linarith
      calc (1 + S) ^ e ≤ (1 + φ) ^ e := Real.rpow_le_rpow_of_nonpos h1φ hle he.le
        _ = 1 * (1 + φ) ^ e := (one_mul _).symm
        _ ≤ M_R * (1 + φ) ^ e := by
            gcongr
            exact le_max_left _ _
  have hexp_S : Real.exp (r * S) = Real.exp (r * R) * Real.exp (r * φ) := by
    dsimp [S]
    rw [mul_add, Real.exp_add, mul_comm (Real.exp (r * φ))]
  have h1Sn : 0 ≤ (1 + S) ^ (-((N : ℝ) - 1) / 2 * r) := Real.rpow_nonneg h1S.le _
  rw [hpull]
  calc ((sphereArea N) ^ r * (besselWeight k μ t) ^ r) *
        ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) S,
          (TauCeti.sphericalHelmholtzScaled N 1 x) ^ r
      ≤ ((sphereArea N) ^ r * (besselWeight k μ t) ^ r) *
          (C₀ * S ^ (N - 1) * (1 + S) ^ (-((N : ℝ) - 1) / 2 * r) * Real.exp (r * S)) := by
        gcongr
    _ ≤ ((sphereArea N) ^ r * (besselWeight k μ t) ^ r) *
          (C₀ * (1 + S) ^ ((N : ℝ) - 1) * (1 + S) ^ (-((N : ℝ) - 1) / 2 * r) *
            Real.exp (r * S)) := by
        gcongr
    _ = ((sphereArea N) ^ r * C₀ * Real.exp (r * R)) * (1 + S) ^ e *
          (besselWeight k μ t) ^ r * Real.exp (r * φ) := by
        rw [← hcombine, hexp_S]; ring
    _ ≤ ((sphereArea N) ^ r * C₀ * Real.exp (r * R)) * (M_R * (1 + φ) ^ e) *
          (besselWeight k μ t) ^ r * Real.exp (r * φ) := by
        gcongr
    _ = ((sphereArea N) ^ r * C₀ * Real.exp (r * R) * M_R) *
          (besselWeight k μ t) ^ r * Real.exp (r * φ) * (1 + φ) ^ e := by
        ring

/-- `L¹` specialization (`r = 1`) of the cone-ball weight bound:
`∫_{closedBall 0 (φ_k(t) + R)} ψ(x, t) dx ≤ C ρ(t) e^{φ_k(t)} (1 + φ_k(t))^{(N - 1)/2}`
for all `0 < t`. -/
theorem exists_integral_closedBall_spaceTimeWeight_le {N : ℕ} (hN : 1 ≤ N)
    {k μ R : ℝ} (hk : k < 1) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
      ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) (scaleFun k t + R),
        spaceTimeWeight N k μ (x, t) ≤
        C * besselWeight k μ t * Real.exp (scaleFun k t) *
          (1 + scaleFun k t) ^ (((N : ℝ) - 1) / 2) := by
  obtain ⟨C, hC, hbd⟩ := exists_integral_closedBall_spaceTimeWeight_rpow_le hN (μ := μ) hk hR
    zero_lt_one
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  simpa [show ((2 : ℝ) - 1) * ((N : ℝ) - 1) / 2 = ((N : ℝ) - 1) / 2 by ring] using hbd t ht

/-- Strict positivity of the cone-ball integral `∫_{closedBall 0 (φ_k(t) + R)} ψ(x, t) dx`
for `1 ≤ N`, `k < 1`, `0 < t`, and `0 ≤ R`. -/
theorem setIntegral_closedBall_spaceTimeWeight_pos {N : ℕ} (hN : 1 ≤ N) {k μ : ℝ} (hk : k < 1)
    {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R) :
    0 < ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) (scaleFun k t + R),
      spaceTimeWeight N k μ (x, t) := by
  set S : ℝ := scaleFun k t + R
  have hS_pos : 0 < S := add_pos_of_pos_of_nonneg (scaleFun_pos hk ht) hR
  set c : ℝ := sphereArea N * besselWeight k μ t
  have hc_pos : 0 < c := mul_pos (sphereArea_pos hN) (besselWeight_pos hk ht)
  have hvol_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin N))).real (closedBall 0 S) :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 hS_pos).ne'
      (isCompact_closedBall 0 S).measure_lt_top.ne
  have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin N) ↦ c) (closedBall 0 S) :=
    integrableOn_const (isCompact_closedBall 0 S).measure_lt_top.ne
  have hpsi_int : IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin N) ↦ spaceTimeWeight N k μ (x, t)) (closedBall 0 S) := by
    simpa only [Real.rpow_one] using integrableOn_spaceTimeWeight_rpow (N := N) k μ t 1 S
  have hle : c * (volume : Measure (EuclideanSpace ℝ (Fin N))).real (closedBall 0 S) ≤
      ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) S, spaceTimeWeight N k μ (x, t) := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on hconst_int hpsi_int measurableSet_closedBall fun x _ ↦ ?_
    rw [spaceTimeWeight_def]
    exact mul_le_mul_of_nonneg_right (sphereArea_le_spatialWeight hN x)
      (besselWeight_pos hk ht).le
  exact lt_of_lt_of_le (mul_pos hc_pos hvol_pos) hle

end Papers.arxiv_2102_01137

end
