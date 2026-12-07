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

public import Papers.arxiv_2109_13359.Architecture

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Population and Empirical Lyapunov Risk Functionals

This module formalizes Section III-B (Equations (3) and (4), `` and
``, together with the `L¹` empirical risk of Theorem 1) of
Gaby, Zhang, and Ye, *"Lyapunov-Net: A Deep Neural Network Architecture for Lyapunov Function
Approximation"* (`arXiv:2109.13359v2`).

## Source correspondence

From `lyapunov_net.tex`:
- Section III-B, Equations (3) and (4) (``,
  ``, lines 279–332): `posPart`, `lyapunovRisk`,
  `lyapunovRisk_eq_zero_of_orbitalDeriv_le`, `orbitalDeriv_le_of_lyapunovRisk_eq_zero`,
  `isLyapunovFunctionOn_lyapunovNet_of_lyapunovRisk_eq_zero`, `empiricalLyapunovRisk`,
  `empiricalLyapunovRiskL1`, `empiricalLyapunovRisk_eq_zero_iff`,
  `empiricalLyapunovRiskL1_eq_zero_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_13359

/-! ### Population and Empirical Lyapunov Risk Functionals -/

section LyapunovRisk

/-- The positive-part hinge function `(z)_+ := max z 0` (Section III-B, line 292). -/
def posPart (z : ℝ) : ℝ :=
  max z 0

lemma posPart_def (z : ℝ) : posPart z = max z 0 := by rfl

@[simp, grind =]
lemma posPart_apply (z : ℝ) : posPart z = max z 0 := by rfl

theorem posPart_nonneg (z : ℝ) : 0 ≤ posPart z :=
  le_max_right z 0

@[grind =]
theorem posPart_eq_zero_iff {z : ℝ} : posPart z = 0 ↔ z ≤ 0 :=
  max_eq_right_iff

@[grind =]
theorem posPart_sq_eq_zero_iff {z : ℝ} : (posPart z) ^ 2 = 0 ↔ z ≤ 0 := by
  rw [sq_eq_zero_iff, posPart_eq_zero_iff]

theorem lipschitzWith_posPart : LipschitzWith 1 posPart :=
  max_eq_left (zero_le_one : (0 : NNReal) ≤ 1) ▸
    (LipschitzWith.id.max (LipschitzWith.const (0 : ℝ)))

theorem continuous_posPart : Continuous posPart :=
  lipschitzWith_posPart.continuous

/-- **Population Lyapunov Risk Functional (Section III-B, Equation (3), ``,
line 289)**:
`ℓ(V) = (1 / |Ω|) * ∫ x in Ω, (DV(x) · f(x) + γ * ‖x‖)_+^2 dx`. -/
noncomputable def lyapunovRisk {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (MeasureTheory.volume.real Ω)⁻¹ *
    ∫ x in Ω, (posPart (orbitalDeriv V f x + γ * ‖x‖)) ^ 2

lemma lyapunovRisk_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    lyapunovRisk Ω f γ V =
      (MeasureTheory.volume.real Ω)⁻¹ *
        ∫ x in Ω, (posPart (orbitalDeriv V f x + γ * ‖x‖)) ^ 2 := by rfl

/-- The population Lyapunov risk is always nonnegative. -/
theorem lyapunovRisk_nonneg {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ lyapunovRisk Ω f γ V := by
  rw [lyapunovRisk_def]
  exact mul_nonneg (inv_nonneg.mpr MeasureTheory.measureReal_nonneg)
    (MeasureTheory.setIntegral_nonneg_of_ae_restrict
      (Filter.Eventually.of_forall fun x ↦ sq_nonneg _))

/-- If `DV(x) · f(x) ≤ -γ * ‖x‖` for all `x ∈ Ω`, then the population Lyapunov risk vanishes
(`lyapunovRisk Ω f γ V = 0`, Section III-B, line 296). -/
theorem lyapunovRisk_eq_zero_of_orbitalDeriv_le {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {γ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : ∀ x ∈ Ω, orbitalDeriv V f x ≤ -γ * ‖x‖) :
    lyapunovRisk Ω f γ V = 0 := by
  rw [lyapunovRisk_def]
  have hint_zero : ∫ x in Ω, (posPart (orbitalDeriv V f x + γ * ‖x‖)) ^ 2 = 0 := by
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [posPart_sq_eq_zero_iff]
    linarith [h x hx]
  rw [hint_zero, mul_zero]

/-- **Zero Population Risk Implies Pointwise Orbital-Derivative Decay (Section III-B, line 296)**:
if `Ω` is open with `0 < |Ω|`, `orbitalDeriv V f` is continuous on `Ω`, the risk integrand is
integrable on `Ω`, and `lyapunovRisk Ω f γ V = 0`, then `DV(x) · f(x) ≤ -γ * ‖x‖` for all
`x ∈ Ω`. -/
theorem orbitalDeriv_le_of_lyapunovRisk_eq_zero {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {γ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ_open : IsOpen Ω)
    (hΩ_vol : 0 < MeasureTheory.volume.real Ω)
    (hcont : ContinuousOn (fun x ↦ orbitalDeriv V f x) Ω)
    (hint : MeasureTheory.IntegrableOn
      (fun x ↦ (posPart (orbitalDeriv V f x + γ * ‖x‖)) ^ 2) Ω MeasureTheory.volume)
    (hrisk : lyapunovRisk Ω f γ V = 0) :
    ∀ x ∈ Ω, orbitalDeriv V f x ≤ -γ * ‖x‖ := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ (posPart (orbitalDeriv V f x + γ * ‖x‖)) ^ 2
  have hint_eq : ∫ x in Ω, g x = 0 := by
    rw [lyapunovRisk_def] at hrisk
    exact (mul_eq_zero.mp hrisk).resolve_left (inv_ne_zero hΩ_vol.ne')
  have hae_zero : g =ᵐ[MeasureTheory.volume.restrict Ω] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦ sq_nonneg _) hint).mp hint_eq
  have hae_imp : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Ω → g x = 0 :=
    (MeasureTheory.ae_restrict_iff' hΩ_open.measurableSet).mp hae_zero
  have hg_cont : ContinuousOn g Ω := by
    have hinner : ContinuousOn (fun x ↦ orbitalDeriv V f x + γ * ‖x‖) Ω :=
      hcont.add (continuous_const.mul continuous_norm).continuousOn
    exact ((continuous_pow 2).comp continuous_posPart).comp_continuousOn hinner
  intro x hx
  have hgx : g x = 0 := by
    by_contra hne
    have hpos : 0 < g x := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    have hcont_at : ContinuousAt g x := hg_cont.continuousAt (hΩ_open.mem_nhds hx)
    have hev_pos : ∀ᶠ y in nhds x, 0 < g y :=
      hcont_at.eventually (isOpen_Ioi.mem_nhds hpos)
    have hev_mem : ∀ᶠ y in nhds x, y ∈ Ω ∧ g y ≠ 0 := by
      filter_upwards [hΩ_open.mem_nhds hx, hev_pos] with y hy hgy
      exact ⟨hy, hgy.ne'⟩
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp hev_mem
    have hU_meas : MeasureTheory.volume U ≠ 0 :=
      (hU_open.measure_pos MeasureTheory.volume ⟨x, hxU⟩).ne'
    have hnull : MeasureTheory.volume {y | ¬(y ∈ Ω → g y = 0)} = 0 :=
      MeasureTheory.ae_iff.mp hae_imp
    have hU_sub_null : U ⊆ {y | ¬(y ∈ Ω → g y = 0)} :=
      fun y hy h_imp ↦ (hU_sub hy).2 (h_imp (hU_sub hy).1)
    exact hU_meas (MeasureTheory.measure_mono_null hU_sub_null hnull)
  have hle : orbitalDeriv V f x + γ * ‖x‖ ≤ 0 := posPart_sq_eq_zero_iff.mp hgx
  linarith

/-- **Zero Population Risk Certifies a Lyapunov-Net as an Exact Lyapunov Function
(Section III-B, line 296)**:
when `0 < αbar`, `0 < γ`, `Ω` is open with `0 < |Ω|`, `orbitalDeriv (lyapunovNet φ αbar) f` is
continuous on `Ω`, and the risk integrand is integrable on `Ω`, `lyapunovRisk Ω f γ (lyapunovNet φ
αbar) = 0` ensures `IsLyapunovFunctionOn Ω f (lyapunovNet φ αbar)`. -/
theorem isLyapunovFunctionOn_lyapunovNet_of_lyapunovRisk_eq_zero {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {αbar γ : ℝ}
    (hα : 0 < αbar) (hγ : 0 < γ)
    (hΩ_open : IsOpen Ω)
    (hΩ_vol : 0 < MeasureTheory.volume.real Ω)
    (hcont : ContinuousOn (fun x ↦ orbitalDeriv (lyapunovNet φ αbar) f x) Ω)
    (hint : MeasureTheory.IntegrableOn
      (fun x ↦ (posPart (orbitalDeriv (lyapunovNet φ αbar) f x + γ * ‖x‖)) ^ 2)
      Ω MeasureTheory.volume)
    (hrisk : lyapunovRisk Ω f γ (lyapunovNet φ αbar) = 0) :
    IsLyapunovFunctionOn Ω f (lyapunovNet φ αbar) := by
  rw [isLyapunovFunctionOn_iff]
  refine ⟨isPositiveDefiniteOn_lyapunovNet Ω φ hα, fun x hx hne ↦ ?_⟩
  have hle := orbitalDeriv_le_of_lyapunovRisk_eq_zero hΩ_open hΩ_vol hcont hint hrisk x hx
  have hpos : 0 < γ * ‖x‖ := mul_pos hγ (norm_pos_iff.mpr hne)
  linarith

/-- **Empirical Lyapunov Risk Functional (Section III-B, Equation (4),
``, line 306)**:
`ℓ̂(V) = (1 / N) * ∑ i : Fin N, (DV(x_i) · f(x_i) + γ * ‖x_i‖)_+^2`. -/
noncomputable def empiricalLyapunovRisk {d N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, (posPart (orbitalDeriv V f (pts i) + γ * ‖pts i‖)) ^ 2

lemma empiricalLyapunovRisk_def {d N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    empiricalLyapunovRisk pts f γ V =
      (N : ℝ)⁻¹ * ∑ i : Fin N, (posPart (orbitalDeriv V f (pts i) + γ * ‖pts i‖)) ^ 2 := by rfl

/-- **`L¹` Empirical Lyapunov Risk Functional (Section III-C, Theorem 1, line 496)**:
`ℓ̂₁(V) = (1 / N) * ∑ i : Fin N, (DV(x_i) · f(x_i) + γ * ‖x_i‖)_+`. -/
noncomputable def empiricalLyapunovRiskL1 {d N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, posPart (orbitalDeriv V f (pts i) + γ * ‖pts i‖)

lemma empiricalLyapunovRiskL1_def {d N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    empiricalLyapunovRiskL1 pts f γ V =
      (N : ℝ)⁻¹ * ∑ i : Fin N, posPart (orbitalDeriv V f (pts i) + γ * ‖pts i‖) := by rfl

/-- The `L²` empirical Lyapunov risk is always nonnegative. -/
theorem empiricalLyapunovRisk_nonneg {d N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ empiricalLyapunovRisk pts f γ V :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The `L¹` empirical Lyapunov risk is always nonnegative. -/
theorem empiricalLyapunovRiskL1_nonneg {d N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ empiricalLyapunovRiskL1 pts f γ V :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ posPart_nonneg _)

/-- **Zero `L²` Empirical Risk Characterization**:
for `0 < N`, `empiricalLyapunovRisk pts f γ V = 0` if and only if
`DV(pts i) · f(pts i) ≤ -γ * ‖pts i‖` at every collocation point `pts i`. -/
theorem empiricalLyapunovRisk_eq_zero_iff {d N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    empiricalLyapunovRisk pts f γ V = 0 ↔
      ∀ i : Fin N, orbitalDeriv V f (pts i) ≤ -γ * ‖pts i‖ := by
  have hN_ne : ((N : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  rw [empiricalLyapunovRisk_def, mul_eq_zero, or_iff_right hN_ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := posPart_sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
    linarith
  · rw [posPart_sq_eq_zero_iff]
    linarith [h i]

/-- **Zero `L¹` Empirical Risk Characterization (Theorem 1, line 500)**:
for `0 < N`, `empiricalLyapunovRiskL1 pts f γ V = 0` if and only if
`DV(pts i) · f(pts i) ≤ -γ * ‖pts i‖` at every collocation point `pts i`. -/
theorem empiricalLyapunovRiskL1_eq_zero_iff {d N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    empiricalLyapunovRiskL1 pts f γ V = 0 ↔
      ∀ i : Fin N, orbitalDeriv V f (pts i) ≤ -γ * ‖pts i‖ := by
  have hN_ne : ((N : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  rw [empiricalLyapunovRiskL1_def, mul_eq_zero, or_iff_right hN_ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ posPart_nonneg _)]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := posPart_eq_zero_iff.mp (h i (Finset.mem_univ i))
    linarith
  · rw [posPart_eq_zero_iff]
    linarith [h i]

/-- The `L²` and `L¹` empirical Lyapunov risks have identical zero sets. -/
theorem empiricalLyapunovRisk_eq_zero_iff_empiricalLyapunovRiskL1_eq_zero {d N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    empiricalLyapunovRisk pts f γ V = 0 ↔ empiricalLyapunovRiskL1 pts f γ V = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [empiricalLyapunovRisk_def, empiricalLyapunovRiskL1_def]
  · rw [empiricalLyapunovRisk_eq_zero_iff hN, empiricalLyapunovRiskL1_eq_zero_iff hN]

end LyapunovRisk

end Papers.arxiv_2109_13359
