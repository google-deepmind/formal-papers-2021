module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song Liu, "Estimating the Arc Length of the
   Optimal ROC Curve and Lower Bounding the Maximal AUC", arXiv:2110.09651v3,
   https://arxiv.org/abs/2110.09651. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09651.RkhsCurvature

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Nonparametric Convergence Rates for the RKHS Arc-Length Estimator (Theorem 1)

Formalizes Section 4.3 (Theorem 1, `\label{thm:base}`) and the repaired convergence analysis for
Appendix E (`\label{sec:proof.them.1}`) of Song Liu, *Estimating the Arc Length of the Optimal ROC
Curve and Lower Bounding the Maximal AUC* (`arXiv:2110.09651v3`,
`neurips_2022.tex`):

* **Spectral resolvent & deterministic master bounds (`ProbabilityTheory`)**: spectral resolvent
  operator bounds, deterministic energy `√(⟪Σ u, u⟫ + lam ‖u‖^2)` and slow `O(n_{\min}^{-1/8})`
  norm bounds, and deterministic interior `O(n_{\min}^{-\beta/4})` master bounds.
* **Nonparametric `O_p(n_{\min}^{-\beta / 4})` convergence rates (`ProbabilityTheory`)**:
  - `empiricalArcEstimator_rate_le_half`: unconditional `O_p(n_{\min}^{-\beta / 4})` rate for
    `β ∈ (0, 1 / 2]` using only Assumptions 1 and 3 (`IsStationaryScoreTarget`,
    `InHessianRangePow`) and bounded features `‖φ x‖ ≤ B`.
  - `empiricalArcEstimator_energy_and_slow_rate`: unconditional `O_p(n_{\min}^{-1 / 4})`
    Hessian-energy rate and `O_p(n_{\min}^{-1 / 8})` Hilbert-norm rate for `1 / 2 ≤ β`.
  - `empiricalArcEstimator_rate_of_Icc_arctan`: full Theorem 1 `O_p(n_{\min}^{-\beta / 4})`
    rate for all `β ∈ (0, 1]` under uniform interior margin `[R₁, R₂] ⊆ (0, π / 2)`
    (Proposition 5).
  - `empiricalArcEstimator_rate_of_hasLocalInteriorRegion`: full Theorem 1
    `O_p(n_{\min}^{-\beta / 4})` rate for all `β ∈ (0, 1]` directly under **Assumptions 1, 2,
    and 3** (`IsStationaryScoreTarget`, `HasLocalInteriorRegion`, `InHessianRangePow`) when the
    shrinking interior radius satisfies `K * m ^ (-β / 4) ≤ δ m` (repairing Appendix E line 1378).

## Main declarations

- `empiricalArcEstimator_rate_le_half`: unconditional `O_p(n_{\min}^{-\beta/4})`
  convergence rate for `β ∈ (0, 1 / 2]`.
- `empiricalArcEstimator_energy_and_slow_rate`: unconditional
  `O_p(n_{\min}^{-1 / 4})` Hessian-energy and `O_p(n_{\min}^{-1 / 8})` Hilbert-norm rate for
  `1 / 2 ≤ β`.
- `empiricalArcEstimator_rate_of_Icc_arctan`: Section 4.3 Theorem 1
  `O_p(n_{\min}^{-\beta / 4})` convergence rate under Proposition 5 uniform margin.
- `empiricalArcEstimator_rate_of_hasLocalInteriorRegion`: Section 4.3 Theorem 1
  `O_p(n_{\min}^{-\beta / 4})` convergence rate directly under Assumptions 1–3.

## Source correspondence

`neurips_2022.tex`: Sec. 4.3 (`\label{thm:base}`), App. E
(`\label{sec:proof.them.1}`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal BigOperators

namespace Papers.arxiv_2110_09651

/-! ### Spectral resolvent lemmas and deterministic master bounds -/

section ResolventDefs

variable {𝒳 H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma scalar_resolvent_rpow_le {ν lam γ : ℝ} (hν : 0 ≤ ν) (hlam : 0 < lam)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : lam * (ν + lam)⁻¹ * ν ^ γ ≤ lam ^ γ := by
  rcases le_or_gt ν lam with hle | hgt
  · have h1 : lam * (ν + lam)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith
    have h2 : ν ^ γ ≤ lam ^ γ := Real.rpow_le_rpow hν hle hγ0
    calc lam * (ν + lam)⁻¹ * ν ^ γ ≤ 1 * lam ^ γ :=
          mul_le_mul h1 h2 (Real.rpow_nonneg hν γ) zero_le_one
      _ = lam ^ γ := one_mul _
  · have hν_pos : 0 < ν := hlam.trans hgt
    have h1 : (ν + lam)⁻¹ ≤ ν⁻¹ := inv_anti₀ hν_pos (by linarith)
    have h2 : ν ^ (γ - 1) ≤ lam ^ (γ - 1) :=
      Real.rpow_le_rpow_of_nonpos hlam hgt.le (sub_nonpos.mpr hγ1)
    calc lam * (ν + lam)⁻¹ * ν ^ γ ≤ lam * ν⁻¹ * ν ^ γ := by gcongr
      _ = lam * ν ^ (γ - 1) := by
          rw [mul_assoc, Real.rpow_sub hν_pos, Real.rpow_one, div_eq_mul_inv, mul_comm (ν ^ γ)]
      _ ≤ lam * lam ^ (γ - 1) := mul_le_mul_of_nonneg_left h2 hlam.le
      _ = lam ^ γ := by
          calc lam * lam ^ (γ - 1) = lam ^ (1 : ℝ) * lam ^ (γ - 1) := by rw [Real.rpow_one]
            _ = lam ^ γ := by rw [← Real.rpow_add hlam]; ring_nf

private noncomputable def resolventOp {s : Set H} (b : HilbertBasis s ℝ H) (ν : s → ℝ) (lam : ℝ)
    (hν : ∀ e, 0 ≤ ν e) (hlam : 0 < lam) : H →L[ℝ] H :=
  b.spectralMultiplier (fun e ↦ (ν e + lam)⁻¹)
    ⟨lam⁻¹, fun e ↦ by
      rw [abs_of_nonneg (inv_nonneg.mpr (by linarith [hν e]))]
      exact inv_anti₀ hlam (by linarith [hν e])⟩

private lemma resolventOp_norm_le {s : Set H} (b : HilbertBasis s ℝ H) (ν : s → ℝ) (lam : ℝ)
    (hν : ∀ e, 0 ≤ ν e) (hlam : 0 < lam) : ‖resolventOp b ν lam hν hlam‖ ≤ lam⁻¹ :=
  b.norm_spectralMultiplier_le _ _ (inv_nonneg.mpr hlam.le) fun e ↦ by
    rw [abs_of_nonneg (inv_nonneg.mpr (by linarith [hν e]))]
    exact inv_anti₀ hlam (by linarith [hν e])

end ResolventDefs

section SpectralAndMaster

variable {𝒳 H : Type*} [MeasurableSpace 𝒳] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

omit [CompleteSpace H] in
private lemma norm_sq_eq_tsum_repr_sq {s : Set H} (b : HilbertBasis s ℝ H) (g : H) :
    ‖g‖ ^ 2 = ∑' e : s, (b.repr g e) ^ 2 := by
  rw [← b.tsum_norm_sq_inner g]
  exact tsum_congr fun e ↦ by rw [Real.norm_eq_abs, sq_abs, b.repr_apply_apply]

omit [CompleteSpace H] in
private lemma summable_repr_sq {s : Set H} (b : HilbertBasis s ℝ H) (ν : s → ℝ) (g : H) :
    Summable fun e : s ↦ (b.repr g e) ^ 2 := by
  simpa only [HilbertBasis.inSpectralSpace_iff, Real.rpow_zero, one_mul] using
    b.inSpectralSpace_zero_exp ν g

omit [CompleteSpace H] in
private lemma eig_le_norm_hessianOp {PPos PNeg : Measure 𝒳} {φ : 𝒳 → H} {vStar : H}
    {s : Set H} {b : HilbertBasis s ℝ H} {ν : s → ℝ}
    (heig : ∀ e, hessianOp PPos PNeg φ vStar (b e) = ν e • b e) (hν : ∀ e, 0 ≤ ν e) (e : s) :
    ν e ≤ ‖hessianOp PPos PNeg φ vStar‖ := by
  calc ν e = ‖ν e • b e‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hν e), b.orthonormal.1 e, mul_one]
    _ = ‖hessianOp PPos PNeg φ vStar (b e)‖ := by rw [heig e]
    _ ≤ ‖hessianOp PPos PNeg φ vStar‖ * ‖b e‖ := (hessianOp PPos PNeg φ vStar).le_opNorm _
    _ = ‖hessianOp PPos PNeg φ vStar‖ := by rw [b.orthonormal.1 e, mul_one]

private lemma repr_hessianOp {PPos PNeg : Measure 𝒳} {φ : 𝒳 → H} {vStar : H}
    {s : Set H} {b : HilbertBasis s ℝ H} {ν : s → ℝ}
    (heig : ∀ e, hessianOp PPos PNeg φ vStar (b e) = ν e • b e) (u : H) (e : s) :
    b.repr (hessianOp PPos PNeg φ vStar u) e = ν e * b.repr u e := by
  rw [b.repr_apply_apply, ← ContinuousLinearMap.adjoint_inner_left,
    (isSelfAdjoint_hessianOp PPos PNeg φ vStar).adjoint_eq, heig e, inner_smul_left,
    RCLike.conj_to_real, b.repr_apply_apply]

private lemma inner_hessianOp_self_eq_tsum {PPos PNeg : Measure 𝒳} {φ : 𝒳 → H} {vStar : H}
    {s : Set H} {b : HilbertBasis s ℝ H} {ν : s → ℝ}
    (heig : ∀ e, hessianOp PPos PNeg φ vStar (b e) = ν e • b e) (u : H) :
    ⟪hessianOp PPos PNeg φ vStar u, u⟫_ℝ = ∑' e : s, ν e * (b.repr u e) ^ 2 := by
  rw [← (b.hasSum_inner_mul_inner (hessianOp PPos PNeg φ vStar u) u).tsum_eq]
  refine tsum_congr fun e ↦ ?_
  rw [real_inner_comm (b e) (hessianOp PPos PNeg φ vStar u), ← b.repr_apply_apply,
    ← b.repr_apply_apply, repr_hessianOp heig]
  ring

omit [CompleteSpace H] in
private lemma summable_eig_mul_repr_sq {PPos PNeg : Measure 𝒳} {φ : 𝒳 → H} {vStar : H}
    {s : Set H} {b : HilbertBasis s ℝ H} {ν : s → ℝ}
    (heig : ∀ e, hessianOp PPos PNeg φ vStar (b e) = ν e • b e) (hν : ∀ e, 0 ≤ ν e) (u : H) :
    Summable fun e : s ↦ ν e * (b.repr u e) ^ 2 :=
  Summable.of_nonneg_of_le (fun e ↦ mul_nonneg (hν e) (sq_nonneg _))
    (fun e ↦ mul_le_mul_of_nonneg_right (eig_le_norm_hessianOp heig hν e) (sq_nonneg _))
    ((summable_repr_sq b ν u).mul_left ‖hessianOp PPos PNeg φ vStar‖)

private lemma inner_resolventOp_hessian_add_smul {PPos PNeg : Measure 𝒳} {φ : 𝒳 → H} {vStar : H}
    {s : Set H} {b : HilbertBasis s ℝ H} {ν : s → ℝ}
    (heig : ∀ e, hessianOp PPos PNeg φ vStar (b e) = ν e • b e) (hν : ∀ e, 0 ≤ ν e)
    {lam : ℝ} (hlam : 0 < lam) (u : H) :
    ⟪resolventOp b ν lam hν hlam u, hessianOp PPos PNeg φ vStar u + lam • u⟫_ℝ = ‖u‖ ^ 2 := by
  rw [resolventOp, b.inner_spectralMultiplier, norm_sq_eq_tsum_repr_sq b u]
  refine tsum_congr fun e ↦ ?_
  rw [map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    repr_hessianOp heig]
  have hne : ν e + lam ≠ 0 := by linarith [hν e]
  field_simp [hne]

private lemma inner_resolventOp_smul_le {s : Set H} (b : HilbertBasis s ℝ H) (ν : s → ℝ)
    (hν : ∀ e, 0 ≤ ν e) {lam β : ℝ} (hlam : 0 < lam) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hbd : ∃ C, ∀ e, |(ν e) ^ β| ≤ C) (g u : H) :
    |⟪resolventOp b ν lam hν hlam u, lam • b.spectralPow ν β hbd g⟫_ℝ| ≤
      lam ^ β * ‖g‖ * ‖u‖ := by
  have hadj : ⟪resolventOp b ν lam hν hlam u, lam • b.spectralPow ν β hbd g⟫_ℝ =
      ⟪u, lam • resolventOp b ν lam hν hlam (b.spectralPow ν β hbd g)⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    simp [resolventOp]
  rw [hadj]
  have hnorm : ‖lam • resolventOp b ν lam hν hlam (b.spectralPow ν β hbd g)‖ ≤ lam ^ β * ‖g‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (Real.rpow_nonneg hlam.le β) (norm_nonneg g)) ?_
    rw [norm_smul, Real.norm_of_nonneg hlam.le, mul_pow, mul_pow,
      resolventOp, b.norm_sq_spectralMultiplier, norm_sq_eq_tsum_repr_sq b g]
    have hsumm : Summable fun e : s ↦ (lam ^ β) ^ 2 * (b.repr g e) ^ 2 :=
      (summable_repr_sq b ν g).mul_left ((lam ^ β) ^ 2)
    have hsumm_lhs : Summable fun e : s ↦
        ((ν e + lam)⁻¹) ^ 2 * (b.repr (b.spectralPow ν β hbd g) e) ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun e ↦ ?_)
        ((summable_repr_sq b ν g).mul_left ((lam⁻¹ * hbd.choose) ^ 2))
      rw [b.repr_spectralPow, mul_pow]
      have h1 : ((ν e + lam)⁻¹) ^ 2 ≤ (lam⁻¹) ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.mpr (by linarith [hν e]))
          (inv_anti₀ hlam (by linarith [hν e])) 2
      have h2 : ((ν e) ^ β) ^ 2 ≤ hbd.choose ^ 2 := by
        rw [← sq_abs ((ν e) ^ β)]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd.choose_spec e) 2
      calc ((ν e + lam)⁻¹) ^ 2 * (((ν e) ^ β) ^ 2 * (b.repr g e) ^ 2)
          ≤ (lam⁻¹) ^ 2 * (hbd.choose ^ 2 * (b.repr g e) ^ 2) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
              (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
        _ = (lam⁻¹ * hbd.choose) ^ 2 * (b.repr g e) ^ 2 := by ring
    rw [← hsumm_lhs.tsum_mul_left, ← (summable_repr_sq b ν g).tsum_mul_left ((lam ^ β) ^ 2)]
    refine Summable.tsum_le_tsum (fun e ↦ ?_) (hsumm_lhs.mul_left (lam ^ 2)) hsumm
    rw [b.repr_spectralPow]
    have hsc := scalar_resolvent_rpow_le (hν e) hlam hβ0 hβ1
    have hsq_sc : (lam * (ν e + lam)⁻¹ * (ν e) ^ β) ^ 2 ≤ (lam ^ β) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (mul_nonneg hlam.le (inv_nonneg.mpr (by linarith [hν e])))
        (Real.rpow_nonneg (hν e) β)) hsc 2
    calc lam ^ 2 * (((ν e + lam)⁻¹) ^ 2 * ((ν e) ^ β * b.repr g e) ^ 2)
        = (lam * (ν e + lam)⁻¹ * (ν e) ^ β) ^ 2 * (b.repr g e) ^ 2 := by ring
      _ ≤ (lam ^ β) ^ 2 * (b.repr g e) ^ 2 :=
          mul_le_mul_of_nonneg_right hsq_sc (sq_nonneg _)
  calc |⟪u, lam • resolventOp b ν lam hν hlam (b.spectralPow ν β hbd g)⟫_ℝ|
      ≤ ‖u‖ * ‖lam • resolventOp b ν lam hν hlam (b.spectralPow ν β hbd g)‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖u‖ * (lam ^ β * ‖g‖) := mul_le_mul_of_nonneg_left hnorm (norm_nonneg u)
    _ = lam ^ β * ‖g‖ * ‖u‖ := by ring

private lemma inner_spectralPow_le_energy_aux {PPos PNeg : Measure 𝒳} {φ : 𝒳 → H} {vStar : H}
    {s : Set H} {b : HilbertBasis s ℝ H} {ν : s → ℝ}
    (heig : ∀ e, hessianOp PPos PNeg φ vStar (b e) = ν e • b e) (hν : ∀ e, 0 ≤ ν e)
    {lam γ : ℝ} (hlam : 0 < lam) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 2)
    (hbd : ∃ C, ∀ e, |(ν e) ^ γ| ≤ C) (g u : H) :
    lam * |⟪b.spectralPow ν γ hbd g, u⟫_ℝ| ≤
      lam ^ (γ + 1 / 2) * ‖g‖ *
        Real.sqrt (⟪hessianOp PPos PNeg φ vStar u, u⟫_ℝ + lam * ‖u‖ ^ 2) := by
  let hbdInv : ∃ C, ∀ e, |(ν e + lam) ^ (-1 / 2 : ℝ)| ≤ C :=
    ⟨lam ^ (-1 / 2 : ℝ), fun e ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (by linarith [hν e]) _)]
      exact Real.rpow_le_rpow_of_nonpos hlam (by linarith [hν e]) (by norm_num)⟩
  let sqrtInvOp := b.spectralMultiplier (fun e ↦ (ν e + lam) ^ (-1 / 2 : ℝ)) hbdInv
  have hbdSqrt : ∃ C, ∀ e, |Real.sqrt (ν e + lam)| ≤ C :=
    ⟨Real.sqrt (‖hessianOp PPos PNeg φ vStar‖ + lam), fun e ↦ by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (add_le_add_left (eig_le_norm_hessianOp heig hν e) lam)⟩
  let sqrtOp := b.spectralMultiplier (fun e ↦ Real.sqrt (ν e + lam)) hbdSqrt
  have hinner_eq : ⟪b.spectralPow ν γ hbd g, u⟫_ℝ =
      ⟪sqrtInvOp (b.spectralPow ν γ hbd g), sqrtOp u⟫_ℝ := by
    rw [b.inner_spectralMultiplier, ← (b.hasSum_inner_mul_inner _ u).tsum_eq]
    refine tsum_congr fun e ↦ ?_
    rw [real_inner_comm (b e) (b.spectralPow ν γ hbd g), ← b.repr_apply_apply,
      ← b.repr_apply_apply, b.repr_spectralMultiplier]
    have hpos : 0 < ν e + lam := by linarith [hν e]
    have hprod : (ν e + lam) ^ (-1 / 2 : ℝ) * Real.sqrt (ν e + lam) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpos]; norm_num
    calc b.repr (b.spectralPow ν γ hbd g) e * b.repr u e
        = ((ν e + lam) ^ (-1 / 2 : ℝ) * Real.sqrt (ν e + lam)) *
            (b.repr (b.spectralPow ν γ hbd g) e * b.repr u e) := by rw [hprod, one_mul]
      _ = (ν e + lam) ^ (-1 / 2 : ℝ) * b.repr (b.spectralPow ν γ hbd g) e *
            (Real.sqrt (ν e + lam) * b.repr u e) := by ring
  have hsqrt_norm : ‖sqrtOp u‖ =
      Real.sqrt (⟪hessianOp PPos PNeg φ vStar u, u⟫_ℝ + lam * ‖u‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), b.norm_sq_spectralMultiplier,
      inner_hessianOp_self_eq_tsum heig, norm_sq_eq_tsum_repr_sq b u]
    have hsumm1 := summable_eig_mul_repr_sq heig hν u
    have hsumm2 : Summable fun e : s ↦ lam * (b.repr u e) ^ 2 :=
      (summable_repr_sq b ν u).mul_left lam
    rw [← (summable_repr_sq b ν u).tsum_mul_left lam, ← hsumm1.tsum_add hsumm2]
    congr 1; refine tsum_congr fun e ↦ ?_
    rw [Real.sq_sqrt (by linarith [hν e])]; ring
  have hleft_norm : ‖lam • sqrtInvOp (b.spectralPow ν γ hbd g)‖ ≤ lam ^ (γ + 1 / 2) * ‖g‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (Real.rpow_nonneg hlam.le _) (norm_nonneg g)) ?_
    rw [norm_smul, Real.norm_of_nonneg hlam.le, mul_pow, mul_pow, b.norm_sq_spectralMultiplier,
      norm_sq_eq_tsum_repr_sq b g]
    have hsumm : Summable fun e : s ↦ (lam ^ (γ + 1 / 2)) ^ 2 * (b.repr g e) ^ 2 :=
      (summable_repr_sq b ν g).mul_left ((lam ^ (γ + 1 / 2)) ^ 2)
    have hsumm_lhs : Summable fun e : s ↦
        ((ν e + lam) ^ (-1 / 2 : ℝ)) ^ 2 * (b.repr (b.spectralPow ν γ hbd g) e) ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun e ↦ ?_)
        ((summable_repr_sq b ν g).mul_left ((lam ^ (-1 / 2 : ℝ) * hbd.choose) ^ 2))
      rw [b.repr_spectralPow, mul_pow]
      have h1 : ((ν e + lam) ^ (-1 / 2 : ℝ)) ^ 2 ≤ (lam ^ (-1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Real.rpow_nonneg (by linarith [hν e]) _)
          (Real.rpow_le_rpow_of_nonpos hlam (by linarith [hν e]) (by norm_num)) 2
      have h2 : ((ν e) ^ γ) ^ 2 ≤ hbd.choose ^ 2 := by
        rw [← sq_abs ((ν e) ^ γ)]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd.choose_spec e) 2
      calc ((ν e + lam) ^ (-1 / 2 : ℝ)) ^ 2 * (((ν e) ^ γ) ^ 2 * (b.repr g e) ^ 2)
          ≤ (lam ^ (-1 / 2 : ℝ)) ^ 2 * (hbd.choose ^ 2 * (b.repr g e) ^ 2) := by gcongr
        _ = (lam ^ (-1 / 2 : ℝ) * hbd.choose) ^ 2 * (b.repr g e) ^ 2 := by ring
    rw [← hsumm_lhs.tsum_mul_left,
      ← (summable_repr_sq b ν g).tsum_mul_left ((lam ^ (γ + 1 / 2)) ^ 2)]
    refine Summable.tsum_le_tsum (fun e ↦ ?_) (hsumm_lhs.mul_left (lam ^ 2)) hsumm
    rw [b.repr_spectralPow]
    have hpos : 0 < ν e + lam := by linarith [hν e]
    have hr1 : ((ν e + lam) ^ (-1 / 2 : ℝ)) ^ 2 = (ν e + lam)⁻¹ := by
      rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hpos.le]; norm_num
      rw [Real.rpow_neg_one]
    have hr2 : ((ν e) ^ γ) ^ 2 = (ν e) ^ (2 * γ) := by
      rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul (hν e)]; ring_nf
    have hr3 : (lam ^ (γ + 1 / 2)) ^ 2 = lam ^ (2 * γ + 1) := by
      rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hlam.le]; ring_nf
    have hsc := scalar_resolvent_rpow_le (γ := 2 * γ) (hν e) hlam (by linarith) (by linarith)
    calc lam ^ 2 * (((ν e + lam) ^ (-1 / 2 : ℝ)) ^ 2 * ((ν e) ^ γ * b.repr g e) ^ 2)
        = lam * (lam * (ν e + lam)⁻¹ * (ν e) ^ (2 * γ)) * (b.repr g e) ^ 2 := by
          rw [hr1, mul_pow, hr2]; ring
      _ ≤ lam * lam ^ (2 * γ) * (b.repr g e) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsc hlam.le) (sq_nonneg _)
      _ = (lam ^ (γ + 1 / 2)) ^ 2 * (b.repr g e) ^ 2 := by
          rw [hr3, Real.rpow_add hlam, Real.rpow_one, mul_comm (lam ^ (2 * γ)) lam]
  calc lam * |⟪b.spectralPow ν γ hbd g, u⟫_ℝ|
      = |⟪lam • sqrtInvOp (b.spectralPow ν γ hbd g), sqrtOp u⟫_ℝ| := by
        rw [hinner_eq, inner_smul_left, RCLike.conj_to_real, abs_mul, abs_of_pos hlam]
    _ ≤ ‖lam • sqrtInvOp (b.spectralPow ν γ hbd g)‖ * ‖sqrtOp u‖ := abs_real_inner_le_norm _ _
    _ ≤ (lam ^ (γ + 1 / 2) * ‖g‖) *
          Real.sqrt (⟪hessianOp PPos PNeg φ vStar u, u⟫_ℝ + lam * ‖u‖ ^ 2) := by
        rw [hsqrt_norm]; gcongr

private lemma deterministic_energy_and_norm_bound {nPos nNeg : ℕ}
    (PPos PNeg : Measure 𝒳) [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    {φ : 𝒳 → H} (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳)
    {vStar : H} (hvStar_feas : ∀ x, ⟪vStar, φ x⟫_ℝ ∈ Set.Icc 0 (Real.pi / 2))
    {B : ℝ} (hφ_bd : ∀ x, ‖φ x‖ ≤ B) {lam β : ℝ} (hlam : 0 < lam) (hβ0 : 0 < β)
    {s : Set H} {b : HilbertBasis s ℝ H} {ν : s → ℝ}
    (heig : ∀ e, hessianOp PPos PNeg φ vStar (b e) = ν e • b e) (hν : ∀ e, 0 ≤ ν e)
    (hbd : ∃ C, ∀ e, |(ν e) ^ β| ≤ C) {g : H} (hvStar_eq : vStar = b.spectralPow ν β hbd g)
    (hhess_close : ‖empHessianOp φ xPos xNeg vStar - hessianOp PPos PNeg φ vStar‖ ≤ lam / 2) :
    let vhat := empiricalArcEstimator φ xPos xNeg lam
    let u := vhat - vStar
    let β' := min β (1 / 2)
    let Cg := ‖g‖ * (max 1 (2 * B ^ 2)) ^ (β - β')
    Real.sqrt (⟪hessianOp PPos PNeg φ vStar u, u⟫_ℝ + lam * ‖u‖ ^ 2) ≤
        2 * ‖gradEmpiricalArcLoss φ xPos xNeg vStar‖ / Real.sqrt lam +
          2 * Cg * lam ^ (β' + 1 / 2) ∧
      ‖u‖ ≤ 2 * ‖gradEmpiricalArcLoss φ xPos xNeg vStar‖ / lam + 2 * Cg * lam ^ β' := by
  intro vhat u β' Cg
  have hvStar_samp : vStar ∈ arcFeasibleSet φ xPos xNeg :=
    ⟨fun i ↦ hvStar_feas (xPos i), fun j ↦ hvStar_feas (xNeg j)⟩
  have hkkt := empiricalArcEstimator_kkt_ineq φ xPos xNeg hlam hvStar_samp
  have hcurv := inner_gradEmpiricalArcLoss_sub_ge_half_empHessianOp φ xPos xNeg
    (empiricalArcEstimator_mem φ xPos xNeg hlam) hvStar_samp
  have hrearr : ⟪gradEmpiricalArcLoss φ xPos xNeg vhat -
      gradEmpiricalArcLoss φ xPos xNeg vStar, u⟫_ℝ + lam * ‖u‖ ^ 2 ≤
      ⟪-gradEmpiricalArcLoss φ xPos xNeg vStar, u⟫_ℝ - lam * ⟪vStar, u⟫_ℝ := by
    have hv_sub : vStar - vhat = -u := by dsimp [u]; module
    have hid : ⟪gradEmpiricalArcLoss φ xPos xNeg vhat + lam • vhat, vStar - vhat⟫_ℝ =
        -(⟪gradEmpiricalArcLoss φ xPos xNeg vhat -
            gradEmpiricalArcLoss φ xPos xNeg vStar, u⟫_ℝ + lam * ‖u‖ ^ 2) +
          (⟪-gradEmpiricalArcLoss φ xPos xNeg vStar, u⟫_ℝ - lam * ⟪vStar, u⟫_ℝ) := by
      simp only [hv_sub, inner_neg_right, inner_add_left, inner_sub_left, inner_neg_left,
        inner_smul_left, RCLike.conj_to_real, ← real_inner_self_eq_norm_sq, u, inner_sub_right]
      ring
    linarith [hkkt, hid]
  have hhess_diff : |⟪(empHessianOp φ xPos xNeg vStar - hessianOp PPos PNeg φ vStar) u,
      u⟫_ℝ| ≤ (lam / 2) * ‖u‖ ^ 2 := by
    calc |⟪(empHessianOp φ xPos xNeg vStar - hessianOp PPos PNeg φ vStar) u, u⟫_ℝ|
        ≤ ‖(empHessianOp φ xPos xNeg vStar - hessianOp PPos PNeg φ vStar) u‖ * ‖u‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (‖empHessianOp φ xPos xNeg vStar - hessianOp PPos PNeg φ vStar‖ * ‖u‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg u)
      _ ≤ (lam / 2) * ‖u‖ ^ 2 := by
          rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right hhess_close (sq_nonneg _)
  have hhess_lb : ⟪hessianOp PPos PNeg φ vStar u, u⟫_ℝ - (lam / 2) * ‖u‖ ^ 2 ≤
      ⟪empHessianOp φ xPos xNeg vStar u, u⟫_ℝ := by
    have heq : ⟪empHessianOp φ xPos xNeg vStar u, u⟫_ℝ =
        ⟪hessianOp PPos PNeg φ vStar u, u⟫_ℝ +
          ⟪(empHessianOp φ xPos xNeg vStar - hessianOp PPos PNeg φ vStar) u, u⟫_ℝ := by
      simp [sub_apply, inner_sub_left]
    linarith [(abs_le.mp hhess_diff).1, heq]
  set Q : ℝ := ⟪hessianOp PPos PNeg φ vStar u, u⟫_ℝ + lam * ‖u‖ ^ 2
  have hHess_nn : 0 ≤ ⟪hessianOp PPos PNeg φ vStar u, u⟫_ℝ :=
    (isPositive_hessianOp PPos PNeg φ hvStar_feas).inner_nonneg_left u
  have hQ_nn : 0 ≤ Q := add_nonneg hHess_nn (mul_nonneg hlam.le (sq_nonneg _))
  have hnorm_u_le : ‖u‖ ≤ Real.sqrt Q / Real.sqrt lam := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [div_pow, Real.sq_sqrt hQ_nn, Real.sq_sqrt hlam.le]
    exact (le_div_iff₀' hlam).mpr (le_add_of_nonneg_left hHess_nn)
  have hν_le (e : s) : ν e ≤ 2 * B ^ 2 :=
    (eig_le_norm_hessianOp heig hν e).trans (norm_hessianOp_le PPos PNeg φ vStar hφ_bd)
  have hbias_aux : lam * |⟪vStar, u⟫_ℝ| ≤ Cg * lam ^ (β' + 1 / 2) * Real.sqrt Q := by
    have hbd' : ∃ C, ∀ e, |(ν e) ^ β'| ≤ C :=
      ⟨(max 1 (2 * B ^ 2)) ^ β', fun e ↦ by
        rw [abs_of_nonneg (Real.rpow_nonneg (hν e) _)]
        exact Real.rpow_le_rpow (hν e) ((hν_le e).trans (le_max_right _ _))
          (le_min hβ0.le (by norm_num))⟩
    have hbd_rem : ∃ C, ∀ e, |(ν e) ^ (β - β')| ≤ C :=
      ⟨(max 1 (2 * B ^ 2)) ^ (β - β'), fun e ↦ by
        rw [abs_of_nonneg (Real.rpow_nonneg (hν e) _)]
        exact Real.rpow_le_rpow (hν e) ((hν_le e).trans (le_max_right _ _))
          (sub_nonneg.mpr (min_le_left _ _))⟩
    let g' := b.spectralPow ν (β - β') hbd_rem g
    have hvStar_g' : vStar = b.spectralPow ν β' hbd' g' := by
      rw [hvStar_eq]; apply b.repr.injective; ext e
      simp only [b.repr_spectralPow, g', ← mul_assoc]
      rcases (hν e).eq_or_lt with h0 | hpos
      · have hβ_ne : β ≠ 0 := hβ0.ne'
        have hβ'_ne : β' ≠ 0 := (lt_min hβ0 (by norm_num)).ne'
        simp [← h0, Real.zero_rpow hβ_ne, Real.zero_rpow hβ'_ne]
      · rw [← Real.rpow_add hpos, add_sub_cancel]
    have hg'_norm : ‖g'‖ ≤ Cg := by
      dsimp [Cg, g']
      refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (norm_nonneg g)
        (Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)) ?_
      rw [mul_pow, norm_sq_eq_tsum_repr_sq b g, norm_sq_eq_tsum_repr_sq b _]
      have hsumm :
          Summable fun e : s ↦ ((max 1 (2 * B ^ 2)) ^ (β - β')) ^ 2 * (b.repr g e) ^ 2 :=
        (summable_repr_sq b ν g).mul_left (((max 1 (2 * B ^ 2)) ^ (β - β')) ^ 2)
      have hsumm_l :
          Summable fun e : s ↦ (b.repr (b.spectralPow ν (β - β') hbd_rem g) e) ^ 2 :=
        summable_repr_sq b ν _
      rw [mul_comm,
        ← (summable_repr_sq b ν g).tsum_mul_left (((max 1 (2 * B ^ 2)) ^ (β - β')) ^ 2)]
      refine Summable.tsum_le_tsum (fun e ↦ ?_) hsumm_l hsumm
      rw [b.repr_spectralPow, mul_pow]
      have hle_e : ((ν e) ^ (β - β')) ^ 2 ≤ ((max 1 (2 * B ^ 2)) ^ (β - β')) ^ 2 :=
        pow_le_pow_left₀ (Real.rpow_nonneg (hν e) _)
          (Real.rpow_le_rpow (hν e) ((hν_le e).trans (le_max_right _ _))
            (sub_nonneg.mpr (min_le_left _ _))) 2
      exact mul_le_mul_of_nonneg_right hle_e (sq_nonneg _)
    rw [hvStar_g']
    have hsp := inner_spectralPow_le_energy_aux heig hν hlam (lt_min hβ0 (by norm_num)).le
      (min_le_right _ _) hbd' g' u
    calc lam * |⟪b.spectralPow ν β' hbd' g', u⟫_ℝ|
        ≤ lam ^ (β' + 1 / 2) * ‖g'‖ * Real.sqrt Q := hsp
      _ ≤ lam ^ (β' + 1 / 2) * Cg * Real.sqrt Q := by gcongr
      _ = Cg * lam ^ (β' + 1 / 2) * Real.sqrt Q := by ring
  have hQ_le : (1 / 2 : ℝ) * Q ≤
      (‖gradEmpiricalArcLoss φ xPos xNeg vStar‖ / Real.sqrt lam +
        Cg * lam ^ (β' + 1 / 2)) * Real.sqrt Q := by
    have hgrad_inner : ⟪-gradEmpiricalArcLoss φ xPos xNeg vStar, u⟫_ℝ ≤
        (‖gradEmpiricalArcLoss φ xPos xNeg vStar‖ / Real.sqrt lam) * Real.sqrt Q := by
      calc ⟪-gradEmpiricalArcLoss φ xPos xNeg vStar, u⟫_ℝ
          ≤ ‖-gradEmpiricalArcLoss φ xPos xNeg vStar‖ * ‖u‖ :=
            (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        _ = ‖gradEmpiricalArcLoss φ xPos xNeg vStar‖ * ‖u‖ := by rw [norm_neg]
        _ ≤ ‖gradEmpiricalArcLoss φ xPos xNeg vStar‖ * (Real.sqrt Q / Real.sqrt lam) :=
            mul_le_mul_of_nonneg_left hnorm_u_le (norm_nonneg _)
        _ = (‖gradEmpiricalArcLoss φ xPos xNeg vStar‖ / Real.sqrt lam) * Real.sqrt Q := by
            ring
    have hvStar_inner : -lam * ⟪vStar, u⟫_ℝ ≤ Cg * lam ^ (β' + 1 / 2) * Real.sqrt Q := by
      have h1 : -(lam * ⟪vStar, u⟫_ℝ) ≤ lam * |⟪vStar, u⟫_ℝ| := by
        calc -(lam * ⟪vStar, u⟫_ℝ) = lam * (-⟪vStar, u⟫_ℝ) := by ring
          _ ≤ lam * |⟪vStar, u⟫_ℝ| := mul_le_mul_of_nonneg_left (neg_le_abs _) hlam.le
      linarith [h1, hbias_aux]
    calc (1 / 2 : ℝ) * Q
        = (1 / 2 : ℝ) * ⟪hessianOp PPos PNeg φ vStar u, u⟫_ℝ +
            (1 / 2 : ℝ) * lam * ‖u‖ ^ 2 := by dsimp [Q]; ring
      _ ≤ (1 / 2 : ℝ) * ⟪empHessianOp φ xPos xNeg vStar u, u⟫_ℝ + lam * ‖u‖ ^ 2 := by
          linarith [hhess_lb, mul_nonneg hlam.le (sq_nonneg ‖u‖)]
      _ ≤ ⟪gradEmpiricalArcLoss φ xPos xNeg vhat -
            gradEmpiricalArcLoss φ xPos xNeg vStar, u⟫_ℝ + lam * ‖u‖ ^ 2 := by
          linarith [hcurv]
      _ ≤ ⟪-gradEmpiricalArcLoss φ xPos xNeg vStar, u⟫_ℝ - lam * ⟪vStar, u⟫_ℝ := hrearr
      _ ≤ (‖gradEmpiricalArcLoss φ xPos xNeg vStar‖ / Real.sqrt lam +
            Cg * lam ^ (β' + 1 / 2)) * Real.sqrt Q := by linarith [hgrad_inner, hvStar_inner]
  have hsqrtQ_le : Real.sqrt Q ≤
      2 * ‖gradEmpiricalArcLoss φ xPos xNeg vStar‖ / Real.sqrt lam +
        2 * Cg * lam ^ (β' + 1 / 2) := by
    rcases hQ_nn.eq_or_lt with h0 | hpos
    · rw [← h0, Real.sqrt_zero]; positivity
    · have hrs : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hpos
      have hsq : Real.sqrt Q * Real.sqrt Q = Q := Real.mul_self_sqrt hQ_nn
      have h1 : ((1 / 2 : ℝ) * Real.sqrt Q) * Real.sqrt Q ≤
          (‖gradEmpiricalArcLoss φ xPos xNeg vStar‖ / Real.sqrt lam +
            Cg * lam ^ (β' + 1 / 2)) * Real.sqrt Q := by
        linarith [hQ_le, hsq]
      have h2 := le_of_mul_le_mul_right h1 hrs
      have h3 : Real.sqrt Q ≤
          2 * (‖gradEmpiricalArcLoss φ xPos xNeg vStar‖ / Real.sqrt lam +
            Cg * lam ^ (β' + 1 / 2)) := by linarith [h2]
      refine h3.trans_eq ?_; ring
  refine ⟨hsqrtQ_le, ?_⟩
  have hr_eq : lam ^ (β' + 1 / 2) / Real.sqrt lam = lam ^ β' := by
    rw [Real.sqrt_eq_rpow, Real.rpow_add hlam,
      mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hlam _).ne']
  calc ‖u‖ ≤ Real.sqrt Q / Real.sqrt lam := hnorm_u_le
    _ ≤ (2 * ‖gradEmpiricalArcLoss φ xPos xNeg vStar‖ / Real.sqrt lam +
          2 * Cg * lam ^ (β' + 1 / 2)) / Real.sqrt lam :=
        div_le_div_of_nonneg_right hsqrtQ_le (Real.sqrt_nonneg lam)
    _ = 2 * ‖gradEmpiricalArcLoss φ xPos xNeg vStar‖ / lam + 2 * Cg * lam ^ β' := by
        rw [add_div, div_div, Real.mul_self_sqrt hlam.le, mul_div_assoc (2 * Cg), hr_eq]

end SpectralAndMaster

section Theorem1Rates

variable {𝒳 H : Type*} [MeasurableSpace 𝒳] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

private lemma natCast_rpow_tendsto_mul {A α ε : ℝ} (hA : 0 ≤ A) (hα : 0 < α) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ {m : ℕ}, N ≤ m → A * (m : ℝ) ^ (-α) ≤ ε := by
  have htend : Tendsto (fun m : ℕ ↦ A * (m : ℝ) ^ (-α)) atTop (𝓝 (A * 0)) :=
    ((tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop).const_mul A
  rw [mul_zero] at htend
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  refine ⟨max 1 N₀, Nat.lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun {m} hm ↦ ?_⟩
  have h1 : |A * (m : ℝ) ^ (-α) - 0| < ε := hN₀ m ((le_max_right 1 N₀).trans hm)
  rw [sub_zero, abs_of_nonneg (mul_nonneg hA (Real.rpow_nonneg (Nat.cast_nonneg m) _))] at h1
  exact h1.le

private lemma inv_mul_rpow_neg_quarter_sq {m : ℝ} (hm_pos : 0 < m) :
    (m * (m ^ (-1 / 4 : ℝ)) ^ 2)⁻¹ = m ^ (-1 / 2 : ℝ) := by
  have hsq : (m ^ (-1 / 4 : ℝ)) ^ 2 = m ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hm_pos.le]; norm_num
  rw [hsq]
  calc (m * m ^ (-1 / 2 : ℝ))⁻¹
      = (m ^ (1 : ℝ) * m ^ (-1 / 2 : ℝ))⁻¹ := by rw [Real.rpow_one]
    _ = (m ^ (1 / 2 : ℝ))⁻¹ := by rw [← Real.rpow_add hm_pos]; norm_num
    _ = m ^ (-1 / 2 : ℝ) := by rw [← Real.rpow_neg hm_pos.le]; norm_num

private lemma grad_div_lam_le_rpow {m T C₁ gnorm α : ℝ} (hm_one : 1 ≤ m) (hT : 0 < T)
    (hC₁ : 0 ≤ C₁) (hgnorm : gnorm ≤ C₁ * m ^ (-1 / 2 : ℝ)) (hα : -1 / 4 ≤ α) :
    gnorm / (T * m ^ (-1 / 4 : ℝ)) ≤ (C₁ / T) * m ^ α := by
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm_one
  have hdiv : C₁ * m ^ (-1 / 2 : ℝ) / (T * m ^ (-1 / 4 : ℝ)) = (C₁ / T) * m ^ (-1 / 4 : ℝ) := by
    have hm_pow : m ^ (-1 / 2 : ℝ) / m ^ (-1 / 4 : ℝ) = m ^ (-1 / 4 : ℝ) := by
      rw [← Real.rpow_sub hm_pos]; norm_num
    calc C₁ * m ^ (-1 / 2 : ℝ) / (T * m ^ (-1 / 4 : ℝ))
        = (C₁ / T) * (m ^ (-1 / 2 : ℝ) / m ^ (-1 / 4 : ℝ)) := by ring
      _ = (C₁ / T) * m ^ (-1 / 4 : ℝ) := by rw [hm_pow]
  have hmono : m ^ (-1 / 4 : ℝ) ≤ m ^ α := Real.rpow_le_rpow_of_exponent_le hm_one hα
  calc gnorm / (T * m ^ (-1 / 4 : ℝ))
      ≤ C₁ * m ^ (-1 / 2 : ℝ) / (T * m ^ (-1 / 4 : ℝ)) := by gcongr
    _ = (C₁ / T) * m ^ (-1 / 4 : ℝ) := hdiv
    _ ≤ (C₁ / T) * m ^ α := by gcongr

private lemma two_mul_grad_div_lam_le_rpow {m T C₁ gnorm α : ℝ} (hm_one : 1 ≤ m) (hT : 0 < T)
    (hC₁ : 0 ≤ C₁) (hgnorm : gnorm ≤ C₁ * m ^ (-1 / 2 : ℝ)) (hα : -1 / 4 ≤ α) :
    2 * gnorm / (T * m ^ (-1 / 4 : ℝ)) ≤ (2 * C₁ / T) * m ^ α := by
  have h := grad_div_lam_le_rpow hm_one hT hC₁ hgnorm hα
  calc 2 * gnorm / (T * m ^ (-1 / 4 : ℝ)) = 2 * (gnorm / (T * m ^ (-1 / 4 : ℝ))) := by ring
    _ ≤ 2 * ((C₁ / T) * m ^ α) := by gcongr
    _ = (2 * C₁ / T) * m ^ α := by ring

private lemma grad_div_sqrt_lam_le_rpow {m T C₁ gnorm α : ℝ} (hm_one : 1 ≤ m) (hT : 0 < T)
    (hC₁ : 0 ≤ C₁) (hgnorm : gnorm ≤ C₁ * m ^ (-1 / 2 : ℝ)) (hα : -3 / 8 ≤ α) :
    2 * gnorm / Real.sqrt (T * m ^ (-1 / 4 : ℝ)) ≤ (2 * C₁ / Real.sqrt T) * m ^ α := by
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm_one
  have hlam_sqrt : Real.sqrt (T * m ^ (-1 / 4 : ℝ)) = Real.sqrt T * m ^ (-1 / 8 : ℝ) := by
    rw [Real.sqrt_mul hT.le, Real.sqrt_eq_rpow (m ^ (-1 / 4 : ℝ)),
      ← Real.rpow_mul hm_pos.le]; norm_num
  have hdiv : 2 * (C₁ * m ^ (-1 / 2 : ℝ)) / Real.sqrt (T * m ^ (-1 / 4 : ℝ)) =
      (2 * C₁ / Real.sqrt T) * m ^ (-3 / 8 : ℝ) := by
    rw [hlam_sqrt]
    have hm_pow : m ^ (-1 / 2 : ℝ) / m ^ (-1 / 8 : ℝ) = m ^ (-3 / 8 : ℝ) := by
      rw [← Real.rpow_sub hm_pos]; norm_num
    calc 2 * (C₁ * m ^ (-1 / 2 : ℝ)) / (Real.sqrt T * m ^ (-1 / 8 : ℝ))
        = (2 * C₁ / Real.sqrt T) * (m ^ (-1 / 2 : ℝ) / m ^ (-1 / 8 : ℝ)) := by ring
      _ = (2 * C₁ / Real.sqrt T) * m ^ (-3 / 8 : ℝ) := by rw [hm_pow]
  have hmono : m ^ (-3 / 8 : ℝ) ≤ m ^ α := Real.rpow_le_rpow_of_exponent_le hm_one hα
  calc 2 * gnorm / Real.sqrt (T * m ^ (-1 / 4 : ℝ))
      ≤ 2 * (C₁ * m ^ (-1 / 2 : ℝ)) / Real.sqrt (T * m ^ (-1 / 4 : ℝ)) := by gcongr
    _ = (2 * C₁ / Real.sqrt T) * m ^ (-3 / 8 : ℝ) := hdiv
    _ ≤ (2 * C₁ / Real.sqrt T) * m ^ α := by gcongr

private lemma tail_grad_hess_prob_le
    (PPos PNeg : Measure 𝒳) [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    {φ : 𝒳 → H} (hφPos : AEMeasurable φ PPos) (hφNeg : AEMeasurable φ PNeg)
    {B : ℝ} (hB : 0 < B) (hφ_bd : ∀ x, ‖φ x‖ ≤ B)
    {vStar : H} (hstat : popGradArcLoss PPos PNeg φ vStar = 0)
    {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ N : ℕ, 0 < N ∧
      ∀ {nPos nNeg : ℕ}, N ≤ nPos → N ≤ nNeg →
        let m : ℝ := (min nPos nNeg : ℝ)
        let lam : ℝ := T * m ^ (-1 / 4 : ℝ)
        (sampleProdMeasure PPos PNeg nPos nNeg).real
          {ω : (Fin nPos → 𝒳) × (Fin nNeg → 𝒳) |
            C₁ * m ^ (-1 / 2 : ℝ) ≤ ‖gradEmpiricalArcLoss φ ω.1 ω.2 vStar‖ ∨
            lam / 4 ≤ ‖empHessianOp φ ω.1 ω.2 vStar - hessianOp PPos PNeg φ vStar‖} ≤
          ε / 2 := by
  let L : ℝ := max 0 (Real.log (16 / ε))
  let C₁ : ℝ := Real.sqrt (128 * B ^ 2 * (L + 1))
  have hL_nn : 0 ≤ L := le_max_left _ _
  have hC₁_pos : 0 < C₁ := Real.sqrt_pos.mpr (by positivity)
  have hC₁_sq : C₁ ^ 2 = 128 * B ^ 2 * (L + 1) := Real.sq_sqrt (by positivity)
  obtain ⟨N, hN_pos, hN⟩ := natCast_rpow_tendsto_mul (A := 128 * B ^ 4 / T ^ 2)
    (α := 1 / 2) (ε := ε / 4) (by positivity) (by norm_num) (by positivity)
  refine ⟨C₁, hC₁_pos, N, hN_pos, fun {nPos nNeg} hnPos hnNeg ↦ ?_⟩
  intro m lam
  have hm_nat_ge : N ≤ min nPos nNeg := le_min hnPos hnNeg
  have hm_nat_pos : 0 < min nPos nNeg := lt_of_lt_of_le hN_pos hm_nat_ge
  have hnPos_pos : 0 < nPos := lt_of_lt_of_le hN_pos hnPos
  have hnNeg_pos : 0 < nNeg := lt_of_lt_of_le hN_pos hnNeg
  have hm_cast : ((min nPos nNeg : ℕ) : ℝ) = m := Nat.cast_min nPos nNeg
  have hm_pos : 0 < m := hm_cast ▸ (Nat.cast_pos.mpr hm_nat_pos)
  have hlam_pos : 0 < lam := mul_pos hT (Real.rpow_pos_of_pos hm_pos _)
  let E₁ : Set ((Fin nPos → 𝒳) × (Fin nNeg → 𝒳)) :=
    {ω | C₁ * m ^ (-1 / 2 : ℝ) ≤ ‖gradEmpiricalArcLoss φ ω.1 ω.2 vStar‖}
  let E₂ : Set ((Fin nPos → 𝒳) × (Fin nNeg → 𝒳)) :=
    {ω | lam / 4 ≤ ‖empHessianOp φ ω.1 ω.2 vStar - hessianOp PPos PNeg φ vStar‖}
  have hE₁ : (sampleProdMeasure PPos PNeg nPos nNeg).real E₁ ≤ ε / 4 := by
    have htail := gradEmpiricalArcLoss_ge_tail_le PPos PNeg hφPos hφNeg hB hφ_bd hstat
      hnPos_pos hnNeg_pos (δ := C₁ * m ^ (-1 / 2 : ℝ))
      (mul_nonneg hC₁_pos.le (Real.rpow_nonneg hm_pos.le _))
    have hexp_arg : -(m * (C₁ * m ^ (-1 / 2 : ℝ)) ^ 2) / (128 * B ^ 2) = -(L + 1) := by
      have hm_cancel : m * (m ^ (-1 / 2 : ℝ)) ^ 2 = 1 := by
        have h1 : m * (m ^ (-1 / 2 : ℝ)) ^ 2 = m ^ (1 : ℝ) * m ^ (-1 : ℝ) := by
          rw [Real.rpow_one, ← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hm_pos.le]
          norm_num
        rw [h1, ← Real.rpow_add hm_pos]; norm_num
      calc -(m * (C₁ * m ^ (-1 / 2 : ℝ)) ^ 2) / (128 * B ^ 2)
          = -(C₁ ^ 2 * (m * (m ^ (-1 / 2 : ℝ)) ^ 2)) / (128 * B ^ 2) := by ring
        _ = -(128 * B ^ 2 * (L + 1) * 1) / (128 * B ^ 2) := by rw [hm_cancel, hC₁_sq]
        _ = -(L + 1) := by field_simp [hB.ne']
    have hexp_le : 4 * Real.exp (-(L + 1)) ≤ ε / 4 := by
      have hlog : -(L + 1) ≤ Real.log (ε / 16) := by
        have hinv : Real.log (ε / 16) = -Real.log (16 / ε) := by
          rw [← Real.log_inv]; congr 1; field_simp [hε.ne']
        rw [hinv]; linarith [le_max_right (0 : ℝ) (Real.log (16 / ε))]
      calc 4 * Real.exp (-(L + 1)) ≤ 4 * Real.exp (Real.log (ε / 16)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlog) (by norm_num)
        _ = 4 * (ε / 16) := by rw [Real.exp_log (by positivity)]
        _ = ε / 4 := by ring
    exact htail.trans ((show 4 * Real.exp (-(m * (C₁ * m ^ (-1 / 2 : ℝ)) ^ 2) / (128 * B ^ 2)) =
      4 * Real.exp (-(L + 1)) by rw [hexp_arg]).trans_le hexp_le)
  have hE₂ : (sampleProdMeasure PPos PNeg nPos nNeg).real E₂ ≤ ε / 4 := by
    have htail := empHessianOp_sub_hessianOp_tail_le PPos PNeg hφPos hφNeg hφ_bd vStar
      hnPos_pos hnNeg_pos (t := lam / 4) (by positivity)
    have hrpow : 8 * B ^ 4 / (m * (lam / 4) ^ 2) =
        (128 * B ^ 4 / T ^ 2) * m ^ (-1 / 2 : ℝ) := by
      calc 8 * B ^ 4 / (m * (lam / 4) ^ 2)
          = (128 * B ^ 4 / T ^ 2) * (m * (m ^ (-1 / 4 : ℝ)) ^ 2)⁻¹ := by
            dsimp [lam]; rw [div_pow, mul_pow]; field_simp [hT.ne']; ring
        _ = (128 * B ^ 4 / T ^ 2) * m ^ (-1 / 2 : ℝ) := by
            rw [inv_mul_rpow_neg_quarter_sq hm_pos]
    have hbound := hN hm_nat_ge
    rw [hm_cast, show -(1 / 2 : ℝ) = -1 / 2 by norm_num] at hbound
    exact htail.trans (hrpow ▸ hbound)
  calc (sampleProdMeasure PPos PNeg nPos nNeg).real {ω | _}
      = (sampleProdMeasure PPos PNeg nPos nNeg).real (E₁ ∪ E₂) := rfl
    _ ≤ (sampleProdMeasure PPos PNeg nPos nNeg).real E₁ +
          (sampleProdMeasure PPos PNeg nPos nNeg).real E₂ := measureReal_union_le E₁ E₂
    _ ≤ ε / 4 + ε / 4 := add_le_add hE₁ hE₂
    _ = ε / 2 := by ring

/-- **Nonparametric convergence rate for `0 < β ≤ 1 / 2`**: assuming only Assumptions 1 and 3
(`IsStationaryScoreTarget` and `InHessianRangePow`),
bounded features `‖φ x‖ ≤ B`, and regularization `lam = T * n_{\min}^{-1 / 4}` (`T > 0`), the
estimator satisfies `‖vhat - vStar‖_H = O_p(n_{\min}^{-\beta / 4})`. -/
theorem empiricalArcEstimator_rate_le_half
    (PPos PNeg : Measure 𝒳) [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    {φ : 𝒳 → H} (hφPos : AEMeasurable φ PPos) (hφNeg : AEMeasurable φ PNeg)
    {B : ℝ} (hB : 0 < B) (hφ_bd : ∀ x, ‖φ x‖ ≤ B)
    {vStar : H} (hstat : IsStationaryScoreTarget PPos PNeg φ vStar)
    {β : ℝ} (hβ0 : 0 < β) (hβ_half : β ≤ 1 / 2)
    (hrange : InHessianRangePow PPos PNeg φ vStar β)
    {T : ℝ} (hT : 0 < T) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∃ N : ℕ,
      ∀ {nPos nNeg : ℕ}, N ≤ nPos → N ≤ nNeg →
        (sampleProdMeasure PPos PNeg nPos nNeg).real
          {ω : (Fin nPos → 𝒳) × (Fin nNeg → 𝒳) |
            M * (min nPos nNeg : ℝ) ^ (-β / 4) <
              ‖empiricalArcEstimator φ ω.1 ω.2
                (T * (min nPos nNeg : ℝ) ^ (-1 / 4 : ℝ)) - vStar‖} < ε := by
  obtain ⟨s, b, ν, hbd, heig, hν, g, hvStar_eq⟩ :=
    (inHessianRangePow_iff_exists_spectralPow hβ0.le).mp hrange
  intro ε hε
  obtain ⟨C₁, hC₁_pos, N, hN_pos, hN⟩ :=
    tail_grad_hess_prob_le PPos PNeg hφPos hφNeg hB hφ_bd hstat.1 hT hε
  let M : ℝ := 2 * C₁ / T + 2 * ‖g‖ * T ^ β
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg (by positivity)
    (mul_nonneg (by positivity) (Real.rpow_nonneg hT.le β))
  refine ⟨M, hM_pos, N, fun {nPos nNeg} hnPos hnNeg ↦ ?_⟩
  let m : ℝ := (min nPos nNeg : ℝ)
  let lam : ℝ := T * m ^ (-1 / 4 : ℝ)
  have hm_cast : ((min nPos nNeg : ℕ) : ℝ) = m := Nat.cast_min nPos nNeg
  have hm_ge : 1 ≤ min nPos nNeg := le_trans hN_pos (le_min hnPos hnNeg)
  have hm_pos : 0 < m := hm_cast ▸ (by exact_mod_cast hm_ge)
  have hm_one : 1 ≤ m := hm_cast ▸ (by exact_mod_cast hm_ge)
  have hlam_pos : 0 < lam := mul_pos hT (Real.rpow_pos_of_pos hm_pos _)
  have hsub : {ω : (Fin nPos → 𝒳) × (Fin nNeg → 𝒳) |
      M * m ^ (-β / 4) < ‖empiricalArcEstimator φ ω.1 ω.2 lam - vStar‖} ⊆
      {ω | C₁ * m ^ (-1 / 2 : ℝ) ≤ ‖gradEmpiricalArcLoss φ ω.1 ω.2 vStar‖ ∨
        lam / 4 ≤ ‖empHessianOp φ ω.1 ω.2 vStar - hessianOp PPos PNeg φ vStar‖} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_ofPred_eq, not_or, not_le] at hnot
    have hdet := (deterministic_energy_and_norm_bound PPos PNeg ω.1 ω.2 hstat.2.1 hφ_bd hlam_pos
      hβ0 heig hν hbd hvStar_eq.symm (by linarith [hnot.2, hlam_pos])).2
    have hβ' : min β (1 / 2) = β := min_eq_left hβ_half
    have hCg : ‖g‖ * (max 1 (2 * B ^ 2)) ^ (β - min β (1 / 2)) = ‖g‖ := by
      rw [hβ', sub_self, Real.rpow_zero, mul_one]
    have hterm1 : 2 * ‖gradEmpiricalArcLoss φ ω.1 ω.2 vStar‖ / lam ≤
        (2 * C₁ / T) * m ^ (-β / 4) :=
      two_mul_grad_div_lam_le_rpow hm_one hT hC₁_pos.le hnot.1.le (α := -β / 4) (by linarith)
    have hterm2 : 2 * (‖g‖ * (max 1 (2 * B ^ 2)) ^ (β - min β (1 / 2))) *
          lam ^ min β (1 / 2) = 2 * ‖g‖ * T ^ β * m ^ (-β / 4) := by
      rw [hCg, hβ']
      dsimp [lam]
      rw [Real.mul_rpow hT.le (Real.rpow_nonneg hm_pos.le _), ← Real.rpow_mul hm_pos.le]
      ring_nf
    simp only [Set.mem_ofPred_eq] at hω
    linarith [hdet, hterm1, hterm2, show M * m ^ (-β / 4) =
      (2 * C₁ / T) * m ^ (-β / 4) + 2 * ‖g‖ * T ^ β * m ^ (-β / 4) by dsimp [M]; ring]
  exact ((measureReal_mono hsub).trans (hN hnPos hnNeg)).trans_lt (half_lt_self hε)

/-- **Energy and slow Hilbert-norm rate for `1 / 2 ≤ β`**: assuming only Assumptions 1 and 3,
bounded features `‖φ x‖ ≤ B`, and `lam = T * n_{\min}^{-1 / 4}` (`T > 0`), both the Hessian-energy
error `√(⟪hessianOp u, u⟫ + lam ‖u‖²)` achieves `O_p(n_{\min}^{-1 / 4})` and the Hilbert-norm
error `‖vhat - vStar‖_H` achieves `O_p(n_{\min}^{-1 / 8})`. -/
theorem empiricalArcEstimator_energy_and_slow_rate
    (PPos PNeg : Measure 𝒳) [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    {φ : 𝒳 → H} (hφPos : AEMeasurable φ PPos) (hφNeg : AEMeasurable φ PNeg)
    {B : ℝ} (hB : 0 < B) (hφ_bd : ∀ x, ‖φ x‖ ≤ B)
    {vStar : H} (hstat : IsStationaryScoreTarget PPos PNeg φ vStar)
    {β : ℝ} (hβ_half : 1 / 2 ≤ β)
    (hrange : InHessianRangePow PPos PNeg φ vStar β)
    {T : ℝ} (hT : 0 < T) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∃ N : ℕ,
      ∀ {nPos nNeg : ℕ}, N ≤ nPos → N ≤ nNeg →
        let lam := T * (min nPos nNeg : ℝ) ^ (-1 / 4 : ℝ)
        (sampleProdMeasure PPos PNeg nPos nNeg).real
          {ω : (Fin nPos → 𝒳) × (Fin nNeg → 𝒳) |
            let u := empiricalArcEstimator φ ω.1 ω.2 lam - vStar
            M * (min nPos nNeg : ℝ) ^ (-1 / 4 : ℝ) <
              Real.sqrt (⟪hessianOp PPos PNeg φ vStar u, u⟫_ℝ + lam * ‖u‖ ^ 2) ∨
            M * (min nPos nNeg : ℝ) ^ (-1 / 8 : ℝ) < ‖u‖} < ε := by
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num) hβ_half
  obtain ⟨s, b, ν, hbd, heig, hν, g, hvStar_eq⟩ :=
    (inHessianRangePow_iff_exists_spectralPow hβ0.le).mp hrange
  intro ε hε
  obtain ⟨C₁, hC₁_pos, N, hN_pos, hN⟩ :=
    tail_grad_hess_prob_le PPos PNeg hφPos hφNeg hB hφ_bd hstat.1 hT hε
  let Cg : ℝ := ‖g‖ * (max 1 (2 * B ^ 2)) ^ (β - 1 / 2)
  let M : ℝ := max (2 * C₁ / Real.sqrt T + 2 * Cg * T) (2 * C₁ / T + 2 * Cg * Real.sqrt T)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨M, hM_pos, N, fun {nPos nNeg} hnPos hnNeg ↦ ?_⟩
  intro lam
  let m : ℝ := (min nPos nNeg : ℝ)
  have hm_cast : ((min nPos nNeg : ℕ) : ℝ) = m := Nat.cast_min nPos nNeg
  have hm_ge : 1 ≤ min nPos nNeg := le_trans hN_pos (le_min hnPos hnNeg)
  have hm_pos : 0 < m := hm_cast ▸ (by exact_mod_cast hm_ge)
  have hm_one : 1 ≤ m := hm_cast ▸ (by exact_mod_cast hm_ge)
  have hlam_pos : 0 < lam := mul_pos hT (Real.rpow_pos_of_pos hm_pos _)
  have hsub : {ω : (Fin nPos → 𝒳) × (Fin nNeg → 𝒳) |
      let u := empiricalArcEstimator φ ω.1 ω.2 lam - vStar
      M * m ^ (-1 / 4 : ℝ) <
        Real.sqrt (⟪hessianOp PPos PNeg φ vStar u, u⟫_ℝ + lam * ‖u‖ ^ 2) ∨
      M * m ^ (-1 / 8 : ℝ) < ‖u‖} ⊆
      {ω | C₁ * m ^ (-1 / 2 : ℝ) ≤ ‖gradEmpiricalArcLoss φ ω.1 ω.2 vStar‖ ∨
        lam / 4 ≤ ‖empHessianOp φ ω.1 ω.2 vStar - hessianOp PPos PNeg φ vStar‖} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_ofPred_eq, not_or, not_le] at hnot
    obtain ⟨hQ_bd, hu_bd⟩ := deterministic_energy_and_norm_bound PPos PNeg ω.1 ω.2 hstat.2.1
      hφ_bd hlam_pos hβ0 heig hν hbd hvStar_eq.symm (by linarith [hnot.2, hlam_pos])
    have hβ' : min β (1 / 2) = 1 / 2 := min_eq_right hβ_half
    rw [hβ'] at hQ_bd hu_bd
    have hCg_eq : ‖g‖ * (max 1 (2 * B ^ 2)) ^ (β - 1 / 2) = Cg := rfl
    rw [hCg_eq] at hQ_bd hu_bd
    have hlam_sqrt : Real.sqrt lam = Real.sqrt T * m ^ (-1 / 8 : ℝ) := by
      rw [Real.sqrt_mul hT.le, Real.sqrt_eq_rpow (m ^ (-1 / 4 : ℝ)),
        ← Real.rpow_mul hm_pos.le]; norm_num
    have hQ1 : 2 * ‖gradEmpiricalArcLoss φ ω.1 ω.2 vStar‖ / Real.sqrt lam ≤
        (2 * C₁ / Real.sqrt T) * m ^ (-1 / 4 : ℝ) :=
      grad_div_sqrt_lam_le_rpow hm_one hT hC₁_pos.le hnot.1.le (α := -1 / 4) (by norm_num)
    have hQ2 : 2 * Cg * lam ^ (1 / 2 + 1 / 2 : ℝ) = 2 * Cg * T * m ^ (-1 / 4 : ℝ) := by
      norm_num [lam]; ring
    have hu1 : 2 * ‖gradEmpiricalArcLoss φ ω.1 ω.2 vStar‖ / lam ≤
        (2 * C₁ / T) * m ^ (-1 / 8 : ℝ) :=
      two_mul_grad_div_lam_le_rpow hm_one hT hC₁_pos.le hnot.1.le (α := -1 / 8) (by norm_num)
    have hu2 : 2 * Cg * lam ^ (1 / 2 : ℝ) = 2 * Cg * Real.sqrt T * m ^ (-1 / 8 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, hlam_sqrt]; ring
    have hQ_tot : Real.sqrt (⟪hessianOp PPos PNeg φ vStar
          (empiricalArcEstimator φ ω.1 ω.2 lam - vStar),
          empiricalArcEstimator φ ω.1 ω.2 lam - vStar⟫_ℝ +
          lam * ‖empiricalArcEstimator φ ω.1 ω.2 lam - vStar‖ ^ 2) ≤
        M * m ^ (-1 / 4 : ℝ) := by
      have hm_le : (2 * C₁ / Real.sqrt T + 2 * Cg * T) * m ^ (-1 / 4 : ℝ) ≤
          M * m ^ (-1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hm_pos.le _)
      linarith [hQ_bd, hQ1, hQ2, hm_le]
    have hu_tot : ‖empiricalArcEstimator φ ω.1 ω.2 lam - vStar‖ ≤
        M * m ^ (-1 / 8 : ℝ) := by
      have hm_le : (2 * C₁ / T + 2 * Cg * Real.sqrt T) * m ^ (-1 / 8 : ℝ) ≤
          M * m ^ (-1 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hm_pos.le _)
      linarith [hu_bd, hu1, hu2, hm_le]
    simp only [Set.mem_ofPred_eq] at hω
    rcases hω with h1 | h2 <;> linarith
  exact ((measureReal_mono hsub).trans (hN hnPos hnNeg)).trans_lt (half_lt_self hε)

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
private lemma deterministic_local_interior_rate_bound {nPos nNeg : ℕ}
    (PPos PNeg : Measure 𝒳)
    {φ : 𝒳 → H} (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳)
    {vStar : H} (hvStar_feas : ∀ x, ⟪vStar, φ x⟫_ℝ ∈ Set.Icc 0 (Real.pi / 2))
    {r lam β : ℝ} (hr : 0 < r) (hlam : 0 < lam) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {s : Set H} {b : HilbertBasis s ℝ H} {ν : s → ℝ}
    (heig : ∀ e, hessianOp PPos PNeg φ vStar (b e) = ν e • b e) (hν : ∀ e, 0 ≤ ν e)
    (hbd : ∃ C, ∀ e, |(ν e) ^ β| ≤ C) {g : H} (hvStar_eq : vStar = b.spectralPow ν β hbd g)
    (hloc : ∀ v ∈ Metric.closedBall vStar r,
      (∀ i, ⟪v, φ (xPos i)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2)) ∧
      (∀ j, ⟪v, φ (xNeg j)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2)))
    (hu_in_ball : ‖empiricalArcEstimator φ xPos xNeg lam - vStar‖ ≤ r)
    (hhess_close : ‖empHessianOp φ xPos xNeg vStar - hessianOp PPos PNeg φ vStar‖ ≤ lam / 4) :
    let vhat := empiricalArcEstimator φ xPos xNeg lam
    let u := vhat - vStar
    ‖u‖ ≤ 2 * (‖gradEmpiricalArcLoss φ xPos xNeg vStar‖ / lam + lam ^ β * ‖g‖ +
      (Real.pi / (4 * r * lam)) *
        (⟪hessianOp PPos PNeg φ vStar u, u⟫_ℝ + lam * ‖u‖ ^ 2)) := by
  intro vhat u
  have hvhat_ball : vhat ∈ Metric.closedBall vStar r := by
    simpa [Metric.mem_closedBall, dist_eq_norm, u] using hu_in_ball
  have hkkt_eq := gradEmpiricalArcLoss_add_smul_eq_zero_of_interior φ xPos xNeg hlam
    (hloc vhat hvhat_ball).1 (hloc vhat hvhat_ball).2
  have hball_feas : Metric.closedBall vStar r ⊆ arcFeasibleSet φ xPos xNeg := fun w hw ↦ by
    rw [mem_arcFeasibleSet_iff]
    exact ⟨fun i ↦ Ioo_subset_Icc_self ((hloc w hw).1 i),
      fun j ↦ Ioo_subset_Icc_self ((hloc w hw).2 j)⟩
  let sVec := resolventOp b ν lam hν hlam u
  have hs_norm : ‖sVec‖ ≤ ‖u‖ / lam := by
    calc ‖sVec‖ ≤ ‖resolventOp b ν lam hν hlam‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ lam⁻¹ * ‖u‖ :=
          mul_le_mul_of_nonneg_right (resolventOp_norm_le b ν lam hν hlam) (norm_nonneg _)
      _ = ‖u‖ / lam := by ring
  have hdecomp : hessianOp PPos PNeg φ vStar u + lam • u =
      -gradEmpiricalArcLoss φ xPos xNeg vStar - lam • vStar +
        (hessianOp PPos PNeg φ vStar - empHessianOp φ xPos xNeg vStar) u -
        (gradEmpiricalArcLoss φ xPos xNeg (vStar + u) - gradEmpiricalArcLoss φ xPos xNeg vStar -
          empHessianOp φ xPos xNeg vStar u) := by
    have hv : vStar + u = vhat := by dsimp [u]; abel
    have hlam_u : lam • u = -gradEmpiricalArcLoss φ xPos xNeg (vStar + u) - lam • vStar := by
      have hk : gradEmpiricalArcLoss φ xPos xNeg (vStar + u) + lam • (vStar + u) = 0 := by
        simpa [hv] using hkkt_eq
      rw [smul_add] at hk
      rw [← add_zero (-gradEmpiricalArcLoss φ xPos xNeg (vStar + u) - lam • vStar), ← hk]
      abel
    rw [sub_apply, hlam_u]
    abel
  have hu_sq : ‖u‖ ^ 2 = ⟪sVec, hessianOp PPos PNeg φ vStar u + lam • u⟫_ℝ :=
    (inner_resolventOp_hessian_add_smul heig hν hlam u).symm
  have ht1 : ⟪sVec, -gradEmpiricalArcLoss φ xPos xNeg vStar⟫_ℝ ≤
      (‖gradEmpiricalArcLoss φ xPos xNeg vStar‖ / lam) * ‖u‖ := by
    calc ⟪sVec, -gradEmpiricalArcLoss φ xPos xNeg vStar⟫_ℝ
        ≤ ‖sVec‖ * ‖-gradEmpiricalArcLoss φ xPos xNeg vStar‖ :=
          (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ = ‖sVec‖ * ‖gradEmpiricalArcLoss φ xPos xNeg vStar‖ := by rw [norm_neg]
      _ ≤ (‖u‖ / lam) * ‖gradEmpiricalArcLoss φ xPos xNeg vStar‖ :=
          mul_le_mul_of_nonneg_right hs_norm (norm_nonneg _)
      _ = (‖gradEmpiricalArcLoss φ xPos xNeg vStar‖ / lam) * ‖u‖ := by ring
  have ht2 : -⟪sVec, lam • vStar⟫_ℝ ≤ lam ^ β * ‖g‖ * ‖u‖ := by
    rw [hvStar_eq]
    exact (neg_le_abs _).trans (inner_resolventOp_smul_le b ν hν hlam hβ0.le hβ1 hbd g u)
  have ht3 : ⟪sVec, (hessianOp PPos PNeg φ vStar - empHessianOp φ xPos xNeg vStar) u⟫_ℝ ≤
      (1 / 4 : ℝ) * ‖u‖ ^ 2 := by
    calc ⟪sVec, (hessianOp PPos PNeg φ vStar - empHessianOp φ xPos xNeg vStar) u⟫_ℝ
        ≤ ‖sVec‖ * ‖(hessianOp PPos PNeg φ vStar - empHessianOp φ xPos xNeg vStar) u‖ :=
          (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ ≤ (‖u‖ / lam) *
            (‖empHessianOp φ xPos xNeg vStar - hessianOp PPos PNeg φ vStar‖ * ‖u‖) := by
          refine mul_le_mul hs_norm ?_ (norm_nonneg _) (by positivity)
          rw [← norm_sub_rev (hessianOp PPos PNeg φ vStar)]
          exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖u‖ / lam) * ((lam / 4) * ‖u‖) := by gcongr
      _ = (1 / 4 : ℝ) * ‖u‖ ^ 2 := by field_simp [hlam.ne']
  have hemp_quad_nn : 0 ≤ ⟪empHessianOp φ xPos xNeg vStar u, u⟫_ℝ := by
    have hv0 := hball_feas (Metric.mem_closedBall_self hr.le)
    rw [mem_arcFeasibleSet_iff] at hv0
    simp only [empHessianOp_apply, inner_add_left, inner_smul_left, sum_inner, RCLike.conj_to_real]
    refine add_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun i _ ↦ ?_))
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun j _ ↦ ?_))
    · rw [real_inner_comm u (φ _), mul_assoc, ← sq]
      exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (hv0.1 i).1
        ((hv0.1 i).2.trans (half_le_self Real.pi_pos.le))) (sq_nonneg _)
    · rw [real_inner_comm u (φ _), mul_assoc, ← sq]
      exact mul_nonneg (Real.cos_nonneg_of_mem_Icc
        ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans (hv0.2 j).1, (hv0.2 j).2⟩) (sq_nonneg _)
  have hemp_quad_le : ⟪empHessianOp φ xPos xNeg vStar u, u⟫_ℝ ≤
      ⟪hessianOp PPos PNeg φ vStar u, u⟫_ℝ + lam * ‖u‖ ^ 2 := by
    have hdiff : ⟪(empHessianOp φ xPos xNeg vStar - hessianOp PPos PNeg φ vStar) u, u⟫_ℝ ≤
        (lam / 4) * ‖u‖ ^ 2 := by
      calc ⟪(empHessianOp φ xPos xNeg vStar - hessianOp PPos PNeg φ vStar) u, u⟫_ℝ
          ≤ ‖(empHessianOp φ xPos xNeg vStar - hessianOp PPos PNeg φ vStar) u‖ * ‖u‖ :=
            (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        _ ≤ (‖empHessianOp φ xPos xNeg vStar - hessianOp PPos PNeg φ vStar‖ * ‖u‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg u)
        _ ≤ (lam / 4) * ‖u‖ ^ 2 := by
            rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right hhess_close (sq_nonneg _)
    have heq : ⟪empHessianOp φ xPos xNeg vStar u, u⟫_ℝ =
        ⟪hessianOp PPos PNeg φ vStar u, u⟫_ℝ +
          ⟪(empHessianOp φ xPos xNeg vStar - hessianOp PPos PNeg φ vStar) u, u⟫_ℝ := by
      simp [sub_apply, inner_sub_left]
    linarith [hdiff, heq, mul_nonneg hlam.le (sq_nonneg ‖u‖)]
  have ht4 : -⟪sVec, gradEmpiricalArcLoss φ xPos xNeg (vStar + u) -
        gradEmpiricalArcLoss φ xPos xNeg vStar - empHessianOp φ xPos xNeg vStar u⟫_ℝ ≤
      ((Real.pi / (4 * r * lam)) *
        (⟪hessianOp PPos PNeg φ vStar u, u⟫_ℝ + lam * ‖u‖ ^ 2)) * ‖u‖ := by
    have hrem := abs_inner_gradEmpiricalArcLoss_rem_le_empHessianOp φ xPos xNeg hr hball_feas
      u sVec
    have hpi_pos := Real.pi_pos
    calc -⟪sVec, gradEmpiricalArcLoss φ xPos xNeg (vStar + u) -
            gradEmpiricalArcLoss φ xPos xNeg vStar - empHessianOp φ xPos xNeg vStar u⟫_ℝ
        ≤ (Real.pi * ‖sVec‖ / (4 * r)) * ⟪empHessianOp φ xPos xNeg vStar u, u⟫_ℝ :=
          (neg_le_abs _).trans hrem
      _ ≤ (Real.pi * (‖u‖ / lam) / (4 * r)) *
            (⟪hessianOp PPos PNeg φ vStar u, u⟫_ℝ + lam * ‖u‖ ^ 2) := by
          refine mul_le_mul ?_ hemp_quad_le hemp_quad_nn (by positivity)
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs_norm hpi_pos.le)
            (by positivity)
      _ = ((Real.pi / (4 * r * lam)) *
            (⟪hessianOp PPos PNeg φ vStar u, u⟫_ℝ + lam * ‖u‖ ^ 2)) * ‖u‖ := by ring
  have hcomb : (3 / 4 : ℝ) * ‖u‖ ^ 2 ≤
      (‖gradEmpiricalArcLoss φ xPos xNeg vStar‖ / lam + lam ^ β * ‖g‖ +
        (Real.pi / (4 * r * lam)) *
          (⟪hessianOp PPos PNeg φ vStar u, u⟫_ℝ + lam * ‖u‖ ^ 2)) * ‖u‖ := by
    have hexp : ⟪sVec, hessianOp PPos PNeg φ vStar u + lam • u⟫_ℝ =
        ⟪sVec, -gradEmpiricalArcLoss φ xPos xNeg vStar⟫_ℝ - ⟪sVec, lam • vStar⟫_ℝ +
          ⟪sVec, (hessianOp PPos PNeg φ vStar - empHessianOp φ xPos xNeg vStar) u⟫_ℝ -
          ⟪sVec, gradEmpiricalArcLoss φ xPos xNeg (vStar + u) -
            gradEmpiricalArcLoss φ xPos xNeg vStar -
            empHessianOp φ xPos xNeg vStar u⟫_ℝ := by
      rw [hdecomp, inner_sub_right, inner_add_right, inner_sub_right]
    have hsum := hu_sq.trans hexp
    linarith [hsum, ht1, ht2, ht3, ht4]
  have hHess_nn : 0 ≤ ⟪hessianOp PPos PNeg φ vStar u, u⟫_ℝ :=
    (isPositive_hessianOp PPos PNeg φ hvStar_feas).inner_nonneg_left u
  have hpi_pos := Real.pi_pos
  rcases (norm_nonneg u).eq_or_lt with h0 | hu_pos
  · rw [← h0]
    have ht_nn : 0 ≤ lam ^ β := Real.rpow_nonneg hlam.le β
    positivity
  · have hdiv_u : (3 / 4 : ℝ) * ‖u‖ ≤
        ‖gradEmpiricalArcLoss φ xPos xNeg vStar‖ / lam + lam ^ β * ‖g‖ +
          (Real.pi / (4 * r * lam)) *
            (⟪hessianOp PPos PNeg φ vStar u, u⟫_ℝ + lam * ‖u‖ ^ 2) := by
      nlinarith [hcomb, hu_pos]
    linarith [hdiv_u, hu_pos]

omit [CompleteSpace H] [SecondCountableTopology H] in
private lemma exists_radius_compl_measure_eq_zero_of_hasLocalInteriorRegion
    (PPos PNeg : Measure 𝒳) [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    {φ : 𝒳 → H} (hφPos : AEMeasurable φ PPos) (hφNeg : AEMeasurable φ PNeg)
    {vStar : H} {δ : ℕ → ℝ} (hloc : HasLocalInteriorRegion PPos PNeg φ vStar δ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ nPos nNeg : ℕ,
      (sampleProdMeasure PPos PNeg nPos nNeg).real
        {ω : (Fin nPos → 𝒳) × (Fin nNeg → 𝒳) | ∀ v ∈ Metric.closedBall vStar r₀,
          (∀ i, ⟪v, φ (ω.1 i)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2)) ∧
          (∀ j, ⟪v, φ (ω.2 j)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2))}ᶜ = 0 := by
  have hloc_ev : ∀ᶠ p : ℕ × ℕ in Filter.atTop ×ˢ Filter.atTop,
      (1 / 2 : ℝ) < ((Measure.pi fun _ : Fin p.1 ↦ PPos).prod
        (Measure.pi fun _ : Fin p.2 ↦ PNeg)).real
        {ω : (Fin p.1 → 𝒳) × (Fin p.2 → 𝒳) | ∀ v ∈ Metric.closedBall vStar (δ (min p.1 p.2)),
          (∀ i, ⟪v, φ (ω.1 i)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2)) ∧
          (∀ j, ⟪v, φ (ω.2 j)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2))} :=
    hloc.2.2.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  rw [Filter.Eventually, Filter.mem_prod_same_iff] at hloc_ev
  obtain ⟨S_loc, hS_loc_mem, hS_loc⟩ := hloc_ev
  obtain ⟨N₀, hN₀⟩ := Filter.mem_atTop_sets.mp hS_loc_mem
  let N : ℕ := max 1 N₀
  have hN_ge₀ : N₀ ≤ N := le_max_right 1 N₀
  let r₀ : ℝ := δ N
  have hr₀ : 0 < r₀ := hloc.2.1 N
  have hball_iff (y : H) : (∀ v ∈ Metric.closedBall vStar r₀,
      ⟪v, y⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2)) ↔
      r₀ * ‖y‖ < ⟪vStar, y⟫_ℝ ∧ ⟪vStar, y⟫_ℝ + r₀ * ‖y‖ < Real.pi / 2 := by
    constructor
    · intro hall
      rcases eq_or_ne y 0 with rfl | hy
      · have h0 := hall vStar (Metric.mem_closedBall_self hr₀.le)
        simp only [inner_zero_right, Set.mem_Ioo] at h0
        exact absurd h0.1 (lt_irrefl 0)
      · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
        have hmem_sub : vStar - (r₀ / ‖y‖) • y ∈ Metric.closedBall vStar r₀ := by
          rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_of_nonneg (div_nonneg hr₀.le hy_pos.le), div_mul_cancel₀ _ hy_pos.ne']
        have hmem_add : vStar + (r₀ / ‖y‖) • y ∈ Metric.closedBall vStar r₀ := by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (div_nonneg hr₀.le hy_pos.le), div_mul_cancel₀ _ hy_pos.ne']
        have h1 := (hall _ hmem_sub).1
        have h2 := (hall _ hmem_add).2
        rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq] at h1
        rw [inner_add_left, inner_smul_left, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq] at h2
        have hsq : r₀ / ‖y‖ * ‖y‖ ^ 2 = r₀ * ‖y‖ := by field_simp [hy_pos.ne']
        rw [hsq] at h1 h2
        exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩ v hv
      rw [Metric.mem_closedBall, dist_eq_norm] at hv
      have hd : |⟪v, y⟫_ℝ - ⟪vStar, y⟫_ℝ| ≤ r₀ * ‖y‖ := by
        rw [← inner_sub_left]
        exact (abs_real_inner_le_norm (v - vStar) y).trans
          (mul_le_mul_of_nonneg_right hv (norm_nonneg y))
      rw [abs_le] at hd
      exact ⟨by linarith, by linarith⟩
  let U : Set H := {y : H | r₀ * ‖y‖ < ⟪vStar, y⟫_ℝ ∧ ⟪vStar, y⟫_ℝ + r₀ * ‖y‖ < Real.pi / 2}
  have hU_open : IsOpen U :=
    (isOpen_lt (Continuous.mul continuous_const continuous_norm)
      (Continuous.inner continuous_const continuous_id)).inter
      (isOpen_lt (Continuous.add (Continuous.inner continuous_const continuous_id)
        (Continuous.mul continuous_const continuous_norm)) continuous_const)
  let A : Set 𝒳 := φ ⁻¹' U
  have hA_Pos_null : NullMeasurableSet A PPos := hφPos.nullMeasurable hU_open.measurableSet
  have hA_Neg_null : NullMeasurableSet A PNeg := hφNeg.nullMeasurable hU_open.measurableSet
  have hGood_eq (n₁ n₂ : ℕ) :
      {ω : (Fin n₁ → 𝒳) × (Fin n₂ → 𝒳) | ∀ v ∈ Metric.closedBall vStar r₀,
        (∀ i, ⟪v, φ (ω.1 i)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2)) ∧
        (∀ j, ⟪v, φ (ω.2 j)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2))} =
      (Set.univ.pi fun _ : Fin n₁ ↦ A) ×ˢ (Set.univ.pi fun _ : Fin n₂ ↦ A) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ_pi, A, Set.mem_preimage, U,
      ← hball_iff]
    exact ⟨fun h ↦ ⟨fun i v hv ↦ (h v hv).1 i, fun j v hv ↦ (h v hv).2 j⟩,
      fun h v hv ↦ ⟨fun i ↦ h.1 i v hv, fun j ↦ h.2 j v hv⟩⟩
  have hpi_measure {μ : Measure 𝒳} [IsProbabilityMeasure μ] (n : ℕ) :
      (Measure.pi fun _ : Fin n ↦ μ) (Set.univ.pi fun _ : Fin n ↦ A) = μ A ^ n := by
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hA_Pos_one : PPos A = 1 := by
    by_contra hne
    have hlt : PPos.real A < 1 := by
      have hlt_enn : PPos A < ENNReal.ofReal 1 := by
        simpa using lt_of_le_of_ne prob_le_one hne
      rw [measureReal_def]
      exact ENNReal.toReal_lt_of_lt_ofReal hlt_enn
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hlt
    let n₁ : ℕ := max N M
    have hn₁_N : N ≤ n₁ := le_max_left N M
    have hn₁_M : M ≤ n₁ := le_max_right N M
    have hmin : min n₁ N = N := min_eq_right hn₁_N
    have hgt : (1 / 2 : ℝ) < ((Measure.pi fun _ : Fin n₁ ↦ PPos).prod
        (Measure.pi fun _ : Fin N ↦ PNeg)).real
        {ω : (Fin n₁ → 𝒳) × (Fin N → 𝒳) | ∀ v ∈ Metric.closedBall vStar (δ (min n₁ N)),
          (∀ i, ⟪v, φ (ω.1 i)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2)) ∧
          (∀ j, ⟪v, φ (ω.2 j)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2))} :=
      @hS_loc (n₁, N) ⟨hN₀ n₁ (hN_ge₀.trans hn₁_N), hN₀ N hN_ge₀⟩
    rw [hmin, show δ N = r₀ from rfl, hGood_eq n₁ N, measureReal_def, Measure.prod_prod,
      hpi_measure n₁, hpi_measure N, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_pow, ← measureReal_def, ← measureReal_def] at hgt
    have hpow_le : PPos.real A ^ n₁ ≤ PPos.real A ^ M :=
      pow_le_pow_of_le_one measureReal_nonneg hlt.le hn₁_M
    have hN_le : PNeg.real A ^ N ≤ 1 := pow_le_one₀ measureReal_nonneg
      ((measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ)
    have hprod_le : PPos.real A ^ n₁ * PNeg.real A ^ N ≤ PPos.real A ^ M :=
      (mul_le_of_le_one_right (pow_nonneg measureReal_nonneg _) hN_le).trans hpow_le
    linarith
  have hA_Neg_one : PNeg A = 1 := by
    by_contra hne
    have hlt : PNeg.real A < 1 := by
      have hlt_enn : PNeg A < ENNReal.ofReal 1 := by
        simpa using lt_of_le_of_ne prob_le_one hne
      rw [measureReal_def]
      exact ENNReal.toReal_lt_of_lt_ofReal hlt_enn
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hlt
    let n₂ : ℕ := max N M
    have hn₂_N : N ≤ n₂ := le_max_left N M
    have hn₂_M : M ≤ n₂ := le_max_right N M
    have hmin : min N n₂ = N := min_eq_left hn₂_N
    have hgt : (1 / 2 : ℝ) < ((Measure.pi fun _ : Fin N ↦ PPos).prod
        (Measure.pi fun _ : Fin n₂ ↦ PNeg)).real
        {ω : (Fin N → 𝒳) × (Fin n₂ → 𝒳) | ∀ v ∈ Metric.closedBall vStar (δ (min N n₂)),
          (∀ i, ⟪v, φ (ω.1 i)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2)) ∧
          (∀ j, ⟪v, φ (ω.2 j)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2))} :=
      @hS_loc (N, n₂) ⟨hN₀ N hN_ge₀, hN₀ n₂ (hN_ge₀.trans hn₂_N)⟩
    rw [hmin, show δ N = r₀ from rfl, hGood_eq N n₂, measureReal_def, Measure.prod_prod,
      hpi_measure N, hpi_measure n₂, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_pow, ← measureReal_def, ← measureReal_def] at hgt
    have hpow_le : PNeg.real A ^ n₂ ≤ PNeg.real A ^ M :=
      pow_le_pow_of_le_one measureReal_nonneg hlt.le hn₂_M
    have hN_le : PPos.real A ^ N ≤ 1 := pow_le_one₀ measureReal_nonneg
      ((measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ)
    have hprod_le : PPos.real A ^ N * PNeg.real A ^ n₂ ≤ PNeg.real A ^ M :=
      (mul_le_of_le_one_left (pow_nonneg measureReal_nonneg _) hN_le).trans hpow_le
    linarith
  have hpi_null {μ : Measure 𝒳} [IsProbabilityMeasure μ] (hA_null : NullMeasurableSet A μ)
      (hA_one : μ A = 1) (n : ℕ) :
      (Measure.pi fun _ : Fin n ↦ μ) (Set.univ.pi fun _ : Fin n ↦ A)ᶜ = 0 := by
    have hm_compl : μ Aᶜ = 0 := (prob_compl_eq_zero_iff₀ hA_null).mpr hA_one
    have hsub : (Set.univ.pi fun _ : Fin n ↦ A)ᶜ ⊆
        ⋃ i : Fin n, Function.eval i ⁻¹' Aᶜ := by
      intro f hf
      simp only [Set.mem_compl_iff, Set.mem_univ_pi, not_forall] at hf
      obtain ⟨i, hi⟩ := hf
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    refine measure_mono_null hsub (measure_iUnion_null_iff.mpr fun i ↦ ?_)
    rw [(MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ) i).measure_preimage
      hA_null.compl, hm_compl]
  refine ⟨r₀, hr₀, fun nPos nNeg ↦ ?_⟩
  rw [measureReal_def, sampleProdMeasure_def, hGood_eq nPos nNeg]
  have hcompl_sub : ((Set.univ.pi fun _ : Fin nPos ↦ A) ×ˢ (Set.univ.pi fun _ : Fin nNeg ↦ A))ᶜ ⊆
      (Set.univ.pi fun _ : Fin nPos ↦ A)ᶜ ×ˢ Set.univ ∪
        Set.univ ×ˢ (Set.univ.pi fun _ : Fin nNeg ↦ A)ᶜ := by
    rintro ⟨ω₁, ω₂⟩ hω
    simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or] at hω
    rcases hω with h₁ | h₂
    · exact Or.inl ⟨h₁, trivial⟩
    · exact Or.inr ⟨trivial, h₂⟩
  have hzero : ((Measure.pi fun _ : Fin nPos ↦ PPos).prod (Measure.pi fun _ : Fin nNeg ↦ PNeg))
      ((Set.univ.pi fun _ : Fin nPos ↦ A) ×ˢ (Set.univ.pi fun _ : Fin nNeg ↦ A))ᶜ = 0 := by
    refine measure_mono_null hcompl_sub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, hpi_null hA_Pos_null hA_Pos_one nPos, zero_mul]
    · rw [Measure.prod_prod, hpi_null hA_Neg_null hA_Neg_one nNeg, mul_zero]
  rw [hzero, ENNReal.toReal_zero]

/-- **Theorem 1 (`\label{thm:base}`, Section 4.3 & repaired Appendix E)**: under bounded features
`‖φ x‖ ≤ B`, **Assumption 1** (`IsStationaryScoreTarget`), **Assumption 2**
(`HasLocalInteriorRegion`), and **Assumption 3** (`InHessianRangePow PPos PNeg φ vStar β`)
for any `β ∈ (0, 1]`, the empirical RKHS arc-length estimator with `lam = T * n_{\min}^{-1 / 4}`
(`T > 0`) satisfies `‖vhat - vStar‖_H = O_p(n_{\min}^{-\beta / 4})` (without requiring any
auxiliary bounds on `δ_{n_{\min}}`). -/
theorem empiricalArcEstimator_rate_of_hasLocalInteriorRegion
    (PPos PNeg : Measure 𝒳) [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    {φ : 𝒳 → H} (hφPos : AEMeasurable φ PPos) (hφNeg : AEMeasurable φ PNeg)
    {B : ℝ} (hB : 0 < B) (hφ_bd : ∀ x, ‖φ x‖ ≤ B)
    {vStar : H} (hstat : IsStationaryScoreTarget PPos PNeg φ vStar)
    {δ : ℕ → ℝ} (hloc : HasLocalInteriorRegion PPos PNeg φ vStar δ)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hrange : InHessianRangePow PPos PNeg φ vStar β)
    {T : ℝ} (hT : 0 < T) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∃ N : ℕ,
      ∀ {nPos nNeg : ℕ}, N ≤ nPos → N ≤ nNeg →
        (sampleProdMeasure PPos PNeg nPos nNeg).real
          {ω : (Fin nPos → 𝒳) × (Fin nNeg → 𝒳) |
            M * (min nPos nNeg : ℝ) ^ (-β / 4) <
              ‖empiricalArcEstimator φ ω.1 ω.2
                (T * (min nPos nNeg : ℝ) ^ (-1 / 4 : ℝ)) - vStar‖} < ε := by
  rcases le_or_gt β (1 / 2) with hβ_le | hβ_gt
  · exact empiricalArcEstimator_rate_le_half PPos PNeg hφPos hφNeg hB hφ_bd hstat hβ0 hβ_le
      hrange hT
  · obtain ⟨s, b, ν, hbd, heig, hν, g, hvStar_eq⟩ :=
      (inHessianRangePow_iff_exists_spectralPow hβ0.le).mp hrange
    obtain ⟨r₀, hr₀_pos, hr₀_compl⟩ :=
      exists_radius_compl_measure_eq_zero_of_hasLocalInteriorRegion PPos PNeg hφPos hφNeg hloc
    intro ε hε
    obtain ⟨C₁, hC₁_pos, N₀, hN₀_pos, hN₀⟩ :=
      tail_grad_hess_prob_le PPos PNeg hφPos hφNeg hB hφ_bd hstat.1 hT hε
    let β' : ℝ := min β (1 / 2)
    have hβ'_eq : β' = 1 / 2 := min_eq_right hβ_gt.le
    let Cg : ℝ := ‖g‖ * (max 1 (2 * B ^ 2)) ^ (β - β')
    let C_u : ℝ := 2 * C₁ / T + 2 * Cg * T ^ β'
    let C_Q : ℝ := 2 * C₁ / Real.sqrt T + 2 * Cg * T ^ (β' + 1 / 2)
    have hCu_pos : 0 < C_u := add_pos_of_pos_of_nonneg (by positivity)
      (mul_nonneg (by positivity) (Real.rpow_nonneg hT.le _))
    obtain ⟨N₁, hN₁_pos, hN₁⟩ := natCast_rpow_tendsto_mul (A := C_u)
      (α := 1 / 8) (ε := r₀) hCu_pos.le (by norm_num) hr₀_pos
    let N : ℕ := max N₀ N₁
    let M : ℝ := 2 * (C₁ / T + T ^ β * ‖g‖ + (Real.pi / (4 * r₀ * T)) * C_Q ^ 2)
    have hM_pos : 0 < M := by
      have hpi_pos := Real.pi_pos
      have hfirst : 0 < C₁ / T := by positivity
      have hrest : 0 ≤ T ^ β * ‖g‖ + (Real.pi / (4 * r₀ * T)) * C_Q ^ 2 := by
        have ht : 0 ≤ T ^ β := Real.rpow_nonneg hT.le _
        positivity
      linarith
    refine ⟨M, hM_pos, N, fun {nPos nNeg} hnPos hnNeg ↦ ?_⟩
    have hnPos₀ : N₀ ≤ nPos := (le_max_left N₀ N₁).trans hnPos
    have hnNeg₀ : N₀ ≤ nNeg := (le_max_left N₀ N₁).trans hnNeg
    have hm_ge₁ : N₁ ≤ min nPos nNeg := (le_max_right N₀ N₁).trans (le_min hnPos hnNeg)
    let m_nat : ℕ := min nPos nNeg
    let m : ℝ := (min nPos nNeg : ℝ)
    let lam : ℝ := T * m ^ (-1 / 4 : ℝ)
    have hm_cast : (m_nat : ℝ) = m := Nat.cast_min nPos nNeg
    have hm_ge_one : 1 ≤ m_nat := le_trans hN₁_pos hm_ge₁
    have hm_pos : 0 < m := hm_cast ▸ (by exact_mod_cast hm_ge_one)
    have hm_one : 1 ≤ m := hm_cast ▸ (by exact_mod_cast hm_ge_one)
    have hlam_pos : 0 < lam := mul_pos hT (Real.rpow_pos_of_pos hm_pos _)
    let GoodLoc : Set ((Fin nPos → 𝒳) × (Fin nNeg → 𝒳)) :=
      {ω | ∀ v ∈ Metric.closedBall vStar r₀,
        (∀ i, ⟪v, φ (ω.1 i)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2)) ∧
        (∀ j, ⟪v, φ (ω.2 j)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2))}
    have hBadLoc : (sampleProdMeasure PPos PNeg nPos nNeg).real GoodLocᶜ = 0 :=
      hr₀_compl nPos nNeg
    let Bad₁ : Set ((Fin nPos → 𝒳) × (Fin nNeg → 𝒳)) :=
      {ω | C₁ * m ^ (-1 / 2 : ℝ) ≤ ‖gradEmpiricalArcLoss φ ω.1 ω.2 vStar‖ ∨
        lam / 4 ≤ ‖empHessianOp φ ω.1 ω.2 vStar - hessianOp PPos PNeg φ vStar‖}
    have hBad₁ : (sampleProdMeasure PPos PNeg nPos nNeg).real Bad₁ ≤ ε / 2 :=
      hN₀ hnPos₀ hnNeg₀
    have hsub : {ω : (Fin nPos → 𝒳) × (Fin nNeg → 𝒳) |
        M * m ^ (-β / 4) < ‖empiricalArcEstimator φ ω.1 ω.2 lam - vStar‖} ⊆
        Bad₁ ∪ GoodLocᶜ := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
      obtain ⟨hnot₁, hω_loc⟩ := hnot
      simp only [Set.mem_ofPred_eq, Bad₁, not_or, not_le] at hnot₁
      obtain ⟨hgrad_lt, hhess_lt⟩ := hnot₁
      obtain ⟨hQ_bd, hu_bd⟩ := deterministic_energy_and_norm_bound PPos PNeg ω.1 ω.2 hstat.2.1
        hφ_bd hlam_pos hβ0 heig hν hbd hvStar_eq.symm (by linarith [hhess_lt, hlam_pos])
      set u := empiricalArcEstimator φ ω.1 ω.2 lam - vStar
      have hu_Cu : ‖u‖ ≤ C_u * m ^ (-1 / 8 : ℝ) := by
        have h1 : 2 * ‖gradEmpiricalArcLoss φ ω.1 ω.2 vStar‖ / lam ≤
            (2 * C₁ / T) * m ^ (-1 / 8 : ℝ) :=
          two_mul_grad_div_lam_le_rpow hm_one hT hC₁_pos.le hgrad_lt.le
            (α := -1 / 8) (by norm_num)
        have h2 : 2 * Cg * lam ^ (min β (1 / 2)) = 2 * Cg * T ^ β' * m ^ (-1 / 8 : ℝ) := by
          change 2 * Cg * lam ^ β' = 2 * Cg * T ^ β' * m ^ (-1 / 8 : ℝ)
          dsimp [lam]
          rw [Real.mul_rpow hT.le (Real.rpow_nonneg hm_pos.le _),
            ← Real.rpow_mul hm_pos.le, hβ'_eq]
          ring_nf
        have hCg_eq : ‖g‖ * (max 1 (2 * B ^ 2)) ^ (β - min β (1 / 2)) = Cg := rfl
        rw [hCg_eq] at hu_bd
        linarith [hu_bd, h1, h2, show (2 * C₁ / T) * m ^ (-1 / 8 : ℝ) +
          2 * Cg * T ^ β' * m ^ (-1 / 8 : ℝ) = C_u * m ^ (-1 / 8 : ℝ) by dsimp [C_u]; ring]
      have hu_in_ball : ‖u‖ ≤ r₀ := by
        have hN₁_bd : C_u * m ^ (-(1 / 8 : ℝ)) ≤ r₀ := hm_cast ▸ hN₁ hm_ge₁
        have hexp : (-1 / 8 : ℝ) = -(1 / 8 : ℝ) := by norm_num
        exact hu_Cu.trans (hexp ▸ hN₁_bd)
      have hdet := deterministic_local_interior_rate_bound PPos PNeg ω.1 ω.2 hstat.2.1 hr₀_pos
        hlam_pos hβ0 hβ1 heig hν hbd hvStar_eq.symm hω_loc hu_in_ball hhess_lt.le
      have hsqrtQ : Real.sqrt (⟪hessianOp PPos PNeg φ vStar u, u⟫_ℝ + lam * ‖u‖ ^ 2) ≤
          C_Q * m ^ (-1 / 4 : ℝ) := by
        have h1 : 2 * ‖gradEmpiricalArcLoss φ ω.1 ω.2 vStar‖ / Real.sqrt lam ≤
            (2 * C₁ / Real.sqrt T) * m ^ (-1 / 4 : ℝ) :=
          grad_div_sqrt_lam_le_rpow hm_one hT hC₁_pos.le hgrad_lt.le
            (α := -1 / 4) (by norm_num)
        have h2 : 2 * (‖g‖ * (max 1 (2 * B ^ 2)) ^ (β - min β (1 / 2))) *
            lam ^ (min β (1 / 2) + 1 / 2) =
            2 * Cg * T ^ (β' + 1 / 2) * m ^ (-1 / 4 : ℝ) := by
          change 2 * Cg * lam ^ (β' + 1 / 2) = 2 * Cg * T ^ (β' + 1 / 2) * m ^ (-1 / 4 : ℝ)
          dsimp [lam]
          rw [Real.mul_rpow hT.le (Real.rpow_nonneg hm_pos.le _),
            ← Real.rpow_mul hm_pos.le, hβ'_eq]
          ring_nf
        linarith [hQ_bd, h1, h2, show (2 * C₁ / Real.sqrt T) * m ^ (-1 / 4 : ℝ) +
          2 * Cg * T ^ (β' + 1 / 2) * m ^ (-1 / 4 : ℝ) =
          C_Q * m ^ (-1 / 4 : ℝ) by dsimp [C_Q]; ring]
      have hQ_sq : ⟪hessianOp PPos PNeg φ vStar u, u⟫_ℝ + lam * ‖u‖ ^ 2 ≤
          C_Q ^ 2 * m ^ (-1 / 2 : ℝ) := by
        have hnn : 0 ≤ ⟪hessianOp PPos PNeg φ vStar u, u⟫_ℝ + lam * ‖u‖ ^ 2 :=
          add_nonneg ((isPositive_hessianOp PPos PNeg φ hstat.2.1).inner_nonneg_left u)
            (mul_nonneg hlam_pos.le (sq_nonneg _))
        calc ⟪hessianOp PPos PNeg φ vStar u, u⟫_ℝ + lam * ‖u‖ ^ 2
            = (Real.sqrt (⟪hessianOp PPos PNeg φ vStar u, u⟫_ℝ + lam * ‖u‖ ^ 2)) ^ 2 :=
              (Real.sq_sqrt hnn).symm
          _ ≤ (C_Q * m ^ (-1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrtQ 2
          _ = C_Q ^ 2 * m ^ (-1 / 2 : ℝ) := by
              rw [mul_pow, ← Real.rpow_natCast (m ^ _), Nat.cast_ofNat, ← Real.rpow_mul hm_pos.le]
              norm_num
      have hterm1 : ‖gradEmpiricalArcLoss φ ω.1 ω.2 vStar‖ / lam ≤
          (C₁ / T) * m ^ (-β / 4) :=
        grad_div_lam_le_rpow hm_one hT hC₁_pos.le hgrad_lt.le (α := -β / 4) (by linarith)
      have hterm2 : lam ^ β * ‖g‖ = T ^ β * ‖g‖ * m ^ (-β / 4) := by
        dsimp [lam]; rw [Real.mul_rpow hT.le (Real.rpow_nonneg hm_pos.le _),
          ← Real.rpow_mul hm_pos.le]; ring_nf
      have hterm3 : (Real.pi / (4 * r₀ * lam)) *
          (⟪hessianOp PPos PNeg φ vStar u, u⟫_ℝ + lam * ‖u‖ ^ 2) ≤
          ((Real.pi / (4 * r₀ * T)) * C_Q ^ 2) * m ^ (-β / 4) := by
        have hpi_pos := Real.pi_pos
        have hQ_nn : 0 ≤ ⟪hessianOp PPos PNeg φ vStar u, u⟫_ℝ + lam * ‖u‖ ^ 2 :=
          add_nonneg ((isPositive_hessianOp PPos PNeg φ hstat.2.1).inner_nonneg_left u)
            (mul_nonneg hlam_pos.le (sq_nonneg _))
        have hpow_alg : (Real.pi / (4 * r₀ * lam)) * (C_Q ^ 2 * m ^ (-1 / 2 : ℝ)) =
            ((Real.pi / (4 * r₀ * T)) * C_Q ^ 2) * m ^ (-1 / 4 : ℝ) := by
          dsimp [lam]
          have hm2 : m ^ (-1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
          have hm_comb : m ^ (-1 / 2 : ℝ) / m ^ (-1 / 4 : ℝ) = m ^ (-1 / 4 : ℝ) := by
            rw [← Real.rpow_sub hm_pos]; norm_num
          calc (Real.pi / (4 * r₀ * (T * m ^ (-1 / 4 : ℝ)))) * (C_Q ^ 2 * m ^ (-1 / 2 : ℝ))
              = ((Real.pi / (4 * r₀ * T)) * C_Q ^ 2) *
                  (m ^ (-1 / 2 : ℝ) / m ^ (-1 / 4 : ℝ)) := by
                field_simp [hr₀_pos.ne', hT.ne', hm2]
            _ = ((Real.pi / (4 * r₀ * T)) * C_Q ^ 2) * m ^ (-1 / 4 : ℝ) := by rw [hm_comb]
        have hm_exp : m ^ (-1 / 4 : ℝ) ≤ m ^ (-β / 4) :=
          Real.rpow_le_rpow_of_exponent_le hm_one (by linarith [hβ1])
        calc (Real.pi / (4 * r₀ * lam)) *
              (⟪hessianOp PPos PNeg φ vStar u, u⟫_ℝ + lam * ‖u‖ ^ 2)
            ≤ (Real.pi / (4 * r₀ * lam)) * (C_Q ^ 2 * m ^ (-1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hQ_sq (by positivity)
          _ = ((Real.pi / (4 * r₀ * T)) * C_Q ^ 2) * m ^ (-1 / 4 : ℝ) := hpow_alg
          _ ≤ ((Real.pi / (4 * r₀ * T)) * C_Q ^ 2) * m ^ (-β / 4) := by gcongr
      simp only [Set.mem_ofPred_eq] at hω
      linarith [hdet, hterm1, hterm2, hterm3, show M * m ^ (-β / 4) =
        2 * ((C₁ / T) * m ^ (-β / 4) + T ^ β * ‖g‖ * m ^ (-β / 4) +
          ((Real.pi / (4 * r₀ * T)) * C_Q ^ 2) * m ^ (-β / 4)) by dsimp [M]; ring]
    exact ((measureReal_mono hsub).trans (measureReal_union_le Bad₁ GoodLocᶜ)).trans_lt
      (by linarith [hBad₁, hBadLoc, half_lt_self hε])

/-- **Corollary of Theorem 1 under Proposition 5's uniform interior margin**: under bounded
features `‖φ x‖ ≤ B`, stationary target `IsStationaryScoreTarget`, uniform interior margin
`⟪vStar, φ x⟫_ℝ ∈ [R₁, R₂] ⊆ (0, π / 2)` (Proposition 5), and range-space smoothness
`InHessianRangePow PPos PNeg φ vStar β` for any `β ∈ (0, 1]`, the empirical
RKHS arc-length estimator with `lam = T * n_{\min}^{-1 / 4}` (`T > 0`) satisfies
`‖vhat - vStar‖_H = O_p(n_{\min}^{-\beta / 4})`. -/
theorem empiricalArcEstimator_rate_of_Icc_arctan
    (PPos PNeg : Measure 𝒳) [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    {φ : 𝒳 → H} (hφPos : AEMeasurable φ PPos) (hφNeg : AEMeasurable φ PNeg)
    {B : ℝ} (hB : 0 < B) (hφ_bd : ∀ x, ‖φ x‖ ≤ B)
    {vStar : H} (hstat : IsStationaryScoreTarget PPos PNeg φ vStar)
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : R₂ < Real.pi / 2)
    (hvStar_Icc : ∀ x, ⟪vStar, φ x⟫_ℝ ∈ Set.Icc R₁ R₂)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hrange : InHessianRangePow PPos PNeg φ vStar β)
    {T : ℝ} (hT : 0 < T) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∃ N : ℕ,
      ∀ {nPos nNeg : ℕ}, N ≤ nPos → N ≤ nNeg →
        (sampleProdMeasure PPos PNeg nPos nNeg).real
          {ω : (Fin nPos → 𝒳) × (Fin nNeg → 𝒳) |
            M * (min nPos nNeg : ℝ) ^ (-β / 4) <
              ‖empiricalArcEstimator φ ω.1 ω.2
                (T * (min nPos nNeg : ℝ) ^ (-1 / 4 : ℝ)) - vStar‖} < ε := by
  let r₀ : ℝ := min R₁ (Real.pi / 2 - R₂) / (2 * B)
  have hr₀_pos : 0 < r₀ := div_pos (lt_min hR₁ (sub_pos.mpr hR₂)) (by positivity)
  have hloc_const : HasLocalInteriorRegion PPos PNeg φ vStar (fun _ ↦ r₀) := by
    refine ⟨antitone_const, fun _ ↦ hr₀_pos, ?_⟩
    have heq_one : ∀ p : ℕ × ℕ,
        ((Measure.pi fun _ : Fin p.1 ↦ PPos).prod (Measure.pi fun _ : Fin p.2 ↦ PNeg)).real
          {ω : (Fin p.1 → 𝒳) × (Fin p.2 → 𝒳) | ∀ v ∈ Metric.closedBall vStar r₀,
            (∀ i, ⟪v, φ (ω.1 i)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2)) ∧
            (∀ j, ⟪v, φ (ω.2 j)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2))} = 1 := fun p ↦ by
      have huniv : {ω : (Fin p.1 → 𝒳) × (Fin p.2 → 𝒳) | ∀ v ∈ Metric.closedBall vStar r₀,
          (∀ i, ⟪v, φ (ω.1 i)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2)) ∧
          (∀ j, ⟪v, φ (ω.2 j)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2))} = Set.univ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro v hv
        rw [Metric.mem_closedBall, dist_eq_norm] at hv
        have hstep (x : 𝒳) : ⟪v, φ x⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2) := by
          have hd : |⟪v, φ x⟫_ℝ - ⟪vStar, φ x⟫_ℝ| ≤ min R₁ (Real.pi / 2 - R₂) / 2 := by
            rw [← inner_sub_left]
            calc |⟪v - vStar, φ x⟫_ℝ| ≤ ‖v - vStar‖ * ‖φ x‖ := abs_real_inner_le_norm _ _
              _ ≤ r₀ * B := mul_le_mul hv (hφ_bd x) (norm_nonneg _) hr₀_pos.le
              _ = min R₁ (Real.pi / 2 - R₂) / 2 := by dsimp [r₀]; field_simp [hB.ne']
          have hlt : min R₁ (Real.pi / 2 - R₂) / 2 < min R₁ (Real.pi / 2 - R₂) :=
            half_lt_self (lt_min hR₁ (sub_pos.mpr hR₂))
          rw [abs_le] at hd
          have hx := hvStar_Icc x
          exact ⟨by linarith [min_le_left R₁ (Real.pi / 2 - R₂), hx.1],
            by linarith [min_le_right R₁ (Real.pi / 2 - R₂), hx.2]⟩
        exact ⟨fun i ↦ hstep (ω.1 i), fun j ↦ hstep (ω.2 j)⟩
      rw [huniv, probReal_univ]
    simp_rw [heq_one]
    exact tendsto_const_nhds
  exact empiricalArcEstimator_rate_of_hasLocalInteriorRegion PPos PNeg hφPos hφNeg hB hφ_bd
    hstat hloc_const hβ0 hβ1 hrange hT

end Theorem1Rates

end Papers.arxiv_2110_09651

