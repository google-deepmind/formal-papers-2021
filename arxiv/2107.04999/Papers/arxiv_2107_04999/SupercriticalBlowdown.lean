module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Foued Mtiri, Abdelbaki Selmi, Cherif Zaidi,
   "On the Classification of Stable Solutions of some elliptic equations in half-space",
   arXiv:2107.04999, https://arxiv.org/abs/2107.04999. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_04999.Monotonicity
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Euclidean.Volume.Polar
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.InnerHalfSpace

/-!
# Supercritical Blow-Down Liouville Theorem in the Half-Space

Formalizes the blow-down uniqueness argument in the supercritical regime $p > \frac{N+2}{N-2}$
(Eqs. (3.1)–(3.4) and Eq. (4.11)) used in Case 3 of Theorem 1.1 and
Step 2 of Theorem 1.3 from Mtiri–Selmi–Zaidi (`arXiv:2107.04999`).

## Main declarations

* `Papers.arxiv_2107_04999.eq_zero_of_supercritical_integral_estimates`: any classical solution of
  Eq. (1.2) or Eq. (1.3) with $\lambda > 0$, $p > \frac{N+2}{N-2}$, and
  $2q - p - 1 \ge 0$ satisfying the annular and power-law integral estimates vanishes identically
  on $\overline{\mathbb{R}^N_+}$.

## Source correspondence

From `main.tex`:

* Section 3 Case 3 and Section 4.2 Step 2 (Eqs. (3.1)–(3.4), Eq. (4.11)) —
  `eq_zero_of_supercritical_integral_estimates`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2107_04999

private lemma rpow_two_div_sub_one_mul {tau p : ℝ} (htau : 0 < tau) (r : ℝ) :
    (tau ^ (2 / (p - 1))) ^ r = tau ^ (2 * r / (p - 1)) := by
  rw [← Real.rpow_mul htau.le]; congr 1; ring

private lemma measurableSet_halfBall {N : ℕ} (hN : 2 ≤ N) (R : ℝ) :
    MeasurableSet (halfBall hN R) :=
  measurableSet_ball.inter (isOpen_upperHalfSpace hN).measurableSet

private lemma measurableSet_sigmaOneBall {N : ℕ} (hN : 2 ≤ N) (R : ℝ) :
    MeasurableSet (sigmaOneBall hN R) :=
  measurableSet_ball.inter
    ((isClosed_eq (EuclideanSpace.proj (lastIdx hN)).continuous
      continuous_const).measurableSet.inter (isOpen_lt continuous_const
        (EuclideanSpace.proj (firstIdx hN)).continuous).measurableSet)

private lemma measurableSet_halfAnnulus {N : ℕ} (hN : 2 ≤ N) (R : ℝ) :
    MeasurableSet (halfAnnulus hN R) :=
  (isOpen_upperHalfSpace hN).measurableSet.inter
    ((isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet)

/-! ### Supercritical Blow-Down Liouville Theorem -/

private lemma smul_halfBall {N : ℕ} (hN : 2 ≤ N) {tau R : ℝ} (htau : 0 < tau) :
    tau • halfBall hN R = halfBall hN (tau * R) := by
  ext y
  simp only [mem_smul_set, halfBall_def, mem_inter_iff, mem_ball_zero_iff, mem_upperHalfSpace_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg htau.le, PiLp.smul_apply, smul_eq_mul]
    exact ⟨mul_lt_mul_of_pos_left hx1 htau, mul_pos htau hx2⟩
  · rintro ⟨hy1, hy2⟩
    refine ⟨tau⁻¹ • y, ⟨?_, ?_⟩, smul_inv_smul₀ htau.ne' y⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htau.le), inv_mul_lt_iff₀ htau]; exact hy1
    · rw [PiLp.smul_apply, smul_eq_mul]; exact mul_pos (inv_pos.mpr htau) hy2

private lemma setIntegral_halfBall_comp_smul {N : ℕ} (hN : 2 ≤ N)
    {tau R : ℝ} (htau : 0 < tau) (g : Euc N → ℝ) :
    ∫ x in halfBall hN R, g (tau • x) =
      (tau ^ N)⁻¹ * ∫ y in halfBall hN (tau * R), g y := by
  rw [Measure.setIntegral_comp_smul_of_pos (μ := volume) g (halfBall hN R) htau,
    smul_halfBall hN htau, finrank_euclideanSpace_fin, smul_eq_mul]

private lemma smul_halfAnnulus {N : ℕ} (hN : 2 ≤ N) {tau R : ℝ} (htau : 0 < tau) :
    tau • halfAnnulus hN R = halfAnnulus hN (tau * R) := by
  ext y
  simp only [mem_smul_set, halfAnnulus_def, mem_ofPred_eq, mem_upperHalfSpace_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨hx1, hx2, hx3⟩, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg htau.le, PiLp.smul_apply, smul_eq_mul]
    exact ⟨mul_pos htau hx1, mul_lt_mul_of_pos_left hx2 htau, by
      have hmul := mul_lt_mul_of_pos_left hx3 htau; linarith⟩
  · rintro ⟨hy1, hy2, hy3⟩
    refine ⟨tau⁻¹ • y, ⟨?_, ?_, ?_⟩, smul_inv_smul₀ htau.ne' y⟩
    · rw [PiLp.smul_apply, smul_eq_mul]; exact mul_pos (inv_pos.mpr htau) hy1
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htau.le), lt_inv_mul_iff₀ htau]; exact hy2
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htau.le), inv_mul_lt_iff₀ htau]; linarith

private lemma setIntegral_sigmaOneBall_comp_smul {N : ℕ} (hN : 2 ≤ N)
    {tau R : ℝ} (htau : 0 < tau) (g : Euc N → ℝ) :
    ∫ x in sigmaOneBall hN R, g (tau • x) ∂μHE[N - 1] =
      (tau ^ (N - 1))⁻¹ * ∫ y in sigmaOneBall hN (tau * R), g y ∂μHE[N - 1] := by
  have hν : ‖inwardUnitNormal hN‖ = 1 := norm_inwardUnitNormal hN
  have hν0 : inwardUnitNormal hN ≠ 0 := norm_ne_zero_iff.mp (hν ▸ one_ne_zero)
  have hfin : Module.finrank ℝ (Euc N) = N := finrank_euclideanSpace_fin
  have hhyper_meas : MeasurableSet {x : Euc N | ⟪x, inwardUnitNormal hN⟫_ℝ = 0} :=
    (isClosed_eq (by fun_prop : Continuous fun x : Euc N ↦ ⟪x, inwardUnitNormal hN⟫_ℝ)
      continuous_const).measurableSet
  have hsub : ∀ r, sigmaOneBall hN r ⊆ {x : Euc N | ⟪x, inwardUnitNormal hN⟫_ℝ = 0} :=
    fun _ x hx ↦ by rw [mem_ofPred_eq, inner_inwardUnitNormal]; exact hx.2.1
  rw [← integral_indicator (measurableSet_sigmaOneBall hN R),
    ← integral_indicator (measurableSet_sigmaOneBall hN (tau * R))]
  have hL : ∫ x, (sigmaOneBall hN R).indicator (fun z ↦ g (tau • z)) x ∂μHE[N - 1] =
      ∫ x in {x : Euc N | ⟪x, inwardUnitNormal hN⟫_ℝ = 0},
        (sigmaOneBall hN R).indicator (fun z ↦ g (tau • z)) x ∂μHE[N - 1] := by
    rw [← setIntegral_univ, ← univ_inter {x : Euc N | ⟪x, inwardUnitNormal hN⟫_ℝ = 0},
      ← setIntegral_indicator hhyper_meas]
    congr 1; ext x; by_cases hx : x ∈ sigmaOneBall hN R
    · simp [hx, hsub R hx]
    · simp [Set.indicator_apply, hx]
  have hR : ∫ x, (sigmaOneBall hN (tau * R)).indicator g x ∂μHE[N - 1] =
      ∫ x in {x : Euc N | ⟪x, inwardUnitNormal hN⟫_ℝ = 0},
        (sigmaOneBall hN (tau * R)).indicator g x ∂μHE[N - 1] := by
    rw [← setIntegral_univ, ← univ_inter {x : Euc N | ⟪x, inwardUnitNormal hN⟫_ℝ = 0},
      ← setIntegral_indicator hhyper_meas]
    congr 1; ext x; by_cases hx : x ∈ sigmaOneBall hN (tau * R)
    · simp [hx, hsub (tau * R) hx]
    · simp [Set.indicator_apply, hx]
  rw [hL, hR]
  have hset1 := TauCeti.setIntegral_setOf_inner_eq (F := Euc N) hν 0
    ((sigmaOneBall hN R).indicator (fun z ↦ g (tau • z)))
  have hset2 := TauCeti.setIntegral_setOf_inner_eq (F := Euc N) hν 0
    ((sigmaOneBall hN (tau * R)).indicator g)
  rw [hfin] at hset1 hset2; rw [hset1, hset2]
  have hcomp : (fun y : (ℝ ∙ inwardUnitNormal hN)ᗮ ↦
      (sigmaOneBall hN R).indicator (fun z ↦ g (tau • z))
        ((0 : ℝ) • inwardUnitNormal hN + (y : Euc N))) =
      fun y : (ℝ ∙ inwardUnitNormal hN)ᗮ ↦
        (sigmaOneBall hN (tau * R)).indicator g
          ((0 : ℝ) • inwardUnitNormal hN + ((tau • y : (ℝ ∙ inwardUnitNormal hN)ᗮ) : Euc N)) := by
    ext y
    simp only [zero_smul, zero_add, Submodule.coe_smul_of_tower]
    by_cases hy : (y : Euc N) ∈ sigmaOneBall hN R
    · have hty : tau • (y : Euc N) ∈ sigmaOneBall hN (tau * R) :=
        ⟨by rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg htau.le]
            exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hy.1) htau,
          smul_mem_sigmaOne hN htau hy.2⟩
      simp [hy, hty]
    · have hty : tau • (y : Euc N) ∉ sigmaOneBall hN (tau * R) := by
        rintro ⟨hty1, hty2⟩; apply hy
        refine ⟨?_, ?_⟩
        · rw [mem_ball_zero_iff] at hty1 ⊢
          rw [norm_smul, Real.norm_of_nonneg htau.le] at hty1
          exact lt_of_mul_lt_mul_left hty1 htau.le
        · have hinv := smul_mem_sigmaOne hN (inv_pos.mpr htau) hty2
          rwa [inv_smul_smul₀ htau.ne'] at hinv
      simp [hy, hty]
  rw [hcomp]
  have : Fact (Module.finrank ℝ (Euc N) = N - 1 + 1) := by
    rw [hfin]; exact ⟨(Nat.sub_add_cancel (by omega)).symm⟩
  have huniv_smul : (tau • (univ : Set (ℝ ∙ inwardUnitNormal hN)ᗮ)) = univ := by
    ext y; exact ⟨fun _ ↦ mem_univ _, fun _ ↦ ⟨tau⁻¹ • y, mem_univ _, smul_inv_smul₀ htau.ne' y⟩⟩
  rw [← setIntegral_univ (μ := volume),
    Measure.setIntegral_comp_smul_of_pos (μ := volume)
      (fun y : (ℝ ∙ inwardUnitNormal hN)ᗮ ↦
        (sigmaOneBall hN (tau * R)).indicator g ((0 : ℝ) • inwardUnitNormal hN + (y : Euc N)))
      univ htau,
    huniv_smul, setIntegral_univ,
    Submodule.finrank_orthogonal_span_singleton (n := N - 1) hν0, smul_eq_mul]

private lemma rescaled_energy_scaling {N : ℕ} (hN : 2 ≤ N) {p q lam : ℝ} (hp : 1 < p)
    {u : Euc N → ℝ} (hu : ContDiffOn ℝ 2 u (closedUpperHalfSpace hN))
    {tau R : ℝ} (htau : 0 < tau) (hR : 0 < R) :
    (∫ x in halfBall hN R, ‖gradient (rescaledSol p u tau) x‖ ^ 2) +
      (∫ x in halfBall hN R, lam * tau ^ 2 * rescaledSol p u tau x ^ 2) +
      (∫ x in halfBall hN R, |rescaledSol p u tau x| ^ (p + 1)) +
      tau ^ (1 - 2 * ((q - 1) / (p - 1))) *
        (∫ x in sigmaOneBall hN R, |rescaledSol p u tau x| ^ (q + 1) ∂μHE[N - 1]) =
    tau ^ (2 * ((p + 1) / (p - 1)) - (N : ℝ)) *
      ((∫ y in halfBall hN (tau * R), ‖gradient u y‖ ^ 2) +
        (∫ y in halfBall hN (tau * R), lam * u y ^ 2) +
        (∫ y in halfBall hN (tau * R), |u y| ^ (p + 1)) +
        (∫ y in sigmaOneBall hN (tau * R), |u y| ^ (q + 1) ∂μHE[N - 1])) := by
  have _ := hR
  obtain ⟨uExt, huExt, huExt_eq⟩ := exists_global_contDiff_two hN hu
  have hp0 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hbulk_meas := measurableSet_halfBall hN R
  have htau_pow_pos : 0 < tau ^ (2 / (p - 1)) := Real.rpow_pos_of_pos htau _
  have hpow_bulk : tau ^ (2 * (p + 1) / (p - 1)) * (tau ^ N)⁻¹ =
      tau ^ (2 * ((p + 1) / (p - 1)) - (N : ℝ)) := by
    rw [← Real.rpow_natCast tau N, ← Real.rpow_neg htau.le, ← Real.rpow_add htau]; congr 1; ring
  have h1 : ∫ x in halfBall hN R, ‖gradient (rescaledSol p u tau) x‖ ^ 2 =
      tau ^ (2 * ((p + 1) / (p - 1)) - (N : ℝ)) *
        ∫ y in halfBall hN (tau * R), ‖gradient u y‖ ^ 2 := by
    have hpt : ∫ x in halfBall hN R, ‖gradient (rescaledSol p u tau) x‖ ^ 2 =
        ∫ x in halfBall hN R, (tau ^ (2 * (p + 1) / (p - 1)) * ‖gradient u (tau • x)‖ ^ 2) := by
      refine setIntegral_congr_fun hbulk_meas fun x hx ↦ ?_
      have hev2 : uExt =ᶠ[𝓝 (tau • x)] u := by
        filter_upwards [(isOpen_upperHalfSpace hN).mem_nhds
          (smul_mem_upperHalfSpace hN htau hx.2)] with z hz
        exact huExt_eq (upperHalfSpace_subset_closedUpperHalfSpace hN hz)
      have hg2 : gradient uExt (tau • x) = gradient u (tau • x) := by
        simp only [_root_.gradient, hev2.fderiv_eq]
      rw [gradient_rescaledSol_eq_of_eqOn hN p huExt huExt_eq htau hx.2, hg2, norm_smul,
        Real.norm_of_nonneg (mul_nonneg htau_pow_pos.le htau.le), mul_pow]
      congr 1
      rw [mul_pow, ← Real.rpow_natCast (tau ^ _) 2, ← Real.rpow_natCast tau 2,
        rpow_two_div_sub_one_mul htau, ← Real.rpow_add htau]
      congr 1; push_cast; field_simp [hp0]; ring
    rw [hpt, integral_const_mul,
      setIntegral_halfBall_comp_smul hN htau (fun y ↦ ‖gradient u y‖ ^ 2), ← mul_assoc, hpow_bulk]
  have h2 : ∫ x in halfBall hN R, lam * tau ^ 2 * rescaledSol p u tau x ^ 2 =
      tau ^ (2 * ((p + 1) / (p - 1)) - (N : ℝ)) * ∫ y in halfBall hN (tau * R), lam * u y ^ 2 := by
    have hpt : ∫ x in halfBall hN R, lam * tau ^ 2 * rescaledSol p u tau x ^ 2 =
        ∫ x in halfBall hN R, tau ^ (2 * (p + 1) / (p - 1)) * (lam * u (tau • x) ^ 2) := by
      refine setIntegral_congr_fun hbulk_meas fun x _ ↦ ?_
      simp only [rescaledSol_apply]
      have hpow : tau ^ 2 * (tau ^ (2 / (p - 1))) ^ 2 = tau ^ (2 * (p + 1) / (p - 1)) := by
        rw [← Real.rpow_natCast tau 2, ← Real.rpow_natCast (tau ^ _) 2,
          rpow_two_div_sub_one_mul htau, ← Real.rpow_add htau]
        congr 1; push_cast; field_simp [hp0]; ring
      linear_combination (lam * u (tau • x) ^ 2) * hpow
    rw [hpt, integral_const_mul,
      setIntegral_halfBall_comp_smul hN htau (fun y ↦ lam * u y ^ 2), ← mul_assoc, hpow_bulk]
  have h3 : ∫ x in halfBall hN R, |rescaledSol p u tau x| ^ (p + 1) =
      tau ^ (2 * ((p + 1) / (p - 1)) - (N : ℝ)) *
        ∫ y in halfBall hN (tau * R), |u y| ^ (p + 1) := by
    have hpt : ∫ x in halfBall hN R, |rescaledSol p u tau x| ^ (p + 1) =
        ∫ x in halfBall hN R, tau ^ (2 * (p + 1) / (p - 1)) * |u (tau • x)| ^ (p + 1) := by
      refine setIntegral_congr_fun hbulk_meas fun x _ ↦ ?_
      rw [rescaledSol_apply, abs_mul, abs_of_pos htau_pow_pos,
        Real.mul_rpow htau_pow_pos.le (abs_nonneg _), rpow_two_div_sub_one_mul htau]
    rw [hpt, integral_const_mul,
      setIntegral_halfBall_comp_smul hN htau (fun y ↦ |u y| ^ (p + 1)), ← mul_assoc, hpow_bulk]
  have h4 : tau ^ (1 - 2 * ((q - 1) / (p - 1))) *
        ∫ x in sigmaOneBall hN R, |rescaledSol p u tau x| ^ (q + 1) ∂μHE[N - 1] =
      tau ^ (2 * ((p + 1) / (p - 1)) - (N : ℝ)) *
        ∫ y in sigmaOneBall hN (tau * R), |u y| ^ (q + 1) ∂μHE[N - 1] := by
    have hpt : ∫ x in sigmaOneBall hN R, |rescaledSol p u tau x| ^ (q + 1) ∂μHE[N - 1] =
        ∫ x in sigmaOneBall hN R,
          tau ^ (2 * (q + 1) / (p - 1)) * |u (tau • x)| ^ (q + 1) ∂μHE[N - 1] := by
      refine setIntegral_congr_fun (measurableSet_sigmaOneBall hN R) fun x _ ↦ ?_
      rw [rescaledSol_apply, abs_mul, abs_of_pos htau_pow_pos,
        Real.mul_rpow htau_pow_pos.le (abs_nonneg _), rpow_two_div_sub_one_mul htau]
    rw [hpt, integral_const_mul,
      setIntegral_sigmaOneBall_comp_smul hN htau (fun y ↦ |u y| ^ (q + 1))]
    have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    have hpow : tau ^ (1 - 2 * ((q - 1) / (p - 1))) *
        (tau ^ (2 * (q + 1) / (p - 1)) * (tau ^ (N - 1))⁻¹) =
        tau ^ (2 * ((p + 1) / (p - 1)) - (N : ℝ)) := by
      rw [← Real.rpow_natCast tau (N - 1), hN1, ← Real.rpow_neg htau.le,
        ← Real.rpow_add htau, ← Real.rpow_add htau]
      congr 1; field_simp [hp0]; ring
    linear_combination (∫ y in sigmaOneBall hN (tau * R), |u y| ^ (q + 1) ∂μHE[N - 1]) * hpow
  rw [h1, h2, h3, h4]; ring

private lemma spherical_average_le_halfBall_two {N : ℕ} (hN : 2 ≤ N) {p : ℝ} (hp : 1 < p)
    {u : Euc N → ℝ} (hu : ContDiffOn ℝ 2 u (closedUpperHalfSpace hN))
    {tau : ℝ} (htau : 0 < tau)
    (hcont_sph : ContinuousOn
      (fun t ↦ ∫ x in halfSphere hN 1, |rescaledSol p u t x| ^ 2 ∂μHE[N - 1]) (Ioi 0)) :
    tau⁻¹ * (∫ t in tau..(2 * tau),
      ∫ x in halfSphere hN 1, |rescaledSol p u t x| ^ 2 ∂μHE[N - 1]) ≤
      (2 : ℝ) ^ (4 / (p - 1)) * ∫ y in halfBall hN 2, rescaledSol p u tau y ^ 2 := by
  obtain ⟨uExt, huExt, huExt_eq⟩ := exists_global_contDiff_two hN hu
  have hfin : Module.finrank ℝ (Euc N) = N := finrank_euclideanSpace_fin
  rw [intervalIntegral.integral_of_le (by linarith)]
  have hsmul_Ioc : tau • Ioc (1 : ℝ) 2 = Ioc tau (2 * tau) := by
    ext t; simp only [mem_smul_set, mem_Ioc, smul_eq_mul]
    refine ⟨fun ⟨r, ⟨hr1, hr2⟩, h⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨ht1, ht2⟩ ↦ ?_⟩
    exact ⟨tau⁻¹ * t, ⟨by rw [lt_inv_mul_iff₀ htau]; linarith,
      by rw [inv_mul_le_iff₀ htau]; linarith⟩, mul_inv_cancel_left₀ htau.ne' t⟩
  have hchg : tau⁻¹ * ∫ t in Ioc tau (2 * tau),
      ∫ x in halfSphere hN 1, |rescaledSol p u t x| ^ 2 ∂μHE[N - 1] =
      ∫ r in Ioc (1 : ℝ) 2,
        ∫ x in halfSphere hN 1, |rescaledSol p u (tau * r) x| ^ 2 ∂μHE[N - 1] := by
    have hcomp := Measure.setIntegral_comp_smul_of_pos (μ := volume)
      (fun t ↦ ∫ x in halfSphere hN 1, |rescaledSol p u t x| ^ 2 ∂μHE[N - 1])
      (Ioc (1 : ℝ) 2) htau
    rw [hsmul_Ioc, Module.finrank_self, pow_one, smul_eq_mul] at hcomp
    simpa only [smul_eq_mul] using hcomp.symm
  rw [hchg, integral_Ioc_eq_integral_Ioo]
  have hpt_r : ∀ r ∈ Ioo (1 : ℝ) 2,
      (∫ x in halfSphere hN 1, |rescaledSol p u (tau * r) x| ^ 2 ∂μHE[N - 1]) ≤
        (2 : ℝ) ^ (4 / (p - 1)) *
          ∫ y in halfSphere hN r, |rescaledSol p u tau y| ^ 2 ∂μHE[N - 1] := by
    intro r hr
    have hr0 : 0 < r := zero_lt_one.trans hr.1
    have hscale_r : ∫ x in halfSphere hN 1, |rescaledSol p u (tau * r) x| ^ 2 ∂μHE[N - 1] =
        r ^ (4 / (p - 1)) *
          ∫ x in halfSphere hN 1, |rescaledSol p u tau (r • x)| ^ 2 ∂μHE[N - 1] := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_halfSphere hN 1) fun x _ ↦ ?_
      simp only [rescaledSol_apply, mul_smul, Real.mul_rpow htau.le hr0.le, abs_mul, mul_pow]
      rw [abs_of_pos (Real.rpow_pos_of_pos hr0 _), ← Real.rpow_natCast (r ^ _) 2,
        rpow_two_div_sub_one_mul hr0]
      have hexp : (2 : ℝ) * ((2 : ℕ) : ℝ) / (p - 1) = 4 / (p - 1) := by push_cast; ring
      rw [hexp]; ring
    have hsph_r : ∫ y in halfSphere hN r, |rescaledSol p u tau y| ^ 2 ∂μHE[N - 1] =
        r ^ (N - 1) *
          ∫ x in halfSphere hN 1, |rescaledSol p u tau (r • x)| ^ 2 ∂μHE[N - 1] := by
      have h1 := TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one
        (E := Euc N) (N - 1) (0 : Euc N) hr0
        ((upperHalfSpace hN).indicator (fun y ↦ |rescaledSol p u tau y| ^ 2))
      simp only [zero_add, smul_eq_mul] at h1
      have hL : ∫ y in Metric.sphere (0 : Euc N) r,
          (upperHalfSpace hN).indicator (fun y ↦ |rescaledSol p u tau y| ^ 2) y ∂μHE[N - 1] =
          ∫ y in halfSphere hN r, |rescaledSol p u tau y| ^ 2 ∂μHE[N - 1] := by
        rw [halfSphere_def]
        exact setIntegral_indicator (isOpen_upperHalfSpace hN).measurableSet
      have hR : ∫ x in Metric.sphere (0 : Euc N) 1,
          (upperHalfSpace hN).indicator (fun y ↦ |rescaledSol p u tau y| ^ 2) (r • x) ∂μHE[N - 1] =
          ∫ x in halfSphere hN 1, |rescaledSol p u tau (r • x)| ^ 2 ∂μHE[N - 1] := by
        rw [halfSphere_def, ← setIntegral_indicator (isOpen_upperHalfSpace hN).measurableSet]
        refine setIntegral_congr_fun isClosed_sphere.measurableSet fun x _ ↦ ?_
        by_cases hx : x ∈ upperHalfSpace hN
        · simp [hx, smul_mem_upperHalfSpace hN hr0 hx]
        · have hrx : r • x ∉ upperHalfSpace hN := fun hrx ↦ by
            have hinv := smul_mem_upperHalfSpace hN (inv_pos.mpr hr0) hrx
            rw [inv_smul_smul₀ hr0.ne'] at hinv; exact hx hinv
          simp [hx, hrx]
      rw [← hL, ← hR]; exact h1
    rw [hscale_r, hsph_r]
    have hr_pow1 : r ^ (4 / (p - 1)) ≤ (2 : ℝ) ^ (4 / (p - 1)) :=
      Real.rpow_le_rpow hr0.le hr.2.le (by positivity)
    have hr_pow2 : 1 ≤ r ^ (N - 1) := one_le_pow₀ hr.1.le
    have hint_nonneg : 0 ≤ ∫ x in halfSphere hN 1,
        |rescaledSol p u tau (r • x)| ^ 2 ∂μHE[N - 1] :=
      setIntegral_nonneg (measurableSet_halfSphere hN 1) fun _ _ ↦ sq_nonneg _
    have hmul1 : r ^ (4 / (p - 1)) * 1 ≤ (2 : ℝ) ^ (4 / (p - 1)) * r ^ (N - 1) :=
      mul_le_mul hr_pow1 hr_pow2 zero_le_one (Real.rpow_nonneg zero_le_two _)
    calc r ^ (4 / (p - 1)) *
          ∫ x in halfSphere hN 1, |rescaledSol p u tau (r • x)| ^ 2 ∂μHE[N - 1]
        = (r ^ (4 / (p - 1)) * 1) *
            ∫ x in halfSphere hN 1, |rescaledSol p u tau (r • x)| ^ 2 ∂μHE[N - 1] := by ring
      _ ≤ ((2 : ℝ) ^ (4 / (p - 1)) * r ^ (N - 1)) *
            ∫ x in halfSphere hN 1, |rescaledSol p u tau (r • x)| ^ 2 ∂μHE[N - 1] :=
          mul_le_mul_of_nonneg_right hmul1 hint_nonneg
      _ = (2 : ℝ) ^ (4 / (p - 1)) *
            (r ^ (N - 1) *
              ∫ x in halfSphere hN 1, |rescaledSol p u tau (r • x)| ^ 2 ∂μHE[N - 1]) := by ring
  let f_ball : Euc N → ℝ := (halfBall hN 2).indicator (fun y ↦ rescaledSol p u tau y ^ 2)
  have hf_ball_int : Integrable f_ball :=
    (integrableOn_rescaledSol_sq hN p 2 huExt huExt_eq htau).integrable_indicator
      (measurableSet_halfBall hN 2)
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hpolar := TauCeti.setIntegral_ball_eq_integral_Ioo_setIntegral_sphere
    (E := Euc N) (0 : Euc N) (2 : ℝ) hf_ball_int.integrableOn
  rw [hfin] at hpolar
  have hball_eq : ∫ y in Metric.ball (0 : Euc N) 2, f_ball y =
      ∫ y in halfBall hN 2, rescaledSol p u tau y ^ 2 := by
    rw [setIntegral_indicator (measurableSet_halfBall hN 2),
      inter_eq_right.mpr fun _ hy ↦ by rw [halfBall_def] at hy; exact hy.1]
  have hslice_eq : ∀ r ∈ Ioo (0 : ℝ) 2,
      (∫ y in Metric.sphere (0 : Euc N) r, f_ball y ∂μHE[N - 1]) =
        ∫ y in halfSphere hN r, |rescaledSol p u tau y| ^ 2 ∂μHE[N - 1] := by
    intro r hr
    rw [halfSphere_def, ← setIntegral_indicator (isOpen_upperHalfSpace hN).measurableSet]
    refine setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ ?_
    have hy_ball : y ∈ Metric.ball (0 : Euc N) 2 := by
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hy]; exact hr.2
    by_cases hyH : y ∈ upperHalfSpace hN
    · simp only [f_ball, halfBall_def, mem_inter_iff, hy_ball, hyH, and_self,
        indicator_of_mem, rescaledSol_apply, sq_abs]
    · simp [f_ball, halfBall_def, hy_ball, hyH]
  have hint_Ioi := TauCeti.integrableOn_Ioi_setIntegral_sphere (E := Euc N) (0 : Euc N) hf_ball_int
  rw [hfin] at hint_Ioi
  have hint_Ioo12 : IntegrableOn
      (fun r ↦ ∫ x in halfSphere hN 1, |rescaledSol p u (tau * r) x| ^ 2 ∂μHE[N - 1])
      (Ioo 1 2) := by
    have hcont_r : ContinuousOn
        (fun r ↦ ∫ x in halfSphere hN 1, |rescaledSol p u (tau * r) x| ^ 2 ∂μHE[N - 1])
        (uIcc 1 2) := by
      refine hcont_sph.comp (continuous_const.mul continuous_id).continuousOn fun r hr ↦ ?_
      rw [uIcc_of_le one_le_two] at hr; exact mul_pos htau (lt_of_lt_of_le zero_lt_one hr.1)
    exact (hcont_r.intervalIntegrable.1).mono_set Ioo_subset_Ioc_self
  have hint_rhs12 : IntegrableOn
      (fun r ↦ (2 : ℝ) ^ (4 / (p - 1)) *
        ∫ y in halfSphere hN r, |rescaledSol p u tau y| ^ 2 ∂μHE[N - 1])
      (Ioo 1 2) :=
    IntegrableOn.congr_fun
      ((hint_Ioi.mono_set (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one))).const_mul
        ((2 : ℝ) ^ (4 / (p - 1))))
      (fun r hr ↦ by rw [hslice_eq r ⟨zero_lt_one.trans hr.1, hr.2⟩])
      measurableSet_Ioo
  have hcongr_02 : ∫ r in Ioo (0 : ℝ) 2,
      ∫ y in halfSphere hN r, |rescaledSol p u tau y| ^ 2 ∂μHE[N - 1] =
      ∫ r in Ioo (0 : ℝ) 2, ∫ y in Metric.sphere (0 : Euc N) r, f_ball y ∂μHE[N - 1] :=
    setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ (hslice_eq r hr).symm
  have hcongr_12 : ∫ r in Ioo (1 : ℝ) 2,
      ∫ y in halfSphere hN r, |rescaledSol p u tau y| ^ 2 ∂μHE[N - 1] =
      ∫ r in Ioo (1 : ℝ) 2, ∫ y in Metric.sphere (0 : Euc N) r, f_ball y ∂μHE[N - 1] :=
    setIntegral_congr_fun measurableSet_Ioo fun r hr ↦
      (hslice_eq r ⟨zero_lt_one.trans hr.1, hr.2⟩).symm
  calc ∫ r in Ioo (1 : ℝ) 2,
        ∫ x in halfSphere hN 1, |rescaledSol p u (tau * r) x| ^ 2 ∂μHE[N - 1]
      ≤ ∫ r in Ioo (1 : ℝ) 2, (2 : ℝ) ^ (4 / (p - 1)) *
          ∫ y in halfSphere hN r, |rescaledSol p u tau y| ^ 2 ∂μHE[N - 1] :=
        setIntegral_mono_on hint_Ioo12 hint_rhs12 measurableSet_Ioo hpt_r
    _ = (2 : ℝ) ^ (4 / (p - 1)) *
          ∫ r in Ioo (1 : ℝ) 2, ∫ y in halfSphere hN r, |rescaledSol p u tau y| ^ 2 ∂μHE[N - 1] :=
        integral_const_mul _ _
    _ ≤ (2 : ℝ) ^ (4 / (p - 1)) *
          ∫ r in Ioo (0 : ℝ) 2,
            ∫ y in halfSphere hN r, |rescaledSol p u tau y| ^ 2 ∂μHE[N - 1] := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _)
        rw [hcongr_02, hcongr_12]
        exact setIntegral_mono_set (hint_Ioi.mono_set Ioo_subset_Ioi_self)
          (Eventually.of_forall fun r ↦ setIntegral_nonneg isClosed_sphere.measurableSet
            fun _ _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
          (Eventually.of_forall (Ioo_subset_Ioo_left zero_le_one))
    _ = (2 : ℝ) ^ (4 / (p - 1)) * ∫ y in halfBall hN 2, rescaledSol p u tau y ^ 2 := by
        rw [hcongr_02, ← hpolar, hball_eq]

private lemma norm_bulkMonotonicityEnergy_le {N : ℕ} (hN : 2 ≤ N) {p q lam : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hlam : 0 < lam)
    {u uExt : Euc N → ℝ} (huExt : ContDiff ℝ 2 uExt)
    (huExt_eq : Set.EqOn uExt u (closedUpperHalfSpace hN))
    {tau : ℝ} (htau : 0 < tau) :
    ‖bulkMonotonicityEnergy hN p q lam u tau‖ ≤
      (∫ x in halfBall hN 1, ‖gradient (rescaledSol p u tau) x‖ ^ 2) +
        (∫ x in halfBall hN 1, lam * tau ^ 2 * rescaledSol p u tau x ^ 2) +
        (∫ x in halfBall hN 1, |rescaledSol p u tau x| ^ (p + 1)) +
        tau ^ (1 - 2 * ((q - 1) / (p - 1))) *
          (∫ x in sigmaOneBall hN 1, |rescaledSol p u tau x| ^ (q + 1) ∂μHE[N - 1]) := by
  have hbulk_meas := measurableSet_halfBall hN 1
  have hgrad_cont := continuous_gradient_of_contDiff_two huExt
  have hint_a : IntegrableOn (fun x : Euc N ↦ ‖gradient (rescaledSol p u tau) x‖ ^ 2)
      (halfBall hN 1) := by
    have h1 : Continuous fun x : Euc N ↦ gradient uExt (tau • x) :=
      hgrad_cont.comp (continuous_const_smul tau)
    have h2 : Continuous fun x : Euc N ↦
        ‖(tau ^ (2 / (p - 1)) * tau) • gradient uExt (tau • x)‖ ^ 2 := by fun_prop
    exact (integrableOn_halfBall_of_continuous hN 1 h2).congr_fun
      (fun x hx ↦ by
        dsimp only
        rw [gradient_rescaledSol_eq_of_eqOn hN p huExt huExt_eq htau hx.2])
      hbulk_meas
  have hint_b : IntegrableOn (fun x : Euc N ↦ lam * tau ^ 2 * rescaledSol p u tau x ^ 2)
      (halfBall hN 1) :=
    (integrableOn_rescaledSol_sq hN p 1 huExt huExt_eq htau).const_mul _
  have hint_c : IntegrableOn (fun x : Euc N ↦ |rescaledSol p u tau x| ^ (p + 1))
      (halfBall hN 1) := by
    have h1 : Continuous fun x : Euc N ↦ uExt (tau • x) :=
      huExt.continuous.comp (continuous_const_smul tau)
    have hbase : Continuous fun x : Euc N ↦ |tau ^ (2 / (p - 1)) * uExt (tau • x)| := by fun_prop
    have h3 : Continuous fun x : Euc N ↦ |tau ^ (2 / (p - 1)) * uExt (tau • x)| ^ (p + 1) :=
      hbase.rpow_const fun _ ↦ Or.inr (by linarith)
    exact (integrableOn_halfBall_of_continuous hN 1 h3).congr_fun
      (fun x hx ↦ by
        dsimp only
        simp only [rescaledSol_apply, huExt_eq (upperHalfSpace_subset_closedUpperHalfSpace hN
          (smul_mem_upperHalfSpace hN htau hx.2))])
      hbulk_meas
  have hI1_le : ‖∫ x in halfBall hN 1,
      (1 / 2 * ‖gradient (rescaledSol p u tau) x‖ ^ 2 +
        lam * tau ^ 2 / 2 * |rescaledSol p u tau x| ^ 2 -
        1 / (p + 1) * |rescaledSol p u tau x| ^ (p + 1))‖ ≤
      (∫ x in halfBall hN 1, ‖gradient (rescaledSol p u tau) x‖ ^ 2) +
        (∫ x in halfBall hN 1, lam * tau ^ 2 * rescaledSol p u tau x ^ 2) +
        (∫ x in halfBall hN 1, |rescaledSol p u tau x| ^ (p + 1)) := by
    refine (norm_integral_le_of_norm_le ((hint_a.add hint_b).add hint_c) ?_).trans ?_
    · filter_upwards [ae_restrict_mem hbulk_meas] with x _
      have ha : 0 ≤ ‖gradient (rescaledSol p u tau) x‖ ^ 2 := sq_nonneg _
      have hb : 0 ≤ lam * tau ^ 2 * rescaledSol p u tau x ^ 2 := by positivity
      have hc : 0 ≤ |rescaledSol p u tau x| ^ (p + 1) := Real.rpow_nonneg (abs_nonneg _) _
      calc ‖1 / 2 * ‖gradient (rescaledSol p u tau) x‖ ^ 2 +
            lam * tau ^ 2 / 2 * |rescaledSol p u tau x| ^ 2 -
            1 / (p + 1) * |rescaledSol p u tau x| ^ (p + 1)‖
          ≤ ‖1 / 2 * ‖gradient (rescaledSol p u tau) x‖ ^ 2‖ +
            ‖lam * tau ^ 2 / 2 * |rescaledSol p u tau x| ^ 2‖ +
            ‖1 / (p + 1) * |rescaledSol p u tau x| ^ (p + 1)‖ :=
            (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        _ = 1 / 2 * ‖gradient (rescaledSol p u tau) x‖ ^ 2 +
            1 / 2 * (lam * tau ^ 2 * rescaledSol p u tau x ^ 2) +
            1 / (p + 1) * |rescaledSol p u tau x| ^ (p + 1) := by
            rw [sq_abs, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
              Real.norm_of_nonneg (by positivity)]; ring
        _ ≤ 1 * ‖gradient (rescaledSol p u tau) x‖ ^ 2 +
            1 * (lam * tau ^ 2 * rescaledSol p u tau x ^ 2) +
            1 * |rescaledSol p u tau x| ^ (p + 1) := by
            gcongr; · norm_num
            · norm_num
            · rw [div_le_one (by linarith)]; linarith
        _ = ((fun x ↦ ‖gradient (rescaledSol p u tau) x‖ ^ 2) +
              (fun x ↦ lam * tau ^ 2 * rescaledSol p u tau x ^ 2) +
              (fun x ↦ |rescaledSol p u tau x| ^ (p + 1))) x := by
            simp only [Pi.add_apply]; ring
    · change ∫ x in halfBall hN 1,
          ((fun x ↦ ‖gradient (rescaledSol p u tau) x‖ ^ 2) +
            (fun x ↦ lam * tau ^ 2 * rescaledSol p u tau x ^ 2)) x +
            |rescaledSol p u tau x| ^ (p + 1) ≤ _
      rw [integral_add (hint_a.add hint_b) hint_c]
      change (∫ x in halfBall hN 1,
          (‖gradient (rescaledSol p u tau) x‖ ^ 2 +
            lam * tau ^ 2 * rescaledSol p u tau x ^ 2)) + _ ≤ _
      rw [integral_add hint_a hint_b]
  have hI2_le : ‖tau ^ (1 - 2 * ((q - 1) / (p - 1))) / (q + 1) *
      ∫ x in sigmaOneBall hN 1, |rescaledSol p u tau x| ^ (q + 1) ∂μHE[N - 1]‖ ≤
      tau ^ (1 - 2 * ((q - 1) / (p - 1))) *
        ∫ x in sigmaOneBall hN 1, |rescaledSol p u tau x| ^ (q + 1) ∂μHE[N - 1] := by
    have hint_pos :
        0 ≤ ∫ x in sigmaOneBall hN 1, |rescaledSol p u tau x| ^ (q + 1) ∂μHE[N - 1] :=
      setIntegral_nonneg (measurableSet_sigmaOneBall hN 1)
        fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hc_pos : 0 ≤ tau ^ (1 - 2 * ((q - 1) / (p - 1))) := Real.rpow_nonneg htau.le _
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg hc_pos (by linarith)) hint_pos),
      div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hc_pos hint_pos]
  exact (norm_sub_le _ _).trans (add_le_add hI1_le hI2_le)

/-- Blow-down Liouville theorem in the supercritical regime $p > \frac{N+2}{N-2}$: any solution
satisfying the annular and power-law integral estimates with $\lambda > 0$ and
$2q - p - 1 \ge 0$ vanishes identically on $\overline{\mathbb{R}^N_+}$. -/
theorem eq_zero_of_supercritical_integral_estimates {N : ℕ} (hN : 3 ≤ N) {p q lam : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsHalfSpaceMixedSol (by omega : 2 ≤ N) p q lam u)
    (hp : 1 < p) (hq : 1 < q) (hlam : 0 < lam)
    (hpsup : (N + 2 : ℝ) / (N - 2) < p) (hpq : 0 ≤ 2 * q - p - 1)
    {C₀ C R_min : ℝ} (hC₀ : 0 ≤ C₀) (hC : 0 < C) (hR_min : 0 < R_min)
    (hest1 : ∀ R, R_min ≤ R →
      (∫ x in halfBall (by omega : 2 ≤ N) R, ‖gradient u x‖ ^ 2) +
        (∫ x in halfBall (by omega : 2 ≤ N) R, lam * u x ^ 2) +
        (∫ x in halfBall (by omega : 2 ≤ N) R, |u x| ^ (p + 1)) +
        (∫ x in sigmaOneBall (by omega : 2 ≤ N) R, |u x| ^ (q + 1) ∂μHE[N - 1]) ≤
        C₀ + C * R ^ (-2 : ℝ) * ∫ x in halfAnnulus (by omega : 2 ≤ N) R, u x ^ 2)
    (hest2 : ∀ R, R_min ≤ R →
      (∫ x in halfBall (by omega : 2 ≤ N) R, ‖gradient u x‖ ^ 2) +
        (∫ x in halfBall (by omega : 2 ≤ N) R, lam * u x ^ 2) +
        (∫ x in halfBall (by omega : 2 ≤ N) R, |u x| ^ (p + 1)) +
        (∫ x in sigmaOneBall (by omega : 2 ≤ N) R, |u x| ^ (q + 1) ∂μHE[N - 1]) ≤
        C₀ + C * R ^ ((N : ℝ) - 2 * ((p + 1) / (p - 1)))) :
    ∀ x ∈ closedUpperHalfSpace (by omega : 2 ≤ N), u x = 0 := by
  have hN2 : 2 ≤ N := by omega
  obtain ⟨uExt, huExt, huExt_eq⟩ := exists_global_contDiff_two hN2 hu.contDiffOn
  have hp0 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hfin : Module.finrank ℝ (Euc N) = N := finrank_euclideanSpace_fin
  let α : ℝ := 2 * ((p + 1) / (p - 1)) - (N : ℝ)
  have hα_neg : α < 0 := by
    have hNsub : (0 : ℝ) < (N : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    rw [div_lt_iff₀ hNsub] at hpsup; dsimp [α]
    rw [sub_lt_zero, mul_div_assoc', div_lt_iff₀ (by linarith : 0 < p - 1)]; nlinarith
  -- Step A: `∫_{B_2^+} (u^tau)^2 → 0` as `tau → atTop`
  have hL2_B2_tendsto :
      Tendsto (fun tau : ℝ ↦ ∫ x in halfBall hN2 2, rescaledSol p u tau x ^ 2) atTop (𝓝 0) := by
    have hbound : ∀ᶠ tau in atTop,
        ‖∫ x in halfBall hN2 2, rescaledSol p u tau x ^ 2‖ ≤
          (C₀ + C * (2 : ℝ) ^ (-α)) / (lam * tau ^ 2) := by
      filter_upwards [eventually_ge_atTop (R_min + 1)] with tau htau_ge
      have htau : 0 < tau := by linarith [hR_min]
      have h2R : R_min ≤ tau * 2 := by linarith [hR_min]
      rw [Real.norm_of_nonneg
          (setIntegral_nonneg (measurableSet_halfBall hN2 2) fun _ _ ↦ sq_nonneg _),
        le_div_iff₀ (mul_pos hlam (sq_pos_of_pos htau)), mul_comm _ (lam * tau ^ 2),
        ← integral_const_mul]
      have h1_nonneg : 0 ≤ ∫ x in halfBall hN2 2, ‖gradient (rescaledSol p u tau) x‖ ^ 2 :=
        setIntegral_nonneg (measurableSet_halfBall hN2 2) fun _ _ ↦ sq_nonneg _
      have h3_nonneg : 0 ≤ ∫ x in halfBall hN2 2, |rescaledSol p u tau x| ^ (p + 1) :=
        setIntegral_nonneg (measurableSet_halfBall hN2 2)
          fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have h4_nonneg : 0 ≤ tau ^ (1 - 2 * ((q - 1) / (p - 1))) *
          ∫ x in sigmaOneBall hN2 2, |rescaledSol p u tau x| ^ (q + 1) ∂μHE[N - 1] :=
        mul_nonneg (Real.rpow_nonneg htau.le _)
          (setIntegral_nonneg (measurableSet_sigmaOneBall hN2 2)
            fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      have hle_sum : ∫ x in halfBall hN2 2, lam * tau ^ 2 * rescaledSol p u tau x ^ 2 ≤
          (∫ x in halfBall hN2 2, ‖gradient (rescaledSol p u tau) x‖ ^ 2) +
            (∫ x in halfBall hN2 2, lam * tau ^ 2 * rescaledSol p u tau x ^ 2) +
            (∫ x in halfBall hN2 2, |rescaledSol p u tau x| ^ (p + 1)) +
            tau ^ (1 - 2 * ((q - 1) / (p - 1))) *
              (∫ x in sigmaOneBall hN2 2, |rescaledSol p u tau x| ^ (q + 1) ∂μHE[N - 1]) := by
        linarith
      refine hle_sum.trans ?_
      rw [rescaled_energy_scaling hN2 hp hu.contDiffOn htau two_pos]
      refine (mul_le_mul_of_nonneg_left (hest2 (tau * 2) h2R) (Real.rpow_nonneg htau.le _)).trans ?_
      rw [show (N : ℝ) - 2 * ((p + 1) / (p - 1)) = -α by dsimp [α]; ring]
      change tau ^ α * (C₀ + C * (tau * 2) ^ (-α)) ≤ C₀ + C * (2 : ℝ) ^ (-α)
      have hterm : tau ^ α * C * (tau ^ (-α) * (2 : ℝ) ^ (-α)) = C * (2 : ℝ) ^ (-α) := by
        calc tau ^ α * C * (tau ^ (-α) * (2 : ℝ) ^ (-α))
            = C * ((tau ^ α * tau ^ (-α)) * (2 : ℝ) ^ (-α)) := by ring
          _ = C * ((2 : ℝ) ^ (-α)) := by
              rw [← Real.rpow_add htau, add_neg_cancel, Real.rpow_zero, one_mul]
      have hC₀_le : C₀ * tau ^ α ≤ C₀ := by
        simpa using mul_le_mul_of_nonneg_left
          (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hR_min]) hα_neg.le) hC₀
      rw [mul_add, ← mul_assoc, Real.mul_rpow htau.le zero_le_two, hterm]
      linarith
    have hnum : Tendsto (fun _ : ℝ ↦ C₀ + C * (2 : ℝ) ^ (-α)) atTop
        (𝓝 (C₀ + C * (2 : ℝ) ^ (-α))) := tendsto_const_nhds
    have hden : Tendsto (fun tau : ℝ ↦ lam * tau ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop hlam (tendsto_pow_atTop (by decide : 2 ≠ 0))
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound (hnum.div_atTop hden))
  -- Step B: `bulkMonotonicityEnergy hN2 p q lam u tau → 0` as `tau → atTop`
  have hE2_tendsto : Tendsto (bulkMonotonicityEnergy hN2 p q lam u) atTop (𝓝 0) := by
    have hbound : ∀ᶠ tau in atTop,
        ‖bulkMonotonicityEnergy hN2 p q lam u tau‖ ≤
          C₀ * tau ^ α + C * ∫ x in halfBall hN2 2, rescaledSol p u tau x ^ 2 := by
      filter_upwards [eventually_ge_atTop (max 1 R_min)] with tau htau_ge
      have htau : 0 < tau := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans htau_ge)
      have hR : R_min ≤ tau * 1 := by rw [mul_one]; exact (le_max_right _ _).trans htau_ge
      refine (norm_bulkMonotonicityEnergy_le hN2 hp hq hlam huExt huExt_eq htau).trans ?_
      rw [rescaled_energy_scaling hN2 hp hu.contDiffOn htau one_pos]
      refine (mul_le_mul_of_nonneg_left (hest1 (tau * 1) hR) (Real.rpow_nonneg htau.le _)).trans ?_
      rw [mul_one, Real.rpow_neg htau.le, Real.rpow_two, mul_add]
      have hscale_ann : tau ^ α * (C * (tau ^ 2)⁻¹ * ∫ y in halfAnnulus hN2 tau, u y ^ 2) =
          C * ∫ x in halfAnnulus hN2 1, rescaledSol p u tau x ^ 2 := by
        have hpt : ∫ x in halfAnnulus hN2 1, rescaledSol p u tau x ^ 2 =
            ∫ x in halfAnnulus hN2 1, tau ^ (4 / (p - 1)) * u (tau • x) ^ 2 := by
          refine setIntegral_congr_fun (measurableSet_halfAnnulus hN2 1) fun x _ ↦ ?_
          rw [rescaledSol_apply, mul_pow, ← Real.rpow_natCast (tau ^ _) 2,
            rpow_two_div_sub_one_mul htau]
          congr 2; push_cast; ring
        rw [hpt, integral_const_mul,
          Measure.setIntegral_comp_smul_of_pos (μ := volume)
            (fun y ↦ u y ^ 2) (halfAnnulus hN2 1) htau,
          smul_halfAnnulus hN2 htau, mul_one, hfin, smul_eq_mul]
        have hpow : tau ^ α * (C * (tau ^ 2)⁻¹) = C * (tau ^ (4 / (p - 1)) * (tau ^ N)⁻¹) := by
          rw [← Real.rpow_natCast tau 2, ← Real.rpow_neg htau.le,
            ← Real.rpow_natCast tau N, ← Real.rpow_neg htau.le, Nat.cast_ofNat]
          have h1 : tau ^ α * (C * tau ^ (-(2 : ℝ))) = C * (tau ^ α * tau ^ (-(2 : ℝ))) := by ring
          rw [h1, ← Real.rpow_add htau, ← Real.rpow_add htau]
          congr 2; dsimp [α]; field_simp [hp0]; ring
        linear_combination (∫ y in halfAnnulus hN2 tau, u y ^ 2) * hpow
      rw [hscale_ann]
      have hann_le_B2 : ∫ x in halfAnnulus hN2 1, rescaledSol p u tau x ^ 2 ≤
          ∫ x in halfBall hN2 2, rescaledSol p u tau x ^ 2 :=
        setIntegral_mono_set (integrableOn_rescaledSol_sq hN2 p 2 huExt huExt_eq htau)
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall fun x hx ↦
            ⟨by rw [mem_ball_zero_iff]; linarith [hx.2.2], hx.1⟩)
      nlinarith [hC.le, hC₀]
    have hlim_rhs : Tendsto (fun tau : ℝ ↦
        C₀ * tau ^ α + C * ∫ x in halfBall hN2 2, rescaledSol p u tau x ^ 2) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (neg_pos.mpr hα_neg)).const_mul C₀).add
        (hL2_B2_tendsto.const_mul C)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim_rhs)
  -- Step C: Spherical average bound gives `E(u, tau) ≤ 0` for all `tau > 0`
  have hE_nonpos : ∀ tau : ℝ, 0 < tau → monotonicityEnergy hN2 p q lam u tau ≤ 0 := by
    intro tau₀ htau₀
    by_contra hpos; push Not at hpos
    have hmono := monotoneOn_monotonicityEnergy hN2 hp hq hlam hpq hu
    have hcont_E : ContinuousOn (monotonicityEnergy hN2 p q lam u) (Ioi 0) :=
      fun t ht ↦ (hasDerivAt_monotonicityEnergy hN2 hp hq hu ht).differentiableAt
        |>.continuousAt.continuousWithinAt
    have hcont_sph : ContinuousOn
        (fun t ↦ ∫ x in halfSphere hN2 1, |rescaledSol p u t x| ^ 2 ∂μHE[N - 1]) (Ioi 0) :=
      fun t ht ↦ (differentiableAt_halfSphere_sq hN2 hu.contDiffOn ht).continuousAt
        |>.continuousWithinAt
    have hcont_E2 : ContinuousOn (bulkMonotonicityEnergy hN2 p q lam u) (Ioi 0) := by
      have heq : bulkMonotonicityEnergy hN2 p q lam u =
          fun t ↦ monotonicityEnergy hN2 p q lam u t -
            1 / (p - 1) * ∫ x in halfSphere hN2 1, |rescaledSol p u t x| ^ 2 ∂μHE[N - 1] := by
        ext t; simp [monotonicityEnergy_def]
      rw [heq]; exact hcont_E.sub (continuousOn_const.mul hcont_sph)
    have havg_bound : ∀ tau : ℝ, tau₀ ≤ tau →
        monotonicityEnergy hN2 p q lam u tau₀ ≤
          tau⁻¹ * (∫ t in tau..(2 * tau), bulkMonotonicityEnergy hN2 p q lam u t) +
            1 / (p - 1) * (2 : ℝ) ^ (4 / (p - 1)) *
              ∫ y in halfBall hN2 2, rescaledSol p u tau y ^ 2 := by
      intro tau htau_ge
      have htau : 0 < tau := lt_of_lt_of_le htau₀ htau_ge
      have hsub_Icc : uIcc tau (2 * tau) ⊆ Ioi 0 := by
        rw [uIcc_of_le (by linarith)]; exact fun t ht ↦ lt_of_lt_of_le htau ht.1
      have hmon_int : monotonicityEnergy hN2 p q lam u tau₀ * ((2 * tau) - tau) ≤
          ∫ t in tau..(2 * tau), monotonicityEnergy hN2 p q lam u t := by
        refine (intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          ((hcont_E.mono hsub_Icc).intervalIntegrable)
          (fun t ht ↦ (hmono htau₀ htau htau_ge).trans
            (hmono htau (lt_of_lt_of_le htau ht.1) ht.1))).trans_eq' ?_
        simp [mul_comm]
      have hdiv_tau : monotonicityEnergy hN2 p q lam u tau₀ ≤
          tau⁻¹ * ∫ t in tau..(2 * tau), monotonicityEnergy hN2 p q lam u t := by
        have hmul := mul_le_mul_of_nonneg_left hmon_int (inv_nonneg.mpr htau.le)
        rw [show (2 * tau) - tau = tau by ring, mul_comm _ tau, ← mul_assoc,
          inv_mul_cancel₀ htau.ne', one_mul] at hmul
        exact hmul
      have hsplit_int : ∫ t in tau..(2 * tau), monotonicityEnergy hN2 p q lam u t =
          (∫ t in tau..(2 * tau), bulkMonotonicityEnergy hN2 p q lam u t) +
            1 / (p - 1) * ∫ t in tau..(2 * tau),
              ∫ x in halfSphere hN2 1, |rescaledSol p u t x| ^ 2 ∂μHE[N - 1] := by
        simp only [monotonicityEnergy_def]
        rw [intervalIntegral.integral_add ((hcont_E2.mono hsub_Icc).intervalIntegrable)
          (((hcont_sph.mono hsub_Icc).intervalIntegrable).const_mul _),
          intervalIntegral.integral_const_mul]
      rw [hsplit_int, mul_add, ← mul_assoc] at hdiv_tau
      refine hdiv_tau.trans (add_le_add_right ?_ _)
      have h_avg := spherical_average_le_halfBall_two hN2 hp hu.contDiffOn htau hcont_sph
      have h_pos : 0 ≤ 1 / (p - 1) := div_nonneg zero_le_one (by linarith)
      calc tau⁻¹ * (1 / (p - 1)) *
            ∫ t in tau..(2 * tau),
              ∫ x in halfSphere hN2 1, |rescaledSol p u t x| ^ 2 ∂μHE[N - 1]
          = 1 / (p - 1) * (tau⁻¹ * ∫ t in tau..(2 * tau),
              ∫ x in halfSphere hN2 1, |rescaledSol p u t x| ^ 2 ∂μHE[N - 1]) := by ring
        _ ≤ 1 / (p - 1) * ((2 : ℝ) ^ (4 / (p - 1)) *
              ∫ y in halfBall hN2 2, rescaledSol p u tau y ^ 2) :=
            mul_le_mul_of_nonneg_left h_avg h_pos
        _ = _ := by ring
    have havg_E2_tendsto : Tendsto
        (fun tau : ℝ ↦ tau⁻¹ * ∫ t in tau..(2 * tau), bulkMonotonicityEnergy hN2 p q lam u t)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]; rw [Metric.tendsto_atTop] at hE2_tendsto ⊢
      intro ε hε; obtain ⟨T, hT⟩ := hE2_tendsto (ε / 2) (half_pos hε)
      refine ⟨max T 1, fun tau htau_ge ↦ ?_⟩
      have htau : 0 < tau := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans htau_ge)
      have htauT : T ≤ tau := (le_max_left _ _).trans htau_ge
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr htau)]
      have hle_int : ‖∫ t in tau..(2 * tau), bulkMonotonicityEnergy hN2 p q lam u t‖ ≤
          (ε / 2) * |(2 * tau) - tau| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
        rw [uIoc_of_le (by linarith)] at ht
        simpa [Real.dist_eq] using (hT t (htauT.trans ht.1.le)).le
      rw [Real.norm_eq_abs, show (2 * tau) - tau = tau by ring, abs_of_pos htau] at hle_int
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      calc tau⁻¹ * |∫ t in tau..(2 * tau), bulkMonotonicityEnergy hN2 p q lam u t|
          ≤ tau⁻¹ * ((ε / 2) * tau) := mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr htau.le)
        _ = ε / 2 := by field_simp [htau.ne']
        _ < ε := half_lt_self hε
    have hrhs_tendsto : Tendsto (fun tau : ℝ ↦
        tau⁻¹ * (∫ t in tau..(2 * tau), bulkMonotonicityEnergy hN2 p q lam u t) +
          1 / (p - 1) * (2 : ℝ) ^ (4 / (p - 1)) *
            ∫ y in halfBall hN2 2, rescaledSol p u tau y ^ 2) atTop (𝓝 0) := by
      simpa using havg_E2_tendsto.add (hL2_B2_tendsto.const_mul _)
    have hle0 : monotonicityEnergy hN2 p q lam u tau₀ ≤ 0 :=
      ge_of_tendsto
        (f := fun tau : ℝ ↦
          tau⁻¹ * (∫ t in tau..(2 * tau), bulkMonotonicityEnergy hN2 p q lam u t) +
            1 / (p - 1) * (2 : ℝ) ^ (4 / (p - 1)) *
              ∫ y in halfBall hN2 2, rescaledSol p u tau y ^ 2)
        hrhs_tendsto
        ((eventually_ge_atTop tau₀).mono fun tau htau ↦ havg_bound tau htau)
    linarith
  -- Step D: `E(u, tau) ≡ 0` on `Ioi 0` implies `dE/dtau = 0`, so `u ≡ 0`
  have hE_eq_zero : ∀ tau : ℝ, 0 < tau → monotonicityEnergy hN2 p q lam u tau = 0 := fun tau htau ↦
    le_antisymm (hE_nonpos tau htau) (monotonicityEnergy_nonneg hN2 hp hq hlam hpq hu htau)
  have hL2_B1_zero : ∀ tau : ℝ, 0 < tau →
      ∫ x in halfBall hN2 1, rescaledSol p u tau x ^ 2 = 0 := by
    intro tau htau
    have hd0 : HasDerivAt (monotonicityEnergy hN2 p q lam u) 0 tau := by
      refine (hasDerivAt_const tau (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds htau] with t ht
      exact hE_eq_zero t ht
    have hderiv_eq := (hasDerivAt_monotonicityEnergy hN2 hp hq hu htau).unique hd0
    obtain ⟨h1, _, h3⟩ := monotonicityEnergy_deriv_terms_nonneg hN2 hp hq hlam hpq u htau
    have hmid : lam * tau * ∫ x in halfBall hN2 1, rescaledSol p u tau x ^ 2 = 0 := by linarith
    exact (mul_eq_zero.mp hmid).resolve_left (mul_ne_zero hlam.ne' htau.ne')
  have hu_upper : ∀ y ∈ upperHalfSpace hN2, u y = 0 := by
    intro y hy
    let tau := ‖y‖ + 1
    have htau : 0 < tau := by positivity
    let x := tau⁻¹ • y
    have hx_mem : x ∈ halfBall hN2 1 :=
      ⟨by rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htau.le),
            inv_mul_lt_iff₀ htau]; dsimp [tau]; linarith,
        smul_mem_upperHalfSpace hN2 (inv_pos.mpr htau) hy⟩
    have hae0 :
        (fun z : Euc N ↦ rescaledSol p u tau z ^ 2) =ᵐ[volume.restrict (halfBall hN2 1)] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (integrableOn_rescaledSol_sq hN2 p 1 huExt huExt_eq htau)).mp (hL2_B1_zero tau htau)
    have hcont_on : ContinuousOn (fun z : Euc N ↦ rescaledSol p u tau z ^ 2) (halfBall hN2 1) := by
      have h1 : Continuous fun z : Euc N ↦ uExt (tau • z) :=
        huExt.continuous.comp (continuous_const_smul tau)
      have hcont : Continuous fun z : Euc N ↦ (tau ^ (2 / (p - 1)) * uExt (tau • z)) ^ 2 := by
        fun_prop
      exact hcont.continuousOn.congr fun z hz ↦ by
        simp only [rescaledSol_apply, huExt_eq (upperHalfSpace_subset_closedUpperHalfSpace hN2
          (smul_mem_upperHalfSpace hN2 htau hz.2))]
    have hsq0 : rescaledSol p u tau x ^ 2 = 0 :=
      (Measure.eqOn_open_of_ae_eq hae0 (isOpen_ball.inter (isOpen_upperHalfSpace hN2))
        hcont_on continuousOn_const) hx_mem
    have hres0 : rescaledSol p u tau x = 0 := sq_eq_zero_iff.mp hsq0
    rw [rescaledSol_apply] at hres0
    have hu0 : u (tau • x) = 0 :=
      (mul_eq_zero.mp hres0).resolve_left (Real.rpow_pos_of_pos htau _).ne'
    simpa [x, smul_inv_smul₀ htau.ne'] using hu0
  intro y hy
  have hseq_mem : ∀ n : ℕ, y + ((n + 1 : ℝ)⁻¹) • inwardUnitNormal hN2 ∈ upperHalfSpace hN2 := by
    intro n
    have hy0 : 0 ≤ y (lastIdx hN2) := hy
    have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
    change 0 < (y + ((n + 1 : ℝ)⁻¹) • inwardUnitNormal hN2) (lastIdx hN2)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inwardUnitNormal_def,
      PiLp.single_apply, ↓reduceIte, mul_one]
    linarith
  have htend_y : Tendsto (fun n : ℕ ↦ y + ((n + 1 : ℝ)⁻¹) • inwardUnitNormal hN2) atTop (𝓝 y) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹) • inwardUnitNormal hN2)
        atTop (𝓝 ((0 : ℝ) • inwardUnitNormal hN2)) :=
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).smul_const
        (inwardUnitNormal hN2)
    rw [zero_smul] at h0
    simpa using tendsto_const_nhds.add h0
  have hu_seq : (fun n : ℕ ↦ u (y + ((n + 1 : ℝ)⁻¹) • inwardUnitNormal hN2)) = fun _ ↦ 0 :=
    funext fun n ↦ hu_upper _ (hseq_mem n)
  have hu_cont : ContinuousOn u (closedUpperHalfSpace hN2) := hu.contDiffOn.continuousOn
  have hcont_u : Tendsto (fun n : ℕ ↦ u (y + ((n + 1 : ℝ)⁻¹) • inwardUnitNormal hN2))
      atTop (𝓝 (u y)) :=
    (hu_cont y hy).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_y
        (Eventually.of_forall fun n ↦ upperHalfSpace_subset_closedUpperHalfSpace hN2 (hseq_mem n)))
  rw [hu_seq] at hcont_u
  exact tendsto_nhds_unique hcont_u tendsto_const_nhds

end Papers.arxiv_2107_04999
