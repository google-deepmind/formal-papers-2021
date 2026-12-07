module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Yampolsky, N. L. Harshman, Vanja
   Dunjko, Zaijong Hwang, Maxim Olshanii, "Quantum Chirikov criterion: Two particles in a box as
   a toy model for a quantum gas", arXiv:2104.12193 (v4), https://arxiv.org/abs/2104.12193, DOI:
   https://doi.org/10.21468/SciPostPhys.12.1.035. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12193.QuantumResonances
public import Papers.arxiv_2104_12193.ClassicalResonance
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import PaperLib.NumberTheory.ArithmeticFunction.TotientSum
import PaperLib.NumberTheory.Equidistribution.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Quantum Chirikov Threshold, Coprime Resonance Density, and Classical Overlap

Formalization of Sections 3–4 and Appendix A.2–A.3 of Yampolsky, Harshman, Dunjko, Hwang, and
Olshanii (`arXiv:2104.12193v4`) under standard Lean axioms.

## Main declarations

- `momentumRadius`, `angularHalfWidth`, `stripeWidth`, `inResonanceStripe`,
  `separatrix_bound_circle_iff_inResonanceStripe`, `timeAveragedV_eq_sawPotential`:
  momentum-space resonance stripe geometry and classical-quantum sawtooth bridge.
- `coprimeDensity_square`, `oddMoebius_hasSum`, `oppositeParityCoprimeDensity_square`,
  `oppositeParityCoprimeDensity_octant`, `oppositeParity_cond_fraction_eq_two_thirds`,
  `oppositeParityCoprimeDensity_quarterDisk`: opposite-parity coprime pair density $4/\pi^2$.
- `classical_irrational_ray_infinitely_many_resonances`, `classical_irrational_ray_overlap`,
  `classical_rational_ray_at_most_one_resonance`,
  `classical_rational_ray_zero_resonances_of_even`,
  `classical_rational_ray_unique_resonance_of_odd`: irrational-ray classical overlap for all
  $\epsilon > 0$ vs. rational-ray finite/zero resonance nuance.
- `quantumCutoffRadius`, `quantumResonanceSurvives_iff_radius`,
  `quantumSurvivingResonances_finite`, `firstResonanceThreshold`,
  `no_valid_resonance_below_firstResonanceThreshold`,
  `one_zero_resonance_above_firstResonanceThreshold`, `quantumChaosThreshold`,
  `chirikovAreaCriterion_iff_quantumChaosThreshold`, `quantumChaosThreshold_energy_form`,
  `quantumChaosThreshold_tendsto_zero_hbar`, `quantumCutoffRadius_tendsto_top_hbar`,
  `manyBodyThermalizationScaling`: quantum exclusion, first-resonance and Chirikov no-gaps
  thresholds ($\pi^{8/3}/32$), classical limits $\hbar \to 0^+$, and many-body scaling.
- `line585_threshold_eval_lt`, `fig6_cutoff_exponent_discrepancy`, `fig2ColoredPairs`,
  `fig2_colored_pairs`, `fig3_resonance_emergence`, `smallDefectSystem`,
  `joint_nonvacuity_witness`: numerical evaluations, discrepancy proofs, and non-vacuity checks.

## Source correspondence

- Section 3 (`\eqref{Delta_m_quantum_condition}`, `\eqref{KAM_threshold_rough}`,
  `\eqref{KAM_threshold}`, Figs. 2–3): quantum cutoff, first-resonance and chaos thresholds,
  `fig2_colored_pairs`, `fig3_resonance_emergence`.
- Section 4 (`\eqref{KAM_threshold_manybody}`): `manyBodyThermalizationScaling`.
- Appendix A.2–A.3 (`\eqref{calV}`, Fig. 6): `timeAveragedV_eq_sawPotential`,
  `oppositeParityCoprimeDensity_*`, `quantumResonanceSurvives_iff_radius`, classical overlap.

## Formalization Notes

- `qc_arXiv_v011.tex:585`: text reports $\epsilon = 0.7$ for `\eqref{KAM_threshold}` at
  $\bar{n} = 44.5$, $m_{\min} = 0.5$, whereas the true value lies in $(0.03, 0.04)$
  (`line585_threshold_eval_lt`).
- `qc_arXiv_v011.tex:946,948` (Fig. 6 caption): (a) `\sqrt{p^2+q^2} \lesssim \epsilon^{1/4} \bar{n}`
  omits the square root on $\bar{n}$ vs. line 1094 (`fig6_cutoff_exponent_discrepancy`);
  (b) the claim that any angle $\theta^\star$ belongs to infinitely many allowed resonances holds
  for irrational $\tan\theta^\star$ (`classical_irrational_ray_infinitely_many_resonances`)
  but fails on rational rays when $\sqrt{2\epsilon} < 1/\sqrt{a^2+b^2}$
  (`classical_rational_ray_at_most_one_resonance`,
  `classical_rational_ray_zero_resonances_of_even`).
-/

public section
namespace Papers.arxiv_2104_12193
open Real MeasureTheory Filter Topology
open scoped ArithmeticFunction.Moebius

/-! ### 1. Momentum-Space Stripe Geometry and Classical-Quantum Potential Bridge -/

private lemma sq_add_pos {p q : ℤ} (h : p ^ 2 + q ^ 2 ≠ 0) : (0 : ℝ) < (p : ℝ) ^ 2 + (q : ℝ) ^ 2 :=
  by exact_mod_cast lt_of_le_of_ne (by positivity : (0 : ℤ) ≤ _) h.symm

/-- Equienergy momentum radius $\mathfrak{p} = \sqrt{2 M_0 \bar{E}}$. -/
noncomputable def momentumRadius (sys : TwoParticleSystem) (Ebar : ℝ) : ℝ :=
  Real.sqrt (2 * sys.reducedMass * Ebar)
/-- Definitional formula for `momentumRadius`. -/
lemma momentumRadius_def (sys : TwoParticleSystem) (Ebar : ℝ) :
    momentumRadius sys Ebar = Real.sqrt (2 * sys.reducedMass * Ebar) := by rfl

/-- Angular half-width $\Delta\theta_{\mathrm{res}}(p, q) = \sqrt{2\epsilon}/\sqrt{p^2+q^2}$. -/
noncomputable def angularHalfWidth (sys : TwoParticleSystem) (p q : ℤ) : ℝ :=
  Real.sqrt 2 * Real.sqrt sys.massDefect / Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)
/-- Definitional formula for `angularHalfWidth`. -/
lemma angularHalfWidth_def (sys : TwoParticleSystem) (p q : ℤ) : angularHalfWidth sys p q =
    Real.sqrt 2 * Real.sqrt sys.massDefect / Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) := by rfl

/-- Momentum-space resonance stripe width $\Delta r = 2^{3/2}\sqrt{\epsilon}$. -/
noncomputable def stripeWidth (sys : TwoParticleSystem) : ℝ :=
  (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt sys.massDefect
/-- Definitional formula for `stripeWidth`. -/
lemma stripeWidth_def (sys : TwoParticleSystem) :
    stripeWidth sys = (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt sys.massDefect := by rfl

/-- Stripe width relation $\Delta r = 2 \Delta\theta_{\mathrm{res}}(p, q) \sqrt{p^2 + q^2}$. -/
theorem stripeWidth_eq_two_mul_angularHalfWidth (sys : TwoParticleSystem) {p q : ℤ}
    (hpq : p ^ 2 + q ^ 2 ≠ 0) : stripeWidth sys =
      2 * angularHalfWidth sys p q * Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) := by
  have hr := Real.sqrt_pos.mpr (sq_add_pos hpq)
  rw [stripeWidth_def, angularHalfWidth_def, show (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * √2 by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add zero_lt_two, Real.rpow_one,
      Real.sqrt_eq_rpow]]; field_simp [hr.ne']

/-- Membership of $(q, p)$ in $|p \cos\theta - q \sin\theta| < \sqrt{2\epsilon}$. -/
def inResonanceStripe (ε θ : ℝ) (p q : ℤ) : Prop :=
  |(p : ℝ) * Real.cos θ - (q : ℝ) * Real.sin θ| < Real.sqrt (2 * ε)
/-- Definitional formula for `inResonanceStripe`. -/
lemma inResonanceStripe_def (ε θ : ℝ) (p q : ℤ) : inResonanceStripe ε θ p q =
    (|(p : ℝ) * Real.cos θ - (q : ℝ) * Real.sin θ| < Real.sqrt (2 * ε)) := by rfl

/-- Equienergy circle identity $p_1^2 + p_2^2 = 2 M_0 \bar{E}$ and $H_0(p_1, p_2) = \bar{E}$. -/
theorem momentumRadius_circle_energy (sys : TwoParticleSystem) {Ebar : ℝ} (hEbar : 0 ≤ Ebar)
    (θ : ℝ) : let p₁ := momentumRadius sys Ebar * Real.cos θ
    let p₂ := momentumRadius sys Ebar * Real.sin θ
    p₁ ^ 2 + p₂ ^ 2 = 2 * sys.reducedMass * Ebar ∧ sys.classicalH0 p₁ p₂ = Ebar := by
  have hc : (momentumRadius sys Ebar * Real.cos θ) ^ 2 +
      (momentumRadius sys Ebar * Real.sin θ) ^ 2 = 2 * sys.reducedMass * Ebar := by
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, momentumRadius_def,
      Real.sq_sqrt (by positivity [sys.reducedMass_pos])]
  exact ⟨hc, by
    rw [sys.classicalH0_def, hc, sys.etaZero_def]; field_simp [sys.reducedMass_pos.ne']⟩

/-- Separatrix trapping bound on the equienergy circle iff membership in the resonance stripe. -/
theorem separatrix_bound_circle_iff_inResonanceStripe (sys : TwoParticleSystem)
    {Ebar : ℝ} (hEbar : 0 < Ebar) (θ : ℝ) {p q : ℤ} (hpq : p ^ 2 + q ^ 2 ≠ 0) :
    let p₁ := momentumRadius sys Ebar * Real.cos θ
    let p₂ := momentumRadius sys Ebar * Real.sin θ
    |(rotatedMomentum p q p₁ p₂).1| < 2 * Real.sqrt sys.massDefect *
        Real.sqrt (sys.reducedMass * Ebar) / Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) ↔
      inResonanceStripe sys.massDefect θ p q := by
  have hr := Real.sqrt_pos.mpr (sq_add_pos hpq); set R := √((p : ℝ) ^ 2 + (q : ℝ) ^ 2)
  set c := √2 * √(sys.reducedMass * Ebar) / R
  have hc : 0 < c := by dsimp [c]; positivity [mul_pos sys.reducedMass_pos hEbar]
  have hp1 : |(rotatedMomentum p q (momentumRadius sys Ebar * Real.cos θ)
      (momentumRadius sys Ebar * Real.sin θ)).1| =
      c * |(p : ℝ) * Real.cos θ - (q : ℝ) * Real.sin θ| := by
    rw [rotatedMomentum_def, momentumRadius_def, mul_assoc, Real.sqrt_mul zero_le_two]
    dsimp only; rw [← abs_of_pos hc, ← abs_mul]; congr 1; dsimp [c]; ring
  dsimp only; rw [hp1, show 2 * √sys.massDefect * √(sys.reducedMass * Ebar) / R =
      c * √(2 * sys.massDefect) by
    dsimp [c]; rw [Real.sqrt_mul zero_le_two]; field_simp [hr.ne']; rw [Real.sq_sqrt zero_le_two]
    ring, mul_lt_mul_iff_right₀ hc, inResonanceStripe_def]

/-- Angular-sine stripe equivalence $|\sin(\theta_{\mathrm{res}}-\theta)| < \Delta\theta$. -/
theorem abs_sin_sub_lt_angularHalfWidth_iff_inResonanceStripe (sys : TwoParticleSystem)
    {p q : ℤ} (hpq : p ^ 2 + q ^ 2 ≠ 0) {θ θ_res : ℝ}
    (hcos : Real.cos θ_res = (q : ℝ) / Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))
    (hsin : Real.sin θ_res = (p : ℝ) / Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)) :
    |Real.sin (θ_res - θ)| < angularHalfWidth sys p q ↔
      inResonanceStripe sys.massDefect θ p q := by
  have hr := Real.sqrt_pos.mpr (sq_add_pos hpq); set R := √((p : ℝ) ^ 2 + (q : ℝ) ^ 2)
  rw [Real.sin_sub, hsin, hcos, show (p : ℝ) / R * Real.cos θ - (q : ℝ) / R * Real.sin θ =
      ((p : ℝ) * Real.cos θ - (q : ℝ) * Real.sin θ) / R by ring, abs_div, abs_of_pos hr,
    angularHalfWidth_def, div_lt_div_iff_of_pos_right hr, ← Real.sqrt_mul zero_le_two,
    inResonanceStripe_def]

/-- Classical-quantum sawtooth bridge linking time-averaged `classicalVPlane` to `sawPotential`. -/
theorem timeAveragedV_eq_sawPotential (sys : TwoParticleSystem) {p₁ p₂ : ℝ} (hp₁ : 0 < p₁)
    {p q : ℕ} (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q) (hodd : Odd (p + q))
    (hratio : p₂ / p₁ = (p : ℝ) / q) {θ : ℝ} (hθ : θ ∈ Set.Icc (-π) π) :
    let x₀ := trueHalfPeriod sys.boxLength p q * (θ / π)
    let V₀ := sys.etaZero * (p₁ ^ 2 + p₂ ^ 2) / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)
    HasTimeAveragedV sys p₁ p₂ x₀ (sawPotential V₀ θ) := by
  have hl_ne : trueHalfPeriod sys.boxLength p q ≠ 0 := by
    rw [trueHalfPeriod_def]; exact div_ne_zero sys.boxLength_pos.ne' (by positivity)
  have h := hasTimeAveragedV_oppositeParity sys hp₁ hq hqp hcop hodd hratio
    (trueHalfPeriod sys.boxLength p q * (θ / π))
  dsimp only at h ⊢; rw [mul_div_assoc, mul_div_cancel_left₀ _ hl_ne, sawWave_eq_of_mem_Icc
    ⟨(le_div_iff₀ Real.pi_pos).mpr (by linarith [hθ.1]), (div_le_iff₀ Real.pi_pos).mpr
      (by linarith [hθ.2])⟩, abs_div, abs_of_pos Real.pi_pos] at h
  rw [sawPotential_def]; convert h using 2 <;> ring

/-! ### 2. Opposite-Parity Coprime Density `(6 / π²) × (2 / 3) = 4 / π²` -/

private lemma card_filter_swap_eq (S : Finset (ℕ × ℕ)) (P Q : ℕ × ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] (hS : ∀ x ∈ S, (x.2, x.1) ∈ S)
    (hPQ : ∀ x, P x ↔ Q (x.2, x.1)) : (S.filter P).card = (S.filter Q).card :=
  Finset.card_bij (fun x _ ↦ (x.2, x.1)) (fun x h ↦ Finset.mem_filter.mpr
    ⟨hS x (Finset.mem_filter.mp h).1, (hPQ x).mp (Finset.mem_filter.mp h).2⟩)
    (fun _ _ _ _ h ↦ Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1)
    (fun y h ↦ ⟨(y.2, y.1), Finset.mem_filter.mpr ⟨hS y (Finset.mem_filter.mp h).1,
      (hPQ (y.2, y.1)).mpr (Finset.mem_filter.mp h).2⟩, rfl⟩)

private lemma card_filter_coprime_square {N : ℕ} (hN : 1 ≤ N) :
    ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun x ↦ Nat.Coprime x.1 x.2).card =
      2 * Nat.totientPartialSum N - 1 := by
  let S₁ := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun x ↦ Nat.Coprime x.1 x.2 ∧ x.1 ≤ x.2
  let S₂ := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun x ↦ Nat.Coprime x.1 x.2 ∧ x.2 ≤ x.1
  have hU : (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun x ↦ Nat.Coprime x.1 x.2) = S₁ ∪ S₂ :=
    by ext ⟨a, b⟩; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
       have := le_total a b; tauto
  have hI : S₁ ∩ S₂ = {(1, 1)} := by
    ext ⟨a, b⟩; simp only [S₁, S₂, Finset.mem_inter, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_singleton, Prod.mk.injEq]
    exact ⟨fun ⟨⟨_, c, h1⟩, ⟨_, _, h2⟩⟩ ↦ by obtain rfl := le_antisymm h1 h2; simpa using c,
      fun ⟨ha, hb⟩ ↦ by subst ha hb; simp [hN]⟩
  have hS₁ : S₁.card = Nat.totientPartialSum N := by
    rw [Nat.totientPartialSum_def, Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hbN := (Finset.mem_Icc.mp hb).2; rw [← Finset.card_filter, Nat.totient_eq_card_coprime]
    rcases eq_or_ne b 1 with rfl | hbne
    · rw [← Nat.totient_eq_card_coprime, Nat.totient_one, Finset.card_eq_one]
      exact ⟨1, by ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
                   exact ⟨fun ⟨_, _, _⟩ ↦ by omega, fun ha ↦ by subst ha; simp [hN]⟩⟩
    · congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      exact ⟨fun ⟨_, c, h⟩ ↦ ⟨lt_of_le_of_ne h fun e ↦ hbne (by subst e; simpa using c), c.symm⟩,
        fun ⟨h, c⟩ ↦ ⟨⟨Nat.pos_of_ne_zero fun e ↦ hbne (by subst e; simpa using c),
          h.le.trans hbN⟩, c.symm, h.le⟩⟩
  have hS₂ : S₂.card = S₁.card := card_filter_swap_eq _ _ _ (fun x h ↦
    Finset.mem_product.mpr ⟨(Finset.mem_product.mp h).2, (Finset.mem_product.mp h).1⟩)
    fun _ ↦ and_congr_left' Nat.coprime_comm
  have hu := Finset.card_union_add_card_inter S₁ S₂; have := Nat.totientPartialSum_pos_iff.mpr hN
  rw [← hU, hI, Finset.card_singleton, hS₂, hS₁] at hu; omega

private lemma tendsto_one_add_log_div_nat :
    Tendsto (fun N : ℕ ↦ (1 + Real.log N) / (N : ℝ)) atTop (nhds 0) := by
  have hle : ∀ᶠ N : ℕ in atTop, 0 ≤ (1 + Real.log N) / (N : ℝ) ∧
      (1 + Real.log N) / (N : ℝ) ≤ 1 / (N : ℝ) + 2 / √N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hs := Real.sqrt_pos.mpr hNp
    have hlog : Real.log N ≤ 2 * √N := by
      have : Real.log N = 2 * Real.log √N := by
        rw [← Real.sq_sqrt hNp.le, Real.log_pow]; norm_num
      linarith [Real.log_le_sub_one_of_pos hs]
    refine ⟨div_nonneg (by linarith [Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N)])
      hNp.le, by rw [add_div, add_le_add_iff_left, div_le_div_iff₀ hNp hs]
                 nlinarith [Real.mul_self_sqrt hNp.le]⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using
    (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop).add
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))))
    (hle.mono fun _ h ↦ h.1) (hle.mono fun _ h ↦ h.2)

/-- Asymptotic density $6 / \pi^2$ of coprime pairs in $\{1, \dots, N\}^2$. -/
theorem coprimeDensity_square :
    Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun x ↦
      Nat.Coprime x.1 x.2).card : ℝ) / (N : ℝ) ^ 2) atTop (nhds (6 / π ^ 2)) := by
  obtain ⟨C, _, htot⟩ := Nat.exists_abs_totientPartialSum_sub_le
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using
    (tendsto_one_add_log_div_nat.const_mul (2 * C + 1)))
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN1 : 1 ≤ N := by omega
  have hNp : (0 : ℝ) < N := by positivity
  have hpos : 1 ≤ 2 * Nat.totientPartialSum N := by
    have := Nat.totientPartialSum_pos_iff.mpr hN1; omega
  rw [Real.norm_eq_abs, show (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun x ↦
      Nat.Coprime x.1 x.2).card : ℝ) = 2 * (Nat.totientPartialSum N : ℝ) - 1 by
      rw [card_filter_coprime_square hN1, Nat.cast_sub hpos]; push_cast; rfl,
    show (2 * (Nat.totientPartialSum N : ℝ) - 1) / (N : ℝ) ^ 2 - 6 / π ^ 2 =
      (2 * ((Nat.totientPartialSum N : ℝ) - 3 / π ^ 2 * (N : ℝ) ^ 2) - 1) / (N : ℝ) ^ 2 by
      field_simp [hNp.ne']; ring, abs_div, abs_of_pos (sq_pos_of_pos hNp)]
  have hb : |2 * ((Nat.totientPartialSum N : ℝ) - 3 / π ^ 2 * (N : ℝ) ^ 2) - 1| ≤
      2 * (C * (N : ℝ) * Real.log N) + 1 := (abs_sub _ (1 : ℝ)).trans
    (by rw [abs_one, abs_mul, abs_of_pos two_pos]; linarith [htot N hN])
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  exact ((div_le_div_of_nonneg_right hb (sq_nonneg _)).trans (div_le_div_of_nonneg_right
    (by nlinarith [show (1 : ℝ) ≤ N by exact_mod_cast hN1] :
      2 * (C * (N : ℝ) * Real.log N) + 1 ≤ (2 * C + 1) * (N : ℝ) * (1 + Real.log N))
    (sq_nonneg _))).trans_eq (by field_simp [hNp.ne'])

/-- Odd-index Möbius Dirichlet series $\sum_{\mathrm{odd}\; d} \mu(d) / d^2 = 8 / \pi^2$. -/
theorem oddMoebius_hasSum :
    HasSum (fun d : ℕ ↦ if Odd d then (μ d : ℝ) / (d : ℝ) ^ 2 else 0) (8 / π ^ 2) := by
  let f : ℕ → ℝ := fun d ↦ (μ d : ℝ) / (d : ℝ) ^ 2
  let g : ℕ → ℝ := fun d ↦ if Odd d then f d else 0
  have hg : Summable g := ArithmeticFunction.summable_norm_moebius_div_sq.of_norm_bounded
    fun d ↦ by dsimp [g, f]; split_ifs <;> simp
  set S : ℝ := ∑' d, g d
  have h1 := (hg.comp_injective (i := fun k ↦ 2 * k + 1)
    (fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega)).hasSum
  have hsum := hg.hasSum.unique ((hasSum_zero.congr_fun fun k ↦ ite_eq_right_iff.mpr fun h ↦
    absurd h (Nat.not_odd_iff_even.mpr (even_two_mul k))).even_add_odd h1)
  rw [zero_add] at hsum
  have hodd : HasSum (fun k : ℕ ↦ f (2 * k + 1)) S := by
    change HasSum _ (∑' b, g b); rw [hsum]
    exact h1.congr_fun fun k ↦ by
      dsimp [g, Function.comp_def]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, rfl⟩ h]
  have hev : ∀ k : ℕ, f (2 * k) = -(1 / 4) * g k := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk; · dsimp [f, g]; norm_num
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | hko
    · have hnsq : ¬ Squarefree (2 * (m + m)) := fun h ↦ by
        have := h 2 ⟨m, by ring⟩; norm_num at this
      simp [f, g, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq,
        Nat.not_odd_iff_even.mpr ⟨m, rfl⟩]
    · have hcop : Nat.Coprime 2 k := Nat.prime_two.coprime_iff_not_dvd.mpr fun ⟨_, _⟩ ↦ by
        obtain ⟨_, _⟩ := hko; omega
      simp only [f, g, ite_eq_left_iff.mpr fun h ↦ absurd hko h,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime Nat.prime_two]; push_cast; ring
  have htot := ((hg.hasSum.mul_left (-(1 / 4))).congr_fun hev).even_add_odd hodd |>.unique
    ArithmeticFunction.hasSum_moebius_div_sq
  exact (show S = 8 / π ^ 2 by rw [show S = (4 / 3) * (-(1 / 4) * S + S) by ring, htot]; ring)
    ▸ hg.hasSum

private lemma moebius_density_filter_tendsto (A : ℕ → Finset (ℕ × ℕ))
    (hA : ∀ N x, x ∈ A N → x.1 ∈ Finset.Icc 1 N ∧ x.2 ∈ Finset.Icc 1 N)
    (P : ℕ → Prop) [DecidablePred P] (L c K : ℝ) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hL : HasSum (fun d : ℕ ↦ if P d then (μ d : ℝ) / (d : ℝ) ^ 2 else 0) L)
    (hP : ∀ N d, 1 ≤ d → d ≤ N → ¬ P d → ((A N).filter fun x ↦ d ∣ x.1 ∧ d ∣ x.2) = ∅)
    (hf : ∀ N d, 1 ≤ d → d ≤ N → P d →
      |(((A N).filter fun x ↦ d ∣ x.1 ∧ d ∣ x.2).card : ℝ) - c * ((N : ℝ) / d) ^ 2| ≤
        K * ((N : ℝ) / d + 1)) :
    Tendsto (fun N : ℕ ↦ (((A N).filter fun x ↦ Nat.Coprime x.1 x.2).card : ℝ) / (N : ℝ) ^ 2)
      atTop (nhds (c * L)) := by
  let f (N d : ℕ) : ℝ := (((A N).filter fun x ↦ d ∣ x.1 ∧ d ∣ x.2).card : ℝ)
  let g : ℕ → ℝ := fun d ↦ if P d then (μ d : ℝ) / (d : ℝ) ^ 2 else 0
  have hC : ∀ N, (((A N).filter fun x ↦ Nat.Coprime x.1 x.2).card : ℝ) =
      ∑ d ∈ Finset.Icc 1 N, if P d then (μ d : ℝ) * f N d else 0 := fun N ↦ by
    have h1 : (((A N).filter fun x ↦ Nat.Coprime x.1 x.2).card : ℝ) =
        ∑ x ∈ A N, ∑ d ∈ Finset.Icc 1 N, if d ∣ x.1 ∧ d ∣ x.2 then (μ d : ℝ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxm := Finset.mem_Icc.mp (hA N x hx).1
      have hm := congr_arg (fun φ : ArithmeticFunction ℤ ↦ (φ (Nat.gcd x.1 x.2) : ℝ))
        ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply, Int.cast_sum] at hm
      rw [← Finset.sum_filter, show (Finset.Icc 1 N).filter (fun d ↦ d ∣ x.1 ∧ d ∣ x.2) =
          (Nat.gcd x.1 x.2).divisors by
        ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
        exact ⟨fun ⟨_, hd⟩ ↦ ⟨hd, (Nat.gcd_pos_of_pos_left x.2 hxm.1).ne'⟩, fun ⟨hd, _⟩ ↦
          ⟨⟨Nat.pos_of_dvd_of_pos hd.1 hxm.1, (Nat.le_of_dvd hxm.1 hd.1).trans hxm.2⟩, hd⟩⟩]
      simpa [Nat.Coprime] using hm.symm
    rw [h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun d hd ↦ ?_; by_cases hPd : P d
    · simp only [hPd, ↓reduceIte, f, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    · simp only [hPd, ↓reduceIte]; refine Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr
        fun hdx ↦ let hm := Finset.mem_Icc.mp hd
          (Finset.notMem_empty x (hP N d hm.1 hm.2 hPd ▸ Finset.mem_filter.mpr ⟨hx, hdx⟩)).elim
  have hsum_lim : Tendsto (fun N : ℕ ↦ ∑ d ∈ Finset.Icc 1 N, g d) atTop (nhds L) :=
    (hL.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun N ↦ by
      dsimp only [Function.comp_def]; rw [show Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) by
        ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp)]; simp [g]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using
    (((hsum_lim.sub (tendsto_const_nhds (x := L))).abs.const_mul c).add
      ((tendsto_one_add_log_div_nat.const_mul 2).const_mul K)))
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let E : ℕ → ℝ := fun d ↦ if P d then (μ d : ℝ) * (f N d - c * ((N : ℝ) / d) ^ 2) else 0
  have hid : (∑ d ∈ Finset.Icc 1 N, if P d then (μ d : ℝ) * f N d else 0) / (N : ℝ) ^ 2 -
      c * ∑ d ∈ Finset.Icc 1 N, g d = (∑ d ∈ Finset.Icc 1 N, E d) / (N : ℝ) ^ 2 := by
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
    dsimp [g, E]; split_ifs <;> [field_simp [hNp.ne', hd_pos.ne']; ring]
  have hs : ∑ d ∈ Finset.Icc 1 N, |E d| ≤ K * ((N : ℝ) * (harmonic N : ℝ) + N) :=
    calc ∑ d ∈ Finset.Icc 1 N, |E d| ≤ ∑ d ∈ Finset.Icc 1 N, K * ((N : ℝ) / d + 1) :=
          Finset.sum_le_sum fun d hd ↦ by
            have hdm := Finset.mem_Icc.mp hd; dsimp only [E]; split_ifs with hPd
            · rw [abs_mul]; exact (mul_le_mul (by exact_mod_cast
                ArithmeticFunction.abs_moebius_le_one) (hf N d hdm.1 hdm.2 hPd)
                (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
            · rw [abs_zero]; positivity
      _ = K * ((N : ℝ) * (harmonic N : ℝ) + N) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
            Nat.add_sub_cancel, nsmul_eq_mul, mul_one, harmonic_eq_sum_Icc, Rat.cast_sum,
            Finset.mul_sum]; simp [div_eq_mul_inv]
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have herr : |∑ d ∈ Finset.Icc 1 N, E d| / (N : ℝ) ^ 2 ≤ K * (2 * ((1 + Real.log N) / N)) := calc
    _ ≤ (K * ((N : ℝ) * (1 + Real.log N) + N)) / (N : ℝ) ^ 2 := div_le_div_of_nonneg_right
        ((Finset.abs_sum_le_sum_abs _ _).trans (hs.trans (by
          gcongr; exact harmonic_le_one_add_log N))) (sq_nonneg _)
    _ ≤ K * (2 * (N : ℝ) * (1 + Real.log N)) / (N : ℝ) ^ 2 := by gcongr; nlinarith
    _ = _ := by field_simp [hNp.ne']
  rw [Real.norm_eq_abs, hC N, show (∑ d ∈ Finset.Icc 1 N, if P d then (μ d : ℝ) * f N d else 0) /
    (N : ℝ) ^ 2 - c * L = c * (∑ d ∈ Finset.Icc 1 N, g d - L) +
    (∑ d ∈ Finset.Icc 1 N, E d) / (N : ℝ) ^ 2 by linarith]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hc, abs_div, abs_of_pos (sq_pos_of_pos hNp)]
  exact add_le_add_right herr _

private lemma card_odd_dvd_Icc (N d : ℕ) (hd : 1 ≤ d) (hdo : Odd d) :
    ((Finset.Icc 1 N).filter fun a ↦ Odd a ∧ d ∣ a).card = (N / d + 1) / 2 := by
  refine (Finset.card_bij (s := Finset.range ((N / d + 1) / 2))
    (t := (Finset.Icc 1 N).filter fun a ↦ Odd a ∧ d ∣ a) (fun i _ ↦ d * (2 * i + 1))
    (fun i hi ↦ by
      simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hi ⊢
      exact ⟨⟨by nlinarith, (Nat.mul_le_mul_left d (by omega : 2 * i + 1 ≤ N / d)).trans
        (Nat.mul_div_le N d)⟩, Nat.odd_mul.mpr ⟨hdo, ⟨i, rfl⟩⟩, ⟨2 * i + 1, rfl⟩⟩)
    (fun _ _ _ _ h ↦ by have := Nat.mul_left_cancel hd h; omega)
    (fun a ha ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha
      obtain ⟨⟨_, _⟩, hao, _, rfl⟩ := ha; obtain ⟨i, rfl⟩ := (Nat.odd_mul.mp hao).2
      exact ⟨i, Finset.mem_range.mpr (by
        have : 2 * i + 1 ≤ N / d := (Nat.le_div_iff_mul_le hd).mpr (by nlinarith); omega), rfl⟩)
    |>.symm).trans (Finset.card_range _)

private lemma bothOddCoprimeDensity_square :
    Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun x ↦
      Nat.Coprime x.1 x.2 ∧ Odd x.1 ∧ Odd x.2).card : ℝ) / (N : ℝ) ^ 2)
      atTop (nhds (2 / π ^ 2)) := by
  let A (N : ℕ) := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun x ↦ Odd x.1 ∧ Odd x.2
  have hlim := moebius_density_filter_tendsto A
    (fun _ _ h ↦ Finset.mem_product.mp (Finset.mem_filter.mp h).1) Odd (8 / π ^ 2) (1 / 4) 1
    (by norm_num) zero_le_one oddMoebius_hasSum
    (fun N d _ _ hdo ↦ Finset.eq_empty_iff_forall_notMem.mpr fun ⟨a, b⟩ hx ↦ by
      simp only [A, Finset.mem_filter] at hx; exact hdo (hx.1.2.1.of_dvd_nat hx.2.1))
    (fun N d hd1 _ hdo ↦ by
      let S := (Finset.Icc 1 N).filter fun a ↦ Odd a ∧ d ∣ a
      rw [show (A N).filter (fun x ↦ d ∣ x.1 ∧ d ∣ x.2) = S ×ˢ S by
          ext ⟨a, b⟩; simp only [A, S, Finset.mem_filter, Finset.mem_product]; tauto,
        Finset.card_product, card_odd_dvd_Icc N d hd1 hdo, ← sq]; push_cast
      have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr hd1; set m := N / d; set k := (m + 1) / 2
      have hm1 : (m : ℝ) ≤ (N : ℝ) / d :=
        (le_div_iff₀ hdp).mpr (by exact_mod_cast Nat.div_mul_le_self N d)
      have hm2 : (N : ℝ) / d < (m : ℝ) + 1 := (div_lt_iff₀ hdp).mpr (by
        have := Nat.div_add_mod N d; have := Nat.mod_lt N hd1
        exact_mod_cast show N < (m + 1) * d by dsimp [m]; nlinarith)
      have hk1 : (m : ℝ) ≤ 2 * k := by exact_mod_cast show m ≤ 2 * ((m + 1) / 2) by omega
      have hk2 : 2 * (k : ℝ) ≤ m + 1 := by exact_mod_cast show 2 * ((m + 1) / 2) ≤ m + 1 by omega
      have hhalf : (N : ℝ) / (2 * d) = ((N : ℝ) / d) / 2 := by ring
      rw [show (1 / 4 : ℝ) * ((N : ℝ) / d) ^ 2 = ((N : ℝ) / (2 * d)) ^ 2 by ring, sq_sub_sq,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + (N : ℝ) / (2 * d))]
      exact (mul_le_mul (by linarith : (k : ℝ) + (N : ℝ) / (2 * d) ≤ (N : ℝ) / d + 1)
        (abs_le.mpr ⟨by linarith, by linarith⟩ : |(k : ℝ) - (N : ℝ) / (2 * d)| ≤ 1)
        (abs_nonneg _) (by positivity)).trans_eq (by ring))
  rw [show (1 / 4 : ℝ) * (8 / π ^ 2) = 2 / π ^ 2 by ring] at hlim
  refine hlim.congr fun N ↦ ?_; rw [show (A N).filter (fun x ↦ Nat.Coprime x.1 x.2) =
    (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun x ↦ Nat.Coprime x.1 x.2 ∧ Odd x.1 ∧ Odd x.2
    by ext ⟨a, b⟩; simp only [A, Finset.mem_filter]; tauto]

private lemma card_coprime_opp_sub (A : Finset (ℕ × ℕ)) :
    ((A.filter fun x ↦ Nat.Coprime x.1 x.2 ∧ Odd (x.1 + x.2)).card : ℝ) =
      ((A.filter fun x ↦ Nat.Coprime x.1 x.2).card : ℝ) -
      ((A.filter fun x ↦ Nat.Coprime x.1 x.2 ∧ Odd x.1 ∧ Odd x.2).card : ℝ) := by
  have hopp : ∀ {a b : ℕ}, Nat.Coprime a b → (Odd (a + b) ↔ ¬ (Odd a ∧ Odd b)) := fun {a b} hc ↦ by
    have h2 : ¬ (2 ∣ a ∧ 2 ∣ b) := fun ⟨ha, hb⟩ ↦ by
      have := Nat.dvd_gcd ha hb; rw [hc] at this; omega
    simp only [Nat.odd_iff, Nat.dvd_iff_mod_eq_zero] at h2 ⊢; omega
  let S := A.filter fun x ↦ Nat.Coprime x.1 x.2
  have hpart := Finset.card_filter_add_card_filter_not (s := S) (fun x ↦ Odd x.1 ∧ Odd x.2)
  rw [show S.filter (fun x ↦ Odd x.1 ∧ Odd x.2) = A.filter fun x ↦ Nat.Coprime x.1 x.2 ∧
        Odd x.1 ∧ Odd x.2 by ext ⟨a, b⟩; simp only [S, Finset.mem_filter]; tauto,
    show S.filter (fun x ↦ ¬ (Odd x.1 ∧ Odd x.2)) = A.filter fun x ↦
        Nat.Coprime x.1 x.2 ∧ Odd (x.1 + x.2) by
      ext ⟨a, b⟩; simp only [S, Finset.mem_filter]
      exact ⟨fun ⟨⟨hm, hc⟩, ho⟩ ↦ ⟨hm, hc, (hopp hc).mpr ho⟩,
        fun ⟨hm, hc, ho⟩ ↦ ⟨⟨hm, hc⟩, (hopp hc).mp ho⟩⟩] at hpart
  have hR := congrArg (Nat.cast : ℕ → ℝ) hpart; push_cast at hR; linarith

/-- Asymptotic density $4 / \pi^2$ of opposite-parity coprime pairs in $\{1, \dots, N\}^2$. -/
theorem oppositeParityCoprimeDensity_square :
    Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun x ↦
      Nat.Coprime x.1 x.2 ∧ Odd (x.1 + x.2)).card : ℝ) / (N : ℝ) ^ 2)
      atTop (nhds (4 / π ^ 2)) :=
  ((coprimeDensity_square.sub bothOddCoprimeDensity_square).congr fun N ↦ by
    rw [card_coprime_opp_sub, sub_div]).trans_eq (by ring)

/-- Asymptotic density $4 / \pi^2$ of opposite-parity coprime pairs in $1 \le q < p \le N$. -/
theorem oppositeParityCoprimeDensity_octant :
    Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun x ↦
      x.1 < x.2 ∧ Nat.Coprime x.1 x.2 ∧ Odd (x.1 + x.2)).card : ℝ) / ((N : ℝ) ^ 2 / 2))
      atTop (nhds (4 / π ^ 2)) := by
  refine oppositeParityCoprimeDensity_square.congr fun N ↦ ?_
  let S := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun x ↦ Nat.Coprime x.1 x.2 ∧ Odd (x.1 + x.2)
  let O₁ := S.filter fun x ↦ x.1 < x.2; let O₂ := S.filter fun x ↦ x.2 < x.1
  have hpart : O₁.card + O₂.card = S.card := by
    rw [show O₂ = S.filter fun x ↦ ¬ x.1 < x.2 from by
      ext ⟨a, b⟩; simp only [O₂, S, Finset.mem_filter, not_lt]
      exact ⟨fun ⟨h, hlt⟩ ↦ ⟨h, hlt.le⟩, fun ⟨h, hle⟩ ↦ ⟨h, lt_of_le_of_ne hle fun he ↦ by
        subst he; obtain ⟨k, hk⟩ := h.2.2; omega⟩⟩]
    exact Finset.card_filter_add_card_filter_not (s := S) (fun x : ℕ × ℕ ↦ x.1 < x.2)
  have hsym : O₂.card = O₁.card := card_filter_swap_eq S _ _ (fun _ h ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_product] at h ⊢
    exact ⟨⟨h.1.2, h.1.1⟩, h.2.1.symm, by rw [add_comm]; exact h.2.2⟩) fun _ ↦ Iff.rfl
  have h2 : (S.card : ℝ) = 2 * (O₁.card : ℝ) := by exact_mod_cast by linarith
  rw [show (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun x ↦
      x.1 < x.2 ∧ Nat.Coprime x.1 x.2 ∧ Odd (x.1 + x.2)) = O₁ by
    ext ⟨a, b⟩; simp only [O₁, S, Finset.mem_filter]; tauto, h2]; ring

/-- Conditional fraction $(4 / \pi^2) / (6 / \pi^2) = 2 / 3$ of opposite-parity coprime pairs. -/
theorem oppositeParity_cond_fraction_eq_two_thirds :
    Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun x ↦
      Nat.Coprime x.1 x.2 ∧ Odd (x.1 + x.2)).card : ℝ) /
      (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun x ↦ Nat.Coprime x.1 x.2).card : ℝ))
      atTop (nhds (2 / 3)) := by
  have hlim := oppositeParityCoprimeDensity_square.div coprimeDensity_square
    (by positivity [Real.pi_pos])
  rw [show (4 / π ^ 2) / (6 / π ^ 2) = 2 / 3 by field_simp [Real.pi_ne_zero]; norm_num] at hlim
  refine hlim.congr' ?_; filter_upwards [eventually_ge_atTop 1] with N hN
  have hNp : (N : ℝ) ^ 2 ≠ 0 := (sq_pos_of_pos (Nat.cast_pos.mpr hN)).ne'
  dsimp only [Pi.div_def]; field_simp [hNp]

private noncomputable def diskSet (X : ℝ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 ⌊X⌋₊ ×ˢ Finset.Icc 1 ⌊X⌋₊).filter fun x ↦ (x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2 ≤ X ^ 2

private lemma mem_diskSet {X : ℝ} (hX : 0 ≤ X) {a b : ℕ} :
    (a, b) ∈ diskSet X ↔ 1 ≤ a ∧ 1 ≤ b ∧ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ X ^ 2 := by
  simp only [diskSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨fun ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hsq⟩ ↦ ⟨ha1, hb1, hsq⟩, fun ⟨ha1, hb1, hsq⟩ ↦ ?_⟩
  have hfl : ∀ k : ℕ, (k : ℝ) ^ 2 ≤ X ^ 2 → k ≤ ⌊X⌋₊ := fun k hk ↦ Nat.le_floor (by
    rw [← Real.sqrt_sq (Nat.cast_nonneg k), ← Real.sqrt_sq hX]; exact Real.sqrt_le_sqrt hk)
  exact ⟨⟨⟨ha1, hfl a (by nlinarith [sq_nonneg (b : ℝ)])⟩,
    ⟨hb1, hfl b (by nlinarith [sq_nonneg (a : ℝ)])⟩⟩, hsq⟩

private lemma dvd_sq_sum_le {d a b R : ℕ} (hd : 0 < d) :
    (d * a) ^ 2 + (d * b) ^ 2 ≤ R ^ 2 ↔ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ ((R : ℝ) / d) ^ 2 := by
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hd))]
  exact_mod_cast show (d * a) ^ 2 + (d * b) ^ 2 ≤ R ^ 2 ↔ (a ^ 2 + b ^ 2) * d ^ 2 ≤ R ^ 2 by
    rw [show (a ^ 2 + b ^ 2) * d ^ 2 = (d * a) ^ 2 + (d * b) ^ 2 by ring]

private lemma integral_sqrt_sub_sq {X : ℝ} (hX : 0 ≤ X) :
    ∫ t in (0 : ℝ)..X, √(X ^ 2 - t ^ 2) = (π / 4) * X ^ 2 := by
  have hi : ∫ u in (0 : ℝ)..1, √(1 - u ^ 2) = π / 4 := by
    have hneg : ∫ u in (-1 : ℝ)..0, √(1 - u ^ 2) = ∫ u in (0 : ℝ)..1, √(1 - u ^ 2) := by
      have hc := intervalIntegral.integral_comp_neg (fun u : ℝ ↦ √(1 - u ^ 2)) (a := (0 : ℝ))
        (b := 1); simp only [neg_zero] at hc
      rw [← hc]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring_nf
    have hadd : (∫ u in (-1 : ℝ)..0, √(1 - u ^ 2)) + ∫ u in (0 : ℝ)..1, √(1 - u ^ 2) =
        ∫ u in (-1 : ℝ)..1, √(1 - u ^ 2) := intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous fun u : ℝ ↦ √(1 - u ^ 2)).intervalIntegrable (-1) 0)
      ((by fun_prop : Continuous fun u : ℝ ↦ √(1 - u ^ 2)).intervalIntegrable 0 1)
    rw [integral_sqrt_one_sub_sq, hneg] at hadd; linarith
  rcases eq_or_lt_of_le hX with rfl | hXp; · simp
  have hcov := intervalIntegral.integral_comp_mul_left (fun t ↦ √(X ^ 2 - t ^ 2)) hXp.ne'
    (a := (0 : ℝ)) (b := 1); rw [mul_zero, mul_one, smul_eq_mul] at hcov
  have heq : ∫ u in (0 : ℝ)..1, √(X ^ 2 - (X * u) ^ 2) = X * ∫ u in (0 : ℝ)..1, √(1 - u ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun u _ ↦ by
      rw [show X ^ 2 - (X * u) ^ 2 = X ^ 2 * (1 - u ^ 2) by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq hX]
  rw [heq, hi] at hcov; field_simp [hXp.ne'] at hcov ⊢; linarith

private lemma diskCount_bound {X : ℝ} (hX : 0 ≤ X) :
    |((diskSet X).card : ℝ) - (π / 4) * X ^ 2| ≤ 3 * (X + 1) := by
  rcases lt_or_ge X 1 with hX1 | hX1
  · have hds : diskSet X = ∅ := by simp [diskSet, Nat.floor_eq_zero.mpr hX1]
    rw [hds, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg,
      abs_of_nonneg (by positivity [Real.pi_pos])]
    nlinarith [Real.pi_lt_four, sq_nonneg X, show X ^ 2 ≤ 1 by nlinarith]
  · set M := ⌊X⌋₊; let f : ℝ → ℝ := fun t ↦ √(X ^ 2 - t ^ 2)
    have hMX := Nat.floor_le hX; have hXM := Nat.lt_floor_add_one X
    have hf_cont : Continuous f := by fun_prop
    have hant : AntitoneOn f (Set.Icc 0 (0 + (M : ℝ))) :=
      fun s hs t _ hst ↦ Real.sqrt_le_sqrt (by nlinarith [hs.1])
    have him : Finset.Icc 1 M = (Finset.range M).image (· + 1) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨_, _⟩ ↦ ⟨i - 1, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩
    have hsum1 : ∑ i ∈ Finset.Icc 1 M, f i ≤ ∫ t in (0 : ℝ)..M, f t := by
      rw [him, Finset.sum_image (by simp)]
      simpa using hant.sum_le_integral (x₀ := (0 : ℝ)) (a := M)
    have hsum2 : ∫ t in (0 : ℝ)..M, f t ≤ ∑ i ∈ Finset.range M, f i := by
      simpa using hant.integral_le_sum (x₀ := (0 : ℝ)) (a := M)
    have hdc_eq : (diskSet X).card = ∑ a ∈ Finset.Icc 1 M, ⌊f a⌋₊ := by
      rw [diskSet, Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have haX : (a : ℝ) ≤ X := (Nat.cast_le.mpr (Finset.mem_Icc.mp ha).2).trans hMX
      have hnn : 0 ≤ X ^ 2 - (a : ℝ) ^ 2 := by nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
      rw [← Finset.card_filter, show (Finset.Icc 1 M).filter (fun b : ℕ ↦
          (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ X ^ 2) = Finset.Icc 1 ⌊f a⌋₊ by
        ext b; simp only [Finset.mem_filter, Finset.mem_Icc]; refine ⟨fun ⟨⟨hb1, _⟩, hsq⟩ ↦
          ⟨hb1, Nat.le_floor (Real.le_sqrt_of_sq_le (by linarith))⟩, fun ⟨hb1, hbfl⟩ ↦ ?_⟩
        have hbf := (Nat.cast_le.mpr hbfl).trans (Nat.floor_le (Real.sqrt_nonneg _))
        have hsq : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ X ^ 2 := by nlinarith [Real.sq_sqrt hnn]
        exact ⟨⟨hb1, Nat.le_floor ((sq_le_sq₀ (Nat.cast_nonneg b) hX).mp (by nlinarith))⟩, hsq⟩,
        Nat.card_Icc, Nat.add_sub_cancel]
    have hint_eq := integral_sqrt_sub_sq hX
    have hsplit : (∫ t in (0 : ℝ)..X, f t) =
        (∫ t in (0 : ℝ)..M, f t) + ∫ t in (M : ℝ)..X, f t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable 0 M) (hf_cont.intervalIntegrable M X)).symm
    have htail_nn : 0 ≤ ∫ t in (M : ℝ)..X, f t :=
      intervalIntegral.integral_nonneg hMX fun _ _ ↦ Real.sqrt_nonneg _
    have htail_le : ∫ t in (M : ℝ)..X, f t ≤ X := by
      have hle : ∫ t in (M : ℝ)..X, f t ≤ ∫ _t in (M : ℝ)..X, X :=
        intervalIntegral.integral_mono_on hMX (hf_cont.intervalIntegrable M X)
          (continuous_const.intervalIntegrable M X) fun t _ ↦
            (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hX)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle; nlinarith
    have hr : ∑ i ∈ Finset.range M, f (i : ℝ) ≤ f 0 + ∑ i ∈ Finset.Icc 1 M, f (i : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.range M)
        (t := insert 0 (Finset.Icc 1 M)) (fun i hi ↦ by
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc] at hi ⊢; omega)
        fun _ _ _ ↦ Real.sqrt_nonneg _).trans_eq (by
          rw [Finset.sum_insert (by simp), Nat.cast_zero])
    have hf0 : f 0 = X := by simp [f, Real.sqrt_sq hX]
    have hup : ((diskSet X).card : ℝ) ≤ (π / 4) * X ^ 2 := by
      rw [hdc_eq]; push_cast
      exact (Finset.sum_le_sum fun a _ ↦ Nat.floor_le (Real.sqrt_nonneg _)).trans (by linarith)
    have hlo : (π / 4) * X ^ 2 - 3 * X ≤ ((diskSet X).card : ℝ) := by
      rw [hdc_eq]; push_cast
      have hfl_lo : ∑ a ∈ Finset.Icc 1 M, f a - (M : ℝ) ≤ ∑ a ∈ Finset.Icc 1 M, (⌊f a⌋₊ : ℝ) := by
        rw [show (M : ℝ) = ∑ _a ∈ Finset.Icc 1 M, (1 : ℝ) by simp [Nat.card_Icc],
          ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun a _ ↦ by linarith [Nat.lt_floor_add_one (f a)]
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma quarterDisk_all_tendsto :
    Tendsto (fun R : ℕ ↦ (((Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter fun x ↦
      x.1 ^ 2 + x.2 ^ 2 ≤ R ^ 2 ∧ Nat.Coprime x.1 x.2).card : ℝ) / (R : ℝ) ^ 2)
      atTop (nhds ((π / 4) * (6 / π ^ 2))) := by
  let A (R : ℕ) := (Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter fun x ↦ x.1 ^ 2 + x.2 ^ 2 ≤ R ^ 2
  have hlim := moebius_density_filter_tendsto A
    (fun _ _ h ↦ Finset.mem_product.mp (Finset.mem_filter.mp h).1) (fun _ ↦ True)
    (6 / π ^ 2) (π / 4) 3 (by positivity [Real.pi_pos]) (by norm_num)
    (by simpa using ArithmeticFunction.hasSum_moebius_div_sq) (fun _ _ _ _ h ↦ (h trivial).elim)
    (fun R d hd1 _ _ ↦ by
      rw [show (((A R).filter fun x ↦ d ∣ x.1 ∧ d ∣ x.2).card : ℝ) =
          ((diskSet ((R : ℝ) / d)).card : ℝ) by
        refine congrArg Nat.cast (Finset.card_bij (fun x _ ↦ (d * x.1, d * x.2)) ?_ ?_ ?_ |>.symm)
        · intro ⟨a', b'⟩ h; obtain ⟨ha1, hb1, hsq⟩ := (mem_diskSet (by positivity)).mp h
          have hmul : (d * a') ^ 2 + (d * b') ^ 2 ≤ R ^ 2 := (dvd_sq_sum_le hd1).mpr hsq
          simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          exact ⟨⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, hmul⟩,
            ⟨a', rfl⟩, ⟨b', rfl⟩⟩
        · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; exact Prod.ext
            (Nat.mul_left_cancel hd1 (Prod.ext_iff.mp h).1)
            (Nat.mul_left_cancel hd1 (Prod.ext_iff.mp h).2)
        · intro ⟨a, b⟩ h
          simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
          obtain ⟨⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hsq⟩, ⟨a', rfl⟩, ⟨b', rfl⟩⟩ := h
          exact ⟨(a', b'), (mem_diskSet (by positivity)).mpr ⟨Nat.pos_of_ne_zero fun h0 ↦ by
            simp [h0] at ha1, Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hb1,
            (dvd_sq_sum_le hd1).mp hsq⟩, rfl⟩]
      exact diskCount_bound (by positivity))
  refine hlim.congr fun R ↦ ?_; rw [show (A R).filter (fun x ↦ Nat.Coprime x.1 x.2) =
    (Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter fun x ↦ x.1 ^ 2 + x.2 ^ 2 ≤ R ^ 2 ∧
    Nat.Coprime x.1 x.2 by ext ⟨a, b⟩; simp only [A, Finset.mem_filter]; tauto]

private lemma quarterDisk_odd_tendsto :
    Tendsto (fun R : ℕ ↦ (((Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter fun x ↦
      x.1 ^ 2 + x.2 ^ 2 ≤ R ^ 2 ∧ Nat.Coprime x.1 x.2 ∧ Odd x.1 ∧ Odd x.2).card : ℝ) /
      (R : ℝ) ^ 2) atTop (nhds ((π / 16) * (8 / π ^ 2))) := by
  let A (R : ℕ) := (Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter fun x ↦
    x.1 ^ 2 + x.2 ^ 2 ≤ R ^ 2 ∧ Odd x.1 ∧ Odd x.2
  have hlim := moebius_density_filter_tendsto A
    (fun _ _ h ↦ Finset.mem_product.mp (Finset.mem_filter.mp h).1) Odd (8 / π ^ 2) (π / 16) 10
    (by positivity [Real.pi_pos]) (by norm_num) oddMoebius_hasSum
    (fun R d _ _ hdo ↦ Finset.eq_empty_iff_forall_notMem.mpr fun ⟨a, b⟩ hx ↦ by
      simp only [A, Finset.mem_filter] at hx; exact hdo (hx.1.2.2.1.of_dvd_nat hx.2.1))
    (fun R d hd1 hdR hdo ↦ by
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
      let X : ℝ := (R : ℝ) / d; have hX1 : 1 ≤ X := (one_le_div hd_pos).mpr (Nat.cast_le.mpr hdR)
      have hodd_step : ∀ a, Odd a → d ∣ a → a = d * (2 * (a / d / 2) + 1) :=
        fun a ha ⟨a', ha'⟩ ↦ by
          subst ha'; obtain ⟨i, hi⟩ := (Nat.odd_mul.mp ha).2
          rw [Nat.mul_div_cancel_left _ hd1, hi]; congr 1; omega
      have hlo_c : (diskSet (X / 2)).card ≤ ((A R).filter fun x ↦ d ∣ x.1 ∧ d ∣ x.2).card := by
        refine Finset.card_le_card_of_injOn (fun u ↦ (d * (2 * u.1 - 1), d * (2 * u.2 - 1)))
          (fun ⟨u₁, u₂⟩ hu ↦ ?_) (fun _ _ _ _ h ↦ ?_)
        · obtain ⟨hu1, hu2, hsq0⟩ := (mem_diskSet (by positivity)).mp (Finset.mem_coe.mp hu)
          have hs : ∀ u : ℕ, ((2 * u - 1 : ℕ) : ℝ) ≤ 2 * u := fun u ↦ by
            exact_mod_cast Nat.sub_le _ 1
          have hmul : (d * (2 * u₁ - 1)) ^ 2 + (d * (2 * u₂ - 1)) ^ 2 ≤ R ^ 2 :=
            (dvd_sq_sum_le hd1).mpr (by dsimp only [X] at hsq0; nlinarith [hs u₁, hs u₂])
          simp only [Finset.mem_coe, A, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          exact ⟨⟨⟨⟨Nat.mul_pos hd1 (by omega), by nlinarith⟩, ⟨Nat.mul_pos hd1 (by omega),
            by nlinarith⟩⟩, hmul, Nat.odd_mul.mpr ⟨hdo, ⟨u₁ - 1, by omega⟩⟩,
            Nat.odd_mul.mpr ⟨hdo, ⟨u₂ - 1, by omega⟩⟩⟩, ⟨2 * u₁ - 1, rfl⟩, ⟨2 * u₂ - 1, rfl⟩⟩
        · have ha := Nat.mul_left_cancel hd1 (Prod.ext_iff.mp h).1
          have hb := Nat.mul_left_cancel hd1 (Prod.ext_iff.mp h).2; ext <;> omega
      have hhi_c : ((A R).filter fun x ↦ d ∣ x.1 ∧ d ∣ x.2).card ≤
          (diskSet (X / 2 + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun x ↦ (x.1 / d / 2 + 1, x.2 / d / 2 + 1))
          (fun ⟨a, b⟩ h ↦ ?_) (fun ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ h ↦ ?_)
        · simp only [Finset.mem_coe, A, Finset.mem_filter] at h
          obtain ⟨⟨_, hsq, hao, hbo⟩, hda, hdb⟩ := h
          have hsqX : ((2 * (a / d / 2) + 1 : ℕ) : ℝ) ^ 2 +
              ((2 * (b / d / 2) + 1 : ℕ) : ℝ) ^ 2 ≤ X ^ 2 := (dvd_sq_sum_le hd1).mp (by
            nth_rw 1 [hodd_step a hao hda, hodd_step b hbo hdb] at hsq; exact hsq)
          push_cast at hsqX; dsimp only
          have hs : ∀ t : ℕ, (2 * (t : ℝ) + 1) ^ 2 ≤ X ^ 2 → 2 * (t : ℝ) + 1 ≤ X := fun _ ht ↦
            (sq_le_sq₀ (by positivity) (by positivity)).mp ht
          have hax := hs (a / d / 2) (by nlinarith); have hbx := hs (b / d / 2) (by nlinarith)
          exact Finset.mem_coe.mpr ((mem_diskSet (by positivity)).mpr
            ⟨Nat.succ_pos _, Nat.succ_pos _, by push_cast; nlinarith⟩)
        · simp only [Finset.mem_coe, A, Finset.mem_filter] at h₁ h₂
          have hi : a₁ / d / 2 = a₂ / d / 2 := by
            have := (Prod.ext_iff.mp h).1; dsimp at this; omega
          have hj : b₁ / d / 2 = b₂ / d / 2 := by
            have := (Prod.ext_iff.mp h).2; dsimp at this; omega
          exact Prod.ext
            (by rw [hodd_step a₁ h₁.1.2.2.1 h₁.2.1, hodd_step a₂ h₂.1.2.2.1 h₂.2.1, hi])
            (by rw [hodd_step b₁ h₁.1.2.2.2 h₁.2.2, hodd_step b₂ h₂.1.2.2.2 h₂.2.2, hj])
      have hlo : ((diskSet (X / 2)).card : ℝ) ≤ _ := Nat.cast_le.mpr hlo_c
      have hhi : _ ≤ ((diskSet (X / 2 + 1)).card : ℝ) := Nat.cast_le.mpr hhi_c
      have hb1 := abs_le.mp (diskCount_bound (show 0 ≤ X / 2 by positivity))
      have hb2 := abs_le.mp (diskCount_bound (show 0 ≤ X / 2 + 1 by positivity))
      have hpi : π / 4 ≤ 1 := by linarith [Real.pi_lt_four]
      rw [show (π / 16) * X ^ 2 = (π / 4) * (X / 2) ^ 2 by ring]
      exact abs_le.mpr ⟨by linarith, by nlinarith [Real.pi_pos]⟩)
  refine hlim.congr fun R ↦ ?_; rw [show (A R).filter (fun x ↦ Nat.Coprime x.1 x.2) =
    (Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter fun x ↦ x.1 ^ 2 + x.2 ^ 2 ≤ R ^ 2 ∧
      Nat.Coprime x.1 x.2 ∧ Odd x.1 ∧ Odd x.2 by
        ext ⟨a, b⟩; simp only [A, Finset.mem_filter]; tauto]

/-- Quarter-disk opposite-parity coprime pair density $4 / \pi^2$. -/
theorem oppositeParityCoprimeDensity_quarterDisk :
    Tendsto (fun R : ℕ ↦ (((Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter fun x ↦
      x.1 ^ 2 + x.2 ^ 2 ≤ R ^ 2 ∧ Nat.Coprime x.1 x.2 ∧ Odd (x.1 + x.2)).card : ℝ) /
      ((π / 4) * (R : ℝ) ^ 2)) atTop (nhds (4 / π ^ 2)) := by
  have heq : ∀ R : ℕ, (((Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter fun x ↦
      x.1 ^ 2 + x.2 ^ 2 ≤ R ^ 2 ∧ Nat.Coprime x.1 x.2 ∧ Odd (x.1 + x.2)).card : ℝ) /
      ((π / 4) * (R : ℝ) ^ 2) =
      ((((Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter fun x ↦
          x.1 ^ 2 + x.2 ^ 2 ≤ R ^ 2 ∧ Nat.Coprime x.1 x.2).card : ℝ) / (R : ℝ) ^ 2 -
      (((Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter fun x ↦
          x.1 ^ 2 + x.2 ^ 2 ≤ R ^ 2 ∧ Nat.Coprime x.1 x.2 ∧ Odd x.1 ∧ Odd x.2).card : ℝ) /
        (R : ℝ) ^ 2) / (π / 4) := fun R ↦ by
    let D := (Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter fun x ↦ x.1 ^ 2 + x.2 ^ 2 ≤ R ^ 2
    have hF : ∀ (P : ℕ × ℕ → Prop) [DecidablePred P], D.filter P =
        (Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter fun x ↦ x.1 ^ 2 + x.2 ^ 2 ≤ R ^ 2 ∧ P x :=
      fun _ _ ↦ by ext ⟨a, b⟩; simp only [D, Finset.mem_filter]; tauto
    have hs := card_coprime_opp_sub D; rw [hF, hF, hF] at hs; rw [hs, sub_div]
    field_simp [Real.pi_ne_zero]
  simp_rw [heq]
  have hlim := (quarterDisk_all_tendsto.sub quarterDisk_odd_tendsto).div_const (π / 4)
  rwa [show ((π / 4) * (6 / π ^ 2) - (π / 16) * (8 / π ^ 2)) / (π / 4) = 4 / π ^ 2 by
    field_simp [Real.pi_ne_zero]; ring] at hlim

/-! ### 3. Classical Chaos Overlap for All `ε > 0` vs Rational-Ray Nuance -/

/-- Every irrational ray $\theta \in (\pi / 4, \pi / 2)$ hits infinitely many opposite-parity
coprime resonance stripes for every $\epsilon > 0$. -/
theorem classical_irrational_ray_infinitely_many_resonances (sys : TwoParticleSystem)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (π / 4) (π / 2)) (hirr : Irrational (Real.tan θ)) (N₀ : ℕ) :
    ∃ q p : ℕ, N₀ ≤ q ∧ q < p ∧ Nat.Coprime p q ∧ Odd (p + q) ∧
      inResonanceStripe sys.massDefect θ p q := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [Real.pi_pos, hθ.1]) (by linarith [Real.pi_pos, hθ.2])
  have htan : 1 < Real.tan θ := Real.tan_pi_div_four ▸ Real.strictMonoOn_tan
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩ hθ.1
  have hsc : Real.cos θ < Real.sin θ := by rwa [Real.tan_eq_sin_div_cos, one_lt_div hcos] at htan
  let F := Finset.Icc 1 (max N₀ 1) ×ˢ
    Finset.Icc 1 (Nat.ceil (((max N₀ 1 : ℝ) * Real.sin θ + 1) / Real.cos θ) + 1)
  let G := F.image fun x ↦ |(x.2 : ℝ) * Real.cos θ - (x.1 : ℝ) * Real.sin θ|
  have hGne : G.Nonempty := ⟨_, Finset.mem_image_of_mem _ (a := (1, 1)) (Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_max_right _ _⟩, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩)⟩
  have hGpos : 0 < G.min' hGne := (Finset.lt_min'_iff G hGne).mpr fun y hy ↦ by
    obtain ⟨⟨q₀, p₀⟩, hm, rfl⟩ := Finset.mem_image.mp hy
    have hq₀ : (0 : ℝ) < q₀ := Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_product.mp hm).1).1
    refine abs_pos.mpr fun h0 ↦ hirr.ne_rat ((p₀ : ℚ) / (q₀ : ℚ)) ?_
    dsimp at h0; push_cast; rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos.ne' hq₀.ne']; linarith
  let M : ℝ := min (√(2 * sys.massDefect)) (min (Real.sin θ - Real.cos θ) (min 1 (G.min' hGne)))
  let δ : ℝ := M / 2; have hM : 0 < M := by positivity [sys.massDefect_mem_Ioo.1]
  have h2δ : δ < M := half_lt_self hM; have hδp : 0 < δ := half_pos hM
  let η : ℝ := min (1 / 2) (δ / (4 * Real.cos θ)); have hη : 0 < η := by dsimp [η]; positivity
  let s : ℕ → ℝ := fun n ↦ (n : ℝ) * Real.tan θ + Real.tan θ / 2
  have hs_eq := (Real.isEquidistributedModOne_iff s).mp
    ((Real.isEquidistributedModOne_nat_mul_add_iff (Real.tan θ) (Real.tan θ / 2)).mpr hirr)
    0 η le_rfl hη ((min_le_left _ _).trans (by norm_num))
  obtain ⟨N, hN⟩ := (hs_eq.eventually (Ioi_mem_nhds (by linarith : 0 < η - 0))).exists
  have hcard : 0 < ((Finset.Icc 1 N).filter fun n ↦
      0 ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ η).card := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0
    rw [h0, Nat.cast_zero, zero_div] at hN; linarith
  obtain ⟨n, hn⟩ := Finset.card_pos.mp hcard; obtain ⟨_, hn_fr⟩ := Finset.mem_filter.mp hn
  have hs_pos : 0 < s n := by dsimp [s]; positivity [htan]
  let m : ℕ := ⌊s n⌋₊
  have hm_fr : s n - (m : ℝ) ≤ η ∧ 0 ≤ s n - (m : ℝ) := by
    rw [← show Int.fract (s n) = s n - m from by
      rw [Int.fract, show (⌊s n⌋ : ℝ) = m by
        exact_mod_cast (Int.natCast_floor_eq_floor hs_pos.le).symm]]
    exact ⟨hn_fr.2, Int.fract_nonneg _⟩
  let q_raw := 2 * n + 1; let p_raw := 2 * m
  have hraw : |(p_raw : ℝ) * Real.cos θ - (q_raw : ℝ) * Real.sin θ| < δ := by
    rw [show (p_raw : ℝ) * Real.cos θ - (q_raw : ℝ) * Real.sin θ = -2 * Real.cos θ * (s n - m) by
        dsimp [p_raw, q_raw, s]; push_cast; rw [Real.tan_eq_sin_div_cos]
        field_simp [hcos.ne']; ring,
      abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos hcos, abs_of_nonneg hm_fr.2]
    have := mul_le_mul_of_nonneg_left (hm_fr.1.trans (min_le_right _ _))
      (by positivity : 0 ≤ 2 * Real.cos θ)
    have : 2 * Real.cos θ * (δ / (4 * Real.cos θ)) = δ / 2 := by field_simp [hcos.ne']; ring
    linarith
  let d := Nat.gcd p_raw q_raw; let q := q_raw / d; let p := p_raw / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega : 0 < q_raw)
  have hd_odd : Odd d := (show Odd q_raw by exact ⟨n, rfl⟩).of_dvd_nat (Nat.gcd_dvd_right _ _)
  have hq_mul : d * q = q_raw := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hp_mul : d * p = p_raw := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hq_odd : Odd q := (show Odd q_raw by exact ⟨n, rfl⟩).of_dvd_nat ⟨d, by linarith⟩
  have hp_even : Even p := even_iff_two_dvd.mpr ((Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦
    Nat.not_even_iff_odd.mpr hd_odd (even_iff_two_dvd.mpr h)).dvd_of_dvd_mul_left ⟨m, hp_mul⟩)
  have hdiv_le : |(p : ℝ) * Real.cos θ - (q : ℝ) * Real.sin θ| < δ := by
    refine lt_of_le_of_lt
      (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hd_pos : (1 : ℝ) ≤ d)) ?_
    rw [← abs_of_pos (Nat.cast_pos.mpr hd_pos : (0 : ℝ) < d), ← abs_mul,
      show (d : ℝ) * ((p : ℝ) * Real.cos θ - (q : ℝ) * Real.sin θ) =
        (p_raw : ℝ) * Real.cos θ - (q_raw : ℝ) * Real.sin θ by
        rw [← hq_mul, ← hp_mul]; push_cast; ring]
    exact hraw
  have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hq_odd
  have hqp : q < p := Nat.cast_lt.mp ((mul_lt_mul_iff_left₀ hcos).mp (by
    nlinarith [(abs_lt.mp hdiv_le).1, h2δ.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      show (1 : ℝ) ≤ q by exact_mod_cast hq_pos] : (q : ℝ) * Real.cos θ < p * Real.cos θ))
  have hN₀ : N₀ ≤ q := by
    by_contra hlt; push Not at hlt
    have hp1 : (p : ℝ) * Real.cos θ < (q : ℝ) * Real.sin θ + 1 := by
      linarith [(abs_lt.mp hdiv_le).2,
        h2δ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))]
    have hq_le : (q : ℝ) ≤ (max N₀ 1 : ℕ) := by exact_mod_cast (by omega : q ≤ max N₀ 1)
    have hp_bd : (p : ℝ) ≤ ((max N₀ 1 : ℝ) * Real.sin θ + 1) / Real.cos θ := by
      push_cast at hq_le; rw [le_div_iff₀ hcos]; nlinarith [hsin]
    exact absurd hdiv_le (not_lt.mpr ((h2δ.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))).le.trans (Finset.min'_le G _
      (Finset.mem_image_of_mem _ (a := (q, p)) (Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hq_pos, by omega⟩, Finset.mem_Icc.mpr ⟨by omega,
          (Nat.cast_le.mp (hp_bd.trans (Nat.le_ceil _))).trans (Nat.le_add_right _ 1)⟩⟩)))))
  exact ⟨q, p, hN₀, hqp, Nat.coprime_div_gcd_div_gcd hd_pos, hp_even.add_odd hq_odd,
    by rw [inResonanceStripe_def]; exact hdiv_le.trans (h2δ.trans_le (min_le_left _ _))⟩

/-- Classical Chirikov overlap: every irrational ray $\theta \in (\pi / 4, \pi / 2)$ lies in at
least two distinct opposite-parity coprime resonance stripes for every $\epsilon > 0$. -/
theorem classical_irrational_ray_overlap (sys : TwoParticleSystem)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (π / 4) (π / 2)) (hirr : Irrational (Real.tan θ)) :
    ∃ q₁ p₁ q₂ p₂ : ℕ, (q₁, p₁) ≠ (q₂, p₂) ∧
      q₁ < p₁ ∧ Nat.Coprime p₁ q₁ ∧ Odd (p₁ + q₁) ∧ inResonanceStripe sys.massDefect θ p₁ q₁ ∧
      q₂ < p₂ ∧ Nat.Coprime p₂ q₂ ∧ Odd (p₂ + q₂) ∧ inResonanceStripe sys.massDefect θ p₂ q₂ := by
  obtain ⟨q₁, p₁, _, h1⟩ := classical_irrational_ray_infinitely_many_resonances sys hθ hirr 1
  obtain ⟨q₂, p₂, _, h2⟩ :=
    classical_irrational_ray_infinitely_many_resonances sys hθ hirr (q₁ + 1)
  exact ⟨q₁, p₁, q₂, p₂, fun h ↦ by cases h; omega,
    h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩

/-- Rational-ray uniqueness: if $\tan\theta = a / b$ for $\theta \in (0, \pi/2)$ with coprime
$a, b \in \mathbb{N}$ ($0 < b$) and $\sqrt{2\epsilon} < 1 / \sqrt{a^2 + b^2}$, any coprime
$(q, p)$ in the stripe equals $(b, a)$. -/
theorem classical_rational_ray_at_most_one_resonance {ε θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2))
    {a b : ℕ} (hb : 0 < b) (hcab : Nat.Coprime a b)
    (htan : Real.tan θ = (a : ℝ) / b)
    (hε : Real.sqrt (2 * ε) < 1 / Real.sqrt ((a : ℝ) ^ 2 + b ^ 2)) {q p : ℕ}
    (hcop : Nat.Coprime p q) (hstr : inResonanceStripe ε θ p q) : (q, p) = (b, a) := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
  have hr : 0 < √((a : ℝ) ^ 2 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsin_eq : Real.sin θ = ((a : ℝ) / b) * Real.cos θ := by
    rw [← htan, Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos.ne']
  have hcos_val : Real.cos θ = (b : ℝ) / √((a : ℝ) ^ 2 + b ^ 2) := by
    have h1 := Real.cos_sq_add_sin_sq θ; rw [hsin_eq, mul_pow, div_pow] at h1
    rw [← Real.sqrt_sq hcos.le, show Real.cos θ ^ 2 = (b : ℝ) ^ 2 / ((a : ℝ) ^ 2 + b ^ 2) by
        field_simp [(Nat.cast_pos.mpr hb).ne'] at h1 ⊢; linarith,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hsin_val : Real.sin θ = (a : ℝ) / √((a : ℝ) ^ 2 + b ^ 2) := by
    rw [hsin_eq, hcos_val]; field_simp [(Nat.cast_pos.mpr hb).ne']
  have ha : 0 < a := by
    have ha_r : (0 : ℝ) < a := by
      have hsr := mul_pos hsin hr
      rw [hsin_val, div_mul_cancel₀ _ hr.ne'] at hsr
      exact hsr
    exact Nat.cast_pos.mp ha_r
  by_contra hne
  have hneq : (p : ℤ) * b ≠ (q : ℤ) * a := fun heq ↦ hne (by
    have h1 : p ∣ q * a := ⟨b, by exact_mod_cast (by linarith : (q : ℤ) * a = p * b)⟩
    have h2 : a ∣ b * p := ⟨q, by exact_mod_cast (by linarith : (b : ℤ) * p = a * q)⟩
    have hpa := Nat.dvd_antisymm (hcop.dvd_of_dvd_mul_left h1) (hcab.dvd_of_dvd_mul_left h2)
    exact Prod.ext (by nlinarith) hpa)
  have hge1 : (1 : ℝ) ≤ ((|((p : ℤ) * b - (q : ℤ) * a : ℤ)| : ℤ) : ℝ) := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hneq)
  simp only [inResonanceStripe_def, Int.cast_natCast] at hstr
  rw [hcos_val, hsin_val, show (p : ℝ) * ((b : ℝ) / √((a : ℝ) ^ 2 + b ^ 2)) -
      (q : ℝ) * ((a : ℝ) / √((a : ℝ) ^ 2 + b ^ 2)) =
      (((p : ℤ) * b - (q : ℤ) * a : ℤ) : ℝ) / √((a : ℝ) ^ 2 + b ^ 2) by push_cast; ring,
    abs_div, abs_of_pos hr, ← Int.cast_abs] at hstr
  linarith [div_le_div_of_nonneg_right hge1 hr.le]

/-- Same-parity rational ray (`Even (a + b)`): zero opposite-parity coprime resonances. -/
theorem classical_rational_ray_zero_resonances_of_even {ε θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2))
    {a b : ℕ} (hb : 0 < b) (hcab : Nat.Coprime a b) (hev : Even (a + b))
    (htan : Real.tan θ = (a : ℝ) / b)
    (hε : Real.sqrt (2 * ε) < 1 / Real.sqrt ((a : ℝ) ^ 2 + b ^ 2))
    {q p : ℕ} (hcop : Nat.Coprime p q) (hodd : Odd (p + q)) :
    ¬ inResonanceStripe ε θ p q := fun hstr ↦ by
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp
    (classical_rational_ray_at_most_one_resonance hθ hb hcab htan hε hcop hstr)
  exact (Nat.not_odd_iff_even.mpr hev) hodd

/-- Opposite-parity rational ray (`Odd (a + b)`): unique opposite-parity coprime resonance. -/
theorem classical_rational_ray_unique_resonance_of_odd {ε θ : ℝ} (hεp : 0 < ε)
    (hθ : θ ∈ Set.Ioo 0 (π / 2)) {a b : ℕ} (hb : 0 < b) (hba : b < a) (hcab : Nat.Coprime a b)
    (hodd : Odd (a + b)) (htan : Real.tan θ = (a : ℝ) / b)
    (hε : Real.sqrt (2 * ε) < 1 / Real.sqrt ((a : ℝ) ^ 2 + b ^ 2)) :
    ∃! qp : ℕ × ℕ, qp.1 < qp.2 ∧ Nat.Coprime qp.2 qp.1 ∧ Odd (qp.2 + qp.1) ∧
      inResonanceStripe ε θ qp.2 qp.1 := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  refine ⟨(b, a), ⟨hba, hcab, hodd, ?_⟩, fun ⟨q, p⟩ h ↦
    classical_rational_ray_at_most_one_resonance hθ hb hcab htan hε h.2.1 h.2.2.2⟩
  simp only [inResonanceStripe_def, Int.cast_natCast]
  rw [show ((a : ℝ) * Real.cos θ - (b : ℝ) * Real.sin θ) = 0 by
    rw [show Real.sin θ = ((a : ℝ) / b) * Real.cos θ by
      rw [← htan, Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos.ne']]
    field_simp [(Nat.cast_pos.mpr hb).ne']; ring, abs_zero]
  exact Real.sqrt_pos.mpr (by positivity)

/-! ### 4. Quantum Exclusion and Chirikov Chaos Thresholds -/

/-- Quantum cutoff radius $r_{\mathrm{quant}} = 2^{1/4}\epsilon^{1/4}\sqrt{\bar{n}/m_{\min}}$. -/
noncomputable def quantumCutoffRadius (sys : TwoParticleSystem) (nbar mMin : ℝ) : ℝ :=
  (2 : ℝ) ^ ((1 : ℝ) / 4) * sys.massDefect ^ ((1 : ℝ) / 4) * Real.sqrt nbar / Real.sqrt mMin
/-- Definitional formula for `quantumCutoffRadius`. -/
lemma quantumCutoffRadius_def (sys : TwoParticleSystem) (nbar mMin : ℝ) :
    quantumCutoffRadius sys nbar mMin = (2 : ℝ) ^ ((1 : ℝ) / 4) *
      sys.massDefect ^ ((1 : ℝ) / 4) * Real.sqrt nbar / Real.sqrt mMin := by rfl

/-- Quantum post-selection criterion: $m_{\min} \le m_{\max}(p, q, \bar{n})$ iff
$\sqrt{p^2 + q^2} \le r_{\mathrm{quant}}$. -/
theorem quantumResonanceSurvives_iff_radius (sys : TwoParticleSystem) {p q : ℤ}
    (hpq : p ^ 2 + q ^ 2 ≠ 0) {nbar mMin : ℝ} (hnbar : 0 < nbar) (hmMin : 0 < mMin) :
    mMin ≤ quantumResonanceWidth sys p q nbar ↔
      Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) ≤ quantumCutoffRadius sys nbar mMin := by
  have hd := sq_add_pos hpq
  have hrc : 0 ≤ quantumCutoffRadius sys nbar mMin := by
    rw [quantumCutoffRadius_def]; positivity [sys.massDefect_mem_Ioo.1]
  have hsq : quantumCutoffRadius sys nbar mMin ^ 2 = √sys.massDefect * √2 * nbar / mMin := by
    rw [quantumCutoffRadius_def, div_pow, mul_pow, mul_pow, Real.sq_sqrt hnbar.le,
      Real.sq_sqrt hmMin.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_mul sys.massDefect_mem_Ioo.1.le]; norm_num; ring
  rw [quantumResonanceWidth_def, div_mul_eq_mul_div, le_div_iff₀ hd, ← le_div_iff₀' hmMin,
    ← sq_le_sq₀ (Real.sqrt_nonneg _) hrc, Real.sq_sqrt hd.le, hsq]

/-- Finiteness of quantum-post-selected resonances at fixed $(\bar{n}, m_{\min})$. -/
theorem quantumSurvivingResonances_finite (sys : TwoParticleSystem) {nbar mMin : ℝ}
    (hnbar : 0 < nbar) (hmMin : 0 < mMin) :
    ({qp : ℕ × ℕ | mMin ≤ quantumResonanceWidth sys qp.2 qp.1 nbar}).Finite := by
  set R := ⌊quantumCutoffRadius sys nbar mMin⌋₊
  refine ((Finset.Icc 0 R ×ˢ Finset.Icc 0 R).finite_toSet).subset fun ⟨q, p⟩ h ↦ ?_
  have hpq : (p : ℤ) ^ 2 + (q : ℤ) ^ 2 ≠ 0 := fun h0 ↦ by
    simp only [Set.mem_ofPred_eq, quantumResonanceWidth_def] at h
    have h0r : ((p : ℤ) : ℝ) ^ 2 + ((q : ℤ) : ℝ) ^ 2 = 0 := by exact_mod_cast h0
    rw [h0r, div_zero, zero_mul] at h; linarith
  have hr := (quantumResonanceSurvives_iff_radius sys hpq hnbar hmMin).mp h
  have hle : ∀ n : ℕ, (n : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 + (q : ℝ) ^ 2 → n ≤ R := fun n hn ↦ Nat.le_floor
    ((Real.sqrt_sq (Nat.cast_nonneg n)).symm.le.trans ((Real.sqrt_le_sqrt hn).trans hr))
  exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hle q
    (le_add_of_nonneg_left (sq_nonneg _))⟩, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hle p
    (le_add_of_nonneg_right (sq_nonneg _))⟩⟩)

/-- First-resonance threshold $\epsilon_{\mathrm{first}} = m_{\min}^2 / (2\bar{n}^2)$. -/
noncomputable def firstResonanceThreshold (nbar mMin : ℝ) : ℝ := mMin ^ 2 / (2 * nbar ^ 2)
/-- Definitional formula for `firstResonanceThreshold`. -/
lemma firstResonanceThreshold_def (nbar mMin : ℝ) :
    firstResonanceThreshold nbar mMin = mMin ^ 2 / (2 * nbar ^ 2) := by rfl

private lemma sqrt_firstResonance_eq {nbar mMin : ℝ} (hnbar : 0 < nbar) (hmMin : 0 < mMin) :
    √(firstResonanceThreshold nbar mMin) * √2 * nbar = mMin := by
  rw [firstResonanceThreshold_def, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hmMin.le,
    Real.sqrt_mul zero_le_two, Real.sqrt_sq hnbar.le]
  field_simp [hnbar.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']

/-- Below $\epsilon_{\mathrm{first}}$, no resonance $(p, q)$ ($p \ge 1, q \ge 0$) survives. -/
theorem no_valid_resonance_below_firstResonanceThreshold (sys : TwoParticleSystem)
    {nbar mMin : ℝ} (hnbar : 0 < nbar) (hmMin : 0 < mMin)
    (hlt : sys.massDefect < firstResonanceThreshold nbar mMin)
    {p q : ℤ} (hp : 1 ≤ p) (hq : 0 ≤ q) : quantumResonanceWidth sys p q nbar < mMin := by
  have hden : (1 : ℝ) ≤ (p : ℝ) ^ 2 + (q : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith [show (1 : ℝ) ≤ p by exact_mod_cast hp]
  rw [quantumResonanceWidth_def]
  calc √sys.massDefect * √2 / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * nbar
      ≤ √sys.massDefect * √2 * nbar :=
        mul_le_mul_of_nonneg_right (div_le_self (by positivity) hden) hnbar.le
    _ < √(firstResonanceThreshold nbar mMin) * √2 * nbar := by
        gcongr; exact sys.massDefect_mem_Ioo.1.le
    _ = mMin := sqrt_firstResonance_eq hnbar hmMin

/-- Above $\epsilon_{\mathrm{first}}$, the $1\!:\!0$ resonance survives. -/
theorem one_zero_resonance_above_firstResonanceThreshold (sys : TwoParticleSystem)
    {nbar mMin : ℝ} (hnbar : 0 < nbar) (hmMin : 0 < mMin)
    (hle : firstResonanceThreshold nbar mMin ≤ sys.massDefect) :
    mMin ≤ quantumResonanceWidth sys 1 0 nbar := by
  rw [quantumResonanceWidth_def]; norm_num
  calc mMin = √(firstResonanceThreshold nbar mMin) * √2 * nbar :=
        (sqrt_firstResonance_eq hnbar hmMin).symm
    _ ≤ √sys.massDefect * √2 * nbar := by gcongr

/-- Quantum Chirikov chaos threshold
$\epsilon_{\mathrm{no\;gaps}} = \frac{\pi^{8/3}}{32} \frac{m_{\min}^{2/3}}{\bar{n}^{2/3}}$. -/
noncomputable def quantumChaosThreshold (nbar mMin : ℝ) : ℝ :=
  π ^ ((8 : ℝ) / 3) / 32 * mMin ^ ((2 : ℝ) / 3) / nbar ^ ((2 : ℝ) / 3)
/-- Definitional formula for `quantumChaosThreshold`. -/
lemma quantumChaosThreshold_def (nbar mMin : ℝ) : quantumChaosThreshold nbar mMin =
    π ^ ((8 : ℝ) / 3) / 32 * mMin ^ ((2 : ℝ) / 3) / nbar ^ ((2 : ℝ) / 3) := by rfl

private lemma area_rpow43_iff {ε nbar mMin k₂ b e₁ e₂ e₃ : ℝ} (hε : 0 < ε) (hn : 0 < nbar)
    (hm : 0 < mMin) (hk : k₂ * (4 / 3) = e₁) (hb : b * (4 / 3) = e₂) :
    (2 : ℝ) ^ k₂ * ε ^ ((3 : ℝ) / 4) * nbar ^ b / (π ^ (2 : ℝ) * mMin ^ e₃) ≥ 1 ↔
      π ^ ((8 : ℝ) / 3) / (2 : ℝ) ^ e₁ * mMin ^ (e₃ * (4 / 3)) / nbar ^ e₂ ≤ ε := by
  have hX : 0 < (2 : ℝ) ^ k₂ * ε ^ ((3 : ℝ) / 4) * nbar ^ b / (π ^ (2 : ℝ) * mMin ^ e₃) := by
    positivity [Real.pi_pos]
  have hr := (Real.rpow_le_rpow_iff zero_le_one hX.le (by norm_num : (0 : ℝ) < 4 / 3)).symm
  rw [Real.one_rpow] at hr
  have heq : ((2 : ℝ) ^ k₂ * ε ^ ((3 : ℝ) / 4) * nbar ^ b / (π ^ (2 : ℝ) * mMin ^ e₃)) ^
      ((4 : ℝ) / 3) = ε / (π ^ ((8 : ℝ) / 3) / (2 : ℝ) ^ e₁ * mMin ^ (e₃ * (4 / 3)) /
      nbar ^ e₂) := by
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two,
      ← Real.rpow_mul hε.le, ← Real.rpow_mul hn.le, ← Real.rpow_mul Real.pi_pos.le,
      ← Real.rpow_mul hm.le, hk, hb]; norm_num; field_simp [Real.pi_ne_zero]
  rw [ge_iff_le, hr, heq, le_div_iff₀ (by positivity [Real.pi_pos]), one_mul]

/-- Exact Chirikov area criterion equivalence: $(4 / \pi^2) \Delta r \, r_{\mathrm{quant}} \ge 1
\iff \epsilon_{\mathrm{no\;gaps}} \le \epsilon$. -/
theorem chirikovAreaCriterion_iff_quantumChaosThreshold (sys : TwoParticleSystem)
    {nbar mMin : ℝ} (hnbar : 0 < nbar) (hmMin : 0 < mMin) :
    (4 / π ^ 2) * stripeWidth sys * quantumCutoffRadius sys nbar mMin ≥ 1 ↔
      quantumChaosThreshold nbar mMin ≤ sys.massDefect := by
  have hε := sys.massDefect_mem_Ioo.1
  rw [stripeWidth_def, quantumCutoffRadius_def, quantumChaosThreshold_def, Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, show (4 / π ^ 2) * ((2 : ℝ) ^ ((3 : ℝ) / 2) *
      sys.massDefect ^ ((1 : ℝ) / 2)) * ((2 : ℝ) ^ ((1 : ℝ) / 4) * sys.massDefect ^ ((1 : ℝ) / 4)
      * nbar ^ ((1 : ℝ) / 2) / mMin ^ ((1 : ℝ) / 2)) = (2 : ℝ) ^ ((15 : ℝ) / 4) *
      sys.massDefect ^ ((3 : ℝ) / 4) * nbar ^ ((1 : ℝ) / 2) /
      (π ^ (2 : ℝ) * mMin ^ ((1 : ℝ) / 2)) by
      calc _ = ((2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ ((1 : ℝ) / 4)) *
            (sys.massDefect ^ ((1 : ℝ) / 2) * sys.massDefect ^ ((1 : ℝ) / 4)) *
            nbar ^ ((1 : ℝ) / 2) / (π ^ (2 : ℝ) * mMin ^ ((1 : ℝ) / 2)) := by norm_num; ring
        _ = _ := by
          rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two, ← Real.rpow_add hε]
          norm_num,
    show π ^ ((8 : ℝ) / 3) / 32 * mMin ^ ((2 : ℝ) / 3) / nbar ^ ((2 : ℝ) / 3) =
      π ^ ((8 : ℝ) / 3) / (2 : ℝ) ^ (5 : ℝ) * mMin ^ (((1 : ℝ) / 2) * (4 / 3)) /
      nbar ^ ((2 : ℝ) / 3) by norm_num]
  exact area_rpow43_iff hε hnbar hmMin (by norm_num) (by norm_num)

/-- Energy-form identity for `quantumChaosThreshold` with $\bar{n} = \sqrt{\bar{E} / T_0}$. -/
theorem quantumChaosThreshold_energy_form (sys : TwoParticleSystem) {Ebar mMin : ℝ}
    (hEbar : 0 < Ebar) : let nbar := Real.sqrt (Ebar / sys.energyScale)
    quantumChaosThreshold nbar mMin =
      π ^ ((10 : ℝ) / 3) / (32 * (2 : ℝ) ^ ((1 : ℝ) / 3)) * mMin ^ ((2 : ℝ) / 3) *
        (sys.hbar ^ 2 / (sys.reducedMass * Ebar * sys.boxLength ^ 2)) ^ ((1 : ℝ) / 3) := by
  have hh := sys.hbar_pos; have hM := sys.reducedMass_pos; have hL := sys.boxLength_pos
  have hn : √(Ebar / sys.energyScale) ^ ((2 : ℝ) / 3) =
      (2 * sys.reducedMass * Ebar * sys.boxLength ^ 2 / (sys.hbar ^ 2 * π ^ 2)) ^ ((1 : ℝ) / 3) :=
    by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (div_pos hEbar sys.energyScale_pos).le,
         show ((1 : ℝ) / 2) * (2 / 3) = 1 / 3 by norm_num, sys.energyScale_def]
       congr 1; field_simp [hh.ne', Real.pi_ne_zero]
  have hinv : (√(Ebar / sys.energyScale) ^ ((2 : ℝ) / 3))⁻¹ = (π ^ ((2 : ℝ) / 3) /
      (2 : ℝ) ^ ((1 : ℝ) / 3)) *
      (sys.hbar ^ 2 / (sys.reducedMass * Ebar * sys.boxLength ^ 2)) ^ ((1 : ℝ) / 3) := by
    rw [hn, ← Real.inv_rpow (by positivity),
      show (2 * sys.reducedMass * Ebar * sys.boxLength ^ 2 / (sys.hbar ^ 2 * π ^ 2))⁻¹ =
        (π ^ (2 : ℝ) / 2) * (sys.hbar ^ 2 / (sys.reducedMass * Ebar * sys.boxLength ^ 2)) by
        norm_num; field_simp, Real.mul_rpow (by positivity) (by positivity),
      Real.div_rpow (by positivity) zero_le_two, ← Real.rpow_mul Real.pi_pos.le]; norm_num
  dsimp only; rw [quantumChaosThreshold_def, div_eq_mul_inv, hinv]
  calc _ = (π ^ ((8 : ℝ) / 3) * π ^ ((2 : ℝ) / 3)) / (32 * (2 : ℝ) ^ ((1 : ℝ) / 3)) *
        mMin ^ ((2 : ℝ) / 3) * (sys.hbar ^ 2 / (sys.reducedMass * Ebar * sys.boxLength ^ 2)) ^
          ((1 : ℝ) / 3) := by ring
    _ = _ := by rw [← Real.rpow_add Real.pi_pos]; norm_num

/-- Classical limit $\hbar \to 0^+$: the quantum Chirikov threshold tends to $0$. -/
theorem quantumChaosThreshold_tendsto_zero_hbar (sys : TwoParticleSystem)
    {Ebar mMin : ℝ} (hEbar : 0 < Ebar) :
    let sysH : ℝ → TwoParticleSystem := fun h ↦ if hh : 0 < h then ⟨sys.mass1, sys.mass2,
      sys.boxLength, h, sys.mass1_pos, sys.mass1_lt_mass2, sys.boxLength_pos, hh⟩ else sys
    Tendsto (fun h ↦ quantumChaosThreshold (Real.sqrt (Ebar / (sysH h).energyScale)) mMin)
      (𝓝[>] 0) (nhds 0) := by
  intro sysH; let C := π ^ ((10 : ℝ) / 3) / (32 * (2 : ℝ) ^ ((1 : ℝ) / 3)) * mMin ^ ((2 : ℝ) / 3)
  let D := sys.reducedMass * Ebar * sys.boxLength ^ 2
  have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, quantumChaosThreshold (√(Ebar / (sysH h).energyScale)) mMin =
      C * (h ^ 2 / D) ^ ((1 : ℝ) / 3) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h); simp only [sysH, hh, ↓reduceDIte]
    rw [quantumChaosThreshold_energy_form _ hEbar, TwoParticleSystem.reducedMass_def,
      ← TwoParticleSystem.reducedMass_def sys]
  have h0 : Tendsto (fun h : ℝ ↦ h ^ 2 / D) (𝓝[>] 0) (nhds 0) := by
    simpa using ((continuous_pow 2 |>.div_const D).tendsto 0).mono_left nhdsWithin_le_nhds
  exact (by simpa [Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0)] using
    ((Real.continuous_rpow_const (q := (1 : ℝ) / 3)).tendsto 0 |>.comp h0).const_mul C :
    Tendsto (fun h : ℝ ↦ C * (h ^ 2 / D) ^ ((1 : ℝ) / 3)) (𝓝[>] 0) (nhds 0)).congr'
    (hev.mono fun _ h ↦ h.symm)

/-- Classical limit $\hbar \to 0^+$: the quantum cutoff radius diverges to $+\infty$. -/
theorem quantumCutoffRadius_tendsto_top_hbar (sys : TwoParticleSystem)
    {Ebar mMin : ℝ} (hEbar : 0 < Ebar) (hmMin : 0 < mMin) :
    let sysH : ℝ → TwoParticleSystem := fun h ↦ if hh : 0 < h then ⟨sys.mass1, sys.mass2,
      sys.boxLength, h, sys.mass1_pos, sys.mass1_lt_mass2, sys.boxLength_pos, hh⟩ else sys
    Tendsto (fun h ↦
      quantumCutoffRadius (sysH h) (Real.sqrt (Ebar / (sysH h).energyScale)) mMin)
      (𝓝[>] 0) atTop := by
  intro sysH
  let K := (2 : ℝ) ^ ((1 : ℝ) / 4) * sys.massDefect ^ ((1 : ℝ) / 4) / √mMin *
    (2 * sys.reducedMass * Ebar * sys.boxLength ^ 2 / π ^ 2) ^ ((1 : ℝ) / 4)
  have hK : 0 < K := by
    dsimp [K]; positivity [sys.massDefect_mem_Ioo.1, sys.reducedMass_pos, sys.boxLength_pos,
      Real.pi_pos]
  have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, quantumCutoffRadius (sysH h)
      (√(Ebar / (sysH h).energyScale)) mMin = K * (√h)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h); simp only [sysH, hh, ↓reduceDIte]
    rw [quantumCutoffRadius_def, TwoParticleSystem.massDefect_def,
      ← TwoParticleSystem.massDefect_def sys, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (div_pos hEbar (TwoParticleSystem.energyScale_pos _)).le,
      TwoParticleSystem.energyScale_def, TwoParticleSystem.reducedMass_def,
      ← TwoParticleSystem.reducedMass_def sys, show Ebar / (h ^ 2 * π ^ 2 /
        (2 * sys.reducedMass * sys.boxLength ^ 2)) = (2 * sys.reducedMass * Ebar *
        sys.boxLength ^ 2 / π ^ 2) * (h ^ 2)⁻¹ by field_simp [hh.ne', Real.pi_ne_zero],
      Real.mul_rpow (by positivity [sys.reducedMass_pos, sys.boxLength_pos, Real.pi_pos, hEbar])
        (by positivity [hh]), show ((h ^ 2)⁻¹) ^ ((1 : ℝ) / 2 * (1 / 2)) = (√h)⁻¹ by
        rw [Real.inv_rpow (sq_nonneg h), ← Real.rpow_natCast, ← Real.rpow_mul hh.le,
          Real.sqrt_eq_rpow]; norm_num]
    dsimp [K]; ring
  have hinv : Tendsto (fun h : ℝ ↦ (√h)⁻¹) (𝓝[>] 0) atTop :=
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Real.sqrt
      (by simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun _ h ↦ Real.sqrt_pos.mpr h)).inv_tendsto_nhdsGT_zero
  exact (hinv.const_mul_atTop hK).congr' (hev.mono fun _ h ↦ h.symm)

/-- Many-body thermalization scaling relating $\bar{n}^{-2/3}$ to
$(\hbar^2 n_{\mathrm{1D}}^2 / (M_0 k_{\mathrm{B}} T))^{1/3}$. -/
theorem manyBodyThermalizationScaling {hbar M₀ L kB T nbar mMin : ℝ}
    (hh : 0 < hbar) (hM₀ : 0 < M₀) (hL : 0 < L) (hkB : 0 < kB) (hT : 0 < T) (hn : 0 < nbar)
    (hBT : kB * T = hbar ^ 2 * nbar ^ 2 / (M₀ * L ^ 2)) : let n1D := 1 / L
    nbar ^ (-(2 : ℝ) / 3) = (hbar ^ 2 * n1D ^ 2 / (M₀ * kB * T)) ^ ((1 : ℝ) / 3) ∧
      quantumChaosThreshold nbar mMin = (π ^ ((8 : ℝ) / 3) / 32 * mMin ^ ((2 : ℝ) / 3)) *
        (hbar ^ 2 * n1D ^ 2 / (M₀ * kB * T)) ^ ((1 : ℝ) / 3) := by
  have hsq : nbar ^ (2 : ℝ) = (hbar ^ 2 * (1 / L) ^ 2 / (M₀ * kB * T))⁻¹ := by
    norm_num; field_simp [hh.ne', hM₀.ne', hL.ne', hkB.ne', hT.ne'] at hBT ⊢; linarith
  have hrpow : nbar ^ (-(2 : ℝ) / 3) = (hbar ^ 2 * (1 / L) ^ 2 / (M₀ * kB * T)) ^ ((1 : ℝ) / 3) :=
    by rw [show -(2 : ℝ) / 3 = (2 : ℝ) * (-(1 : ℝ) / 3) by norm_num, Real.rpow_mul hn.le, hsq,
         show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by norm_num, Real.rpow_neg (by positivity),
         Real.inv_rpow (by positivity), inv_inv]
  exact ⟨hrpow, by rw [quantumChaosThreshold_def, div_eq_mul_inv, show (nbar ^ ((2 : ℝ) / 3))⁻¹ =
    nbar ^ (-(2 : ℝ) / 3) by rw [← Real.rpow_neg hn.le, neg_div], hrpow]⟩

/-! ### 5. Numerical Evaluations, Coprime Pairs, and Joint Non-Vacuity Checks -/

/-- Numerical evaluation of `quantumChaosThreshold` at $\bar{n} = 44.5$, $m_{\min} = 0.5$,
showing it lies in $(0.03, 0.04)$ and is distinct from $0.7$. -/
theorem line585_threshold_eval_lt : 0.03 < quantumChaosThreshold 44.5 0.5 ∧
    quantumChaosThreshold 44.5 0.5 < 0.04 ∧ quantumChaosThreshold 44.5 0.5 ≠ 0.7 := by
  set Q := quantumChaosThreshold 44.5 0.5
  have hQp : 0 < Q := by dsimp [Q]; rw [quantumChaosThreshold_def]; positivity [Real.pi_pos]
  have hp : ∀ x : ℝ, ∀ k : ℕ, 0 ≤ x → (x ^ ((k : ℝ) / 3)) ^ (3 : ℕ) = x ^ k := fun x k hx ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, show (k : ℝ) / 3 * (3 : ℕ) = k by norm_num,
      Real.rpow_natCast]
  have hQ3 : Q ^ 3 = π ^ 8 / 259555328 := by
    dsimp [Q]; rw [quantumChaosThreshold_def, div_pow, mul_pow, div_pow, show (8 : ℝ) / 3 =
      ((8 : ℕ) : ℝ) / 3 by norm_num, show (2 : ℝ) / 3 = ((2 : ℕ) : ℝ) / 3 by norm_num,
      hp _ 8 Real.pi_pos.le, hp _ 2 (by norm_num), hp _ 2 (by norm_num)]; norm_num; ring
  have hlo := pow_lt_pow_left₀ Real.pi_gt_d2 (by norm_num) (by norm_num : 8 ≠ 0)
  have hhi := pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by norm_num : 8 ≠ 0)
  have hb : Q < (0.04 : ℝ) := (pow_lt_pow_iff_left₀ hQp.le (by norm_num)
    (by norm_num : (3 : ℕ) ≠ 0)).mp (by rw [hQ3]; linarith)
  exact ⟨(pow_lt_pow_iff_left₀ (by norm_num) hQp.le (by norm_num : (3 : ℕ) ≠ 0)).mp
    (by rw [hQ3]; linarith), hb, by linarith⟩

/-- Cutoff exponent comparison between `quantumCutoffRadius` ($\propto \bar{n}^{1/2}$, giving
threshold scaling $\bar{n}^{-2/3}$) and the linear-$\bar{n}$ bound $\epsilon^{1/4}\bar{n}$
(giving scaling $\bar{n}^{-4/3}$). -/
theorem fig6_cutoff_exponent_discrepancy (sys : TwoParticleSystem) {nbar : ℝ} (hnbar : 1 < nbar) :
    quantumCutoffRadius sys nbar 1 =
      (2 : ℝ) ^ ((1 : ℝ) / 4) * sys.massDefect ^ ((1 : ℝ) / 4) * nbar ^ ((1 : ℝ) / 2) ∧
    ((4 / π ^ 2) * stripeWidth sys * (sys.massDefect ^ ((1 : ℝ) / 4) * nbar) ≥ 1 ↔
      π ^ ((8 : ℝ) / 3) / (2 : ℝ) ^ ((14 : ℝ) / 3) * nbar ^ (-(4 : ℝ) / 3) ≤ sys.massDefect) ∧
    ((4 / π ^ 2) * stripeWidth sys * quantumCutoffRadius sys nbar 1 ≥ 1 ↔
      π ^ ((8 : ℝ) / 3) / 32 * nbar ^ (-(2 : ℝ) / 3) ≤ sys.massDefect) ∧
    nbar ^ (-(4 : ℝ) / 3) < nbar ^ (-(2 : ℝ) / 3) := by
  have hn := zero_lt_one.trans hnbar; have hε := sys.massDefect_mem_Ioo.1
  have h2 : (4 / π ^ 2) * stripeWidth sys * (sys.massDefect ^ ((1 : ℝ) / 4) * nbar) ≥ 1 ↔
      π ^ ((8 : ℝ) / 3) / (2 : ℝ) ^ ((14 : ℝ) / 3) * nbar ^ (-(4 : ℝ) / 3) ≤ sys.massDefect := by
    rw [stripeWidth_def, Real.sqrt_eq_rpow, show (4 / π ^ 2) * ((2 : ℝ) ^ ((3 : ℝ) / 2) *
        sys.massDefect ^ ((1 : ℝ) / 2)) * (sys.massDefect ^ ((1 : ℝ) / 4) * nbar) =
        (2 : ℝ) ^ ((7 : ℝ) / 2) * sys.massDefect ^ ((3 : ℝ) / 4) * nbar ^ (1 : ℝ) /
        (π ^ (2 : ℝ) * (1 : ℝ) ^ (0 : ℝ)) by
      rw [show (4 / π ^ 2) * ((2 : ℝ) ^ ((3 : ℝ) / 2) * sys.massDefect ^ ((1 : ℝ) / 2)) *
          (sys.massDefect ^ ((1 : ℝ) / 4) * nbar) = ((2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ ((3 : ℝ) / 2))
          * (sys.massDefect ^ ((1 : ℝ) / 2) * sys.massDefect ^ ((1 : ℝ) / 4)) * nbar / π ^ (2 : ℝ)
          by norm_num; ring, ← Real.rpow_add zero_lt_two, ← Real.rpow_add hε]; norm_num,
      show π ^ ((8 : ℝ) / 3) / (2 : ℝ) ^ ((14 : ℝ) / 3) * nbar ^ (-(4 : ℝ) / 3) =
        π ^ ((8 : ℝ) / 3) / (2 : ℝ) ^ ((14 : ℝ) / 3) * (1 : ℝ) ^ ((0 : ℝ) * (4 / 3)) /
        nbar ^ ((4 : ℝ) / 3) by rw [show -(4 : ℝ) / 3 = -((4 : ℝ) / 3) by ring,
          Real.rpow_neg hn.le, ← div_eq_mul_inv]; norm_num]
    exact area_rpow43_iff hε hn zero_lt_one (by norm_num) (by norm_num)
  have h3 := chirikovAreaCriterion_iff_quantumChaosThreshold sys hn zero_lt_one
  rw [quantumChaosThreshold_def, Real.one_rpow, mul_one, show π ^ ((8 : ℝ) / 3) / 32 /
    nbar ^ ((2 : ℝ) / 3) = π ^ ((8 : ℝ) / 3) / 32 * nbar ^ (-(2 : ℝ) / 3) by
    rw [div_eq_mul_inv, ← Real.rpow_neg hn.le, neg_div]] at h3
  exact ⟨by rw [quantumCutoffRadius_def, Real.sqrt_one, div_one, Real.sqrt_eq_rpow],
    h2, h3, Real.rpow_lt_rpow_of_exponent_lt hnbar (by norm_num)⟩

/-- Eight small opposite-parity coprime resonance pairs $(p, q)$ used for post-selection checks. -/
def fig2ColoredPairs : List (ℕ × ℕ) :=
  [(1, 0), (2, 1), (3, 2), (4, 1), (4, 3), (5, 2), (6, 1), (5, 4)]
/-- Definitional formula for `fig2ColoredPairs`. -/
lemma fig2ColoredPairs_def : fig2ColoredPairs =
    [(1, 0), (2, 1), (3, 2), (4, 1), (4, 3), (5, 2), (6, 1), (5, 4)] := by rfl

/-- Every pair $(p, q)$ in `fig2ColoredPairs` satisfies $q < p$, $\gcd(p, q)=1$, $p+q$ odd. -/
theorem fig2_colored_pairs :
    ∀ pq ∈ fig2ColoredPairs, pq.2 < pq.1 ∧ Nat.Coprime pq.1 pq.2 ∧ Odd (pq.1 + pq.2) := by decide

private lemma half_le_width_iff (sys : TwoParticleSystem) {p q : ℤ} (hpq : p ^ 2 + q ^ 2 ≠ 0)
    {nbar : ℝ} (hnbar : 0 < nbar) : (0.5 : ℝ) ≤ quantumResonanceWidth sys p q nbar ↔
      ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) ^ 2 ≤ 2 * sys.massDefect * (2 * nbar) ^ 2 := by
  have hd := sq_add_pos hpq
  rw [quantumResonanceWidth_def, show (0.5 : ℝ) = 1 / 2 by norm_num, div_mul_eq_mul_div,
    le_div_iff₀ hd, ← Real.sqrt_mul sys.massDefect_mem_Ioo.1.le, mul_comm sys.massDefect 2,
    show (1 / 2 : ℝ) * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) ≤ √(2 * sys.massDefect) * nbar ↔
      (p : ℝ) ^ 2 + (q : ℝ) ^ 2 ≤ √(2 * sys.massDefect) * (2 * nbar) by
      constructor <;> intro h <;> linarith,
    ← sq_le_sq₀ hd.le (by positivity), mul_pow,
    Real.sq_sqrt (by positivity [sys.massDefect_mem_Ioo.1])]

/-- Quantitative resonance-emergence threshold check at $\bar{n} = 44.5$ and $\bar{n} = 60$ with
$m_{\min} = 0.5$ for $\epsilon = 0.02$ and $\epsilon = 0.06$. -/
theorem fig3_resonance_emergence :
    let sys02 : TwoParticleSystem :=
      ⟨49, 51, 1, 1, by norm_num, by norm_num, zero_lt_one, zero_lt_one⟩
    let sys06 : TwoParticleSystem :=
      ⟨47, 53, 1, 1, by norm_num, by norm_num, zero_lt_one, zero_lt_one⟩
    sys02.massDefect = 0.02 ∧ sys06.massDefect = 0.06 ∧
    (∀ pq ∈ [(1, 0), (2, 1), (3, 2), (4, 1)],
      (0.5 : ℝ) ≤ quantumResonanceWidth sys02 pq.1 pq.2 44.5) ∧
    (∀ pq ∈ [(4, 3), (5, 2), (6, 1), (5, 4)],
      quantumResonanceWidth sys02 pq.1 pq.2 44.5 < 0.5) ∧
    (∀ pq ∈ [(1, 0), (2, 1), (3, 2), (4, 1), (4, 3), (5, 2)],
      (0.5 : ℝ) ≤ quantumResonanceWidth sys06 pq.1 pq.2 44.5) ∧
    (∀ pq ∈ [(6, 1), (5, 4)], quantumResonanceWidth sys06 pq.1 pq.2 44.5 < 0.5 ∧
      (0.5 : ℝ) ≤ quantumResonanceWidth sys06 pq.1 pq.2 60) := by
  intro sys02 sys06
  have h02 : sys02.massDefect = 0.02 := by rw [TwoParticleSystem.massDefect_def]; norm_num
  have h06 : sys06.massDefect = 0.06 := by rw [TwoParticleSystem.massDefect_def]; norm_num
  refine ⟨h02, h06, ?_, ?_, ?_, ?_⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;>
    repeat' constructor
  all_goals first
    | (rw [half_le_width_iff _ (by norm_num) (by norm_num), h02]; norm_num)
    | (rw [← not_le, half_le_width_iff _ (by norm_num) (by norm_num), h02]; norm_num)
    | (rw [half_le_width_iff _ (by norm_num) (by norm_num), h06]; norm_num)
    | (rw [← not_le, half_le_width_iff _ (by norm_num) (by norm_num), h06]; norm_num)

/-- Small-defect witness system ($M_1 = 1$, $M_2 = 1.12$, $L = 1$, $\hbar = 1$). -/
noncomputable def smallDefectSystem : TwoParticleSystem :=
  ⟨1, 1.12, 1, 1, zero_lt_one, by norm_num, zero_lt_one, zero_lt_one⟩
/-- Definitional formula for `smallDefectSystem`. -/
lemma smallDefectSystem_def : smallDefectSystem =
    ⟨1, 1.12, 1, 1, zero_lt_one, by norm_num, zero_lt_one, zero_lt_one⟩ := by rfl
/-- Component values and mass defect of `smallDefectSystem`. -/
lemma smallDefectSystem_fields : smallDefectSystem.mass1 = 1 ∧ smallDefectSystem.mass2 = 1.12 ∧
    smallDefectSystem.boxLength = 1 ∧ smallDefectSystem.hbar = 1 ∧
    smallDefectSystem.massDefect = 3 / 53 :=
  ⟨rfl, rfl, rfl, rfl, by rw [TwoParticleSystem.massDefect_def, smallDefectSystem_def]; norm_num⟩

/-- Joint intended-domain non-vacuity witness on `smallDefectSystem`, a `1 : 2` mass-ratio
witness, and `standardTwoParticleSystem`. -/
theorem joint_nonvacuity_witness :
    (smallDefectSystem.mass2 < 3 * smallDefectSystem.mass1 ∧
      quantumChaosThreshold 44.5 0.5 ≤ smallDefectSystem.massDefect ∧
      firstResonanceThreshold 44.5 0.5 ≤ smallDefectSystem.massDefect ∧
      (0.5 : ℝ) ≤ quantumResonanceWidth smallDefectSystem 1 0 44.5 ∧
      (0.5 : ℝ) ≤ quantumResonanceWidth smallDefectSystem 5 2 44.5 ∧
      quantumResonanceWidth smallDefectSystem 1 0 44.5 < 44.5) ∧
    (let sys12 : TwoParticleSystem :=
      ⟨1, 2, 1, 1, zero_lt_one, one_lt_two, zero_lt_one, zero_lt_one⟩
    sys12.mass2 < 3 * sys12.mass1 ∧ quantumChaosThreshold 44.5 0.5 ≤ sys12.massDefect ∧
      firstResonanceThreshold 44.5 0.5 ≤ sys12.massDefect ∧
      (0.5 : ℝ) ≤ quantumResonanceWidth sys12 1 0 44.5 ∧
      quantumResonanceWidth sys12 1 0 44.5 < 44.5) ∧
    (0 < standardTwoParticleSystem.massDefect ∧ standardTwoParticleSystem.massDefect < 1 ∧
      0 < quantumCutoffRadius standardTwoParticleSystem 44.5 0.5 ∧
      ∀ {p q : ℤ}, 2 ≤ p ^ 2 + q ^ 2 → quantumResonanceWidth standardTwoParticleSystem p q 44.5 <
        44.5 / Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)) := by
  have hQ := line585_threshold_eval_lt.2.1; have hsm := smallDefectSystem_fields
  refine ⟨⟨by rw [hsm.1, hsm.2.1]; norm_num, by rw [hsm.2.2.2.2]; linarith,
    by rw [firstResonanceThreshold_def, hsm.2.2.2.2]; norm_num,
    by rw [half_le_width_iff _ (by norm_num) (by norm_num), hsm.2.2.2.2]; norm_num,
    by rw [half_le_width_iff _ (by norm_num) (by norm_num), hsm.2.2.2.2]; norm_num,
    (quantumResonanceWidth_one_zero_lt_iff smallDefectSystem (by norm_num)).mpr
      (by rw [hsm.1, hsm.2.1]; norm_num)⟩, ?_,
    ⟨standardTwoParticleSystem.massDefect_mem_Ioo.1,
     standardTwoParticleSystem.massDefect_mem_Ioo.2,
     by rw [quantumCutoffRadius_def]; positivity [standardTwoParticleSystem.massDefect_mem_Ioo.1],
     fun hpq ↦ quantumResonanceWidth_lt_of_two_le standardTwoParticleSystem hpq (by norm_num)⟩⟩
  intro sys12; have h12 : sys12.massDefect = 1 / 3 := by
    rw [TwoParticleSystem.massDefect_def]; dsimp [sys12]; norm_num
  exact ⟨by dsimp [sys12]; norm_num, by rw [h12]; linarith,
    by rw [firstResonanceThreshold_def, h12]; norm_num,
    by rw [half_le_width_iff sys12 (by norm_num) (by norm_num), h12]; norm_num,
    (quantumResonanceWidth_one_zero_lt_iff sys12 (by norm_num)).mpr (by dsimp [sys12]; norm_num)⟩

end Papers.arxiv_2104_12193
