module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Huillet, Martin Möhle, "Asymptotic
   genealogies for a class of generalized Wright-Fisher models", arXiv:2106.10939,
   https://arxiv.org/abs/2106.10939. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.Coalescent.DomainOfAttraction
public import Papers.arxiv_2106_10939.BolthausenSetup

import PaperLib.Probability.Moments.BinghamDoney
import PaperLib.Probability.Moments.LaplaceMoments
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Bolthausen–Sznitman Regime (Theorem 1(iv) and Section 4 Remark)

This module completes Theorem 1(iv) ($\alpha = 1$, infinite-mean asymptotics and unconditional
Bolthausen–Sznitman domain-of-attraction convergence) and the repaired Section 4 Remark of
Thierry Huillet and Martin Möhle, *Asymptotic genealogies for a class of generalized Wright–Fisher
models* (`arXiv:2106.10939v2`).

## Main declarations

All declarations below belong to namespace `Papers.arxiv_2106_10939`:

* `IsIIDPosSeq.exists_seq_logIntegralStar_isEquivalent_div`,
  `IsIIDPosSeq.isEquivalent_modelCoalescenceProb_of_hasRegularTail_one_infinite_mean`,
  `IsIIDPosSeq.isEquivalent_modelPhi_of_hasRegularTail_one_infinite_mean`,
  `IsIIDPosSeq.tendsto_modelCoalescenceProb_zero_of_hasRegularTail_one`,
  `IsIIDPosSeq.tendsto_modelPhi_div_of_hasRegularTail_one`,
  `IsIIDPosSeq.tendsto_modelPhi_two_two_div_of_hasRegularTail_one`,
  `IsIIDPosSeq.inContinuousDomainOfAttraction_bolthausenSznitman_of_hasRegularTail`.

## Source correspondence

* `main.tex` (`arXiv:2106.10939v2`), Section 2
  (`\label{main}`(iv), lines 441–447, 460–461) and Section 4 (lines 1299–1438).

## Formalization notes

See `Papers/arxiv_2106_10939/README.md` (`## Formalization Notes`) and
`BolthausenCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2106_10939

open scoped ENNReal Topology Asymptotics
open MeasureTheory ProbabilityTheory Filter Set Asymptotics

section BolthausenRegime

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

private lemma isEquivalent_modelPhi_of_hasRegularTail_one_m1 [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X 1 ℓ)
    {a : ℕ → ℝ} (ha_pos : ∀ N : ℕ, 0 < a N) (ha_top : Tendsto a atTop atTop)
    (ha_m1 : (fun N : ℕ ↦ ∫ t in (0 : ℝ)..(a N), (lawX μ X).real (Ioi t)) ~[atTop]
      (fun N ↦ a N / (N : ℝ))) {j : ℕ} (hj : 1 ≤ j) {k : Fin j → ℕ} (hk : ∀ i, 2 ≤ k i) :
    (fun N : ℕ ↦ modelPhi μ X N j k) ~[atTop]
      (fun N ↦ (Real.Gamma j * (∏ i : Fin j, Real.Gamma ((k i : ℝ) - 1)) /
        Real.Gamma (∑ i : Fin j, (k i : ℝ))) * ((N : ℝ) * ℓ (a N) / a N) ^ j) := by
  let ν := lawX μ X; have : IsProbabilityMeasure ν := hX.isProbabilityMeasure_lawX
  have hbd := isEquivalent_setIntegral_Iic_id_of_tail_inv hX.lawX_Iio_zero ht.measurable
    ht.slowlyVarying (ht.lawX_tail_equiv hX)
  obtain ⟨δ, hδ_pos, hpot_exp, hI_gamma_raw⟩ :=
    exists_delta_potter_and_gamma hX ht ha_pos ha_top ha_m1 hj
  let K : ℕ := ∑ i : Fin j, k i; let ρ : ℝ := (j : ℝ) - (K : ℝ)
  have hK_eq : (K : ℝ) = ∑ i : Fin j, (k i : ℝ) := by simp [K, Nat.cast_sum]
  have hk_pos : ∀ i : Fin j, 1 ≤ k i := fun i ↦ by have := hk i; omega
  let fN : ℕ → ℝ → ℝ := fun N t ↦ (Ioo (0 : ℝ) (δ * a N)).indicator
    (fun s ↦ s ^ ((K : ℝ) - 1) * (laplaceX μ X (s / a N)) ^ (N - j)) t
  have hI_gamma : Tendsto (fun N : ℕ ↦ ∫ t in Ioi (0 : ℝ), t ^ ρ * fN N t)
      atTop (𝓝 (Real.Gamma j)) := hI_gamma_raw.congr fun N ↦
    setIntegral_congr_fun measurableSet_Ioi fun t (ht0 : 0 < t) ↦ by
      dsimp [fN]; by_cases hm : t ∈ Ioo (0 : ℝ) (δ * a N)
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, ← mul_assoc, ← Real.rpow_add ht0]
        congr 2; dsimp [ρ]; ring
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, mul_zero]
  let φ : ℝ → ℝ := fun u ↦ ∏ i : Fin j, ∫ x, x ^ (k i) * Real.exp (-u * x) ∂ν
  obtain ⟨hφ_rv, hφ_meas, hφ_bdd⟩ := isRegularlyVaryingAtZero_prod_integral_pow_mul_exp_one hX ht hk
  have hφ_rv' : IsRegularlyVaryingAtZero φ ρ := by simpa only [Nat.cast_sum, K, ρ] using hφ_rv
  let C₁ := ∫ t in Ioc (0 : ℝ) 1, t ^ ((j : ℝ) - 3 / 2)
  let C₂ := ∫ t in Ioi (1 : ℝ), t ^ (j : ℝ) * Real.exp (-(1 / 4) * t ^ (3 / 4 : ℝ))
  let C := max C₁ C₂ / ((1 / 2) * Real.Gamma j)
  have hΓ_pos : 0 < Real.Gamma j := Real.Gamma_pos_of_pos (by exact_mod_cast hj)
  have hC_nn : 0 ≤ C := div_nonneg (le_max_of_le_left
    (setIntegral_nonneg measurableSet_Ioc fun t ht ↦ Real.rpow_nonneg ht.1.le _)) (by positivity)
  have hlow_int : IntegrableOn (fun t : ℝ ↦ t ^ ((j : ℝ) - 3 / 2)) (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow'
        (by have : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj; linarith))
  have hhigh_int := integrableOn_Ioi_one_rpow_mul_exp_three_quarters (j : ℝ)
  have hfN_meas : ∀ N : ℕ, Measurable (fN N) := fun N ↦ ((measurable_id.pow_const ((K : ℝ) - 1)).mul
    (((measurable_laplaceX hX).comp (measurable_id.div_const (a N))).pow_const
      (N - j))).indicator measurableSet_Ioo
  have hI_half := hI_gamma.eventually (Ioi_mem_nhds (by linarith : (1 / 2) * Real.Gamma j <
    Real.Gamma j))
  have hmom_step : ∀ {N : ℕ} {S : Set ℝ} {g : ℝ → ℝ} {e : ℝ},
      MeasurableSet S → IntegrableOn g S volume →
      (∀ t ∈ S, t ^ e * fN N t ≤ g t ∧ 0 ≤ t ^ e * fN N t) → (∫ t in S, g t) ≤ max C₁ C₂ →
      (1 / 2) * Real.Gamma j < ∫ t in Ioi (0 : ℝ), t ^ ρ * fN N t →
      IntegrableOn (fun t : ℝ ↦ t ^ e * fN N t) S volume ∧
        ∫ t in S, t ^ e * fN N t ≤ C * ∫ t in Ioi 0, t ^ ρ * fN N t :=
    fun {N S g e} hS hg_int hle hg_le hIN ↦ by
      have hint_loc : IntegrableOn (fun t : ℝ ↦ t ^ e * fN N t) S volume :=
        hg_int.mono' ((measurable_id.pow_const e).mul (hfN_meas N)).aestronglyMeasurable
          ((ae_restrict_mem hS).mono fun t ht ↦ by
            rw [Real.norm_of_nonneg (hle t ht).2]; exact (hle t ht).1)
      have hC_le : max C₁ C₂ ≤ C * ((1 / 2) * Real.Gamma j) := by
        dsimp [C]; rw [div_mul_cancel₀ _ (by positivity)]
      exact ⟨hint_loc, (setIntegral_mono_on hint_loc hg_int hS fun t ht ↦ (hle t ht).1).trans
        (hg_le.trans (hC_le.trans (mul_le_mul_of_nonneg_left hIN.le hC_nn)))⟩
  have hmom_low : ∀ᶠ N : ℕ in atTop,
      IntegrableOn (fun t : ℝ ↦ t ^ (ρ - 1 / 2) * fN N t) (Ioc 0 1) volume ∧
      ∫ t in Ioc 0 1, t ^ (ρ - 1 / 2) * fN N t ≤ C * ∫ t in Ioi 0, t ^ ρ * fN N t := by
    filter_upwards [hI_half] with N hIN
    refine hmom_step measurableSet_Ioc hlow_int (fun t ht_int ↦ ?_) (le_max_left C₁ C₂) hIN
    have ht0 := ht_int.1; dsimp [fN]; by_cases hm : t ∈ Ioo (0 : ℝ) (δ * a N)
    · rw [Set.indicator_of_mem hm, ← mul_assoc,
        show t ^ (ρ - 1 / 2) * t ^ ((K : ℝ) - 1) = t ^ ((j : ℝ) - 3 / 2) by
          rw [← Real.rpow_add ht0]; congr 1; dsimp [ρ]; ring]
      exact ⟨mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _) (pow_le_one₀
        (hX.laplaceX_pos (div_pos ht0 (ha_pos N)).le).le
        (hX.laplaceX_le_one (div_pos ht0 (ha_pos N)).le)),
        mul_nonneg (Real.rpow_nonneg ht0.le _)
          (pow_nonneg (hX.laplaceX_pos (div_pos ht0 (ha_pos N)).le).le _)⟩
    · rw [Set.indicator_of_notMem hm, mul_zero]; exact ⟨Real.rpow_nonneg ht0.le _, le_rfl⟩
  have hmom_high : ∀ᶠ N : ℕ in atTop,
      IntegrableOn (fun t : ℝ ↦ t ^ (ρ + 1) * fN N t) (Ioi 1) volume ∧
      ∫ t in Ioi 1, t ^ (ρ + 1) * fN N t ≤ C * ∫ t in Ioi 0, t ^ ρ * fN N t := by
    filter_upwards [hpot_exp, hI_half] with N hN_pot hIN
    refine hmom_step measurableSet_Ioi hhigh_int (fun t (ht1 : 1 < t) ↦ ?_)
      (le_max_right C₁ C₂) hIN
    have ht0 := zero_lt_one.trans ht1; dsimp [fN]; by_cases hm : t ∈ Ioo (0 : ℝ) (δ * a N)
    · rw [Set.indicator_of_mem hm, ← mul_assoc,
        show t ^ (ρ + 1) * t ^ ((K : ℝ) - 1) = t ^ (j : ℝ) by
          rw [← Real.rpow_add ht0]; congr 1; dsimp [ρ]; ring]
      exact ⟨mul_le_mul_of_nonneg_left (hN_pot t ht1.le hm.2) (Real.rpow_nonneg ht0.le _),
        mul_nonneg (Real.rpow_nonneg ht0.le _)
          (pow_nonneg (hX.laplaceX_pos (div_pos ht0 (ha_pos N)).le).le _)⟩
    · rw [Set.indicator_of_notMem hm, mul_zero]; exact ⟨by positivity, le_rfl⟩
  have hkar := (hφ_rv'.isEquivalent_integral_mul_seq_of_cutoff hφ_meas (hφ_bdd δ hδ_pos)
    (tendsto_inv_atTop_nhdsGT_zero.comp ha_top) (Eventually.of_forall fun N t ht0 ↦ by
      dsimp [fN]; by_cases hm : t ∈ Ioo (0 : ℝ) (δ * a N)
      · rw [Set.indicator_of_mem hm]; exact mul_nonneg (Real.rpow_nonneg ht0.le _)
          (pow_nonneg (hX.laplaceX_pos (div_pos ht0 (ha_pos N)).le).le _)
      · rw [Set.indicator_of_notMem hm])
    (Eventually.of_forall fun N t _ hR ↦ by
      dsimp [fN, Function.comp_apply] at hR ⊢
      have hgt : δ * a N < t := by rwa [inv_mul_eq_div, lt_div_iff₀ (ha_pos N)] at hR
      rw [Set.indicator_of_notMem (fun (hm : t ∈ Ioo (0 : ℝ) (δ * a N)) ↦ hm.2.not_ge hgt.le)])
    zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one hmom_low hmom_high).2
  have hcov : ∀ N : ℕ,
      (∫ u in Ioo (0 : ℝ) δ, u ^ ((∑ i : Fin j, (k i : ℝ)) - 1) * (laplaceX μ X u) ^ (N - j) *
        ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (k i) * Real.exp (-u * X 0 ω) ∂μ) =
      (a N) ^ (-(K : ℝ)) * ∫ t in Ioi (0 : ℝ), φ ((a N)⁻¹ * t) * fN N t := fun N ↦ by
    rw [integral_Ioo_laplace_change_scale hX (inv_pos.mpr (ha_pos N)) N j k,
      Real.inv_rpow (ha_pos N).le, ← Real.rpow_neg (ha_pos N).le, ← hK_eq, div_inv_eq_mul]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_; dsimp [fN, φ, ν]
    by_cases hm : t ∈ Ioo (0 : ℝ) (δ * a N)
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, inv_mul_eq_div]; ring
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, mul_zero]
  have hdesc_eq : (fun N : ℕ ↦ (Nat.descFactorial N j : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ j) := by
    have hfin := Asymptotics.IsEquivalent.finsetProd (s := (Finset.univ : Finset (Fin j)))
      fun i _ ↦ (IsEquivalent.refl (u := fun N : ℕ ↦ (N : ℝ)).add_isLittleO
        ((isLittleO_const_id_atTop (-(i : ℝ))).comp_tendsto
          tendsto_natCast_atTop_atTop)).congr_left (Eventually.of_forall fun N ↦ by
            simp only [Pi.add_apply, Function.comp_apply]; exact (sub_eq_add_neg (N : ℝ) i).symm)
    refine (hfin.congr_left ((eventually_ge_atTop j).mono fun N hjN ↦ by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, ← Fin.prod_univ_eq_prod_range]
      exact Finset.prod_congr rfl fun i _ ↦
        (Nat.cast_sub (lt_of_lt_of_le i.2 hjN).le).symm)).congr_right
      (Eventually.of_forall fun _ ↦ by simp)
  have hφ_comp : (fun N : ℕ ↦ φ (a N)⁻¹) ~[atTop]
      (fun N ↦ ∏ i : Fin j, Real.Gamma ((k i : ℝ) - 1) * (a N) ^ ((k i : ℝ) - 1) * ℓ (a N)) :=
    Asymptotics.IsEquivalent.finsetProd (s := (Finset.univ : Finset (Fin j))) fun i _ ↦
      ((hbd.2.2.2.2.2 (k i) (hk i)).comp_tendsto (tendsto_inv_atTop_nhdsGT_zero.comp ha_top)).trans
        (EventuallyEq.isEquivalent (Eventually.of_forall fun N ↦ by
          dsimp [Function.comp_apply]
          rw [inv_inv, Real.inv_rpow (ha_pos N).le, ← Real.rpow_neg (ha_pos N).le, neg_sub]))
  have hφa_eq : (fun N : ℕ ↦ φ (a N)⁻¹) ~[atTop]
      (fun N ↦ (∏ i : Fin j, Real.Gamma ((k i : ℝ) - 1)) * (a N) ^ ((K : ℝ) - (j : ℝ)) *
        (ℓ (a N)) ^ j) :=
    hφ_comp.trans (EventuallyEq.isEquivalent (Eventually.of_forall fun N ↦ by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [prod_rpow_const Finset.univ (ha_pos N), Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← hK_eq]))
  have hcomb : (fun N ↦ ((Nat.descFactorial N j : ℝ) / Real.Gamma (∑ i : Fin j, (k i : ℝ))) *
        ((a N) ^ (-(K : ℝ)) * ∫ t in Ioi (0 : ℝ), φ ((a N)⁻¹ * t) * fN N t)) ~[atTop]
      (fun N ↦ (Real.Gamma j * (∏ i : Fin j, Real.Gamma ((k i : ℝ) - 1)) /
        Real.Gamma (∑ i : Fin j, (k i : ℝ))) * ((N : ℝ) * ℓ (a N) / a N) ^ j) :=
    ((hdesc_eq.div (IsEquivalent.refl (u := fun _ ↦ Real.Gamma (∑ i : Fin j, (k i : ℝ))))).mul
      ((IsEquivalent.refl (u := fun N ↦ (a N) ^ (-(K : ℝ)))).mul
        ((hkar.congr_left (Eventually.of_forall fun _ ↦ rfl)).trans
          (hφa_eq.mul ((isEquivalent_const_iff_tendsto hΓ_pos.ne').mpr hI_gamma))))).trans
      (EventuallyEq.isEquivalent (Eventually.of_forall fun N ↦ by
        dsimp [Pi.mul_apply, Pi.div_apply, Function.comp_apply]
        have ha_pow : (a N) ^ (-(K : ℝ)) * (a N) ^ ((K : ℝ) - (j : ℝ)) = ((a N) ^ j)⁻¹ := by
          rw [← Real.rpow_add (ha_pos N), show -(K : ℝ) + ((K : ℝ) - (j : ℝ)) = -((j : ℕ) : ℝ)
            by ring, Real.rpow_neg (ha_pos N).le, Real.rpow_natCast]
        rw [← hK_eq, div_pow, mul_pow]
        calc ((N : ℝ) ^ j / Real.Gamma K) * ((a N) ^ (-(K : ℝ)) *
              ((∏ i : Fin j, Real.Gamma ((k i : ℝ) - 1)) * (a N) ^ ((K : ℝ) - (j : ℝ)) *
                ℓ (a N) ^ j * Real.Gamma j))
            = (Real.Gamma j * (∏ i : Fin j, Real.Gamma ((k i : ℝ) - 1)) / Real.Gamma K) *
                ((N : ℝ) ^ j * ℓ (a N) ^ j *
                  ((a N) ^ (-(K : ℝ)) * (a N) ^ ((K : ℝ) - (j : ℝ)))) := by ring
          _ = _ := by rw [ha_pow]; ring))
  exact (hX.isEquivalent_modelPhi_Ioo hj hk_pos hδ_pos).trans
    (hcomb.congr_left (Eventually.of_forall fun N ↦ by dsimp; rw [hcov N]))

private lemma isEquivalent_modelCoalescenceProb_of_hasRegularTail_one_m1 [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X 1 ℓ)
    {a : ℕ → ℝ} (ha_pos : ∀ N : ℕ, 0 < a N) (ha_top : Tendsto a atTop atTop)
    (ha_m1 : (fun N : ℕ ↦ ∫ t in (0 : ℝ)..(a N), (lawX μ X).real (Ioi t)) ~[atTop]
      (fun N ↦ a N / (N : ℝ))) :
    (fun N : ℕ ↦ modelCoalescenceProb μ X N) ~[atTop] (fun N ↦ (N : ℝ) * ℓ (a N) / a N) :=
  ((isEquivalent_modelPhi_of_hasRegularTail_one_m1 hX ht ha_pos ha_top ha_m1
    (j := 1) le_rfl (k := ![2]) (fun i ↦ by fin_cases i; norm_num)).congr_left
    (Eventually.of_forall fun N ↦ (modelCoalescenceProb_eq_modelPhi μ X N).symm)).trans
    (EventuallyEq.isEquivalent (Eventually.of_forall fun _ ↦ by
      norm_num [Real.Gamma_one, Real.Gamma_two]))

/-- **Existence of $a_N$ (`\label{main}`(iv))**: when `HasRegularTail μ X 1 ℓ`, $\ell$ is locally
integrable on $[1, \infty)$, and $\mathbb{E}[X_0] = \infty$, there exists a sequence of positive
reals $(a_N)$ with $a_N \to \infty$ and $\ell^*(a_N) \sim a_N / N$. -/
theorem IsIIDPosSeq.exists_seq_logIntegralStar_isEquivalent_div [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X 1 ℓ)
    (hloc : LocallyIntegrableOn ℓ (Ici 1) volume) (hnot : ¬ Integrable (X 0) μ) :
    ∃ a : ℕ → ℝ, (∀ N : ℕ, 0 < a N) ∧ Tendsto a atTop atTop ∧
      ((fun N : ℕ ↦ logIntegralStar ℓ (a N)) ~[atTop] (fun N ↦ a N / (N : ℝ))) := by
  obtain ⟨a, ha_pos, ha_top, ha_m1⟩ := exists_seq_m1_isEquivalent_div hX ht
  exact ⟨a, ha_pos, ha_top,
    ((m1_isEquivalent_logIntegralStar_of_not_integrable hX ht hloc hnot).comp_tendsto
      ha_top).symm.trans ha_m1⟩

/-- **Theorem 1(iv) (infinite-mean coalescence probability, `\label{main}`(iv))**: when
`HasRegularTail μ X 1 ℓ`, $\ell$ is locally integrable on $[1, \infty)$, $\mathbb{E}[X_0] = \infty$,
and $(a_N)$ satisfies $a_N > 0$, $a_N \to \infty$, and $\ell^*(a_N) \sim a_N / N$, we have
$c_N \sim \ell(a_N) / \ell^*(a_N) \sim N \ell(a_N) / a_N$. -/
theorem IsIIDPosSeq.isEquivalent_modelCoalescenceProb_of_hasRegularTail_one_infinite_mean
    [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X) {ℓ : ℝ → ℝ}
    (ht : HasRegularTail μ X 1 ℓ) (hloc : LocallyIntegrableOn ℓ (Ici 1) volume)
    (hnot : ¬ Integrable (X 0) μ) {a : ℕ → ℝ} (ha_pos : ∀ N : ℕ, 0 < a N)
    (ha_top : Tendsto a atTop atTop)
    (ha_eq : (fun N : ℕ ↦ logIntegralStar ℓ (a N)) ~[atTop] (fun N ↦ a N / (N : ℝ))) :
    ((fun N : ℕ ↦ modelCoalescenceProb μ X N) ~[atTop]
        (fun N ↦ ℓ (a N) / logIntegralStar ℓ (a N))) ∧
      ((fun N : ℕ ↦ modelCoalescenceProb μ X N) ~[atTop]
        (fun N ↦ (N : ℝ) * ℓ (a N) / a N)) := by
  have hc_div := isEquivalent_modelCoalescenceProb_of_hasRegularTail_one_m1 hX ht ha_pos ha_top
    (((m1_isEquivalent_logIntegralStar_of_not_integrable hX ht hloc hnot).comp_tendsto
      ha_top).trans ha_eq)
  refine ⟨hc_div.trans (((IsEquivalent.refl (u := fun N ↦ ℓ (a N))).div ha_eq.symm).congr_left
    ((eventually_ge_atTop 1).mono fun N hN ↦ by
      dsimp [Pi.div_apply]; field_simp [(ha_pos N).ne', (Nat.cast_pos.mpr hN).ne'])), hc_div⟩

/-- **Repaired Section 4 Remark (`\label{main}`(iv) multi-merger asymptotics)**: when
`HasRegularTail μ X 1 ℓ`, $\ell$ is locally integrable on $[1, \infty)$, $\mathbb{E}[X_0] = \infty$,
then for all $j \ge 1$ and $k_1, \dots, k_j \ge 2$,
$\Phi_j^{(N)}(k_1, \dots, k_j) \sim \frac{\Gamma(j)\Gamma(k_1 - 1)\cdots\Gamma(k_j - 1)}{\Gamma(K)}
c_N^j$ as $N \to \infty$, where $K = \sum_{i=1}^j k_i$. -/
theorem IsIIDPosSeq.isEquivalent_modelPhi_of_hasRegularTail_one_infinite_mean
    [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X) {ℓ : ℝ → ℝ}
    (ht : HasRegularTail μ X 1 ℓ) (hloc : LocallyIntegrableOn ℓ (Ici 1) volume)
    (hnot : ¬ Integrable (X 0) μ) {j : ℕ} (hj : 1 ≤ j) {k : Fin j → ℕ}
    (hk : ∀ i, 2 ≤ k i) :
    (fun N : ℕ ↦ modelPhi μ X N j k) ~[atTop]
      (fun N ↦ (Real.Gamma j * (∏ i : Fin j, Real.Gamma ((k i : ℝ) - 1)) /
        Real.Gamma (∑ i : Fin j, (k i : ℝ))) * (modelCoalescenceProb μ X N) ^ j) := by
  obtain ⟨a, ha_pos, ha_top, ha_eq⟩ := hX.exists_seq_logIntegralStar_isEquivalent_div ht hloc hnot
  have ha_m1 := ((m1_isEquivalent_logIntegralStar_of_not_integrable hX ht hloc hnot).comp_tendsto
    ha_top).trans ha_eq
  exact (isEquivalent_modelPhi_of_hasRegularTail_one_m1 hX ht ha_pos ha_top ha_m1 hj hk).trans
    ((IsEquivalent.refl.mul ((isEquivalent_modelCoalescenceProb_of_hasRegularTail_one_m1 hX ht
      ha_pos ha_top ha_m1).symm.pow j)).congr_left (Eventually.of_forall fun _ ↦ rfl))

/-- **Theorem 1(iv) vanishing time scale (`\label{main}`(iv))**: for every `HasRegularTail μ X 1 ℓ`,
$c_N \to 0$ as $N \to \infty$ unconditionally. -/
theorem IsIIDPosSeq.tendsto_modelCoalescenceProb_zero_of_hasRegularTail_one
    [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X) {ℓ : ℝ → ℝ}
    (ht : HasRegularTail μ X 1 ℓ) :
    Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝 0) := by
  by_cases hint : Integrable (X 0) μ
  · have hr := ((ht.tendsto_zero_of_one_of_integrable hX hint).comp
      tendsto_natCast_atTop_atTop).div_const (meanX μ X)
    rw [zero_div] at hr
    exact (hX.isEquivalent_modelCoalescenceProb_of_hasRegularTail_one_integrable
      ht hint).symm.tendsto_nhds hr
  · have : IsProbabilityMeasure (lawX μ X) := hX.isProbabilityMeasure_lawX
    obtain ⟨a, ha_pos, ha_top, ha_m1⟩ := exists_seq_m1_isEquivalent_div hX ht
    have hc_div := isEquivalent_modelCoalescenceProb_of_hasRegularTail_one_m1 hX ht
      ha_pos ha_top ha_m1
    have hbd := isEquivalent_setIntegral_Iic_id_of_tail_inv hX.lawX_Iio_zero ht.measurable
      ht.slowlyVarying (ht.lawX_tail_equiv hX)
    exact (hc_div.trans (((IsEquivalent.refl (u := fun N ↦ ℓ (a N))).div
      ha_m1.symm).congr_left ((eventually_ge_atTop 1).mono fun N hN ↦ by
        dsimp [Pi.div_apply]
        field_simp [(ha_pos N).ne', (Nat.cast_pos.mpr hN).ne']))).symm.tendsto_nhds
      (hbd.2.1.comp ha_top)

/-- **Theorem 1(iv) single-merger rate limit**: for every `HasRegularTail μ X 1 ℓ` and $k \ge 2$,
$\Phi_1^{(N)}(k) / c_N \to 1 / (k - 1)$ as $N \to \infty$ unconditionally. -/
theorem IsIIDPosSeq.tendsto_modelPhi_div_of_hasRegularTail_one [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X 1 ℓ)
    {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun N : ℕ ↦ modelPhi μ X N 1 ![k] / modelCoalescenceProb μ X N)
      atTop (𝓝 (1 / ((k : ℝ) - 1))) := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
  by_cases hint : Integrable (X 0) μ
  · have hμ_pos : 0 < meanX μ X := hX.meanX_pos hint
    have hdiv := (hX.isEquivalent_modelPhi_one_of_hasRegularTail_one_integrable ht hint hk).div
      (hX.isEquivalent_modelCoalescenceProb_of_hasRegularTail_one_integrable ht hint)
    exact (isEquivalent_const_iff_tendsto (one_div_ne_zero hk1)).mp <| hdiv.congr_right
      ((eventually_ge_atTop 1).and (tendsto_natCast_atTop_atTop.eventually ht.slowlyVarying.1)
        |>.mono fun N ⟨_, hℓN⟩ ↦ by
          dsimp only [Pi.div_apply, Function.const_apply]
          field_simp [hk1, hℓN.ne', hμ_pos.ne'])
  · obtain ⟨a, ha_pos, ha_top, ha_m1⟩ := exists_seq_m1_isEquivalent_div hX ht
    have hΓk : Real.Gamma (k : ℝ) = ((k : ℝ) - 1) * Real.Gamma ((k : ℝ) - 1) := by
      simpa only [sub_add_cancel] using Real.Gamma_add_one hk1
    have hΓk1_ne : Real.Gamma ((k : ℝ) - 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk])).ne'
    have hnum : (fun N : ℕ ↦ modelPhi μ X N 1 ![k]) ~[atTop]
        (fun N ↦ (1 / ((k : ℝ) - 1)) * ((N : ℝ) * ℓ (a N) / a N)) :=
      (isEquivalent_modelPhi_of_hasRegularTail_one_m1 hX ht ha_pos ha_top ha_m1
        (j := 1) le_rfl (k := ![k]) (fun i ↦ by fin_cases i; exact hk)).trans
        (EventuallyEq.isEquivalent (Eventually.of_forall fun N ↦ by
          simp only [Fin.prod_univ_one, Matrix.cons_val_zero, Fin.sum_univ_one, Nat.cast_one,
            Real.Gamma_one, one_mul, pow_one, hΓk]; field_simp [hk1, hΓk1_ne]))
    have hden := isEquivalent_modelCoalescenceProb_of_hasRegularTail_one_m1 hX ht
      ha_pos ha_top ha_m1
    exact (isEquivalent_const_iff_tendsto (one_div_ne_zero hk1)).mp <| (hnum.div hden).congr_right
      ((eventually_ge_atTop 1).and (ha_top.eventually ht.slowlyVarying.1) |>.mono fun N ⟨hN, hℓN⟩ ↦
        by dsimp only [Pi.div_apply, Function.const_apply]
           field_simp [hk1, (Nat.cast_pos.mpr hN).ne', hℓN.ne', (ha_pos N).ne'])

/-- **Theorem 1(iv) simultaneous-collision vanishing**: for every `HasRegularTail μ X 1 ℓ`,
$\Phi_2^{(N)}(2, 2) / c_N \to 0$ as $N \to \infty$ unconditionally. -/
theorem IsIIDPosSeq.tendsto_modelPhi_two_two_div_of_hasRegularTail_one
    [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X) {ℓ : ℝ → ℝ}
    (ht : HasRegularTail μ X 1 ℓ) :
    Tendsto (fun N : ℕ ↦ modelPhi μ X N 2 ![2, 2] / modelCoalescenceProb μ X N) atTop (𝓝 0) := by
  by_cases hint : Integrable (X 0) μ
  · exact tendsto_modelPhi_two_two_div_of_integrable hX le_rfl one_lt_two hint ht (by
      simpa only [Function.comp_def, sub_self, Real.rpow_zero, one_mul] using
        (ht.tendsto_zero_of_one_of_integrable hX hint).comp tendsto_natCast_atTop_atTop)
  · obtain ⟨a, ha_pos, ha_top, ha_m1⟩ := exists_seq_m1_isEquivalent_div hX ht
    have hG4 : Real.Gamma (4 : ℝ) = 6 := by
      rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    have hnum : (fun N : ℕ ↦ modelPhi μ X N 2 ![2, 2]) ~[atTop]
        (fun N ↦ (1 / 6 : ℝ) * ((N : ℝ) * ℓ (a N) / a N) ^ 2) :=
      (isEquivalent_modelPhi_of_hasRegularTail_one_m1 hX ht ha_pos ha_top ha_m1
        (j := 2) (by norm_num) (k := ![2, 2]) (fun i ↦ by fin_cases i <;> norm_num)).trans
        (EventuallyEq.isEquivalent (Eventually.of_forall fun N ↦ by
          simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two,
            Nat.cast_ofNat, Real.Gamma_two, show (2 : ℝ) - 1 = 1 by norm_num,
            Real.Gamma_one, show (2 : ℝ) + 2 = 4 by norm_num, hG4, mul_one]))
    have hden := isEquivalent_modelCoalescenceProb_of_hasRegularTail_one_m1 hX ht
      ha_pos ha_top ha_m1
    have hdiv : (fun N : ℕ ↦ modelPhi μ X N 2 ![2, 2] / modelCoalescenceProb μ X N) ~[atTop]
        (fun N ↦ (1 / 6 : ℝ) * modelCoalescenceProb μ X N) :=
      ((hnum.div hden).congr_right ((eventually_ge_atTop 1).and
        (ha_top.eventually ht.slowlyVarying.1) |>.mono fun N ⟨hN, hℓN⟩ ↦ by
          dsimp [Pi.div_apply, Pi.mul_apply]
          field_simp [(Nat.cast_pos.mpr hN).ne', (ha_pos N).ne', hℓN.ne'])).trans
        (((Asymptotics.IsEquivalent.refl (u := fun _ ↦ (1 / 6 : ℝ))).mul
          hden.symm).congr_right (Eventually.of_forall fun _ ↦ rfl))
    exact hdiv.symm.tendsto_nhds (by simpa only [mul_zero] using
      (hX.tendsto_modelCoalescenceProb_zero_of_hasRegularTail_one ht).const_mul (1 / 6 : ℝ))

/-- **Theorem 1(iv) (`\label{main}`(iv))**: if `HasRegularTail μ X 1 ℓ`, then the model lies in the
continuous-time domain of attraction of the Bolthausen–Sznitman coalescent with time scale
$c_N = \Phi_1^{(N)}(2)$, unconditionally on whether $\mathbb{E}[X_0]$ is finite or infinite. -/
theorem IsIIDPosSeq.inContinuousDomainOfAttraction_bolthausenSznitman_of_hasRegularTail
    [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X) {ℓ : ℝ → ℝ}
    (ht : HasRegularTail μ X 1 ℓ) :
    InContinuousDomainOfAttraction (fun N ↦ modelPhi μ X (N + 1))
      (fun N ↦ modelCoalescenceProb μ X (N + 1)) bolthausenSznitmanCoalescentLaw :=
  inContinuousDomainOfAttraction_bolthausenSznitmanCoalescentLaw
    (Eventually.of_forall fun N ↦ ⟨isCoalescentProbFamily_modelPhi hX (Nat.le_add_left 1 N),
      modelCoalescenceProb_pos hX (Nat.le_add_left 1 N)⟩)
    ((hX.tendsto_modelCoalescenceProb_zero_of_hasRegularTail_one ht).comp
      (tendsto_add_atTop_nat 1))
    (fun _ hk ↦ (hX.tendsto_modelPhi_div_of_hasRegularTail_one ht hk).comp
      (tendsto_add_atTop_nat 1))
    ((hX.tendsto_modelPhi_two_two_div_of_hasRegularTail_one ht).comp
      (tendsto_add_atTop_nat 1))

end BolthausenRegime

end Papers.arxiv_2106_10939
