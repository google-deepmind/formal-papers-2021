module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Piotrowski, Renato L. G. Cavalcante,
   "The fixed point iteration of positive concave mappings converges geometrically if a fixed
   point exists: implications to wireless systems", arXiv:2110.11055 (v6),
   https://arxiv.org/abs/2110.11055, DOI: https://doi.org/10.1109/TSP.2022.3207291. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11055.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Thompson Contractivity of Positive Concave Mappings

Formalization of Section 3.1 (`p19.tex`, lines 331–486) of Piotrowski and Cavalcante
(`arXiv:2110.11055v6`, DOI `10.1109/TSP.2022.3207291`) under standard Lean axioms:

1. **Global `c`-Lipschitz contraction characterization (`Lemma l1`, `eq.ssc_l1`)**:
   `isThompsonContraction_iff_rpow_le` and `exists_isThompsonContraction_iff_exists_rpow_le`.
2. **Local `c`-Lipschitz contraction criterion (`Corollary saved!`, `eq.ssc`)**:
   `exists_max_thompsonDist_of_compact_open` and `isLocalThompsonContraction_of_rpow_le`.
3. **Explicit local contraction factor and `Proposition l3`**:
   `contractionRateFun`, `contractionRateFun_lt_one`, `strictMonoOn_contractionRateFun`,
   `tendsto_contractionRateFun_one`, `tendsto_contractionRateFun_atTop`,
   `contractionRateFun_mem_Ioo`, `concave_smul_ge_one_le`, `exists_mu_bounded_away_on_compact`,
   `IsPositiveConcave.isLocalThompsonContraction_explicit`, and
   `IsPositiveConcave.isLocalThompsonContraction`.
4. **One-dimensional examples (`Example ex11`, `Example ex12`)**:
   `exampleEx11` (`f₁(x) = (1/2)x + 1/2` on `[1/2, 3/2]`) and
   `exampleEx12` (`f₂(x) = x + 1` on `[1/2, 3/2]`).
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2110_11055

/-! ### 1. Global Thompson Contraction Characterization (`Lemma l1`) -/

section GlobalCharacterization

private lemma thompsonDist_map_le_of_rpow_le {ι : Type*} [Finite ι]
    {f : (ι → ℝ) → (ι → ℝ)}
    (hf_maps : MapsTo f (Metric.PosOrthant ι) (Metric.PosOrthant ι))
    (hf_mono : ∀ x ∈ Metric.PosOrthant ι, ∀ y ∈ Metric.PosOrthant ι, x ≤ y → f x ≤ f y)
    {c : ℝ} (hc : 0 ≤ c) {x y : ι → ℝ}
    (hx : x ∈ Metric.PosOrthant ι) (hy : y ∈ Metric.PosOrthant ι)
    (hxy : ∀ lam : ℝ, 1 < lam → lam = Real.exp (Metric.thompsonDist x y) →
      f (lam • x) ≤ lam ^ c • f x ∧ f (lam • y) ≤ lam ^ c • f y) :
    Metric.thompsonDist (f x) (f y) ≤ c * Metric.thompsonDist x y := by
  have := Fintype.ofFinite ι
  by_cases heq : x = y
  · subst heq
    rw [Metric.thompsonDist_self (hf_maps hx)]
    exact mul_nonneg hc (Metric.thompsonDist_nonneg hx hx)
  · set d := Metric.thompsonDist x y
    have hd_pos : 0 < d := (Metric.thompsonDist_pos_iff hx hy).mpr heq
    set lam := Real.exp d
    have hlam_gt : 1 < lam := Real.one_lt_exp_iff.mpr hd_pos
    have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt
    have hsand_xy := (Metric.thompsonDist_le_iff_exp_mul hx hy hd_pos.le).mp le_rfl
    have hsand_yx :=
      (Metric.thompsonDist_le_iff_exp_mul hy hx hd_pos.le).mp
        (Metric.thompsonDist_comm x y ▸ le_rfl)
    have hx_le : x ≤ lam • y := fun i ↦ by
      simpa [Pi.smul_apply, smul_eq_mul] using (hsand_xy i).2
    have hy_le : y ≤ lam • x := fun i ↦ by
      simpa [Pi.smul_apply, smul_eq_mul] using (hsand_yx i).2
    have hlamx_mem : lam • x ∈ Metric.PosOrthant ι := Metric.PosOrthant.smul_mem hx hlam_pos
    have hlamy_mem : lam • y ∈ Metric.PosOrthant ι := Metric.PosOrthant.smul_mem hy hlam_pos
    have hmono_x : f x ≤ f (lam • y) := hf_mono x hx (lam • y) hlamy_mem hx_le
    have hmono_y : f y ≤ f (lam • x) := hf_mono y hy (lam • x) hlamx_mem hy_le
    obtain ⟨hrpow_x, hrpow_y⟩ := hxy lam hlam_gt rfl
    have hfx_le : f x ≤ lam ^ c • f y := hmono_x.trans hrpow_y
    have hfy_le : f y ≤ lam ^ c • f x := hmono_y.trans hrpow_x
    have hrpow_eq : lam ^ c = Real.exp (c * d) := by
      dsimp [lam]
      rw [Real.rpow_def_of_pos (Real.exp_pos d), Real.log_exp, mul_comm]
    have hcd_nn : 0 ≤ c * d := mul_nonneg hc hd_pos.le
    refine (Metric.thompsonDist_le_iff_exp_mul (hf_maps hx) (hf_maps hy) hcd_nn).mpr fun i ↦ ?_
    have h1 : f x i ≤ Real.exp (c * d) * f y i := by
      simpa [hrpow_eq, Pi.smul_apply, smul_eq_mul] using hfx_le i
    have h2 : f y i ≤ Real.exp (c * d) * f x i := by
      simpa [hrpow_eq, Pi.smul_apply, smul_eq_mul] using hfy_le i
    refine ⟨?_, h1⟩
    have hmul := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(c * d))).le
    have hcancel : Real.exp (-(c * d)) * Real.exp (c * d) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [← mul_assoc, hcancel, one_mul] at hmul
    exact hmul

/-- Characterization of global `c`-Lipschitz contractions with respect to Thompson's metric for
monotone self-maps of `Metric.PosOrthant ι` (`Lemma l1`, `eq.ssc_l1`). -/
theorem isThompsonContraction_iff_rpow_le {ι : Type*} [Finite ι] [Nonempty ι]
    {f : (ι → ℝ) → (ι → ℝ)}
    (hf_maps : MapsTo f (Metric.PosOrthant ι) (Metric.PosOrthant ι))
    (hf_mono : ∀ x ∈ Metric.PosOrthant ι, ∀ y ∈ Metric.PosOrthant ι, x ≤ y → f x ≤ f y)
    (c : ℝ) :
    IsThompsonContraction f c ↔
      c ∈ Set.Ico (0 : ℝ) 1 ∧
        ∀ x ∈ Metric.PosOrthant ι, ∀ lam : ℝ, 1 < lam → f (lam • x) ≤ lam ^ c • f x := by
  have := Fintype.ofFinite ι
  rw [isThompsonContraction_iff]
  constructor
  · rintro ⟨hc, hcontr⟩
    refine ⟨hc, fun x hx lam hlam ↦ ?_⟩
    have hlam_pos : 0 < lam := zero_lt_one.trans hlam
    have hlamx_mem : lam • x ∈ Metric.PosOrthant ι := Metric.PosOrthant.smul_mem hx hlam_pos
    have hlog_pos : 0 < Real.log lam := Real.log_pos hlam
    have hdist_eq : Metric.thompsonDist (lam • x) x = Real.log lam := by
      rw [Metric.thompsonDist_eq_sup'_abs_log hlamx_mem hx]
      have hterm : ∀ i : ι, |Real.log ((lam • x) i / x i)| = Real.log lam := fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [mul_div_cancel_right₀ lam (hx i).ne', abs_of_pos hlog_pos]
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ (hterm i).le
      · obtain ⟨i₀⟩ := ‹Nonempty ι›
        exact (hterm i₀).symm.le.trans
          (Finset.le_sup' (fun i ↦ |Real.log ((lam • x) i / x i)|) (Finset.mem_univ i₀))
    have hdist_le : Metric.thompsonDist (f (lam • x)) (f x) ≤ c * Real.log lam := by
      have h1 := hcontr (lam • x) hlamx_mem x hx
      rwa [hdist_eq] at h1
    have hcd_nn : 0 ≤ c * Real.log lam := mul_nonneg hc.1 hlog_pos.le
    have hsand :=
      (Metric.thompsonDist_le_iff_exp_mul (hf_maps hlamx_mem) (hf_maps hx) hcd_nn).mp hdist_le
    have hrpow_eq : Real.exp (c * Real.log lam) = lam ^ c := by
      rw [Real.rpow_def_of_pos hlam_pos, mul_comm]
    intro i
    simpa [hrpow_eq, Pi.smul_apply, smul_eq_mul] using (hsand i).2
  · rintro ⟨hc, hrpow⟩
    refine ⟨hc, fun x hx y hy ↦ ?_⟩
    exact thompsonDist_map_le_of_rpow_le hf_maps hf_mono hc.1 hx hy fun lam hlam _ ↦
      ⟨hrpow x hx lam hlam, hrpow y hy lam hlam⟩

/-- Existential characterization of global Thompson contractions (`Lemma l1`, `eq.ssc_l1`). -/
theorem exists_isThompsonContraction_iff_exists_rpow_le {ι : Type*} [Finite ι] [Nonempty ι]
    {f : (ι → ℝ) → (ι → ℝ)}
    (hf_maps : MapsTo f (Metric.PosOrthant ι) (Metric.PosOrthant ι))
    (hf_mono : ∀ x ∈ Metric.PosOrthant ι, ∀ y ∈ Metric.PosOrthant ι, x ≤ y → f x ≤ f y) :
    (∃ c : ℝ, IsThompsonContraction f c) ↔
      ∃ c ∈ Set.Ico (0 : ℝ) 1,
        ∀ x ∈ Metric.PosOrthant ι, ∀ lam : ℝ, 1 < lam → f (lam • x) ≤ lam ^ c • f x := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, (isThompsonContraction_iff_rpow_le hf_maps hf_mono c).mp hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, (isThompsonContraction_iff_rpow_le hf_maps hf_mono c).mpr hc⟩

end GlobalCharacterization

/-! ### 2. Local Contraction Criterion (`Corollary saved!`) -/

section LocalCriterion

/-- A compact subset `U ⊆ Metric.PosOrthant ι` containing a nonempty open set attains a strictly
positive maximum Thompson diameter `d₀ > 0` (`Corollary saved!`). -/
theorem exists_max_thompsonDist_of_compact_open {ι : Type*} [Finite ι] [Nonempty ι]
    {U : Set (ι → ℝ)} (hU_comp : IsCompact U) (hU_sub : U ⊆ Metric.PosOrthant ι)
    (hU_open : ∃ V : Set (ι → ℝ), IsOpen V ∧ V.Nonempty ∧ V ⊆ U) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ (∀ x ∈ U, ∀ y ∈ U, Metric.thompsonDist x y ≤ d₀) ∧
      ∃ x₀ ∈ U, ∃ y₀ ∈ U, Metric.thompsonDist x₀ y₀ = d₀ := by
  have := Fintype.ofFinite ι
  obtain ⟨V, hV_open, ⟨x₁, hx₁V⟩, hV_sub⟩ := hU_open
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV_open x₁ hx₁V
  let x₂ : ι → ℝ := x₁ + fun _ ↦ r / 2
  have hx₂_ball : x₂ ∈ Metric.ball x₁ r := by
    rw [Metric.mem_ball, dist_eq_norm, show x₂ - x₁ = fun _ ↦ r / 2 by ext i; simp [x₂]]
    rw [pi_norm_const, Real.norm_of_nonneg (by positivity)]
    linarith
  have hx₁U : x₁ ∈ U := hV_sub hx₁V
  have hx₂U : x₂ ∈ U := hV_sub (hr_sub hx₂_ball)
  have hx₁₂_ne : x₁ ≠ x₂ := by
    intro hEq
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have h0 := congrFun hEq i₀
    simp only [x₂, Pi.add_apply] at h0
    linarith
  let K : Set (ThompsonPos ι) := ThompsonPos.val ⁻¹' U
  have hK_comp : IsCompact K := (isCompact_preimage_val_iff_isCompact hU_sub).mpr hU_comp
  let p₁ : ThompsonPos ι := ⟨x₁, hU_sub hx₁U⟩
  let p₂ : ThompsonPos ι := ⟨x₂, hU_sub hx₂U⟩
  have hp₁K : p₁ ∈ K := hx₁U
  have hp₂K : p₂ ∈ K := hx₂U
  have hK_ne : K.Nonempty := ⟨p₁, hp₁K⟩
  obtain ⟨⟨q₀, r₀⟩, ⟨hq₀K, hr₀K⟩, hmax⟩ :=
    (hK_comp.prod hK_comp).exists_isMaxOn (hK_ne.prod hK_ne) continuous_dist.continuousOn
  refine ⟨dist q₀ r₀, ?_, ?_, q₀.val, hq₀K, r₀.val, hr₀K, rfl⟩
  · have hpos12 : 0 < dist p₁ p₂ := by
      rw [ThompsonPos.dist_eq]
      exact (Metric.thompsonDist_pos_iff (hU_sub hx₁U) (hU_sub hx₂U)).mpr hx₁₂_ne
    have hle : dist (p₁, p₂).1 (p₁, p₂).2 ≤ dist (q₀, r₀).1 (q₀, r₀).2 :=
      hmax (Set.mk_mem_prod hp₁K hp₂K)
    exact lt_of_lt_of_le hpos12 hle
  · intro x hxU y hyU
    have hle : dist ((⟨x, hU_sub hxU⟩ : ThompsonPos ι), (⟨y, hU_sub hyU⟩ : ThompsonPos ι)).1
        ((⟨x, hU_sub hxU⟩ : ThompsonPos ι), (⟨y, hU_sub hyU⟩ : ThompsonPos ι)).2 ≤
        dist (q₀, r₀).1 (q₀, r₀).2 :=
      hmax (Set.mk_mem_prod hxU hyU)
    simpa [ThompsonPos.dist_eq] using hle

/-- Sufficient `rpow`-scaling criterion on `(1, exp d₀]` for a monotone self-map of
`Metric.PosOrthant ι` to be a local Thompson contraction on `U`
(`Corollary saved!`, `eq.ssc`). -/
theorem isLocalThompsonContraction_of_rpow_le {ι : Type*} [Finite ι]
    {f : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)} (hU_sub : U ⊆ Metric.PosOrthant ι)
    {d₀ : ℝ} (_hd₀ : 0 < d₀)
    (hU_diam : ∀ x ∈ U, ∀ y ∈ U, Metric.thompsonDist x y ≤ d₀)
    (hf_maps : MapsTo f (Metric.PosOrthant ι) (Metric.PosOrthant ι))
    (hf_mono : ∀ x ∈ Metric.PosOrthant ι, ∀ y ∈ Metric.PosOrthant ι, x ≤ y → f x ≤ f y)
    {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1)
    (hrpow : ∀ x ∈ U, ∀ lam ∈ Set.Ioc (1 : ℝ) (Real.exp d₀), f (lam • x) ≤ lam ^ c • f x) :
    IsLocalThompsonContraction f U c := by
  refine isLocalThompsonContraction_iff.mpr ⟨hc, fun x hxU y hyU ↦ ?_⟩
  refine thompsonDist_map_le_of_rpow_le hf_maps hf_mono hc.1 (hU_sub hxU) (hU_sub hyU) ?_
  intro lam hlam hlam_eq
  have hlam_le : lam ≤ Real.exp d₀ := by
    rw [hlam_eq]
    exact Real.exp_le_exp.mpr (hU_diam x hxU y hyU)
  exact ⟨hrpow x hxU lam ⟨hlam, hlam_le⟩, hrpow y hyU lam ⟨hlam, hlam_le⟩⟩

end LocalCriterion

/-! ### 3. Explicit Local Contraction Factor and `Proposition l3` -/

section ContractionRate

/-- Explicit contraction factor `c(μ, λ) = log ((1 - μ) * λ + μ) / log λ` appearing in Step 3
of `Proposition l3` (`p19.tex`, lines 428–460). -/
noncomputable def contractionRateFun (μ lam : ℝ) : ℝ :=
  Real.log ((1 - μ) * lam + μ) / Real.log lam

/-- Definitional expansion of `contractionRateFun`. -/
theorem contractionRateFun_def :
    contractionRateFun = fun μ lam ↦ Real.log ((1 - μ) * lam + μ) / Real.log lam := by rfl

/-- Pointwise evaluation of `contractionRateFun`. -/
@[simp]
theorem contractionRateFun_apply (μ lam : ℝ) :
    contractionRateFun μ lam = Real.log ((1 - μ) * lam + μ) / Real.log lam := by rfl

/-- Upper bound `contractionRateFun μ lam < 1` for `μ ∈ (0, 1)` and `lam > 1` (`p19.tex:440`). -/
theorem contractionRateFun_lt_one {μ lam : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hlam : 1 < lam) :
    contractionRateFun μ lam < 1 := by
  rw [contractionRateFun_apply]
  have hs_gt : 1 < (1 - μ) * lam + μ := by nlinarith [hμ.1, hμ.2, hlam]
  have hs_lt : (1 - μ) * lam + μ < lam := by nlinarith [hμ.1, hμ.2, hlam]
  have hlog_pos : 0 < Real.log lam := Real.log_pos hlam
  exact (div_lt_one hlog_pos).mpr (Real.log_lt_log (by linarith) hs_lt)

/-- Strict monotonicity of `lam ↦ contractionRateFun μ lam` on `(1, ∞)` for `μ ∈ (0, 1)`, proved
via Cauchy's mean value theorem (`exists_ratio_hasDerivAt_eq_ratio_slope`) as in Step 4 of
`Proposition l3` (`p19.tex:434-460`). -/
theorem strictMonoOn_contractionRateFun {μ : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMonoOn (contractionRateFun μ) (Set.Ioi 1) := by
  let s : ℝ → ℝ := fun t ↦ (1 - μ) * t + μ
  let g : ℝ → ℝ := fun t ↦ Real.log (s t)
  have hs_pos : ∀ {t : ℝ}, 1 ≤ t → 0 < s t := fun {t} ht ↦ by
    dsimp [s]
    nlinarith [hμ.1, hμ.2]
  have hasDeriv_s : ∀ t : ℝ, HasDerivAt s (1 - μ) t := fun t ↦ by
    simpa [s] using (((hasDerivAt_id t).const_mul (1 - μ)).add_const μ)
  have hasDeriv_g : ∀ {t : ℝ}, 1 ≤ t → HasDerivAt g ((1 - μ) / s t) t := fun {t} ht ↦
    (hasDeriv_s t).log (hs_pos ht).ne'
  have hasDeriv_rate : ∀ {lam : ℝ}, 1 < lam →
      HasDerivAt (contractionRateFun μ)
        (((1 - μ) / s lam * Real.log lam - g lam * lam⁻¹) / (Real.log lam) ^ 2) lam := by
    intro lam hlam
    have hEq : contractionRateFun μ = fun t ↦ g t / Real.log t := by
      ext t
      simp [contractionRateFun_apply, g, s]
    rw [hEq]
    exact (hasDeriv_g hlam.le).div (Real.hasDerivAt_log (by linarith))
      (Real.log_pos hlam).ne'
  have hcont_on : ContinuousOn (contractionRateFun μ) (Set.Ioi 1) :=
    fun lam hlam ↦ (hasDeriv_rate hlam).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioi 1) hcont_on fun lam hlam ↦ ?_
  rw [isOpen_Ioi.interior_eq] at hlam
  have hlam' : (1 : ℝ) < lam := hlam
  have hlog_pos : 0 < Real.log lam := Real.log_pos hlam'
  have hs_lam_pos : 0 < s lam := hs_pos hlam'.le
  have hg_cont : ContinuousOn g (Set.Icc 1 lam) :=
    fun t ht ↦ (hasDeriv_g ht.1).continuousAt.continuousWithinAt
  have hlog_cont : ContinuousOn Real.log (Set.Icc 1 lam) :=
    Real.continuousOn_log.mono fun t ht ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)
  obtain ⟨ξ, hξ, hcmvt⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g (fun t ↦ (1 - μ) / s t) hlam'
    hg_cont (fun t ht ↦ hasDeriv_g ht.1.le) Real.log (fun t ↦ t⁻¹) hlog_cont
    (fun t ht ↦ Real.hasDerivAt_log (by linarith [ht.1]))
  have hs1 : s 1 = 1 := by simp [s]
  have hg1 : g 1 = 0 := by simp [g, hs1]
  rw [Real.log_one, sub_zero, hg1, sub_zero] at hcmvt
  have hξ_pos : 0 < ξ := by linarith [hξ.1]
  have hs_ξ_pos : 0 < s ξ := hs_pos hξ.1.le
  have hrate_eq : g lam / Real.log lam = (1 - μ) * ξ / s ξ := by
    field_simp [hlog_pos.ne', hs_ξ_pos.ne', hξ_pos.ne'] at hcmvt ⊢
    linarith
  have hc2_lt : (1 - μ) * ξ / s ξ < (1 - μ) * lam / s lam := by
    have hdiff : (1 - μ) * lam / s lam - (1 - μ) * ξ / s ξ =
        (1 - μ) * μ * (lam - ξ) / (s lam * s ξ) := by
      rw [div_sub_div _ _ hs_lam_pos.ne' hs_ξ_pos.ne']
      congr 1
      dsimp [s]
      ring
    have hnum_pos : 0 < (1 - μ) * μ * (lam - ξ) :=
      mul_pos (mul_pos (sub_pos.mpr hμ.2) hμ.1) (sub_pos.mpr hξ.2)
    have hpos_diff : 0 < (1 - μ) * lam / s lam - (1 - μ) * ξ / s ξ := by
      rw [hdiff]
      exact div_pos hnum_pos (mul_pos hs_lam_pos hs_ξ_pos)
    linarith
  have hrate_lt : g lam / Real.log lam < (1 - μ) * lam / s lam := hrate_eq ▸ hc2_lt
  have hnum_pos : 0 < (1 - μ) / s lam * Real.log lam - g lam * lam⁻¹ := by
    have hlam_pos : 0 < lam := by linarith
    have hsub_pos : 0 < (1 - μ) * lam / s lam - g lam / Real.log lam := sub_pos.mpr hrate_lt
    have hfac : (1 - μ) / s lam * Real.log lam - g lam * lam⁻¹ =
        (Real.log lam / lam) * ((1 - μ) * lam / s lam - g lam / Real.log lam) := by
      field_simp [hs_lam_pos.ne', hlog_pos.ne', hlam_pos.ne']
    rw [hfac]
    exact mul_pos (div_pos hlog_pos hlam_pos) hsub_pos
  have hderiv_eq : deriv (contractionRateFun μ) lam =
      ((1 - μ) / s lam * Real.log lam - g lam * lam⁻¹) / (Real.log lam) ^ 2 :=
    (hasDeriv_rate hlam').deriv
  rw [hderiv_eq]
  exact div_pos hnum_pos (sq_pos_of_pos hlog_pos)

/-- Right-hand limit `lim_{λ → 1⁺} contractionRateFun μ λ = 1 - μ` (`p19.tex:460`). -/
theorem tendsto_contractionRateFun_one {μ : ℝ} (_hμ : μ ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (contractionRateFun μ) (nhdsWithin 1 (Set.Ioi 1)) (nhds (1 - μ)) := by
  let g : ℝ → ℝ := fun t ↦ Real.log ((1 - μ) * t + μ)
  have hg_deriv : HasDerivAt g (1 - μ) 1 := by
    have hs1 : (1 - μ) * (1 : ℝ) + μ = 1 := by ring
    have hs_deriv : HasDerivAt (fun t ↦ (1 - μ) * t + μ) (1 - μ) 1 := by
      simpa using (((hasDerivAt_id (1 : ℝ)).const_mul (1 - μ)).add_const μ)
    have hl := hs_deriv.log (by rw [hs1]; exact one_ne_zero)
    simpa [g, hs1] using hl
  have hlog_deriv : HasDerivAt Real.log 1 1 := by
    simpa using Real.hasDerivAt_log one_ne_zero
  have hg_slope : Tendsto (slope g 1) (nhdsWithin 1 ({1}ᶜ)) (nhds (1 - μ)) :=
    hasDerivAt_iff_tendsto_slope.mp hg_deriv
  have hlog_slope : Tendsto (slope Real.log 1) (nhdsWithin 1 ({1}ᶜ)) (nhds 1) :=
    hasDerivAt_iff_tendsto_slope.mp hlog_deriv
  have hdiv : Tendsto (fun t ↦ slope g 1 t / slope Real.log 1 t)
      (nhdsWithin 1 ({1}ᶜ)) (nhds ((1 - μ) / 1)) :=
    hg_slope.div hlog_slope one_ne_zero
  have hdiv_gt : Tendsto (fun t ↦ slope g 1 t / slope Real.log 1 t)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (1 - μ)) := by
    rw [div_one] at hdiv
    exact hdiv.mono_left (nhdsWithin_mono 1 fun _ ht ↦ ne_of_gt ht)
  refine hdiv_gt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_ne : t - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht)
  have hg1 : g 1 = 0 := by
    have hs1 : (1 - μ) * (1 : ℝ) + μ = 1 := by ring
    dsimp [g]
    rw [hs1, Real.log_one]
  rw [slope_def_field, slope_def_field, hg1, Real.log_one, sub_zero, sub_zero,
    div_div_div_cancel_right₀ ht_ne, contractionRateFun_apply]

/-- Limit at infinity `lim_{λ → ∞} contractionRateFun μ λ = 1` (`p19.tex:460`). -/
theorem tendsto_contractionRateFun_atTop {μ : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (contractionRateFun μ) atTop (nhds 1) := by
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ.2
  have hterm : Tendsto (fun lam : ℝ ↦ (1 - μ) + μ / lam) atTop (nhds (1 - μ)) := by
    have hdiv : Tendsto (fun lam : ℝ ↦ μ / lam) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id : Tendsto id atTop atTop)
    simpa only [add_zero] using tendsto_const_nhds.add hdiv
  have hlog_term : Tendsto (fun lam : ℝ ↦ Real.log ((1 - μ) + μ / lam)) atTop
      (nhds (Real.log (1 - μ))) :=
    (Real.continuousAt_log h1μ.ne').tendsto.comp hterm
  have hquot : Tendsto (fun lam : ℝ ↦ Real.log ((1 - μ) + μ / lam) / Real.log lam)
      atTop (nhds 0) :=
    hlog_term.div_atTop Real.tendsto_log_atTop
  have hsum : Tendsto (fun lam : ℝ ↦ 1 + Real.log ((1 - μ) + μ / lam) / Real.log lam)
      atTop (nhds 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hquot
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with lam hlam
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  have harg_pos : 0 < (1 - μ) + μ / lam := add_pos h1μ (div_pos hμ.1 hlam_pos)
  have hprod : (1 - μ) * lam + μ = lam * ((1 - μ) + μ / lam) := by
    field_simp [hlam_pos.ne']
  have hlog_ne : Real.log lam ≠ 0 := (Real.log_pos hlam).ne'
  rw [contractionRateFun_apply, hprod, Real.log_mul hlam_pos.ne' harg_pos.ne', add_div,
    div_self hlog_ne]

/-- Range enclosure `1 - μ < contractionRateFun μ lam < 1` for `μ ∈ (0, 1)` and `1 < lam`
(`p19.tex:457-460`). -/
theorem contractionRateFun_mem_Ioo {μ lam : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hlam : 1 < lam) :
    contractionRateFun μ lam ∈ Set.Ioo (1 - μ) 1 := by
  refine ⟨?_, contractionRateFun_lt_one hμ hlam⟩
  let lam' : ℝ := (1 + lam) / 2
  have h1_lt : 1 < lam' := by dsimp [lam']; linarith
  have hlt_lam : lam' < lam := by dsimp [lam']; linarith
  have hmono := strictMonoOn_contractionRateFun hμ
  have hle_lam' : 1 - μ ≤ contractionRateFun μ lam' := by
    refine le_of_tendsto (tendsto_contractionRateFun_one hμ) ?_
    filter_upwards [Ioo_mem_nhdsGT (α := ℝ) h1_lt] with t ht
    exact (hmono ht.1 h1_lt ht.2).le
  exact lt_of_le_of_lt hle_lam' (hmono h1_lt hlam hlt_lam)

/-- Step 1 of `Proposition l3` (`eq.c1`, `p19.tex:393-412`): if `f` is coordinatewise concave on
`OrthantMonotone.nonnegOrthant ι`, then `f (lam • x) ≤ lam • f x + (1 - lam) • f 0` for all
`x ∈ OrthantMonotone.nonnegOrthant ι` and `1 < lam`. -/
theorem concave_smul_ge_one_le {ι : Type*} {f : (ι → ℝ) → (ι → ℝ)}
    (hf_conc : ∀ i : ι, ConcaveOn ℝ (OrthantMonotone.nonnegOrthant ι) (fun y ↦ f y i))
    {x : ι → ℝ} (hx : x ∈ OrthantMonotone.nonnegOrthant ι)
    {lam : ℝ} (hlam : 1 < lam) :
    f (lam • x) ≤ lam • f x + (1 - lam) • f 0 := by
  intro i
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  have hlam_ne : lam ≠ 0 := hlam_pos.ne'
  have hlamx : lam • x ∈ OrthantMonotone.nonnegOrthant ι := fun j ↦ mul_nonneg hlam_pos.le (hx j)
  have h0 : (0 : ι → ℝ) ∈ OrthantMonotone.nonnegOrthant ι :=
    OrthantMonotone.zero_mem_nonnegOrthant ι
  have ha : 0 ≤ lam⁻¹ := inv_nonneg.mpr hlam_pos.le
  have hb : 0 ≤ 1 - lam⁻¹ := sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hlam).le
  have hcomb : lam⁻¹ • (lam • x) + (1 - lam⁻¹) • (0 : ι → ℝ) = x := by
    rw [smul_smul, inv_mul_cancel₀ hlam_ne, one_smul, smul_zero, add_zero]
  have hconc := (hf_conc i).2 hlamx h0 ha hb (by ring)
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hconc
  have hmul := mul_le_mul_of_nonneg_left hconc hlam_pos.le
  have hleft : lam * (lam⁻¹ * f (lam • x) i + (1 - lam⁻¹) * f 0 i) =
      f (lam • x) i + (lam - 1) * f 0 i := by
    field_simp [hlam_ne]
  rw [hleft] at hmul
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

/-- Step 2 of `Proposition l3` (`p19.tex:414-417`): for any continuous positive concave mapping
`f` and any nonempty compact `U ⊆ OrthantMonotone.nonnegOrthant ι`, there exists `μ ∈ (0, 1)`
such that `μ • f x ≤ f 0` for all `x ∈ U`. -/
theorem exists_mu_bounded_away_on_compact {ι : Type*} [Finite ι] [Nonempty ι]
    {f : (ι → ℝ) → (ι → ℝ)} (hf : Optimization.IsPositiveConcave f)
    (hf_cont : ContinuousOn f (OrthantMonotone.nonnegOrthant ι))
    {U : Set (ι → ℝ)} (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    (hU_sub : U ⊆ OrthantMonotone.nonnegOrthant ι) :
    ∃ μ ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ U, μ • f x ≤ f 0 := by
  have := Fintype.ofFinite ι
  have hmax_i : ∀ i : ι, ∃ x ∈ U, IsMaxOn (fun y : ι → ℝ ↦ f y i) U x := fun i ↦
    hU_comp.exists_isMaxOn hU_ne ((continuous_apply i).comp_continuousOn (hf_cont.mono hU_sub))
  choose xMax hxMax_mem hxMax_isMax using hmax_i
  let r : ι → ℝ := fun i ↦ min (1 / 2) (f 0 i / f (xMax i) i)
  let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty r
  have hr_pos : ∀ i : ι, 0 < r i := fun i ↦ by
    have hf0 : 0 < f 0 i := hf.pos 0 (OrthantMonotone.zero_mem_nonnegOrthant ι) i
    have hfx : 0 < f (xMax i) i := hf.pos (xMax i) (hU_sub (hxMax_mem i)) i
    exact lt_min (by norm_num) (div_pos hf0 hfx)
  have hμ_pos : 0 < μ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr_pos i
  have hμ_lt_one : μ < 1 := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (Finset.inf'_le r (Finset.mem_univ i₀)).trans_lt
      ((min_le_left _ _).trans_lt (by norm_num))
  refine ⟨μ, ⟨hμ_pos, hμ_lt_one⟩, fun x hxU i ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  have hfx_pos : 0 < f (xMax i) i := hf.pos (xMax i) (hU_sub (hxMax_mem i)) i
  have hle_max : f x i ≤ f (xMax i) i := hxMax_isMax i hxU
  have hμ_le_div : μ ≤ f 0 i / f (xMax i) i :=
    (Finset.inf'_le r (Finset.mem_univ i)).trans (min_le_right _ _)
  calc
    μ * f x i ≤ μ * f (xMax i) i := mul_le_mul_of_nonneg_left hle_max hμ_pos.le
    _ ≤ (f 0 i / f (xMax i) i) * f (xMax i) i := mul_le_mul_of_nonneg_right hμ_le_div hfx_pos.le
    _ = f 0 i := div_mul_cancel₀ _ hfx_pos.ne'

/-- Explicit local contraction factor (`Proposition l3`, Step 5, `p19.tex:462-470`): given a
Thompson diameter bound `d₀ > 0` on `U ⊆ Metric.PosOrthant ι` and `μ ∈ (0, 1)` with
`μ • f x ≤ f 0` on `U`, `contractionRateFun μ (Real.exp d₀) ∈ (0, 1)` is a local Thompson
contraction factor of `f` on `U`. -/
theorem IsPositiveConcave.isLocalThompsonContraction_explicit {ι : Type*} [Finite ι] [Nonempty ι]
    {f : (ι → ℝ) → (ι → ℝ)} (hf : Optimization.IsPositiveConcave f)
    {U : Set (ι → ℝ)} (hU_sub : U ⊆ Metric.PosOrthant ι)
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hU_diam : ∀ x ∈ U, ∀ y ∈ U, Metric.thompsonDist x y ≤ d₀)
    {μ : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 1)
    (hμ_bd : ∀ x ∈ U, μ • f x ≤ f 0) :
    contractionRateFun μ (Real.exp d₀) ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsLocalThompsonContraction f U (contractionRateFun μ (Real.exp d₀)) := by
  have := Fintype.ofFinite ι
  set lam₀ : ℝ := Real.exp d₀
  have hlam₀_gt : 1 < lam₀ := Real.one_lt_exp_iff.mpr hd₀
  set c : ℝ := contractionRateFun μ lam₀
  have hc_sub : c ∈ Set.Ioo (1 - μ) 1 := contractionRateFun_mem_Ioo hμ hlam₀_gt
  have hc_mem : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans (sub_pos.mpr hμ.2) hc_sub.1, hc_sub.2⟩
  have hf_maps : MapsTo f (Metric.PosOrthant ι) (Metric.PosOrthant ι) := fun x hx i ↦
    hf.pos x (fun j ↦ (hx j).le) i
  have hf_mono : ∀ x ∈ Metric.PosOrthant ι, ∀ y ∈ Metric.PosOrthant ι, x ≤ y → f x ≤ f y :=
    fun x hx y _ hxy ↦ hf.isStandardInterference.mono y x (fun j ↦ (hx j).le) hxy
  refine ⟨hc_mem, isLocalThompsonContraction_of_rpow_le hU_sub hd₀ hU_diam hf_maps hf_mono
    ⟨hc_mem.1.le, hc_mem.2⟩ fun x hxU lam hlam ↦ ?_⟩
  have hlam_gt : 1 < lam := hlam.1
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt
  have hx_nn : x ∈ OrthantMonotone.nonnegOrthant ι := fun i ↦ (hU_sub hxU i).le
  have hstep1 := concave_smul_ge_one_le hf.concaveOn hx_nn hlam_gt
  have hc_lam_le : contractionRateFun μ lam ≤ c := by
    rcases eq_or_lt_of_le hlam.2 with rfl | hlt
    · exact le_rfl
    · exact ((strictMonoOn_contractionRateFun hμ) hlam_gt hlam₀_gt hlt).le
  intro i
  have h1m_nonpos : 1 - lam ≤ 0 := by linarith
  have hstep2 : (1 - lam) * f 0 i ≤ (1 - lam) * (μ * f x i) := by
    have hbd_i := hμ_bd x hxU i
    simp only [Pi.smul_apply, smul_eq_mul] at hbd_i
    exact mul_le_mul_of_nonpos_left hbd_i h1m_nonpos
  have hbound_c2 : f (lam • x) i ≤ ((1 - μ) * lam + μ) * f x i := by
    have h1 := hstep1 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    linarith
  have hs_pos : 0 < (1 - μ) * lam + μ := by nlinarith [hμ.1, hμ.2, hlam_gt]
  have hlog_ne : Real.log lam ≠ 0 := (Real.log_pos hlam_gt).ne'
  have hrpow_exact : lam ^ contractionRateFun μ lam = (1 - μ) * lam + μ := by
    rw [contractionRateFun_apply, Real.rpow_def_of_pos hlam_pos, mul_div_cancel₀ _ hlog_ne,
      Real.exp_log hs_pos]
  have hrpow_le : lam ^ contractionRateFun μ lam ≤ lam ^ c :=
    Real.rpow_le_rpow_of_exponent_le hlam_gt.le hc_lam_le
  have hfx_pos : 0 < f x i := hf.pos x hx_nn i
  calc
    f (lam • x) i ≤ ((1 - μ) * lam + μ) * f x i := hbound_c2
    _ = lam ^ contractionRateFun μ lam * f x i := by rw [hrpow_exact]
    _ ≤ lam ^ c * f x i := mul_le_mul_of_nonneg_right hrpow_le hfx_pos.le
    _ = (lam ^ c • f x) i := by simp [Pi.smul_apply, smul_eq_mul]

/-- **Proposition `l3` (`p19.tex:388-470`)**: every continuous positive concave mapping on
`OrthantMonotone.nonnegOrthant ι` is a local `c`-Lipschitz contraction with respect to Thompson's
metric on any compact subset `U ⊆ Metric.PosOrthant ι` containing a nonempty open set, for some
`c ∈ (0, 1)`. -/
theorem IsPositiveConcave.isLocalThompsonContraction {ι : Type*} [Finite ι] [Nonempty ι]
    {f : (ι → ℝ) → (ι → ℝ)} (hf : Optimization.IsPositiveConcave f)
    (hf_cont : ContinuousOn f (OrthantMonotone.nonnegOrthant ι))
    {U : Set (ι → ℝ)} (hU_comp : IsCompact U) (hU_sub : U ⊆ Metric.PosOrthant ι)
    (hU_open : ∃ V : Set (ι → ℝ), IsOpen V ∧ V.Nonempty ∧ V ⊆ U) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, IsLocalThompsonContraction f U c := by
  obtain ⟨d₀, hd₀, hU_diam, _⟩ := exists_max_thompsonDist_of_compact_open hU_comp hU_sub hU_open
  obtain ⟨_, _, ⟨x₁, hx₁V⟩, hV_sub⟩ := hU_open
  have hU_ne : U.Nonempty := ⟨x₁, hV_sub hx₁V⟩
  have hU_nn : U ⊆ OrthantMonotone.nonnegOrthant ι := fun x hxU i ↦ (hU_sub hxU i).le
  obtain ⟨μ, hμ, hμ_bd⟩ := exists_mu_bounded_away_on_compact hf hf_cont hU_comp hU_ne hU_nn
  obtain ⟨hc_mem, hcontr⟩ :=
    IsPositiveConcave.isLocalThompsonContraction_explicit hf hU_sub hd₀ hU_diam hμ hμ_bd
  exact ⟨contractionRateFun μ (Real.exp d₀), hc_mem, hcontr⟩

end ContractionRate

/-! ### 4. Examples `ex11` and `ex12` (`p19.tex`, lines 479–485) -/

section Examples

private lemma convex_nonnegOrthant (ι : Type*) :
    Convex ℝ (OrthantMonotone.nonnegOrthant ι) := by
  intro x hx y hy a b ha hb _ i
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

private lemma affineOneDim_isPositiveConcave {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Optimization.IsPositiveConcave (fun x : Fin 1 → ℝ ↦ a • x + fun _ ↦ b) := by
  refine ⟨fun x hx i ↦ ?_, fun i ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [mul_nonneg ha (hx i)]
  · refine ⟨convex_nonnegOrthant (Fin 1), fun x _ y _ s t _ _ hst ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have heq : s * (a * x i + b) + t * (a * y i + b) = a * (s * x i + t * y i) + b := by
      calc
        s * (a * x i + b) + t * (a * y i + b)
            = a * (s * x i + t * y i) + (s + t) * b := by ring
        _ = a * (s * x i + t * y i) + b := by rw [hst, one_mul]
    exact heq.le

private lemma affineOneDim_continuousOn (a b : ℝ) :
    ContinuousOn (fun x : Fin 1 → ℝ ↦ a • x + fun _ ↦ b)
      (OrthantMonotone.nonnegOrthant (Fin 1)) := by
  have hcont : Continuous (fun x : Fin 1 → ℝ ↦ a • x + fun _ ↦ b) :=
    (continuous_id.const_smul a).add continuous_const
  exact hcont.continuousOn

private lemma exInterval_properties :
    let U : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)}
    IsCompact U ∧ U ⊆ Metric.PosOrthant (Fin 1) ∧
      (∃ V : Set (Fin 1 → ℝ), IsOpen V ∧ V.Nonempty ∧ V ⊆ U) ∧
      (∀ x ∈ U, ∀ y ∈ U, Metric.thompsonDist x y ≤ Real.log 3) ∧
      (∃ x₀ ∈ U, ∃ y₀ ∈ U, Metric.thompsonDist x₀ y₀ = Real.log 3) := by
  intro U
  have hU_pi : U = Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (1 / 2 : ℝ) (3 / 2)) := by
    ext x
    simp only [U, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro hx i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      exact hx
    · intro h; exact h 0
  have hU_comp : IsCompact U := by
    rw [hU_pi]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hU_sub : U ⊆ Metric.PosOrthant (Fin 1) := fun x hx i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have hmem : (1 / 2 : ℝ) ≤ x 0 := hx.1
    linarith
  have hU_open : ∃ V : Set (Fin 1 → ℝ), IsOpen V ∧ V.Nonempty ∧ V ⊆ U := by
    refine ⟨{x | x 0 ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2)}, ?_, ?_, ?_⟩
    · exact isOpen_Ioo.preimage (continuous_apply 0)
    · exact ⟨fun _ ↦ 1, by norm_num⟩
    · intro x hx; exact ⟨hx.1.le, hx.2.le⟩
  have hdiam : ∀ x ∈ U, ∀ y ∈ U, Metric.thompsonDist x y ≤ Real.log 3 := by
    intro x hx y hy
    rw [Metric.thompsonDist_eq_sup'_abs_log (hU_sub hx) (hU_sub hy)]
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have hx_lo : (1 / 2 : ℝ) ≤ x 0 := hx.1
    have hx_hi : x 0 ≤ 3 / 2 := hx.2
    have hy_lo : (1 / 2 : ℝ) ≤ y 0 := hy.1
    have hy_hi : y 0 ≤ 3 / 2 := hy.2
    have hy_pos : 0 < y 0 := by linarith
    have hdiv_lo : (1 / 3 : ℝ) ≤ x 0 / y 0 := by
      rw [le_div_iff₀ hy_pos]
      linarith
    have hdiv_hi : x 0 / y 0 ≤ 3 := by
      rw [div_le_iff₀ hy_pos]
      linarith
    have hlog_lo : -Real.log 3 ≤ Real.log (x 0 / y 0) := by
      rw [← Real.log_inv]
      have hinv : (3 : ℝ)⁻¹ = 1 / 3 := by norm_num
      rw [hinv]
      exact Real.log_le_log (by norm_num) hdiv_lo
    have hlog_hi : Real.log (x 0 / y 0) ≤ Real.log 3 :=
      Real.log_le_log (div_pos (by linarith) hy_pos) hdiv_hi
    exact abs_le.mpr ⟨hlog_lo, hlog_hi⟩
  have hattain : ∃ x₀ ∈ U, ∃ y₀ ∈ U, Metric.thompsonDist x₀ y₀ = Real.log 3 := by
    refine ⟨fun _ ↦ (1 / 2 : ℝ), by norm_num [U], fun _ ↦ (3 / 2 : ℝ), by norm_num [U], ?_⟩
    have hx₀ : (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) ∈ Metric.PosOrthant (Fin 1) := fun _ ↦ by norm_num
    have hy₀ : (fun _ : Fin 1 ↦ (3 / 2 : ℝ)) ∈ Metric.PosOrthant (Fin 1) := fun _ ↦ by norm_num
    rw [Metric.thompsonDist_eq_sup'_abs_log hx₀ hy₀]
    have hval : (fun _ : Fin 1 ↦ |Real.log ((1 / 2 : ℝ) / (3 / 2 : ℝ))|) =
        fun _ : Fin 1 ↦ Real.log 3 := by
      ext i
      have hdiv : (1 / 2 : ℝ) / (3 / 2 : ℝ) = (3 : ℝ)⁻¹ := by norm_num
      rw [hdiv, Real.log_inv, abs_neg, abs_of_pos (Real.log_pos (by norm_num))]
    rw [hval]
    exact le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun _ : Fin 1 ↦ Real.log 3) (Finset.mem_univ (0 : Fin 1)))
  exact ⟨hU_comp, hU_sub, hU_open, hdiam, hattain⟩

private lemma contractionRateFun_oneThird_three_props :
    contractionRateFun (1 / 3) 3 = Real.log (7 / 3) / Real.log 3 ∧
      contractionRateFun (1 / 3) 3 ∈ Set.Ioo (77 / 100 : ℝ) (78 / 100) := by
  have heq : contractionRateFun (1 / 3) 3 = Real.log (7 / 3) / Real.log 3 := by
    rw [contractionRateFun_apply]
    norm_num
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlo : (77 / 100 : ℝ) < Real.log (7 / 3) / Real.log 3 := by
    rw [lt_div_iff₀ hlog3]
    have hpow : (3 : ℝ) ^ 177 < (7 : ℝ) ^ 100 := by norm_num
    have hpow' : (3 : ℝ) ^ 77 < (7 / 3 : ℝ) ^ 100 := by
      rw [div_pow, lt_div_iff₀ (by positivity), ← pow_add]
      exact hpow
    have hlog_pow := Real.log_lt_log (by positivity) hpow'
    rw [Real.log_pow, Real.log_pow] at hlog_pow
    linarith
  have hhi : Real.log (7 / 3) / Real.log 3 < (78 / 100 : ℝ) := by
    rw [div_lt_iff₀ hlog3]
    have hpow : (7 : ℝ) ^ 50 < (3 : ℝ) ^ 89 := by norm_num
    have hpow' : (7 / 3 : ℝ) ^ 50 < (3 : ℝ) ^ 39 := by
      rw [div_pow, div_lt_iff₀ (by positivity), ← pow_add]
      exact hpow
    have hlog_pow := Real.log_lt_log (by positivity) hpow'
    rw [Real.log_pow, Real.log_pow] at hlog_pow
    linarith
  exact ⟨heq, heq ▸ ⟨hlo, hhi⟩⟩

/-- **Example `ex11` (`p19.tex:479-481`)**: `f₁ x = (1/2) • x + 1/2` on `U = [1/2, 3/2]` in
`Fin 1 → ℝ` maps `U` into `U`, admits `μ = 1/3` and `λ₀ = 3` (`max d_T = log 3`), is a local
Thompson contraction on `U` with `c = log (7/3) / log 3 ∈ (0.77, 0.78)`, and has `x⋆ = 1` as
its unique fixed point in `U`. -/
theorem exampleEx11 :
    let f₁ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x ↦ (1 / 2 : ℝ) • x + fun _ ↦ (1 / 2 : ℝ)
    let U : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)}
    let c : ℝ := contractionRateFun (1 / 3) 3
    Optimization.IsPositiveConcave f₁ ∧
      ContinuousOn f₁ (OrthantMonotone.nonnegOrthant (Fin 1)) ∧
      MapsTo f₁ U U ∧
      IsCompact U ∧ U ⊆ Metric.PosOrthant (Fin 1) ∧
      (∃ V : Set (Fin 1 → ℝ), IsOpen V ∧ V.Nonempty ∧ V ⊆ U) ∧
      (∀ x ∈ U, ∀ y ∈ U, Metric.thompsonDist x y ≤ Real.log 3) ∧
      (∃ x₀ ∈ U, ∃ y₀ ∈ U, Metric.thompsonDist x₀ y₀ = Real.log 3) ∧
      (∀ x ∈ U, (1 / 3 : ℝ) • f₁ x ≤ f₁ 0) ∧
      c = Real.log (7 / 3) / Real.log 3 ∧
      c ∈ Set.Ioo (77 / 100 : ℝ) (78 / 100) ∧
      IsLocalThompsonContraction f₁ U c ∧
      (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ U ∧
      f₁ (fun _ ↦ (1 : ℝ)) = (fun _ ↦ (1 : ℝ)) ∧
      (∀ y ∈ U, f₁ y = y → y = fun _ ↦ (1 : ℝ)) := by
  intro f₁ U c
  have hf_pc : Optimization.IsPositiveConcave f₁ :=
    affineOneDim_isPositiveConcave (by norm_num) (by norm_num)
  have hf_cont : ContinuousOn f₁ (OrthantMonotone.nonnegOrthant (Fin 1)) :=
    affineOneDim_continuousOn (1 / 2) (1 / 2)
  have hmaps : MapsTo f₁ U U := fun x hx ↦ by
    refine ⟨?_, ?_⟩ <;> simp only [f₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      linarith [hx.1, hx.2]
  obtain ⟨hU_comp, hU_sub, hU_open, hdiam, hattain⟩ := exInterval_properties
  have hμ_bd : ∀ x ∈ U, (1 / 3 : ℝ) • f₁ x ≤ f₁ 0 := fun x hx i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [f₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linarith [hx.2]
  have hd₀ : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hcontr_exp :=
    IsPositiveConcave.isLocalThompsonContraction_explicit hf_pc hU_sub hd₀ hdiam
      (by norm_num : (1 / 3 : ℝ) ∈ Set.Ioo 0 1) hμ_bd
  have hcontr : IsLocalThompsonContraction f₁ U c := by
    have h := hcontr_exp.2
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 3)] at h
    exact h
  obtain ⟨hc_eq, hc_Ioo⟩ := contractionRateFun_oneThird_three_props
  have hxStar_mem : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ U := by norm_num [U]
  have hxStar_fix : f₁ (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
    ext i
    simp [f₁]
    norm_num
  have hxStar_uniq : ∀ y ∈ U, f₁ y = y → y = fun _ ↦ (1 : ℝ) := by
    intro y _ hfy
    ext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have h0 := congrFun hfy 0
    simp only [f₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
    linarith
  exact ⟨hf_pc, hf_cont, hmaps, hU_comp, hU_sub, hU_open, hdiam, hattain, hμ_bd,
    hc_eq, hc_Ioo, hcontr, hxStar_mem, hxStar_fix, hxStar_uniq⟩

/-- **Example `ex12` (`p19.tex:483-485`)**: `f₂ x = x + 1` on `U = [1/2, 3/2]` in `Fin 1 → ℝ`
admits the same `μ = 1/3`, `λ₀ = 3`, and local Thompson contraction factor
`c = log (7/3) / log 3 ∈ (0.77, 0.78)` as `f₁`, yet fails `MapsTo f₂ U U` and has no fixed point
in `U`. -/
theorem exampleEx12 :
    let f₂ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x ↦ x + fun _ ↦ (1 : ℝ)
    let U : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)}
    let c : ℝ := contractionRateFun (1 / 3) 3
    Optimization.IsPositiveConcave f₂ ∧
      ContinuousOn f₂ (OrthantMonotone.nonnegOrthant (Fin 1)) ∧
      (∀ x ∈ U, (1 / 3 : ℝ) • f₂ x ≤ f₂ 0) ∧
      c = Real.log (7 / 3) / Real.log 3 ∧
      c ∈ Set.Ioo (77 / 100 : ℝ) (78 / 100) ∧
      IsLocalThompsonContraction f₂ U c ∧
      ¬ MapsTo f₂ U U ∧
      (∀ x ∈ U, f₂ x ≠ x) := by
  intro f₂ U c
  have hf_eq : f₂ = fun x ↦ (1 : ℝ) • x + fun _ ↦ (1 : ℝ) := by
    ext x i
    simp [f₂]
  have hf_pc : Optimization.IsPositiveConcave f₂ := by
    rw [hf_eq]
    exact affineOneDim_isPositiveConcave zero_le_one zero_lt_one
  have hf_cont : ContinuousOn f₂ (OrthantMonotone.nonnegOrthant (Fin 1)) := by
    rw [hf_eq]
    exact affineOneDim_continuousOn 1 1
  obtain ⟨_, hU_sub, _, hdiam, _⟩ := exInterval_properties
  have hμ_bd : ∀ x ∈ U, (1 / 3 : ℝ) • f₂ x ≤ f₂ 0 := fun x hx i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [f₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linarith [hx.2]
  have hd₀ : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hcontr_exp :=
    IsPositiveConcave.isLocalThompsonContraction_explicit hf_pc hU_sub hd₀ hdiam
      (by norm_num : (1 / 3 : ℝ) ∈ Set.Ioo 0 1) hμ_bd
  have hcontr : IsLocalThompsonContraction f₂ U c := by
    have h := hcontr_exp.2
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 3)] at h
    exact h
  obtain ⟨hc_eq, hc_Ioo⟩ := contractionRateFun_oneThird_three_props
  have hnot_maps : ¬ MapsTo f₂ U U := by
    intro hmaps
    have h32 : (fun _ : Fin 1 ↦ (3 / 2 : ℝ)) ∈ U := by norm_num [U]
    have hmem := hmaps h32
    have hle := hmem.2
    simp only [f₂, Pi.add_apply] at hle
    linarith
  have hno_fix : ∀ x ∈ U, f₂ x ≠ x := by
    intro x _ hfix
    have h0 := congrFun hfix 0
    simp only [f₂, Pi.add_apply] at h0
    linarith
  exact ⟨hf_pc, hf_cont, hμ_bd, hc_eq, hc_Ioo, hcontr, hnot_maps, hno_fix⟩

end Examples

end Papers.arxiv_2110_11055
