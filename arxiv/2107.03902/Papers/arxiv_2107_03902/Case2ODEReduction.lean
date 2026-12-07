module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yating Niu, "Liouville type theorem of
   integral equation with anisotropic struture", arXiv:2107.03902,
   https://arxiv.org/abs/2107.03902. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_03902.Defs
public import Papers.arxiv_2107_03902.HarmonicKernel1D
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2107_03902.MovingPlanes

/-!
# Case-2 1D Anisotropic ODE Reductions

This module derives the Case-2 1D anisotropic ODE reductions for vertical-only solutions of both
the single integral equation (Section 3, lines 690–699) and the integral system (Section 4,
lines 834–848) of Yating Niu, *Liouville type theorem of integral equation with anisotropic
structure* (`arXiv:2107.03902v2`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2107_03902

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

variable {n : ℕ}

/-! ### Part 3: Case-2 1D Anisotropic ODE Reductions -/

private noncomputable def vertPt (n : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  joinLast n 0 t

private theorem continuous_vertPt (n : ℕ) [NeZero n] : Continuous (vertPt n) := by
  have hpi : Continuous (fun t : ℝ ↦ fun i : Fin n ↦ if i.val < n - 1 then (0 : ℝ) else t) :=
    continuous_pi fun i ↦ by
      by_cases h : i.val < n - 1
      · simp only [h, ↓reduceIte]; exact continuous_const
      · simp only [h, ↓reduceIte]; exact continuous_id
  have heq : vertPt n = (EuclideanSpace.equiv (Fin n) ℝ).symm ∘
      fun t : ℝ ↦ fun i : Fin n ↦ if i.val < n - 1 then (0 : ℝ) else t := by
    ext t i
    by_cases h : i.val < n - 1
    · simp [vertPt, h]
    · have hlast : i = lastIdx n := by
        ext; have := i.isLt; have := NeZero.pos n; rw [val_lastIdx]; omega
      subst hlast; simp [vertPt]
  rw [heq]
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp hpi

private theorem vertPt_lastIdx (n : ℕ) [NeZero n] (t : ℝ) :
    vertPt n t (lastIdx n) = t :=
  joinLast_lastIdx n 0 t

private theorem vertPt_mem_closedUpperHalfSpace (n : ℕ) [NeZero n] {t : ℝ} (ht : 0 ≤ t) :
    vertPt n t ∈ closedUpperHalfSpace n := by
  rw [mem_closedUpperHalfSpace_iff, vertPt_lastIdx]; exact ht

private theorem vertPt_mem_upperHalfSpace (n : ℕ) [NeZero n] {t : ℝ} (ht : 0 < t) :
    vertPt n t ∈ upperHalfSpace n := by
  rw [mem_upperHalfSpace_iff, vertPt_lastIdx]; exact ht

private theorem ode_of_vertical_integral_eq [NeZero n] (hn : 3 ≤ n) {b : ℝ} (hb : 1 < b)
    {uTilde h : ℝ → ℝ}
    (hu_cont : ContinuousOn uTilde (Ici 0))
    (hu_pos : ∀ t ≥ 0, 0 < uTilde t)
    (hh_cont : ContinuousOn h (Ici 0))
    (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t)
    (hint_eq : ∀ x ∈ upperHalfSpace n,
      IntegrableOn (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * h (y (lastIdx n)))
        (upperHalfSpace n) volume ∧
      uTilde (x (lastIdx n)) =
        ∫ y in upperHalfSpace n, greenKernelK b x y * y (lastIdx n) ^ b * h (y (lastIdx n))) :
    ContDiff ℝ 2 (fun t ↦ uTilde |t|) ∧
      (∀ t ≥ 0,
        t ^ b * deriv (deriv (fun r ↦ uTilde |r|)) t +
          b * t ^ (b - 1) * deriv (fun r ↦ uTilde |r|) t + t ^ b * h t = 0) ∧
      deriv (fun r ↦ uTilde |r|) 0 = 0 := by
  have hb0 : 0 < b := by linarith
  have hb1 : 0 < b - 1 := sub_pos.mpr hb
  have hopen : MeasurableSet (upperHalfSpace n) := by
    rw [upperHalfSpace_def]
    exact (isOpen_lt continuous_const (EuclideanSpace.proj (lastIdx n)).continuous).measurableSet
  -- Step 1: 1D integral representation on `(0, ∞)` via Tonelli
  have h1d : ∀ t : ℝ, 0 < t →
      IntegrableOn (fun s : ℝ ↦ s * h s) (Ioi t) volume ∧
      uTilde t = (b - 1)⁻¹ *
        (t ^ (1 - b) * (∫ s in (0 : ℝ)..t, s ^ b * h s) + ∫ s in Ioi t, s * h s) := by
    intro t ht
    set x := vertPt n t
    have hx : x ∈ upperHalfSpace n := vertPt_mem_upperHalfSpace n ht
    obtain ⟨hint_x, heq_x⟩ := hint_eq x hx
    rw [vertPt_lastIdx] at heq_x
    have hnn_x : 0 ≤ᵐ[volume.restrict (upperHalfSpace n)]
        fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * h (y (lastIdx n)) := by
      filter_upwards [ae_restrict_mem hopen] with y hy
      have hy0 : 0 < y (lastIdx n) := mem_upperHalfSpace_iff.mp hy
      exact mul_nonneg (mul_nonneg (greenKernelK_nonneg hn hb0 x y)
        (Real.rpow_nonneg hy0.le _)) (hh_nonneg _ hy0.le)
    have hl_eq :
        ENNReal.ofReal (uTilde t) =
        ∫⁻ y in upperHalfSpace n,
          ENNReal.ofReal (greenKernelK b x y * y (lastIdx n) ^ b * h (y (lastIdx n))) := by
      rw [heq_x, ofReal_integral_eq_lintegral_ofReal hint_x hnn_x]
    have hpre : (joinLastMeasurableEquiv n) ⁻¹' upperHalfSpace n = univ ×ˢ Ioi (0 : ℝ) := by
      ext ⟨y', s⟩; simp [mem_upperHalfSpace_iff]
    have hmp := measurePreserving_joinLastMeasurableEquiv n
    have hpull :
        (∫⁻ y in upperHalfSpace n,
          ENNReal.ofReal (greenKernelK b x y * y (lastIdx n) ^ b * h (y (lastIdx n)))) =
        ∫⁻ p in (univ : Set (EuclideanSpace ℝ (Fin (n - 1)))) ×ˢ Ioi (0 : ℝ),
          ENNReal.ofReal (greenKernelK b x (joinLast n p.1 p.2) * p.2 ^ b * h p.2) := by
      rw [← hpre]
      have := hmp.setLIntegral_comp_preimage_emb
        (joinLastMeasurableEquiv n).measurableEmbedding
        (fun y ↦ ENNReal.ofReal (greenKernelK b x y * y (lastIdx n) ^ b * h (y (lastIdx n))))
        (upperHalfSpace n)
      simpa [joinLastMeasurableEquiv_apply, joinLast_lastIdx] using this.symm
    rw [hpull, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hl_eq
    have hmeas_prod : AEMeasurable
        (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
          ENNReal.ofReal (greenKernelK b x (joinLast n p.1 p.2) * p.2 ^ b * h p.2))
        (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have h1 : AEMeasurable
          (fun y ↦ ENNReal.ofReal (greenKernelK b x y * y (lastIdx n) ^ b * h (y (lastIdx n))))
          (volume.restrict (upperHalfSpace n)) :=
        ENNReal.measurable_ofReal.comp_aemeasurable hint_x.aestronglyMeasurable.aemeasurable
      have hmp_res : MeasurePreserving (joinLastMeasurableEquiv n)
          (volume.prod (volume.restrict (Ioi (0 : ℝ)))) (volume.restrict (upperHalfSpace n)) := by
        have h1' := hmp.restrict_preimage_emb (joinLastMeasurableEquiv n).measurableEmbedding
          (upperHalfSpace n)
        rwa [hpre, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h1'
      simpa [Function.comp_def, joinLastMeasurableEquiv_apply, joinLast_lastIdx] using
        h1.comp_quasiMeasurePreserving hmp_res.quasiMeasurePreserving
    rw [lintegral_prod_symm _ hmeas_prod] at hl_eq
    have hinner : ∀ s ∈ Ioi (0 : ℝ),
        (∫⁻ y' : EuclideanSpace ℝ (Fin (n - 1)),
          ENNReal.ofReal (greenKernelK b x (joinLast n y' s) * s ^ b * h s)) =
        ENNReal.ofReal (b - 1)⁻¹ *
          ENNReal.ofReal ((max t s) ^ (1 - b) * s ^ b * h s) := by
      intro s hs
      have hrew : ∀ y', ENNReal.ofReal (greenKernelK b x (joinLast n y' s) * s ^ b * h s) =
          ENNReal.ofReal (greenKernelK b x (joinLast n y' s)) * ENNReal.ofReal (s ^ b * h s) :=
        fun y' ↦ by rw [mul_assoc, ENNReal.ofReal_mul (greenKernelK_nonneg hn hb0 x _)]
      simp_rw [hrew]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        lintegral_greenKernelK_horizontal hn hb hx hs, vertPt_lastIdx,
        ENNReal.ofReal_mul (inv_nonneg.mpr hb1.le), mul_assoc,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (lt_max_of_lt_right hs).le _)]
      congr 2; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      (Ioc_union_Ioi_eq_Ioi ht.le).symm,
      lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same] at hl_eq
    have hpart1 :
        (∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal ((max t s) ^ (1 - b) * s ^ b * h s)) =
        ENNReal.ofReal (t ^ (1 - b) * ∫ s in (0 : ℝ)..t, s ^ b * h s) := by
      rw [setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [max_eq_left hs.2, mul_assoc]]
      have hcont_sh : ContinuousOn (fun s : ℝ ↦ s ^ b * h s) (Icc 0 t) :=
        ContinuousOn.mul
          (fun s _ ↦ (continuousAt_id.rpow_const (Or.inr hb0.le)).continuousWithinAt)
          (hh_cont.mono fun s hs ↦ hs.1)
      have hint_sh : IntegrableOn (fun s : ℝ ↦ t ^ (1 - b) * (s ^ b * h s)) (Ioc 0 t) volume :=
        ((hcont_sh.integrableOn_Icc).mono_set Ioc_subset_Icc_self).const_mul _
      have hnn_sh : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) t)]
          fun s : ℝ ↦ t ^ (1 - b) * (s ^ b * h s) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact mul_nonneg (Real.rpow_nonneg ht.le _)
          (mul_nonneg (Real.rpow_nonneg hs.1.le _) (hh_nonneg s hs.1.le))
      rw [← ofReal_integral_eq_lintegral_ofReal hint_sh hnn_sh,
        MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le ht.le]
    have hpart2_eq :
        (∫⁻ s in Ioi t, ENNReal.ofReal ((max t s) ^ (1 - b) * s ^ b * h s)) =
        ∫⁻ s in Ioi t, ENNReal.ofReal (s * h s) :=
      setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
        have hs0 : 0 < s := lt_trans ht hs
        rw [max_eq_right hs.le, ← Real.rpow_add hs0, show 1 - b + b = (1 : ℝ) by ring,
          Real.rpow_one]
    rw [hpart1, hpart2_eq] at hl_eq
    have hfin_Ioi : (∫⁻ s in Ioi t, ENNReal.ofReal (s * h s)) < ⊤ := by
      have hlt_top : ENNReal.ofReal (b - 1)⁻¹ *
          (ENNReal.ofReal (t ^ (1 - b) * ∫ s in (0 : ℝ)..t, s ^ b * h s) +
            ∫⁻ s in Ioi t, ENNReal.ofReal (s * h s)) < ⊤ := by
        rw [← hl_eq]; exact ENNReal.ofReal_lt_top
      have hpos_inv : (0 : ℝ≥0∞) < ENNReal.ofReal (b - 1)⁻¹ :=
        ENNReal.ofReal_pos.mpr (inv_pos.mpr hb1)
      have hsum_lt :
          ENNReal.ofReal (t ^ (1 - b) * ∫ s in (0 : ℝ)..t, s ^ b * h s) +
            ∫⁻ s in Ioi t, ENNReal.ofReal (s * h s) < ⊤ := by
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.mul_top hpos_inv.ne'] at hlt_top
        exact lt_irrefl ⊤ hlt_top
      exact lt_of_le_of_lt le_add_self hsum_lt
    have hnn_Ioi : 0 ≤ᵐ[volume.restrict (Ioi t)] fun s : ℝ ↦ s * h s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact mul_nonneg (lt_trans ht hs).le (hh_nonneg s (lt_trans ht hs).le)
    have hint_Ioi : IntegrableOn (fun s : ℝ ↦ s * h s) (Ioi t) volume :=
      ⟨(continuousOn_id.mul (hh_cont.mono fun s hs ↦ (lt_trans ht hs).le)).aestronglyMeasurable
        measurableSet_Ioi, (hasFiniteIntegral_iff_ofReal hnn_Ioi).mpr hfin_Ioi⟩
    refine ⟨hint_Ioi, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioi hnn_Ioi] at hl_eq
    have h1_nn : 0 ≤ t ^ (1 - b) * ∫ s in (0 : ℝ)..t, s ^ b * h s :=
      mul_nonneg (Real.rpow_nonneg ht.le _)
        (intervalIntegral.integral_nonneg ht.le fun s hs ↦
          mul_nonneg (Real.rpow_nonneg hs.1 _) (hh_nonneg s hs.1))
    have h2_nn : 0 ≤ ∫ s in Ioi t, s * h s :=
      setIntegral_nonneg measurableSet_Ioi fun s hs ↦
        mul_nonneg (lt_trans ht hs).le (hh_nonneg s (lt_trans ht hs).le)
    rw [← ENNReal.ofReal_add h1_nn h2_nn, ← ENNReal.ofReal_mul (inv_nonneg.mpr hb1.le)] at hl_eq
    exact (ENNReal.ofReal_eq_ofReal_iff (hu_pos t ht.le).le
      (mul_nonneg (inv_nonneg.mpr hb1.le) (add_nonneg h1_nn h2_nn))).mp hl_eq
  -- Step 2: Differentiate `uTilde` on `(0, ∞)`
  let A : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, s ^ b * h s
  have hA_deriv : ∀ r : ℝ, 0 < r → HasDerivAt A (r ^ b * h r) r := by
    intro r hr
    have hcont : ContinuousOn (fun s : ℝ ↦ s ^ b * h s) (Ici 0) :=
      ContinuousOn.mul
        (fun s _ ↦ (continuousAt_id.rpow_const (Or.inr hb0.le)).continuousWithinAt) hh_cont
    have hcont_at : ContinuousAt (fun s : ℝ ↦ s ^ b * h s) r :=
      hcont.continuousAt (Ici_mem_nhds hr)
    exact intervalIntegral.integral_hasDerivAt_right
      ((hcont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hr.le)
      ((hcont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi r hr) hcont_at
  have hu_deriv : ∀ t : ℝ, 0 < t → HasDerivAt uTilde (-t ^ (-b) * A t) t := by
    intro t ht
    set a := t / 2
    have ha : 0 < a := half_pos ht
    have htail_int : IntegrableOn (fun s : ℝ ↦ s * h s) (Ioi a) volume := (h1d a ha).1
    have htail_deriv : HasDerivAt (fun r ↦ ∫ s in Ioi r, s * h s) (-(t * h t)) t := by
      have hev : (fun r ↦ ∫ s in Ioi r, s * h s) =ᶠ[𝓝 t]
          fun r ↦ (∫ s in Ioi a, s * h s) - ∫ s in a..r, s * h s := by
        filter_upwards [Ioi_mem_nhds (half_lt_self ht)] with r hr
        have hadd := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (htail_int.mono_set Ioc_subset_Ioi_self) (htail_int.mono_set (Ioi_subset_Ioi hr.le))
        rw [Ioc_union_Ioi_eq_Ioi hr.le] at hadd
        rw [intervalIntegral.integral_of_le hr.le]
        linarith
      have hcont_sh : ContinuousOn (fun s : ℝ ↦ s * h s) (Ici 0) :=
        continuousOn_id.mul hh_cont
      have hcont_at : ContinuousAt (fun s : ℝ ↦ s * h s) t :=
        hcont_sh.continuousAt (Ici_mem_nhds ht)
      have hsub : HasDerivAt (fun r ↦ (∫ s in Ioi a, s * h s) - ∫ s in a..r, s * h s)
          (0 - t * h t) t :=
        (hasDerivAt_const t _).sub (intervalIntegral.integral_hasDerivAt_right
          ((hcont_sh.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha.le)))
            |>.intervalIntegrable_of_Icc (half_lt_self ht).le)
          ((hcont_sh.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
          hcont_at)
      simpa using hsub.congr_of_eventuallyEq hev
    have hpow_deriv : HasDerivAt (fun r : ℝ ↦ r ^ (1 - b)) ((1 - b) * t ^ (-b)) t := by
      simpa [show 1 - b - 1 = -b by ring] using
        (hasDerivAt_id' t).rpow_const (p := 1 - b) (Or.inl ht.ne')
    have hsum_deriv := ((hpow_deriv.mul (hA_deriv t ht)).add htail_deriv).const_mul (b - 1)⁻¹
    have hev_u : uTilde =ᶠ[𝓝 t]
        fun r ↦ (b - 1)⁻¹ * (r ^ (1 - b) * A r + ∫ s in Ioi r, s * h s) := by
      filter_upwards [Ioi_mem_nhds ht] with r hr
      exact (h1d r hr).2
    have hval : (b - 1)⁻¹ *
        ((1 - b) * t ^ (-b) * A t + t ^ (1 - b) * (t ^ b * h t) + -(t * h t)) =
        -t ^ (-b) * A t := by
      have htb : t ^ (1 - b) * t ^ b = t := by
        rw [← Real.rpow_add ht, show 1 - b + b = (1 : ℝ) by ring, Real.rpow_one]
      rw [← mul_assoc, htb]
      have hbne : b - 1 ≠ 0 := hb1.ne'
      field_simp [hbne]; ring
    rw [hval] at hsum_deriv
    exact hsum_deriv.congr_of_eventuallyEq hev_u
  -- Step 3: Limit `r ^ (-b - 1) * A r → h 0 / (b + 1)` as `r → 0+`
  have hlim : Tendsto (fun r : ℝ ↦ r ^ (-b - 1) * A r) (𝓝[>] 0) (𝓝 (h 0 / (b + 1))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδ_bound⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (hh_cont 0 le_rfl).tendsto ε hε
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    rw [Real.dist_eq]
    have hr0 : 0 < r := hr.1
    have hint_pow : ∫ s in (0 : ℝ)..r, s ^ b = r ^ (b + 1) / (b + 1) := by
      rw [integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]
    have hcont_b : ContinuousOn (fun s : ℝ ↦ s ^ b) (Icc 0 r) :=
      fun s _ ↦ (continuousAt_id.rpow_const (Or.inr hb0.le)).continuousWithinAt
    have hcont_bh : ContinuousOn (fun s : ℝ ↦ s ^ b * h s) (Icc 0 r) :=
      hcont_b.mul (hh_cont.mono fun s hs ↦ hs.1)
    have hrcancel : r ^ (-b - 1) * r ^ (b + 1) = 1 := by
      rw [← Real.rpow_add hr0, show -b - 1 + (b + 1) = (0 : ℝ) by ring, Real.rpow_zero]
    have hdiff : r ^ (-b - 1) * A r - h 0 / (b + 1) =
        r ^ (-b - 1) * ∫ s in (0 : ℝ)..r, s ^ b * (h s - h 0) := by
      have hsub_int : ∫ s in (0 : ℝ)..r, s ^ b * (h s - h 0) =
          A r - h 0 * (r ^ (b + 1) / (b + 1)) := by
        simp_rw [show ∀ s, s ^ b * (h s - h 0) = s ^ b * h s - h 0 * s ^ b from fun s ↦ by ring]
        rw [intervalIntegral.integral_sub (hcont_bh.intervalIntegrable_of_Icc hr0.le)
          ((hcont_b.const_mul (h 0)).intervalIntegrable_of_Icc hr0.le),
          intervalIntegral.integral_const_mul, hint_pow]
      rw [hsub_int]
      calc r ^ (-b - 1) * A r - h 0 / (b + 1)
          = r ^ (-b - 1) * A r - h 0 * (r ^ (-b - 1) * r ^ (b + 1)) / (b + 1) := by
            rw [hrcancel, mul_one]
        _ = r ^ (-b - 1) * (A r - h 0 * (r ^ (b + 1) / (b + 1))) := by ring
    rw [hdiff, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
    have habs_int : |∫ s in (0 : ℝ)..r, s ^ b * (h s - h 0)| ≤
        ε * (r ^ (b + 1) / (b + 1)) := by
      rw [← hint_pow, ← intervalIntegral.integral_const_mul]
      refine (intervalIntegral.abs_integral_le_integral_abs hr0.le).trans
        (intervalIntegral.integral_mono_on hr0.le
          ((hcont_b.mul ((hh_cont.mono Icc_subset_Ici_self).sub
            continuousOn_const)).abs.intervalIntegrable_of_Icc hr0.le)
          ((hcont_b.const_mul ε).intervalIntegrable_of_Icc hr0.le) fun s hs ↦ ?_)
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hs.1 _)]
      have hsδ : |s - 0| < δ := by rw [sub_zero, abs_of_nonneg hs.1]; exact lt_of_le_of_lt hs.2 hr.2
      rw [mul_comm]
      have hhs : |h s - h 0| < ε := by
        simpa [Real.dist_eq] using hδ_bound hs.1 (by simpa [Real.dist_eq] using hsδ)
      exact mul_le_mul_of_nonneg_right hhs.le (Real.rpow_nonneg hs.1 _)
    have hle : r ^ (-b - 1) * |∫ s in (0 : ℝ)..r, s ^ b * (h s - h 0)| ≤ ε / (b + 1) := by
      calc r ^ (-b - 1) * |∫ s in (0 : ℝ)..r, s ^ b * (h s - h 0)|
          ≤ r ^ (-b - 1) * (ε * (r ^ (b + 1) / (b + 1))) :=
            mul_le_mul_of_nonneg_left habs_int (Real.rpow_nonneg hr0.le _)
        _ = ε * (r ^ (-b - 1) * r ^ (b + 1)) / (b + 1) := by ring
        _ = ε / (b + 1) := by rw [hrcancel, mul_one]
    exact lt_of_le_of_lt hle (by rw [div_lt_iff₀ (by linarith : (0 : ℝ) < b + 1)]; nlinarith)
  -- Step 4: Even extension `U`, first derivative `U₁`, second derivative `U₂`
  let U : ℝ → ℝ := fun t ↦ uTilde |t|
  let U₁ : ℝ → ℝ := fun t ↦
    if 0 < t then -t ^ (-b) * A t else if t < 0 then (-t) ^ (-b) * A (-t) else 0
  let U₂ : ℝ → ℝ := fun t ↦
    if t = 0 then -h 0 / (b + 1) else -h |t| + b * |t| ^ (-b - 1) * A |t|
  have hU_cont : Continuous U :=
    hu_cont.comp_continuous continuous_abs fun t ↦ abs_nonneg t
  have hU_deriv_pos : ∀ t : ℝ, 0 < t → HasDerivAt U (U₁ t) t := by
    intro t ht
    have hev : U =ᶠ[𝓝 t] uTilde := by
      filter_upwards [Ioi_mem_nhds ht] with r hr; simp [U, abs_of_pos hr]
    rw [show U₁ t = -t ^ (-b) * A t by simp [U₁, ht]]
    exact (hu_deriv t ht).congr_of_eventuallyEq hev
  have hU_deriv_neg : ∀ t : ℝ, t < 0 → HasDerivAt U (U₁ t) t := by
    intro t ht
    have hev : U =ᶠ[𝓝 t] fun r ↦ uTilde (-r) := by
      filter_upwards [Iio_mem_nhds ht] with r hr; simp [U, abs_of_neg hr]
    rw [show U₁ t = (-t) ^ (-b) * A (-t) by simp [U₁, not_lt.mpr ht.le, ht]]
    have hcomp := (hu_deriv (-t) (neg_pos.mpr ht)).comp t (hasDerivAt_neg t)
    rw [mul_neg_one, neg_mul, neg_neg] at hcomp
    exact hcomp.congr_of_eventuallyEq hev
  have h0_abs : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hlim_abs : Tendsto (fun t : ℝ ↦ |t| ^ (-b - 1) * A |t|) (𝓝[≠] 0) (𝓝 (h 0 / (b + 1))) := by
    refine hlim.comp (tendsto_nhdsWithin_iff.mpr ⟨h0_abs, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with t ht; exact abs_pos.mpr ht
  have hU₁_tendsto_zero : Tendsto U₁ (𝓝[≠] 0) (𝓝 0) := by
    have hlim_prod : Tendsto (fun t : ℝ ↦ |t| * (|t| ^ (-b - 1) * A |t|)) (𝓝[≠] 0) (𝓝 0) := by
      simpa using h0_abs.mul hlim_abs
    refine squeeze_zero_norm' ?_ hlim_prod
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_abs : 0 < |t| := abs_pos.mpr ht
    have hA_nn : 0 ≤ A |t| := intervalIntegral.integral_nonneg ht_abs.le fun s hs ↦
      mul_nonneg (Real.rpow_nonneg hs.1 _) (hh_nonneg s hs.1)
    have hpow : |t| * |t| ^ (-b - 1) = |t| ^ (-b) := by
      rw [mul_comm, ← Real.rpow_add_one ht_abs.ne']
      congr 1; ring
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · rw [show U₁ t = (-t) ^ (-b) * A (-t) by simp [U₁, not_lt.mpr hlt.le, hlt],
        Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (neg_pos.mpr hlt).le _)
          (by simpa [abs_of_neg hlt] using hA_nn)), ← mul_assoc, hpow, abs_of_neg hlt]
    · rw [show U₁ t = -t ^ (-b) * A t by simp [U₁, hgt], Real.norm_eq_abs, neg_mul, abs_neg,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hgt.le _)
          (by simpa [abs_of_pos hgt] using hA_nn)), ← mul_assoc, hpow, abs_of_pos hgt]
  have hU_deriv_zero : HasDerivAt U (U₁ 0) 0 := by
    rw [show U₁ 0 = 0 by simp [U₁], hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδ_bound⟩ := Metric.tendsto_nhdsWithin_nhds.mp hU₁_tendsto_zero ε hε
    filter_upwards [inter_mem_nhdsWithin {0}ᶜ (Metric.ball_mem_nhds (0 : ℝ) hδ)] with t ⟨ht0, htδ⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at htδ
    rw [slope_def_field, sub_zero, Real.dist_eq, sub_zero]
    rcases lt_or_gt_of_ne ht0 with hlt | hgt
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope U U₁ hlt
        hU_cont.continuousOn fun x hx ↦ hU_deriv_neg x hx.2
      rw [show (U t - U 0) / t = (U 0 - U t) / (0 - t) by rw [zero_sub]; ring, ← hslope]
      have hcδ : |c - 0| < δ := by
        rw [sub_zero, abs_of_neg hc.2]; have := abs_of_neg hlt; linarith [hc.1]
      simpa [Real.dist_eq] using hδ_bound hc.2.ne (by simpa [Real.dist_eq] using hcδ)
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope U U₁ hgt
        hU_cont.continuousOn fun x hx ↦ hU_deriv_pos x hx.1
      rw [show (U t - U 0) / t = (U t - U 0) / (t - 0) by ring, ← hslope]
      have hcδ : |c - 0| < δ := by
        rw [sub_zero, abs_of_pos hc.1]; have := abs_of_pos hgt; linarith [hc.2]
      simpa [Real.dist_eq] using hδ_bound hc.1.ne' (by simpa [Real.dist_eq] using hcδ)
  have hU_deriv : ∀ t : ℝ, HasDerivAt U (U₁ t) t := fun t ↦ by
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · exact hU_deriv_neg t hlt
    · exact hU_deriv_zero
    · exact hU_deriv_pos t hgt
  -- Step 5: Differentiate `U₁` everywhere on `ℝ`
  have hU₁_deriv_pos : ∀ t : ℝ, 0 < t → HasDerivAt U₁ (U₂ t) t := by
    intro t ht
    have hev : U₁ =ᶠ[𝓝 t] fun r ↦ -r ^ (-b) * A r := by
      filter_upwards [Ioi_mem_nhds ht] with r hr; simp [U₁, show 0 < r from hr]
    have hprod := (((hasDerivAt_id' t).rpow_const (p := -b) (Or.inl ht.ne')).neg).mul
      (hA_deriv t ht)
    have hval : -(1 * -b * t ^ (-b - 1)) * A t + -(t ^ (-b)) * (t ^ b * h t) = U₂ t := by
      have htb : t ^ (-b) * t ^ b = 1 := by
        rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
      simp only [U₂, ht.ne', ↓reduceIte, abs_of_pos ht]
      calc -(1 * -b * t ^ (-b - 1)) * A t + -(t ^ (-b)) * (t ^ b * h t)
          = -(t ^ (-b) * t ^ b) * h t + b * t ^ (-b - 1) * A t := by ring
        _ = -h t + b * t ^ (-b - 1) * A t := by rw [htb]; ring
    exact (hprod.congr_deriv (by simpa using hval)).congr_of_eventuallyEq hev
  have hU₁_deriv_neg : ∀ t : ℝ, t < 0 → HasDerivAt U₁ (U₂ t) t := by
    intro t ht
    have hnt : 0 < -t := neg_pos.mpr ht
    have hev : U₁ =ᶠ[𝓝 t] fun r ↦ -U₁ (-r) := by
      filter_upwards [Iio_mem_nhds ht] with r hr
      have hr' : r < 0 := hr
      simp [U₁, not_lt.mpr hr'.le, hr', neg_pos.mpr hr']
    have hcomp := ((hU₁_deriv_pos (-t) hnt).comp t (hasDerivAt_neg t)).neg
    rw [show -(U₂ (-t) * -1) = U₂ t by
      simp [U₂, ht.ne, hnt.ne', abs_of_pos hnt, abs_of_neg ht]] at hcomp
    exact hcomp.congr_of_eventuallyEq hev
  have hU₁_deriv_zero : HasDerivAt U₁ (U₂ 0) 0 := by
    have hU10 : U₁ 0 = 0 := by simp [U₁]
    rw [show U₂ 0 = -h 0 / (b + 1) by simp [U₂], hasDerivAt_iff_tendsto_slope]
    have hslope_eq : slope U₁ 0 =ᶠ[𝓝[≠] 0] fun t ↦ -(|t| ^ (-b - 1) * A |t|) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [slope_def_field, hU10, sub_zero, sub_zero]
      rcases lt_or_gt_of_ne ht with hlt | hgt
      · have hnt : 0 < -t := neg_pos.mpr hlt
        rw [show U₁ t = (-t) ^ (-b) * A (-t) by simp [U₁, not_lt.mpr hlt.le, hlt], abs_of_neg hlt]
        have hpow : (-t) ^ (-b) / t = -((-t) ^ (-b - 1)) := by
          have h1 : (-t) ^ (-b) / (-t) = (-t) ^ (-b - 1) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one (-t), ← Real.rpow_add hnt]; rfl
          rw [← h1]; field_simp [ht]
        calc (-t) ^ (-b) * A (-t) / t = ((-t) ^ (-b) / t) * A (-t) := by ring
          _ = -((-t) ^ (-b - 1) * A (-t)) := by rw [hpow]; ring
      · rw [show U₁ t = -t ^ (-b) * A t by simp [U₁, hgt], abs_of_pos hgt]
        have hpow : t ^ (-b) / t = t ^ (-b - 1) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one t, ← Real.rpow_add hgt]; rfl
        calc -t ^ (-b) * A t / t = -(t ^ (-b) / t) * A t := by ring
          _ = -(t ^ (-b - 1) * A t) := by rw [hpow]; ring
    have hneg : Tendsto (fun t : ℝ ↦ -(|t| ^ (-b - 1) * A |t|))
        (𝓝[≠] 0) (𝓝 (-h 0 / (b + 1))) := by
      simpa [neg_div] using hlim_abs.neg
    exact hneg.congr' hslope_eq.symm
  have hU₁_deriv : ∀ t : ℝ, HasDerivAt U₁ (U₂ t) t := fun t ↦ by
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · exact hU₁_deriv_neg t hlt
    · exact hU₁_deriv_zero
    · exact hU₁_deriv_pos t hgt
  -- Step 6: Continuity of `U₂` everywhere on `ℝ`
  have hU₂_cont : Continuous U₂ := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : t = 0
    · subst ht
      rw [continuousAt_iff_punctured_nhds]
      have hev : U₂ =ᶠ[𝓝[≠] 0] fun r ↦ -h |r| + b * (|r| ^ (-b - 1) * A |r|) := by
        filter_upwards [self_mem_nhdsWithin] with r hr; simp [U₂, show r ≠ 0 from hr, mul_assoc]
      have h1 : Tendsto (fun r : ℝ ↦ -h |r|) (𝓝[≠] 0) (𝓝 (-h 0)) := by
        have hc : Continuous (fun r : ℝ ↦ -h |r|) :=
          (hh_cont.comp_continuous continuous_abs fun r ↦ abs_nonneg r).neg
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hsum := h1.add (hlim_abs.const_mul b)
      rw [show -h 0 + b * (h 0 / (b + 1)) = U₂ 0 by
        simp only [U₂, ↓reduceIte]
        have hb1' : b + 1 ≠ 0 := by linarith
        field_simp [hb1']; ring] at hsum
      exact hsum.congr' hev.symm
    · have hev : U₂ =ᶠ[𝓝 t] fun r ↦ -h |r| + b * |r| ^ (-b - 1) * A |r| := by
        filter_upwards [isOpen_ne.mem_nhds ht] with r hr; simp [U₂, hr]
      have h1 : ContinuousAt (fun r : ℝ ↦ -h |r|) t :=
        ((hh_cont.comp_continuous continuous_abs fun r ↦ abs_nonneg r).neg).continuousAt
      have h2 : ContinuousAt (fun r : ℝ ↦ b * |r| ^ (-b - 1)) t :=
        (continuous_abs.continuousAt.rpow_const (Or.inl (abs_pos.mpr ht).ne')).const_mul b
      have h3 : ContinuousAt (fun r : ℝ ↦ A |r|) t :=
        (hA_deriv |t| (abs_pos.mpr ht)).continuousAt.comp continuous_abs.continuousAt
      exact (h1.add (h2.mul h3)).congr hev.symm
  -- Step 7: Assemble `ContDiff ℝ 2 U`, ODE identity, and `deriv U 0 = 0`
  have hderivU : deriv U = U₁ := funext fun t ↦ (hU_deriv t).deriv
  have hderivU₁ : deriv U₁ = U₂ := funext fun t ↦ (hU₁_deriv t).deriv
  have hC2 : ContDiff ℝ 2 U := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hU_deriv t).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [hderivU, Nat.cast_one, contDiff_one_iff_deriv]
    exact ⟨fun t ↦ (hU₁_deriv t).differentiableAt, by rwa [hderivU₁]⟩
  refine ⟨hC2, ?_, by rw [hderivU]; simp [U₁]⟩
  intro t ht
  rw [hderivU, hderivU₁]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [Real.zero_rpow hb0.ne', Real.zero_rpow hb1.ne']; ring
  · rw [show U₁ t = -t ^ (-b) * A t by simp [U₁, ht_pos],
      show U₂ t = -h t + b * t ^ (-b - 1) * A t by simp [U₂, ht_pos.ne', abs_of_pos ht_pos]]
    have h1 : t ^ b * t ^ (-b - 1) = t ^ (-1 : ℝ) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    have h2 : t ^ (b - 1) * t ^ (-b) = t ^ (-1 : ℝ) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    calc t ^ b * (-h t + b * t ^ (-b - 1) * A t) + b * t ^ (b - 1) * (-t ^ (-b) * A t) +
          t ^ b * h t
        = b * (t ^ b * t ^ (-b - 1)) * A t - b * (t ^ (b - 1) * t ^ (-b)) * A t := by ring
      _ = b * t ^ (-1 : ℝ) * A t - b * t ^ (-1 : ℝ) * A t := by rw [h1, h2]
      _ = 0 := sub_self _

/-- Case-2 ODE reduction for a positive vertical-only solution of the anisotropic integral
equation: if $u(x) = \tilde{u}(x_n)$ on $\overline{\mathbb{R}^n_+}$, then the even extension
$t \mapsto \tilde{u}(|t|)$ solves the 1D anisotropic ODE problem on $[0, \infty)$. -/
theorem isAnisotropicODESolution_of_vertical_only [NeZero n] (hn : 3 ≤ n) {b : ℝ} (hb : 1 < b)
    {f : ℝ → ℝ} (hf : IsAdmissibleNonlinearity n b f)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsPositiveIntegralSolution b f u)
    {uTilde : ℝ → ℝ} (hu_eq : ∀ x ∈ closedUpperHalfSpace n, u x = uTilde (x (lastIdx n))) :
    IsAnisotropicODESolution b f (fun t ↦ uTilde |t|) := by
  have hb0 : 0 < b := by linarith
  rw [isPositiveIntegralSolution_def, isIntegralEquationSolution_def] at hu
  have hf_cont : ContinuousOn f (Ici 0) := ((isAdmissibleNonlinearity_iff n b f).mp hf).1
  have hu_cont : ContinuousOn uTilde (Ici 0) :=
    (hu.1.1.comp (continuous_vertPt n).continuousOn fun t ht ↦
      vertPt_mem_closedUpperHalfSpace n ht).congr fun t ht ↦ by
        dsimp only [Function.comp_apply]
        rw [hu_eq (vertPt n t) (vertPt_mem_closedUpperHalfSpace n ht), vertPt_lastIdx]
  have hu_pos : ∀ t ≥ 0, 0 < uTilde t := fun t ht ↦ by
    have hmem := vertPt_mem_closedUpperHalfSpace n ht
    have hpos := hu.2 (vertPt n t) hmem
    rwa [hu_eq (vertPt n t) hmem, vertPt_lastIdx] at hpos
  have hopen : MeasurableSet (upperHalfSpace n) := by
    rw [upperHalfSpace_def]
    exact (isOpen_lt continuous_const (EuclideanSpace.proj (lastIdx n)).continuous).measurableSet
  have hint_eq : ∀ x ∈ upperHalfSpace n,
      IntegrableOn (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * f (uTilde (y (lastIdx n))))
        (upperHalfSpace n) volume ∧
      uTilde (x (lastIdx n)) =
        ∫ y in upperHalfSpace n,
          greenKernelK b x y * y (lastIdx n) ^ b * f (uTilde (y (lastIdx n))) := by
    intro x hx
    obtain ⟨hint, heq⟩ := hu.1.2.2 x hx
    have hcongr : EqOn (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * f (u y))
        (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * f (uTilde (y (lastIdx n))))
        (upperHalfSpace n) := fun y hy ↦ by
      dsimp only
      rw [hu_eq y (upperHalfSpace_subset_closedUpperHalfSpace hy)]
    refine ⟨hint.congr_fun hcongr hopen, ?_⟩
    rw [← hu_eq x (upperHalfSpace_subset_closedUpperHalfSpace hx), heq]
    exact setIntegral_congr_fun hopen hcongr
  obtain ⟨hC2, hode, hderiv0⟩ := ode_of_vertical_integral_eq hn hb hu_cont hu_pos
    (hf_cont.comp hu_cont fun t ht ↦ (hu_pos t ht).le)
    (fun t ht ↦ remark_1_1_nonneg hn hb0 hf (hu_pos t ht).le) hint_eq
  rw [isAnisotropicODESolution_iff]
  refine ⟨hC2, fun t ht ↦ by simpa [abs_of_nonneg ht] using hu_pos t ht,
    fun t ht ↦ by simpa [abs_of_nonneg ht] using hode t ht, hderiv0⟩

/-- Case-2 ODE system reduction for a positive vertical-only solution $(u, v)$ of the anisotropic
integral system: if $u(x) = \tilde{u}(x_n)$ and $v(x) = \tilde{v}(x_n)$ on
$\overline{\mathbb{R}^n_+}$, then the even extensions solve the 1D anisotropic ODE system. -/
theorem isAnisotropicODESystemSolution_of_vertical_only [NeZero n] (hn : 3 ≤ n) {b : ℝ}
    (hb : 1 < b) {f g : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity n b f) (hg : IsAdmissibleNonlinearity n b g)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (huv : IsPositiveIntegralSystemSolution b f g u v)
    {uTilde vTilde : ℝ → ℝ}
    (hu_eq : ∀ x ∈ closedUpperHalfSpace n, u x = uTilde (x (lastIdx n)))
    (hv_eq : ∀ x ∈ closedUpperHalfSpace n, v x = vTilde (x (lastIdx n))) :
    IsAnisotropicODESystemSolution b f g (fun t ↦ uTilde |t|) (fun t ↦ vTilde |t|) := by
  have hb0 : 0 < b := by linarith
  rw [isPositiveIntegralSystemSolution_def, isIntegralSystemSolution_def] at huv
  have hf_cont : ContinuousOn f (Ici 0) := ((isAdmissibleNonlinearity_iff n b f).mp hf).1
  have hg_cont : ContinuousOn g (Ici 0) := ((isAdmissibleNonlinearity_iff n b g).mp hg).1
  have hu_cont : ContinuousOn uTilde (Ici 0) :=
    (huv.1.1.comp (continuous_vertPt n).continuousOn fun t ht ↦
      vertPt_mem_closedUpperHalfSpace n ht).congr fun t ht ↦ by
        dsimp only [Function.comp_apply]
        rw [hu_eq (vertPt n t) (vertPt_mem_closedUpperHalfSpace n ht), vertPt_lastIdx]
  have hv_cont : ContinuousOn vTilde (Ici 0) :=
    (huv.1.2.1.comp (continuous_vertPt n).continuousOn fun t ht ↦
      vertPt_mem_closedUpperHalfSpace n ht).congr fun t ht ↦ by
        dsimp only [Function.comp_apply]
        rw [hv_eq (vertPt n t) (vertPt_mem_closedUpperHalfSpace n ht), vertPt_lastIdx]
  have hu_pos : ∀ t ≥ 0, 0 < uTilde t := fun t ht ↦ by
    have hmem := vertPt_mem_closedUpperHalfSpace n ht
    have hpos := (huv.2 (vertPt n t) hmem).1
    rwa [hu_eq (vertPt n t) hmem, vertPt_lastIdx] at hpos
  have hv_pos : ∀ t ≥ 0, 0 < vTilde t := fun t ht ↦ by
    have hmem := vertPt_mem_closedUpperHalfSpace n ht
    have hpos := (huv.2 (vertPt n t) hmem).2
    rwa [hv_eq (vertPt n t) hmem, vertPt_lastIdx] at hpos
  have hopen : MeasurableSet (upperHalfSpace n) := by
    rw [upperHalfSpace_def]
    exact (isOpen_lt continuous_const (EuclideanSpace.proj (lastIdx n)).continuous).measurableSet
  have hint_u : ∀ x ∈ upperHalfSpace n,
      IntegrableOn (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * f (vTilde (y (lastIdx n))))
        (upperHalfSpace n) volume ∧
      uTilde (x (lastIdx n)) =
        ∫ y in upperHalfSpace n,
          greenKernelK b x y * y (lastIdx n) ^ b * f (vTilde (y (lastIdx n))) := by
    intro x hx
    obtain ⟨hint, heq⟩ := huv.1.2.2.2.1 x hx
    have hcongr : EqOn (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * f (v y))
        (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * f (vTilde (y (lastIdx n))))
        (upperHalfSpace n) := fun y hy ↦ by
      dsimp only
      rw [hv_eq y (upperHalfSpace_subset_closedUpperHalfSpace hy)]
    refine ⟨hint.congr_fun hcongr hopen, ?_⟩
    rw [← hu_eq x (upperHalfSpace_subset_closedUpperHalfSpace hx), heq]
    exact setIntegral_congr_fun hopen hcongr
  have hint_v : ∀ x ∈ upperHalfSpace n,
      IntegrableOn (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * g (uTilde (y (lastIdx n))))
        (upperHalfSpace n) volume ∧
      vTilde (x (lastIdx n)) =
        ∫ y in upperHalfSpace n,
          greenKernelK b x y * y (lastIdx n) ^ b * g (uTilde (y (lastIdx n))) := by
    intro x hx
    obtain ⟨hint, heq⟩ := huv.1.2.2.2.2 x hx
    have hcongr : EqOn (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * g (u y))
        (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * g (uTilde (y (lastIdx n))))
        (upperHalfSpace n) := fun y hy ↦ by
      dsimp only
      rw [hu_eq y (upperHalfSpace_subset_closedUpperHalfSpace hy)]
    refine ⟨hint.congr_fun hcongr hopen, ?_⟩
    rw [← hv_eq x (upperHalfSpace_subset_closedUpperHalfSpace hx), heq]
    exact setIntegral_congr_fun hopen hcongr
  obtain ⟨hC2_u, hode_u, hdu0⟩ := ode_of_vertical_integral_eq hn hb hu_cont hu_pos
    (hf_cont.comp hv_cont fun t ht ↦ (hv_pos t ht).le)
    (fun t ht ↦ remark_1_1_nonneg hn hb0 hf (hv_pos t ht).le) hint_u
  obtain ⟨hC2_v, hode_v, hdv0⟩ := ode_of_vertical_integral_eq hn hb hv_cont hv_pos
    (hg_cont.comp hu_cont fun t ht ↦ (hu_pos t ht).le)
    (fun t ht ↦ remark_1_1_nonneg hn hb0 hg (hu_pos t ht).le) hint_v
  rw [isAnisotropicODESystemSolution_iff]
  refine ⟨hC2_u, hC2_v,
    fun t ht ↦ ⟨by simpa [abs_of_nonneg ht] using hu_pos t ht,
      by simpa [abs_of_nonneg ht] using hv_pos t ht⟩,
    fun t ht ↦ by simpa [abs_of_nonneg ht] using hode_u t ht,
    fun t ht ↦ by simpa [abs_of_nonneg ht] using hode_v t ht,
    hdu0, hdv0⟩

end Papers.arxiv_2107_03902
