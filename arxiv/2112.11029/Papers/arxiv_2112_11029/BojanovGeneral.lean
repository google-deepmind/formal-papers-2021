module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bálint Farkas, Béla Nagy, Szilárd Gy.
   Révész, "A homeomorphism theorem for sums of translates", arXiv:2112.11029,
   https://arxiv.org/abs/2112.11029. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2112_11029.Preview
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Generalized Power Products, Logarithmic Kernels, and Perturbation Bounds

This module develops `genPolyProd`, `supNormOn`, `logWeightField`, and
`exists_smaller_supNormOn_of_notMem_regularitySet` for Theorems 10.1–10.2 of Farkas, Nagy, and
Révész (`arXiv:2112.11029v3`), formalized in `Papers.arxiv_2112_11029.Bojanov`.

## Main declarations

* `Papers.arxiv_2112_11029.genPolyProd`, `Papers.arxiv_2112_11029.supNormOn`,
  `Papers.arxiv_2112_11029.upperSemicontinuousOn_mul_nonneg_continuous`,
  `Papers.arxiv_2112_11029.exists_isMaxOn_supNormOn_of_usc`,
  `Papers.arxiv_2112_11029.le_supNormOn_of_usc`,
  `Papers.arxiv_2112_11029.supNormOn_mul_genPolyProd_pos`: generalized power products and
  interval sup-norm attainment/positivity.
* `Papers.arxiv_2112_11029.logWeightField`,
  `Papers.arxiv_2112_11029.isSingular_strictConcave_strictMono_logAbs`,
  `Papers.arxiv_2112_11029.isSingular_strictMono_mul_logAbs`,
  `Papers.arxiv_2112_11029.sumTranslates_logWeightField_eq`: logarithmic kernel and field
  bridge on `[0, 1]`.
* `Papers.arxiv_2112_11029.exists_smaller_supNormOn_of_notMem_regularitySet`: strict
  sup-norm decrease outside `regularitySet`.

## Source correspondence

* `homeo-arxiv-revision-final.tex`, `sec:preview`
  (`thm:BojanovGeneral`, `thm:bojanov`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_11029

open Set Filter Topology

/-! ### Generalized power products and sup-norm on `[a, b]` -/

/-- Generalized polynomial power product `∏ k : Fin n, |t - y k| ^ ν k`. -/
noncomputable def genPolyProd {n : ℕ} (ν : Fin n → ℝ) (y : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∏ k : Fin n, |t - y k| ^ ν k

/-- Unapplied unfolding equation for `genPolyProd`. -/
theorem genPolyProd_def {n : ℕ} :
    genPolyProd (n := n) = fun ν y t ↦ ∏ k : Fin n, |t - y k| ^ ν k := by rfl

@[simp, grind =]
theorem genPolyProd_apply {n : ℕ} (ν : Fin n → ℝ) (y : Fin n → ℝ) (t : ℝ) :
    genPolyProd ν y t = ∏ k : Fin n, |t - y k| ^ ν k := by rfl

/-- `genPolyProd ν y t` is always non-negative. -/
theorem genPolyProd_nonneg {n : ℕ} (ν : Fin n → ℝ) (y : Fin n → ℝ) (t : ℝ) :
    0 ≤ genPolyProd ν y t :=
  Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _

/-- For positive exponents `ν k > 0`, `genPolyProd ν y t` is positive iff `t ≠ y k` for all `k`. -/
theorem genPolyProd_pos_iff {n : ℕ} {ν : Fin n → ℝ} (hν : ∀ i, 0 < ν i) (y : Fin n → ℝ)
    (t : ℝ) : 0 < genPolyProd ν y t ↔ ∀ k : Fin n, t ≠ y k := by
  rw [genPolyProd_apply]
  constructor
  · intro hpos k htk
    have h0 : ∏ i : Fin n, |t - y i| ^ ν i = 0 := Finset.prod_eq_zero (Finset.mem_univ k)
      (by rw [htk, sub_self, abs_zero, Real.zero_rpow (hν k).ne'])
    linarith
  · exact fun hne ↦ Finset.prod_pos fun k _ ↦
      Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hne k))) _

/-- Continuity of `t ↦ genPolyProd ν y t` when all exponents satisfy `0 < ν i`. -/
theorem continuous_genPolyProd {n : ℕ} {ν : Fin n → ℝ} (hν : ∀ i, 0 < ν i) (y : Fin n → ℝ) :
    Continuous (genPolyProd ν y) := by
  rw [show genPolyProd ν y = fun t ↦ ∏ k : Fin n, |t - y k| ^ ν k by funext t; rfl]
  exact continuous_finsetProd Finset.univ fun k _ ↦
    (continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const fun _ ↦ Or.inr (hν k).le

/-- Supremum norm (or supremum of `f`) over `[a, b]`: `sSup (f '' Set.Icc a b)`. -/
noncomputable def supNormOn (f : ℝ → ℝ) (a b : ℝ) : ℝ := sSup (f '' Set.Icc a b)

/-- Unapplied unfolding equation for `supNormOn`. -/
theorem supNormOn_def : supNormOn = fun f a b ↦ sSup (f '' Set.Icc a b) := by rfl

@[simp, grind =]
theorem supNormOn_apply (f : ℝ → ℝ) (a b : ℝ) :
    supNormOn f a b = sSup (f '' Set.Icc a b) := by rfl

/-- Product of a non-negative upper semicontinuous function on `s` and a non-negative continuous
function is upper semicontinuous on `s`. -/
theorem upperSemicontinuousOn_mul_nonneg_continuous {s : Set ℝ} {f g : ℝ → ℝ}
    (hf_usc : UpperSemicontinuousOn f s) (hf_nn : ∀ t ∈ s, 0 ≤ f t)
    (hg_cont : Continuous g) (hg_nn : ∀ t, 0 ≤ g t) :
    UpperSemicontinuousOn (fun t ↦ f t * g t) s := by
  intro t ht c hc
  set δ : ℝ := c - f t * g t; have hδ : 0 < δ := sub_pos.mpr hc
  have hgt1 : 0 < g t + 1 := by linarith [hg_nn t]
  have hdu : 0 < δ / (2 * (g t + 1)) := by positivity
  set u : ℝ := f t + δ / (2 * (g t + 1))
  have hu_pos : 0 < u := add_pos_of_nonneg_of_pos (hf_nn t ht) hdu
  set v : ℝ := g t + δ / (2 * u)
  have hgv : g t < v := lt_add_of_pos_right (g t) (by positivity)
  have huv_lt : u * v < c := by
    have hmul : u * v = u * g t + δ / 2 := by
      change u * (g t + δ / (2 * u)) = u * g t + δ / 2; field_simp [hu_pos.ne']
    have hrew : (δ / (2 * (g t + 1))) * g t = (δ / 2) * (g t / (g t + 1)) := by
      simp only [div_eq_mul_inv, mul_inv]; ring
    have hterm : (δ / (2 * (g t + 1))) * g t < δ / 2 := by
      rw [hrew]; exact mul_lt_of_lt_one_right (half_pos hδ) ((div_lt_one hgt1).mpr (lt_add_one _))
    dsimp only [u] at hmul; linarith
  filter_upwards [hf_usc t ht u (lt_add_of_pos_right (f t) hdu),
    (hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (Iio_mem_nhds hgv),
    self_mem_nhdsWithin] with x hfx hgx _
  rcases lt_or_ge (f x) 0 with hfx_neg | hfx_nn
  · exact ((mul_nonpos_of_nonpos_of_nonneg hfx_neg.le (hg_nn x)).trans
      (mul_nonneg hu_pos.le ((hg_nn t).trans hgv.le))).trans_lt huv_lt
  · exact (mul_le_mul hfx.le hgx.le (hg_nn x) hu_pos.le).trans_lt huv_lt

/-- Any upper semicontinuous function on a nonempty compact interval `[a, b]` attains
`supNormOn`. -/
theorem exists_isMaxOn_supNormOn_of_usc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf_usc : UpperSemicontinuousOn f (Set.Icc a b)) :
    ∃ t ∈ Set.Icc a b, IsMaxOn f (Set.Icc a b) t ∧ supNormOn f a b = f t := by
  obtain ⟨t, ht, hmax⟩ := hf_usc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) isCompact_Icc
  exact ⟨t, ht, hmax, le_antisymm
    (csSup_le ((Set.nonempty_Icc.mpr hab).image f) fun _ ⟨_, hs, hs_eq⟩ ↦ hs_eq ▸ hmax hs)
    (le_csSup (hf_usc.bddAbove_of_isCompact isCompact_Icc) ⟨t, ht, rfl⟩)⟩

/-- Pointwise upper bound by `supNormOn` on `[a, b]` for upper semicontinuous functions. -/
theorem le_supNormOn_of_usc {a b : ℝ} {f : ℝ → ℝ}
    (hf_usc : UpperSemicontinuousOn f (Set.Icc a b)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    f t ≤ supNormOn f a b :=
  le_csSup (hf_usc.bddAbove_of_isCompact isCompact_Icc) ⟨t, ht, rfl⟩

/-- For a non-negative upper semicontinuous weight `w` supported on more than `n` weighted points
of `[a, b]`, the weighted sup-norm `supNormOn (fun t ↦ w t * genPolyProd ν y t) a b` is positive. -/
theorem supNormOn_mul_genPolyProd_pos {n : ℕ} {ν : Fin n → ℝ} (hν : ∀ i, 0 < ν i)
    {a b : ℝ} (hab : a < b) {w : ℝ → ℝ} (hw_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ w t)
    (hw_usc : UpperSemicontinuousOn w (Set.Icc a b))
    (hw_supp : Set.Infinite {t ∈ Set.Ioo a b | w t ≠ 0} ∨
      ∃ hfin : {t ∈ Set.Ioo a b | w t ≠ 0}.Finite,
        (n : ℝ) < (hfin.toFinset.card : ℝ) +
          (if w a ≠ 0 then (1 / 2 : ℝ) else 0) + (if w b ≠ 0 then (1 / 2 : ℝ) else 0))
    (y : Fin n → ℝ) :
    0 < supNormOn (fun t ↦ w t * genPolyProd ν y t) a b := by
  classical
  have hpts : ∃ T : Finset ℝ, (∀ t ∈ T, t ∈ Set.Icc a b ∧ w t ≠ 0) ∧ T.card = n + 1 := by
    rcases hw_supp with hinf | ⟨hfin, hlt⟩
    · obtain ⟨T, hT, hcard⟩ := hinf.exists_subset_card_eq (n + 1)
      exact ⟨T, fun t ht ↦ ⟨Set.Ioo_subset_Icc_self (hT ht).1, (hT ht).2⟩, hcard⟩
    · let S : Finset ℝ := hfin.toFinset
      have hS : ∀ t ∈ S, t ∈ Set.Ioo a b ∧ w t ≠ 0 := fun t ht ↦ hfin.mem_toFinset.mp ht
      have ha_le : (if w a ≠ 0 then (1 / 2 : ℝ) else 0) ≤ 1 / 2 := by split_ifs <;> norm_num
      have hb_le : (if w b ≠ 0 then (1 / 2 : ℝ) else 0) ≤ 1 / 2 := by split_ifs <;> norm_num
      have hge_n : n ≤ S.card := by
        by_contra hc
        have : (S.card : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hc
        linarith
      rcases lt_or_eq_of_le hge_n with hgt | heq
      · obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
        exact ⟨T, fun t ht ↦ ⟨Set.Ioo_subset_Icc_self (hS t (hT ht)).1, (hS t (hT ht)).2⟩, hcard⟩
      · have hend : w a ≠ 0 ∨ w b ≠ 0 := by
          by_contra hc; push Not at hc
          simp only [hc.1, hc.2, ne_eq, not_true_eq_false, ↓reduceIte, add_zero] at hlt
          have : (n : ℝ) = (S.card : ℝ) := by exact_mod_cast heq
          linarith
        have add_end : ∀ e ∈ Set.Icc a b, e ∉ S → w e ≠ 0 →
            ∃ T : Finset ℝ, (∀ t ∈ T, t ∈ Set.Icc a b ∧ w t ≠ 0) ∧ T.card = n + 1 :=
          fun e he_mem he_not he_ne ↦ ⟨insert e S, fun t ht ↦ by
            rcases Finset.mem_insert.mp ht with rfl | ht'
            · exact ⟨he_mem, he_ne⟩
            · exact ⟨Set.Ioo_subset_Icc_self (hS t ht').1, (hS t ht').2⟩,
            by rw [Finset.card_insert_of_notMem he_not, ← heq]⟩
        rcases hend with ha | hb
        · exact add_end a ⟨le_rfl, hab.le⟩ (fun h ↦ (hS a h).1.1.ne rfl) ha
        · exact add_end b ⟨hab.le, le_rfl⟩ (fun h ↦ (hS b h).1.2.ne' rfl) hb
  obtain ⟨T, hT, hTcard⟩ := hpts
  let Y : Finset ℝ := Finset.univ.image y
  have hYcard : Y.card ≤ n := (Finset.card_image_le (f := y) (s := Finset.univ)).trans (by simp)
  have hnot_sub : ¬ T ⊆ Y := fun hsub ↦ by have hle := Finset.card_le_card hsub; omega
  obtain ⟨t₀, ht₀T, ht₀Y⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨ht₀_mem, hw_ne⟩ := hT t₀ ht₀T
  have hw_pos : 0 < w t₀ := lt_of_le_of_ne (hw_nonneg t₀ ht₀_mem) (Ne.symm hw_ne)
  have hne_y : ∀ k : Fin n, t₀ ≠ y k :=
    fun k (heq : t₀ = y k) ↦ ht₀Y (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, heq.symm⟩)
  have husc := upperSemicontinuousOn_mul_nonneg_continuous hw_usc hw_nonneg
    (continuous_genPolyProd hν y) (genPolyProd_nonneg ν y)
  exact (mul_pos hw_pos ((genPolyProd_pos_iff hν y t₀).mpr hne_y)).trans_le
    (le_supNormOn_of_usc husc ht₀_mem)

/-! ### Logarithmic kernel and `[0, 1]` sum-of-translates evaluation -/

/-- Logarithmic external field associated to a non-negative weight `w`: `⊥` when `w u = 0` and
`(Real.log (w u) : EReal)` otherwise. -/
noncomputable def logWeightField (w : ℝ → ℝ) (u : ℝ) : EReal :=
  if w u = 0 then ⊥ else (Real.log (w u) : EReal)

/-- Unapplied unfolding equation for `logWeightField`. -/
theorem logWeightField_def :
    logWeightField = fun w u ↦ if w u = 0 then ⊥ else (Real.log (w u) : EReal) := by rfl

@[simp, grind =]
theorem logWeightField_apply (w : ℝ → ℝ) (u : ℝ) :
    logWeightField w u = if w u = 0 then ⊥ else (Real.log (w u) : EReal) := by rfl

/-- `logWeightField w u = ⊥` if and only if `w u = 0`. -/
theorem logWeightField_eq_bot_iff {w : ℝ → ℝ} {u : ℝ} :
    logWeightField w u = ⊥ ↔ w u = 0 := by
  rw [logWeightField_apply]; split_ifs with h <;> simp [h, EReal.coe_ne_bot]

/-- The logarithmic kernel `s ↦ Real.log |s|` is singular, strictly concave, and monotone. -/
theorem isSingular_strictConcave_strictMono_logAbs :
    IsSingularKernel (fun s : ℝ ↦ Real.log |s|) ∧
      IsStrictConcaveKernel (fun s : ℝ ↦ Real.log |s|) ∧
      IsMonotoneKernel (fun s : ℝ ↦ Real.log |s|) := by
  have hlog : (fun s : ℝ ↦ Real.log |s|) = Real.log := funext Real.log_abs
  have hconc_neg : StrictConcaveOn ℝ (Set.Ioo (-1 : ℝ) 0) Real.log :=
    strictConcaveOn_log_Iio.subset (fun _ hs ↦ hs.2) (convex_Ioo (-1) 0)
  have hconc_pos : StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) Real.log :=
    strictConcaveOn_log_Ioi.subset (fun _ hs ↦ hs.1) (convex_Ioo 0 1)
  have hker : IsKernelFunction Real.log := (isKernelFunction_iff Real.log).mpr
    ⟨hconc_neg.concaveOn, hconc_pos.concaveOn, ⊥,
      EReal.tendsto_coe_nhds_bot_iff.mpr Real.tendsto_log_nhdsGT_zero,
      EReal.tendsto_coe_nhds_bot_iff.mpr Real.tendsto_log_nhdsLT_zero⟩
  rw [hlog]
  exact ⟨isSingularKernel_iff_tendsto_atBot.mpr
      ⟨hker, Real.tendsto_log_nhdsGT_zero, Real.tendsto_log_nhdsLT_zero⟩,
    (isStrictConcaveKernel_iff Real.log).mpr ⟨hker, hconc_neg, hconc_pos⟩,
    (isMonotoneKernel_iff Real.log).mpr ⟨hker,
      fun x hx y hy hxy ↦ by
        rw [← Real.log_abs x, ← Real.log_abs y]
        exact Real.log_le_log (abs_pos.mpr hy.2.ne)
          (by rw [abs_of_neg hx.2, abs_of_neg hy.2]; linarith),
      fun x hx y hy hxy ↦ Real.log_le_log hx.1 hxy⟩⟩

/-- For `c > 0`, `s ↦ c * Real.log |s|` is singular and strictly monotone. -/
theorem isSingular_strictMono_mul_logAbs {c : ℝ} (hc : 0 < c) :
    IsSingularKernel (fun s : ℝ ↦ c * Real.log |s|) ∧
      IsStrictMonotoneKernel (fun s : ℝ ↦ c * Real.log |s|) := by
  obtain ⟨hKs, hKsc, hKm⟩ := isSingular_strictConcave_strictMono_logAbs
  obtain ⟨_, hKsm_anti, hKsm_mono⟩ := (isStrictMonotoneKernel_iff _).mp
    (hKsc.isStrictMonotoneKernel_of_isMonotoneKernel hKm)
  obtain ⟨hker, hrt, hlt⟩ := isSingularKernel_iff_tendsto_atBot.mp hKs
  obtain ⟨hneg, hpos, L, hLr, hLl⟩ := (isKernelFunction_iff _).mp hker
  have hmul_lim : ∀ {F : Filter ℝ}, Filter.Tendsto (fun s ↦ (Real.log |s| : EReal)) F (𝓝 L) →
      Filter.Tendsto (fun s ↦ ((c * Real.log |s| : ℝ) : EReal)) F (𝓝 ((c : EReal) * L)) :=
    fun h ↦ (EReal.Tendsto.const_mul h (Or.inl (EReal.coe_ne_bot c))
      (Or.inl (EReal.coe_ne_top c))).congr fun s ↦ (EReal.coe_mul c _).symm
  have hker_c : IsKernelFunction (fun s : ℝ ↦ c * Real.log |s|) :=
    (isKernelFunction_iff _).mpr ⟨hneg.smul hc.le, hpos.smul hc.le, (c : EReal) * L,
      hmul_lim hLr, hmul_lim hLl⟩
  exact ⟨isSingularKernel_iff_tendsto_atBot.mpr
      ⟨hker_c, (Filter.tendsto_const_mul_atBot_of_pos hc).mpr hrt,
        (Filter.tendsto_const_mul_atBot_of_pos hc).mpr hlt⟩,
    (isStrictMonotoneKernel_iff _).mpr ⟨hker_c,
      fun x hx y hy hxy ↦ mul_lt_mul_of_pos_left (hKsm_anti hx hy hxy) hc,
      fun x hx y hy hxy ↦ mul_lt_mul_of_pos_left (hKsm_mono hx hy hxy) hc⟩⟩

private lemma kernelExt_mul_logAbs_eq {c : ℝ} (hc : 0 < c) {s : ℝ}
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) (hs0 : s ≠ 0) :
    kernelExt (fun t : ℝ ↦ c * Real.log |t|) s = ((c * Real.log |s| : ℝ) : EReal) := by
  have hK := (isSingular_strictMono_mul_logAbs hc).1.isKernelFunction
  have hcont_at : ∀ x : ℝ, x ≠ 0 →
      ContinuousAt (fun t : ℝ ↦ ((c * Real.log |t| : ℝ) : EReal)) x := fun x hx ↦
    continuous_coe_real_ereal.continuousAt.comp
      (continuousAt_const.mul ((Real.continuousAt_log (abs_ne_zero.mpr hx)).comp
        continuous_abs.continuousAt))
  rcases eq_or_lt_of_le hs.1 with rfl | hgt
  · have hlog1 : c * Real.log |(-1 : ℝ)| = 0 := by norm_num
    have hlim1 : Filter.Tendsto (kernelExt (fun t : ℝ ↦ c * Real.log |t|)) (𝓝[>] (-1))
        (𝓝 (0 : EReal)) := by
      refine (((hcont_at (-1) (by norm_num)).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_).trans
        (by rw [hlog1, EReal.coe_zero])
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 0)] with t ht
      exact (kernelExt_of_mem_Ioo_neg (K := fun s ↦ c * Real.log |s|) ht).symm
    simpa [hlog1] using tendsto_nhds_unique hK.tendsto_kernelExt_neg_one hlim1
  · rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · have hlog1 : c * Real.log |(1 : ℝ)| = 0 := by norm_num
      have hlim1 : Filter.Tendsto (kernelExt (fun t : ℝ ↦ c * Real.log |t|)) (𝓝[<] 1)
          (𝓝 (0 : EReal)) := by
        refine (((hcont_at 1 one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_).trans
          (by rw [hlog1, EReal.coe_zero])
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with t ht
        exact (kernelExt_of_mem_Ioo_pos (K := fun s ↦ c * Real.log |s|) ht).symm
      simpa [hlog1] using tendsto_nhds_unique hK.tendsto_kernelExt_one hlim1
    · exact kernelExt_of_mem_Ioo_of_ne_zero ⟨hgt, hlt⟩ hs0

/-- Evaluation of `sumTranslates` for logarithmic kernels `ν i * Real.log |·|` and
`logWeightField w` on `[0, 1]`. -/
theorem sumTranslates_logWeightField_eq {n : ℕ} {ν : Fin n → ℝ} (hν : ∀ i, 0 < ν i)
    {w : ℝ → ℝ} (hw_nonneg : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w u)
    {y : Fin n → ℝ} (hy : y ∈ closedSimplex n) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    let K_vec : Fin n → ℝ → ℝ := fun i s ↦ ν i * Real.log |s|
    (sumTranslates K_vec (logWeightField w) y u = ⊥ ↔ w u * genPolyProd ν y u = 0) ∧
    (0 < w u * genPolyProd ν y u →
      sumTranslates K_vec (logWeightField w) y u =
        ((Real.log (w u * genPolyProd ν y u) : ℝ) : EReal)) := by
  intro K_vec
  have hKsing : ∀ i, IsSingularKernel (K_vec i) := fun i ↦
    (isSingular_strictMono_mul_logAbs (hν i)).1
  have hpos_eval : 0 < w u * genPolyProd ν y u →
      sumTranslates K_vec (logWeightField w) y u =
        ((Real.log (w u * genPolyProd ν y u) : ℝ) : EReal) := by
    intro hpos
    have hw_ne : w u ≠ 0 := fun h ↦ by rw [h, zero_mul] at hpos; exact lt_irrefl 0 hpos
    have hw_pos : 0 < w u := lt_of_le_of_ne (hw_nonneg u hu) (Ne.symm hw_ne)
    have hprod_pos : 0 < genPolyProd ν y u := by
      by_contra hle
      rw [le_antisymm (not_lt.mp hle) (genPolyProd_nonneg ν y u), mul_zero] at hpos
      exact lt_irrefl 0 hpos
    have hne : ∀ i : Fin n, u ≠ y i := (genPolyProd_pos_iff hν y u).mp hprod_pos
    have hsub_Icc : ∀ i : Fin n, u - y i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦
      ⟨by linarith [((mem_closedSimplex_iff.mp hy).1 i).2, hu.1],
       by linarith [((mem_closedSimplex_iff.mp hy).1 i).1, hu.2]⟩
    have hpure : pureSumTranslates K_vec y u =
        ((∑ i : Fin n, ν i * Real.log |u - y i| : ℝ) : EReal) := by
      rw [pureSumTranslates_apply]
      have hcoe_sum : ∀ s : Finset (Fin n), ((∑ i ∈ s, ν i * Real.log |u - y i| : ℝ) : EReal) =
          ∑ i ∈ s, ((ν i * Real.log |u - y i| : ℝ) : EReal) := by
        intro s; induction s using Finset.cons_induction <;> simp_all [EReal.coe_add]
      rw [hcoe_sum]; exact Finset.sum_congr rfl fun i _ ↦
        kernelExt_mul_logAbs_eq (hν i) (hsub_Icc i) (sub_ne_zero.mpr (hne i))
    rw [sumTranslates_apply, hpure, logWeightField_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hw_ne, ← EReal.coe_add]
    congr 1; rw [Real.log_mul hw_pos.ne' hprod_pos.ne', genPolyProd_apply,
      Real.log_prod fun i _ ↦ (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hne i))) _).ne']
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Real.log_rpow (abs_pos.mpr (sub_ne_zero.mpr (hne i))), mul_comm]
  refine ⟨⟨fun hbot ↦ ?_, fun hzero ↦ ?_⟩, hpos_eval⟩
  · rcases eq_or_lt_of_le (mul_nonneg (hw_nonneg u hu) (genPolyProd_nonneg ν y u)) with hz | hp
    exacts [hz.symm, by exfalso; rw [hpos_eval hp] at hbot; exact EReal.coe_ne_bot _ hbot]
  · rw [sumTranslates_apply, EReal.add_eq_bot_iff]
    rcases mul_eq_zero.mp hzero with hw0 | hp0
    · exact Or.inl (logWeightField_eq_bot_iff.mpr hw0)
    · right
      have hne_all : ¬ ∀ k : Fin n, u ≠ y k :=
        fun h ↦ hp0.not_gt ((genPolyProd_pos_iff hν y u).mpr h)
      push Not at hne_all; obtain ⟨i, rfl⟩ := hne_all
      rw [pureSumTranslates_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        sub_self, (hKsing i).kernelExt_zero, EReal.bot_add]

/-! ### Perturbation lemma outside `regularitySet` -/

private lemma mul_rpow_lt_of_bound {Mw M ν δ : ℝ} (hMw : 0 < Mw) (hM : 0 < M)
    (hν : 0 < ν) (hδ0 : 0 ≤ δ) (hδ : δ < (M / (2 * Mw)) ^ (1 / ν)) : Mw * δ ^ ν < M := by
  have hpow := Real.rpow_lt_rpow hδ0 hδ hν
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hν.ne', Real.rpow_one] at hpow
  calc Mw * δ ^ ν < Mw * (M / (2 * Mw)) := mul_lt_mul_of_pos_left hpow hMw
    _ = M / 2 := by field_simp [hMw.ne']
    _ < M := by linarith

private lemma rpow_pair_lt_of_dist {ν₁ ν₂ ε d D : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hε : 0 < ε) (hd : ε / ν₁ < d) (hD : d ≤ D) :
    (d - ε / ν₁) ^ ν₁ * (D + ε / ν₂) ^ ν₂ < d ^ ν₁ * D ^ ν₂ := by
  set δ₁ := ε / ν₁; set δ₂ := ε / ν₂
  have hδ₁_pos : 0 < δ₁ := div_pos hε hν₁; have hδ₂_pos : 0 < δ₂ := div_pos hε hν₂
  have hd_pos : 0 < d := hδ₁_pos.trans hd; have hD_pos : 0 < D := hd_pos.trans_le hD
  have hr1_pos : 0 < 1 - δ₁ / d := sub_pos.mpr ((div_lt_one hd_pos).mpr hd)
  have hr2_pos : 0 < 1 + δ₂ / D := by positivity
  have hlog1 : Real.log (1 - δ₁ / d) < -(δ₁ / d) := by
    have := Real.log_lt_sub_one_of_pos hr1_pos (sub_lt_self 1 (div_pos hδ₁_pos hd_pos)).ne; linarith
  have hlog2 : Real.log (1 + δ₂ / D) < δ₂ / D := by
    have := Real.log_lt_sub_one_of_pos hr2_pos (lt_add_of_pos_right 1 (div_pos hδ₂_pos hD_pos)).ne'
    linarith
  have hlog_sum : ν₁ * Real.log (1 - δ₁ / d) + ν₂ * Real.log (1 + δ₂ / D) < 0 := by
    have h1 := mul_lt_mul_of_pos_left hlog1 hν₁; have h2 := mul_lt_mul_of_pos_left hlog2 hν₂
    have he1 : ν₁ * -(δ₁ / d) = -(ε / d) := by dsimp [δ₁]; field_simp [hν₁.ne', hd_pos.ne']
    have he2 : ν₂ * (δ₂ / D) = ε / D := by dsimp [δ₂]; field_simp [hν₂.ne', hD_pos.ne']
    have hdiv : ε / D ≤ ε / d := div_le_div_of_nonneg_left hε.le hd_pos hD
    linarith
  have hpow_lt : (1 - δ₁ / d) ^ ν₁ * (1 + δ₂ / D) ^ ν₂ < 1 := by
    rw [← Real.exp_log (Real.rpow_pos_of_pos hr1_pos ν₁),
      ← Real.exp_log (Real.rpow_pos_of_pos hr2_pos ν₂), ← Real.exp_add,
      Real.log_rpow hr1_pos, Real.log_rpow hr2_pos]
    exact (Real.exp_lt_exp.mpr hlog_sum).trans_eq Real.exp_zero
  rw [show d - δ₁ = d * (1 - δ₁ / d) by field_simp [hd_pos.ne'],
    show D + δ₂ = D * (1 + δ₂ / D) by field_simp [hD_pos.ne'],
    Real.mul_rpow hd_pos.le hr1_pos.le, Real.mul_rpow hD_pos.le hr2_pos.le]
  have hb : 0 < d ^ ν₁ * D ^ ν₂ :=
    mul_pos (Real.rpow_pos_of_pos hd_pos _) (Real.rpow_pos_of_pos hD_pos _)
  nlinarith

private lemma mul_genPolyProd_lt_of_le_prod {n : ℕ} {ν : Fin n → ℝ} (hν : ∀ i, 0 < ν i)
    {w : ℝ → ℝ} (hw_nn : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w u)
    (hw_usc : UpperSemicontinuousOn w (Set.Icc 0 1)) {x x' : Fin n → ℝ} {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) {M : ℝ} (hM : 0 < M)
    (hsup : supNormOn (fun t ↦ w t * genPolyProd ν x t) 0 1 = M)
    (hle : genPolyProd ν x' u ≤ genPolyProd ν x u)
    (hlt : 0 < genPolyProd ν x u → genPolyProd ν x' u < genPolyProd ν x u) :
    w u * genPolyProd ν x' u < M := by
  rcases eq_or_lt_of_le (hw_nn u hu) with hw0 | hw_pos
  · rw [← hw0, zero_mul]; exact hM
  · rcases eq_or_lt_of_le (genPolyProd_nonneg ν x u) with hp0 | hp_pos
    · rw [le_antisymm (hle.trans hp0.symm.le) (genPolyProd_nonneg ν x' u), mul_zero]; exact hM
    · have husc_x := upperSemicontinuousOn_mul_nonneg_continuous hw_usc hw_nn
        (continuous_genPolyProd hν x) (genPolyProd_nonneg ν x)
      exact (mul_lt_mul_of_pos_left (hlt hp_pos) hw_pos).trans_le
        (hsup ▸ le_supNormOn_of_usc husc_x hu)

private lemma mul_genPolyProd_lt_of_update {n : ℕ} {ν : Fin n → ℝ} (hν : ∀ i, 0 < ν i)
    {w : ℝ → ℝ} (hw_nn : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w u)
    (hw_usc : UpperSemicontinuousOn w (Set.Icc 0 1)) {x : Fin n → ℝ} {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) {M : ℝ} (hM : 0 < M)
    (hsup : supNormOn (fun t ↦ w t * genPolyProd ν x t) 0 1 = M) (q : Fin n) (val : ℝ)
    (hq_lt : |u - val| ^ ν q < |u - x q| ^ ν q) :
    w u * genPolyProd ν (Function.update x q val) u < M := by
  classical
  refine mul_genPolyProd_lt_of_le_prod hν hw_nn hw_usc hu hM hsup ?_ fun hpos ↦ ?_
  · rw [genPolyProd_apply, genPolyProd_apply]
    refine Finset.prod_le_prod₀ (fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _) fun k _ ↦ ?_
    by_cases hkq : k = q
    · subst hkq; rw [Function.update_self]; exact hq_lt.le
    · rw [Function.update_of_ne hkq]
  · have hne_x := (genPolyProd_pos_iff hν x u).mp hpos
    rw [genPolyProd_apply, genPolyProd_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
    have hrest : (∏ k ∈ Finset.univ.erase q, |u - Function.update x q val k| ^ ν k) =
        ∏ k ∈ Finset.univ.erase q, |u - x k| ^ ν k :=
      Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [hrest, Function.update_self]
    exact mul_lt_mul_of_pos_right hq_lt
      (Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hne_x k))) _)

private lemma mul_genPolyProd_lt_of_zero {n : ℕ} {ν : Fin n → ℝ} (hν : ∀ i, 0 < ν i)
    {x x' : Fin n → ℝ} {w : ℝ → ℝ} {u M : ℝ} (hM : 0 < M)
    (hz : w u * genPolyProd ν x u = 0) (hstay : ∀ i : Fin n, u = x i → x' i = x i) :
    w u * genPolyProd ν x' u < M := by
  rcases mul_eq_zero.mp hz with hw0 | hp0
  · rw [hw0, zero_mul]; exact hM
  · have hne_all : ¬ ∀ k : Fin n, u ≠ x k :=
      fun h ↦ hp0.not_gt ((genPolyProd_pos_iff hν x u).mpr h)
    push Not at hne_all; obtain ⟨i, hi⟩ := hne_all
    have h0' : genPolyProd ν x' u = 0 := by
      rw [genPolyProd_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [hstay i hi, ← hi, sub_self, abs_zero, Real.zero_rpow (hν i).ne'])
    rw [h0', mul_zero]; exact hM

/-- Perturbation lemma: for any `x ∈ closedSimplex n \ regularitySet K_vec (logWeightField w)`,
there exists `x' ∈ closedSimplex n` with strictly smaller weighted sup-norm on `[0, 1]`. -/
theorem exists_smaller_supNormOn_of_notMem_regularitySet {n : ℕ} (hn : 0 < n)
    {ν : Fin n → ℝ} (hν : ∀ i, 0 < ν i) {w : ℝ → ℝ}
    (hw_nonneg : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w u)
    (hw_usc : UpperSemicontinuousOn w (Set.Icc 0 1))
    (hw_supp : Set.Infinite {u ∈ Set.Ioo (0 : ℝ) 1 | w u ≠ 0} ∨
      ∃ hfin : {u ∈ Set.Ioo (0 : ℝ) 1 | w u ≠ 0}.Finite,
        (n : ℝ) < (hfin.toFinset.card : ℝ) +
          (if w 0 ≠ 0 then (1 / 2 : ℝ) else 0) + (if w 1 ≠ 0 then (1 / 2 : ℝ) else 0))
    {x : Fin n → ℝ} (hx : x ∈ closedSimplex n)
    (hx_not : x ∉ regularitySet (fun i s ↦ ν i * Real.log |s|) (logWeightField w)) :
    ∃ x' ∈ closedSimplex n,
      supNormOn (fun u ↦ w u * genPolyProd ν x' u) 0 1 <
        supNormOn (fun u ↦ w u * genPolyProd ν x u) 0 1 := by
  classical
  obtain ⟨hx01, hxmono⟩ := mem_closedSimplex_iff.mp hx
  let K_vec : Fin n → ℝ → ℝ := fun i s ↦ ν i * Real.log |s|
  let J := logWeightField w
  have hex_j0 : ∃ j₀ : Fin (n + 1), intervalMaxEReal K_vec J x j₀ = ⊥ := by
    by_cases hx_os : x ∈ openSimplex n
    · rw [mem_regularitySet_iff, not_and] at hx_not; have hnot := hx_not hx_os; push Not at hnot
      exact hnot
    · have hnsm : ¬ StrictMono (extNode x) := fun hsm ↦ hx_os <| mem_openSimplex_iff.mpr
        ⟨fun r ↦ ⟨by simpa using hsm (Fin.succ_pos r.castSucc),
            by simpa using hsm (Fin.castSucc_lt_last r.succ)⟩,
          fun r₁ r₂ hr ↦ by
            simpa using hsm (Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr hr))⟩
      rw [Fin.strictMono_iff_lt_succ] at hnsm; push Not at hnsm; obtain ⟨j₀, hle⟩ := hnsm
      have heq := le_antisymm (monotone_extNode hx (Fin.castSucc_le_succ j₀)) hle
      obtain ⟨r, hr⟩ : ∃ r : Fin n, extNode x j₀.castSucc = x r := by
        by_cases hj0 : j₀.1 = 0
        · exact ⟨⟨0, hn⟩, heq.trans (by rw [show j₀.succ = (⟨0, hn⟩ : Fin n).castSucc.succ from
            Fin.ext (by simp [hj0]), extNode_succ_castSucc])⟩
        · exact ⟨⟨j₀.1 - 1, by omega⟩, by rw [show j₀.castSucc =
            (⟨j₀.1 - 1, by omega⟩ : Fin n).castSucc.succ from Fin.ext (by simp; omega),
            extNode_succ_castSucc]⟩
      refine ⟨j₀, ?_⟩
      rw [intervalMaxEReal_apply, sSup_eq_bot]; rintro _ ⟨t, ht, rfl⟩
      rw [mem_nodeInterval_iff, hr, ← heq, hr] at ht; rw [le_antisymm ht.2 ht.1]
      exact (sumTranslates_logWeightField_eq hν hw_nonneg hx (hx01 r)).1.mpr (by
        rw [genPolyProd_apply, Finset.prod_eq_zero (Finset.mem_univ r)
          (by simp [Real.zero_rpow (hν r).ne']), mul_zero])
  obtain ⟨j₀, hj₀_bot⟩ := hex_j0
  set α : ℝ := extNode x j₀.castSucc; set β : ℝ := extNode x j₀.succ
  have hα0 : 0 ≤ α := (extNode_mem_Icc hx j₀.castSucc).1
  have hβ1 : β ≤ 1 := (extNode_mem_Icc hx j₀.succ).2
  have hαβ : α ≤ β := monotone_extNode hx (Fin.castSucc_le_succ j₀)
  have hzero_on : ∀ u ∈ Set.Icc α β, w u * genPolyProd ν x u = 0 := fun u hu ↦ by
    have hu_node : u ∈ nodeInterval x j₀ := mem_nodeInterval_iff.mpr hu
    have hle : sumTranslates K_vec J x u ≤ intervalMaxEReal K_vec J x j₀ := by
      rw [intervalMaxEReal_apply]; exact le_sSup ⟨u, hu_node, rfl⟩
    rw [hj₀_bot] at hle
    exact (sumTranslates_logWeightField_eq hν hw_nonneg hx
      (nodeInterval_subset_Icc hx j₀ hu_node)).1.mp (le_bot_iff.mp hle)
  have hnot_full : 0 < α ∨ β < 1 := by
    by_contra hno; push Not at hno
    have hpos_M := supNormOn_mul_genPolyProd_pos hν zero_lt_one hw_nonneg hw_usc hw_supp x
    obtain ⟨u, hu01, _, hsup_u⟩ := exists_isMaxOn_supNormOn_of_usc zero_le_one
      (upperSemicontinuousOn_mul_nonneg_continuous hw_usc hw_nonneg
        (continuous_genPolyProd hν x) (genPolyProd_nonneg ν x))
    linarith [hzero_on u ⟨(le_antisymm hno.1 hα0).symm ▸ hu01.1,
      hu01.2.trans_eq (le_antisymm hβ1 hno.2).symm⟩]
  set M : ℝ := supNormOn (fun u ↦ w u * genPolyProd ν x u) 0 1
  have hM_pos : 0 < M := supNormOn_mul_genPolyProd_pos hν zero_lt_one hw_nonneg hw_usc hw_supp x
  obtain ⟨u_w, _, _, hw_max_eq⟩ := exists_isMaxOn_supNormOn_of_usc zero_le_one hw_usc
  set Mw : ℝ := max (w u_w) 1
  have hMw_pos : 0 < Mw := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hw_le_Mw : ∀ u ∈ Set.Icc (0 : ℝ) 1, w u ≤ Mw := fun u hu ↦
    (le_trans (le_supNormOn_of_usc hw_usc hu) (by rw [hw_max_eq])).trans (le_max_left _ _)
  have hprod_le_single : ∀ {y : Fin n → ℝ}, y ∈ closedSimplex n → ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ i : Fin n, w u * genPolyProd ν y u ≤ Mw * |u - y i| ^ ν i := fun {y} hy u hu i ↦ by
    have hle1 : ∀ k : Fin n, |u - y k| ^ ν k ≤ 1 := fun k ↦ Real.rpow_le_one (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [hu.1, ((mem_closedSimplex_iff.mp hy).1 k).2],
        by linarith [hu.2, ((mem_closedSimplex_iff.mp hy).1 k).1]⟩) (hν k).le
    have hprod_le : genPolyProd ν y u ≤ |u - y i| ^ ν i := by
      rw [genPolyProd_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg _) _)
        (Finset.prod_le_one₀ (fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _) fun k _ ↦ hle1 k)
    exact mul_le_mul (hw_le_Mw u hu) hprod_le (genPolyProd_nonneg ν y u) hMw_pos.le
  have hfinish : ∀ {x' : Fin n → ℝ}, x' ∈ closedSimplex n →
      (∀ u ∈ Set.Icc (0 : ℝ) 1, w u * genPolyProd ν x' u < M) →
      ∃ x' ∈ closedSimplex n, supNormOn (fun u ↦ w u * genPolyProd ν x' u) 0 1 < M :=
    fun {x'} hx' hlt ↦ by
      have husc' := upperSemicontinuousOn_mul_nonneg_continuous hw_usc hw_nonneg
        (continuous_genPolyProd hν x') (genPolyProd_nonneg ν x')
      obtain ⟨u', hu', _, hsup'⟩ := exists_isMaxOn_supNormOn_of_usc zero_le_one husc'
      exact ⟨x', hx', hsup'.symm ▸ hlt u' hu'⟩
  have hright_data : β < 1 → ∃ (q : Fin n) (R : ℝ), x q = β ∧ β < R ∧ R ≤ 1 ∧
      (∀ k : Fin n, q < k → R ≤ x k) ∧ (∀ k : Fin n, k ≤ q → x k ≤ β) ∧ j₀.1 ≤ q.1 := by
    intro hβ_lt
    have hj_lt : j₀.1 < n := by
      by_contra hc; have hjn : j₀.1 = n := by omega
      have h1 : β = 1 := by dsimp [β]; rw [show j₀.succ = Fin.last (n + 1) from
        Fin.ext (by simp [hjn]), extNode_last]
      linarith
    let j₁ : Fin n := ⟨j₀.1, hj_lt⟩
    have hj₁_eq : x j₁ = β := by
      dsimp [β]; rw [show j₀.succ = j₁.castSucc.succ from Fin.ext (by simp [j₁]),
        extNode_succ_castSucc]
    let S : Finset (Fin n) := Finset.univ.filter fun k ↦ x k = β
    have hS_ne : S.Nonempty := ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁_eq⟩⟩
    let q : Fin n := S.max' hS_ne
    have hq_mem : x q = β := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
    let R : ℝ := if h : q.1 + 1 < n then x ⟨q.1 + 1, h⟩ else 1
    refine ⟨q, R, hq_mem, ?_, ?_, ?_, fun k hk ↦ hq_mem ▸ hxmono hk,
      S.le_max' j₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁_eq⟩)⟩
    · dsimp only [R]; split_ifs with hqn
      · refine lt_of_le_of_ne (hq_mem ▸ hxmono (Fin.mk_le_mk.mpr (Nat.le_succ q.1))) fun heq ↦ ?_
        have hle_q := S.le_max' ⟨q.1 + 1, hqn⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩)
        change q.1 + 1 ≤ q.1 at hle_q; omega
      · exact hβ_lt
    · dsimp only [R]; split_ifs with hqn; exacts [(hx01 _).2, le_rfl]
    · intro k hk; dsimp only [R]; split_ifs with hqn
      exacts [hxmono (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hk)), by omega]
  have hleft_data : 0 < α → ∃ (p : Fin n) (L : ℝ), x p = α ∧ 0 ≤ L ∧ L < α ∧
      (∀ k : Fin n, k < p → x k ≤ L) ∧ (∀ k : Fin n, p ≤ k → α ≤ x k) ∧ p.1 ≤ j₀.1 - 1 := by
    intro hα_pos
    have hj_pos : 0 < j₀.1 := by
      by_contra hc; have hj0 : j₀.1 = 0 := by omega
      have h0 : α = 0 := by dsimp [α]; rw [show j₀.castSucc = 0 from Fin.ext hj0, extNode_zero]
      linarith
    let j₁ : Fin n := ⟨j₀.1 - 1, by omega⟩
    have hj₁_eq : x j₁ = α := by
      dsimp [α]; rw [show j₀.castSucc = j₁.castSucc.succ from Fin.ext (by simp [j₁]; omega),
        extNode_succ_castSucc]
    let S : Finset (Fin n) := Finset.univ.filter fun k ↦ x k = α
    have hS_ne : S.Nonempty := ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁_eq⟩⟩
    let p : Fin n := S.min' hS_ne
    have hp_mem : x p = α := (Finset.mem_filter.mp (S.min'_mem hS_ne)).2
    let L : ℝ := if h : 0 < p.1 then x ⟨p.1 - 1, by omega⟩ else 0
    refine ⟨p, L, hp_mem, ?_, ?_, ?_, fun k hk ↦ hp_mem ▸ hxmono hk,
      S.min'_le j₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁_eq⟩)⟩
    · dsimp only [L]; split_ifs; exacts [(hx01 _).1, le_rfl]
    · dsimp only [L]; split_ifs with hp0
      · refine lt_of_le_of_ne (hp_mem ▸ hxmono (Fin.mk_le_mk.mpr (Nat.sub_le p.1 1))) fun heq ↦ ?_
        have hp_le := S.min'_le ⟨p.1 - 1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
        change p.1 ≤ p.1 - 1 at hp_le; omega
      · exact hα_pos
    · intro k hk; dsimp only [L]; split_ifs with hp0
      exacts [hxmono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hk)), by omega]
  by_cases hα0_eq : α = 0
  · obtain ⟨q, R, hq_eq, hβR, hR1, hgt_R, hle_β, _⟩ :=
      hright_data (hnot_full.resolve_left (by linarith))
    let ε₀ : ℝ := min ((R - β) / 2) (((M / (2 * Mw)) ^ (1 / ν q)) / 2)
    have hε₀_pos : 0 < ε₀ := lt_min (by linarith) (by positivity)
    have hε₀_R : β + ε₀ < R := by linarith [show ε₀ ≤ (R - β) / 2 from min_le_left _ _]
    have hε₀_M : Mw * ε₀ ^ ν q < M := mul_rpow_lt_of_bound hMw_pos hM_pos (hν q) hε₀_pos.le
      ((min_le_right _ _).trans_lt (half_lt_self (by positivity)))
    let x' : Fin n → ℝ := Function.update x q (β + ε₀)
    have hx'_mem : x' ∈ closedSimplex n := mem_closedSimplex_iff.mpr ⟨fun k ↦ by
      by_cases hkq : k = q
      · subst hkq; dsimp only [x']; rw [Function.update_self]; exact ⟨by linarith, by linarith⟩
      · dsimp only [x']; rw [Function.update_of_ne hkq]; exact hx01 k,
      fun k₁ k₂ hk ↦ by
        rcases eq_or_ne k₁ q with h1 | h1 <;> rcases eq_or_ne k₂ q with h2 | h2
        · rw [h1, h2]
        · dsimp only [x']; rw [h1, Function.update_self, Function.update_of_ne h2]
          exact hε₀_R.le.trans (hgt_R k₂ (lt_of_le_of_ne (h1 ▸ hk) (Ne.symm h2)))
        · dsimp only [x']; rw [h2, Function.update_of_ne h1, Function.update_self]
          exact (hle_β k₁ (h2 ▸ hk)).trans (by linarith)
        · dsimp only [x']; rw [Function.update_of_ne h1, Function.update_of_ne h2]; exact hxmono hk⟩
    refine hfinish hx'_mem fun u hu ↦ ?_
    rcases lt_or_ge u β with hu_lt | hu_ge
    · exact mul_genPolyProd_lt_of_zero hν hM_pos (hzero_on u ⟨by linarith [hu.1], hu_lt.le⟩)
        fun i hi ↦ Function.update_of_ne (fun heq ↦ hu_lt.ne (by rw [hi, heq, hq_eq])) _ _
    · by_cases hu_close : u ≤ β + ε₀
      · have habs_le : |u - x' q| ≤ ε₀ := by
          rw [show x' q = β + ε₀ from Function.update_self q _ x]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        exact (hprod_le_single hx'_mem u hu q).trans_lt ((mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) habs_le (hν q).le) hMw_pos.le).trans_lt hε₀_M)
      · have hu_far : β + ε₀ < u := lt_of_not_ge hu_close
        exact mul_genPolyProd_lt_of_update hν hw_nonneg hw_usc hu hM_pos rfl q (β + ε₀) (by
          rw [hq_eq, abs_of_pos (by linarith), abs_of_pos (by linarith)]
          exact Real.rpow_lt_rpow (by linarith) (by linarith) (hν q))
  have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα0_eq)
  by_cases hβ1_eq : β = 1
  · obtain ⟨p, L, hp_eq, h0L, hLα, hlt_L, hge_α, _⟩ := hleft_data hα_pos
    let ε₀ : ℝ := min ((α - L) / 2) (((M / (2 * Mw)) ^ (1 / ν p)) / 2)
    have hε₀_pos : 0 < ε₀ := lt_min (by linarith) (by positivity)
    have hε₀_L : L < α - ε₀ := by linarith [show ε₀ ≤ (α - L) / 2 from min_le_left _ _]
    have hε₀_M : Mw * ε₀ ^ ν p < M := mul_rpow_lt_of_bound hMw_pos hM_pos (hν p) hε₀_pos.le
      ((min_le_right _ _).trans_lt (half_lt_self (by positivity)))
    let x' : Fin n → ℝ := Function.update x p (α - ε₀)
    have hx'_mem : x' ∈ closedSimplex n := mem_closedSimplex_iff.mpr ⟨fun k ↦ by
      by_cases hkp : k = p
      · subst hkp; dsimp only [x']; rw [Function.update_self]; exact ⟨by linarith, by linarith⟩
      · dsimp only [x']; rw [Function.update_of_ne hkp]; exact hx01 k,
      fun k₁ k₂ hk ↦ by
        rcases eq_or_ne k₁ p with h1 | h1 <;> rcases eq_or_ne k₂ p with h2 | h2
        · rw [h1, h2]
        · dsimp only [x']; rw [h1, Function.update_self, Function.update_of_ne h2]
          exact le_trans (by linarith : α - ε₀ ≤ α) (hge_α k₂ (h1 ▸ hk))
        · dsimp only [x']; rw [h2, Function.update_of_ne h1, Function.update_self]
          exact (hlt_L k₁ (lt_of_le_of_ne (h2 ▸ hk) h1)).trans hε₀_L.le
        · dsimp only [x']; rw [Function.update_of_ne h1, Function.update_of_ne h2]; exact hxmono hk⟩
    refine hfinish hx'_mem fun u hu ↦ ?_
    rcases lt_or_ge α u with hu_gt | hu_le
    · exact mul_genPolyProd_lt_of_zero hν hM_pos (hzero_on u ⟨hu_gt.le, by linarith [hu.2]⟩)
        fun i hi ↦ Function.update_of_ne (fun heq ↦ hu_gt.ne' (by rw [hi, heq, hp_eq])) _ _
    · by_cases hu_close : α - ε₀ ≤ u
      · have habs_le : |u - x' p| ≤ ε₀ := by
          rw [show x' p = α - ε₀ from Function.update_self p _ x]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        exact (hprod_le_single hx'_mem u hu p).trans_lt ((mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) habs_le (hν p).le) hMw_pos.le).trans_lt hε₀_M)
      · have hu_far : u < α - ε₀ := lt_of_not_ge hu_close
        exact mul_genPolyProd_lt_of_update hν hw_nonneg hw_usc hu hM_pos rfl p (α - ε₀) (by
          rw [hp_eq, abs_of_neg (by linarith), abs_of_neg (by linarith)]
          exact Real.rpow_lt_rpow (by linarith) (by linarith) (hν p))
  have hβ_lt : β < 1 := lt_of_le_of_ne hβ1 hβ1_eq
  obtain ⟨p, L, hp_eq, h0L, hLα, hlt_L, hge_α, hpj⟩ := hleft_data hα_pos
  obtain ⟨q, R, hq_eq, hβR, hR1, hgt_R, hle_β, hjq⟩ := hright_data hβ_lt
  have hpq : p < q := Fin.mk_lt_mk.mpr (by
    have hj_pos : 0 < j₀.1 := by
      by_contra hc; have hj0 : j₀.1 = 0 := by omega
      have h0 : α = 0 := by dsimp [α]; rw [show j₀.castSucc = 0 from Fin.ext hj0, extNode_zero]
      linarith
    omega)
  have hpq_ne : p ≠ q := hpq.ne
  let ε₁ := ν p * ((α - L) / 2); let ε₂ := ν q * ((R - β) / 2)
  let ε₃ := ν p * (((M / (2 * Mw)) ^ (1 / ν p)) / 4)
  let ε₄ := ν q * (((M / (2 * Mw)) ^ (1 / ν q)) / 4)
  let ε : ℝ := min (min ε₁ ε₂) (min ε₃ ε₄)
  have hε_pos : 0 < ε := lt_min
    (lt_min (mul_pos (hν p) (by linarith)) (mul_pos (hν q) (by linarith)))
    (lt_min (mul_pos (hν p) (by positivity)) (mul_pos (hν q) (by positivity)))
  let δp : ℝ := ε / ν p; let δq : ℝ := ε / ν q
  have hδp_pos : 0 < δp := div_pos hε_pos (hν p); have hδq_pos : 0 < δq := div_pos hε_pos (hν q)
  have hL_lt : L < α - δp := by
    have h2 : δp ≤ (α - L) / 2 := (div_le_iff₀ (hν p)).mpr
      (((min_le_left _ _).trans (min_le_left _ _)).trans_eq (mul_comm _ _))
    linarith
  have hR_gt : β + δq < R := by
    have h2 : δq ≤ (R - β) / 2 := (div_le_iff₀ (hν q)).mpr
      (((min_le_left _ _).trans (min_le_right _ _)).trans_eq (mul_comm _ _))
    linarith
  have hMp : Mw * (3 * δp) ^ ν p < M := mul_rpow_lt_of_bound hMw_pos hM_pos (hν p) (by positivity)
    (by have h2 : δp ≤ ((M / (2 * Mw)) ^ (1 / ν p)) / 4 := (div_le_iff₀ (hν p)).mpr
          (((min_le_right _ _).trans (min_le_left _ _)).trans_eq (mul_comm _ _))
        linarith [show (0 : ℝ) < (M / (2 * Mw)) ^ (1 / ν p) by positivity])
  have hMq : Mw * (3 * δq) ^ ν q < M := mul_rpow_lt_of_bound hMw_pos hM_pos (hν q) (by positivity)
    (by have h2 : δq ≤ ((M / (2 * Mw)) ^ (1 / ν q)) / 4 := (div_le_iff₀ (hν q)).mpr
          (((min_le_right _ _).trans (min_le_right _ _)).trans_eq (mul_comm _ _))
        linarith [show (0 : ℝ) < (M / (2 * Mw)) ^ (1 / ν q) by positivity])
  let x' : Fin n → ℝ := Function.update (Function.update x p (α - δp)) q (β + δq)
  have hx'_p : x' p = α - δp := by simp [x', Function.update_of_ne hpq_ne, Function.update_self]
  have hx'_q : x' q = β + δq := by simp [x', Function.update_self]
  have hx'_other : ∀ k, k ≠ p → k ≠ q → x' k = x k :=
    fun k hkp hkq ↦ by simp [x', Function.update_of_ne hkq, Function.update_of_ne hkp]
  have hx'_mem : x' ∈ closedSimplex n := mem_closedSimplex_iff.mpr ⟨fun k ↦ by
    by_cases hkq : k = q
    · rw [hkq, hx'_q]; exact ⟨by linarith, by linarith⟩
    · by_cases hkp : k = p
      · rw [hkp, hx'_p]; exact ⟨by linarith, by linarith⟩
      · rw [hx'_other k hkp hkq]; exact hx01 k,
    fun k₁ k₂ hk ↦ by
      rcases eq_or_ne k₁ p with h1p | h1p
      · rcases eq_or_ne k₂ p with h2p | h2p; · rw [h1p, h2p]
        · rcases eq_or_ne k₂ q with h2q | h2q
          · rw [h1p, hx'_p, h2q, hx'_q]; linarith
          · rw [h1p, hx'_p, hx'_other k₂ h2p h2q]
            exact le_trans (by linarith : α - δp ≤ α) (hge_α k₂ (h1p ▸ hk))
      · rcases eq_or_ne k₁ q with h1q | h1q
        · rcases eq_or_ne k₂ q with h2q | h2q; · rw [h1q, h2q]
          · have h2p : k₂ ≠ p := fun h ↦ hpq.not_ge (by rw [← h1q, ← h]; exact hk)
            rw [h1q, hx'_q, hx'_other k₂ h2p h2q]
            exact hR_gt.le.trans (hgt_R k₂ (lt_of_le_of_ne (h1q ▸ hk) (Ne.symm h2q)))
        · rcases eq_or_ne k₂ q with h2q | h2q
          · rw [hx'_other k₁ h1p h1q, h2q, hx'_q]; exact (hle_β k₁ (h2q ▸ hk)).trans (by linarith)
          · rcases eq_or_ne k₂ p with h2p | h2p
            · rw [hx'_other k₁ h1p h1q, h2p, hx'_p]
              exact (hlt_L k₁ (lt_of_le_of_ne (h2p ▸ hk) h1p)).trans hL_lt.le
            · rw [hx'_other k₁ h1p h1q, hx'_other k₂ h2p h2q]; exact hxmono hk⟩
  refine hfinish hx'_mem fun u hu ↦ ?_
  by_cases hnear_p : |u - α| ≤ 2 * δp
  · have habs_le : |u - x' p| ≤ 3 * δp := by
      rw [hx'_p]; have := abs_le.mp hnear_p; exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact (hprod_le_single hx'_mem u hu p).trans_lt
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) habs_le (hν p).le)
        hMw_pos.le).trans_lt hMp)
  · by_cases hnear_q : |u - β| ≤ 2 * δq
    · have habs_le : |u - x' q| ≤ 3 * δq := by
        rw [hx'_q]; have := abs_le.mp hnear_q; exact abs_le.mpr ⟨by linarith, by linarith⟩
      exact (hprod_le_single hx'_mem u hu q).trans_lt
        ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) habs_le (hν q).le)
          hMw_pos.le).trans_lt hMq)
    · have hp_far := lt_of_not_ge hnear_p; have hq_far := lt_of_not_ge hnear_q
      by_cases hmid : α < u ∧ u < β
      · exact mul_genPolyProd_lt_of_zero hν hM_pos (hzero_on u ⟨hmid.1.le, hmid.2.le⟩)
          fun i hi ↦ hx'_other i (fun heq ↦ hmid.1.ne' (by rw [hi, heq, hp_eq]))
            (fun heq ↦ hmid.2.ne (by rw [hi, heq, hq_eq]))
      · have hratio_lt : |u - x' p| ^ ν p * |u - x' q| ^ ν q <
            |u - x p| ^ ν p * |u - x q| ^ ν q := by
          rcases lt_or_ge u α with hlt | hge
          · have hleft : u < α - 2 * δp := by
              rw [abs_of_neg (sub_neg.mpr hlt)] at hp_far; linarith
            rw [hx'_p, hx'_q, hp_eq, hq_eq, abs_of_neg (by linarith), abs_of_neg (by linarith),
              abs_of_neg (by linarith), abs_of_neg (by linarith)]
            simpa only [show -(u - (α - δp)) = (α - u) - ε / ν p by ring,
              show -(u - (β + δq)) = (β - u) + ε / ν q by ring,
              show -(u - α) = α - u by ring, show -(u - β) = β - u by ring] using
              rpow_pair_lt_of_dist (hν p) (hν q) hε_pos (by change δp < α - u; linarith)
                (by linarith)
          · have hright : β + 2 * δq < u := by
              rcases lt_or_ge u β with hltβ | hgeβ
              · exfalso; rcases eq_or_lt_of_le hge with rfl | hgtα
                exacts [by rw [sub_self, abs_zero] at hp_far; linarith, hmid ⟨hgtα, hltβ⟩]
              · rcases eq_or_lt_of_le hgeβ with rfl | hgtβ
                exacts [by rw [sub_self, abs_zero] at hq_far; linarith,
                  by rw [abs_of_pos (sub_pos.mpr hgtβ)] at hq_far; linarith]
            rw [hx'_p, hx'_q, hp_eq, hq_eq, abs_of_pos (by linarith), abs_of_pos (by linarith),
              abs_of_pos (by linarith), abs_of_pos (by linarith),
              mul_comm ((u - (α - δp)) ^ ν p), mul_comm ((u - α) ^ ν p)]
            simpa only [show u - (β + δq) = (u - β) - ε / ν q by ring,
              show u - (α - δp) = (u - α) + ε / ν p by ring] using
              rpow_pair_lt_of_dist (hν q) (hν p) hε_pos (by change δq < u - β; linarith)
                (by linarith)
        let S₂ : Finset (Fin n) := (Finset.univ.erase p).erase q
        have hqS₂ : q ∉ S₂ := Finset.notMem_erase q _
        have hpS₂ : p ∉ S₂ := fun h ↦ Finset.notMem_erase p _ (Finset.mem_of_mem_erase h)
        have huniv_eq : insert q (insert p S₂) = Finset.univ := by
          ext k; by_cases hkq : k = q <;> by_cases hkp : k = p <;> simp [S₂, hkq, hkp]
        have hprod_split : ∀ y : Fin n → ℝ, genPolyProd ν y u =
            (|u - y p| ^ ν p * |u - y q| ^ ν q) * ∏ k ∈ S₂, |u - y k| ^ ν k := fun y ↦ by
          rw [genPolyProd_apply, ← huniv_eq,
            Finset.prod_insert (by simp [hpq_ne.symm, hqS₂]), Finset.prod_insert hpS₂]; ring
        have hrest_eq : (∏ k ∈ S₂, |u - x' k| ^ ν k) = ∏ k ∈ S₂, |u - x k| ^ ν k :=
          Finset.prod_congr rfl fun k hk ↦ by
            rw [hx'_other k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
              (Finset.ne_of_mem_erase hk)]
        refine mul_genPolyProd_lt_of_le_prod hν hw_nonneg hw_usc hu hM_pos rfl ?_ fun hpos ↦ ?_
        · rw [hprod_split x', hprod_split x, hrest_eq]; exact mul_le_mul_of_nonneg_right
            hratio_lt.le (Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        · have hne_x := (genPolyProd_pos_iff hν x u).mp hpos
          rw [hprod_split x', hprod_split x, hrest_eq]
          exact mul_lt_mul_of_pos_right hratio_lt (Finset.prod_pos fun k _ ↦
            Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hne_x k))) _)

end Papers.arxiv_2112_11029
