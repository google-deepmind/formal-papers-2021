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
public import Papers.arxiv_2107_03902.MovingPlanes
public import Papers.arxiv_2107_03902.Symmetry
public import Papers.arxiv_2107_03902.CriticalSymmetry
public import Papers.arxiv_2107_03902.SystemSymmetry
public import Papers.arxiv_2107_03902.Case1Constancy
public import Papers.arxiv_2107_03902.DirectMovingPlanes
public import Papers.arxiv_2107_03902.HarmonicKernel1D
public import Papers.arxiv_2107_03902.Case2ODEReduction
public import Papers.arxiv_2107_03902.ODENonexistence
public import Papers.arxiv_2107_03902.ODESystemNonexistence
public import Papers.arxiv_2107_03902.DimensionLifting
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Horizontal Symmetry, Radiality, and Case-2 Elimination

This module establishes the global symmetry and structural ingredients connecting the local
moving-plane analysis, 1D ODE nonexistence, and dimension lifting in Sections 2–4 of Yating Niu,
*Liouville type theorem of integral equation with anisotropic structure* (`arXiv:2107.03902v2`),
under standard Lean axioms:

- **Part 1 (Zero-vs-Strictly-Positive Dichotomy)**: any nonnegative continuous solution of the
  anisotropic integral equation (1.1) or system (1.2) is either identically zero or strictly
  positive on $\overline{\mathbb{R}^n_+}$.
- **Part 2 (Horizontal Invariance and Householder Reflections)**: invariance of positive solutions
  under horizontal translations (`horizShift`) and horizontal orthogonal transformations, together
  with explicit horizontal Householder reflections `householderToE0`.
- **Part 3 (Radial Symmetry via Dimension Lifting)**: any decaying critical-power positive solution
  (or system) is radially symmetric about some boundary center $x_0 \in \partial \mathbb{R}^n_+$.
- **Part 4 (Case-1 Trigger / Case-2 Elimination)**: for any positive solution (scalar or system),
  some horizontal translation and orthogonal frame has strictly positive moving-plane critical
  parameter $\lambda_1 > 0$, eliminating Case 2 via 1D ODE nonexistence.
-/

public section

namespace Papers.arxiv_2107_03902

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

variable {n m : ℕ}

/-! ### Part 1: Zero-vs-Strictly-Positive Dichotomy -/

private theorem tendsto_add_inv_lastIdx [NeZero n] {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closedUpperHalfSpace n) :
    let seq : ℕ → EuclideanSpace ℝ (Fin n) :=
      fun k ↦ x + (1 / ((k : ℝ) + 1)) • EuclideanSpace.single (lastIdx n) (1 : ℝ)
    (∀ k, seq k ∈ upperHalfSpace n) ∧ (∀ k, ‖seq k - x‖ ≤ 1) ∧
      Tendsto seq atTop (𝓝[closedUpperHalfSpace n] x) := by
  let eₙ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (lastIdx n) (1 : ℝ)
  let seq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ x + (1 / ((k : ℝ) + 1)) • eₙ
  have hup : ∀ k, seq k ∈ upperHalfSpace n := fun k ↦ by
    rw [mem_upperHalfSpace_iff, show seq k (lastIdx n) = x (lastIdx n) + 1 / ((k : ℝ) + 1) by
      simp [seq, eₙ]]
    linarith [mem_closedUpperHalfSpace_iff.mp hx, show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
  have hnear : ∀ k, ‖seq k - x‖ ≤ 1 := fun k ↦ by
    rw [show seq k - x = (1 / ((k : ℝ) + 1)) • eₙ by simp [seq], norm_smul,
      Real.norm_of_nonneg (by positivity), show ‖eₙ‖ = 1 by simp [eₙ], mul_one]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  have ht : Tendsto seq atTop (𝓝[closedUpperHalfSpace n] x) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun k ↦ upperHalfSpace_subset_closedUpperHalfSpace (hup k)⟩
    have h0 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) • eₙ) atTop (𝓝 0) := by
      simpa [zero_smul] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const eₙ
    simpa [seq] using tendsto_const_nhds.add h0
  exact ⟨hup, hnear, ht⟩

private theorem eq_zero_on_closedUpperHalfSpace_of_eq_zero_on_upperHalfSpace [NeZero n]
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : ContinuousOn u (closedUpperHalfSpace n))
    (hu_up : ∀ x ∈ upperHalfSpace n, u x = 0) :
    ∀ x ∈ closedUpperHalfSpace n, u x = 0 := fun x hx ↦ by
  obtain ⟨hup, _, ht⟩ := tendsto_add_inv_lastIdx hx
  exact tendsto_nhds_unique ((hu_cont x hx).tendsto.comp ht)
    (tendsto_const_nhds.congr fun k ↦ (hu_up _ (hup k)).symm)

private theorem stronglyMeasurable_greenKernelK' [NeZero n] (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    StronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦ greenKernelK b x y) := by
  let eₙ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (lastIdx n) (1 : ℝ)
  have hv : Continuous (vertReflect (n := n)) := by
    have heq : (vertReflect (n := n)) = fun y ↦ y - (2 * y (lastIdx n)) • eₙ := by
      funext y; ext i; by_cases hi : i = lastIdx n
      · subst hi; simp [eₙ]; ring
      · simp [vertReflect_apply, hi, eₙ]
    rw [heq]
    exact continuous_id.sub
      ((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (lastIdx n)).continuous).smul
        continuous_const)
  have hF : Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      (‖x - p.1‖ ^ 2 * (1 - p.2) + ‖x - vertReflect p.1‖ ^ 2 * p.2) ^
        (-(((n : ℝ) + b - 2) / 2)) * (p.2 * (1 - p.2)) ^ (b / 2 - 1)) :=
    (((((measurable_const.sub measurable_fst).norm.pow_const 2).mul
        (measurable_const.sub measurable_snd)).add
      (((measurable_const.sub (hv.measurable.comp measurable_fst)).norm.pow_const 2).mul
        measurable_snd)).pow_const _).mul
      ((measurable_snd.mul (measurable_const.sub measurable_snd)).pow_const _)
  simpa only [greenKernelK_def] using
    (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioo (0 : ℝ) 1))).const_mul _

private theorem lintegral_greenKernelK_mul_rpow_eq_top [NeZero n] (hn : 3 ≤ n) {b : ℝ}
    (hb : 1 < b) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ upperHalfSpace n) :
    ∫⁻ y in upperHalfSpace n,
      ENNReal.ofReal (greenKernelK b x y * y (lastIdx n) ^ b) = ⊤ := by
  have hb0 : 0 < b := by linarith
  have hpre : joinLastMeasurableEquiv n ⁻¹' upperHalfSpace n = Set.univ ×ˢ Set.Ioi (0 : ℝ) := by
    ext ⟨y', r⟩; simp [mem_upperHalfSpace_iff, joinLastMeasurableEquiv_apply]
  have hmeas_join : Measurable (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
      joinLast n p.1 p.2) := by
    convert (joinLastMeasurableEquiv n).measurable using 1
    funext p; exact (joinLastMeasurableEquiv_apply n p).symm
  have hF_meas : Measurable (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
      ENNReal.ofReal (greenKernelK b x (joinLast n p.1 p.2) * p.2 ^ b)) :=
    ENNReal.measurable_ofReal.comp
      (((stronglyMeasurable_greenKernelK' b x).measurable.comp hmeas_join).mul
        (measurable_snd.pow_const b))
  have hmp := (measurePreserving_joinLastMeasurableEquiv n).setLIntegral_comp_preimage_emb
    (joinLastMeasurableEquiv n).measurableEmbedding
    (fun y ↦ ENNReal.ofReal (greenKernelK b x y * y (lastIdx n) ^ b)) (upperHalfSpace n)
  have hrewrite :
      (∫⁻ y in upperHalfSpace n, ENNReal.ofReal (greenKernelK b x y * y (lastIdx n) ^ b)) =
      ∫⁻ yₙ in Ioi (0 : ℝ), ∫⁻ y' : EuclideanSpace ℝ (Fin (n - 1)),
        ENNReal.ofReal (greenKernelK b x (joinLast n y' yₙ) * yₙ ^ b) := by
    rw [← hmp, hpre]
    have hcongr :
        (∫⁻ p in Set.univ ×ˢ Set.Ioi (0 : ℝ),
          ENNReal.ofReal (greenKernelK b x (joinLastMeasurableEquiv n p) *
            (joinLastMeasurableEquiv n p) (lastIdx n) ^ b)) =
        ∫⁻ p in Set.univ ×ˢ Set.Ioi (0 : ℝ),
          ENNReal.ofReal (greenKernelK b x (joinLast n p.1 p.2) * p.2 ^ b) :=
      setLIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ioi) fun ⟨y', r⟩ _ ↦ by
        simp [joinLastMeasurableEquiv_apply]
    rw [hcongr, Measure.volume_eq_prod, setLIntegral_prod _ hF_meas.aemeasurable,
      Measure.restrict_univ]
    exact lintegral_lintegral_swap (μ := volume) (ν := volume.restrict (Ioi (0 : ℝ)))
      hF_meas.aemeasurable
  rw [hrewrite]
  let c₀ : ℝ := max (x (lastIdx n)) 1
  have hsub : Ioi c₀ ⊆ Ioi (0 : ℝ) := fun t ht ↦
    lt_trans (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) ht
  have hge :
      (∫⁻ _yₙ in Ioi c₀, ENNReal.ofReal ((b - 1)⁻¹)) ≤
      ∫⁻ yₙ in Ioi (0 : ℝ), ∫⁻ y' : EuclideanSpace ℝ (Fin (n - 1)),
        ENNReal.ofReal (greenKernelK b x (joinLast n y' yₙ) * yₙ ^ b) := by
    refine (setLIntegral_mono' measurableSet_Ioi fun yₙ hyₙ ↦ ?_).trans (lintegral_mono_set hsub)
    have hyₙ_pos : 0 < yₙ := hsub hyₙ
    have hyₙ_gt1 : 1 < yₙ := lt_of_le_of_lt (le_max_right _ _) hyₙ
    have hyₙ_gtx : x (lastIdx n) ≤ yₙ := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hyₙ)
    have hpull :
        (∫⁻ y' : EuclideanSpace ℝ (Fin (n - 1)),
          ENNReal.ofReal (greenKernelK b x (joinLast n y' yₙ) * yₙ ^ b)) =
        (∫⁻ y' : EuclideanSpace ℝ (Fin (n - 1)),
          ENNReal.ofReal (greenKernelK b x (joinLast n y' yₙ))) * ENNReal.ofReal (yₙ ^ b) := by
      rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun y' ↦ ENNReal.ofReal_mul (greenKernelK_nonneg hn hb0 _ _)
    rw [hpull, lintegral_greenKernelK_horizontal hn hb hx hyₙ_pos, max_eq_right hyₙ_gtx,
      ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.rpow_add hyₙ_pos,
      show 1 - b + b = 1 by ring, Real.rpow_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [inv_pos.mpr (sub_pos.mpr hb)])
  rw [setLIntegral_const, Real.volume_Ioi,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr (sub_pos.mpr hb))).ne'] at hge
  exact top_unique hge

private theorem nonlinearity_zero_at_zero_of_integral_eq [NeZero n] (hn : 3 ≤ n) {b : ℝ}
    (hb : 1 < b) {h : ℝ → ℝ} (hh_mono : MonotoneOn h (Ici 0)) (hh_nn : ∀ t ≥ 0, 0 ≤ h t)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw_nn : ∀ y ∈ closedUpperHalfSpace n, 0 ≤ w y)
    (hint : ∀ x ∈ upperHalfSpace n,
      IntegrableOn (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * h (w y))
        (upperHalfSpace n) volume) :
    h 0 = 0 := by
  have hb0 : 0 < b := by linarith
  by_contra hne
  have hpos : 0 < h 0 := lt_of_le_of_ne (hh_nn 0 le_rfl) (Ne.symm hne)
  let x : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (lastIdx n) (1 : ℝ)
  have hx : x ∈ upperHalfSpace n := by rw [mem_upperHalfSpace_iff]; simp [x]
  have hlt_top :
      ∫⁻ y in upperHalfSpace n,
        ENNReal.ofReal (greenKernelK b x y * y (lastIdx n) ^ b * h (w y)) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint x hx)
      (ae_restrict_of_forall_mem measurableSet_upperHalfSpace fun y hy ↦
        mul_nonneg (mul_nonneg (greenKernelK_nonneg hn hb0 _ _)
          (Real.rpow_nonneg (mem_upperHalfSpace_iff.mp hy).le _))
          (hh_nn _ (hw_nn y (upperHalfSpace_subset_closedUpperHalfSpace hy))))]
    exact ENNReal.ofReal_lt_top
  have hge_top :
      ⊤ ≤ ∫⁻ y in upperHalfSpace n,
        ENNReal.ofReal (greenKernelK b x y * y (lastIdx n) ^ b * h (w y)) := by
    have hmul_top : ENNReal.ofReal (h 0) *
        ∫⁻ y in upperHalfSpace n, ENNReal.ofReal (greenKernelK b x y * y (lastIdx n) ^ b) = ⊤ := by
      rw [lintegral_greenKernelK_mul_rpow_eq_top hn hb hx,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne']
    rw [← hmul_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_upperHalfSpace fun y hy ↦ ?_
    have hKyn_nn : 0 ≤ greenKernelK b x y * y (lastIdx n) ^ b :=
      mul_nonneg (greenKernelK_nonneg hn hb0 _ _)
        (Real.rpow_nonneg (mem_upperHalfSpace_iff.mp hy).le _)
    have hle := hh_mono le_rfl (hw_nn y (upperHalfSpace_subset_closedUpperHalfSpace hy))
      (hw_nn y (upperHalfSpace_subset_closedUpperHalfSpace hy))
    rw [← ENNReal.ofReal_mul hpos.le]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  exact not_lt_of_ge hge_top hlt_top

private theorem greenKernelK_uniform_lower_bound [NeZero n] (hn : 3 ≤ n) {b R : ℝ}
    (hb : 0 < b) (hR : 0 < R) :
    ∃ c₀ > 0, ∀ {x y : EuclideanSpace ℝ (Fin n)},
      x ∈ closedUpperHalfSpace n → y ∈ closedUpperHalfSpace n →
      x ≠ y → ‖x - y‖ ≤ R → ‖x - vertReflect y‖ ≤ R →
      c₀ ≤ greenKernelK b x y := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  set p : ℝ := ((n : ℝ) + b - 2) / 2
  have hp_pos : 0 < p := by simp only [p]; linarith
  have hbeta_int : IntegrableOn (fun τ : ℝ ↦ (τ * (1 - τ)) ^ (b / 2 - 1)) (Ioo 0 1) volume :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by linarith, by linarith⟩).congr_fun
      (fun τ hτ ↦ (Real.mul_rpow hτ.1.le (sub_nonneg.mpr hτ.2.le)).symm) measurableSet_Ioo
  have hbeta_pos : 0 < ∫ τ in Ioo (0 : ℝ) 1, (τ * (1 - τ)) ^ (b / 2 - 1) := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦
        Real.rpow_nonneg (mul_nonneg hτ.1.le (sub_nonneg.mpr hτ.2.le)) _) hbeta_int).mpr ?_
    rw [inter_eq_right.mpr fun τ (hτ : τ ∈ Ioo (0 : ℝ) 1) ↦
      (Real.rpow_pos_of_pos (mul_pos hτ.1 (sub_pos.mpr hτ.2)) _).ne']; simp
  have hD_pos : 0 < greenConstD n b := greenConstD_pos hn hb
  let c₀ : ℝ :=
    greenConstD n b * ((R ^ 2) ^ (-p) * ∫ τ in Ioo (0 : ℝ) 1, (τ * (1 - τ)) ^ (b / 2 - 1))
  refine ⟨c₀, mul_pos hD_pos (mul_pos (Real.rpow_pos_of_pos (sq_pos_of_pos hR) _) hbeta_pos),
    fun {x y} hx hy hxy hxyR hxyrefR ↦ ?_⟩
  rw [greenKernelK_def]
  have hxy_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)
  have hlow : ∀ τ ∈ Ioo (0 : ℝ) 1,
      ‖x - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 * (1 - τ) + ‖x - vertReflect y‖ ^ 2 * τ := fun τ hτ ↦ by
    have hsq : ‖x - y‖ ^ 2 ≤ ‖x - vertReflect y‖ ^ 2 := by
      have := norm_sub_le_norm_sub_vertReflect hx hy
      nlinarith [norm_nonneg (x - y), norm_nonneg (x - vertReflect y)]
    nlinarith [hτ.1.le, sub_nonneg.mpr hτ.2.le]
  have hhigh : ∀ τ ∈ Ioo (0 : ℝ) 1,
      ‖x - y‖ ^ 2 * (1 - τ) + ‖x - vertReflect y‖ ^ 2 * τ ≤ R ^ 2 := fun τ hτ ↦ by
    have h1 : ‖x - y‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (x - y)]
    have h2 : ‖x - vertReflect y‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (x - vertReflect y)]
    nlinarith [hτ.1.le, sub_nonneg.mpr hτ.2.le]
  have hint : IntegrableOn
      (fun τ : ℝ ↦ (‖x - y‖ ^ 2 * (1 - τ) + ‖x - vertReflect y‖ ^ 2 * τ) ^ (-p) *
        (τ * (1 - τ)) ^ (b / 2 - 1)) (Ioo 0 1) volume := by
    refine (hbeta_int.const_mul ((‖x - y‖ ^ 2) ^ (-p))).mono'
      (ContinuousOn.aestronglyMeasurable (fun τ hτ ↦ ?_) measurableSet_Ioo) ?_
    · have hpos := lt_of_lt_of_le hxy_pos (hlow τ hτ)
      exact (((((continuousAt_const.sub continuousAt_id).const_mul _).add
          (continuousAt_id.const_mul _)).rpow_const (Or.inl hpos.ne')).mul
        ((continuousAt_id.mul (continuousAt_const.sub continuousAt_id)).rpow_const
          (Or.inl (mul_pos hτ.1 (sub_pos.mpr hτ.2)).ne'))).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hpos := lt_of_lt_of_le hxy_pos (hlow τ hτ)
      have hτ_nn : 0 ≤ (τ * (1 - τ)) ^ (b / 2 - 1) :=
        Real.rpow_nonneg (mul_nonneg hτ.1.le (sub_nonneg.mpr hτ.2.le)) _
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hpos.le _) hτ_nn)]
      refine mul_le_mul_of_nonneg_right ?_ hτ_nn
      rw [Real.rpow_neg hpos.le, Real.rpow_neg hxy_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hxy_pos _)
        (Real.rpow_le_rpow hxy_pos.le (hlow τ hτ) hp_pos.le)
  refine mul_le_mul_of_nonneg_left ?_ hD_pos.le
  rw [← MeasureTheory.integral_const_mul]
  refine setIntegral_mono_on (hbeta_int.const_mul _) hint measurableSet_Ioo fun τ hτ ↦ ?_
  have hpos := lt_of_lt_of_le hxy_pos (hlow τ hτ)
  refine mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg (mul_nonneg hτ.1.le (sub_nonneg.mpr hτ.2.le)) _)
  rw [Real.rpow_neg (sq_nonneg R), Real.rpow_neg hpos.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hpos _) (Real.rpow_le_rpow hpos.le (hhigh τ hτ) hp_pos.le)

private theorem pos_on_closedUpperHalfSpace_of_exists_pos_source [NeZero n] (hn : 3 ≤ n)
    {b : ℝ} (hb : 0 < b) {h : ℝ → ℝ} (hh_mono : MonotoneOn h (Ici 0))
    (hh_nn : ∀ t ≥ 0, 0 ≤ h t) (hh_pos : ∀ t > 0, 0 < h t)
    {u w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (closedUpperHalfSpace n))
    (hw_cont : ContinuousOn w (closedUpperHalfSpace n))
    (hw_nn : ∀ x ∈ closedUpperHalfSpace n, 0 ≤ w x)
    (hu_eq : ∀ x ∈ upperHalfSpace n,
      IntegrableOn (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * h (w y))
        (upperHalfSpace n) volume ∧
      u x = ∫ y in upperHalfSpace n, greenKernelK b x y * y (lastIdx n) ^ b * h (w y))
    (hw_exists : ∃ x₁ ∈ closedUpperHalfSpace n, 0 < w x₁) :
    ∀ x₀ ∈ closedUpperHalfSpace n, 0 < u x₀ := by
  obtain ⟨x₁, hx₁_cl, hx₁_pos⟩ := hw_exists
  obtain ⟨hseq_up, _, hseq_t⟩ := tendsto_add_inv_lastIdx hx₁_cl
  obtain ⟨k₀, hk₀⟩ := (((hw_cont x₁ hx₁_cl).tendsto.comp hseq_t).eventually
    (Ioi_mem_nhds hx₁_pos)).exists
  set x₂ := x₁ + (1 / ((k₀ : ℝ) + 1)) • EuclideanSpace.single (lastIdx n) (1 : ℝ)
  have hx₂_up : x₂ ∈ upperHalfSpace n := hseq_up k₀
  have hw_at : ContinuousAt w x₂ := hw_cont.continuousAt
    (Filter.mem_of_superset (isOpen_upperHalfSpace.mem_nhds hx₂_up)
      upperHalfSpace_subset_closedUpperHalfSpace)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp hw_at (w x₂ / 2) (half_pos hk₀)
  let r : ℝ := min r₁ (x₂ (lastIdx n) / 2)
  have hr_pos : 0 < r := lt_min hr₁_pos (half_pos (mem_upperHalfSpace_iff.mp hx₂_up))
  have hball_yn : ∀ y ∈ Metric.ball x₂ r, x₂ (lastIdx n) / 2 ≤ y (lastIdx n) := fun y hy ↦ by
    have hdist : ‖y - x₂‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hy
    have hcoord : |y (lastIdx n) - x₂ (lastIdx n)| ≤ ‖y - x₂‖ := by
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - x₂) (lastIdx n)
    linarith [(abs_le.mp hcoord).1, min_le_right r₁ (x₂ (lastIdx n) / 2)]
  have hball_sub : Metric.ball x₂ r ⊆ upperHalfSpace n := fun y hy ↦ by
    rw [mem_upperHalfSpace_iff]
    linarith [hball_yn y hy, half_pos (mem_upperHalfSpace_iff.mp hx₂_up)]
  have hball_w : ∀ y ∈ Metric.ball x₂ r, w x₂ / 2 ≤ w y := fun y hy ↦ by
    have h := hr₁ (lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_left _ _))
    rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).1]
  intro x₀ hx₀_cl
  let R : ℝ := max 1 (max (1 + ‖x₀ - x₂‖ + r) ((‖x₀‖ + 1) + (‖x₂‖ + r)))
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := greenKernelK_uniform_lower_bound hn hb (R := R)
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  let δ : ℝ := w x₂ / 2
  have hyn_lb_pos : 0 < (x₂ (lastIdx n) / 2) ^ b :=
    Real.rpow_pos_of_pos (half_pos (mem_upperHalfSpace_iff.mp hx₂_up)) b
  let c_pt : ℝ := c₀ * (x₂ (lastIdx n) / 2) ^ b * h δ
  have hc_pt_pos : 0 < c_pt := mul_pos (mul_pos hc₀_pos hyn_lb_pos) (hh_pos δ (half_pos hk₀))
  let c₁ : ℝ := (volume (Metric.ball x₂ r)).toReal * c_pt
  have hc₁_pos : 0 < c₁ := mul_pos
    (ENNReal.toReal_pos (Metric.measure_ball_pos volume x₂ hr_pos).ne' measure_ball_lt_top.ne)
    hc_pt_pos
  have hu_lb : ∀ x ∈ upperHalfSpace n, ‖x - x₀‖ ≤ 1 → c₁ ≤ u x := fun x hx_up hx_near ↦ by
    obtain ⟨hint, heq⟩ := hu_eq x hx_up
    have hmono1 :
        (∫ y in Metric.ball x₂ r, greenKernelK b x y * y (lastIdx n) ^ b * h (w y)) ≤ u x := by
      rw [heq]
      refine setIntegral_mono_set hint ?_ (Eventually.of_forall hball_sub)
      filter_upwards [ae_restrict_mem measurableSet_upperHalfSpace] with y hy
      exact mul_nonneg (mul_nonneg (greenKernelK_nonneg hn hb _ _)
        (Real.rpow_nonneg (mem_upperHalfSpace_iff.mp hy).le _))
        (hh_nn _ (hw_nn y (upperHalfSpace_subset_closedUpperHalfSpace hy)))
    have hmono2 : (∫ _y in Metric.ball x₂ r, c_pt) ≤
        ∫ y in Metric.ball x₂ r, greenKernelK b x y * y (lastIdx n) ^ b * h (w y) := by
      refine integral_mono_ae (integrableOn_const measure_ball_lt_top.ne)
        (hint.mono_set hball_sub) ?_
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x)),
        ae_restrict_mem measurableSet_ball] with y hyx hy_b
      have hdist_yx₂ : ‖y - x₂‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hy_b
      have hxyR : ‖x - y‖ ≤ R := by
        have h1 : ‖x - y‖ ≤ ‖x - x₀‖ + ‖x₀ - x₂‖ + ‖x₂ - y‖ := by
          have := norm_add_le (x - x₀) (x₀ - x₂)
          have := norm_add_le ((x - x₀) + (x₀ - x₂)) (x₂ - y)
          rw [show (x - x₀) + (x₀ - x₂) + (x₂ - y) = x - y by abel] at this; linarith
        rw [norm_sub_rev x₂ y] at h1
        have hR1 : 1 + ‖x₀ - x₂‖ + r ≤ R :=
          (le_max_left _ ((‖x₀‖ + 1) + (‖x₂‖ + r))).trans (le_max_right 1 _)
        linarith
      have hxyrefR : ‖x - vertReflect y‖ ≤ R := by
        have hx_n : ‖x‖ ≤ ‖x₀‖ + 1 := by
          have := norm_add_le x₀ (x - x₀); rw [add_sub_cancel] at this; linarith
        have hy_n : ‖y‖ ≤ ‖x₂‖ + r := by
          have := norm_add_le x₂ (y - x₂); rw [add_sub_cancel] at this; linarith
        have htri : ‖x - vertReflect y‖ ≤ ‖x‖ + ‖y‖ := by
          have := norm_sub_le x (vertReflect y); rwa [norm_vertReflect] at this
        have hR2 : (‖x₀‖ + 1) + (‖x₂‖ + r) ≤ R :=
          (le_max_right (1 + ‖x₀ - x₂‖ + r) _).trans (le_max_right 1 _)
        linarith
      have hK_lb := hc₀ (upperHalfSpace_subset_closedUpperHalfSpace hx_up)
        (upperHalfSpace_subset_closedUpperHalfSpace (hball_sub hy_b))
        (Ne.symm (Set.mem_singleton_iff.not.mp hyx)) hxyR hxyrefR
      have hyn_lb : (x₂ (lastIdx n) / 2) ^ b ≤ y (lastIdx n) ^ b :=
        Real.rpow_le_rpow (half_pos (mem_upperHalfSpace_iff.mp hx₂_up)).le (hball_yn y hy_b) hb.le
      have hh_lb : h δ ≤ h (w y) := hh_mono (half_pos hk₀).le
        (hw_nn y (upperHalfSpace_subset_closedUpperHalfSpace (hball_sub hy_b))) (hball_w y hy_b)
      exact mul_le_mul (mul_le_mul hK_lb hyn_lb hyn_lb_pos.le (hc₀_pos.le.trans hK_lb))
        hh_lb (hh_pos δ (half_pos hk₀)).le
        (mul_nonneg (hc₀_pos.le.trans hK_lb) (hyn_lb_pos.le.trans hyn_lb))
    rw [setIntegral_const, smul_eq_mul] at hmono2
    exact hmono2.trans hmono1
  obtain ⟨hxseq_up, hxseq_near, hxseq_t⟩ := tendsto_add_inv_lastIdx hx₀_cl
  exact lt_of_lt_of_le hc₁_pos (ge_of_tendsto' ((hu_cont x₀ hx₀_cl).tendsto.comp hxseq_t)
    fun k ↦ hu_lb _ (hxseq_up k) (hxseq_near k))

private theorem forall_pos_of_exists_pos_sol [NeZero n] (hn : 3 ≤ n) {b : ℝ} (hb : 0 < b)
    {h : ℝ → ℝ} (hh : IsAdmissibleNonlinearity n b h) {u w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (closedUpperHalfSpace n))
    (hw_nn : ∀ y ∈ closedUpperHalfSpace n, 0 ≤ w y)
    (hu_eq : ∀ x ∈ upperHalfSpace n,
      u x = ∫ y in upperHalfSpace n, greenKernelK b x y * y (lastIdx n) ^ b * h (w y))
    (hu_ex : ∃ x₁ ∈ closedUpperHalfSpace n, 0 < u x₁) :
    ∀ t > 0, 0 < h t := by
  rcases eq_zero_or_forall_pos_of_isAdmissibleNonlinearity hn hb hh with hh_zero | hh_pos
  · exfalso
    obtain ⟨x₁, hx₁_cl, hx₁_pos⟩ := hu_ex
    have hu_up0 : ∀ x ∈ upperHalfSpace n, u x = 0 := fun x hx ↦ by
      rw [hu_eq x hx]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      rw [hh_zero (w y) (hw_nn y (upperHalfSpace_subset_closedUpperHalfSpace hy)), mul_zero]
    exact hx₁_pos.ne' (eq_zero_on_closedUpperHalfSpace_of_eq_zero_on_upperHalfSpace hu_cont
      hu_up0 x₁ hx₁_cl)
  · exact hh_pos

/-- **Zero-vs-Strictly-Positive Dichotomy (Scalar Equation)**:
Any nonnegative continuous solution $u$ of the anisotropic integral equation (1.1) with an
admissible nonlinearity $f$ ($n \ge 3$, $b > 1$) is either identically zero or strictly positive
throughout $\overline{\mathbb{R}^n_+}$. -/
theorem isIntegralEquationSolution_zero_or_pos [NeZero n] (hn : 3 ≤ n) {b : ℝ} (hb : 1 < b)
    {f : ℝ → ℝ} (hf : IsAdmissibleNonlinearity n b f)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsIntegralEquationSolution b f u) :
    (∀ x ∈ closedUpperHalfSpace n, u x = 0) ∨ IsPositiveIntegralSolution b f u := by
  have hb0 : 0 < b := by linarith
  by_cases h0 : ∀ x ∈ closedUpperHalfSpace n, u x = 0
  · exact Or.inl h0
  · right
    rw [isPositiveIntegralSolution_def]
    refine ⟨hu, ?_⟩
    rcases (isIntegralEquationSolution_def b f u).mp hu with ⟨hu_cont, hu_nn, hu_eq⟩
    push Not at h0
    obtain ⟨x₁, hx₁_cl, hx₁_ne⟩ := h0
    have hx₁_pos : 0 < u x₁ := lt_of_le_of_ne (hu_nn x₁ hx₁_cl) (Ne.symm hx₁_ne)
    have hf_pos := forall_pos_of_exists_pos_sol hn hb0 hf hu_cont hu_nn
      (fun x hx ↦ (hu_eq x hx).2) ⟨x₁, hx₁_cl, hx₁_pos⟩
    exact pos_on_closedUpperHalfSpace_of_exists_pos_source hn hb0
      ((isAdmissibleNonlinearity_iff n b f).mp hf).2.1
      (fun t ht ↦ remark_1_1_nonneg hn hb0 hf ht) hf_pos hu_cont hu_cont hu_nn hu_eq
      ⟨x₁, hx₁_cl, hx₁_pos⟩

/-- **Zero-vs-Strictly-Positive Dichotomy (Integral System)**:
Any nonnegative continuous solution pair $(u, v)$ of the anisotropic integral system (1.2) with
admissible nonlinearities $f, g$ ($n \ge 3$, $b > 1$) is either identically $(0, 0)$ or strictly
positive throughout $\overline{\mathbb{R}^n_+}$. -/
theorem isIntegralSystemSolution_zero_or_pos [NeZero n] (hn : 3 ≤ n) {b : ℝ} (hb : 1 < b)
    {f g : ℝ → ℝ} (hf : IsAdmissibleNonlinearity n b f) (hg : IsAdmissibleNonlinearity n b g)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (huv : IsIntegralSystemSolution b f g u v) :
    (∀ x ∈ closedUpperHalfSpace n, u x = 0 ∧ v x = 0) ∨
      IsPositiveIntegralSystemSolution b f g u v := by
  have hb0 : 0 < b := by linarith
  by_cases h0 : ∀ x ∈ closedUpperHalfSpace n, u x = 0 ∧ v x = 0
  · exact Or.inl h0
  · right
    rw [isPositiveIntegralSystemSolution_def]
    refine ⟨huv, ?_⟩
    rcases (isIntegralSystemSolution_def b f g u v).mp huv with
      ⟨hu_cont, hv_cont, huv_nn, hu_eq, hv_eq⟩
    have hf_mono : MonotoneOn f (Ici 0) := ((isAdmissibleNonlinearity_iff n b f).mp hf).2.1
    have hg_mono : MonotoneOn g (Ici 0) := ((isAdmissibleNonlinearity_iff n b g).mp hg).2.1
    have hf0 : f 0 = 0 := nonlinearity_zero_at_zero_of_integral_eq hn hb hf_mono
      (fun t ht ↦ remark_1_1_nonneg hn hb0 hf ht) (fun y hy ↦ (huv_nn y hy).2)
      (fun x hx ↦ (hu_eq x hx).1)
    have hg0 : g 0 = 0 := nonlinearity_zero_at_zero_of_integral_eq hn hb hg_mono
      (fun t ht ↦ remark_1_1_nonneg hn hb0 hg ht) (fun y hy ↦ (huv_nn y hy).1)
      (fun x hx ↦ (hv_eq x hx).1)
    have hex_other : ∀ {a c : EuclideanSpace ℝ (Fin n) → ℝ} {h : ℝ → ℝ},
        ContinuousOn a (closedUpperHalfSpace n) → (∀ y ∈ closedUpperHalfSpace n, 0 ≤ c y) →
        h 0 = 0 →
        (∀ x ∈ upperHalfSpace n,
          a x = ∫ y in upperHalfSpace n, greenKernelK b x y * y (lastIdx n) ^ b * h (c y)) →
        (∃ x₁ ∈ closedUpperHalfSpace n, 0 < a x₁) →
        ∃ x₂ ∈ closedUpperHalfSpace n, 0 < c x₂ := by
      intro a c h ha_cont hc_nn hh0 ha_eq ⟨x₁, hx₁_cl, hx₁_pos⟩
      by_contra hnc; push Not at hnc
      have hc0 : ∀ y ∈ closedUpperHalfSpace n, c y = 0 := fun y hy ↦
        le_antisymm (hnc y hy) (hc_nn y hy)
      have ha_up0 : ∀ x ∈ upperHalfSpace n, a x = 0 := fun x hx ↦ by
        rw [ha_eq x hx]
        refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
        rw [hc0 y (upperHalfSpace_subset_closedUpperHalfSpace hy), hh0, mul_zero]
      exact hx₁_pos.ne' (eq_zero_on_closedUpperHalfSpace_of_eq_zero_on_upperHalfSpace ha_cont
        ha_up0 x₁ hx₁_cl)
    have hboth : (∃ x₁ ∈ closedUpperHalfSpace n, 0 < u x₁) ∧
        (∃ x₂ ∈ closedUpperHalfSpace n, 0 < v x₂) := by
      push Not at h0
      obtain ⟨x₁, hx₁_cl, hx₁_ne⟩ := h0
      by_cases hu1 : u x₁ = 0
      · have hv1 : 0 < v x₁ := lt_of_le_of_ne (huv_nn x₁ hx₁_cl).2 (Ne.symm (hx₁_ne hu1))
        exact ⟨hex_other hv_cont (fun y hy ↦ (huv_nn y hy).1) hg0 (fun x hx ↦ (hv_eq x hx).2)
          ⟨x₁, hx₁_cl, hv1⟩, ⟨x₁, hx₁_cl, hv1⟩⟩
      · have hu1_pos : 0 < u x₁ := lt_of_le_of_ne (huv_nn x₁ hx₁_cl).1 (Ne.symm hu1)
        exact ⟨⟨x₁, hx₁_cl, hu1_pos⟩,
          hex_other hu_cont (fun y hy ↦ (huv_nn y hy).2) hf0 (fun x hx ↦ (hu_eq x hx).2)
            ⟨x₁, hx₁_cl, hu1_pos⟩⟩
    have hf_pos := forall_pos_of_exists_pos_sol hn hb0 hf hu_cont
      (fun y hy ↦ (huv_nn y hy).2) (fun x hx ↦ (hu_eq x hx).2) hboth.1
    have hg_pos := forall_pos_of_exists_pos_sol hn hb0 hg hv_cont
      (fun y hy ↦ (huv_nn y hy).1) (fun x hx ↦ (hv_eq x hx).2) hboth.2
    have hu_all := pos_on_closedUpperHalfSpace_of_exists_pos_source hn hb0 hf_mono
      (fun t ht ↦ remark_1_1_nonneg hn hb0 hf ht) hf_pos hu_cont hv_cont
      (fun x hx ↦ (huv_nn x hx).2) hu_eq hboth.2
    have hv_all := pos_on_closedUpperHalfSpace_of_exists_pos_source hn hb0 hg_mono
      (fun t ht ↦ remark_1_1_nonneg hn hb0 hg ht) hg_pos hv_cont hu_cont
      (fun x hx ↦ (huv_nn x hx).1) hv_eq hboth.1
    exact fun x hx ↦ ⟨hu_all x hx, hv_all x hx⟩

/-! ### Part 2: Horizontal Translations, Orthogonal Transformations & Householder Reflections -/

/-- Horizontal shift $x \mapsto u(x + x_0)$ of a function on $\mathbb{R}^m$. -/
def horizShift (x₀ : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin m) → ℝ) :
    EuclideanSpace ℝ (Fin m) → ℝ :=
  fun x ↦ u (x + x₀)

theorem horizShift_def (x₀ : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin m) → ℝ) :
    horizShift x₀ u = fun x ↦ u (x + x₀) := by rfl

@[simp]
theorem horizShift_apply (x₀ : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    horizShift x₀ u x = u (x + x₀) := by rfl

private theorem integral_eq_comp_horizMap [NeZero m] {b : ℝ} {h : ℝ → ℝ}
    {u w : EuclideanSpace ℝ (Fin m) → ℝ}
    {T : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hmp : MeasurePreserving T volume volume) (hemb : MeasurableEmbedding T)
    (hlast : ∀ y, T y (lastIdx m) = y (lastIdx m))
    (hK : ∀ x y, greenKernelK b (T x) (T y) = greenKernelK b x y)
    (heq : ∀ x ∈ upperHalfSpace m,
      IntegrableOn (fun y ↦ greenKernelK b x y * y (lastIdx m) ^ b * h (w y))
        (upperHalfSpace m) volume ∧
      u x = ∫ y in upperHalfSpace m, greenKernelK b x y * y (lastIdx m) ^ b * h (w y)) :
    ∀ x ∈ upperHalfSpace m,
      IntegrableOn (fun y ↦ greenKernelK b x y * y (lastIdx m) ^ b * h ((w ∘ T) y))
        (upperHalfSpace m) volume ∧
      (u ∘ T) x =
        ∫ y in upperHalfSpace m, greenKernelK b x y * y (lastIdx m) ^ b * h ((w ∘ T) y) := by
  have hpre : T ⁻¹' upperHalfSpace m = upperHalfSpace m := by
    ext y; simp [mem_upperHalfSpace_iff, hlast y]
  intro x hx
  obtain ⟨hint, hval⟩ := heq (T x)
    (by rw [mem_upperHalfSpace_iff, hlast x]; exact mem_upperHalfSpace_iff.mp hx)
  let F : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun y ↦ greenKernelK b (T x) y * y (lastIdx m) ^ b * h (w y)
  have hcomp_int : IntegrableOn (F ∘ T) (upperHalfSpace m) volume := by
    have h1 := hmp.integrableOn_comp_preimage hemb (s := upperHalfSpace m) (f := F)
    rw [hpre] at h1; exact h1.mpr hint
  have hcomp_eq : ∫ y in upperHalfSpace m, F (T y) = ∫ y in upperHalfSpace m, F y := by
    have h1 := hmp.setIntegral_preimage_emb hemb F (upperHalfSpace m); rwa [hpre] at h1
  have hcongr : EqOn (F ∘ T)
      (fun y ↦ greenKernelK b x y * y (lastIdx m) ^ b * h ((w ∘ T) y))
      (upperHalfSpace m) := fun y _ ↦ by
    dsimp only [Function.comp_apply, F]; rw [hK x y, hlast y]
  refine ⟨hcomp_int.congr_fun hcongr measurableSet_upperHalfSpace, ?_⟩
  rw [Function.comp_apply, hval, ← hcomp_eq]
  exact setIntegral_congr_fun measurableSet_upperHalfSpace hcongr

private theorem isPositiveIntegralSolution_comp_horizMap [NeZero m] {b : ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin m) → ℝ}
    {T : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hcont : Continuous T) (hmp : MeasurePreserving T volume volume) (hemb : MeasurableEmbedding T)
    (hlast : ∀ y, T y (lastIdx m) = y (lastIdx m))
    (hK : ∀ x y, greenKernelK b (T x) (T y) = greenKernelK b x y)
    (hu : IsPositiveIntegralSolution b f u) :
    IsPositiveIntegralSolution b f (u ∘ T) := by
  have hcl : ∀ x ∈ closedUpperHalfSpace m, T x ∈ closedUpperHalfSpace m := fun x hx ↦ by
    rw [mem_closedUpperHalfSpace_iff, hlast x]; exact mem_closedUpperHalfSpace_iff.mp hx
  rw [isPositiveIntegralSolution_def, isIntegralEquationSolution_def] at hu ⊢
  rcases hu with ⟨⟨hu_cont, hu_nn, hu_eq⟩, hu_pos⟩
  exact ⟨⟨hu_cont.comp hcont.continuousOn hcl, fun x hx ↦ hu_nn (T x) (hcl x hx),
    integral_eq_comp_horizMap hmp hemb hlast hK hu_eq⟩, fun x hx ↦ hu_pos (T x) (hcl x hx)⟩

private theorem isPositiveIntegralSystemSolution_comp_horizMap [NeZero m] {b : ℝ} {f g : ℝ → ℝ}
    {u v : EuclideanSpace ℝ (Fin m) → ℝ}
    {T : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hcont : Continuous T) (hmp : MeasurePreserving T volume volume) (hemb : MeasurableEmbedding T)
    (hlast : ∀ y, T y (lastIdx m) = y (lastIdx m))
    (hK : ∀ x y, greenKernelK b (T x) (T y) = greenKernelK b x y)
    (huv : IsPositiveIntegralSystemSolution b f g u v) :
    IsPositiveIntegralSystemSolution b f g (u ∘ T) (v ∘ T) := by
  have hcl : ∀ x ∈ closedUpperHalfSpace m, T x ∈ closedUpperHalfSpace m := fun x hx ↦ by
    rw [mem_closedUpperHalfSpace_iff, hlast x]; exact mem_closedUpperHalfSpace_iff.mp hx
  rw [isPositiveIntegralSystemSolution_def, isIntegralSystemSolution_def] at huv ⊢
  rcases huv with ⟨⟨hu_cont, hv_cont, huv_nn, hu_eq, hv_eq⟩, huv_pos⟩
  exact ⟨⟨hu_cont.comp hcont.continuousOn hcl, hv_cont.comp hcont.continuousOn hcl,
    fun x hx ↦ huv_nn (T x) (hcl x hx),
    integral_eq_comp_horizMap hmp hemb hlast hK hu_eq,
    integral_eq_comp_horizMap hmp hemb hlast hK hv_eq⟩, fun x hx ↦ huv_pos (T x) (hcl x hx)⟩

/-- Positive solutions of the scalar anisotropic integral equation are invariant under horizontal
translations by $x_0 \in \partial \mathbb{R}^m_+$. -/
theorem isPositiveIntegralSolution_horizShift [NeZero m] {b : ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin m) → ℝ} {x₀ : EuclideanSpace ℝ (Fin m)}
    (hx₀ : x₀ ∈ boundaryUpperHalfSpace m) (hu : IsPositiveIntegralSolution b f u) :
    IsPositiveIntegralSolution b f (horizShift x₀ u) :=
  isPositiveIntegralSolution_comp_horizMap (continuous_id.add continuous_const)
    (measurePreserving_add_right volume x₀) (measurableEmbedding_addRight x₀)
    (fun y ↦ by rw [PiLp.add_apply, mem_boundaryUpperHalfSpace_iff.mp hx₀, add_zero])
    (fun x y ↦ greenKernelK_add_both_of_mem_boundaryUpperHalfSpace b x y hx₀) hu

/-- Positive solutions of the anisotropic integral system are invariant under horizontal
translations by $x_0 \in \partial \mathbb{R}^m_+$. -/
theorem isPositiveIntegralSystemSolution_horizShift [NeZero m] {b : ℝ} {f g : ℝ → ℝ}
    {u v : EuclideanSpace ℝ (Fin m) → ℝ} {x₀ : EuclideanSpace ℝ (Fin m)}
    (hx₀ : x₀ ∈ boundaryUpperHalfSpace m) (huv : IsPositiveIntegralSystemSolution b f g u v) :
    IsPositiveIntegralSystemSolution b f g (horizShift x₀ u) (horizShift x₀ v) :=
  isPositiveIntegralSystemSolution_comp_horizMap (continuous_id.add continuous_const)
    (measurePreserving_add_right volume x₀) (measurableEmbedding_addRight x₀)
    (fun y ↦ by rw [PiLp.add_apply, mem_boundaryUpperHalfSpace_iff.mp hx₀, add_zero])
    (fun x y ↦ greenKernelK_add_both_of_mem_boundaryUpperHalfSpace b x y hx₀) huv

private theorem horizLIE_single_lastIdx [NeZero m]
    (Q : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (hQ : ∀ x, Q x (lastIdx m) = x (lastIdx m)) :
    Q (EuclideanSpace.single (lastIdx m) (1 : ℝ)) = EuclideanSpace.single (lastIdx m) (1 : ℝ) := by
  let eₘ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single (lastIdx m) (1 : ℝ)
  have hnorm : ‖Q eₘ‖ ^ 2 = 1 := by rw [Q.norm_map]; simp [eₘ]
  have hlast : Q eₘ (lastIdx m) = 1 := by rw [hQ eₘ]; simp [eₘ]
  have hsum : ∑ i ∈ Finset.univ.erase (lastIdx m), ‖Q eₘ i‖ ^ 2 = 0 := by
    have hsq := EuclideanSpace.norm_sq_eq (Q eₘ)
    rw [hnorm, ← Finset.add_sum_erase _ _ (Finset.mem_univ (lastIdx m)), hlast,
      norm_one, one_pow] at hsq
    linarith
  ext i; by_cases hi : i = lastIdx m
  · subst hi; simp [hlast, eₘ]
  · have hzero : ‖Q eₘ i‖ ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      hsum i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    simp [norm_eq_zero.mp (sq_eq_zero_iff.mp hzero), eₘ, hi]

private theorem greenKernelK_horizLIE [NeZero m] (b : ℝ)
    (Q : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (hQ : ∀ x, Q x (lastIdx m) = x (lastIdx m)) (x y : EuclideanSpace ℝ (Fin m)) :
    greenKernelK b (Q x) (Q y) = greenKernelK b x y := by
  let eₘ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single (lastIdx m) (1 : ℝ)
  have hvr : ∀ z : EuclideanSpace ℝ (Fin m), vertReflect z = z - (2 * z (lastIdx m)) • eₘ := by
    intro z; ext i; by_cases hi : i = lastIdx m
    · subst hi; simp [eₘ]; ring
    · simp [vertReflect_apply, hi, eₘ]
  have hQvr : Q (vertReflect y) = vertReflect (Q y) := by
    rw [hvr y, map_sub, map_smul, horizLIE_single_lastIdx Q hQ, ← hQ y, ← hvr (Q y)]
  rw [greenKernelK_def, greenKernelK_def,
    show ‖Q x - Q y‖ = ‖x - y‖ by rw [← map_sub, Q.norm_map],
    show ‖Q x - vertReflect (Q y)‖ = ‖x - vertReflect y‖ by rw [← hQvr, ← map_sub, Q.norm_map]]

/-- Positive solutions of the scalar anisotropic integral equation are invariant under horizontal
orthogonal transformations fixing the vertical coordinate. -/
theorem isPositiveIntegralSolution_comp_horizLIE [NeZero m] {b : ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin m) → ℝ}
    (Q : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (hQ : ∀ x, Q x (lastIdx m) = x (lastIdx m)) (hu : IsPositiveIntegralSolution b f u) :
    IsPositiveIntegralSolution b f (u ∘ Q) :=
  isPositiveIntegralSolution_comp_horizMap Q.continuous Q.measurePreserving
    Q.toHomeomorph.measurableEmbedding hQ (greenKernelK_horizLIE b Q hQ) hu

/-- Positive solutions of the anisotropic integral system are invariant under horizontal
orthogonal transformations fixing the vertical coordinate. -/
theorem isPositiveIntegralSystemSolution_comp_horizLIE [NeZero m] {b : ℝ} {f g : ℝ → ℝ}
    {u v : EuclideanSpace ℝ (Fin m) → ℝ}
    (Q : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (hQ : ∀ x, Q x (lastIdx m) = x (lastIdx m)) (huv : IsPositiveIntegralSystemSolution b f g u v) :
    IsPositiveIntegralSystemSolution b f g (u ∘ Q) (v ∘ Q) :=
  isPositiveIntegralSystemSolution_comp_horizMap Q.continuous Q.measurePreserving
    Q.toHomeomorph.measurableEmbedding hQ (greenKernelK_horizLIE b Q hQ) huv

private noncomputable def householderLM (w : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun x := x - ((2 / ‖w‖ ^ 2) * inner ℝ x w) • w
  map_add' x y := by rw [inner_add_left, mul_add, add_smul]; abel
  map_smul' c x := by
    rw [inner_smul_left, RCLike.conj_to_real, RingHom.id_apply, smul_sub, ← mul_assoc,
      mul_comm (2 / ‖w‖ ^ 2) c, mul_assoc, mul_smul]

private theorem householderLM_involutive {w : EuclideanSpace ℝ (Fin m)} (hw : w ≠ 0)
    (x : EuclideanSpace ℝ (Fin m)) :
    householderLM w (householderLM w x) = x := by
  have hwn : ‖w‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hw)).ne'
  simp only [householderLM, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have hcoef : (2 / ‖w‖ ^ 2) * (inner ℝ x w - (2 / ‖w‖ ^ 2) * inner ℝ x w * ‖w‖ ^ 2) =
      -((2 / ‖w‖ ^ 2) * inner ℝ x w) := by field_simp [hwn]; ring
  rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]

private theorem norm_householderLM {w : EuclideanSpace ℝ (Fin m)} (hw : w ≠ 0)
    (x : EuclideanSpace ℝ (Fin m)) :
    ‖householderLM w x‖ = ‖x‖ := by
  have hwn : ‖w‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hw)).ne'
  have hsq : ‖householderLM w x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [householderLM, LinearMap.coe_mk, AddHom.coe_mk]
    rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_right]
    field_simp [hwn]; ring
  nlinarith [norm_nonneg (householderLM w x), norm_nonneg x]

private noncomputable def householderLIE {w : EuclideanSpace ℝ (Fin m)} (hw : w ≠ 0) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) where
  toLinearEquiv := LinearEquiv.ofInvolutive (householderLM w) (householderLM_involutive hw)
  norm_map' := norm_householderLM hw

private theorem householderLIE_apply {w : EuclideanSpace ℝ (Fin m)} (hw : w ≠ 0)
    (x : EuclideanSpace ℝ (Fin m)) :
    householderLIE hw x = x - ((2 / ‖w‖ ^ 2) * inner ℝ x w) • w := by rfl

/-- Horizontal Householder reflection sending a horizontal unit vector $e$ with $e_m = 0$
to $e_0 = (1, 0, \dots, 0)$ (and vice versa), fixing the vertical coordinate $x_m$. -/
noncomputable def householderToE0 [NeZero m] (_hm : 2 ≤ m)
    (e : EuclideanSpace ℝ (Fin m)) (_he_norm : ‖e‖ = 1) (_he_last : e (lastIdx m) = 0) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
  let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single 0 1
  if h : e = e₀ then LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin m))
  else householderLIE (sub_ne_zero.mpr h)

theorem householderToE0_lastIdx [NeZero m] (hm : 2 ≤ m)
    (e : EuclideanSpace ℝ (Fin m)) (he_norm : ‖e‖ = 1) (he_last : e (lastIdx m) = 0)
    (x : EuclideanSpace ℝ (Fin m)) :
    householderToE0 hm e he_norm he_last x (lastIdx m) = x (lastIdx m) := by
  rw [householderToE0]
  split_ifs with h
  · rfl
  · rw [householderLIE_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      he_last]
    simp [(zero_ne_lastIdx hm).symm]

theorem householderToE0_apply_self [NeZero m] (hm : 2 ≤ m)
    (e : EuclideanSpace ℝ (Fin m)) (he_norm : ‖e‖ = 1) (he_last : e (lastIdx m) = 0) :
    householderToE0 hm e he_norm he_last e = EuclideanSpace.single 0 1 := by
  rw [householderToE0]
  split_ifs with h
  · exact h
  · rw [householderLIE_apply]
    set e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single 0 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have hw_ne : ‖e - e₀‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_sub_pos_iff.mpr h)).ne'
    have hwn : ‖e - e₀‖ ^ 2 = 2 - 2 * inner ℝ e e₀ := by
      rw [norm_sub_sq_real, he_norm, he₀_norm]; ring
    have hin : inner ℝ e (e - e₀) = 1 - inner ℝ e e₀ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, he_norm, one_pow]
    have hcoef : (2 / ‖e - e₀‖ ^ 2) * inner ℝ e (e - e₀) = 1 := by
      rw [div_mul_eq_mul_div, div_eq_one_iff_eq hw_ne]; linarith
    rw [hcoef, one_smul, sub_sub_cancel]

theorem householderToE0_involutive [NeZero m] (hm : 2 ≤ m)
    (e : EuclideanSpace ℝ (Fin m)) (he_norm : ‖e‖ = 1) (he_last : e (lastIdx m) = 0)
    (x : EuclideanSpace ℝ (Fin m)) :
    householderToE0 hm e he_norm he_last (householderToE0 hm e he_norm he_last x) = x := by
  rw [householderToE0]
  split_ifs with h
  · rfl
  · exact householderLM_involutive (sub_ne_zero.mpr h) x

theorem householderToE0_apply_e0 [NeZero m] (hm : 2 ≤ m)
    (e : EuclideanSpace ℝ (Fin m)) (he_norm : ‖e‖ = 1) (he_last : e (lastIdx m) = 0) :
    householderToE0 hm e he_norm he_last (EuclideanSpace.single 0 1) = e := by
  rw [← householderToE0_apply_self hm e he_norm he_last, householderToE0_involutive]

/-! ### Part 3: Radial Symmetry from Direct Moving Planes on Lifted Critical Solutions -/

private noncomputable def reflectHyperplane (e : EuclideanSpace ℝ (Fin m)) (lam : ℝ)
    (X : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  X + (2 * (lam - inner ℝ X e)) • e

private theorem householderToE0_conj_reflectCoord1 [NeZero m] (hm : 2 ≤ m)
    (e : EuclideanSpace ℝ (Fin m)) (he_norm : ‖e‖ = 1) (he_last : e (lastIdx m) = 0)
    (lam : ℝ) (X : EuclideanSpace ℝ (Fin m)) :
    let Q := householderToE0 hm e he_norm he_last
    Q (reflectCoord1 lam (Q X)) = reflectHyperplane e lam X := by
  intro Q
  let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single 0 1
  have href : ∀ Z : EuclideanSpace ℝ (Fin m),
      reflectCoord1 lam Z = Z + (2 * (lam - inner ℝ Z e₀)) • e₀ := fun Z ↦ by
    ext i; by_cases hi : i = 0
    · subst hi; simp [e₀, EuclideanSpace.inner_single_right]; ring
    · simp [reflectCoord1_apply, hi, e₀]
  rw [href (Q X), map_add, map_smul, householderToE0_involutive, householderToE0_apply_e0]
  have hin : inner ℝ (Q X) e₀ = inner ℝ X e := by
    dsimp only [e₀]
    rw [← householderToE0_apply_self hm e he_norm he_last, Q.inner_map_map]
  rw [hin, reflectHyperplane]

private theorem direct_system_symmetry_in_dir [NeZero m] (hm : 3 ≤ m) {β c₁ c₂ : ℝ}
    (hβ : 0 < β) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {U V : EuclideanSpace ℝ (Fin m) → ℝ}
    (hUV : IsPositiveIntegralSystemSolution β
      (fun t ↦ c₁ * t ^ critExp m β) (fun t ↦ c₂ * t ^ critExp m β) U V)
    (hdecay : ∃ C R, 0 < C ∧ 0 < R ∧ ∀ X ∈ closedUpperHalfSpace m, R < ‖X‖ →
      U X ≤ C * ‖X‖ ^ (-((m : ℝ) + β - 2)) ∧ V X ≤ C * ‖X‖ ^ (-((m : ℝ) + β - 2)))
    (e : EuclideanSpace ℝ (Fin m)) (he_norm : ‖e‖ = 1) (he_last : e (lastIdx m) = 0) :
    ∃ lam : ℝ, ∀ X ∈ closedUpperHalfSpace m,
      U X = U (reflectHyperplane e lam X) ∧ V X = V (reflectHyperplane e lam X) := by
  have hm2 : 2 ≤ m := by omega
  let Q := householderToE0 hm2 e he_norm he_last
  have hQ_last : ∀ X, Q X (lastIdx m) = X (lastIdx m) :=
    householderToE0_lastIdx hm2 e he_norm he_last
  obtain ⟨C, R, hC, hR, hdec⟩ := hdecay
  have hdecQ : ∃ C' R', 0 < C' ∧ 0 < R' ∧ ∀ X ∈ closedUpperHalfSpace m, R' < ‖X‖ →
      (U ∘ Q) X ≤ C' * ‖X‖ ^ (-((m : ℝ) + β - 2)) ∧
      (V ∘ Q) X ≤ C' * ‖X‖ ^ (-((m : ℝ) + β - 2)) :=
    ⟨C, R, hC, hR, fun X hX hnorm ↦ by
      have hQX : Q X ∈ closedUpperHalfSpace m := by
        rw [mem_closedUpperHalfSpace_iff, hQ_last X]; exact mem_closedUpperHalfSpace_iff.mp hX
      simpa [Q.norm_map] using hdec (Q X) hQX (by rwa [Q.norm_map])⟩
  obtain ⟨lam, hsym⟩ := direct_system_moving_plane_symmetry hm hβ hc₁ hc₂
    (isPositiveIntegralSystemSolution_comp_horizLIE Q hQ_last hUV) hdecQ
  refine ⟨lam, fun X hX ↦ ?_⟩
  have hQX : Q X ∈ closedUpperHalfSpace m := by
    rw [mem_closedUpperHalfSpace_iff, hQ_last X]; exact mem_closedUpperHalfSpace_iff.mp hX
  have h := hsym (Q X) hQX
  simp only [Function.comp_apply, reflectedFun_apply] at h
  rwa [householderToE0_involutive, householderToE0_conj_reflectCoord1 hm2 e he_norm he_last] at h

private theorem eq_zero_of_periodic_of_decay [NeZero m] {α : ℝ} (hα : 0 < α)
    {U : EuclideanSpace ℝ (Fin m) → ℝ} (hU_pos : ∀ X ∈ closedUpperHalfSpace m, 0 < U X)
    (hdecay : ∃ C R, 0 < C ∧ 0 < R ∧ ∀ X ∈ closedUpperHalfSpace m, R < ‖X‖ →
      U X ≤ C * ‖X‖ ^ (-α))
    {v : EuclideanSpace ℝ (Fin m)} (hv_last : v (lastIdx m) = 0)
    (hper : ∀ X ∈ closedUpperHalfSpace m, U (X + v) = U X) :
    v = 0 := by
  by_contra hv_ne
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  obtain ⟨C, R, hC, hR, hdec⟩ := hdecay
  have hU0_pos : 0 < U 0 := hU_pos 0 (by rw [mem_closedUpperHalfSpace_iff]; simp)
  have hiter : ∀ k : ℕ, U ((k : ℝ) • v) = U 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_cl : (k : ℝ) • v ∈ closedUpperHalfSpace m := by
        rw [mem_closedUpperHalfSpace_iff, PiLp.smul_apply, smul_eq_mul, hv_last, mul_zero]
      rw [show ((k + 1 : ℕ) : ℝ) • v = (k : ℝ) • v + v by push_cast; rw [add_smul, one_smul],
        hper _ hk_cl, ih]
  have hnorm_t : Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖v‖) atTop atTop :=
    Tendsto.atTop_mul_const hv_norm tendsto_natCast_atTop_atTop
  have hpow_t : Tendsto (fun k : ℕ ↦ C * ((k : ℝ) * ‖v‖) ^ (-α)) atTop (𝓝 0) := by
    simpa [mul_zero] using ((tendsto_rpow_neg_atTop hα).comp hnorm_t).const_mul C
  obtain ⟨k, hkR, hkU⟩ :=
    ((hnorm_t.eventually (eventually_gt_atTop R)).and
      (hpow_t.eventually (Iio_mem_nhds hU0_pos))).exists
  have hnorm_kv : ‖(k : ℝ) • v‖ = (k : ℝ) * ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k)]
  have hle := hdec ((k : ℝ) • v)
    (by rw [mem_closedUpperHalfSpace_iff, PiLp.smul_apply, smul_eq_mul, hv_last, mul_zero])
    (by rwa [hnorm_kv])
  rw [hiter k, hnorm_kv] at hle
  linarith

private theorem decay_horizShift [NeZero m] {α : ℝ} (hα : 0 < α)
    {U V : EuclideanSpace ℝ (Fin m) → ℝ} {X₀ : EuclideanSpace ℝ (Fin m)}
    (hX₀ : X₀ ∈ boundaryUpperHalfSpace m)
    (hdecay : ∃ C R, 0 < C ∧ 0 < R ∧ ∀ X ∈ closedUpperHalfSpace m, R < ‖X‖ →
      U X ≤ C * ‖X‖ ^ (-α) ∧ V X ≤ C * ‖X‖ ^ (-α)) :
    ∃ C' R', 0 < C' ∧ 0 < R' ∧ ∀ X ∈ closedUpperHalfSpace m, R' < ‖X‖ →
      horizShift X₀ U X ≤ C' * ‖X‖ ^ (-α) ∧ horizShift X₀ V X ≤ C' * ‖X‖ ^ (-α) := by
  obtain ⟨C, R, hC, hR, hdec⟩ := hdecay
  let R' : ℝ := max (2 * R) (2 * ‖X₀‖)
  have hR'_pos : 0 < R' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨C * (2 : ℝ) ^ α, R', mul_pos hC (Real.rpow_pos_of_pos two_pos _), hR'_pos,
    fun X hX hnorm ↦ ?_⟩
  have hX_add_cl : X + X₀ ∈ closedUpperHalfSpace m := by
    rw [mem_closedUpperHalfSpace_iff, PiLp.add_apply, mem_boundaryUpperHalfSpace_iff.mp hX₀,
      add_zero]
    exact mem_closedUpperHalfSpace_iff.mp hX
  have hhalf : ‖X‖ / 2 ≤ ‖X + X₀‖ := by
    have htri := norm_sub_le (X + X₀) X₀
    rw [add_sub_cancel_right] at htri
    linarith [lt_of_le_of_lt (le_max_right (2 * R) (2 * ‖X₀‖)) hnorm]
  have hR_lt : R < ‖X + X₀‖ := by linarith [lt_of_le_of_lt (le_max_left (2 * R) (2 * ‖X₀‖)) hnorm]
  have hnorm_pos : 0 < ‖X‖ := lt_trans hR'_pos hnorm
  have hpow_le : ‖X + X₀‖ ^ (-α) ≤ (2 : ℝ) ^ α * ‖X‖ ^ (-α) := by
    have h1 : ‖X + X₀‖ ^ (-α) ≤ (‖X‖ / 2) ^ (-α) := by
      rw [Real.rpow_neg (norm_nonneg _), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hhalf hα.le)
    have h2 : (‖X‖ / 2) ^ (-α) = (2 : ℝ) ^ α * ‖X‖ ^ (-α) := by
      rw [div_eq_mul_inv, Real.mul_rpow hnorm_pos.le (by positivity),
        Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le, inv_inv, mul_comm]
    linarith
  obtain ⟨hU, hV⟩ := hdec (X + X₀) hX_add_cl hR_lt
  rw [horizShift_apply, horizShift_apply]
  exact ⟨hU.trans (by nlinarith [mul_le_mul_of_nonneg_left hpow_le hC.le]),
    hV.trans (by nlinarith [mul_le_mul_of_nonneg_left hpow_le hC.le])⟩

private noncomputable def flipCoord (j : Fin m) (X : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  (WithLp.equiv 2 (Fin m → ℝ)).symm fun i ↦ if i = j then -X i else X i

private theorem flipCoord_apply (j : Fin m) (X : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    flipCoord j X i = if i = j then -X i else X i := by rfl

private noncomputable def horizNeg [NeZero m] (X : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  (WithLp.equiv 2 (Fin m → ℝ)).symm fun i ↦ if i = lastIdx m then X i else -X i

private theorem horizNeg_apply [NeZero m] (X : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    horizNeg X i = if i = lastIdx m then X i else -X i := by rfl

private theorem horizNeg_mem_closedUpperHalfSpace [NeZero m] {X : EuclideanSpace ℝ (Fin m)}
    (hX : X ∈ closedUpperHalfSpace m) : horizNeg X ∈ closedUpperHalfSpace m := by
  rw [mem_closedUpperHalfSpace_iff, horizNeg_apply]
  simpa using mem_closedUpperHalfSpace_iff.mp hX

private theorem horizNeg_inv_of_flipCoord_inv
    {U V : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hflip : ∀ (i : Fin n) (X : EuclideanSpace ℝ (Fin (n + 1))),
      X ∈ closedUpperHalfSpace (n + 1) →
      U (flipCoord i.castSucc X) = U X ∧ V (flipCoord i.castSucc X) = V X) :
    ∀ X ∈ closedUpperHalfSpace (n + 1), U (horizNeg X) = U X ∧ V (horizNeg X) = V X := by
  let flipFirst : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun k Y ↦ (WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm fun j ↦ if j.val < k then -Y j else Y j
  have hind : ∀ k : ℕ, k ≤ n → ∀ X ∈ closedUpperHalfSpace (n + 1),
      U (flipFirst k X) = U X ∧ V (flipFirst k X) = V X := fun k hk ↦ by
    induction k with
    | zero =>
      intro X _; rw [show flipFirst 0 X = X by ext j; simp [flipFirst]]; exact ⟨rfl, rfl⟩
    | succ k ih =>
      intro X hX
      let i : Fin n := ⟨k, hk⟩
      have hfk_cl : flipFirst k X ∈ closedUpperHalfSpace (n + 1) := by
        rw [mem_closedUpperHalfSpace_iff]
        have hnot : ¬ (lastIdx (n + 1)).val < k := by rw [val_lastIdx]; omega
        change (if (lastIdx (n + 1)).val < k then -X (lastIdx (n + 1))
          else X (lastIdx (n + 1))) ≥ 0
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
        exact mem_closedUpperHalfSpace_iff.mp hX
      have hstep : flipFirst (k + 1) X = flipCoord i.castSucc (flipFirst k X) := by
        ext j
        change (if j.val < k + 1 then -X j else X j) =
          if j = i.castSucc then -(if j.val < k then -X j else X j)
          else if j.val < k then -X j else X j
        by_cases hjk : j.val < k
        · have hne : j ≠ i.castSucc := fun h ↦ by
            have hv := congrArg Fin.val h; simp [i] at hv; omega
          simp [hjk, show j.val < k + 1 by omega, hne]
        · by_cases hjeq : j = i.castSucc
          · subst hjeq; simp [i]
          · have : j.val ≠ k := fun h ↦ hjeq (by ext; simp [i, h])
            simp [hjk, hjeq, show ¬ j.val < k + 1 by omega]
      rw [hstep]
      exact ⟨(hflip i _ hfk_cl).1.trans (ih (by omega) X hX).1,
        (hflip i _ hfk_cl).2.trans (ih (by omega) X hX).2⟩
  intro X hX
  have heq : horizNeg X = flipFirst n X := by
    ext j; rw [horizNeg_apply]
    change (if j = lastIdx (n + 1) then X j else -X j) = if j.val < n then -X j else X j
    by_cases hj : j = lastIdx (n + 1)
    · subst hj; simp [val_lastIdx]
    · have hne : j.val ≠ n := fun h ↦ hj (by ext; rw [val_lastIdx]; omega)
      simp [hj, show j.val < n by have := j.isLt; omega]
  rw [heq]; exact hind n le_rfl X hX

/-- **Radial Symmetry for Decaying Critical-Power Systems**:
Any positive continuous solution pair $(u, v)$ of the critical-power integral system on
$\overline{\mathbb{R}^n_+}$ ($n \ge 3$, $b > 1$) with $O(|x|^{-(n+b-2)})$ decay at infinity
is radially symmetric on $\overline{\mathbb{R}^n_+}$ about some center
$x_0 \in \partial \mathbb{R}^n_+$. -/
theorem exists_center_radial_of_critical_system_decay [NeZero n] (hn : 3 ≤ n) {b c₁ c₂ : ℝ}
    (hb : 1 < b) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (huv : IsPositiveIntegralSystemSolution b
      (fun t ↦ c₁ * t ^ critExp n b) (fun t ↦ c₂ * t ^ critExp n b) u v)
    (hdecay : ∃ C R, 0 < C ∧ 0 < R ∧ ∀ x ∈ closedUpperHalfSpace n, R < ‖x‖ →
      u x ≤ C * ‖x‖ ^ (-((n : ℝ) + b - 2)) ∧ v x ≤ C * ‖x‖ ^ (-((n : ℝ) + b - 2))) :
    ∃ x₀ ∈ boundaryUpperHalfSpace n,
      (∀ x ∈ closedUpperHalfSpace n, ∀ y ∈ closedUpperHalfSpace n,
        ‖x‖ = ‖y‖ → horizShift x₀ u x = horizShift x₀ u y) ∧
      (∀ x ∈ closedUpperHalfSpace n, ∀ y ∈ closedUpperHalfSpace n,
        ‖x‖ = ‖y‖ → horizShift x₀ v x = horizShift x₀ v y) := by
  have hb0 : 0 < b := by linarith
  have hb1 : 0 < b - 1 := by linarith
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hexp_eq : ((n + 1 : ℕ) : ℝ) + (b - 1) - 2 = (n : ℝ) + b - 2 := by push_cast; ring
  have hcrit_eq : critExp (n + 1) (b - 1) = critExp n b := by
    rw [critExp_def, critExp_def]; push_cast; ring_nf
  have hα_pos : 0 < ((n + 1 : ℕ) : ℝ) + (b - 1) - 2 := by rw [hexp_eq]; linarith
  let uBar := liftToNextDim u
  let vBar := liftToNextDim v
  have hτ_pos : 0 < critExp n b := critExp_pos hn hb0
  have hUV_lift : IsPositiveIntegralSystemSolution (b - 1)
      (fun t ↦ c₁ * t ^ critExp (n + 1) (b - 1)) (fun t ↦ c₂ * t ^ critExp (n + 1) (b - 1))
      uBar vBar := by
    rw [hcrit_eq]
    exact isPositiveIntegralSystemSolution_liftToNextDim hn hb
      (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hτ_pos.le))
      (fun t ht ↦ mul_nonneg hc₁.le (Real.rpow_nonneg ht _))
      (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hτ_pos.le))
      (fun t ht ↦ mul_nonneg hc₂.le (Real.rpow_nonneg ht _)) huv
  have hdecay_lift : ∃ C R, 0 < C ∧ 0 < R ∧ ∀ X ∈ closedUpperHalfSpace (n + 1), R < ‖X‖ →
      uBar X ≤ C * ‖X‖ ^ (-(((n + 1 : ℕ) : ℝ) + (b - 1) - 2)) ∧
      vBar X ≤ C * ‖X‖ ^ (-(((n + 1 : ℕ) : ℝ) + (b - 1) - 2)) := by
    obtain ⟨C, R, hC, hR, hdec⟩ := hdecay
    refine ⟨C, R, hC, hR, fun X _ hnorm ↦ ?_⟩
    dsimp only [uBar, vBar]
    rw [hexp_eq, liftToNextDim_apply, liftToNextDim_apply, ← norm_projectFromNextDim X]
    exact hdec _ (projectFromNextDim_mem_closedUpperHalfSpace X) (by rwa [norm_projectFromNextDim])
  have hcast_ne_last : ∀ i : Fin n, i.castSucc ≠ lastIdx (n + 1) := fun i h ↦ by
    have hv := congrArg Fin.val h; simp only [Fin.val_castSucc, val_lastIdx] at hv
    have := i.isLt; omega
  have hdir_exists : ∀ i : Fin n, ∃ p_i : ℝ, ∀ X ∈ closedUpperHalfSpace (n + 1),
      uBar X = uBar (reflectHyperplane (EuclideanSpace.single i.castSucc 1) p_i X) ∧
      vBar X = vBar (reflectHyperplane (EuclideanSpace.single i.castSucc 1) p_i X) := fun i ↦
    direct_system_symmetry_in_dir (by omega) hb1 hc₁ hc₂ hUV_lift hdecay_lift
      (EuclideanSpace.single i.castSucc 1) (by simp) (by simp [(hcast_ne_last i).symm])
  choose p hp_sym using hdir_exists
  -- Penultimate coordinate evenness forces `p (lastIdx n) = 0`.
  have hp_last : p (lastIdx n) = 0 := by
    let e_pen : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (lastIdx n).castSucc 1
    have hpen_last : e_pen (lastIdx (n + 1)) = 0 := by
      simp [e_pen, (hcast_ne_last (lastIdx n)).symm]
    have hper : ∀ X ∈ closedUpperHalfSpace (n + 1),
        uBar (X + (2 * p (lastIdx n)) • e_pen) = uBar X := fun X hX ↦ by
      let Y := flipCoord (lastIdx n).castSucc X
      have hY_cl : Y ∈ closedUpperHalfSpace (n + 1) := by
        rw [mem_closedUpperHalfSpace_iff, flipCoord_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm (hcast_ne_last (lastIdx n))]
        exact mem_closedUpperHalfSpace_iff.mp hX
      have href_Y : reflectHyperplane e_pen (p (lastIdx n)) Y =
          X + (2 * p (lastIdx n)) • e_pen := by
        ext j; simp only [reflectHyperplane, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_pen,
          EuclideanSpace.inner_single_right, one_mul, Y, flipCoord_apply]
        by_cases hj : j = (lastIdx n).castSucc
        · subst hj; simp; ring
        · simp [hj]
      have hsym_Y := (hp_sym (lastIdx n) Y hY_cl).1
      have hY_eq : uBar Y = uBar X := liftToNextDim_even_penultimate u X
      rw [href_Y, hY_eq] at hsym_Y; exact hsym_Y.symm
    obtain ⟨C, R, hC, hR, hdec⟩ := hdecay_lift
    have hv0 := eq_zero_of_periodic_of_decay hα_pos
      (fun X hX ↦ (((isPositiveIntegralSystemSolution_def _ _ _ _ _).mp hUV_lift).2 X hX).1)
      ⟨C, R, hC, hR, fun X hX hr ↦ (hdec X hX hr).1⟩ (by simp [hpen_last]) hper
    have hnorm0 : ‖(2 * p (lastIdx n)) • e_pen‖ = 0 := by rw [hv0, norm_zero]
    rw [norm_smul, show ‖e_pen‖ = 1 by simp [e_pen], mul_one, Real.norm_eq_abs,
      abs_eq_zero] at hnorm0; linarith
  -- Shift by `X₀ = (x₀, 0)` to obtain `horizNeg`-invariance and symmetry across all `⟨X, e⟩ = 0`.
  let x₀ : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm p
  have hx₀_bdry : x₀ ∈ boundaryUpperHalfSpace n := (mem_boundaryUpperHalfSpace_iff).mpr hp_last
  let X₀ : EuclideanSpace ℝ (Fin (n + 1)) := joinLast (n + 1) x₀ 0
  have hX₀_bdry : X₀ ∈ boundaryUpperHalfSpace (n + 1) :=
    (mem_boundaryUpperHalfSpace_iff).mpr (joinLast_lastIdx (n + 1) x₀ 0)
  have hX₀_cast : ∀ i : Fin n, X₀ i.castSucc = p i := fun i ↦ by
    rw [joinLast_of_lt (n + 1) x₀ 0 (by simp [i.isLt])]; rfl
  let uBar' := horizShift X₀ uBar
  let vBar' := horizShift X₀ vBar
  have hUV' := isPositiveIntegralSystemSolution_horizShift hX₀_bdry hUV_lift
  have hdecay' := decay_horizShift hα_pos hX₀_bdry hdecay_lift
  have hflip_inv : ∀ (i : Fin n) (X : EuclideanSpace ℝ (Fin (n + 1))),
      X ∈ closedUpperHalfSpace (n + 1) →
      uBar' (flipCoord i.castSucc X) = uBar' X ∧ vBar' (flipCoord i.castSucc X) = vBar' X := by
    intro i X hX
    have hXX₀_cl : X + X₀ ∈ closedUpperHalfSpace (n + 1) := by
      rw [mem_closedUpperHalfSpace_iff, PiLp.add_apply, mem_boundaryUpperHalfSpace_iff.mp hX₀_bdry,
        add_zero]; exact mem_closedUpperHalfSpace_iff.mp hX
    have hpt : flipCoord i.castSucc X + X₀ =
        reflectHyperplane (EuclideanSpace.single i.castSucc 1) (p i) (X + X₀) := by
      ext j; simp only [reflectHyperplane, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.inner_single_right, one_mul, flipCoord_apply]
      by_cases hj : j = i.castSucc
      · subst hj; simp [hX₀_cast i]; ring
      · simp [hj]
    have h := hp_sym i (X + X₀) hXX₀_cl
    dsimp only [uBar', vBar']
    rw [horizShift_apply, horizShift_apply, horizShift_apply, horizShift_apply, hpt]
    exact ⟨h.1.symm, h.2.symm⟩
  have hneg_inv := horizNeg_inv_of_flipCoord_inv hflip_inv
  have hsym0 : ∀ (e : EuclideanSpace ℝ (Fin (n + 1))), ‖e‖ = 1 → e (lastIdx (n + 1)) = 0 →
      ∀ X ∈ closedUpperHalfSpace (n + 1),
        uBar' X = uBar' (reflectHyperplane e 0 X) ∧ vBar' X = vBar' (reflectHyperplane e 0 X) := by
    intro e he_norm he_last
    obtain ⟨lam, hlam⟩ := direct_system_symmetry_in_dir (by omega) hb1 hc₁ hc₂ hUV' hdecay'
      e he_norm he_last
    have hlam0 : lam = 0 := by
      have hneg_inner : ∀ X : EuclideanSpace ℝ (Fin (n + 1)),
          inner ℝ (horizNeg X) e = -inner ℝ X e := fun X ↦ by
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct, dotProduct, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j = lastIdx (n + 1)
        · subst hj; simp [he_last]
        · simp [horizNeg_apply, hj]
      have hneg_refl : ∀ X : EuclideanSpace ℝ (Fin (n + 1)),
          horizNeg (reflectHyperplane e lam (horizNeg X)) = reflectHyperplane e (-lam) X := by
        intro X; ext j; rw [horizNeg_apply]
        simp only [reflectHyperplane, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hneg_inner]
        by_cases hj : j = lastIdx (n + 1)
        · subst hj; simp [horizNeg_apply, he_last]
        · simp [horizNeg_apply, hj]; ring
      have hper : ∀ X ∈ closedUpperHalfSpace (n + 1), uBar' (X + (4 * lam) • e) = uBar' X := by
        intro X hX
        let Y := reflectHyperplane e (-lam) X
        have hY_cl : Y ∈ closedUpperHalfSpace (n + 1) := by
          rw [mem_closedUpperHalfSpace_iff]
          simp [Y, reflectHyperplane, he_last, mem_closedUpperHalfSpace_iff.mp hX]
        have hY_eq : uBar' Y = uBar' X := by
          have h1 := (hneg_inv (reflectHyperplane e lam (horizNeg X)) (by
            rw [mem_closedUpperHalfSpace_iff]
            simp [reflectHyperplane, he_last,
              mem_closedUpperHalfSpace_iff.mp (horizNeg_mem_closedUpperHalfSpace hX)])).1
          rw [hneg_refl X] at h1
          exact h1.trans ((hlam (horizNeg X) (horizNeg_mem_closedUpperHalfSpace hX)).1.symm.trans
            (hneg_inv X hX).1)
        have hcomp : reflectHyperplane e lam Y = X + (4 * lam) • e := by
          have hinY : inner ℝ Y e = -2 * lam - inner ℝ X e := by
            simp only [Y, reflectHyperplane, inner_add_left, inner_smul_left, RCLike.conj_to_real,
              real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one]; ring
          rw [reflectHyperplane, hinY]; dsimp only [Y]
          rw [reflectHyperplane, add_assoc, ← add_smul]; congr 2; ring
        have h4 : uBar' Y = uBar' (X + (4 * lam) • e) := by
          simpa only [uBar', hcomp] using (hlam Y hY_cl).1
        rw [hY_eq] at h4; exact h4.symm
      obtain ⟨C', R', hC', hR', hdec'⟩ := hdecay'
      have hv0 := eq_zero_of_periodic_of_decay hα_pos
        (fun X hX ↦ (((isPositiveIntegralSystemSolution_def _ _ _ _ _).mp hUV').2 X hX).1)
        ⟨C', R', hC', hR', fun X hX hr ↦ (hdec' X hX hr).1⟩ (by simp [he_last]) hper
      have hnorm0 : ‖(4 * lam) • e‖ = 0 := by rw [hv0, norm_zero]
      rw [norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_eq_zero] at hnorm0; linarith
    rwa [hlam0] at hlam
  -- Restrict to the boundary `X = (x, 0)` to conclude radiality in `ℝ^n_+`.
  have hproj_join : ∀ x ∈ closedUpperHalfSpace n,
      projectFromNextDim (joinLast (n + 1) x 0 + X₀) = x + x₀ := fun x hx ↦ by
    ext i; by_cases hi : i = lastIdx n
    · subst hi
      have hlast0 : (joinLast (n + 1) x 0 + X₀) (lastIdx (n + 1)) = 0 := by
        rw [PiLp.add_apply, joinLast_lastIdx, mem_boundaryUpperHalfSpace_iff.mp hX₀_bdry, add_zero]
      have hpen : (joinLast (n + 1) x 0 + X₀) (lastIdx n).castSucc = x (lastIdx n) := by
        rw [PiLp.add_apply, hX₀_cast (lastIdx n), hp_last, add_zero,
          joinLast_of_lt (n + 1) x 0 (by
            rw [Fin.val_castSucc, val_lastIdx, add_tsub_cancel_right]
            exact Nat.sub_lt (NeZero.pos n) Nat.one_pos)]; rfl
      rw [projectFromNextDim_lastIdx, hlast0, hpen, PiLp.add_apply,
        mem_boundaryUpperHalfSpace_iff.mp hx₀_bdry, add_zero, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq (mem_closedUpperHalfSpace_iff.mp hx)]
    · rw [projectFromNextDim_apply_ne _ hi, PiLp.add_apply, PiLp.add_apply,
        joinLast_of_lt (n + 1) x 0 (by simp [i.isLt]), hX₀_cast i]; rfl
  have hnorm_join : ∀ x : EuclideanSpace ℝ (Fin n), ‖joinLast (n + 1) x 0‖ = ‖x‖ := fun x ↦ by
    have hsq : ‖joinLast (n + 1) x 0‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc,
        show Fin.last n = lastIdx (n + 1) by ext; simp [val_lastIdx], joinLast_lastIdx,
        norm_zero, zero_pow two_ne_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [joinLast_of_lt (n + 1) x 0 (by simp [i.isLt])]; rfl
    nlinarith [norm_nonneg (joinLast (n + 1) x 0), norm_nonneg x]
  have hradial : ∀ x ∈ closedUpperHalfSpace n, ∀ y ∈ closedUpperHalfSpace n, ‖x‖ = ‖y‖ →
      horizShift x₀ u x = horizShift x₀ u y ∧ horizShift x₀ v x = horizShift x₀ v y := by
    intro x hx y hy hxy_norm
    let X := joinLast (n + 1) x 0; let Y := joinLast (n + 1) y 0
    have hX_cl : X ∈ closedUpperHalfSpace (n + 1) := by rw [mem_closedUpperHalfSpace_iff]; simp [X]
    have hXY_norm : ‖X‖ = ‖Y‖ := by rw [hnorm_join x, hnorm_join y, hxy_norm]
    have hval : uBar' X = horizShift x₀ u x ∧ vBar' X = horizShift x₀ v x ∧
        uBar' Y = horizShift x₀ u y ∧ vBar' Y = horizShift x₀ v y := by
      simp only [uBar', vBar', uBar, vBar, horizShift_apply, liftToNextDim_apply, X, Y,
        hproj_join x hx, hproj_join y hy, and_self]
    by_cases hXY : X = Y
    · rw [← hval.1, ← hval.2.1, ← hval.2.2.1, ← hval.2.2.2, hXY]; exact ⟨rfl, rfl⟩
    · let d := X - Y
      have hd_pos : 0 < ‖d‖ := norm_sub_pos_iff.mpr hXY
      let e : EuclideanSpace ℝ (Fin (n + 1)) := ‖d‖⁻¹ • d
      have he_norm : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
      have he_last : e (lastIdx (n + 1)) = 0 := by simp [e, d, X, Y]
      have href_XY : reflectHyperplane e 0 X = Y := by
        have hin : 2 * inner ℝ X d = ‖d‖ ^ 2 := by
          have h := norm_sub_sq_real X Y; rw [← hXY_norm] at h
          dsimp only [d]; rw [inner_sub_right, real_inner_self_eq_norm_sq]; linarith
        have hin_e : 2 * inner ℝ X e = ‖d‖ := by
          rw [inner_smul_right, ← mul_assoc, mul_comm (2 : ℝ) ‖d‖⁻¹, mul_assoc, hin,
            sq, ← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul]
        rw [reflectHyperplane, zero_sub, mul_neg, hin_e, neg_smul,
          show ‖d‖ • e = d by simp only [e, smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]]
        dsimp only [d]; abel
      have h := hsym0 e he_norm he_last X hX_cl
      rwa [href_XY, hval.1, hval.2.1, hval.2.2.1, hval.2.2.2] at h
  exact ⟨x₀, hx₀_bdry, fun x hx y hy hxy ↦ (hradial x hx y hy hxy).1,
    fun x hx y hy hxy ↦ (hradial x hx y hy hxy).2⟩

/-- **Radial Symmetry for Decaying Critical-Power Scalar Solutions**:
Any positive continuous solution $u$ of the critical-power integral equation on
$\overline{\mathbb{R}^n_+}$ ($n \ge 3$, $b > 1$) with $O(|x|^{-(n+b-2)})$ decay at infinity
is radially symmetric on $\overline{\mathbb{R}^n_+}$ about some center
$x_0 \in \partial \mathbb{R}^n_+$. -/
theorem exists_center_radial_of_critical_solution_decay [NeZero n] (hn : 3 ≤ n) {b cBar : ℝ}
    (hb : 1 < b) (hcBar : 0 < cBar)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsPositiveIntegralSolution b (fun t ↦ cBar * t ^ critExp n b) u)
    (hdecay : ∃ C R, 0 < C ∧ 0 < R ∧ ∀ x ∈ closedUpperHalfSpace n, R < ‖x‖ →
      u x ≤ C * ‖x‖ ^ (-((n : ℝ) + b - 2))) :
    ∃ x₀ ∈ boundaryUpperHalfSpace n,
      ∀ x ∈ closedUpperHalfSpace n, ∀ y ∈ closedUpperHalfSpace n,
        ‖x‖ = ‖y‖ → horizShift x₀ u x = horizShift x₀ u y := by
  have huu : IsPositiveIntegralSystemSolution b
      (fun t ↦ cBar * t ^ critExp n b) (fun t ↦ cBar * t ^ critExp n b) u u := by
    rw [isPositiveIntegralSolution_def, isIntegralEquationSolution_def] at hu
    rw [isPositiveIntegralSystemSolution_def, isIntegralSystemSolution_def]
    exact ⟨⟨hu.1.1, hu.1.1, fun x hx ↦ ⟨hu.1.2.1 x hx, hu.1.2.1 x hx⟩, hu.1.2.2, hu.1.2.2⟩,
      fun x hx ↦ ⟨hu.2 x hx, hu.2 x hx⟩⟩
  obtain ⟨C, R, hC, hR, hdec⟩ := hdecay
  obtain ⟨x₀, hx₀, hrad, _⟩ := exists_center_radial_of_critical_system_decay hn hb hcBar hcBar huu
    ⟨C, R, hC, hR, fun x hx hr ↦ ⟨hdec x hx hr, hdec x hx hr⟩⟩
  exact ⟨x₀, hx₀, hrad⟩

/-! ### Part 4: Case-1 Trigger (Eliminating Case 2 via ODE Nonexistence) -/

private noncomputable def reflectCoord1ZeroLIE' [NeZero n] :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toLinearEquiv := LinearEquiv.ofInvolutive
    { toFun := reflectCoord1 0
      map_add' := fun x y ↦ by ext i; by_cases hi : i = 0 <;> simp [hi]; ring
      map_smul' := fun c x ↦ by ext i; by_cases hi : i = 0 <;> simp [hi] }
    (reflectCoord1_involutive 0)
  norm_map' x := by
    have h0 : reflectCoord1 0 (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
      ext i; by_cases hi : i = 0 <;> simp [hi]
    have h := norm_reflectCoord1_sub_reflectCoord1 0 x 0
    rwa [h0, sub_zero, sub_zero] at h

private theorem le_reflectCoord1_zero_of_anisotropicKelvin_le [NeZero n] (b : ℝ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hle : ∀ x ∈ movingHalfSpace (0 : ℝ),
      anisotropicKelvin b u x ≤ reflectedFun 0 (anisotropicKelvin b u) x) :
    ∀ y ∈ movingHalfSpace (0 : ℝ), u y ≤ u (reflectCoord1 0 y) := by
  intro y hy
  have hy_up : y ∈ upperHalfSpace n := movingHalfSpace_subset_upperHalfSpace 0 hy
  have hy_norm_pos : 0 < ‖y‖ := norm_pos_of_mem_upperHalfSpace hy_up
  let x := kelvinInversion y
  have hx_up : x ∈ upperHalfSpace n := kelvinInversion_mem_upperHalfSpace hy_up
  have hx0 : 0 ≤ x 0 := by
    dsimp only [x]; rw [kelvinInversion_apply, PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (mem_movingHalfSpace_iff.mp hy).2
  have hinv_x : kelvinInversion x = y := by
    rw [kelvinInversion_apply, show ‖x‖ = ‖y‖⁻¹ from norm_kelvinInversion y,
      inv_pow, inv_inv, show x = (‖y‖ ^ 2)⁻¹ • y from kelvinInversion_apply y, smul_smul,
      mul_inv_cancel₀ (sq_pos_of_pos hy_norm_pos).ne', one_smul]
  have href_inv : kelvinInversion (reflectCoord1 0 x) = reflectCoord1 0 y := by
    have hnorm_ref : ‖reflectCoord1 0 x‖ = ‖x‖ := reflectCoord1ZeroLIE'.norm_map x
    rw [kelvinInversion_apply, hnorm_ref, ← hinv_x, kelvinInversion_apply]
    ext i; by_cases hi : i = 0 <;> simp [hi]
  have h := hle x (mem_movingHalfSpace_iff.mpr ⟨mem_upperHalfSpace_iff.mp hx_up, hx0⟩)
  rw [reflectedFun_apply, anisotropicKelvin_apply, anisotropicKelvin_apply,
    ← kelvinInversion_apply x, ← kelvinInversion_apply (reflectCoord1 0 x),
    show ‖reflectCoord1 0 x‖ = ‖x‖ from reflectCoord1ZeroLIE'.norm_map x, hinv_x, href_inv] at h
  exact le_of_mul_le_mul_left h (Real.rpow_pos_of_pos (norm_pos_of_mem_upperHalfSpace hx_up) _)

private theorem eq_vertical_only_of_all_horiz_reflections [NeZero n] (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : ContinuousOn u (closedUpperHalfSpace n))
    (hsym : ∀ (x₀ : EuclideanSpace ℝ (Fin n))
      (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)),
      x₀ ∈ boundaryUpperHalfSpace n → (∀ x, Q x (lastIdx n) = x (lastIdx n)) →
      ∀ y ∈ movingHalfSpace (0 : ℝ),
        horizShift x₀ u (Q y) ≤ horizShift x₀ u (Q (reflectCoord1 0 y))) :
    ∀ p ∈ closedUpperHalfSpace n, ∀ q ∈ closedUpperHalfSpace n,
      p (lastIdx n) = q (lastIdx n) → u p = u q := by
  let eₙ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (lastIdx n) (1 : ℝ)
  have hsym_eq : ∀ (x₀ : EuclideanSpace ℝ (Fin n))
      (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)),
      x₀ ∈ boundaryUpperHalfSpace n → (∀ x, Q x (lastIdx n) = x (lastIdx n)) →
      ∀ y ∈ closedUpperHalfSpace n,
        horizShift x₀ u (Q y) = horizShift x₀ u (Q (reflectCoord1 0 y)) := by
    intro x₀ Q hx₀ hQ
    let Q₂ := reflectCoord1ZeroLIE'.trans Q
    have hQ₂ : ∀ x, Q₂ x (lastIdx n) = x (lastIdx n) := fun x ↦ by
      simp only [Q₂, LinearIsometryEquiv.trans_apply, hQ]; exact reflectCoord1_lastIdx hn 0 x
    have hhalf : ∀ y ∈ movingHalfSpace (0 : ℝ),
        horizShift x₀ u (Q y) = horizShift x₀ u (Q (reflectCoord1 0 y)) := fun y hy ↦ by
      have h2 := hsym x₀ Q₂ hx₀ hQ₂ y hy
      simp only [Q₂, LinearIsometryEquiv.trans_apply] at h2
      change horizShift x₀ u (Q (reflectCoord1 0 y)) ≤
        horizShift x₀ u (Q (reflectCoord1 0 (reflectCoord1 0 y))) at h2
      rw [reflectCoord1_involutive] at h2
      exact le_antisymm (hsym x₀ Q hx₀ hQ y hy) h2
    have hup : ∀ y ∈ upperHalfSpace n,
        horizShift x₀ u (Q y) = horizShift x₀ u (Q (reflectCoord1 0 y)) := fun y hy ↦ by
      by_cases hy0 : 0 ≤ y 0
      · exact hhalf y (mem_movingHalfSpace_iff.mpr ⟨mem_upperHalfSpace_iff.mp hy, hy0⟩)
      · push Not at hy0
        have h := hhalf (reflectCoord1 0 y) (mem_movingHalfSpace_iff.mpr
          ⟨mem_upperHalfSpace_iff.mp (reflectCoord1_mem_upperHalfSpace hn 0 hy),
            by rw [reflectCoord1_zero]; linarith⟩)
        rw [reflectCoord1_involutive] at h; exact h.symm
    have hw_cont : ContinuousOn (fun y ↦
        horizShift x₀ u (Q y) - horizShift x₀ u (Q (reflectCoord1 0 y)))
        (closedUpperHalfSpace n) :=
      (hu_cont.comp (Q.continuous.fun_add continuous_const).continuousOn fun y hy ↦ by
        rw [mem_closedUpperHalfSpace_iff, PiLp.add_apply, hQ y,
          mem_boundaryUpperHalfSpace_iff.mp hx₀, add_zero]
        exact mem_closedUpperHalfSpace_iff.mp hy).sub
      (hu_cont.comp ((Q.continuous.comp (continuous_reflectCoord1 0)).fun_add
        continuous_const).continuousOn fun y hy ↦ by
        rw [mem_closedUpperHalfSpace_iff, PiLp.add_apply, hQ, reflectCoord1_lastIdx hn,
          mem_boundaryUpperHalfSpace_iff.mp hx₀, add_zero]
        exact mem_closedUpperHalfSpace_iff.mp hy)
    exact fun y hy ↦ sub_eq_zero.mp
      (eq_zero_on_closedUpperHalfSpace_of_eq_zero_on_upperHalfSpace hw_cont
        (fun z hz ↦ sub_eq_zero.mpr (hup z hz)) y hy)
  intro p hp q hq hpq_last
  by_cases hpq : p = q
  · rw [hpq]
  · let x₀ : EuclideanSpace ℝ (Fin n) := (2 : ℝ)⁻¹ • (p + q) - p (lastIdx n) • eₙ
    have hx₀_bdry : x₀ ∈ boundaryUpperHalfSpace n := by
      rw [mem_boundaryUpperHalfSpace_iff]; simp [x₀, eₙ, ← hpq_last]; ring
    let d := p - q
    have hd_pos : 0 < ‖d‖ := norm_sub_pos_iff.mpr hpq
    let e : EuclideanSpace ℝ (Fin n) := ‖d‖⁻¹ • d
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
    have he_last : e (lastIdx n) = 0 := by simp [e, d, hpq_last]
    let Q := householderToE0 hn e he_norm he_last
    have hQ_last : ∀ x, Q x (lastIdx n) = x (lastIdx n) :=
      householderToE0_lastIdx hn e he_norm he_last
    let z := Q (p - x₀)
    have hz_cl : z ∈ closedUpperHalfSpace n := by
      rw [mem_closedUpperHalfSpace_iff, hQ_last, PiLp.sub_apply,
        mem_boundaryUpperHalfSpace_iff.mp hx₀_bdry, sub_zero]
      exact mem_closedUpperHalfSpace_iff.mp hp
    have hQz : Q z + x₀ = p := by simp only [z, Q, householderToE0_involutive, sub_add_cancel]
    have hQref : Q (reflectCoord1 0 z) + x₀ = q := by
      simp only [z, Q]
      rw [householderToE0_conj_reflectCoord1 hn e he_norm he_last 0 (p - x₀), reflectHyperplane]
      have hpx₀ : p - x₀ = (2 : ℝ)⁻¹ • d + p (lastIdx n) • eₙ := by
        ext i
        simp only [x₀, d, eₙ, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hineₙ : inner ℝ eₙ e = 0 := by simp [eₙ, EuclideanSpace.inner_single_left, he_last]
      have hin : inner ℝ (p - x₀) e = (2 : ℝ)⁻¹ * ‖d‖ := by
        rw [hpx₀, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
          RCLike.conj_to_real, hineₙ, mul_zero, add_zero, inner_smul_right,
          real_inner_self_eq_norm_sq]
        field_simp [hd_pos.ne']
      rw [hin, zero_sub, mul_neg, neg_smul, show 2 * ((2 : ℝ)⁻¹ * ‖d‖) = ‖d‖ by ring,
        show ‖d‖ • e = d by simp only [e, smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]]
      dsimp only [d]; abel
    have h := hsym_eq x₀ Q hx₀_bdry hQ_last z hz_cl
    rwa [horizShift_apply, horizShift_apply, hQz, hQref] at h

private theorem exists_ne_zero_of_pos_integral_eq [NeZero n] {b : ℝ} {h : ℝ → ℝ}
    {u w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_pos : ∀ x ∈ closedUpperHalfSpace n, 0 < u x)
    (hw_nn : ∀ x ∈ closedUpperHalfSpace n, 0 ≤ w x)
    (hu_eq : ∀ x ∈ upperHalfSpace n,
      u x = ∫ y in upperHalfSpace n, greenKernelK b x y * y (lastIdx n) ^ b * h (w y)) :
    ∃ t₀ ≥ 0, h t₀ ≠ 0 := by
  by_contra hh_all; push Not at hh_all
  let eₙ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (lastIdx n) (1 : ℝ)
  have heₙ_up : eₙ ∈ upperHalfSpace n := by rw [mem_upperHalfSpace_iff]; simp [eₙ]
  have hpos : 0 < u eₙ := hu_pos eₙ (upperHalfSpace_subset_closedUpperHalfSpace heₙ_up)
  have hzero : u eₙ = 0 := by
    rw [hu_eq eₙ heₙ_up]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    rw [hh_all (w y) (hw_nn y (upperHalfSpace_subset_closedUpperHalfSpace hy)), mul_zero]
  linarith

/-- **Case-1 Trigger for the Scalar Equation (Eliminating Case 2)**:
For any positive continuous solution $u$ of the anisotropic integral equation (1.1) with an
admissible nonlinearity $f$ ($n \ge 3$, $b > 1$), there exist a boundary point
$x_0 \in \partial \mathbb{R}^n_+$ and a horizontal orthogonal transformation $Q$ such that the
moving-plane critical parameter of the Kelvin transform of $x \mapsto u(Q x + x_0)$ is strictly
positive. -/
theorem exists_case1_critical_symmetry_scalar [NeZero n] (hn : 3 ≤ n) {b : ℝ} (hb : 1 < b)
    {f : ℝ → ℝ} (hf : IsAdmissibleNonlinearity n b f)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsPositiveIntegralSolution b f u) :
    ∃ (x₀ : EuclideanSpace ℝ (Fin n))
      (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)),
      x₀ ∈ boundaryUpperHalfSpace n ∧ (∀ x, Q x (lastIdx n) = x (lastIdx n)) ∧
      0 < movingPlaneCritParam (anisotropicKelvin b (fun x ↦ horizShift x₀ u (Q x))) := by
  have hb0 : 0 < b := by linarith
  have hn2 : 2 ≤ n := by omega
  by_contra hnot; push Not at hnot
  have hsym : ∀ (x₀ : EuclideanSpace ℝ (Fin n))
      (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)),
      x₀ ∈ boundaryUpperHalfSpace n → (∀ x, Q x (lastIdx n) = x (lastIdx n)) →
      ∀ y ∈ movingHalfSpace (0 : ℝ),
        horizShift x₀ u (Q y) ≤ horizShift x₀ u (Q (reflectCoord1 0 y)) := by
    intro x₀ Q hx₀ hQ
    let u' : EuclideanSpace ℝ (Fin n) → ℝ := horizShift x₀ u ∘ Q
    have hu' := isPositiveIntegralSolution_comp_horizLIE Q hQ
      (isPositiveIntegralSolution_horizShift hx₀ hu)
    have hcrit0 : movingPlaneCritParam (anisotropicKelvin b u') = 0 :=
      le_antisymm (hnot x₀ Q hx₀ hQ) (movingPlaneCritParam_nonneg _)
    have hle := (le_reflectedFun_at_movingPlaneCritParam hn hb0 hf hu').2
    rw [hcrit0] at hle
    exact le_reflectCoord1_zero_of_anisotropicKelvin_le b hle
  have hu_def := (isPositiveIntegralSolution_def b f u).mp hu
  have hu_sol := (isIntegralEquationSolution_def b f u).mp hu_def.1
  have hvert := eq_vertical_only_of_all_horiz_reflections hn2 hu_sol.1 hsym
  let eₙ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (lastIdx n) (1 : ℝ)
  have hu_eq : ∀ x ∈ closedUpperHalfSpace n, u x = u (x (lastIdx n) • eₙ) := fun x hx ↦
    hvert x hx (x (lastIdx n) • eₙ)
      (by rw [mem_closedUpperHalfSpace_iff]; simp [eₙ, mem_closedUpperHalfSpace_iff.mp hx])
      (by simp [eₙ])
  have hode := isAnisotropicODESolution_of_vertical_only hn hb hf hu
    (uTilde := fun t ↦ u (t • eₙ)) hu_eq
  have hf_ne := exists_ne_zero_of_pos_integral_eq hu_def.2 hu_sol.2.1
    (fun x hx ↦ (hu_sol.2.2 x hx).2)
  exact proposition_3_1_no_positive_ode_solution hn hb hf hf_ne ⟨_, hode⟩

/-- **Case-1 Trigger for the Integral System (Eliminating Case 2)**:
For any positive continuous solution pair $(u, v)$ of the anisotropic integral system (1.2) with
admissible nonlinearities $f, g$ ($n \ge 3$, $b > 1$), there exist a boundary point
$x_0 \in \partial \mathbb{R}^n_+$ and a horizontal orthogonal transformation $Q$ such that the
system moving-plane critical parameter of the Kelvin transforms of
$(x \mapsto u(Q x + x_0), x \mapsto v(Q x + x_0))$ is strictly positive. -/
theorem exists_case1_critical_symmetry_system [NeZero n] (hn : 3 ≤ n) {b : ℝ} (hb : 1 < b)
    {f g : ℝ → ℝ} (hf : IsAdmissibleNonlinearity n b f) (hg : IsAdmissibleNonlinearity n b g)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (huv : IsPositiveIntegralSystemSolution b f g u v) :
    ∃ (x₀ : EuclideanSpace ℝ (Fin n))
      (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)),
      x₀ ∈ boundaryUpperHalfSpace n ∧ (∀ x, Q x (lastIdx n) = x (lastIdx n)) ∧
      0 < systemMovingPlaneCritParam
        (anisotropicKelvin b (fun x ↦ horizShift x₀ u (Q x)))
        (anisotropicKelvin b (fun x ↦ horizShift x₀ v (Q x))) := by
  have hb0 : 0 < b := by linarith
  have hn2 : 2 ≤ n := by omega
  by_contra hnot; push Not at hnot
  have hsym : ∀ (x₀ : EuclideanSpace ℝ (Fin n))
      (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)),
      x₀ ∈ boundaryUpperHalfSpace n → (∀ x, Q x (lastIdx n) = x (lastIdx n)) →
      ∀ y ∈ movingHalfSpace (0 : ℝ),
        horizShift x₀ u (Q y) ≤ horizShift x₀ u (Q (reflectCoord1 0 y)) ∧
        horizShift x₀ v (Q y) ≤ horizShift x₀ v (Q (reflectCoord1 0 y)) := by
    intro x₀ Q hx₀ hQ
    let u' : EuclideanSpace ℝ (Fin n) → ℝ := horizShift x₀ u ∘ Q
    let v' : EuclideanSpace ℝ (Fin n) → ℝ := horizShift x₀ v ∘ Q
    have huv' := isPositiveIntegralSystemSolution_comp_horizLIE Q hQ
      (isPositiveIntegralSystemSolution_horizShift hx₀ huv)
    have hcrit0 :
        systemMovingPlaneCritParam (anisotropicKelvin b u') (anisotropicKelvin b v') = 0 :=
      le_antisymm (hnot x₀ Q hx₀ hQ) (systemMovingPlaneCritParam_nonneg _ _)
    obtain ⟨lam₀, hlam₀_pos, hstart⟩ := lemma_4_2_system_moving_plane_start hn hb0 hf hg huv'
    have huv'_sol := (isIntegralSystemSolution_def b f g u' v').mp
      ((isPositiveIntegralSystemSolution_def b f g u' v').mp huv').1
    have hle := le_reflectedFun_at_systemMovingPlaneCritParam hn2
      (continuousOn_anisotropicKelvin_upperHalfSpace b huv'_sol.1)
      (continuousOn_anisotropicKelvin_upperHalfSpace b huv'_sol.2.1)
      ⟨lam₀, hlam₀_pos.le, fun μ hμ ↦ hstart hμ⟩
    rw [hcrit0] at hle
    exact fun y hy ↦ ⟨le_reflectCoord1_zero_of_anisotropicKelvin_le b
        (fun x hx ↦ (hle x hx).1) y hy,
      le_reflectCoord1_zero_of_anisotropicKelvin_le b (fun x hx ↦ (hle x hx).2) y hy⟩
  have huv_eq := (isPositiveIntegralSystemSolution_def b f g u v).mp huv
  have huv_sys := (isIntegralSystemSolution_def b f g u v).mp huv_eq.1
  have hvert_u := eq_vertical_only_of_all_horiz_reflections hn2 huv_sys.1
    (fun x₀ Q hx₀ hQ y hy ↦ (hsym x₀ Q hx₀ hQ y hy).1)
  have hvert_v := eq_vertical_only_of_all_horiz_reflections hn2 huv_sys.2.1
    (fun x₀ Q hx₀ hQ y hy ↦ (hsym x₀ Q hx₀ hQ y hy).2)
  let eₙ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (lastIdx n) (1 : ℝ)
  have hu_eq : ∀ x ∈ closedUpperHalfSpace n, u x = u (x (lastIdx n) • eₙ) := fun x hx ↦
    hvert_u x hx (x (lastIdx n) • eₙ)
      (by rw [mem_closedUpperHalfSpace_iff]; simp [eₙ, mem_closedUpperHalfSpace_iff.mp hx])
      (by simp [eₙ])
  have hv_eq : ∀ x ∈ closedUpperHalfSpace n, v x = v (x (lastIdx n) • eₙ) := fun x hx ↦
    hvert_v x hx (x (lastIdx n) • eₙ)
      (by rw [mem_closedUpperHalfSpace_iff]; simp [eₙ, mem_closedUpperHalfSpace_iff.mp hx])
      (by simp [eₙ])
  have hode := isAnisotropicODESystemSolution_of_vertical_only hn hb hf hg huv
    (uTilde := fun t ↦ u (t • eₙ)) (vTilde := fun t ↦ v (t • eₙ)) hu_eq hv_eq
  have hf_ne := exists_ne_zero_of_pos_integral_eq (fun x hx ↦ (huv_eq.2 x hx).1)
    (fun x hx ↦ (huv_sys.2.2.1 x hx).2) (fun x hx ↦ (huv_sys.2.2.2.1 x hx).2)
  have hg_ne := exists_ne_zero_of_pos_integral_eq (fun x hx ↦ (huv_eq.2 x hx).2)
    (fun x hx ↦ (huv_sys.2.2.1 x hx).1) (fun x hx ↦ (huv_sys.2.2.2.2 x hx).2)
  exact no_positive_ode_system_solution hn hb hf hg hf_ne hg_ne ⟨_, _, hode⟩

end Papers.arxiv_2107_03902
