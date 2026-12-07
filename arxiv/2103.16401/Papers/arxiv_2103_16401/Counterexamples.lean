module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pertti Mattila, "Parabolic rectifiability,
   tangent planes and tangent measures", arXiv:2103.16401, https://arxiv.org/abs/2103.16401.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16401.VerticalGraphCounterexamples

/-!
# Counterexamples for Approximate Tangent Cones, Tangent Measures, and Parabolic Differentiability

This module re-exports `HorizontalGraphCounterexamples` and `VerticalGraphCounterexamples`, and
formalizes counterexamples and standing-hypothesis non-vacuity witnesses under standard Lean axioms
for the remaining three statement discrepancies in Pertti Mattila, *Parabolic rectifiability,
tangent planes and tangent measures* (`arXiv:2103.16401v4`), documented in
`README.md#formalization-notes`:

1. **Section 4 AD-$m$-regular approximate tangent cone remark (`main.tex:408`)**:
   * `ParabolicSpace.isADRegular_and_approxTangent_sdiff_cone_nonempty`,
   * `ParabolicSpace.not_forall_adRegular_approxTangent_sdiff_cone_eq_empty`.
2. **Theorem 4.5 (`\label{M2}`, `main.tex:466–472`), implication `(2) ⇒ (1)`**:
   * `ParabolicSpace.tangentMeasures_volume_eq_ray`,
   * `ParabolicSpace.exists_radon_uniqueTangent_not_ae_isFlatMeasure`,
   * `ParabolicSpace.tangentMeasures_dirac_zero_not_isFlatMeasure`.
3. **Definition 5.1 (`\label{paradiff}`, `main.tex:606–612`) and Lemma 5.4 (`\label{difflm}`,
   `main.tex:717–719`)**:
   * `ParabolicSpace.HasUnrestrictedParabolicDerivWithinAt`,
   * `ParabolicSpace.exists_unrestrictedParabolicDeriv_not_isLGRectifiable`.

## Formalization notes

See `README.md#formalization-notes` for full citations and repaired counterparts.
-/

public section

namespace Papers.arxiv_2103_16401

open Filter Function LinearMap MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology RealInnerProductSpace

namespace ParabolicSpace

noncomputable section

/-! ### 1. Section 4 AD-$m$-Regular Approximate Tangent Cone Remark (`main.tex:408`) -/

section ADRegularConeCounterexample

private lemma hausdorffMeasure_singleton_zero_of_pos {n k : ℕ} (hk : 1 ≤ k)
    (a : ParabolicSpace n) : μH[(k : ℝ)] ({a} : Set (ParabolicSpace n)) = 0 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hle := ((LipschitzWith.const a).lipschitzOnWith
    (s := ({0} : Set ℝ))).hausdorffMeasure_image_le hk_pos.le
  rwa [show (fun _ : ℝ ↦ a) '' ({0} : Set ℝ) = {a} by simp,
    ENNReal.coe_zero, ENNReal.zero_rpow_of_pos hk_pos, zero_mul, nonpos_iff_eq_zero] at hle

/-- **Counterexample on any homogeneous $m$-plane $V \in P(n, m)$ to the unpunctured cone equation
in `main.tex:408`**: the plane $E = V$ is AD-$m$-regular and admits $V$ as an approximate tangent
$m$-plane at $0 \in E$, yet $((V \cap B(0, r)) \setminus X(0, V, s))$ contains $0$ and is nonempty
for every $s \in (0, 1)$ and $r > 0$. -/
theorem isADRegular_and_approxTangent_sdiff_cone_nonempty {n m : ℕ}
    {V : Submodule ℝ (ParabolicSpace n)} (hV : IsHomogeneousPlane n m V) :
    IsADRegular (m : ℝ) (V : Set (ParabolicSpace n)) ∧
      IsParabolicApproxTangentPlaneAt n m (V : Set (ParabolicSpace n)) 0 V ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ r > (0 : ℝ),
        (((V : Set (ParabolicSpace n)) ∩ closedBall 0 r) \ parabolicCone 0 V s).Nonempty := by
  have hm1 : 1 ≤ m := hV.bounds.1
  have hc₀ : 0 < planeBallConst V m := planeBallConst_pos hV
  have had : IsADRegular (m : ℝ) (V : Set (ParabolicSpace n)) := by
    refine isADRegular_iff.2 ⟨planeBallConst V m / 2, 2 * planeBallConst V m,
      half_pos hc₀, by linarith, fun p hp r hr _ ↦ ?_⟩
    rw [hausdorffMeasure_inter_closedBall_eq hV hp hr, Real.rpow_natCast]
    have hr_pos : 0 < r ^ m := pow_pos hr m
    exact ⟨ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hr_pos.le),
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hr_pos.le)⟩
  have htan : IsParabolicApproxTangentPlaneAt n m (V : Set (ParabolicSpace n)) 0 V := by
    refine isParabolicApproxTangentPlaneAt_iff.2 ⟨hV, fun s hs ↦ ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (_ : 0 < r)
    have hsub : (((V : Set (ParabolicSpace n)) ∩ closedBall 0 r) \ parabolicCone 0 V s) ⊆
        {0} := by
      rintro q ⟨⟨hqV, _⟩, hqC⟩
      by_contra hq0
      have hpr0 : proj (orthCompl V) (q - 0) = 0 := by
        rw [sub_zero]
        exact proj_eq_zero_iff.2 (by rwa [orthCompl_orthCompl])
      have hc : q ∈ parabolicCone 0 V s := by
        rw [mem_parabolicCone, hpr0, homNorm_zero, sub_zero]
        exact mul_pos hs (homNorm_pos.2 hq0)
      exact hqC hc
    have h0 := measure_mono_null hsub (hausdorffMeasure_singleton_zero_of_pos hm1 0)
    simp [h0]
  refine ⟨had, htan, fun s _ r hr ↦ ⟨0, ⟨⟨V.zero_mem, mem_closedBall_self hr.le⟩, ?_⟩⟩⟩
  rw [mem_parabolicCone, sub_self, map_zero, homNorm_zero, mul_zero]
  exact lt_irrefl 0

/-- **Explicit universal disproof of the unpunctured AD-$m$-regular cone equivalence in
`main.tex:408`** across all non-vacuous dimensions $1 \le n$ and $1 \le m \le n + 1$ (with
standing-hypothesis non-vacuity witnessed by `exists_isHomogeneousPlane`). -/
theorem not_forall_adRegular_approxTangent_sdiff_cone_eq_empty {n m : ℕ}
    (hn : 1 ≤ n) (hm1 : 1 ≤ m) (hmn1 : m ≤ n + 1) :
    (∃ V : Submodule ℝ (ParabolicSpace n), IsHomogeneousPlane n m V) ∧
      ¬ (∀ (E : Set (ParabolicSpace n)) (a : ParabolicSpace n)
          (V : Submodule ℝ (ParabolicSpace n)),
        IsADRegular (m : ℝ) E → IsHomogeneousPlane n m V →
          (IsParabolicApproxTangentPlaneAt n m E a V ↔
            ∀ s : ℝ, 0 < s → s < 1 →
              ∃ r : ℝ, 0 < r ∧ (E ∩ closedBall a r) \ parabolicCone a V s = ∅)) := by
  obtain ⟨V, hV⟩ := exists_isHomogeneousPlane hn hm1 hmn1
  refine ⟨⟨V, hV⟩, fun hall ↦ ?_⟩
  obtain ⟨had, htan, hne⟩ := isADRegular_and_approxTangent_sdiff_cone_nonempty hV
  obtain ⟨r, hr, hemp⟩ := (hall V 0 V had hV).1 htan (1 / 2) (by norm_num) (by norm_num)
  exact (hne (1 / 2) ⟨by norm_num, by norm_num⟩ r hr).ne_empty hemp

end ADRegularConeCounterexample

/-! ### 2. Theorem 4.5 (`\label{M2}`, `main.tex:466–472`), Implication `(2) ⇒ (1)` -/

section UniqueTangentMeasureCounterexample

private lemma map_blowUp_volume {n : ℕ} (a : ParabolicSpace n) {r : ℝ} (hr : 0 < r) :
    Measure.map (blowUp a r) (volume : Measure (ParabolicSpace n)) =
      ((r ^ (n + 2)).toNNReal : ℝ≥0) • volume := by
  have hcomp : blowUp a r = dilate r⁻¹ ∘ fun p : ParabolicSpace n ↦ -a + p := by
    ext p : 1; simp [blowUp_def, sub_eq_neg_add]
  have hm_add : Measurable (fun p : ParabolicSpace n ↦ -a + p) := by fun_prop
  have htr : Measure.map (fun p : ParabolicSpace n ↦ -a + p)
      (volume : Measure (ParabolicSpace n)) = volume :=
    Measure.ext fun s hs ↦ by
      rw [Measure.map_apply hm_add hs, measure_preimage_add]
  rw [hcomp, ← Measure.map_map (continuous_dilate r⁻¹).measurable hm_add, htr,
    map_dilate_volume (inv_pos.2 hr)]
  have hrpow : (r⁻¹) ^ (-(n + 2 : ℝ)) = r ^ (n + 2) := by
    rw [Real.inv_rpow hr.le, Real.rpow_neg hr.le, inv_inv]
    exact_mod_cast Real.rpow_natCast r (n + 2)
  rw [hrpow, ENNReal.smul_def, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ (pow_nonneg hr.le _)]

/-- At every point $a \in \mathbb{P}^n$, the tangent measure cone of ambient Lebesgue measure
`volume` is the single open ray $\{c \cdot \mathrm{volume} : 0 < c < \infty\}$. -/
theorem tangentMeasures_volume_eq_ray (n : ℕ) (a : ParabolicSpace n) :
    tangentMeasures (volume : Measure (ParabolicSpace n)) a =
      {σ | ∃ c : ℝ≥0, 0 < c ∧ σ = c • volume} := by
  have hvol_ne : (volume : Measure (ParabolicSpace n)) ≠ 0 := fun h0 ↦
    (volume_closedBall_zero_one_pos n).ne' (by simp [h0])
  ext ν; constructor
  · rintro ⟨hν0, hνloc, cs, rs, hcs, hrs, _, hv⟩
    have : IsLocallyFiniteMeasure ν := hνloc
    obtain ⟨χ, hχK, hχc, _, hχr⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      (isCompact_closedBall (0 : ParabolicSpace n) 1) isOpen_ball
      (closedBall_subset_ball (by norm_num : (1 : ℝ) < 2))
    let φ : C_c(ParabolicSpace n, ℝ) := ⟨χ, hχc⟩
    have hI_pos : 0 < ∫ p, φ p ∂(volume : Measure (ParabolicSpace n)) := by
      have hle := (φ.integrable (μ := (volume : Measure (ParabolicSpace n)))).measure_le_integral
        (ae_of_all _ fun p ↦ (hχr p).1) fun p hp ↦ (hχK hp).ge
      have hpos := (volume_closedBall_zero_one_pos n).trans_le hle
      exact ENNReal.ofReal_pos.1 hpos
    let ds : ℕ → ℝ≥0 := fun i ↦ cs i * (rs i ^ (n + 2)).toNNReal
    have hmeas_eq : ∀ i, cs i • Measure.map (blowUp a (rs i)) volume = ds i • volume := fun i ↦ by
      rw [map_blowUp_volume a (hrs i), smul_smul]
    have hv_φ : Tendsto (fun i ↦ (ds i : ℝ) * ∫ p, φ p ∂volume) atTop (𝓝 (∫ p, φ p ∂ν)) :=
      (hv φ).congr fun i ↦ by
        dsimp only
        rw [hmeas_eq i, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
    let d_lim : ℝ := (∫ p, φ p ∂ν) / (∫ p, φ p ∂volume)
    have hds_lim : Tendsto (fun i ↦ (ds i : ℝ)) atTop (𝓝 d_lim) := by
      have hmul := hv_φ.mul_const (∫ p, φ p ∂(volume : Measure (ParabolicSpace n)))⁻¹
      refine hmul.congr fun i ↦ ?_
      field_simp [hI_pos.ne']
    have hd_nonneg : 0 ≤ d_lim :=
      ge_of_tendsto' hds_lim fun i ↦ NNReal.coe_nonneg (ds i)
    have hds_nn : Tendsto ds atTop (𝓝 d_lim.toNNReal) := by
      rw [← NNReal.tendsto_coe]
      simpa [Real.coe_toNNReal d_lim hd_nonneg] using hds_lim
    have hv_lim : TendstoVague atTop (fun i ↦ cs i • Measure.map (blowUp a (rs i)) volume)
        (d_lim.toNNReal • volume) := by
      refine fun f ↦ ((tendstoVague_const atTop volume).smul hds_nn f).congr fun i ↦ ?_
      dsimp only; rw [hmeas_eq i]
    have hν_eq : ν = d_lim.toNNReal • volume := hv.unique hv_lim
    have hd_pos : 0 < d_lim.toNNReal :=
      pos_iff_ne_zero.2 fun h0 ↦ hν0 (by rw [hν_eq, h0, zero_smul])
    exact ⟨d_lim.toNNReal, hd_pos, hν_eq⟩
  · rintro ⟨c, hc, rfl⟩
    have hc_ne : c • (volume : Measure (ParabolicSpace n)) ≠ 0 := fun h0 ↦
      (ENNReal.mul_pos (ENNReal.coe_pos.2 hc).ne' (volume_closedBall_zero_one_pos n).ne').ne' <| by
        have h := congr_arg (fun m : Measure _ ↦ m (closedBall 0 1)) h0
        rwa [smul_apply, ENNReal.smul_def, smul_eq_mul, FunLike.coe_zero, Pi.zero_apply] at h
    let rs : ℕ → ℝ := fun i ↦ ((i : ℝ) + 1)⁻¹
    have hrs_pos : ∀ i, 0 < rs i := fun i ↦ by dsimp [rs]; positivity
    let cs : ℕ → ℝ≥0 := fun i ↦ c * ((rs i ^ (n + 2)).toNNReal)⁻¹
    have hcs_pos : ∀ i, 0 < cs i := fun i ↦
      mul_pos hc (inv_pos.2 (Real.toNNReal_pos.2 (pow_pos (hrs_pos i) _)))
    have hrs0 : Tendsto rs atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine ⟨hc_ne, inferInstance, cs, rs, hcs_pos, hrs_pos, hrs0, fun f ↦ ?_⟩
    refine tendsto_const_nhds.congr fun i ↦ ?_
    have hcan : cs i • Measure.map (blowUp a (rs i)) volume = c • volume := by
      rw [map_blowUp_volume a (hrs_pos i), smul_smul]
      dsimp [cs]
      have hpos : (rs i ^ (n + 2)).toNNReal ≠ 0 :=
        (Real.toNNReal_pos.2 (pow_pos (hrs_pos i) _)).ne'
      rw [mul_assoc, inv_mul_cancel₀ hpos, mul_one]
    dsimp only; rw [hcan]

private lemma not_isFlatMeasure_smul_volume {n m : ℕ} (hmn1 : m ≤ n + 1)
    {c : ℝ≥0} (hc : 0 < c) :
    ¬ IsFlatMeasure n m (c • (volume : Measure (ParabolicSpace n))) := by
  rintro ⟨V, hV, c', _, heq⟩
  have h1 := congr_arg (fun μ : Measure (ParabolicSpace n) ↦ μ (closedBall 0 1)) heq
  have h2 := congr_arg (fun μ : Measure (ParabolicSpace n) ↦ μ (closedBall 0 2)) heq
  simp only [smul_apply, ENNReal.smul_def, smul_eq_mul,
    Measure.restrict_apply measurableSet_closedBall] at h1 h2
  rw [inter_comm (closedBall 0 1), hausdorffMeasure_inter_closedBall_eq hV V.zero_mem one_pos,
    one_pow, mul_one] at h1
  rw [inter_comm (closedBall 0 2), hausdorffMeasure_inter_closedBall_eq hV V.zero_mem two_pos,
    ENNReal.ofReal_mul (planeBallConst_pos hV).le, ENNReal.ofReal_pow zero_le_two,
    ENNReal.ofReal_ofNat, ← mul_assoc, ← h1] at h2
  rw [volume_closedBall_eq 0 two_pos.le, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    at h2
  have hlhs : (c : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (n + 2) *
      volume (closedBall (0 : ParabolicSpace n) 1)) =
      ((c : ℝ≥0∞) * volume (closedBall (0 : ParabolicSpace n) 1)) * (2 : ℝ≥0∞) ^ (n + 2) := by
    ring
  rw [hlhs] at h2
  have hfac_ne0 : (c : ℝ≥0∞) * volume (closedBall (0 : ParabolicSpace n) 1) ≠ 0 :=
    mul_ne_zero (ENNReal.coe_pos.2 hc).ne' (volume_closedBall_zero_one_pos n).ne'
  have hfac_top : (c : ℝ≥0∞) * volume (closedBall (0 : ParabolicSpace n) 1) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (volume_closedBall_zero_one_lt_top n).ne
  have hpow_eq : (2 : ℝ≥0∞) ^ (n + 2) = (2 : ℝ≥0∞) ^ m :=
    (ENNReal.mul_right_inj hfac_ne0 hfac_top).1 h2
  have hpow_lt : (2 : ℝ) ^ m < (2 : ℝ) ^ (n + 2) :=
    pow_lt_pow_right₀ one_lt_two (by omega)
  have henn_eq : ENNReal.ofReal ((2 : ℝ) ^ (n + 2)) = ENNReal.ofReal ((2 : ℝ) ^ m) := by
    simpa [ENNReal.ofReal_pow zero_le_two] using hpow_eq
  exact hpow_lt.ne ((ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).1 henn_eq).symm

/-- **Non-atomic finite Radon measure counterexample to Theorem 4.5 (`\label{M2}`,
`main.tex:466–472`), implication `(2) ⇒ (1)`**: for all $n \ge 0$ and $1 \le m \le n + 1$,
$\mu = \mathrm{volume} \mathbin{\llcorner} \overline{B}(0, 1)$ is a nonzero non-atomic finite Radon
measure on $\mathbb{P}^n$ having a unique tangent measure at $\mu$-almost every point, yet at no
point where `tangentMeasures μ a = tangentMeasures volume a` does `tangentMeasures μ a` contain an
$m$-flat measure (so `(1)` fails). -/
theorem exists_radon_uniqueTangent_not_ae_isFlatMeasure (n : ℕ) {m : ℕ}
    (_hm1 : 1 ≤ m) (hmn1 : m ≤ n + 1) :
    ∃ μ : Measure (ParabolicSpace n),
      IsFiniteMeasure μ ∧ IsLocallyFiniteMeasure μ ∧ μ ≠ 0 ∧ NullSingletonClass μ ∧
      (∀ᵐ a ∂μ, HasUniqueTangentMeasure μ a) ∧
      ¬ (∀ᵐ a ∂μ, ∃ ν : Measure (ParabolicSpace n), IsFlatMeasure n m ν ∧
        tangentMeasures μ a = {σ | ∃ c : ℝ≥0, 0 < c ∧ σ = c • ν}) := by
  let B : Set (ParabolicSpace n) := closedBall 0 1
  let μ : Measure (ParabolicSpace n) := (volume : Measure (ParabolicSpace n)).restrict B
  have hμ_fin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_closedBall_zero_one_lt_top n⟩
  have hμ_loc : IsLocallyFiniteMeasure μ := inferInstance
  have hμ_ne : μ ≠ 0 := fun h0 ↦
    (volume_closedBall_zero_one_pos n).ne'
      (by simpa [μ, B] using congr_arg (fun m : Measure _ ↦ m univ) h0)
  have hμ_atoms : NullSingletonClass μ :=
    ⟨fun x ↦ le_antisymm ((Measure.restrict_apply_le B {x}).trans_eq <|
      by rw [← closedBall_zero, volume_closedBall_eq x le_rfl, zero_pow (by positivity),
          ENNReal.ofReal_zero, zero_mul]) zero_le⟩
  have hae_tan : ∀ᵐ a ∂μ, tangentMeasures μ a =
      {σ | ∃ c : ℝ≥0, 0 < c ∧ σ = c • volume} := by
    filter_upwards [ae_tangentMeasures_eq_of_absolutelyContinuous
      (Measure.absolutelyContinuous_of_le (Measure.restrict_le_self (μ := volume) (s := B)))]
      with a ha
    rw [ha, tangentMeasures_volume_eq_ray n a]
  have hvol_ne : (volume : Measure (ParabolicSpace n)) ≠ 0 := fun h0 ↦
    (volume_closedBall_zero_one_pos n).ne' (by simp [h0])
  have hae_uniq : ∀ᵐ a ∂μ, HasUniqueTangentMeasure μ a := by
    filter_upwards [hae_tan] with a ha
    exact ⟨volume, hvol_ne, inferInstance, ha⟩
  have hnot_flat : ¬ (∀ᵐ a ∂μ, ∃ ν : Measure (ParabolicSpace n), IsFlatMeasure n m ν ∧
      tangentMeasures μ a = {σ | ∃ c : ℝ≥0, 0 < c ∧ σ = c • ν}) := by
    intro hae_flat
    have hfalse : ∀ᵐ _a ∂μ, False := by
      filter_upwards [hae_tan, hae_flat] with a hvol_ray ⟨ν, hflat, hν_ray⟩
      have hν_mem : ν ∈ tangentMeasures μ a := by
        rw [hν_ray]; exact ⟨1, one_pos, (one_smul _ _).symm⟩
      rw [hvol_ray] at hν_mem
      obtain ⟨c, hc, rfl⟩ := hν_mem
      exact not_isFlatMeasure_smul_volume hmn1 hc hflat
    rw [ae_iff] at hfalse
    have huniv : ({_a : ParabolicSpace n | ¬ False}) = univ := by ext; simp
    rw [huniv] at hfalse
    exact hμ_ne (Measure.measure_univ_eq_zero.1 hfalse)
  exact ⟨μ, hμ_fin, hμ_loc, hμ_ne, hμ_atoms, hae_uniq, hnot_flat⟩

private lemma map_blowUp_zero_dirac {n : ℕ} (r : ℝ) :
    Measure.map (blowUp (0 : ParabolicSpace n) r) (Measure.dirac 0) = Measure.dirac 0 :=
  Measure.ext fun s hs ↦ by
    rw [Measure.map_apply (continuous_blowUp 0 r).measurable hs,
      Measure.dirac_apply' 0 ((continuous_blowUp 0 r).measurable hs),
      Measure.dirac_apply' 0 hs]
    by_cases h0 : (0 : ParabolicSpace n) ∈ s <;> simp [h0, blowUp_self]

/-- **Atomic Dirac measure counterexample to Theorem 4.5 (`\label{M2}`, `main.tex:466–472`),
implication `(2) ⇒ (1)`**: for $\mu = \delta_0$ on $\mathbb{P}^n$ and $1 \le m \le n + 1$,
$\mu$ has a unique tangent measure $\mu$-almost everywhere (`Tan(δ₀, 0) = {c • δ₀ : c > 0}`), yet
admits no $m$-flat tangent measure ray $\mu$-almost everywhere. -/
theorem tangentMeasures_dirac_zero_not_isFlatMeasure (n : ℕ) {m : ℕ}
    (hm1 : 1 ≤ m) :
    let μ : Measure (ParabolicSpace n) := Measure.dirac 0
    IsFiniteMeasure μ ∧ μ ≠ 0 ∧
      (∀ᵐ a ∂μ, HasUniqueTangentMeasure μ a) ∧
      ¬ (∀ᵐ a ∂μ, ∃ ν : Measure (ParabolicSpace n), IsFlatMeasure n m ν ∧
        tangentMeasures μ a = {σ | ∃ c : ℝ≥0, 0 < c ∧ σ = c • ν}) := by
  intro μ
  have hμ_ne : μ ≠ 0 := Measure.dirac_ne_zero
  have hray : tangentMeasures μ 0 = {σ | ∃ c : ℝ≥0, 0 < c ∧ σ = c • μ} := by
    ext ν; constructor
    · rintro ⟨hν0, hνloc, cs, rs, _, hrs, _, hv⟩
      have : IsLocallyFiniteMeasure ν := hνloc
      obtain ⟨χ, hχK, hχc, _, _⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
        (isCompact_closedBall (0 : ParabolicSpace n) 1) isOpen_ball
        (closedBall_subset_ball (by norm_num : (1 : ℝ) < 2))
      let φ : C_c(ParabolicSpace n, ℝ) := ⟨χ, hχc⟩
      have hφ0 : φ 0 = 1 := hχK (mem_closedBall_self zero_le_one)
      have hmap : ∀ i, Measure.map (blowUp (0 : ParabolicSpace n) (rs i)) μ = μ :=
        fun i ↦ map_blowUp_zero_dirac (rs i)
      have hv_φ : Tendsto (fun i ↦ (cs i : ℝ)) atTop (𝓝 (∫ p, φ p ∂ν)) :=
        (hv φ).congr fun i ↦ by
          dsimp only
          rw [hmap i, integral_smul_nnreal_measure, integral_dirac, hφ0, NNReal.smul_def,
            smul_eq_mul, mul_one]
      let d_lim : ℝ := ∫ p, φ p ∂ν
      have hd_nn : 0 ≤ d_lim := ge_of_tendsto' hv_φ fun i ↦ NNReal.coe_nonneg (cs i)
      have hcs_nn : Tendsto cs atTop (𝓝 d_lim.toNNReal) := by
        rw [← NNReal.tendsto_coe]
        simpa [Real.coe_toNNReal d_lim hd_nn] using hv_φ
      have hv_lim : TendstoVague atTop (fun i ↦ cs i • Measure.map (blowUp 0 (rs i)) μ)
          (d_lim.toNNReal • μ) := fun f ↦
        ((tendstoVague_const atTop μ).smul hcs_nn f).congr fun i ↦ by dsimp only; rw [hmap i]
      have hν_eq : ν = d_lim.toNNReal • μ := hv.unique hv_lim
      have hd_pos : 0 < d_lim.toNNReal :=
        pos_iff_ne_zero.2 fun h0 ↦ hν0 (by rw [hν_eq, h0, zero_smul])
      exact ⟨d_lim.toNNReal, hd_pos, hν_eq⟩
    · rintro ⟨c, hc, rfl⟩
      have hc_ne : c • μ ≠ 0 := fun h0 ↦ (ENNReal.coe_pos.2 hc).ne' <| by
        have h := congr_arg (fun m : Measure _ ↦ m {0}) h0
        rw [smul_apply, ENNReal.smul_def, smul_eq_mul, FunLike.coe_zero, Pi.zero_apply] at h
        dsimp [μ] at h
        rwa [Measure.dirac_apply' 0 (measurableSet_singleton 0),
          indicator_of_mem (mem_singleton 0), Pi.one_apply, mul_one] at h
      let rs : ℕ → ℝ := fun i ↦ ((i : ℝ) + 1)⁻¹
      have hrs0 : Tendsto rs atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine ⟨hc_ne, inferInstance, fun _ ↦ c, rs, fun _ ↦ hc,
        fun i ↦ by dsimp [rs]; positivity, hrs0, fun f ↦ tendsto_const_nhds.congr fun i ↦ ?_⟩
      dsimp only [μ]
      rw [map_blowUp_zero_dirac]
  have hae_uniq : ∀ᵐ a ∂μ, HasUniqueTangentMeasure μ a := by
    rw [ae_iff]
    have hc0 : μ (({0} : Set (ParabolicSpace n))ᶜ) = 0 := by
      dsimp [μ]
      rw [Measure.dirac_apply' 0 (measurableSet_singleton 0).compl,
        indicator_of_notMem (notMem_compl_iff.2 (mem_singleton 0))]
    have hsub_c : {a | ¬ HasUniqueTangentMeasure μ a} ⊆ ({0} : Set (ParabolicSpace n))ᶜ :=
      fun a ha h0 ↦ ha (by rw [mem_singleton_iff.1 h0]; exact ⟨μ, hμ_ne, inferInstance, hray⟩)
    exact measure_mono_null hsub_c hc0
  refine ⟨inferInstance, hμ_ne, hae_uniq, fun hae_flat ↦ ?_⟩
  have h0_flat : ∃ ν : Measure (ParabolicSpace n), IsFlatMeasure n m ν ∧
      tangentMeasures μ 0 = {σ | ∃ c : ℝ≥0, 0 < c ∧ σ = c • ν} := by
    have hmem : ({0} : Set (ParabolicSpace n))ᶜ ∉ ae μ := fun h ↦ by
      rw [mem_ae_iff, compl_compl] at h
      dsimp [μ] at h
      rw [Measure.dirac_apply' 0 (measurableSet_singleton 0),
        indicator_of_mem (mem_singleton 0), Pi.one_apply] at h
      exact one_ne_zero h
    by_contra hnot
    refine hmem ?_
    filter_upwards [hae_flat] with a ha h_in
    rw [mem_singleton_iff.1 h_in] at ha
    exact hnot ha
  obtain ⟨ν, ⟨V, _, c', _, hν_eq⟩, hν_ray⟩ := h0_flat
  have hν_mem : ν ∈ tangentMeasures μ 0 := by rw [hν_ray]; exact ⟨1, one_pos, (one_smul _ _).symm⟩
  rw [hray] at hν_mem
  obtain ⟨c, hc, hc_eq⟩ := hν_mem
  have h1 := congr_arg (fun m : Measure (ParabolicSpace n) ↦ m {0}) (hc_eq.symm.trans hν_eq)
  dsimp only [μ] at h1
  rw [smul_apply, smul_apply, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' (0 : ParabolicSpace n) (measurableSet_singleton 0),
    indicator_of_mem (mem_singleton (0 : ParabolicSpace n)), Pi.one_apply, mul_one,
    Measure.restrict_apply (measurableSet_singleton (0 : ParabolicSpace n))] at h1
  have hle0 : μH[(m : ℝ)] ({0} ∩ (V : Set (ParabolicSpace n))) = 0 :=
    measure_mono_null inter_subset_left (hausdorffMeasure_singleton_zero_of_pos hm1 0)
  rw [hle0, mul_zero] at h1
  exact (ENNReal.coe_pos.2 hc).ne' h1

end UniqueTangentMeasureCounterexample

/-! ### 3. Definition 5.1 (`\label{paradiff}`, `main.tex:606–612`) and Lemma 5.4 (`\label{difflm}`,
    `main.tex:717–719`) Unrestricted Linear Differential Counterexample -/

section UnrestrictedParabolicDerivCounterexample

/-- The literal unrestricted differentiability predicate of Definition 5.1 (`\label{paradiff}`,
`main.tex:606–612`), allowing an arbitrary linear map $\Lambda : V \cap H \to V^\perp$ rather than a
homogeneous map taking values in $V^\perp \cap H$. -/
def HasUnrestrictedParabolicDerivWithinAt {n : ℕ} (V : Submodule ℝ (ParabolicSpace n))
    (g : ParabolicSpace n → ParabolicSpace n) (A : Set (ParabolicSpace n))
    (Λ : spatialSubmodule V →ₗ[ℝ] orthCompl V) (p : ParabolicSpace n) : Prop :=
  Tendsto (fun q : ParabolicSpace n ↦
    (g q - g p - (Λ ((spatialSubmodule V).orthogonalProjectionOnto (q - p).x)).1).homNorm /
      (q - p).homNorm) (𝓝[A \ {p}] p) (𝓝 0)

theorem hasUnrestrictedParabolicDerivWithinAt_def {n : ℕ} (V : Submodule ℝ (ParabolicSpace n))
    (g : ParabolicSpace n → ParabolicSpace n) (A : Set (ParabolicSpace n))
    (Λ : spatialSubmodule V →ₗ[ℝ] orthCompl V) (p : ParabolicSpace n) :
    HasUnrestrictedParabolicDerivWithinAt V g A Λ p =
      Tendsto (fun q : ParabolicSpace n ↦
        (g q - g p - (Λ ((spatialSubmodule V).orthogonalProjectionOnto (q - p).x)).1).homNorm /
          (q - p).homNorm) (𝓝[A \ {p}] p) (𝓝 0) := by rfl

@[simp, grind =]
theorem hasUnrestrictedParabolicDerivWithinAt_iff {n : ℕ} {V : Submodule ℝ (ParabolicSpace n)}
    {g : ParabolicSpace n → ParabolicSpace n} {A : Set (ParabolicSpace n)}
    {Λ : spatialSubmodule V →ₗ[ℝ] orthCompl V} {p : ParabolicSpace n} :
    HasUnrestrictedParabolicDerivWithinAt V g A Λ p ↔
      Tendsto (fun q : ParabolicSpace n ↦
        (g q - g p - (Λ ((spatialSubmodule V).orthogonalProjectionOnto (q - p).x)).1).homNorm /
          (q - p).homNorm) (𝓝[A \ {p}] p) (𝓝 0) := by rfl

private lemma volume_image_t_eq_zero_of_hausdorffMeasure_one_eq_zero {n : ℕ}
    {E : Set (ParabolicSpace n)} (hE : μH[(1 : ℝ)] E = 0) :
    volume (ParabolicSpace.t '' E) = 0 := by
  have hdim : dimH E ≤ ((1 : ℝ≥0) : ℝ≥0∞) :=
    dimH_le_of_hausdorffMeasure_ne_top (by simp [hE])
  have hE2 : μH[(2 : ℝ)] E = 0 := by
    have hlt : dimH E < ((2 : ℝ≥0) : ℝ≥0∞) :=
      hdim.trans_lt (ENNReal.coe_lt_coe.2 one_lt_two)
    simpa using hausdorffMeasure_of_dimH_lt hlt
  have hhold : HolderWith 1 2 (ParabolicSpace.t : ParabolicSpace n → ℝ) := fun p q ↦ by
    rw [edist_dist, edist_dist, Real.dist_eq, dist_eq, NNReal.coe_ofNat, ENNReal.rpow_two,
      ENNReal.coe_one, one_mul, ← ENNReal.ofReal_pow (homNorm_nonneg _) 2]
    exact ENNReal.ofReal_le_ofReal (sub_t p q ▸ abs_t_le_homNorm_sq (p - q))
  have hle := (hhold.holderOnWith E).hausdorffMeasure_image_le
    (by positivity : (0 : ℝ≥0) < 2) zero_le_one
  rw [MeasureTheory.hausdorffMeasure_real, ENNReal.coe_one, ENNReal.one_rpow, one_mul,
    NNReal.coe_ofNat, mul_one, hE2, nonpos_iff_eq_zero] at hle
  exact hle

/-- **Counterexample to Lemma 5.4 (`\label{difflm}`, `main.tex:717–719`) under unrestricted linear
maps $\Lambda : V \cap H \to V^\perp$ (`main.tex:606–612`)**: in $\mathbb{P}^1$ ($n = 1, m = 1$),
for $V = H \in H(1, 1)$ and the compact segment $A = [0, 1] \times \{0\} \subseteq V$, the affine
map $g(x, 0) = (0, x) \in V^\perp$ satisfies `HasUnrestrictedParabolicDerivWithinAt` at every point
of $A$ with constant linear map $\Lambda(u, 0) = (0, u)$, yet $G_g$ is not LG $1$-rectifiable. -/
theorem exists_unrestrictedParabolicDeriv_not_isLGRectifiable :
    ∃ (V : Submodule ℝ (ParabolicSpace 1)) (A : Set (ParabolicSpace 1))
      (g : ParabolicSpace 1 → ParabolicSpace 1)
      (Λ : spatialSubmodule V →ₗ[ℝ] orthCompl V),
      IsHorizontalPlane 1 1 V ∧
      IsCompact A ∧
      A ⊆ (V : Set (ParabolicSpace 1)) ∧
      (∀ p ∈ A, g p ∈ orthCompl V) ∧
      (∀ p ∈ A, HasUnrestrictedParabolicDerivWithinAt V g A Λ p) ∧
      ¬ IsLGRectifiable 1 1 (parabolicGraph A g) := by
  let V : Submodule ℝ (ParabolicSpace 1) := horizontalHyperplane 1
  have hhV : IsHorizontalPlane 1 1 V :=
    isHorizontalPlane_iff.2 ⟨le_rfl, le_rfl, le_rfl, finrank_horizontalHyperplane 1⟩
  let vec1 (y : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ y)
  have hcont_vec1 : Continuous vec1 :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)
  let A : Set (ParabolicSpace 1) := (fun y : ℝ ↦ inlLM 1 (vec1 y)) '' Icc (0 : ℝ) 1
  have hA_comp : IsCompact A :=
    isCompact_Icc.image ((inlLM 1).continuous_of_finiteDimensional.comp hcont_vec1)
  have hAV : A ⊆ (V : Set (ParabolicSpace 1)) := by
    rintro _ ⟨y, _, rfl⟩; exact inlLM_mem_horizontalHyperplane _
  have horth_eq : orthCompl V = verticalAxis 1 := orthCompl_horizontalHyperplane
  let g : ParabolicSpace 1 → ParabolicSpace 1 := fun p ↦ inrLM 1 (p.x.ofLp 0)
  have hgO : ∀ p ∈ A, g p ∈ orthCompl V := fun p _ ↦ by
    rw [horth_eq]; exact inrLM_mem_verticalAxis _
  have hspV_top : spatialSubmodule V = ⊤ :=
    Submodule.eq_top_iff'.2 fun u ↦ mem_spatialSubmodule.2 (inlLM_mem_horizontalHyperplane u)
  let Λ : spatialSubmodule V →ₗ[ℝ] orthCompl V :=
    { toFun := fun u ↦ ⟨inrLM 1 (u.1.ofLp 0), horth_eq ▸ inrLM_mem_verticalAxis _⟩
      map_add' := fun u v ↦ Subtype.ext (by ext <;> simp)
      map_smul' := fun c u ↦ Subtype.ext (by ext <;> simp) }
  have hderiv : ∀ p ∈ A, HasUnrestrictedParabolicDerivWithinAt V g A Λ p := fun p _ ↦ by
    rw [hasUnrestrictedParabolicDerivWithinAt_iff]
    refine tendsto_const_nhds.congr fun q ↦ ?_
    have hmem_top : (q - p).x ∈ spatialSubmodule V := by rw [hspV_top]; trivial
    have hproj_eq : ((spatialSubmodule V).orthogonalProjectionOnto (q - p).x).1 = (q - p).x :=
      congrArg Subtype.val
        (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨(q - p).x, hmem_top⟩)
    have hΛ_apply : ∀ u : spatialSubmodule V, (Λ u).1 = inrLM 1 (u.1.ofLp 0) := fun _ ↦ rfl
    have hzero : g q - g p - (Λ ((spatialSubmodule V).orthogonalProjectionOnto (q - p).x)).1 =
        0 := by
      rw [hΛ_apply, hproj_eq]
      dsimp only [g]
      rw [sub_x, PiLp.sub_apply, map_sub, sub_self]
    rw [hzero, homNorm_zero, zero_div]
  have hnot_lg : ¬ IsLGRectifiable 1 1 (parabolicGraph A g) := by
    intro hlg
    obtain ⟨_, S, hS_cnt, hS_gr, hS_cov⟩ :=
      isParabolicLipRectifiableWith_iff.1 (isLGRectifiable_iff.1 hlg 1 one_pos)
    let N : Set ℝ := ⋃ H ∈ S, ParabolicSpace.t '' H
    have hN_null : volume N = 0 := by
      refine (measure_biUnion_null_iff hS_cnt).2 fun H hHS ↦ ?_
      obtain ⟨W, hWH⟩ := isLipschitzGraphWith_iff.1 (hS_gr H hHS)
      obtain ⟨hL, hW, B, f, hf, rfl⟩ := isLipschitzGraphOver_iff.1 hWH
      have hhW : IsHorizontalPlane 1 1 W := isHomogeneousPlane_one_iff.1 hW
      exact volume_image_t_eq_zero_of_isHorizontalLipschitzGraph le_rfl one_le_two
        (isHorizontalLipschitzGraph_iff.2 ⟨1, isHorizontalLipschitzGraphWith_iff.2
          ⟨hL, W, hhW, B, f, hf, rfl⟩⟩)
    have hrem_null : volume (ParabolicSpace.t '' (parabolicGraph A g \ ⋃₀ S)) = 0 :=
      volume_image_t_eq_zero_of_hausdorffMeasure_one_eq_zero (by simpa using hS_cov)
    have hIcc_sub : Icc (0 : ℝ) 1 ⊆
        N ∪ ParabolicSpace.t '' (parabolicGraph A g \ ⋃₀ S) := by
      intro y hy
      let p : ParabolicSpace 1 := inlLM 1 (vec1 y)
      have hpA : p ∈ A := ⟨y, hy, rfl⟩
      let q : ParabolicSpace 1 := p + g p
      have hqG : q ∈ parabolicGraph A g := mem_parabolicGraph.2 ⟨p, hpA, rfl⟩
      have hqt : q.t = y := by simp [q, p, g, vec1]
      by_cases hqS : q ∈ ⋃₀ S
      · obtain ⟨H, hHS, hqH⟩ := mem_sUnion.1 hqS
        exact Or.inl (mem_biUnion hHS ⟨q, hqH, hqt⟩)
      · exact Or.inr ⟨q, ⟨hqG, hqS⟩, hqt⟩
    have hvol1 : (1 : ℝ≥0∞) ≤ 0 := by
      calc (1 : ℝ≥0∞) = volume (Icc (0 : ℝ) 1) := by
            rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
        _ ≤ volume (N ∪ ParabolicSpace.t '' (parabolicGraph A g \ ⋃₀ S)) := measure_mono hIcc_sub
        _ ≤ volume N + volume (ParabolicSpace.t '' (parabolicGraph A g \ ⋃₀ S)) :=
            measure_union_le _ _
        _ = 0 := by rw [hN_null, hrem_null, add_zero]
    exact one_ne_zero (nonpos_iff_eq_zero.1 hvol1)
  exact ⟨V, A, g, Λ, hhV, hA_comp, hAV, hgO, hderiv, hnot_lg⟩

end UnrestrictedParabolicDerivCounterexample

end

end ParabolicSpace

end Papers.arxiv_2103_16401
