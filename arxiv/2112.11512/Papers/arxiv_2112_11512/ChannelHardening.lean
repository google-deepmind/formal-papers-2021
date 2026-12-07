module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianxiong Wang, Mihai-Alin Badiu, Gaojie
   Chen, Justin P. Coon, "Performance Analysis of IOS-Assisted NOMA System with Channel
   Correlation and Phase Errors", arXiv:2112.11512 (v2), https://arxiv.org/abs/2112.11512.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11512.EnvelopeCorrelation
public import Papers.arxiv_2112_11512.SystemModel

/-!
# Large-Array Channel Hardening and Planar Spatial Correlation Decay

Formalization under standard Lean axioms of Section IV-A (Proposition 3 and Remark 4), Appendix D
(Lemma 1 weak law of large numbers, variance scaling, and 1D/2D planar spatial correlation decay),
and the sixth-moment $O(1 / N^4)$ variance engine for Appendix F (`arXiv:2112.11512v2`).

## Source correspondence & errata

* Section IV-A ↔ `prop3_channelHardening_prob`,
  `prop3_channelHardening_prob_family`, `prop3_expectedCompositeGain_div_sq_tendsto`.
* Appendix D ↔ `lemma1_variance_avg_le`, `lemma1_l2_correlated_complex`,
  `card_planar_close_pairs_le`, `tendsto_l2_avg_planar_complex`.
* Appendix F ↔ `tendsto_var_norm_sq_of_l2_and_sixth_moment`.
* Source discrepancies: None.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology Matrix ENNReal
namespace Papers.arxiv_2112_11512

/-! ### Section 1: Weak Law of Large Numbers & Variance Scaling for Correlated Sequences -/

private theorem fin_prod_filter_card_le {N B : ℕ} (P : Fin N × Fin N → Prop) [DecidablePred P]
    (hrow : ∀ m : Fin N, (Finset.univ.filter fun n : Fin N ↦ P (m, n)).card ≤ B) :
    ((Finset.univ.filter P).card : ℝ) ≤ (N : ℝ) * (B : ℝ) := by
  have hsub : (Finset.univ : Finset (Fin N × Fin N)).filter P ⊆ (Finset.univ : Finset (Fin
    N)).biUnion fun m ↦ (Finset.univ.filter fun n ↦ P (m, n)).map ⟨fun n ↦ (m, n), fun _ _ h ↦
    (Prod.mk.inj h).2⟩ := fun ⟨m, n⟩ hp ↦ Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m,
    Finset.mem_map.mpr ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ n, (Finset.mem_filter.mp
    hp).2⟩, rfl⟩⟩
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum (g := fun _ ↦ B) fun m _ ↦ by simpa using hrow m).trans (by simp)))
private theorem fin_band_card_le (N K_0 : ℕ) : (((Finset.univ : Finset (Fin N × Fin N)).filter
    fun p ↦ Int.natAbs ((p.1.val : ℤ) - (p.2.val : ℤ)) ≤ K_0).card : ℝ) ≤ (N : ℝ) * (2 * (K_0 :
    ℝ) + 1) := by classical
  refine (fin_prod_filter_card_le (B := 2 * K_0 + 1) _ fun m ↦ ?_).trans_eq
    (by push_cast; ring)
  let I := Finset.Icc ((m.val : ℤ) - K_0) ((m.val : ℤ) + K_0)
  refine (Finset.card_le_card_of_injOn (t := I) (fun n : Fin N ↦ (n.val : ℤ)) (fun n hn ↦ ?_) fun
    _ _ _ _ h ↦ Fin.ext (Int.ofNat_inj.mp h)).trans_eq ?_
  · have hp := (Finset.mem_filter.mp hn).2; dsimp only at hp
    simp only [Finset.mem_coe, I, Finset.mem_Icc]; exact ⟨by omega, by omega⟩
  · simp only [I, Int.card_Icc]
    exact show ((m.val : ℤ) + (K_0 : ℤ) + 1 - ((m.val : ℤ) - K_0)).toNat = 2 * K_0 + 1 by omega
private theorem tendsto_of_abs_sub_le_div_add {ι : Type*} {F : Filter ι} {N : ι → ℕ} (hN :
    Tendsto N F atTop) {f : ι → ℝ} {L : ℝ} (hb : ∀ ε > 0, ∃ C : ℝ, ∀ k, 1 ≤ N k → |f k - L| ≤ C /
    (N k : ℝ) + ε) : Tendsto f F (nhds L) := by
  rw [Metric.tendsto_nhds]; intro ε hε; obtain ⟨C, hC⟩ := hb (ε / 2) (half_pos hε)
  have hlim : Tendsto (fun k ↦ C * (N k : ℝ)⁻¹ + ε / 2) F (nhds (C * 0 + ε / 2)) :=
    ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)).const_mul C).add
    tendsto_const_nhds
  rw [mul_zero, zero_add] at hlim
  filter_upwards [hN.eventually_ge_atTop 1, hlim.eventually (Iio_mem_nhds (half_lt_self hε))]
    with k hk1 hklt
  rw [Real.dist_eq]; exact (hC k hk1).trans_lt (by simpa [div_eq_mul_inv] using hklt)
private theorem cov_le_of_var_le {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ι → Ω →
    ℝ} {a c_0 : ℝ} (hvar_int : ∀ i, Integrable (fun ω ↦ (W i ω - a) ^ 2) μ) (hcov_int : ∀ i j,
    Integrable (fun ω ↦ (W i ω - a) * (W j ω - a)) μ) (hvar : ∀ i, ∫ ω, (W i ω - a) ^ 2 ∂μ ≤ c_0)
    (i j : ι) : ∫ ω, (W i ω - a) * (W j ω - a) ∂μ ≤ c_0 := by
  have h1 : ∫ ω, (W i ω - a) * (W j ω - a) ∂μ ≤
      (1 / 2 : ℝ) * (∫ ω, (W i ω - a) ^ 2 ∂μ + ∫ ω, (W j ω - a) ^ 2 ∂μ) := by
    rw [← integral_add (hvar_int i) (hvar_int j), ← integral_const_mul]
    exact integral_mono (hcov_int i j) (((hvar_int i).add (hvar_int j)).const_mul _) fun ω ↦ by
      nlinarith [sq_nonneg ((W i ω - a) - (W j ω - a))]
  linarith [hvar i, hvar j]
/-- Pairwise covariance bound $|\mathbb{E}[(W_i - a)(W_j - a)]| \le c_0$. -/
theorem abs_cov_le_of_var_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ℕ → Ω → ℝ} {a
    c_0 : ℝ} (hvar_int : ∀ k, Integrable (fun ω ↦ (W k ω - a) ^ 2) μ) (hcov_int : ∀ i j,
    Integrable (fun ω ↦ (W i ω - a) * (W j ω - a)) μ) (hvar : ∀ k, ∫ ω, (W k ω - a) ^ 2 ∂μ ≤ c_0)
    (i j : ℕ) : |∫ ω, (W i ω - a) * (W j ω - a) ∂μ| ≤ c_0 := by
  have h2 : -(∫ ω, (W i ω - a) * (W j ω - a) ∂μ) ≤
      (1 / 2 : ℝ) * (∫ ω, (W i ω - a) ^ 2 ∂μ + ∫ ω, (W j ω - a) ^ 2 ∂μ) := by
    rw [← integral_neg, ← integral_add (hvar_int i) (hvar_int j), ← integral_const_mul]
    refine integral_mono (hcov_int i j).neg (((hvar_int i).add (hvar_int j)).const_mul _) ?_
    intro ω; dsimp; nlinarith [sq_nonneg ((W i ω - a) + (W j ω - a))]
  rw [abs_le]; exact ⟨by linarith [hvar i, hvar j], cov_le_of_var_le hvar_int hcov_int hvar i j⟩
private theorem fin_avg_sub_sq_eq {Ω : Type*} {N : ℕ} (hN : 1 ≤ N) {W : Fin N → Ω → ℝ} {a : ℝ} :
    (fun ω ↦ ((1 / (N : ℝ)) * (∑ m : Fin N, W m ω) - a) ^ 2) = fun ω ↦ (1 / (N : ℝ) ^ 2) * ∑ p :
    Fin N × Fin N, (W p.1 ω - a) * (W p.2 ω - a) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN; ext ω
  have hsum : (1 / (N : ℝ)) * (∑ m : Fin N, W m ω) - a =
      (1 / (N : ℝ)) * ∑ m : Fin N, (W m ω - a) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; field_simp
  rw [hsum, mul_pow, div_pow, one_pow, sq (∑ m : Fin N, (W m ω - a)), Finset.sum_mul_sum, ←
    Fintype.sum_prod_type']
private theorem sum_fin_prod_split_le {N : ℕ} {f : Fin N × Fin N → ℝ} (P : Fin N × Fin N → Prop)
    [DecidablePred P] {c_0 ε : ℝ} (hε : 0 ≤ ε) (hclose : ∀ p, P p → f p ≤ c_0) (hfar : ∀ p, ¬P p
    → f p ≤ ε) : (∑ p : Fin N × Fin N, f p) ≤ c_0 * ((Finset.univ.filter P).card : ℝ) + (N : ℝ) ^
    2 * ε := by
  refine (Finset.sum_le_sum (g := fun p ↦ if P p then c_0 else ε) fun p _ ↦ by
    by_cases hp : P p <;> simp [hp, hclose, hfar]).trans ?_
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h1 : ((Finset.univ.filter (fun p ↦ ¬P p)).card : ℝ) ≤ (N : ℝ) ^ 2 := ((Nat.cast_le (α :=
    ℝ)).mpr (Finset.card_filter_le Finset.univ _)).trans_eq (by simp [sq])
  linarith [mul_le_mul_of_nonneg_right h1 hε]
private theorem variance_avg_fin_filter_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N :
    ℕ} (hN : 1 ≤ N) {W : Fin N → Ω → ℝ} {a c_0 ε : ℝ} (hε : 0 ≤ ε) (P : Fin N × Fin N → Prop)
    [DecidablePred P] (hvar_int : ∀ m, Integrable (fun ω ↦ (W m ω - a) ^ 2) μ) (hcov_int : ∀ m n,
    Integrable (fun ω ↦ (W m ω - a) * (W n ω - a)) μ) (hvar : ∀ m, ∫ ω, (W m ω - a) ^ 2 ∂μ ≤ c_0)
    (hcov_far : ∀ p : Fin N × Fin N, ¬P p → |∫ ω, (W p.1 ω - a) * (W p.2 ω - a) ∂μ| ≤ ε) : ∫ ω,
    ((1 / (N : ℝ)) * (∑ m : Fin N, W m ω) - a) ^ 2 ∂μ ≤ c_0 * ((Finset.univ.filter P).card : ℝ) /
    (N : ℝ) ^ 2 + ε := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [fin_avg_sub_sq_eq hN, integral_const_mul, integral_finsetSum _ fun p _ ↦ hcov_int p.1 p.2]
  have hsum := sum_fin_prod_split_le (c_0 := c_0) P hε (fun p _ ↦ cov_le_of_var_le hvar_int
    hcov_int hvar p.1 p.2) (fun p hp ↦ (le_abs_self _).trans (hcov_far p hp))
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp)
/-- Quantitative band variance bound for the sample average of correlated random variables. -/
theorem lemma1_variance_avg_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ℕ → Ω → ℝ} {a
    c_0 ε : ℝ} {K K_0 : ℕ} (hK : 0 < K) (hc0 : 0 ≤ c_0) (hε : 0 ≤ ε) (hvar_int : ∀ k, Integrable
    (fun ω ↦ (W k ω - a) ^ 2) μ) (hcov_int : ∀ i j, Integrable (fun ω ↦ (W i ω - a) * (W j ω -
    a)) μ) (hvar : ∀ k, ∫ ω, (W k ω - a) ^ 2 ∂μ ≤ c_0) (hcov_far : ∀ i j : ℕ, K_0 < Int.natAbs
    ((i : ℤ) - (j : ℤ)) → |∫ ω, (W i ω - a) * (W j ω - a) ∂μ| ≤ ε) : ∫ ω, ((1 / (K : ℝ)) * (∑ k ∈
    Finset.range K, W k ω) - a) ^ 2 ∂μ ≤ c_0 / (K : ℝ) + 2 * (K_0 : ℝ) * c_0 / (K : ℝ) + 2 * ε :=
    by classical
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  simp_rw [← Fin.sum_univ_eq_sum_range (fun k ↦ W k _)]
  have hle := variance_avg_fin_filter_le (W := fun m : Fin K ↦ W m.val) hK hε (fun p ↦ Int.natAbs
    ((p.1.val : ℤ) - (p.2.val : ℤ)) ≤ K_0) (fun m ↦ hvar_int m.val) (fun m n ↦ hcov_int m.val
    n.val) (fun m ↦ hvar m.val) (fun p hp ↦ hcov_far p.1.val p.2.val (by omega))
  have hband : c_0 * (((Finset.univ : Finset (Fin K × Fin K)).filter fun p ↦ Int.natAbs ((p.1.val
    : ℤ) - (p.2.val : ℤ)) ≤ K_0).card : ℝ) / (K : ℝ) ^ 2 ≤ c_0 / (K : ℝ) + 2 * (K_0 : ℝ) * c_0 /
    (K : ℝ) := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (fin_band_card_le K K_0)
    hc0) (sq_nonneg _)).trans_eq (by field_simp; ring)
  linarith
/-- Under bounded variance and vanishing distant covariance, $\mathrm{Var}[V_K / K] \to 0$. -/
theorem lemma1_variance_avg_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ℕ →
    Ω → ℝ} {a c_0 : ℝ} (hc0 : 0 ≤ c_0) (hvar_int : ∀ k, Integrable (fun ω ↦ (W k ω - a) ^ 2) μ)
    (hcov_int : ∀ i j, Integrable (fun ω ↦ (W i ω - a) * (W j ω - a)) μ) (hvar : ∀ k, ∫ ω, (W k ω
    - a) ^ 2 ∂μ ≤ c_0) (hcov_decay : ∀ ε > 0, ∃ K_0 : ℕ, ∀ i j : ℕ, K_0 < Int.natAbs ((i : ℤ) -
    (j : ℤ)) → |∫ ω, (W i ω - a) * (W j ω - a) ∂μ| < ε) : Tendsto (fun K : ℕ ↦ ∫ ω, ((1 / (K :
    ℝ)) * (∑ k ∈ Finset.range K, W k ω) - a) ^ 2 ∂μ) atTop (nhds 0) := by
  refine tendsto_of_abs_sub_le_div_add (N := fun K ↦ K) tendsto_id fun ε hε ↦ ?_
  obtain ⟨K_0, hK0⟩ := hcov_decay (ε / 2) (half_pos hε)
  refine ⟨c_0 + 2 * (K_0 : ℝ) * c_0, fun K hK ↦ ?_⟩
  rw [sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), add_div]
  linarith [lemma1_variance_avg_le hK hc0 (half_pos hε).le hvar_int hcov_int hvar
    fun i j hij ↦ (hK0 i j hij).le]
private theorem tendsto_measureReal_of_tendsto_l2_sq {ι : Type*} {F : Filter ι} {Ω : ι → Type*}
    [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} [∀ k, IsFiniteMeasure (μ k)] {e : ∀ k,
    Ω k → ℝ} (hint : ∀ᶠ k in F, Integrable (fun ω ↦ (e k ω) ^ 2) (μ k)) (hl2 : Tendsto (fun k ↦ ∫
    ω, (e k ω) ^ 2 ∂(μ k)) F (nhds 0)) {δ : ℝ} (hδ : 0 < δ) : Tendsto (fun k ↦ (μ k).real {ω | δ
    ≤ |e k ω|}) F (nhds 0) := by
  have hcheb : ∀ᶠ k in F, (μ k).real {ω | δ ≤ |e k ω|} ≤ (∫ ω, (e k ω) ^ 2 ∂(μ k)) / δ ^ 2 := by
    filter_upwards [hint] with k hk
    exact (measureReal_mono fun ω hω ↦ (pow_le_pow_left₀ hδ.le hω 2).trans_eq (sq_abs _)).trans
      ((le_div_iff₀' (sq_pos_of_pos hδ)).mpr
        (mul_meas_ge_le_integral_of_nonneg (ae_of_all (μ k) fun _ ↦ sq_nonneg _) hk (δ ^ 2)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hl2.div_const (δ ^ 2))
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) hcheb
private theorem tendsto_measure_of_tendsto_measureReal {ι : Type*} {F : Filter ι} {Ω : ι → Type*}
    [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} [∀ k, IsFiniteMeasure (μ k)] {s : ∀ k,
    Set (Ω k)} (h : Tendsto (fun k ↦ (μ k).real (s k)) F (nhds 0)) : Tendsto (fun k ↦ (μ k) (s
    k)) F (nhds 0) := by
  have hlim := (ENNReal.continuous_ofReal.tendsto 0).comp h
  rw [Function.comp_def, ENNReal.ofReal_zero] at hlim
  exact hlim.congr fun k ↦ by
    rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top (μ k) _)]
private theorem integrable_range_avg_sub_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W :
    ℕ → Ω → ℝ} {a : ℝ} {K : ℕ} (hK : 0 < K) (hcov_int : ∀ i j, Integrable (fun ω ↦ (W i ω - a) *
    (W j ω - a)) μ) : Integrable (fun ω ↦ ((1 / (K : ℝ)) * (∑ k ∈ Finset.range K, W k ω) - a) ^
    2) μ := by
  simp_rw [← Fin.sum_univ_eq_sum_range (fun k ↦ W k _)]
  rw [fin_avg_sub_sq_eq (W := fun m : Fin K ↦ W m.val) hK]
  exact (integrable_finsetSum _ fun p _ ↦ hcov_int p.1.val p.2.val).const_mul _
/-- Real-measure Weak Law of Large Numbers for correlated random variables. -/
theorem lemma1_wlln_correlated_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {W : ℕ → Ω → ℝ} {a c_0 : ℝ} (hc0 : 0 ≤ c_0) (hvar_int : ∀ k, Integrable
    (fun ω ↦ (W k ω - a) ^ 2) μ) (hcov_int : ∀ i j, Integrable (fun ω ↦ (W i ω - a) * (W j ω -
    a)) μ) (hvar : ∀ k, ∫ ω, (W k ω - a) ^ 2 ∂μ ≤ c_0) (hcov_decay : ∀ ε > 0, ∃ K_0 : ℕ, ∀ i j :
    ℕ, K_0 < Int.natAbs ((i : ℤ) - (j : ℤ)) → |∫ ω, (W i ω - a) * (W j ω - a) ∂μ| < ε) {δ : ℝ}
    (hδ : 0 < δ) : Tendsto (fun K : ℕ ↦ μ.real {ω | δ ≤ |(1 / (K : ℝ)) * (∑ k ∈ Finset.range K, W
    k ω) - a|}) atTop (nhds 0) := tendsto_measureReal_of_tendsto_l2_sq ((eventually_gt_atTop
    0).mono fun _ hK ↦ integrable_range_avg_sub_sq hK hcov_int) (lemma1_variance_avg_tendsto_zero
    hc0 hvar_int hcov_int hvar hcov_decay) hδ
/-- Weak Law of Large Numbers $\frac{1}{K}\sum_{k=0}^{K-1} W_k \overset{P}{\to} a$. -/
theorem lemma1_wlln_correlated {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure
    μ] {W : ℕ → Ω → ℝ} {a c_0 : ℝ} (hc0 : 0 ≤ c_0) (hvar_int : ∀ k, Integrable (fun ω ↦ (W k ω -
    a) ^ 2) μ) (hcov_int : ∀ i j, Integrable (fun ω ↦ (W i ω - a) * (W j ω - a)) μ) (hvar : ∀ k,
    ∫ ω, (W k ω - a) ^ 2 ∂μ ≤ c_0) (hcov_decay : ∀ ε > 0, ∃ K_0 : ℕ, ∀ i j : ℕ, K_0 < Int.natAbs
    ((i : ℤ) - (j : ℤ)) → |∫ ω, (W i ω - a) * (W j ω - a) ∂μ| < ε) {δ : ℝ} (hδ : 0 < δ) : Tendsto
    (fun K : ℕ ↦ μ {ω | δ ≤ |(1 / (K : ℝ)) * (∑ k ∈ Finset.range K, W k ω) - a|}) atTop (nhds 0)
    := tendsto_measure_of_tendsto_measureReal (lemma1_wlln_correlated_real hc0 hvar_int hcov_int
    hvar hcov_decay hδ)
private theorem norm_sq_fin_avg_eq {Ω : Type*} {N : ℕ} (W : Fin N → Ω → ℂ) (a : ℂ) (ω : Ω) : ‖(1
    / (N : ℂ)) * (∑ m : Fin N, W m ω) - a‖ ^ 2 = ((1 / (N : ℝ)) * (∑ m : Fin N, (W m ω).re) -
    a.re) ^ 2 + ((1 / (N : ℝ)) * (∑ m : Fin N, (W m ω).im) - a.im) ^ 2 := by
  have hcast : (1 / (N : ℂ)) = ((1 / (N : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hcast, Complex.sub_re,
    Complex.re_ofReal_mul, Complex.re_sum, Complex.sub_im, Complex.im_ofReal_mul, Complex.im_sum]
  ring
private theorem norm_sq_complex_avg_eq {Ω : Type*} (W : ℕ → Ω → ℂ) (a : ℂ) (K : ℕ) (ω : Ω) : ‖(1
    / (K : ℂ)) * (∑ k ∈ Finset.range K, W k ω) - a‖ ^ 2 = ((1 / (K : ℝ)) * (∑ k ∈ Finset.range K,
    (W k ω).re) - a.re) ^ 2 + ((1 / (K : ℝ)) * (∑ k ∈ Finset.range K, (W k ω).im) - a.im) ^ 2 :=
    by
  simp_rw [← Fin.sum_univ_eq_sum_range (fun k ↦ W k ω), ← Fin.sum_univ_eq_sum_range (fun k ↦ (W k
    ω).re), ← Fin.sum_univ_eq_sum_range (fun k ↦ (W k ω).im)]
  exact norm_sq_fin_avg_eq (fun m : Fin K ↦ W m.val) a ω
/-- Mean-square ($L^2$) convergence of the complex sample average to $a$. -/
theorem lemma1_l2_correlated_complex {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ℕ → Ω →
    ℂ} {a : ℂ} {c_0 : ℝ} (hc0 : 0 ≤ c_0) (hvar_re_int : ∀ k, Integrable (fun ω ↦ ((W k ω).re -
    a.re) ^ 2) μ) (hcov_re_int : ∀ i j, Integrable (fun ω ↦ ((W i ω).re - a.re) * ((W j ω).re -
    a.re)) μ) (hvar_re : ∀ k, ∫ ω, ((W k ω).re - a.re) ^ 2 ∂μ ≤ c_0) (hcov_re_decay : ∀ ε > 0, ∃
    K_0 : ℕ, ∀ i j : ℕ, K_0 < Int.natAbs ((i : ℤ) - (j : ℤ)) → |∫ ω, ((W i ω).re - a.re) * ((W j
    ω).re - a.re) ∂μ| < ε) (hvar_im_int : ∀ k, Integrable (fun ω ↦ ((W k ω).im - a.im) ^ 2) μ)
    (hcov_im_int : ∀ i j, Integrable (fun ω ↦ ((W i ω).im - a.im) * ((W j ω).im - a.im)) μ)
    (hvar_im : ∀ k, ∫ ω, ((W k ω).im - a.im) ^ 2 ∂μ ≤ c_0) (hcov_im_decay : ∀ ε > 0, ∃ K_0 : ℕ, ∀
    i j : ℕ, K_0 < Int.natAbs ((i : ℤ) - (j : ℤ)) → |∫ ω, ((W i ω).im - a.im) * ((W j ω).im -
    a.im) ∂μ| < ε) : Tendsto (fun K : ℕ ↦ ∫ ω, ‖(1 / (K : ℂ)) * (∑ k ∈ Finset.range K, W k ω) -
    a‖ ^ 2 ∂μ) atTop (nhds 0) := by
  have hadd := (lemma1_variance_avg_tendsto_zero hc0 hvar_re_int hcov_re_int hvar_re
    hcov_re_decay).add (lemma1_variance_avg_tendsto_zero hc0 hvar_im_int hcov_im_int hvar_im
    hcov_im_decay)
  rw [add_zero] at hadd; refine hadd.congr' ?_; filter_upwards [eventually_gt_atTop 0] with K hK
  rw [← integral_add (integrable_range_avg_sub_sq hK hcov_re_int) (integrable_range_avg_sub_sq hK
    hcov_im_int)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ (norm_sq_complex_avg_eq W a K
    ω).symm)
/-- Complex Weak Law of Large Numbers $\frac{1}{K}\sum_{k=0}^{K-1} W_k \overset{P}{\to} a$. -/
theorem lemma1_wlln_correlated_complex {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {W : ℕ → Ω → ℂ} {a : ℂ} {c_0 : ℝ} (hc0 : 0 ≤ c_0) (hvar_re_int : ∀ k,
    Integrable (fun ω ↦ ((W k ω).re - a.re) ^ 2) μ) (hcov_re_int : ∀ i j, Integrable (fun ω ↦ ((W
    i ω).re - a.re) * ((W j ω).re - a.re)) μ) (hvar_re : ∀ k, ∫ ω, ((W k ω).re - a.re) ^ 2 ∂μ ≤
    c_0) (hcov_re_decay : ∀ ε > 0, ∃ K_0 : ℕ, ∀ i j : ℕ, K_0 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
    |∫ ω, ((W i ω).re - a.re) * ((W j ω).re - a.re) ∂μ| < ε) (hvar_im_int : ∀ k, Integrable (fun
    ω ↦ ((W k ω).im - a.im) ^ 2) μ) (hcov_im_int : ∀ i j, Integrable (fun ω ↦ ((W i ω).im - a.im)
    * ((W j ω).im - a.im)) μ) (hvar_im : ∀ k, ∫ ω, ((W k ω).im - a.im) ^ 2 ∂μ ≤ c_0)
    (hcov_im_decay : ∀ ε > 0, ∃ K_0 : ℕ, ∀ i j : ℕ, K_0 < Int.natAbs ((i : ℤ) - (j : ℤ)) → |∫ ω,
    ((W i ω).im - a.im) * ((W j ω).im - a.im) ∂μ| < ε) {δ : ℝ} (hδ : 0 < δ) : Tendsto (fun K : ℕ
    ↦ μ {ω | δ ≤ ‖(1 / (K : ℂ)) * (∑ k ∈ Finset.range K, W k ω) - a‖}) atTop (nhds 0) := by
  have hint : ∀ᶠ K : ℕ in atTop,
      Integrable (fun ω ↦ ‖(1 / (K : ℂ)) * (∑ k ∈ Finset.range K, W k ω) - a‖ ^ 2) μ := by
    filter_upwards [eventually_gt_atTop 0] with K hK; simp_rw [norm_sq_complex_avg_eq]
    exact (integrable_range_avg_sub_sq hK hcov_re_int).add
      (integrable_range_avg_sub_sq hK hcov_im_int)
  refine (tendsto_measure_of_tendsto_measureReal (tendsto_measureReal_of_tendsto_l2_sq hint
    (lemma1_l2_correlated_complex hc0 hvar_re_int hcov_re_int hvar_re hcov_re_decay hvar_im_int
    hcov_im_int hvar_im hcov_im_decay) hδ)).congr fun K ↦ ?_
  congr 1; ext ω; simp [abs_of_nonneg (norm_nonneg _)]
/-! ### Section 2: Planar Rectangular IOS Spatial Correlation Decay (1D & Uniform 2D Lattice) -/

/-- Mean $\mathbb{E}[Y_n] = \frac{\pi}{4}\epsilon_u$ of $Y_n = |g_n||h_n|e^{j\phi_n^u}$. -/
theorem compositeTermExpectation {eg eh ecos esin ε_u : ℝ} (heg : eg = Real.sqrt Real.pi / 2)
    (heh : eh = Real.sqrt Real.pi / 2) (hecos : ecos = ε_u) (hesin : esin = 0) : ((eg * eh : ℝ) :
    ℂ) * ((ecos : ℂ) + Complex.I * (esin : ℂ)) = (((Real.pi / 4) * ε_u : ℝ) : ℂ) := by
  rw [heg, heh, hecos, hesin, Complex.ofReal_zero, mul_zero, add_zero, ← Complex.ofReal_mul]
  congr 1; rw [show (Real.sqrt Real.pi / 2) * (Real.sqrt Real.pi / 2) * ε_u =
    (Real.sqrt Real.pi ^ 2 / 4) * ε_u by ring, Real.sq_sqrt Real.pi_pos.le]
/-- Off-diagonal covariance $\mathrm{Cov}\{Y_n, Y_i\}$ for $n \ne i$. -/
theorem compositeTermCov_of_ne {egg ehh eg_n eg_i eh_n eh_i R_ni ε_u : ℝ} (hegg : egg =
    envelopeCorr (R_ni ^ 2)) (hehh : ehh = envelopeCorr (R_ni ^ 2)) (hegn : eg_n = Real.sqrt
    Real.pi / 2) (hegi : eg_i = Real.sqrt Real.pi / 2) (hehn : eh_n = Real.sqrt Real.pi / 2)
    (hehi : eh_i = Real.sqrt Real.pi / 2) : egg * ehh * ε_u ^ 2 - eg_n * eg_i * eh_n * eh_i * ε_u
    ^ 2 = (envelopeCorr (R_ni ^ 2) ^ 2 - Real.pi ^ 2 / 16) * ε_u ^ 2 := by
  subst hegg hehh hegn hegi hehn hehi
  have hpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  linear_combination -(Real.pi + Real.sqrt Real.pi * Real.sqrt Real.pi) * ε_u ^ 2 / 16 * hpi
/-- Lower bound on $\|\mathbf{a}_{m+1} - \mathbf{a}_{n+1}\|$ in terms of $|m - n|$. -/
theorem abs_sub_le_mul_norm_sub_elemCoord {N_h : ℕ} {l w : ℝ} (l_0 : ℝ) (hl : 0 < l) (hw : 0 < w)
    (m n : ℕ) : |(m : ℝ) - (n : ℝ)| ≤ ((N_h : ℝ) / w + 1 / l) * ‖elemCoord N_h l w l_0 (m + 1) -
    elemCoord N_h l w l_0 (n + 1)‖ := by
  set d := ‖elemCoord N_h l w l_0 (m + 1) - elemCoord N_h l w l_0 (n + 1)‖
  have hsq := norm_sub_elemCoord_sq N_h l w l_0 (m + 1) (n + 1)
  have hcoord {a b : ℕ} {u v : ℝ} (hu : 0 < u) (h : (((a : ℝ) - b) * u) ^ 2 + v ^ 2 = d ^ 2) :
      |(a : ℝ) - b| ≤ d / u := (le_div_iff₀ hu).mpr (by
    have h1 : (|(a : ℝ) - b| * u) ^ 2 ≤ d ^ 2 := by
      rw [mul_pow, sq_abs, ← mul_pow, ← h]; linarith [sq_nonneg v]
    nlinarith [h1, norm_nonneg (elemCoord N_h l w l_0 (m + 1) - elemCoord N_h l w l_0 (n + 1)),
      mul_nonneg (abs_nonneg ((a : ℝ) - b)) hu.le])
  have hy_div := hcoord hl hsq.symm; have hz_div := hcoord hw (by rw [add_comm]; exact hsq.symm)
  have hm : (m : ℝ) = (elemZIndex N_h (m + 1) : ℝ) * N_h + elemYIndex N_h (m + 1) := by
    exact_mod_cast (elemZIndex_mul_add_elemYIndex N_h (m + 1)).symm
  have hn : (n : ℝ) = (elemZIndex N_h (n + 1) : ℝ) * N_h + elemYIndex N_h (n + 1) := by
    exact_mod_cast (elemZIndex_mul_add_elemYIndex N_h (n + 1)).symm
  let dz : ℝ := (elemZIndex N_h (m + 1) : ℝ) - elemZIndex N_h (n + 1)
  let dy : ℝ := (elemYIndex N_h (m + 1) : ℝ) - elemYIndex N_h (n + 1)
  calc |(m : ℝ) - (n : ℝ)| = |dz * (N_h : ℝ) + dy| := by
          congr 1; dsimp [dz, dy]; rw [hm, hn]; ring
    _ ≤ |dz| * (N_h : ℝ) + |dy| :=
        (abs_add_le (dz * (N_h : ℝ)) dy).trans_eq (by rw [abs_mul, Nat.abs_cast])
    _ ≤ (d / w) * (N_h : ℝ) + d / l :=
        add_le_add (mul_le_mul_of_nonneg_right hz_div (Nat.cast_nonneg N_h)) hy_div
    _ = ((N_h : ℝ) / w + 1 / l) * d := by ring
/-- Explicit $O(1 / |m - n|)$ decay bound for `spatialCorrEntry` when $m \ne n$. -/
theorem abs_spatialCorrEntry_le_of_ne {N_h : ℕ} {l w l_0 lam : ℝ} (hl : 0 < l) (hw : 0 < w) (hlam
    : 0 < lam) {m n : ℕ} (hmn : m ≠ n) : |spatialCorrEntry N_h l w l_0 lam (m + 1) (n + 1)| ≤ lam
    * ((N_h : ℝ) / w + 1 / l) / (2 * Real.pi * |(m : ℝ) - (n : ℝ)|) := by
  have hd := norm_sub_elemCoord_pos_of_ne (N_h := N_h) l_0 (Nat.le_add_left 1 m) (Nat.le_add_left
    1 n) hl hw (fun h ↦ hmn (Nat.add_right_cancel h))
  have h2 := abs_sub_le_mul_norm_sub_elemCoord (N_h := N_h) l_0 hl hw m n
  have habs : 0 < |(m : ℝ) - (n : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (Nat.cast_injective.ne
    hmn))
  refine (abs_spatialCorrEntry_le_div hlam hd).trans ?_
  rw [div_le_div_iff₀ (mul_pos Real.two_pi_pos hd) (mul_pos Real.two_pi_pos habs)]
  have h3 : 2 * Real.pi * |(m : ℝ) - (n : ℝ)| ≤ ((N_h : ℝ) / w + 1 / l) *
      (2 * Real.pi * ‖elemCoord N_h l w l_0 (m + 1) - elemCoord N_h l w l_0 (n + 1)‖) := by
    nlinarith [Real.pi_pos, h2]
  nlinarith [h3, hlam]
private theorem natAbs_sub_eq_abs_sub (m n : ℕ) : ((Int.natAbs ((m : ℤ) - (n : ℤ)) : ℕ) : ℝ) =
    |(m : ℝ) - (n : ℝ)| := by
  rcases le_total m n with hle | hle
  · rw [show Int.natAbs ((m : ℤ) - (n : ℤ)) = n - m by omega, Nat.cast_sub hle, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
  · rw [show Int.natAbs ((m : ℤ) - (n : ℤ)) = m - n by omega, Nat.cast_sub hle,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
/-- Spatial correlation decay as $|m - n| \to \infty$ for fixed $N_h$. -/
theorem spatialCorrEntry_tendsto_zero {N_h : ℕ} {l w l_0 lam : ℝ} (hl : 0 < l) (hw : 0 < w) (hlam
    : 0 < lam) : ∀ ε > 0, ∃ K_0 : ℕ, ∀ m n : ℕ, K_0 < Int.natAbs ((m : ℤ) - (n : ℤ)) →
    |spatialCorrEntry N_h l w l_0 lam (m + 1) (n + 1)| < ε := by
  intro ε hε; let C := lam * ((N_h : ℝ) / w + 1 / l) / (2 * Real.pi)
  obtain ⟨K_0, hK0⟩ := exists_nat_gt (C / ε); refine ⟨K_0, fun m n hmn_dist ↦ ?_⟩
  have hmn : m ≠ n := by intro h; subst h; simp at hmn_dist
  have hdist : (K_0 : ℝ) < |(m : ℝ) - (n : ℝ)| := by
    rw [← natAbs_sub_eq_abs_sub m n]; exact Nat.cast_lt.mpr hmn_dist
  refine (abs_spatialCorrEntry_le_of_ne hl hw hlam hmn).trans_lt ?_
  rw [show lam * ((N_h : ℝ) / w + 1 / l) / (2 * Real.pi * |(m : ℝ) - (n : ℝ)|) =
      C / |(m : ℝ) - (n : ℝ)| by dsimp [C]; ring,
    div_lt_iff₀ ((Nat.cast_nonneg K_0).trans_lt hdist)]
  nlinarith [(div_lt_iff₀ hε).mp hK0]
private theorem exists_delta_envelopeCorr_sub_lt {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ r : ℝ, |r| < δ
    → |envelopeCorr (r ^ 2) - Real.pi / 4| < ε := by
  have hcont := continuousOn_envelopeCorr 0 ⟨le_rfl, zero_le_one⟩
  rw [Metric.continuousWithinAt_iff] at hcont; obtain ⟨δ, hδ_pos, hδ⟩ := hcont ε hε
  have hmin : 0 < min δ 1 := lt_min hδ_pos zero_lt_one
  refine ⟨Real.sqrt (min δ 1), Real.sqrt_pos.mpr hmin, fun r hr ↦ ?_⟩
  have hr2 : r ^ 2 < min δ 1 := by
    rw [← sq_abs r, ← Real.sq_sqrt hmin.le]; exact pow_lt_pow_left₀ hr (abs_nonneg r) two_ne_zero
  have hdist : dist (r ^ 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg r)]; exact hr2.trans_le (min_le_left δ 1)
  simpa [Real.dist_eq, envelopeCorr_zero] using
    hδ ⟨sq_nonneg r, hr2.le.trans (min_le_right δ 1)⟩ hdist
/-- Envelope correlation decay $\mathrm{envelopeCorr}(R_{m+1, n+1}^2) \to \frac{\pi}{4}$. -/
theorem envelopeCorr_spatialCorrEntry_tendsto_pi_div_four {N_h : ℕ} {l w l_0 lam : ℝ} (hl : 0 <
    l) (hw : 0 < w) (hlam : 0 < lam) : ∀ ε > 0, ∃ K_0 : ℕ, ∀ m n : ℕ, K_0 < Int.natAbs ((m : ℤ) -
    (n : ℤ)) → |envelopeCorr (spatialCorrEntry N_h l w l_0 lam (m + 1) (n + 1) ^ 2) - Real.pi /
    4| < ε := by
  intro ε hε; obtain ⟨δ, hδ_pos, hδ⟩ := exists_delta_envelopeCorr_sub_lt hε
  obtain ⟨K_0, hK0⟩ := spatialCorrEntry_tendsto_zero hl hw hlam δ hδ_pos
  exact ⟨K_0, fun m n hmn ↦ hδ _ (hK0 m n hmn)⟩
private theorem abs_envelopeCorr_sq_sub_mul_lt {r ε_u ε : ℝ} (hr : |r| ≤ 1) (hlt : |envelopeCorr
    (r ^ 2) - Real.pi / 4| < ε / (2 * (ε_u ^ 2 + 1))) : |(envelopeCorr (r ^ 2) ^ 2 - Real.pi ^ 2
    / 16) * ε_u ^ 2| < ε := by
  set e := envelopeCorr (r ^ 2)
  have he_mem : r ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, (sq_le_one_iff_abs_le_one _).mpr hr⟩
  have he_le1 : e ≤ 1 := envelopeCorr_le_one he_mem
  have he_ge0 : 0 ≤ e :=
    (by positivity : (0 : ℝ) ≤ Real.pi / 4).trans (pi_div_four_le_envelopeCorr he_mem)
  have hsum : |e + Real.pi / 4| * ε_u ^ 2 ≤ 2 * (ε_u ^ 2 + 1) :=
    (mul_le_mul_of_nonneg_right
      (by rw [abs_of_nonneg (by positivity)]; linarith [Real.pi_le_four] : |e + Real.pi / 4| ≤ 2)
      (sq_nonneg ε_u)).trans (by linarith)
  have hpos : 0 < 2 * (ε_u ^ 2 + 1) := by positivity
  rw [show (e ^ 2 - Real.pi ^ 2 / 16) * ε_u ^ 2 =
      (e - Real.pi / 4) * ((e + Real.pi / 4) * ε_u ^ 2) by ring,
    abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε_u)]
  exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans_lt ((mul_lt_mul_of_pos_right hlt
    hpos).trans_eq (div_mul_cancel₀ ε hpos.ne'))
/-- Covariance decay $\mathrm{Cov}\{Y_m, Y_n\} \to 0$ as $|m - n| \to \infty$ for fixed $N_h$. -/
theorem compositeTermCov_tendsto_zero {N_h : ℕ} {l w l_0 lam : ℝ} (hl : 0 < l) (hw : 0 < w) (hlam
    : 0 < lam) (ε_u : ℝ) : ∀ ε > 0, ∃ K_0 : ℕ, ∀ m n : ℕ, K_0 < Int.natAbs ((m : ℤ) - (n : ℤ)) →
    |(envelopeCorr (spatialCorrEntry N_h l w l_0 lam (m + 1) (n + 1) ^ 2) ^ 2 - Real.pi ^ 2 / 16)
    * ε_u ^ 2| < ε := by
  intro ε hε; obtain ⟨K_0, hK0⟩ := envelopeCorr_spatialCorrEntry_tendsto_pi_div_four hl hw hlam
    (ε / (2 * (ε_u ^ 2 + 1))) (by positivity)
  exact ⟨K_0, fun m n hmn ↦ abs_envelopeCorr_sq_sub_mul_lt (abs_spatialCorrEntry_le_one N_h l w
    l_0 lam _ _) (hK0 m n hmn)⟩
/-- Injectivity of $m \mapsto (y(m+1), z(m+1)) \in \mathbb{Z}^2$ on `Fin N` for all $N_h, N$. -/
theorem injOn_elemYZIndex (N_h N : ℕ) : Function.Injective (fun m : Fin N ↦ ((elemYIndex N_h
    (m.val + 1) : ℤ), (elemZIndex N_h (m.val + 1) : ℤ))) := fun _ _ h ↦ Fin.ext
    (Nat.add_right_cancel ((elemYZIndex_eq_iff (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)).mp
    ⟨Int.ofNat_inj.mp (Prod.mk.inj h).1, Int.ofNat_inj.mp (Prod.mk.inj h).2⟩))
/-- Uniform 2D planar box-counting bound: at most $N (2 R_0 + 1)^2$ pairs within radius $R_0$. -/
theorem card_planar_close_pairs_le (N_h N R_0 : ℕ) : (((Finset.univ : Finset (Fin N × Fin
    N)).filter (fun p ↦ Int.natAbs ((elemYIndex N_h (p.1.val + 1) : ℤ) - elemYIndex N_h (p.2.val
    + 1)) ≤ R_0 ∧ Int.natAbs ((elemZIndex N_h (p.1.val + 1) : ℤ) - elemZIndex N_h (p.2.val + 1))
    ≤ R_0)).card : ℝ) ≤ (N : ℝ) * (2 * (R_0 : ℝ) + 1) ^ 2 := by classical
  refine (fin_prod_filter_card_le (B := (2 * R_0 + 1) * (2 * R_0 + 1)) _ fun m ↦ ?_).trans_eq
    (by push_cast; ring)
  let ym : ℤ := elemYIndex N_h (m.val + 1); let zm : ℤ := elemZIndex N_h (m.val + 1)
  let B := Finset.Icc (ym - R_0) (ym + R_0) ×ˢ Finset.Icc (zm - R_0) (zm + R_0)
  refine (Finset.card_le_card_of_injOn (t := B) (fun n : Fin N ↦ ((elemYIndex N_h (n.val + 1) :
    ℤ), (elemZIndex N_h (n.val + 1) : ℤ))) (fun n hn ↦ ?_) (injOn_elemYZIndex N_h
    N).injOn).trans_eq ?_
  · have hp := (Finset.mem_filter.mp hn).2; dsimp only at hp
    simp only [Finset.mem_coe, B, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · simp only [B, Finset.card_product, Int.card_Icc]
    rw [show (ym + (R_0 : ℤ) + 1 - (ym - R_0)).toNat = 2 * R_0 + 1 by omega,
      show (zm + (R_0 : ℤ) + 1 - (zm - R_0)).toNat = 2 * R_0 + 1 by omega]
private theorem sq_min_mul_le_of_lt_natAbs {a b R_0 : ℕ} {l w : ℝ} (hl : 0 < l) (hw : 0 < w) (hgt
    : R_0 < Int.natAbs ((a : ℤ) - (b : ℤ))) : (min l w * ((R_0 : ℝ) + 1)) ^ 2 ≤ (((a : ℝ) - (b :
    ℝ)) * l) ^ 2 := by
  have hge : (R_0 : ℝ) + 1 ≤ |(a : ℝ) - (b : ℝ)| := by
    rw [← natAbs_sub_eq_abs_sub]; exact_mod_cast Nat.succ_le_of_lt hgt
  have h1 := (mul_le_mul (min_le_left l w) hge (by positivity) hl.le).trans_eq (mul_comm _ _)
  exact (pow_le_pow_left₀ (mul_nonneg (le_min hl.le hw.le) (by positivity)) h1 2).trans_eq
    (by rw [mul_pow, sq_abs, ← mul_pow])
/-- Lower bound on Euclidean element separation outside the 2D box of radius $R_0$. -/
theorem min_mul_le_norm_sub_elemCoord_of_planar_far {N_h N R_0 : ℕ} {l w : ℝ} (l_0 : ℝ) (hl : 0 <
    l) (hw : 0 < w) {m n : Fin N} (hfar : R_0 < Int.natAbs ((elemYIndex N_h (m.val + 1) : ℤ) -
    elemYIndex N_h (n.val + 1)) ∨ R_0 < Int.natAbs ((elemZIndex N_h (m.val + 1) : ℤ) - elemZIndex
    N_h (n.val + 1))) : min l w * ((R_0 : ℝ) + 1) ≤ ‖elemCoord N_h l w l_0 (m.val + 1) -
    elemCoord N_h l w l_0 (n + 1)‖ := by
  set d := ‖elemCoord N_h l w l_0 (m.val + 1) - elemCoord N_h l w l_0 (n + 1)‖
  have hsq_le : (min l w * ((R_0 : ℝ) + 1)) ^ 2 ≤ d ^ 2 := by
    rw [norm_sub_elemCoord_sq]; rcases hfar with hy | hz
    · linarith [sq_min_mul_le_of_lt_natAbs hl hw hy,
        sq_nonneg (((elemZIndex N_h (m.val + 1) : ℝ) - elemZIndex N_h (n.val + 1)) * w)]
    · rw [min_comm l w]; linarith [sq_min_mul_le_of_lt_natAbs hw hl hz,
        sq_nonneg (((elemYIndex N_h (m.val + 1) : ℝ) - elemYIndex N_h (n.val + 1)) * l)]
  nlinarith [norm_nonneg (elemCoord N_h l w l_0 (m.val + 1) - elemCoord N_h l w l_0 (n + 1)),
    mul_nonneg (le_min hl.le hw.le) (by positivity : (0 : ℝ) ≤ R_0 + 1)]
/-- Uniform 2D spatial correlation decay bound outside the $R_0$-box. -/
theorem abs_spatialCorrMatrix_le_of_planar_far {N_h N R_0 : ℕ} {l w l_0 lam : ℝ} (hl : 0 < l) (hw
    : 0 < w) (hlam : 0 < lam) {m n : Fin N} (hfar : R_0 < Int.natAbs ((elemYIndex N_h (m.val + 1)
    : ℤ) - elemYIndex N_h (n.val + 1)) ∨ R_0 < Int.natAbs ((elemZIndex N_h (m.val + 1) : ℤ) -
    elemZIndex N_h (n.val + 1))) : |spatialCorrMatrix N_h l w l_0 lam N m n| ≤ lam / (2 * Real.pi
    * min l w * ((R_0 : ℝ) + 1)) := by
  have hmin : 0 < min l w := lt_min hl hw
  have hlb := min_mul_le_norm_sub_elemCoord_of_planar_far l_0 hl hw hfar
  have hd := (mul_pos hmin (by positivity)).trans_le hlb
  rw [spatialCorrMatrix_apply]; refine (abs_spatialCorrEntry_le_div hlam hd).trans ?_
  rw [mul_assoc (2 * Real.pi)]; exact div_le_div_of_nonneg_left hlam.le (mul_pos Real.two_pi_pos
    (mul_pos hmin (by positivity))) (mul_le_mul_of_nonneg_left hlb Real.two_pi_pos.le)
private theorem exists_planar_far_envelopeCorr_sq_sub_lt {l w l_0 lam : ℝ} (hl : 0 < l) (hw : 0 <
    w) (hlam : 0 < lam) {ε : ℝ} (hε : 0 < ε) : ∃ R_0 : ℕ, ∀ (N_h N : ℕ) (m n : Fin N), (R_0 <
    Int.natAbs ((elemYIndex N_h (m.val + 1) : ℤ) - elemYIndex N_h (n.val + 1)) ∨ R_0 < Int.natAbs
    ((elemZIndex N_h (m.val + 1) : ℤ) - elemZIndex N_h (n.val + 1))) → |(envelopeCorr
    (spatialCorrMatrix N_h l w l_0 lam N m n ^ 2)) ^ 2 - Real.pi ^ 2 / 16| < ε := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_delta_envelopeCorr_sub_lt (ε := ε / (2 * ((1 : ℝ) ^ 2 + 1)))
    (by positivity)
  have hmin : 0 < min l w := lt_min hl hw
  obtain ⟨R_0, hR0⟩ := exists_nat_gt (lam / (2 * Real.pi * min l w * δ))
  refine ⟨R_0, fun N_h N m n hfar ↦ ?_⟩
  have hr_lt : |spatialCorrMatrix N_h l w l_0 lam N m n| < δ := by
    refine (abs_spatialCorrMatrix_le_of_planar_far (l_0 := l_0) hl hw hlam hfar).trans_lt ?_
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [(div_lt_iff₀ (mul_pos (mul_pos Real.two_pi_pos hmin) hδ_pos)).mp hR0,
      mul_pos Real.two_pi_pos (mul_pos hmin hδ_pos)]
  simpa using abs_envelopeCorr_sq_sub_mul_lt
    (abs_spatialCorrMatrix_le_one N_h l w l_0 lam N m n) (hδ _ hr_lt)
private theorem abs_trace_sq_envelopeCorrMatrix_sub_le_of_filter {N : ℕ} (hN : 1 ≤ N) {R : Matrix
    (Fin N) (Fin N) ℝ} (hsymm : R.IsSymm) (hbound : ∀ m n, |R m n| ≤ 1) (P : Fin N × Fin N →
    Prop) [DecidablePred P] (hdiag : ∀ m, P (m, m)) {ε : ℝ} (hε : 0 ≤ ε) (hfar : ∀ p : Fin N ×
    Fin N, ¬P p → |(envelopeCorr (R p.1 p.2 ^ 2)) ^ 2 - Real.pi ^ 2 / 16| ≤ ε) : |(1 / (N : ℝ) ^
    2) * (envelopeCorrMatrix R * envelopeCorrMatrix R).trace - Real.pi ^ 2 / 16| ≤
    ((Finset.univ.filter P).card : ℝ) / (N : ℝ) ^ 2 + ε := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsymm_bar := isSymm_envelopeCorrMatrix hsymm
  have htrace_eq : (envelopeCorrMatrix R * envelopeCorrMatrix R).trace =
      ∑ p : Fin N × Fin N, (envelopeCorrMatrix R p.1 p.2) ^ 2 := by
    rw [Fintype.sum_prod_type]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by
      rw [hsymm_bar.apply n m, sq]
  have hdiff : (1 / (N : ℝ) ^ 2) * (envelopeCorrMatrix R * envelopeCorrMatrix R).trace -
      Real.pi ^ 2 / 16 = (1 / (N : ℝ) ^ 2) *
        ∑ p : Fin N × Fin N, ((envelopeCorrMatrix R p.1 p.2) ^ 2 - Real.pi ^ 2 / 16) := by
    rw [htrace_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp
  rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < 1 / (N : ℝ) ^ 2)]
  have hpt_le1 (m n) : |(envelopeCorrMatrix R m n) ^ 2 - Real.pi ^ 2 / 16| ≤ 1 := by
    have hge := pi_div_four_le_envelopeCorrMatrix R m n (hbound m n)
    have hle := envelopeCorrMatrix_le_one R m n (hbound m n)
    have hsq_ge := (show Real.pi ^ 2 / 16 = (Real.pi / 4) ^ 2 by ring).trans_le
      (pow_le_pow_left₀ (by positivity) hge 2)
    have := pow_le_pow_left₀ (by linarith [Real.pi_pos]) hle 2
    rw [abs_of_nonneg (sub_nonneg.mpr hsq_ge)]; linarith [sq_nonneg Real.pi]
  have hsum := (Finset.abs_sum_le_sum_abs _ _).trans (sum_fin_prod_split_le P hε
    (fun p _ ↦ hpt_le1 p.1 p.2) fun p hp ↦ by
      rw [envelopeCorrMatrix_of_ne R (fun h ↦ hp (by rw [← Prod.eta p, h]; exact hdiag p.2))]
      exact hfar p hp)
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp)
/-- Uniform 2D planar trace-square error bound valid for all $N_h$ and all $N \ge 1$. -/
theorem abs_trace_sq_envelopeCorrMatrix_planar_sub_le {l w l_0 lam : ℝ} (hl : 0 < l) (hw : 0 < w)
    (hlam : 0 < lam) {ε : ℝ} (hε : 0 < ε) : ∃ R_0 : ℕ, ∀ (N_h N : ℕ), 1 ≤ N → |(1 / (N : ℝ) ^ 2)
    * (envelopeCorrMatrix (spatialCorrMatrix N_h l w l_0 lam N) * envelopeCorrMatrix
    (spatialCorrMatrix N_h l w l_0 lam N)).trace - Real.pi ^ 2 / 16| ≤ (2 * (R_0 : ℝ) + 1) ^ 2 /
    (N : ℝ) + ε := by classical
  obtain ⟨R_0, hR0⟩ := exists_planar_far_envelopeCorr_sq_sub_lt (l_0 := l_0) hl hw hlam hε
  refine ⟨R_0, fun N_h N hN ↦ ?_⟩; have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let P : Fin N × Fin N → Prop := fun p ↦
    Int.natAbs ((elemYIndex N_h (p.1.val + 1) : ℤ) - elemYIndex N_h (p.2.val + 1)) ≤ R_0 ∧
    Int.natAbs ((elemZIndex N_h (p.1.val + 1) : ℤ) - elemZIndex N_h (p.2.val + 1)) ≤ R_0
  refine (abs_trace_sq_envelopeCorrMatrix_sub_le_of_filter hN
    (isSymm_spatialCorrMatrix N_h l w l_0 lam N) (abs_spatialCorrMatrix_le_one N_h l w l_0 lam N)
    P (fun _ ↦ by simp [P]) hε.le fun p hp ↦ (hR0 N_h N p.1 p.2 (by dsimp [P] at hp; omega)).le
    ).trans ?_
  have hdiv : ((Finset.univ.filter P).card : ℝ) / (N : ℝ) ^ 2 ≤ (2 * (R_0 : ℝ) + 1) ^ 2 / (N : ℝ)
    := (div_le_div_of_nonneg_right (card_planar_close_pairs_le N_h N R_0) (sq_nonneg (N :
    ℝ))).trans_eq (by field_simp)
  linarith
/-- Uniform 2D planar normalized variance bound for sample averages over `Fin N`. -/
theorem variance_avg_planar_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N_h N R_0 : ℕ}
    (hN : 1 ≤ N) {W : Fin N → Ω → ℝ} {a c_0 ε : ℝ} (hc0 : 0 ≤ c_0) (hε : 0 ≤ ε) (hvar_int : ∀ m,
    Integrable (fun ω ↦ (W m ω - a) ^ 2) μ) (hcov_int : ∀ m n, Integrable (fun ω ↦ (W m ω - a) *
    (W n ω - a)) μ) (hvar : ∀ m, ∫ ω, (W m ω - a) ^ 2 ∂μ ≤ c_0) (hcov_far : ∀ m n : Fin N, (R_0 <
    Int.natAbs ((elemYIndex N_h (m.val + 1) : ℤ) - elemYIndex N_h (n.val + 1)) ∨ R_0 < Int.natAbs
    ((elemZIndex N_h (m.val + 1) : ℤ) - elemZIndex N_h (n.val + 1))) → |∫ ω, (W m ω - a) * (W n ω
    - a) ∂μ| ≤ ε) : ∫ ω, ((1 / (N : ℝ)) * (∑ m : Fin N, W m ω) - a) ^ 2 ∂μ ≤ c_0 * (2 * (R_0 : ℝ)
    + 1) ^ 2 / (N : ℝ) + ε := by classical
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let P : Fin N × Fin N → Prop := fun p ↦
    Int.natAbs ((elemYIndex N_h (p.1.val + 1) : ℤ) - elemYIndex N_h (p.2.val + 1)) ≤ R_0 ∧
    Int.natAbs ((elemZIndex N_h (p.1.val + 1) : ℤ) - elemZIndex N_h (p.2.val + 1)) ≤ R_0
  refine (variance_avg_fin_filter_le hN hε P hvar_int hcov_int hvar fun p hp ↦ hcov_far p.1 p.2
    (by dsimp [P] at hp; omega)).trans ?_
  have hdiv : c_0 * ((Finset.univ.filter P).card : ℝ) / (N : ℝ) ^ 2 ≤ c_0 * (2 * (R_0 : ℝ) + 1) ^
    2 / (N : ℝ) := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (card_planar_close_pairs_le N_h N R_0) hc0) (sq_nonneg (N : ℝ))).trans_eq (by field_simp)
  linarith
/-- Uniform 2D planar complex $L^2$ sample-average convergence across arbitrary $N_h(k)$. -/
theorem tendsto_l2_avg_planar_complex {ι : Type*} {F : Filter ι} {N_h N : ι → ℕ} {l w l_0 lam :
    ℝ} (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) (hN : Tendsto N F atTop) {Ω : ι → Type*} [∀ k,
    MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} {W : ∀ k, Fin (N k) → Ω k → ℂ} {a : ℂ} {c_0 c
    : ℝ} (hc0 : 0 ≤ c_0) (hc : 0 ≤ c) (hvar_re_int : ∀ k m, Integrable (fun ω ↦ ((W k m ω).re -
    a.re) ^ 2) (μ k)) (hcov_re_int : ∀ k m n, Integrable (fun ω ↦ ((W k m ω).re - a.re) * ((W k n
    ω).re - a.re)) (μ k)) (hvar_re : ∀ k m, ∫ ω, ((W k m ω).re - a.re) ^ 2 ∂(μ k) ≤ c_0) (hcov_re
    : ∀ k (m n : Fin (N k)), m ≠ n → |∫ ω, ((W k m ω).re - a.re) * ((W k n ω).re - a.re) ∂(μ k)|
    ≤ |(envelopeCorr (spatialCorrMatrix (N_h k) l w l_0 lam (N k) m n ^ 2)) ^ 2 - Real.pi ^ 2 /
    16| * c) (hvar_im_int : ∀ k m, Integrable (fun ω ↦ ((W k m ω).im - a.im) ^ 2) (μ k))
    (hcov_im_int : ∀ k m n, Integrable (fun ω ↦ ((W k m ω).im - a.im) * ((W k n ω).im - a.im)) (μ
    k)) (hvar_im : ∀ k m, ∫ ω, ((W k m ω).im - a.im) ^ 2 ∂(μ k) ≤ c_0) (hcov_im : ∀ k (m n : Fin
    (N k)), m ≠ n → |∫ ω, ((W k m ω).im - a.im) * ((W k n ω).im - a.im) ∂(μ k)| ≤ |(envelopeCorr
    (spatialCorrMatrix (N_h k) l w l_0 lam (N k) m n ^ 2)) ^ 2 - Real.pi ^ 2 / 16| * c) : Tendsto
    (fun k ↦ ∫ ω, ‖(1 / (N k : ℂ)) * (∑ m : Fin (N k), W k m ω) - a‖ ^ 2 ∂(μ k)) F (nhds 0) := by
  refine tendsto_of_abs_sub_le_div_add hN fun ε hε ↦ ?_
  obtain ⟨R_0, hR0⟩ := exists_planar_far_envelopeCorr_sq_sub_lt (l_0 := l_0) hl hw hlam (ε := ε /
    (2 * (c + 1))) (by positivity)
  refine ⟨2 * c_0 * (2 * (R_0 : ℝ) + 1) ^ 2, fun k hk1 ↦ ?_⟩; have hpos : 0 < c + 1 := by linarith
  have hfb (m n : Fin (N k)) (hf : R_0 < Int.natAbs ((elemYIndex (N_h k) (m.val + 1) : ℤ) -
      elemYIndex (N_h k) (n.val + 1)) ∨ R_0 < Int.natAbs ((elemZIndex (N_h k) (m.val + 1) : ℤ) -
      elemZIndex (N_h k) (n.val + 1))) := ((mul_le_mul (hR0 (N_h k) (N k) m n hf).le
    (le_add_of_nonneg_right zero_le_one) hc (by positivity)).trans_eq
    (by rw [← div_div, div_mul_cancel₀ _ hpos.ne']))
  have hne {m n : Fin (N k)} (hf : R_0 < Int.natAbs ((elemYIndex (N_h k) (m.val + 1) : ℤ) -
      elemYIndex (N_h k) (n.val + 1)) ∨ R_0 < Int.natAbs ((elemZIndex (N_h k) (m.val + 1) : ℤ) -
      elemZIndex (N_h k) (n.val + 1))) : m ≠ n := by intro heq; rw [heq] at hf; simp at hf
  have hre_le := variance_avg_planar_le hk1 hc0 (half_pos hε).le (hvar_re_int k) (hcov_re_int k)
    (hvar_re k) fun m n hf ↦ (hcov_re k m n (hne hf)).trans (hfb m n hf)
  have him_le := variance_avg_planar_le hk1 hc0 (half_pos hε).le (hvar_im_int k) (hcov_im_int k)
    (hvar_im k) fun m n hf ↦ (hcov_im k m n (hne hf)).trans (hfb m n hf)
  have hint (g : Fin (N k) → Ω k → ℝ) (b : ℝ)
      (hi : ∀ m n, Integrable (fun ω ↦ (g m ω - b) * (g n ω - b)) (μ k)) :
      Integrable (fun ω ↦ ((1 / (N k : ℝ)) * (∑ m, g m ω) - b) ^ 2) (μ k) := by
    rw [fin_avg_sub_sq_eq hk1]; exact (integrable_finsetSum _ fun p _ ↦ hi p.1 p.2).const_mul _
  rw [sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ norm_sq_fin_avg_eq (W k) a ω),
    integral_add (hint _ _ (hcov_re_int k)) (hint _ _ (hcov_im_int k)),
    show 2 * c_0 * (2 * (R_0 : ℝ) + 1) ^ 2 / (N k : ℝ) =
      2 * (c_0 * (2 * (R_0 : ℝ) + 1) ^ 2 / (N k : ℝ)) by ring]
  linarith
/-- Uniform 2D planar Cesàro trace convergence along any filter $F$ with $N(k) \to \infty$. -/
theorem tendsto_trace_sq_envelopeCorrMatrix_planar {ι : Type*} {F : Filter ι} {N_h N : ι → ℕ} {l
    w l_0 lam : ℝ} (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) (hN : Tendsto N F atTop) : Tendsto
    (fun k ↦ (1 / (N k : ℝ) ^ 2) * (envelopeCorrMatrix (spatialCorrMatrix (N_h k) l w l_0 lam (N
    k)) * envelopeCorrMatrix (spatialCorrMatrix (N_h k) l w l_0 lam (N k))).trace) F (nhds
    (Real.pi ^ 2 / 16)) := tendsto_of_abs_sub_le_div_add hN fun _ hε ↦
  let ⟨R_0, hR0⟩ := abs_trace_sq_envelopeCorrMatrix_planar_sub_le (l_0 := l_0) hl hw hlam hε
  ⟨(2 * (R_0 : ℝ) + 1) ^ 2, fun k hk1 ↦ hR0 (N_h k) (N k) hk1⟩
/-- Specialization of `tendsto_trace_sq_envelopeCorrMatrix_planar` to $N_h(k) \times N_v(k)$. -/
theorem tendsto_trace_sq_envelopeCorrMatrix_numElements {ι : Type*} {F : Filter ι} {N_h N_v : ι →
    ℕ} {l w l_0 lam : ℝ} (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) (hN : Tendsto (fun k ↦
    numElements (N_h k) (N_v k)) F atTop) : Tendsto (fun k ↦ (1 / (numElements (N_h k) (N_v k) :
    ℝ) ^ 2) * (envelopeCorrMatrix (spatialCorrMatrix (N_h k) l w l_0 lam (numElements (N_h k)
    (N_v k))) * envelopeCorrMatrix (spatialCorrMatrix (N_h k) l w l_0 lam (numElements (N_h k)
    (N_v k)))).trace) F (nhds (Real.pi ^ 2 / 16)) := tendsto_trace_sq_envelopeCorrMatrix_planar
    hl hw hlam hN
/-- Scaled trace convergence for fixed $N_h$ as $N \to \infty$. -/
theorem tendsto_trace_sq_envelopeCorrMatrix_spatialCorrMatrix {N_h : ℕ} {l w l_0 lam : ℝ} (hl : 0
    < l) (hw : 0 < w) (hlam : 0 < lam) : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ) ^ 2) *
    (envelopeCorrMatrix (spatialCorrMatrix N_h l w l_0 lam N) * envelopeCorrMatrix
    (spatialCorrMatrix N_h l w l_0 lam N)).trace) atTop (nhds (Real.pi ^ 2 / 16)) :=
    tendsto_trace_sq_envelopeCorrMatrix_planar (N_h := fun _ ↦ N_h) hl hw hlam tendsto_id
/-! ### Section 3: Proposition 3 Channel Hardening & Remark 4 Correlation Invariance -/

private theorem tendsto_prob_norm_sq_of_tendsto_prob_family {ι : Type*} {F : Filter ι} {Ω : ι →
    Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} {Z : ∀ k, Ω k → ℂ} {a : ℂ} (hZ :
    ∀ δ > 0, Tendsto (fun k ↦ (μ k) {ω | δ ≤ ‖Z k ω - a‖}) F (nhds 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun k ↦ (μ k) {ω | δ ≤ |‖Z k ω‖ ^ 2 - ‖a‖ ^ 2|}) F (nhds 0) := by
  let η := min 1 (δ / (2 * ‖a‖ + 1))
  have hη : 0 < η := lt_min zero_lt_one (div_pos hδ (by positivity))
  have hsub (k : ι) : {ω | δ ≤ |‖Z k ω‖ ^ 2 - ‖a‖ ^ 2|} ⊆ {ω | η ≤ ‖Z k ω - a‖} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢; by_contra hlt; push Not at hlt
    have hdiff := abs_norm_sub_norm_le (Z k ω) a
    have hZ_le : ‖Z k ω‖ ≤ ‖a‖ + 1 := by
      linarith [(le_abs_self _).trans hdiff, hlt.trans_le (min_le_left _ _)]
    have hnn_sum : 0 ≤ ‖Z k ω‖ + ‖a‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hprod : |‖Z k ω‖ ^ 2 - ‖a‖ ^ 2| < δ := by
      rw [show ‖Z k ω‖ ^ 2 - ‖a‖ ^ 2 = (‖Z k ω‖ - ‖a‖) * (‖Z k ω‖ + ‖a‖) by ring, abs_mul,
        abs_of_nonneg hnn_sum]
      exact (mul_le_mul hdiff (by linarith) hnn_sum (norm_nonneg _)).trans_lt
        ((mul_lt_mul_of_pos_right (hlt.trans_le (min_le_right _ _)) (by positivity)).trans_eq
          (div_mul_cancel₀ δ (by positivity)))
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hZ η hη)
    (Filter.Eventually.of_forall fun _ ↦ by positivity)
    (Filter.Eventually.of_forall fun k ↦ measure_mono (hsub k))
/-- Continuous mapping lemma for convergence in probability under $z \mapsto \|z\|^2$. -/
theorem tendsto_prob_norm_sq_of_tendsto_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z :
    ℕ → Ω → ℂ} {a : ℂ} (hZ : ∀ δ > 0, Tendsto (fun N : ℕ ↦ μ {ω | δ ≤ ‖Z N ω - a‖}) atTop (nhds
    0)) {δ : ℝ} (hδ : 0 < δ) : Tendsto (fun N : ℕ ↦ μ {ω | δ ≤ |‖Z N ω‖ ^ 2 - ‖a‖ ^ 2|}) atTop
    (nhds 0) := tendsto_prob_norm_sq_of_tendsto_prob_family hZ hδ
/-- Varying-measure channel hardening in probability along an arbitrary filter $F$. -/
theorem prop3_channelHardening_prob_family {ι : Type*} {F : Filter ι} {Ω : ι → Type*} [∀ k,
    MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} [∀ k, IsFiniteMeasure (μ k)] {Z : ∀ k, Ω k →
    ℂ} {a : ℂ} (hint : ∀ᶠ k in F, Integrable (fun ω ↦ ‖Z k ω - a‖ ^ 2) (μ k)) (hl2 : Tendsto (fun
    k ↦ ∫ ω, ‖Z k ω - a‖ ^ 2 ∂(μ k)) F (nhds 0)) {δ : ℝ} (hδ : 0 < δ) : Tendsto (fun k ↦ (μ k) {ω
    | δ ≤ |‖Z k ω‖ ^ 2 - ‖a‖ ^ 2|}) F (nhds 0) := by
  refine tendsto_prob_norm_sq_of_tendsto_prob_family (fun η hη ↦ ?_) hδ
  refine (tendsto_measure_of_tendsto_measureReal (tendsto_measureReal_of_tendsto_l2_sq hint hl2
    hη)).congr fun k ↦ ?_
  congr 1; ext ω; simp [abs_of_nonneg (norm_nonneg _)]
/-- Channel hardening in probability for the scaled composite channel gain $H_u / N^2$. -/
theorem prop3_channelHardening_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {u h : Ω → ℕ → ℂ} {phi : Ω → ℕ → ℝ} {ε_u c_0 : ℝ} (hc0 : 0 ≤ c_0)
    (hvar_re_int : ∀ k, Integrable (fun ω ↦ (‖u ω k‖ * ‖h ω k‖ * Real.cos (phi ω k) - (Real.pi /
    4) * ε_u) ^ 2) μ) (hcov_re_int : ∀ i j, Integrable (fun ω ↦ (‖u ω i‖ * ‖h ω i‖ * Real.cos
    (phi ω i) - (Real.pi / 4) * ε_u) * (‖u ω j‖ * ‖h ω j‖ * Real.cos (phi ω j) - (Real.pi / 4) *
    ε_u)) μ) (hvar_re : ∀ k, ∫ ω, (‖u ω k‖ * ‖h ω k‖ * Real.cos (phi ω k) - (Real.pi / 4) * ε_u)
    ^ 2 ∂μ ≤ c_0) (hcov_re_decay : ∀ ε > 0, ∃ K_0 : ℕ, ∀ i j : ℕ, K_0 < Int.natAbs ((i : ℤ) - (j
    : ℤ)) → |∫ ω, (‖u ω i‖ * ‖h ω i‖ * Real.cos (phi ω i) - (Real.pi / 4) * ε_u) * (‖u ω j‖ * ‖h
    ω j‖ * Real.cos (phi ω j) - (Real.pi / 4) * ε_u) ∂μ| < ε) (hvar_im_int : ∀ k, Integrable (fun
    ω ↦ (‖u ω k‖ * ‖h ω k‖ * Real.sin (phi ω k) - 0) ^ 2) μ) (hcov_im_int : ∀ i j, Integrable
    (fun ω ↦ (‖u ω i‖ * ‖h ω i‖ * Real.sin (phi ω i) - 0) * (‖u ω j‖ * ‖h ω j‖ * Real.sin (phi ω
    j) - 0)) μ) (hvar_im : ∀ k, ∫ ω, (‖u ω k‖ * ‖h ω k‖ * Real.sin (phi ω k) - 0) ^ 2 ∂μ ≤ c_0)
    (hcov_im_decay : ∀ ε > 0, ∃ K_0 : ℕ, ∀ i j : ℕ, K_0 < Int.natAbs ((i : ℤ) - (j : ℤ)) → |∫ ω,
    (‖u ω i‖ * ‖h ω i‖ * Real.sin (phi ω i) - 0) * (‖u ω j‖ * ‖h ω j‖ * Real.sin (phi ω j) - 0)
    ∂μ| < ε) {δ : ℝ} (hδ : 0 < δ) : Tendsto (fun N : ℕ ↦ μ {ω | δ ≤ |(1 / (N : ℝ) ^ 2) *
    compositeGain (fun n : Fin N ↦ u ω n) (fun n : Fin N ↦ h ω n) (fun n : Fin N ↦ phi ω n) -
    (Real.pi ^ 2 / 16) * ε_u ^ 2|}) atTop (nhds 0) := by
  let W : ℕ → Ω → ℂ := fun k ω ↦
    ((‖u ω k‖ * ‖h ω k‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (phi ω k : ℂ))
  let a : ℂ := (((Real.pi / 4) * ε_u : ℝ) : ℂ)
  have hW_re (k : ℕ) (ω : Ω) : (W k ω).re = ‖u ω k‖ * ‖h ω k‖ * Real.cos (phi ω k) := by
    simp [W, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  have hW_im (k : ℕ) (ω : Ω) : (W k ω).im = ‖u ω k‖ * ‖h ω k‖ * Real.sin (phi ω k) := by
    simp [W, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
  refine (tendsto_prob_norm_sq_of_tendsto_prob (fun _ hη ↦ lemma1_wlln_correlated_complex (W :=
    W) (a := a) hc0 (by simpa [hW_re, a] using hvar_re_int)
    (by simpa [hW_re, a] using hcov_re_int) (by simpa [hW_re, a] using hvar_re)
    (by simpa [hW_re, a] using hcov_re_decay) (by simpa [hW_im, a] using hvar_im_int)
    (by simpa [hW_im, a] using hcov_im_int) (by simpa [hW_im, a] using hvar_im)
    (by simpa [hW_im, a] using hcov_im_decay) hη) hδ).congr fun N ↦ ?_
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]
  have ha_sq : ‖a‖ ^ 2 = (Real.pi ^ 2 / 16) * ε_u ^ 2 := by
    dsimp [a]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, mul_pow, div_pow, one_pow, ←
    Fin.sum_univ_eq_sum_range (fun k ↦ W k ω), ← compositeGain_def, ha_sq]
/-- Uncorrelated envelope correlation matrix for $R = I_N$. -/
def uncorrEnvelopeCorrMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := envelopeCorrMatrix (1 : Matrix
    (Fin N) (Fin N) ℝ)
theorem uncorrEnvelopeCorrMatrix_def (N : ℕ) : uncorrEnvelopeCorrMatrix N = envelopeCorrMatrix (1
    : Matrix (Fin N) (Fin N) ℝ) := (rfl)
@[simp] theorem uncorrEnvelopeCorrMatrix_apply (N : ℕ) (m n : Fin N) : uncorrEnvelopeCorrMatrix N
    m n = if m = n then 1 else Real.pi / 4 := by
  by_cases h : m = n; · simp [uncorrEnvelopeCorrMatrix, h]
  · rw [uncorrEnvelopeCorrMatrix_def, envelopeCorrMatrix_of_ne _ h, Matrix.one_apply_ne h,
      zero_pow two_ne_zero, envelopeCorr_zero, ite_eq_right_iff.mpr (fun heq ↦ absurd heq h)]
/-- Closed-form trace of $\bar{\mathbf{R}}_{\mathrm{uncorr}, N}^2$. -/
theorem trace_mul_self_uncorrEnvelopeCorrMatrix (N : ℕ) : (uncorrEnvelopeCorrMatrix N *
    uncorrEnvelopeCorrMatrix N).trace = (N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * (Real.pi ^ 2 / 16) :=
    by
  rw [uncorrEnvelopeCorrMatrix_def, trace_mul_self_envelopeCorrMatrix Matrix.isSymm_one]; congr 1
  have hinner (m : Fin N) :
      ∑ n ∈ Finset.univ.erase m, (envelopeCorrMatrix (1 : Matrix (Fin N) (Fin N) ℝ) m n) ^ 2 =
        (((N - 1 : ℕ) : ℝ)) * (Real.pi ^ 2 / 16) := by
    have hpt (n : Fin N) (hn : n ∈ Finset.univ.erase m) :
        (envelopeCorrMatrix (1 : Matrix (Fin N) (Fin N) ℝ) m n) ^ 2 = Real.pi ^ 2 / 16 := by
      have hne : m ≠ n := (Finset.mem_erase.mp hn).1.symm
      rw [envelopeCorrMatrix_of_ne _ hne, Matrix.one_apply_ne hne, zero_pow two_ne_zero,
        envelopeCorr_zero]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos N with rfl | hN; · simp
  · rw [Nat.cast_sub hN]; ring
/-- Scaled trace convergence for the uncorrelated envelope correlation matrix. -/
theorem tendsto_trace_sq_uncorrEnvelopeCorrMatrix : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ) ^ 2) *
    (uncorrEnvelopeCorrMatrix N * uncorrEnvelopeCorrMatrix N).trace) atTop (nhds (Real.pi ^ 2 /
    16)) := by
  have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero.comp
    tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ ↦ (1 - (N : ℝ)⁻¹) * (Real.pi ^ 2 / 16) + (N : ℝ)⁻¹) atTop (nhds
    ((1 - 0) * (Real.pi ^ 2 / 16) + 0)) := ((tendsto_const_nhds.sub hinv).mul
    tendsto_const_nhds).add hinv
  rw [sub_zero, one_mul, add_zero] at hlim; refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [trace_mul_self_uncorrEnvelopeCorrMatrix]; field_simp; ring
/-- General 1D Cesàro trace convergence for correlation matrices with off-diagonal decay. -/
theorem tendsto_trace_sq_envelopeCorrMatrix_of_decay {R : ∀ N : ℕ, Matrix (Fin N) (Fin N) ℝ}
    (hsymm : ∀ N, (R N).IsSymm) (hbound : ∀ N m n, |R N m n| ≤ 1) (hdecay : ∀ ε > 0, ∃ K_0 : ℕ, ∀
    N (m n : Fin N), K_0 < Int.natAbs ((m.val : ℤ) - (n.val : ℤ)) → |(envelopeCorr (R N m n ^ 2))
    ^ 2 - Real.pi ^ 2 / 16| < ε) : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ) ^ 2) * (envelopeCorrMatrix
    (R N) * envelopeCorrMatrix (R N)).trace) atTop (nhds (Real.pi ^ 2 / 16)) := by classical
  refine tendsto_of_abs_sub_le_div_add (N := fun N ↦ N) tendsto_id fun ε hε ↦ ?_
  obtain ⟨K_0, hK0⟩ := hdecay ε hε; refine ⟨2 * (K_0 : ℝ) + 1, fun N hN1 ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hle := abs_trace_sq_envelopeCorrMatrix_sub_le_of_filter hN1 (hsymm N) (hbound N)
    (fun p ↦ Int.natAbs ((p.1.val : ℤ) - (p.2.val : ℤ)) ≤ K_0) (fun _ ↦ by simp)
    hε.le fun p hp ↦ (hK0 N p.1 p.2 (by omega)).le
  have hband : (((Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦ Int.natAbs ((p.1.val : ℤ)
    - (p.2.val : ℤ)) ≤ K_0).card : ℝ) / (N : ℝ) ^ 2 ≤ (2 * (K_0 : ℝ) + 1) / (N : ℝ) :=
    (div_le_div_of_nonneg_right (fin_band_card_le N K_0) (sq_nonneg (N : ℝ))).trans_eq
    (by field_simp)
  linarith
/-- Filter-general scaled mean convergence for $\mathbb{E}[H_u] / N(k)^2$. -/
theorem prop3_expectedCompositeGain_div_sq_tendsto_filter {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    (hN : Tendsto N F atTop) {R_bar : ∀ k, Matrix (Fin (N k)) (Fin (N k)) ℝ} (htrace : Tendsto
    (fun k ↦ (1 / (N k : ℝ) ^ 2) * (R_bar k * R_bar k).trace) F (nhds (Real.pi ^ 2 / 16))) (ε_u :
    ℝ) : Tendsto (fun k ↦ (1 / (N k : ℝ) ^ 2) * expectedCompositeGain (R_bar k) ε_u) F (nhds
    ((Real.pi ^ 2 / 16) * ε_u ^ 2)) := by
  have hinv : Tendsto (fun k ↦ (N k : ℝ)⁻¹ * (1 - ε_u ^ 2)) F (nhds (0 * (1 - ε_u ^ 2))) :=
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)).mul_const (1 - ε_u ^ 2)
  rw [zero_mul] at hinv
  have hlim : Tendsto (fun k ↦ (N k : ℝ)⁻¹ * (1 - ε_u ^ 2) + ((1 / (N k : ℝ) ^ 2) * (R_bar k *
    R_bar k).trace) * ε_u ^ 2) F (nhds (0 + (Real.pi ^ 2 / 16) * ε_u ^ 2)) := hinv.add
    (htrace.mul_const (ε_u ^ 2))
  rw [zero_add] at hlim; refine hlim.congr' ?_
  filter_upwards [hN.eventually_gt_atTop 0] with k hk
  have : (N k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [expectedCompositeGain_def]; field_simp
/-- Scaled mean convergence $\frac{1}{N^2}\mathbb{E}[H_u] \to \frac{\pi^2}{16}\epsilon_u^2$. -/
theorem prop3_expectedCompositeGain_div_sq_tendsto {R_bar : ∀ N : ℕ, Matrix (Fin N) (Fin N) ℝ}
    (htrace : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ) ^ 2) * (R_bar N * R_bar N).trace) atTop (nhds
    (Real.pi ^ 2 / 16))) (ε_u : ℝ) : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ) ^ 2) *
    expectedCompositeGain (R_bar N) ε_u) atTop (nhds ((Real.pi ^ 2 / 16) * ε_u ^ 2)) :=
    prop3_expectedCompositeGain_div_sq_tendsto_filter tendsto_id htrace ε_u
/-! ### Section 4: Sixth-Moment $O(1 / N^4)$ Variance Convergence Engine -/

private theorem sq_sub_sq_le_of_sixth_pow {z α M d : ℝ} (hz : 0 ≤ z) (hα : 0 ≤ α) (hM : 0 < M)
    (hd_ge : |z - α| ≤ d) (hd_le : d ≤ z + α) : (z ^ 2 - α ^ 2) ^ 2 ≤ (M + 2 * α) ^ 2 * d ^ 2 +
    (1 / M ^ 2) * (z + α) ^ 6 := by
  have hd_nn : 0 ≤ d := (abs_nonneg _).trans hd_ge
  have hbase : (z ^ 2 - α ^ 2) ^ 2 ≤ d ^ 2 * (z + α) ^ 2 :=
    (show (z ^ 2 - α ^ 2) ^ 2 = |z - α| ^ 2 * (z + α) ^ 2 by rw [sq_abs]; ring).trans_le
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hd_ge 2) (sq_nonneg _))
  rcases le_or_gt d M with hcase | hcase
  · have hz_le : z + α ≤ M + 2 * α := by linarith [(le_abs_self (z - α)).trans hd_ge]
    have h1 : d ^ 2 * (z + α) ^ 2 ≤ (M + 2 * α) ^ 2 * d ^ 2 := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg hz hα) hz_le 2) (sq_nonneg d)
    linarith [hbase, h1, show 0 ≤ (1 / M ^ 2) * (z + α) ^ 6 by positivity]
  · have hM2 : M ^ 2 ≤ (z + α) ^ 2 := pow_le_pow_left₀ hM.le (hcase.le.trans hd_le) 2
    have h1 : d ^ 2 * (z + α) ^ 2 ≤ (z + α) ^ 4 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd_nn hd_le 2)
        (sq_nonneg _)).trans_eq (by ring)
    have h2 : (z + α) ^ 4 ≤ (1 / M ^ 2) * (z + α) ^ 6 := by
      rw [one_div_mul_eq_div, le_div_iff₀' (sq_pos_of_pos hM)]
      exact (mul_le_mul_of_nonneg_right hM2 (by positivity)).trans_eq (by ring)
    linarith [hbase, h1, h2, show 0 ≤ (M + 2 * α) ^ 2 * d ^ 2 by positivity]
private theorem add_pow_six_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : (x + y) ^ 6 ≤ 64 * (x ^ 6 +
    y ^ 6) := by
  rcases le_total x y with hxy | hyx
  · exact (pow_le_pow_left₀ (add_nonneg hx hy) (by linarith : x + y ≤ 2 * y) 6).trans
      (by linarith [show (2 * y) ^ 6 = 64 * y ^ 6 by ring, pow_nonneg hx 6])
  · exact (pow_le_pow_left₀ (add_nonneg hx hy) (by linarith : x + y ≤ 2 * x) 6).trans
      (by linarith [show (2 * x) ^ 6 = 64 * x ^ 6 by ring, pow_nonneg hy 6])
private theorem integrable_norm_sq_and_diff_of_sixth {Ω : Type*} [MeasurableSpace Ω] {μ : Measure
    Ω} [IsFiniteMeasure μ] {Z : Ω → ℂ} (a : ℂ) (hmeas : AEStronglyMeasurable Z μ) (h6 :
    Integrable (fun ω ↦ ‖Z ω‖ ^ 6) μ) : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ ∧ Integrable (fun ω ↦ ‖Z
    ω - a‖ ^ 2) μ ∧ Integrable (fun ω ↦ (‖Z ω‖ + ‖a‖) ^ 6) μ ∧ Integrable (fun ω ↦ (‖Z ω‖ ^ 2 -
    ‖a‖ ^ 2) ^ 2) μ := by
  have hZ2 : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ := by
    refine ((integrable_const (1 : ℝ)).add h6).mono' (hmeas.norm.pow 2)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
    rcases le_total ‖Z ω‖ 1 with hle | hge
    · linarith [pow_le_pow_left₀ (norm_nonneg _) hle 2, pow_nonneg (norm_nonneg (Z ω)) 6]
    · have h1 := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 4) hge) (sq_nonneg ‖Z ω‖)
      linarith [show ‖Z ω‖ ^ 2 * 1 = ‖Z ω‖ ^ 2 by ring,
        show ‖Z ω‖ ^ 2 * ‖Z ω‖ ^ 4 = ‖Z ω‖ ^ 6 by ring]
  have hZa2 : Integrable (fun ω ↦ ‖Z ω - a‖ ^ 2) μ := ((hZ2.add
    (integrable_const (‖a‖ ^ 2))).const_mul 2).mono' ((hmeas.sub
    aestronglyMeasurable_const).norm.pow 2) (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (Z ω) a) 2,
        sq_nonneg (‖Z ω‖ - ‖a‖)])
  have hsum6 : Integrable (fun ω ↦ (‖Z ω‖ + ‖a‖) ^ 6) μ := ((h6.add
    (integrable_const (‖a‖ ^ 6))).const_mul 64).mono' ((hmeas.norm.add
    aestronglyMeasurable_const).pow 6) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) 6)]
      exact add_pow_six_le (norm_nonneg _) (norm_nonneg _))
  have hsq4 : Integrable (fun ω ↦ (‖Z ω‖ ^ 2 - ‖a‖ ^ 2) ^ 2) μ :=
    ((hZa2.const_mul ((1 + 2 * ‖a‖) ^ 2)).add (hsum6.const_mul (1 / 1 ^ 2))).mono'
      (((hmeas.norm.pow 2).sub aestronglyMeasurable_const).pow 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sq_sub_sq_le_of_sixth_pow (norm_nonneg _)
          (norm_nonneg _) zero_lt_one (abs_norm_sub_norm_le (Z ω) a) (norm_sub_le (Z ω) a))
  exact ⟨hZ2, hZa2, hsum6, hsq4⟩
/-- Fourth-moment convergence $\mathbb{E}[(\|Z_k\|^2 - \|a\|^2)^2] \to 0$. -/
theorem tendsto_l2_norm_sq_sub_of_l2_and_sixth_moment {ι : Type*} {F : Filter ι} {Ω : ι → Type*}
    [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)] {Z :
    ∀ k, Ω k → ℂ} {a : ℂ} {C_6 : ℝ} (hZ_meas : ∀ k, AEStronglyMeasurable (Z k) (μ k)) (hZ6_int :
    ∀ k, Integrable (fun ω ↦ ‖Z k ω‖ ^ 6) (μ k)) (hZ6_bound : ∀ᶠ k in F, ∫ ω, ‖Z k ω‖ ^ 6 ∂(μ k)
    ≤ C_6) (hl2 : Tendsto (fun k ↦ ∫ ω, ‖Z k ω - a‖ ^ 2 ∂(μ k)) F (nhds 0)) : Tendsto (fun k ↦ ∫
    ω, (‖Z k ω‖ ^ 2 - ‖a‖ ^ 2) ^ 2 ∂(μ k)) F (nhds 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε; let B := 64 * (max C_6 0 + ‖a‖ ^ 6) + 1
  have hB_pos : 0 < B := by dsimp [B]; positivity
  let M := Real.sqrt (2 * B / ε); have hM_pos : 0 < M := Real.sqrt_pos.mpr (by positivity)
  have htail : (1 / M ^ 2) * B = ε / 2 := by
    rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * B / ε)]; field_simp
  have hcoeff_pos : 0 < (M + 2 * ‖a‖) ^ 2 + 1 := by positivity
  filter_upwards [hZ6_bound, hl2.eventually (Metric.ball_mem_nhds 0 (div_pos (half_pos hε)
    hcoeff_pos))] with k hk6 hkl2
  obtain ⟨_, hZa2, hsum6, hsq4⟩ := integrable_norm_sq_and_diff_of_sixth a (hZ_meas k) (hZ6_int k)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hkl2 ⊢
  have hint_bound : ∫ ω, (‖Z k ω‖ ^ 2 - ‖a‖ ^ 2) ^ 2 ∂(μ k) ≤ (M + 2 * ‖a‖) ^ 2 *
      (∫ ω, ‖Z k ω - a‖ ^ 2 ∂(μ k)) + (1 / M ^ 2) * ∫ ω, (‖Z k ω‖ + ‖a‖) ^ 6 ∂(μ k) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hZa2.const_mul _) (hsum6.const_mul _)]
    exact integral_mono hsq4 ((hZa2.const_mul _).add (hsum6.const_mul _)) fun ω ↦
      sq_sub_sq_le_of_sixth_pow (norm_nonneg _) (norm_nonneg _) hM_pos
        (abs_norm_sub_norm_le (Z k ω) a) (norm_sub_le (Z k ω) a)
  have hsum6_le : ∫ ω, (‖Z k ω‖ + ‖a‖) ^ 6 ∂(μ k) ≤ B := by
    have hdom : Integrable (fun ω ↦ 64 * (‖Z k ω‖ ^ 6 + ‖a‖ ^ 6)) (μ k) :=
      ((hZ6_int k).add (integrable_const (‖a‖ ^ 6))).const_mul 64
    have hmono := integral_mono hsum6 hdom fun ω ↦ add_pow_six_le (norm_nonneg _) (norm_nonneg _)
    rw [integral_const_mul, integral_add (hZ6_int k) (integrable_const (‖a‖ ^ 6)),
      integral_const, probReal_univ, one_smul] at hmono
    linarith [hmono, hk6.trans (le_max_left C_6 0)]
  have hfirst_lt := (mul_le_mul_of_nonneg_right (by linarith : (M + 2 * ‖a‖) ^ 2 ≤
    (M + 2 * ‖a‖) ^ 2 + 1) (integral_nonneg fun _ ↦ sq_nonneg _)).trans_lt
    ((mul_lt_mul_of_pos_left hkl2 hcoeff_pos).trans_eq (mul_div_cancel₀ _ hcoeff_pos.ne'))
  have hsecond_le := (mul_le_mul_of_nonneg_left hsum6_le (by positivity)).trans_eq htail
  linarith
/-- Variance convergence $\mathrm{Var}[\|Z_k\|^2] \to 0$ under bounded sixth moments. -/
theorem tendsto_var_norm_sq_of_l2_and_sixth_moment {ι : Type*} {F : Filter ι} {Ω : ι → Type*} [∀
    k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)] {Z : ∀
    k, Ω k → ℂ} {a : ℂ} {C_6 : ℝ} (hZ_meas : ∀ k, AEStronglyMeasurable (Z k) (μ k)) (hZ6_int : ∀
    k, Integrable (fun ω ↦ ‖Z k ω‖ ^ 6) (μ k)) (hZ6_bound : ∀ᶠ k in F, ∫ ω, ‖Z k ω‖ ^ 6 ∂(μ k) ≤
    C_6) (hl2 : Tendsto (fun k ↦ ∫ ω, ‖Z k ω - a‖ ^ 2 ∂(μ k)) F (nhds 0)) : Tendsto (fun k ↦ ∫ ω,
    (‖Z k ω‖ ^ 2 - ∫ ω', ‖Z k ω'‖ ^ 2 ∂(μ k)) ^ 2 ∂(μ k)) F (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_l2_norm_sq_sub_of_l2_and_sixth_moment hZ_meas hZ6_int hZ6_bound hl2)
    (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (Filter.Eventually.of_forall fun k ↦ ?_)
  obtain ⟨hZ2, _, _, hsq4⟩ := integrable_norm_sq_and_diff_of_sixth a (hZ_meas k) (hZ6_int k)
  set m := ∫ ω', ‖Z k ω'‖ ^ 2 ∂(μ k); set c := ‖a‖ ^ 2
  have hsub_int : Integrable (fun ω ↦ ‖Z k ω‖ ^ 2 - m) (μ k) := hZ2.sub (integrable_const m)
  have hlin_int : Integrable (fun ω ↦ 2 * (m - c) * (‖Z k ω‖ ^ 2 - m) + (m - c) ^ 2) (μ k) :=
    (hsub_int.const_mul (2 * (m - c))).add (integrable_const _)
  have hlin_val : ∫ ω, (2 * (m - c) * (‖Z k ω‖ ^ 2 - m) + (m - c) ^ 2) ∂(μ k) = (m - c) ^ 2 := by
    rw [integral_add (hsub_int.const_mul (2 * (m - c))) (integrable_const ((m - c) ^ 2)),
      integral_const_mul, integral_sub hZ2 (integrable_const m), integral_const, probReal_univ,
      one_smul, sub_self, mul_zero, zero_add, integral_const, probReal_univ, one_smul]
  have hvar_eq : (fun ω ↦ (‖Z k ω‖ ^ 2 - m) ^ 2) =
      fun ω ↦ (‖Z k ω‖ ^ 2 - c) ^ 2 - (2 * (m - c) * (‖Z k ω‖ ^ 2 - m) + (m - c) ^ 2) := by
    ext ω; ring
  rw [hvar_eq, integral_sub hsq4 hlin_int, hlin_val]; linarith [sq_nonneg (m - c)]
/-- Filter-general $O(1 / N(k)^4)$ variance convergence for composite channel gains $H_u(k)$. -/
theorem tendsto_scaled_var_compositeGain_of_l2_and_sixth_moment {ι : Type*} {F : Filter ι} {N : ι
    → ℕ} (hN : Tendsto N F atTop) {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure
    (Ω k)} [∀ k, IsProbabilityMeasure (μ k)] {Z : ∀ k, Ω k → ℂ} {H_u : ∀ k, Ω k → ℝ} {a : ℂ} {C_6
    : ℝ} (hZ_meas : ∀ k, AEStronglyMeasurable (Z k) (μ k)) (hZ6_int : ∀ k, Integrable (fun ω ↦ ‖Z
    k ω‖ ^ 6) (μ k)) (hZ6_bound : ∀ᶠ k in F, ∫ ω, ‖Z k ω‖ ^ 6 ∂(μ k) ≤ C_6) (hl2 : Tendsto (fun k
    ↦ ∫ ω, ‖Z k ω - a‖ ^ 2 ∂(μ k)) F (nhds 0)) (hH_eq : ∀ᶠ k in F, ∀ ω, ‖Z k ω‖ ^ 2 = (1 / (N k :
    ℝ) ^ 2) * H_u k ω) : Tendsto (fun k ↦ (1 / (N k : ℝ) ^ 4) * ∫ ω, (H_u k ω - ∫ ω', H_u k ω'
    ∂(μ k)) ^ 2 ∂(μ k)) F (nhds 0) := by
  refine (tendsto_var_norm_sq_of_l2_and_sixth_moment hZ_meas hZ6_int hZ6_bound hl2).congr' ?_
  filter_upwards [hN.eventually_gt_atTop 0, hH_eq] with k hk hHk
  have hNk_ne : (N k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hmean : ∫ ω', ‖Z k ω'‖ ^ 2 ∂(μ k) = (1 / (N k : ℝ) ^ 2) * ∫ ω', H_u k ω' ∂(μ k) := by
    simp_rw [hHk, integral_const_mul]
  rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [hHk ω, hmean]; field_simp
/-- Sequential $N \to \infty$ specialization: $\frac{1}{N^4}\mathrm{Var}[H_u(N)] \to 0$. -/
theorem tendsto_scaled_var_compositeGain_atTop {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ :
    ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (μ N)] {Z : ∀ N, Ω N → ℂ} {H_u : ∀ N, Ω N → ℝ}
    {a : ℂ} {C_6 : ℝ} (hZ_meas : ∀ N, AEStronglyMeasurable (Z N) (μ N)) (hZ6_int : ∀ N,
    Integrable (fun ω ↦ ‖Z N ω‖ ^ 6) (μ N)) (hZ6_bound : ∀ᶠ N in atTop, ∫ ω, ‖Z N ω‖ ^ 6 ∂(μ N) ≤
    C_6) (hl2 : Tendsto (fun N : ℕ ↦ ∫ ω, ‖Z N ω - a‖ ^ 2 ∂(μ N)) atTop (nhds 0)) (hH_eq : ∀ᶠ N
    in atTop, ∀ ω, ‖Z N ω‖ ^ 2 = (1 / (N : ℝ) ^ 2) * H_u N ω) : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)
    ^ 4) * ∫ ω, (H_u N ω - ∫ ω', H_u N ω' ∂(μ N)) ^ 2 ∂(μ N)) atTop (nhds 0) :=
    tendsto_scaled_var_compositeGain_of_l2_and_sixth_moment tendsto_id hZ_meas hZ6_int hZ6_bound
    hl2 hH_eq
end Papers.arxiv_2112_11512
