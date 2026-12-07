module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinpeng Li, Gaofeng Zong, "On the necessary
   and sufficient conditions for Peng's law of large numbers under sublinear expectations",
   arXiv:2106.00902, https://arxiv.org/abs/2106.00902. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00902.CanonicalWLLN
public import Papers.arxiv_2106_00902.Ottaviani

import Papers.arxiv_2106_00902.CanonicalMartingaleChebyshev

/-!
# Necessary and Sufficient Conditions for Peng's Law of Large Numbers on Canonical Space

This module formalizes Theorem 3.2 (equation `(3.3)`) of Li and Zong
(`arXiv:2106.00902`), characterizing convergence of `𝔼^𝓟[φ(Sₙ / n)]` to `max_{μ_lo ≤ μ ≤ μ_hi} φ(μ)`
for every `φ ∈ C_b(ℝ)` on `CanonicalSpace := ℕ → ℝ` under `canonicalIIDLawSet 𝓟₀`.

## Main declarations

* `Papers.arxiv_2106_00902.tendsto_upperExpectation_canonicalPartialSum_div_iff`:
  Theorem 3.2 (eq. `(3.3)`), proving that for nonempty, convex,
  narrowly compact `𝓟₀` and `μ_lo ≤ μ_hi`,
  `∀ φ : ℝ →ᵇ ℝ, 𝔼^𝓟[φ(Sₙ / n)] → max_{μ_lo ≤ μ ≤ μ_hi} φ(μ)` holds if and only if
  (i) `n * V(|X₀| ≥ n) → 0`, (ii) `upperTruncMean 𝓟 n → μ_hi`, and
  (iii) `lowerTruncMean 𝓟 n → μ_lo`.

## Source correspondence

Reference: `main.tex` (Section 3, lines 250–264 and 515–553).

* Theorem 3.2 (eq. `(3.3)`):
  `tendsto_upperExpectation_canonicalPartialSum_div_iff`.

## Formalization Notes

None. (In the proof of Theorem 3.2 at `main.tex` line 518, the authors set `μ̂ = 2[μ̄] + 2`
implicitly assuming `|μ_lo| ≤ μ_hi`; here we use `M = max (max |μ_lo| |μ_hi|) 1 + 1` so the
argument applies uniformly for arbitrary `μ_lo ≤ μ_hi`.)
-/

public section

open Finset Function MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2106_00902

/-! ### Helper Lemmas for Theorem 3.2 -/

section CanonicalPengLLNHelpers

private lemma upperProb_mono_of_subset {Ω : Type*} [MeasurableSpace Ω]
    {𝓟 : Set (Measure Ω)} (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    {A B : Set Ω} (hAB : A ⊆ B) :
    ProbabilityTheory.upperProb 𝓟 A ≤ ProbabilityTheory.upperProb 𝓟 B := by
  rw [ProbabilityTheory.upperProb_apply, ProbabilityTheory.upperProb_apply]
  have hbdd : BddAbove ((fun P : Measure Ω ↦ P.real B) '' 𝓟) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    have := hprob P hP
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨P, hP, rfl⟩
  have := hprob P hP
  exact (measureReal_mono hAB).trans (le_csSup hbdd ⟨P, hP, rfl⟩)

private lemma tendsto_zero_of_abs_tendsto_zero {f : ℕ → ℝ}
    (hf : Filter.Tendsto (fun n ↦ |f n|) Filter.atTop (𝓝 0)) :
    Filter.Tendsto f Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hf ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hf ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  simpa [Real.dist_eq] using hN n hn

private lemma isBounded_range_of_tendsto {a : ℕ → ℝ} {c : ℝ}
    (ha : Filter.Tendsto a Filter.atTop (𝓝 c)) :
    Bornology.IsBounded (Set.range a) := by
  rw [Metric.tendsto_atTop] at ha
  obtain ⟨N, hN⟩ := ha 1 zero_lt_one
  have hsub : Set.range a ⊆
      (↑((Finset.range (N + 1)).image a) : Set ℝ) ∪ Metric.closedBall c 1 := by
    rintro _ ⟨n, rfl⟩
    rcases lt_or_ge n (N + 1) with hlt | hge
    · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem a (Finset.mem_range.mpr hlt)))
    · exact Or.inr (Metric.mem_closedBall.mpr (hN n (by lia)).le)
  exact (((Finset.finite_toSet _).isBounded).union Metric.isBounded_closedBall).subset hsub

private lemma abs_sub_proj_Icc_le {a b μ_lo μ_hi x : ℝ}
    (hμ : μ_lo ≤ μ_hi) (hx : x ∈ Set.Icc a b) :
    |x - max μ_lo (min μ_hi x)| ≤ max |a - μ_lo| |b - μ_hi| := by
  rcases le_or_gt μ_hi x with hhi | hhi
  · have hmin : min μ_hi x = μ_hi := min_eq_left hhi
    have hmax : max μ_lo μ_hi = μ_hi := max_eq_right hμ
    rw [hmin, hmax, abs_of_nonneg (by linarith)]
    have hb : x - μ_hi ≤ |b - μ_hi| := le_trans (by linarith [hx.2]) (le_abs_self _)
    exact hb.trans (le_max_right _ _)
  · rcases le_or_gt x μ_lo with hlo | hlo
    · have hmin : min μ_hi x = x := min_eq_right hhi.le
      have hmax : max μ_lo x = μ_lo := max_eq_left hlo
      rw [hmin, hmax, abs_of_nonpos (by linarith), neg_sub]
      have ha : μ_lo - x ≤ |a - μ_lo| := by
        rw [abs_sub_comm]
        exact le_trans (by linarith [hx.1]) (le_abs_self _)
      exact ha.trans (le_max_left _ _)
    · have hmin : min μ_hi x = x := min_eq_right hhi.le
      have hmax : max μ_lo x = x := max_eq_right hlo.le
      rw [hmin, hmax, sub_self, abs_zero]
      exact le_trans (abs_nonneg _) (le_max_left _ _)

private lemma tendsto_sSup_Icc_image (φ : ℝ →ᵇ ℝ) {a b : ℕ → ℝ} {μ_lo μ_hi : ℝ}
    (hab : ∀ n, a n ≤ b n) (hμ : μ_lo ≤ μ_hi)
    (ha : Filter.Tendsto a Filter.atTop (𝓝 μ_lo))
    (hb : Filter.Tendsto b Filter.atTop (𝓝 μ_hi)) :
    Filter.Tendsto (fun n : ℕ ↦ sSup ((⇑φ) '' Set.Icc (a n) (b n)))
      Filter.atTop (𝓝 (sSup ((⇑φ) '' Set.Icc μ_lo μ_hi))) := by
  obtain ⟨R₁, hR₁⟩ := (isBounded_range_of_tendsto ha).subset_closedBall (0 : ℝ)
  obtain ⟨R₂, hR₂⟩ := (isBounded_range_of_tendsto hb).subset_closedBall (0 : ℝ)
  let R : ℝ := max (max (max R₁ R₂) (max |μ_lo| |μ_hi|)) 1
  have ha_bdd : ∀ n, |a n| ≤ R := fun n ↦ by
    have hm : a n ∈ Metric.closedBall (0 : ℝ) R₁ := hR₁ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm
    exact hm.trans (((le_max_left R₁ R₂).trans (le_max_left _ _)).trans (le_max_left _ 1))
  have hb_bdd : ∀ n, |b n| ≤ R := fun n ↦ by
    have hm : b n ∈ Metric.closedBall (0 : ℝ) R₂ := hR₂ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm
    exact hm.trans (((le_max_right R₁ R₂).trans (le_max_left _ _)).trans (le_max_left _ 1))
  have hμlo_bdd : |μ_lo| ≤ R :=
    ((le_max_left |μ_lo| |μ_hi|).trans (le_max_right _ _)).trans (le_max_left _ 1)
  have hμhi_bdd : |μ_hi| ≤ R :=
    ((le_max_right |μ_lo| |μ_hi|).trans (le_max_right _ _)).trans (le_max_left _ 1)
  have huc : UniformContinuousOn (⇑φ) (Set.Icc (-(R + 1)) (R + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous φ.continuous.continuousOn
  rw [Metric.tendsto_atTop] at ha hb ⊢
  intro η hη
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (η / 2) (half_pos hη)
  obtain ⟨N₁, hN₁⟩ := ha δ hδ_pos
  obtain ⟨N₂, hN₂⟩ := hb δ hδ_pos
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hdist_a : |a n - μ_lo| < δ := by
    simpa [Real.dist_eq] using hN₁ n ((le_max_left N₁ N₂).trans hn)
  have hdist_b : |b n - μ_hi| < δ := by
    simpa [Real.dist_eq] using hN₂ n ((le_max_right N₁ N₂).trans hn)
  have hIn_ne : (Set.Icc (a n) (b n)).Nonempty := Set.nonempty_Icc.mpr (hab n)
  have hI_ne : (Set.Icc μ_lo μ_hi).Nonempty := Set.nonempty_Icc.mpr hμ
  have hIn_comp : IsCompact ((⇑φ) '' Set.Icc (a n) (b n)) := isCompact_Icc.image φ.continuous
  have hI_comp : IsCompact ((⇑φ) '' Set.Icc μ_lo μ_hi) := isCompact_Icc.image φ.continuous
  obtain ⟨x_n, hx_n_mem, hx_n_eq⟩ := hIn_comp.sSup_mem (hIn_ne.image _)
  obtain ⟨y_star, hy_star_mem, hy_star_eq⟩ := hI_comp.sSup_mem (hI_ne.image _)
  have h_upper : sSup ((⇑φ) '' Set.Icc (a n) (b n)) ≤
      sSup ((⇑φ) '' Set.Icc μ_lo μ_hi) + η / 2 := by
    let y_n := max μ_lo (min μ_hi x_n)
    have hy_n_mem : y_n ∈ Set.Icc μ_lo μ_hi :=
      ⟨le_max_left _ _, max_le hμ (min_le_left _ _)⟩
    have hx_box : x_n ∈ Set.Icc (-(R + 1)) (R + 1) := by
      have ha1 := (abs_le.mp (ha_bdd n)).1
      have hb2 := (abs_le.mp (hb_bdd n)).2
      exact ⟨by linarith [hx_n_mem.1], by linarith [hx_n_mem.2]⟩
    have hy_box : y_n ∈ Set.Icc (-(R + 1)) (R + 1) := by
      have h1 := (abs_le.mp hμlo_bdd).1
      have h2 := (abs_le.mp hμhi_bdd).2
      exact ⟨by linarith [hy_n_mem.1], by linarith [hy_n_mem.2]⟩
    have hclose := hδ x_n hx_box y_n hy_box (by
      rw [Real.dist_eq]
      exact (abs_sub_proj_Icc_le hμ hx_n_mem).trans_lt (max_lt hdist_a hdist_b))
    rw [Real.dist_eq] at hclose
    have hle_sup : φ y_n ≤ sSup ((⇑φ) '' Set.Icc μ_lo μ_hi) :=
      le_csSup hI_comp.bddAbove ⟨y_n, hy_n_mem, rfl⟩
    linarith [(abs_lt.mp hclose).2, hx_n_eq]
  have h_lower : sSup ((⇑φ) '' Set.Icc μ_lo μ_hi) ≤
      sSup ((⇑φ) '' Set.Icc (a n) (b n)) + η / 2 := by
    let x_star := max (a n) (min (b n) y_star)
    have hx_star_mem : x_star ∈ Set.Icc (a n) (b n) :=
      ⟨le_max_left _ _, max_le (hab n) (min_le_left _ _)⟩
    have hy_box : y_star ∈ Set.Icc (-(R + 1)) (R + 1) := by
      have h1 := (abs_le.mp hμlo_bdd).1
      have h2 := (abs_le.mp hμhi_bdd).2
      exact ⟨by linarith [hy_star_mem.1], by linarith [hy_star_mem.2]⟩
    have hx_box : x_star ∈ Set.Icc (-(R + 1)) (R + 1) := by
      have ha1 := (abs_le.mp (ha_bdd n)).1
      have hb2 := (abs_le.mp (hb_bdd n)).2
      exact ⟨by linarith [hx_star_mem.1], by linarith [hx_star_mem.2]⟩
    have hdist_rev : max |μ_lo - a n| |μ_hi - b n| < δ := by
      rw [abs_sub_comm μ_lo (a n), abs_sub_comm μ_hi (b n)]
      exact max_lt hdist_a hdist_b
    have hclose := hδ y_star hy_box x_star hx_box (by
      rw [Real.dist_eq]
      exact (abs_sub_proj_Icc_le (hab n) hy_star_mem).trans_lt hdist_rev)
    rw [Real.dist_eq] at hclose
    have hle_sup : φ x_star ≤ sSup ((⇑φ) '' Set.Icc (a n) (b n)) :=
      le_csSup hIn_comp.bddAbove ⟨x_star, hx_star_mem, rfl⟩
    linarith [(abs_lt.mp hclose).2, hy_star_eq]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private noncomputable def exteriorRampBCF (M : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ ↦ max 0 (min 1 (|x| - (M - 1))))
    (continuous_const.max (continuous_const.min (continuous_abs.sub continuous_const)))
    1
    (fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
      exact max_le zero_le_one (min_le_left _ _))

private lemma exteriorRampBCF_isBoundedLip (M : ℝ) : IsBoundedLip (⇑(exteriorRampBCF M)) := by
  rw [isBoundedLip_iff]
  refine ⟨⟨1, fun x ↦ ?_⟩, ⟨1, ?_⟩⟩
  · change |max 0 (min 1 (|x| - (M - 1)))| ≤ 1
    rw [abs_of_nonneg (le_max_left 0 _)]
    exact max_le zero_le_one (min_le_left _ _)
  · have h1 : LipschitzWith 1 (fun t : ℝ ↦ max 0 (min 1 t)) := by
      have h := (LipschitzWith.id.const_max (0 : ℝ)).comp (LipschitzWith.id.const_min (1 : ℝ))
      rw [one_mul] at h
      exact h
    have h2 : LipschitzWith 1 (fun x : ℝ ↦ |x| - (M - 1)) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_right]
        exact abs_abs_sub_abs_le_abs_sub x y
    have h := h1.comp h2
    rw [one_mul] at h
    exact h

private lemma exteriorRampBCF_eq_zero_of_abs_le {M x : ℝ} (hx : |x| ≤ M - 1) :
    exteriorRampBCF M x = 0 := by
  change max 0 (min 1 (|x| - (M - 1))) = 0
  have hnonpos : |x| - (M - 1) ≤ 0 := by linarith
  rw [min_eq_right (hnonpos.trans zero_le_one), max_eq_left hnonpos]

private lemma exteriorRampBCF_eq_one_of_le_abs {M x : ℝ} (hx : M ≤ |x|) :
    exteriorRampBCF M x = 1 := by
  change max 0 (min 1 (|x| - (M - 1))) = 1
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private noncomputable def clippedIdBCF (B : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ ↦ max (-B) (min B x))
    (continuous_const.max (continuous_const.min continuous_id))
    |B|
    (fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]
      refine ⟨(neg_le_neg (le_abs_self B)).trans (le_max_left (-B) _),
        max_le (neg_le_abs B) ((min_le_left B x).trans (le_abs_self B))⟩)

private lemma clippedIdBCF_isBoundedLip (B : ℝ) : IsBoundedLip (⇑(clippedIdBCF B)) := by
  rw [isBoundedLip_iff]
  refine ⟨⟨|B|, fun x ↦ ?_⟩, ⟨1, ?_⟩⟩
  · change |max (-B) (min B x)| ≤ |B|
    rw [abs_le]
    refine ⟨(neg_le_neg (le_abs_self B)).trans (le_max_left (-B) _),
      max_le (neg_le_abs B) ((min_le_left B x).trans (le_abs_self B))⟩
  · have h := (LipschitzWith.id.const_max (-B)).comp (LipschitzWith.id.const_min B)
    rw [one_mul] at h
    exact h

private lemma clippedIdBCF_eq_of_abs_le {B x : ℝ} (hx : |x| ≤ B) :
    clippedIdBCF B x = x := by
  change max (-B) (min B x) = x
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  rw [min_eq_right h2, max_eq_right h1]

private lemma nonempty_canonicalIIDLawSet {𝓟₀ : Set (Measure ℝ)} (hne : 𝓟₀.Nonempty)
    (hprob : ∀ ν ∈ 𝓟₀, IsProbabilityMeasure ν) :
    (canonicalIIDLawSet 𝓟₀).Nonempty := by
  rw [canonicalIIDLawSet_def]
  exact nonempty_canonicalLawSet (fun _ ↦ hne) (fun _ ↦ hprob)

private lemma isProbabilityMeasure_of_mem_canonicalIIDLawSet {𝓟₀ : Set (Measure ℝ)}
    {P : Measure CanonicalSpace} (hP : P ∈ canonicalIIDLawSet 𝓟₀) :
    IsProbabilityMeasure P := by
  rw [canonicalIIDLawSet_def] at hP
  exact isProbabilityMeasure_of_mem_canonicalLawSet hP

private lemma upperProb_abs_div_ge_tendsto_zero
    {𝓟₀ : Set (Measure ℝ)} (hne : 𝓟₀.Nonempty)
    (hprob : ∀ ν ∈ 𝓟₀, IsProbabilityMeasure ν)
    {μ_lo μ_hi : ℝ} (hμ : μ_lo ≤ μ_hi)
    (hlim : ∀ φ : ℝ → ℝ, IsBoundedLip φ → Filter.Tendsto (fun n : ℕ ↦
        ProbabilityTheory.upperExpectation (canonicalIIDLawSet 𝓟₀)
          (fun ω ↦ φ (canonicalPartialSum n ω / (n : ℝ))))
      Filter.atTop (𝓝 (sSup (φ '' Set.Icc μ_lo μ_hi))))
    {M : ℝ} (hM_lo : |μ_lo| ≤ M - 1) (hM_hi : |μ_hi| ≤ M - 1) :
    Filter.Tendsto (fun n : ℕ ↦
      ProbabilityTheory.upperProb (canonicalIIDLawSet 𝓟₀)
        {ω | M ≤ |canonicalPartialSum n ω / (n : ℝ)|}) Filter.atTop (𝓝 0) := by
  let 𝓟 := canonicalIIDLawSet 𝓟₀
  have h𝓟_ne : 𝓟.Nonempty := nonempty_canonicalIIDLawSet hne hprob
  have h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P :=
    fun _ hP ↦ isProbabilityMeasure_of_mem_canonicalIIDLawSet hP
  let φ₀ := exteriorRampBCF M
  have hsup0 : sSup ((⇑φ₀) '' Set.Icc μ_lo μ_hi) = 0 := by
    have hne_im : ((⇑φ₀) '' Set.Icc μ_lo μ_hi).Nonempty := (Set.nonempty_Icc.mpr hμ).image _
    apply le_antisymm
    · refine csSup_le hne_im ?_
      rintro _ ⟨μ, hμ_mem, rfl⟩
      have hμ_abs : |μ| ≤ M - 1 := abs_le.mpr
        ⟨by linarith [(abs_le.mp hM_lo).1, hμ_mem.1],
         by linarith [(abs_le.mp hM_hi).2, hμ_mem.2]⟩
      exact (exteriorRampBCF_eq_zero_of_abs_le hμ_abs).le
    · exact le_csSup (isCompact_Icc.image φ₀.continuous).bddAbove
        ⟨μ_lo, Set.left_mem_Icc.mpr hμ, exteriorRampBCF_eq_zero_of_abs_le hM_lo⟩
  have hφ₀_lim := hlim (⇑φ₀) (exteriorRampBCF_isBoundedLip M)
  rw [hsup0] at hφ₀_lim
  refine squeeze_zero (fun n ↦ upperProb_nonneg h𝓟_ne h𝓟_prob _) (fun n ↦ ?_) hφ₀_lim
  rw [ProbabilityTheory.upperProb_apply, ProbabilityTheory.upperExpectation_apply]
  refine csSup_le (h𝓟_ne.image _) ?_
  rintro _ ⟨P, hP, rfl⟩
  dsimp only
  have := h𝓟_prob P hP
  let E : Set CanonicalSpace := {ω | M ≤ |canonicalPartialSum n ω / (n : ℝ)|}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const ((measurable_canonicalPartialSum n).div_const _).norm
  have hpt : E.indicator (1 : CanonicalSpace → ℝ) ≤
      fun ω ↦ φ₀ (canonicalPartialSum n ω / (n : ℝ)) := by
    intro ω
    dsimp only
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, Pi.one_apply, exteriorRampBCF_eq_one_of_le_abs hω]
    · rw [Set.indicator_of_notMem hω]
      exact le_max_left 0 _
  have hint_φ : Integrable (fun ω ↦ φ₀ (canonicalPartialSum n ω / (n : ℝ))) P :=
    (φ₀.compContinuous ⟨fun ω ↦ canonicalPartialSum n ω / (n : ℝ),
      (continuous_canonicalPartialSum n).div_const _⟩).integrable P
  have hbdd_exp : BddAbove ((fun Q : Measure CanonicalSpace ↦
      ∫ ω, φ₀ (canonicalPartialSum n ω / (n : ℝ)) ∂Q) '' 𝓟) := by
    refine ⟨‖φ₀‖, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    dsimp only
    have := h𝓟_prob Q hQ
    let ψ : CanonicalSpace →ᵇ ℝ := φ₀.compContinuous
      ⟨fun ω ↦ canonicalPartialSum n ω / (n : ℝ), (continuous_canonicalPartialSum n).div_const _⟩
    have h1 : ∫ ω, φ₀ (canonicalPartialSum n ω / (n : ℝ)) ∂Q = ∫ ω, ψ ω ∂Q := rfl
    rw [h1]
    exact (le_abs_self _).trans ((abs_integral_bcf_le_norm Q ψ).trans
      (BoundedContinuousFunction.norm_compContinuous_le _ _))
  calc P.real E
    _ = ∫ ω, E.indicator (1 : CanonicalSpace → ℝ) ω ∂P := (integral_indicator_one hE_meas).symm
    _ ≤ ∫ ω, φ₀ (canonicalPartialSum n ω / (n : ℝ)) ∂P :=
        integral_mono ((integrable_const (1 : ℝ)).indicator hE_meas) hint_φ hpt
    _ ≤ sSup ((fun Q : Measure CanonicalSpace ↦
          ∫ ω, φ₀ (canonicalPartialSum n ω / (n : ℝ)) ∂Q) '' 𝓟) :=
        le_csSup hbdd_exp ⟨P, hP, rfl⟩

private lemma tendsto_tail_of_tendsto_upperExpectation
    {𝓟₀ : Set (Measure ℝ)} (hne : 𝓟₀.Nonempty)
    (hprob : ∀ ν ∈ 𝓟₀, IsProbabilityMeasure ν)
    {μ_lo μ_hi : ℝ} (hμ : μ_lo ≤ μ_hi)
    (hlim : ∀ φ : ℝ → ℝ, IsBoundedLip φ → Filter.Tendsto (fun n : ℕ ↦
        ProbabilityTheory.upperExpectation (canonicalIIDLawSet 𝓟₀)
          (fun ω ↦ φ (canonicalPartialSum n ω / (n : ℝ))))
      Filter.atTop (𝓝 (sSup (φ '' Set.Icc μ_lo μ_hi)))) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) *
      ProbabilityTheory.upperProb (canonicalIIDLawSet 𝓟₀)
        {ω | (n : ℝ) ≤ |canonicalRV 0 ω|}) Filter.atTop (𝓝 0) := by
  let 𝓟 := canonicalIIDLawSet 𝓟₀
  have h𝓟_ne : 𝓟.Nonempty := nonempty_canonicalIIDLawSet hne hprob
  have h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P :=
    fun _ hP ↦ isProbabilityMeasure_of_mem_canonicalIIDLawSet hP
  let M : ℝ := max (max |μ_lo| |μ_hi|) 1 + 1
  have hM_pos : 0 < M := by positivity
  have hM_lo : |μ_lo| ≤ M - 1 := by
    have h1 : |μ_lo| ≤ max (max |μ_lo| |μ_hi|) 1 :=
      (le_max_left |μ_lo| |μ_hi|).trans (le_max_left _ 1)
    linarith
  have hM_hi : |μ_hi| ≤ M - 1 := by
    have h1 : |μ_hi| ≤ max (max |μ_lo| |μ_hi|) 1 :=
      (le_max_right |μ_lo| |μ_hi|).trans (le_max_left _ 1)
    linarith
  have hSn_cap := upperProb_abs_div_ge_tendsto_zero hne hprob hμ hlim hM_lo hM_hi
  have hSn_raw : Filter.Tendsto (fun n : ℕ ↦
      ProbabilityTheory.upperProb 𝓟 {ω | (n : ℝ) * M ≤ |canonicalPartialSum n ω|})
      Filter.atTop (𝓝 0) := by
    refine hSn_cap.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by lia)
    congr 1; ext ω
    simp only [Set.mem_ofPred_eq, abs_div, Nat.abs_cast, le_div_iff₀ hn_pos, mul_comm M]
  let C : ℕ := max 1 ⌈8 * M⌉₊
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have h8M_le_C : 8 * M ≤ (C : ℝ) :=
    (Nat.le_ceil (8 * M)).trans (by exact_mod_cast le_max_right 1 ⌈8 * M⌉₊)
  have h_subseq : Filter.Tendsto (fun n : ℕ ↦
      (n : ℝ) * ProbabilityTheory.upperProb 𝓟 {ω | (n : ℝ) * (C : ℝ) ≤ |canonicalRV 0 ω|})
      Filter.atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hSn_raw ⊢
    intro ε hε
    let δ : ℝ := min (1 / 16) (ε / 32)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    obtain ⟨N₀, hN₀⟩ := hSn_raw δ hδ_pos
    let N : ℕ := max N₀ 1
    refine ⟨2 * N, fun n hn ↦ ?_⟩
    have hn_N0 : N₀ ≤ n := (le_max_left N₀ 1).trans (by lia)
    have hN_N0 : N₀ ≤ N := le_max_left N₀ 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by lia)
    have hSn_le :
        ProbabilityTheory.upperProb 𝓟 {ω | (n : ℝ) * M ≤ |canonicalPartialSum n ω|} ≤ δ := by
      have hd := hN₀ n hn_N0
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (upperProb_nonneg h𝓟_ne h𝓟_prob _)] at hd
      exact hd.le
    have hSN_le :
        ProbabilityTheory.upperProb 𝓟 {ω | (N : ℝ) * M ≤ |canonicalPartialSum N ω|} ≤ δ := by
      have hd := hN₀ N hN_N0
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (upperProb_nonneg h𝓟_ne h𝓟_prob _)] at hd
      exact hd.le
    let m : ℕ := n - N
    have hm_ge : N ≤ m := by lia
    have hm_pos : 1 ≤ m := le_trans (le_max_right N₀ 1) hm_ge
    have hNm : N + m = n := by lia
    have htail_ott : ∀ j ∈ Finset.Icc 1 m,
        ProbabilityTheory.upperProb 𝓟
          {ω | 2 * (n : ℝ) * M ≤ |canonicalPartialSum (N + m) ω - canonicalPartialSum (N + j) ω|} ≤
          1 / 2 := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hNj_N0 : N₀ ≤ N + j := by lia
      have hNj_le_n : (N + j : ℕ) ≤ n := by lia
      have hsub : {ω | 2 * (n : ℝ) * M ≤
            |canonicalPartialSum (N + m) ω - canonicalPartialSum (N + j) ω|} ⊆
          {ω | (n : ℝ) * M ≤ |canonicalPartialSum n ω|} ∪
          {ω | ((N + j : ℕ) : ℝ) * M ≤ |canonicalPartialSum (N + j) ω|} := by
        intro ω hω
        by_cases h1 : (n : ℝ) * M ≤ |canonicalPartialSum n ω|
        · exact Or.inl h1
        · refine Or.inr ?_
          simp only [Set.mem_ofPred_eq, not_le] at h1 hω ⊢
          have hNj_le : ((N + j : ℕ) : ℝ) * M ≤ (n : ℝ) * M :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hNj_le_n) hM_pos.le
          have htri : |canonicalPartialSum n ω - canonicalPartialSum (N + j) ω| ≤
              |canonicalPartialSum n ω| + |canonicalPartialSum (N + j) ω| :=
            abs_sub _ _
          rw [hNm] at hω
          linarith
      have hNj_cap : ProbabilityTheory.upperProb 𝓟
          {ω | ((N + j : ℕ) : ℝ) * M ≤ |canonicalPartialSum (N + j) ω|} ≤ δ := by
        have hd := hN₀ (N + j) hNj_N0
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (upperProb_nonneg h𝓟_ne h𝓟_prob _)] at hd
        exact hd.le
      calc ProbabilityTheory.upperProb 𝓟
            {ω | 2 * (n : ℝ) * M ≤
              |canonicalPartialSum (N + m) ω - canonicalPartialSum (N + j) ω|}
        _ ≤ ProbabilityTheory.upperProb 𝓟
              ({ω | (n : ℝ) * M ≤ |canonicalPartialSum n ω|} ∪
               {ω | ((N + j : ℕ) : ℝ) * M ≤ |canonicalPartialSum (N + j) ω|}) :=
            upperProb_mono_of_subset h𝓟_ne h𝓟_prob hsub
        _ ≤ ProbabilityTheory.upperProb 𝓟 {ω | (n : ℝ) * M ≤ |canonicalPartialSum n ω|} +
              ProbabilityTheory.upperProb 𝓟
                {ω | ((N + j : ℕ) : ℝ) * M ≤ |canonicalPartialSum (N + j) ω|} :=
            upperProb_union_le h𝓟_ne h𝓟_prob _ _
        _ ≤ δ + δ := add_le_add hSn_le hNj_cap
        _ ≤ 1 / 16 + 1 / 16 := add_le_add (min_le_left _ _) (min_le_left _ _)
        _ ≤ 1 / 2 := by norm_num
    have hott := ottaviani_inequality_shift hne hprob (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) N m (2 * (n : ℝ) * M) htail_ott
    have h_end_bound : ProbabilityTheory.upperProb 𝓟
        {ω | 2 * (n : ℝ) * M ≤ |canonicalPartialSum (N + m) ω - canonicalPartialSum N ω|} ≤
        2 * δ := by
      have hsub_end : {ω | 2 * (n : ℝ) * M ≤
            |canonicalPartialSum (N + m) ω - canonicalPartialSum N ω|} ⊆
          {ω | (n : ℝ) * M ≤ |canonicalPartialSum n ω|} ∪
          {ω | (N : ℝ) * M ≤ |canonicalPartialSum N ω|} := by
        intro ω hω
        by_cases h1 : (n : ℝ) * M ≤ |canonicalPartialSum n ω|
        · exact Or.inl h1
        · refine Or.inr ?_
          simp only [Set.mem_ofPred_eq, not_le] at h1 hω ⊢
          have hN_le : (N : ℝ) * M ≤ (n : ℝ) * M :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (show N ≤ n by lia)) hM_pos.le
          have htri : |canonicalPartialSum n ω - canonicalPartialSum N ω| ≤
              |canonicalPartialSum n ω| + |canonicalPartialSum N ω| := abs_sub _ _
          rw [hNm] at hω
          linarith
      calc ProbabilityTheory.upperProb 𝓟
            {ω | 2 * (n : ℝ) * M ≤ |canonicalPartialSum (N + m) ω - canonicalPartialSum N ω|}
        _ ≤ ProbabilityTheory.upperProb 𝓟 {ω | (n : ℝ) * M ≤ |canonicalPartialSum n ω|} +
              ProbabilityTheory.upperProb 𝓟 {ω | (N : ℝ) * M ≤ |canonicalPartialSum N ω|} :=
            (upperProb_mono_of_subset h𝓟_ne h𝓟_prob hsub_end).trans
              (upperProb_union_le h𝓟_ne h𝓟_prob _ _)
        _ ≤ δ + δ := add_le_add hSn_le hSN_le
        _ = 2 * δ := by ring
    have hmax_X_le : ProbabilityTheory.upperProb 𝓟
        {ω | ∃ r ∈ Finset.range m, 8 * (n : ℝ) * M ≤ |canonicalRV (N + r) ω|} ≤ 4 * δ := by
      have hsub_X : {ω | ∃ r ∈ Finset.range m, 8 * (n : ℝ) * M ≤ |canonicalRV (N + r) ω|} ⊆
          {ω | ∃ j ∈ Finset.Icc 1 m,
            2 * (2 * (n : ℝ) * M) ≤ |canonicalPartialSum (N + j) ω - canonicalPartialSum N ω|} := by
        rintro ω ⟨r, hr, hXr⟩
        rw [Finset.mem_range] at hr
        have hXr_eq : canonicalRV (N + r) ω =
            (canonicalPartialSum (N + (r + 1)) ω - canonicalPartialSum N ω) -
            (canonicalPartialSum (N + r) ω - canonicalPartialSum N ω) := by
          have hadd : N + (r + 1) = (N + r) + 1 := by lia
          rw [hadd, canonicalPartialSum_succ]; ring
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm_pos⟩, ?_⟩
          rw [Nat.add_zero, sub_self, sub_zero] at hXr_eq
          rw [Nat.add_zero] at hXr
          rw [← hXr_eq]
          have hnM : 0 ≤ (n : ℝ) * M := mul_nonneg hn_pos.le hM_pos.le
          linarith
        · by_cases h1 : 2 * (2 * (n : ℝ) * M) ≤
              |canonicalPartialSum (N + (r + 1)) ω - canonicalPartialSum N ω|
          · exact ⟨r + 1, Finset.mem_Icc.mpr ⟨by lia, by lia⟩, h1⟩
          · refine ⟨r, Finset.mem_Icc.mpr ⟨hr_pos, by lia⟩, ?_⟩
            push Not at h1
            have htri : |canonicalRV (N + r) ω| ≤
                |canonicalPartialSum (N + (r + 1)) ω - canonicalPartialSum N ω| +
                |canonicalPartialSum (N + r) ω - canonicalPartialSum N ω| := by
              rw [hXr_eq]; exact abs_sub _ _
            linarith
      calc ProbabilityTheory.upperProb 𝓟
            {ω | ∃ r ∈ Finset.range m, 8 * (n : ℝ) * M ≤ |canonicalRV (N + r) ω|}
        _ ≤ ProbabilityTheory.upperProb 𝓟
              {ω | ∃ j ∈ Finset.Icc 1 m,
                2 * (2 * (n : ℝ) * M) ≤
                  |canonicalPartialSum (N + j) ω - canonicalPartialSum N ω|} :=
            upperProb_mono_of_subset h𝓟_ne h𝓟_prob hsub_X
        _ ≤ (1 - (1 / 2 : ℝ))⁻¹ * ProbabilityTheory.upperProb 𝓟
              {ω | 2 * (n : ℝ) * M ≤ |canonicalPartialSum (N + m) ω - canonicalPartialSum N ω|} :=
            hott
        _ ≤ (1 - (1 / 2 : ℝ))⁻¹ * (2 * δ) :=
            mul_le_mul_of_nonneg_left h_end_bound (by norm_num)
        _ = 4 * δ := by ring
    have h4δ_le : 4 * δ ≤ ε / 4 := by
      have h1 : δ ≤ ε / 32 := min_le_right _ _
      linarith
    have h4δ_lt1 : 4 * δ ≤ 1 / 4 := by
      have h1 : δ ≤ 1 / 16 := min_le_left _ _
      linarith
    have hnu_bound : ∀ ν ∈ 𝓟₀,
        (m : ℝ) * ν.real {x : ℝ | 8 * (n : ℝ) * M ≤ |x|} ≤ ε / 4 := by
      intro ν hν
      have hν_prob : IsProbabilityMeasure ν := hprob ν hν
      let P_ν := ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) ν
        (fun k ↦ ProbabilityTheory.Kernel.const (Π _ : Finset.Iic k, ℝ) ν)
      have hP_ν_mem : P_ν ∈ 𝓟 := productMeasure_mem_canonicalIIDLawSet hν hν_prob
      let s : Finset ℕ := (Finset.Icc 1 m).image (fun j ↦ N + (j - 1))
      have hs_inj : Set.InjOn (fun j ↦ N + (j - 1)) ↑(Finset.Icc 1 m) := by
        intro a ha b hb h
        rw [Finset.coe_Icc, Set.mem_Icc] at ha hb
        dsimp only at h
        lia
      have hs_card : s.card = m := by
        rw [Finset.card_image_of_injOn hs_inj, Nat.card_Icc]
        lia
      let E_lt : Set ℝ := {x : ℝ | |x| < 8 * (n : ℝ) * M}
      have hE_lt : MeasurableSet E_lt := measurableSet_lt measurable_norm measurable_const
      have h_inter_eq : {ω : CanonicalSpace | ∀ r ∈ Finset.range m,
          |canonicalRV (N + r) ω| < 8 * (n : ℝ) * M} =
          ⋂ i ∈ s, canonicalRV i ⁻¹' E_lt := by
        ext ω
        simp only [s, E_lt, Finset.mem_range, Finset.mem_image, Finset.mem_Icc,
          Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
        constructor
        · rintro h i ⟨j, ⟨hj1, hjm⟩, rfl⟩
          exact h (j - 1) (by lia)
        · intro h r hr
          exact h (N + r) ⟨r + 1, ⟨by lia, by lia⟩, by simp⟩
      have h_indep := ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mp
        (iIndepFun_canonicalRV_trajMeasure_const ν) s (fun _ _ ↦ hE_lt)
      have h_each : ∀ i : ℕ, P_ν.real (canonicalRV i ⁻¹' E_lt) =
          1 - ν.real {x : ℝ | 8 * (n : ℝ) * M ≤ |x|} := by
        intro i
        have hmap : P_ν.real (canonicalRV i ⁻¹' E_lt) = ν.real E_lt := by
          rw [← map_canonicalRV_trajMeasure_const ν i, Measure.real_def, Measure.real_def,
            Measure.map_apply (measurable_canonicalRV i) hE_lt]
        have hcompl : E_ltᶜ = {x : ℝ | 8 * (n : ℝ) * M ≤ |x|} := by
          ext x; simp [E_lt, not_lt]
        have hsum1 := measureReal_add_measureReal_compl (μ := ν) hE_lt
        rw [probReal_univ, hcompl] at hsum1
        linarith
      have h_prod_real : P_ν.real {ω : CanonicalSpace | ∀ r ∈ Finset.range m,
          |canonicalRV (N + r) ω| < 8 * (n : ℝ) * M} =
          (1 - ν.real {x : ℝ | 8 * (n : ℝ) * M ≤ |x|}) ^ m := by
        rw [h_inter_eq, Measure.real_def, h_indep, ENNReal.toReal_prod]
        change ∏ i ∈ s, P_ν.real (canonicalRV i ⁻¹' E_lt) = _
        simp_rw [h_each]
        rw [Finset.prod_const, hs_card]
      have h_meas_all : MeasurableSet {ω : CanonicalSpace | ∀ r ∈ Finset.range m,
          |canonicalRV (N + r) ω| < 8 * (n : ℝ) * M} := by
        rw [h_inter_eq]
        exact Finset.measurableSet_biInter s fun i _ ↦ hE_lt.preimage (measurable_canonicalRV i)
      have h_compl_all : {ω : CanonicalSpace | ∀ r ∈ Finset.range m,
          |canonicalRV (N + r) ω| < 8 * (n : ℝ) * M}ᶜ =
          {ω : CanonicalSpace | ∃ r ∈ Finset.range m,
            8 * (n : ℝ) * M ≤ |canonicalRV (N + r) ω|} := by
        ext ω; simp [not_lt]
      have h_one_sub_pow : 1 - (1 - ν.real {x : ℝ | 8 * (n : ℝ) * M ≤ |x|}) ^ m ≤ 4 * δ := by
        have hsum1 := measureReal_add_measureReal_compl (μ := P_ν) h_meas_all
        rw [probReal_univ, h_prod_real, h_compl_all] at hsum1
        have hle := (le_upperProb_of_mem h𝓟_prob hP_ν_mem
          {ω : CanonicalSpace | ∃ r ∈ Finset.range m,
            8 * (n : ℝ) * M ≤ |canonicalRV (N + r) ω|}).trans hmax_X_le
        linarith
      set p := ν.real {x : ℝ | 8 * (n : ℝ) * M ≤ |x|}
      have hp_nonneg : 0 ≤ p := measureReal_nonneg
      have hp_le1 : p ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have h_pow_le_exp : (1 - p) ^ m ≤ Real.exp (-((m : ℝ) * p)) := by
        have h1 : 1 - p ≤ Real.exp (-p) := Real.one_sub_le_exp_neg p
        calc (1 - p) ^ m
          _ ≤ (Real.exp (-p)) ^ m := pow_le_pow_left₀ (by linarith) h1 m
          _ = Real.exp ((m : ℝ) * (-p)) := (Real.exp_nat_mul (-p) m).symm
          _ = Real.exp (-((m : ℝ) * p)) := by ring_nf
      have h_exp_ge : 3 / 4 ≤ Real.exp (-((m : ℝ) * p)) := by linarith
      have h_log_le : (m : ℝ) * p ≤ -Real.log (1 - 4 * δ) := by
        have hpos_arg : 0 < 1 - 4 * δ := by linarith
        have h1 : 1 - 4 * δ ≤ Real.exp (-((m : ℝ) * p)) := by linarith
        have h2 := Real.log_le_log hpos_arg h1
        rw [Real.log_exp] at h2
        linarith
      have h_neg_log_le : -Real.log (1 - 4 * δ) ≤ ε / 4 := by
        have hpos_arg : 0 < 1 - 4 * δ := by linarith
        have hlog_inv : -Real.log (1 - 4 * δ) = Real.log ((1 - 4 * δ)⁻¹) :=
          (Real.log_inv (1 - 4 * δ)).symm
        have h_inv_le : (1 - 4 * δ)⁻¹ ≤ 1 + 8 * δ := by
          rw [inv_le_iff_one_le_mul₀ hpos_arg]
          have hδ_le : δ ≤ 1 / 16 := min_le_left _ _
          nlinarith
        calc -Real.log (1 - 4 * δ)
          _ = Real.log ((1 - 4 * δ)⁻¹) := hlog_inv
          _ ≤ (1 - 4 * δ)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos_arg)
          _ ≤ (1 + 8 * δ) - 1 := by linarith
          _ = 8 * δ := by ring
          _ ≤ ε / 4 := by
            have hδ_eps : δ ≤ ε / 32 := min_le_right _ _
            linarith
      exact h_log_le.trans h_neg_log_le
    have h_cap_bound : ProbabilityTheory.upperProb 𝓟
        {ω | (n : ℝ) * (C : ℝ) ≤ |canonicalRV 0 ω|} ≤
        ProbabilityTheory.upperProb 𝓟₀ {x : ℝ | 8 * (n : ℝ) * M ≤ |x|} := by
      have hE_C : MeasurableSet {x : ℝ | (n : ℝ) * (C : ℝ) ≤ |x|} :=
        measurableSet_le measurable_const measurable_norm
      have h_eq0 : ProbabilityTheory.upperProb (canonicalIIDLawSet 𝓟₀)
          {ω | (n : ℝ) * (C : ℝ) ≤ |canonicalRV 0 ω|} =
          ProbabilityTheory.upperProb 𝓟₀ {x : ℝ | (n : ℝ) * (C : ℝ) ≤ |x|} :=
        upperProb_canonicalIIDLawSet_canonicalRV_mem hne hprob hE_C 0
      change ProbabilityTheory.upperProb (canonicalIIDLawSet 𝓟₀)
        {ω | (n : ℝ) * (C : ℝ) ≤ |canonicalRV 0 ω|} ≤ _
      rw [h_eq0]
      refine upperProb_mono_of_subset hne hprob fun x hx ↦ ?_
      simp only [Set.mem_ofPred_eq] at hx ⊢
      have hmul : (n : ℝ) * (8 * M) ≤ (n : ℝ) * (C : ℝ) :=
        mul_le_mul_of_nonneg_left h8M_le_C hn_pos.le
      linarith
    have h_sup_bound : (m : ℝ) * ProbabilityTheory.upperProb 𝓟₀
        {x : ℝ | 8 * (n : ℝ) * M ≤ |x|} ≤ ε / 4 := by
      have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      rw [← le_div_iff₀' hm_pos_r, ProbabilityTheory.upperProb_apply]
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨ν, hν, rfl⟩
      rw [le_div_iff₀' hm_pos_r]
      exact hnu_bound ν hν
    have hn_le_2m : (n : ℝ) ≤ 2 * (m : ℝ) := by
      have h1 : n ≤ 2 * m := by lia
      exact_mod_cast h1
    have h_nonneg : 0 ≤ (n : ℝ) * ProbabilityTheory.upperProb 𝓟
        {ω | (n : ℝ) * (C : ℝ) ≤ |canonicalRV 0 ω|} :=
      mul_nonneg hn_pos.le (upperProb_nonneg h𝓟_ne h𝓟_prob _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h_nonneg]
    calc (n : ℝ) * ProbabilityTheory.upperProb 𝓟 {ω | (n : ℝ) * (C : ℝ) ≤ |canonicalRV 0 ω|}
      _ ≤ (2 * (m : ℝ)) * ProbabilityTheory.upperProb 𝓟₀
            {x : ℝ | 8 * (n : ℝ) * M ≤ |x|} :=
          mul_le_mul hn_le_2m h_cap_bound (upperProb_nonneg h𝓟_ne h𝓟_prob _) (by positivity)
      _ = 2 * ((m : ℝ) * ProbabilityTheory.upperProb 𝓟₀ {x : ℝ | 8 * (n : ℝ) * M ≤ |x|}) := by
          ring
      _ ≤ 2 * (ε / 4) := mul_le_mul_of_nonneg_left h_sup_bound zero_le_two
      _ < ε := by linarith
  rw [Metric.tendsto_atTop] at h_subseq ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := h_subseq (ε / (2 * (C : ℝ))) (by positivity)
  refine ⟨max (2 * C) (C * N₁), fun k hk ↦ ?_⟩
  let n : ℕ := k / C
  have hn_ge_N1 : N₁ ≤ n := (Nat.le_div_iff_mul_le hC_pos).mpr
    (by simpa [Nat.mul_comm] using (le_max_right (2 * C) (C * N₁)).trans hk)
  have hn_pos : 1 ≤ n := (Nat.le_div_iff_mul_le hC_pos).mpr
    (le_trans (by lia : 1 * C ≤ 2 * C) ((le_max_left (2 * C) (C * N₁)).trans hk))
  have hk_le : k ≤ 2 * (n * C) := by
    have h1 : k < (n + 1) * C := (Nat.div_lt_iff_lt_mul hC_pos).mp (Nat.lt_succ_self n)
    have h2 : (n + 1) * C ≤ 2 * (n * C) := by nlinarith
    lia
  have hnC_le_k : (n : ℝ) * (C : ℝ) ≤ (k : ℝ) := by
    have h1 : n * C ≤ k := Nat.div_mul_le_self k C
    exact_mod_cast h1
  have h_sub_hd := hN₁ n hn_ge_N1
  have h_sub_nonneg : 0 ≤ (n : ℝ) * ProbabilityTheory.upperProb 𝓟
      {ω | (n : ℝ) * (C : ℝ) ≤ |canonicalRV 0 ω|} :=
    mul_nonneg (Nat.cast_nonneg n) (upperProb_nonneg h𝓟_ne h𝓟_prob _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h_sub_nonneg] at h_sub_hd
  have h_nonneg_k : 0 ≤ (k : ℝ) * ProbabilityTheory.upperProb 𝓟
      {ω | (k : ℝ) ≤ |canonicalRV 0 ω|} :=
    mul_nonneg (Nat.cast_nonneg k) (upperProb_nonneg h𝓟_ne h𝓟_prob _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h_nonneg_k]
  have h_cap_k : ProbabilityTheory.upperProb 𝓟 {ω | (k : ℝ) ≤ |canonicalRV 0 ω|} ≤
      ProbabilityTheory.upperProb 𝓟 {ω | (n : ℝ) * (C : ℝ) ≤ |canonicalRV 0 ω|} :=
    upperProb_mono_of_subset h𝓟_ne h𝓟_prob fun ω hω ↦ hnC_le_k.trans hω
  have hk_real_le : (k : ℝ) ≤ 2 * (C : ℝ) * (n : ℝ) := by
    have h1 : (k : ℝ) ≤ (2 * (n * C) : ℕ) := by exact_mod_cast hk_le
    push_cast at h1
    linarith
  calc (k : ℝ) * ProbabilityTheory.upperProb 𝓟 {ω | (k : ℝ) ≤ |canonicalRV 0 ω|}
    _ ≤ (2 * (C : ℝ) * (n : ℝ)) * ProbabilityTheory.upperProb 𝓟
          {ω | (n : ℝ) * (C : ℝ) ≤ |canonicalRV 0 ω|} :=
        mul_le_mul hk_real_le h_cap_k (upperProb_nonneg h𝓟_ne h𝓟_prob _) (by positivity)
    _ = (2 * (C : ℝ)) * ((n : ℝ) * ProbabilityTheory.upperProb 𝓟
          {ω | (n : ℝ) * (C : ℝ) ≤ |canonicalRV 0 ω|}) := by ring
    _ < (2 * (C : ℝ)) * (ε / (2 * (C : ℝ))) :=
        mul_lt_mul_of_pos_left h_sub_hd (by positivity)
    _ = ε := by field_simp [show (C : ℝ) ≠ 0 by positivity]

private lemma bounded_truncMean_of_tail_and_cap
    {𝓟₀ : Set (Measure ℝ)} (hne : 𝓟₀.Nonempty)
    (hprob : ∀ ν ∈ 𝓟₀, IsProbabilityMeasure ν)
    (hconv : Convex ℝ≥0 𝓟₀)
    (hcomp : IsCompact {ν : ProbabilityMeasure ℝ | (ν : Measure ℝ) ∈ 𝓟₀})
    (htail : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) *
      ProbabilityTheory.upperProb (canonicalIIDLawSet 𝓟₀)
        {ω | (n : ℝ) ≤ |canonicalRV 0 ω|}) Filter.atTop (𝓝 0))
    {M : ℝ}
    (hSn_cap : Filter.Tendsto (fun n : ℕ ↦
      ProbabilityTheory.upperProb (canonicalIIDLawSet 𝓟₀)
        {ω | M ≤ |canonicalPartialSum n ω / (n : ℝ)|}) Filter.atTop (𝓝 0)) :
    Bornology.IsBounded (Set.range (upperTruncMean (canonicalIIDLawSet 𝓟₀))) ∧
      Bornology.IsBounded (Set.range (lowerTruncMean (canonicalIIDLawSet 𝓟₀))) := by
  let 𝓟 := canonicalIIDLawSet 𝓟₀
  have h𝓟_ne : 𝓟.Nonempty := nonempty_canonicalIIDLawSet hne hprob
  have h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P :=
    fun _ hP ↦ isProbabilityMeasure_of_mem_canonicalIIDLawSet hP
  have hsq_lim := tendsto_div_mul_upperExpectation_truncRV_sq hne hprob htail
  have hrate_lim : Filter.Tendsto (fun n : ℕ ↦
      (n : ℝ) * ProbabilityTheory.upperProb 𝓟 {ω | (n : ℝ) ≤ |canonicalRV 0 ω|} +
      (1 / (n : ℝ)) * ProbabilityTheory.upperExpectation 𝓟
        (fun ω ↦ (truncRV n (canonicalRV 0 ω)) ^ 2)) Filter.atTop (𝓝 0) := by
    simpa using htail.add hsq_lim
  rw [Metric.tendsto_atTop] at hSn_cap hrate_lim
  obtain ⟨N₁, hN₁⟩ := hSn_cap (1 / 4) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := hrate_lim (1 / 4) (by norm_num)
  let N : ℕ := max (max N₁ N₂) 1
  have h_large : ∀ n ≥ N,
      |upperTruncMean 𝓟 n| ≤ M + 1 ∧ |lowerTruncMean 𝓟 n| ≤ M + 1 := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by lia)
    have hcap_lt : ProbabilityTheory.upperProb 𝓟
        {ω | M ≤ |canonicalPartialSum n ω / (n : ℝ)|} < 1 / 4 := by
      have hd := hN₁ n ((le_max_left N₁ N₂).trans ((le_max_left _ 1).trans hn))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (upperProb_nonneg h𝓟_ne h𝓟_prob _)] at hd
      exact hd
    have hrate_lt : (n : ℝ) * ProbabilityTheory.upperProb 𝓟 {ω | (n : ℝ) ≤ |canonicalRV 0 ω|} +
        (1 / (n : ℝ)) * ProbabilityTheory.upperExpectation 𝓟
          (fun ω ↦ (truncRV n (canonicalRV 0 ω)) ^ 2) < 1 / 4 := by
      have hd := hN₂ n ((le_max_right N₁ N₂).trans ((le_max_left _ 1).trans hn))
      have hnonneg_r : 0 ≤ (n : ℝ) * ProbabilityTheory.upperProb 𝓟
          {ω | (n : ℝ) ≤ |canonicalRV 0 ω|} +
          (1 / (n : ℝ)) * ProbabilityTheory.upperExpectation 𝓟
            (fun ω ↦ (truncRV n (canonicalRV 0 ω)) ^ 2) := by
        have h1 : 0 ≤ (n : ℝ) * ProbabilityTheory.upperProb 𝓟
            {ω | (n : ℝ) ≤ |canonicalRV 0 ω|} :=
          mul_nonneg hn_pos.le (upperProb_nonneg h𝓟_ne h𝓟_prob _)
        have h2 : 0 ≤ ProbabilityTheory.upperExpectation 𝓟
            (fun ω ↦ (truncRV n (canonicalRV 0 ω)) ^ 2) := by
          refine upperExpectation_nonneg h𝓟_ne (fun ω ↦ sq_nonneg _) ?_
          let ψ2 : ℝ →ᵇ ℝ := (truncRVBCF n) ^ 2
          refine ⟨‖ψ2‖, ?_⟩
          rintro _ ⟨Q, hQ, rfl⟩
          dsimp only
          have := h𝓟_prob Q hQ
          have hcont0 : Continuous (canonicalRV 0) := by
            rw [canonicalRV_def]; exact continuous_apply 0
          let φQ : CanonicalSpace →ᵇ ℝ := ψ2.compContinuous ⟨canonicalRV 0, hcont0⟩
          have h1' : ∫ ω, (truncRV n (canonicalRV 0 ω)) ^ 2 ∂Q = ∫ ω, φQ ω ∂Q := rfl
          rw [h1']
          exact (le_abs_self _).trans ((abs_integral_bcf_le_norm Q φQ).trans
            (BoundedContinuousFunction.norm_compContinuous_le _ _))
        positivity
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg_r] at hd
      exact hd
    have hrealize_bound : ∀ μ : ℝ, (∃ ν ∈ 𝓟₀, IsProbabilityMeasure ν ∧ ∫ x, truncRV n x ∂ν = μ) →
        |μ| ≤ M + 1 := by
      rintro μ ⟨ν, hν, hν_prob, hν_int⟩
      let κ_const : (m : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic m, ℝ) ℝ :=
        fun m ↦ ProbabilityTheory.Kernel.const (Π _ : Finset.Iic m, ℝ) ν
      let P_ν := ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) ν κ_const
      have hP_ν_mem : P_ν ∈ 𝓟 := productMeasure_mem_canonicalIIDLawSet hν hν_prob
      have hae_cond : ∀ i : ℕ,
          MeasureTheory.condExp (canonicalFiltration i) P_ν
            (fun ω' ↦ truncRV n (canonicalRV i ω')) =ᵐ[P_ν] fun _ ↦ μ := by
        intro i
        cases i with
        | zero =>
          filter_upwards [condExp_canonicalFiltration_zero_trajMeasure ν κ_const (truncRVBCF n)]
            with ω hω
          dsimp only [P_ν]
          calc MeasureTheory.condExp (canonicalFiltration 0)
                (ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) ν κ_const)
                (fun ω' ↦ (truncRVBCF n) (canonicalRV 0 ω')) ω
            _ = ∫ ω', (truncRVBCF n) (canonicalRV 0 ω')
                  ∂ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) ν κ_const := hω
            _ = ∫ x, truncRV n x ∂Measure.map (canonicalRV 0)
                  (ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) ν κ_const) :=
                (integral_map (measurable_canonicalRV 0).aemeasurable
                  (measurable_truncRV n).aestronglyMeasurable).symm
            _ = ∫ x, truncRV n x ∂ν := by rw [map_canonicalRV_trajMeasure_const ν 0]
            _ = μ := hν_int
        | succ m =>
          filter_upwards [condExp_canonicalFiltration_succ_trajMeasure ν κ_const (truncRVBCF n) m]
            with ω hω
          dsimp only [P_ν]
          change MeasureTheory.condExp (canonicalFiltration (m + 1))
            (ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) ν κ_const)
            (fun ω' ↦ (truncRVBCF n) (canonicalRV (m + 1) ω')) ω = μ
          rw [hω]
          exact hν_int
      let E1 : Set CanonicalSpace :=
        {ω | canonicalPartialSum n ω ≠ ∑ i ∈ Finset.range n, truncRV n (canonicalRV i ω)}
      let E2 : Set CanonicalSpace :=
        {ω | 1 ≤ |(∑ i ∈ Finset.range n, truncMartingaleDiff P_ν n i ω) / (n : ℝ)|}
      let E3 : Set CanonicalSpace :=
        {ω | ∃ i ∈ Finset.range n,
          MeasureTheory.condExp (canonicalFiltration i) P_ν
            (fun ω' ↦ truncRV n (canonicalRV i ω')) ω ≠ μ}
      let E4 : Set CanonicalSpace := {ω | M ≤ |canonicalPartialSum n ω / (n : ℝ)|}
      have hE3_zero : P_ν.real E3 = 0 := by
        rw [Measure.real_def, ENNReal.toReal_eq_zero_iff]
        left
        rw [measure_eq_zero_iff_ae_notMem]
        have hae_all : ∀ᵐ ω ∂P_ν, ∀ i ∈ Finset.range n,
            MeasureTheory.condExp (canonicalFiltration i) P_ν
              (fun ω' ↦ truncRV n (canonicalRV i ω')) ω = μ :=
          ae_ball_iff (Finset.countable_toSet _) |>.mpr fun i _ ↦ hae_cond i
        filter_upwards [hae_all] with ω hω
        simp only [E3, Set.mem_ofPred_eq, not_exists, not_and, not_not]
        exact hω
      have hE2_le : P_ν.real E2 ≤ (1 / (n : ℝ)) *
          ProbabilityTheory.upperExpectation 𝓟 (fun ω ↦ (truncRV n (canonicalRV 0 ω)) ^ 2) := by
        have hn_pos_nat : 0 < n := lt_of_lt_of_le zero_lt_one ((le_max_right _ 1).trans hn)
        have h1 := measureReal_abs_sum_truncMartingaleDiff_div_ge_le hne hprob hP_ν_mem
          hn_pos_nat zero_lt_one
        dsimp only [E2, 𝓟]
        simpa [one_pow, mul_one] using h1
      have h_union_lt : P_ν.real (E1 ∪ E2 ∪ E3 ∪ E4) < 1 := by
        have hu1 : P_ν.real (E1 ∪ E2 ∪ E3 ∪ E4) ≤ P_ν.real (E1 ∪ E2 ∪ E3) + P_ν.real E4 :=
          measureReal_union_le _ _
        have hu2 : P_ν.real (E1 ∪ E2 ∪ E3) ≤ P_ν.real (E1 ∪ E2) + P_ν.real E3 :=
          measureReal_union_le _ _
        have hu3 : P_ν.real (E1 ∪ E2) ≤ P_ν.real E1 + P_ν.real E2 :=
          measureReal_union_le _ _
        have h12 : P_ν.real E1 + P_ν.real E2 ≤
            (n : ℝ) * ProbabilityTheory.upperProb 𝓟 {ω | (n : ℝ) ≤ |canonicalRV 0 ω|} +
            (1 / (n : ℝ)) * ProbabilityTheory.upperExpectation 𝓟
              (fun ω ↦ (truncRV n (canonicalRV 0 ω)) ^ 2) :=
          add_le_add (measureReal_canonicalPartialSum_ne_trunc_le hne hprob hP_ν_mem n) hE2_le
        have h4 : P_ν.real E4 ≤
            ProbabilityTheory.upperProb 𝓟 {ω | M ≤ |canonicalPartialSum n ω / (n : ℝ)|} :=
          le_upperProb_of_mem h𝓟_prob hP_ν_mem E4
        linarith
      have hne_compl : (E1 ∪ E2 ∪ E3 ∪ E4)ᶜ.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
        rw [hempty, probReal_univ] at h_union_lt
        exact lt_irrefl 1 h_union_lt
      obtain ⟨ω, hω⟩ := hne_compl
      simp only [Set.mem_compl_iff, Set.mem_union, not_or, E1, E2, E3, E4,
        Set.mem_ofPred_eq, ne_eq, not_not, not_le, not_exists, not_and] at hω
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hω
      have hdecomp : canonicalPartialSum n ω / (n : ℝ) - μ =
          (∑ i ∈ Finset.range n, truncMartingaleDiff P_ν n i ω) / (n : ℝ) := by
        have hsum_eq : ∑ i ∈ Finset.range n, truncMartingaleDiff P_ν n i ω =
            (∑ i ∈ Finset.range n, truncRV n (canonicalRV i ω)) - (n : ℝ) * μ := by
          calc ∑ i ∈ Finset.range n, truncMartingaleDiff P_ν n i ω
            _ = ∑ i ∈ Finset.range n, (truncRV n (canonicalRV i ω) - μ) := by
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                rw [truncMartingaleDiff_apply, h3 i hi]
            _ = (∑ i ∈ Finset.range n, truncRV n (canonicalRV i ω)) - (n : ℝ) * μ := by
                rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [h1, hsum_eq, sub_div]
        congr 1
        field_simp [hn_pos.ne']
      rw [← hdecomp] at h2
      have htri : |μ| ≤ |canonicalPartialSum n ω / (n : ℝ)| +
          |canonicalPartialSum n ω / (n : ℝ) - μ| := by
        have hsub : μ = canonicalPartialSum n ω / (n : ℝ) -
            (canonicalPartialSum n ω / (n : ℝ) - μ) := by ring
        calc |μ| = |canonicalPartialSum n ω / (n : ℝ) -
              (canonicalPartialSum n ω / (n : ℝ) - μ)| := by rw [← hsub]
          _ ≤ |canonicalPartialSum n ω / (n : ℝ)| +
              |canonicalPartialSum n ω / (n : ℝ) - μ| := abs_sub _ _
      linarith
    have hlu := lowerTruncMean_le_upperTruncMean h𝓟_ne h𝓟_prob n
    refine ⟨hrealize_bound _
        (exists_mem_canonicalIIDLawSet_integral_truncRV_eq hne hprob hconv hcomp n
          (Set.right_mem_Icc.mpr hlu)),
      hrealize_bound _
        (exists_mem_canonicalIIDLawSet_integral_truncRV_eq hne hprob hconv hcomp n
          (Set.left_mem_Icc.mpr hlu))⟩
  let R : ℝ := max (M + 1) (N : ℝ)
  have hR_nonneg : 0 ≤ R := le_trans (Nat.cast_nonneg N) (le_max_right _ _)
  have h_all : ∀ n : ℕ, |upperTruncMean 𝓟 n| ≤ R ∧ |lowerTruncMean 𝓟 n| ≤ R := by
    intro n
    rcases le_or_gt N n with hge | hlt
    · obtain ⟨hu, hl⟩ := h_large n hge
      exact ⟨hu.trans (le_max_left _ _), hl.trans (le_max_left _ _)⟩
    · have hlu := lowerTruncMean_le_upperTruncMean h𝓟_ne h𝓟_prob n
      have hu_le_n : upperTruncMean 𝓟 n ≤ (n : ℝ) := by
        rw [upperTruncMean_apply, ProbabilityTheory.upperExpectation_apply]
        refine csSup_le (h𝓟_ne.image _) ?_
        rintro _ ⟨P, hP, rfl⟩
        dsimp only
        have := h𝓟_prob P hP
        have hcont0 : Continuous (canonicalRV 0) := by
          rw [canonicalRV_def]; exact continuous_apply 0
        let ψ : CanonicalSpace →ᵇ ℝ := (truncRVBCF n).compContinuous ⟨canonicalRV 0, hcont0⟩
        have h1 : ∫ ω, truncRV n (canonicalRV 0 ω) ∂P = ∫ ω, ψ ω ∂P := rfl
        rw [h1]
        exact (le_abs_self _).trans ((abs_integral_bcf_le_norm P ψ).trans
          ((BoundedContinuousFunction.norm_compContinuous_le _ _).trans (norm_truncRVBCF_le n)))
      have hl_ge_neg_n : -(n : ℝ) ≤ lowerTruncMean 𝓟 n := by
        rw [lowerTruncMean_apply, neg_le_neg_iff, ProbabilityTheory.upperExpectation_apply]
        refine csSup_le (h𝓟_ne.image _) ?_
        rintro _ ⟨P, hP, rfl⟩
        dsimp only
        have := h𝓟_prob P hP
        have hcont0 : Continuous (canonicalRV 0) := by
          rw [canonicalRV_def]; exact continuous_apply 0
        let ψ : CanonicalSpace →ᵇ ℝ :=
          (truncRVBCF n).compContinuous ⟨fun ω ↦ -canonicalRV 0 ω, hcont0.neg⟩
        have h1 : ∫ ω, truncRV n (-canonicalRV 0 ω) ∂P = ∫ ω, ψ ω ∂P := rfl
        rw [h1]
        exact (le_abs_self _).trans ((abs_integral_bcf_le_norm P ψ).trans
          ((BoundedContinuousFunction.norm_compContinuous_le _ _).trans (norm_truncRVBCF_le n)))
      have hn_le_N : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hlt.le
      refine ⟨(abs_le.mpr ⟨by linarith, by linarith⟩).trans (le_max_right _ _),
        (abs_le.mpr ⟨by linarith, by linarith⟩).trans (le_max_right _ _)⟩
  refine ⟨isBounded_iff_forall_norm_le.mpr ⟨R, ?_⟩, isBounded_iff_forall_norm_le.mpr ⟨R, ?_⟩⟩
  · rintro _ ⟨n, rfl⟩; exact (h_all n).1
  · rintro _ ⟨n, rfl⟩; exact (h_all n).2

end CanonicalPengLLNHelpers

/-! ### Theorem 3.2 (equation `(3.3)`) -/

section CanonicalPengLLNSection

private lemma tendsto_conditions_of_tendsto_boundedLip
    {𝓟₀ : Set (Measure ℝ)} (hne : 𝓟₀.Nonempty)
    (hprob : ∀ ν ∈ 𝓟₀, IsProbabilityMeasure ν)
    (hconv : Convex ℝ≥0 𝓟₀)
    (hcomp : IsCompact {ν : ProbabilityMeasure ℝ | (ν : Measure ℝ) ∈ 𝓟₀})
    {μ_lo μ_hi : ℝ} (hμ : μ_lo ≤ μ_hi)
    (hlim : ∀ φ : ℝ → ℝ, IsBoundedLip φ → Filter.Tendsto (fun n : ℕ ↦
        ProbabilityTheory.upperExpectation (canonicalIIDLawSet 𝓟₀)
          (fun ω ↦ φ (canonicalPartialSum n ω / (n : ℝ))))
      Filter.atTop (𝓝 (sSup (φ '' Set.Icc μ_lo μ_hi)))) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) *
        ProbabilityTheory.upperProb (canonicalIIDLawSet 𝓟₀)
          {ω | (n : ℝ) ≤ |canonicalRV 0 ω|}) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (upperTruncMean (canonicalIIDLawSet 𝓟₀)) Filter.atTop (𝓝 μ_hi) ∧
      Filter.Tendsto (lowerTruncMean (canonicalIIDLawSet 𝓟₀)) Filter.atTop (𝓝 μ_lo) := by
  let 𝓟 := canonicalIIDLawSet 𝓟₀
  have h𝓟_ne : 𝓟.Nonempty := nonempty_canonicalIIDLawSet hne hprob
  have h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P :=
    fun _ hP ↦ isProbabilityMeasure_of_mem_canonicalIIDLawSet hP
  have htail := tendsto_tail_of_tendsto_upperExpectation hne hprob hμ hlim
  let M : ℝ := max (max |μ_lo| |μ_hi|) 1 + 1
  have hM_lo : |μ_lo| ≤ M - 1 := by
    have h1 : |μ_lo| ≤ max (max |μ_lo| |μ_hi|) 1 :=
      (le_max_left |μ_lo| |μ_hi|).trans (le_max_left _ 1)
    linarith
  have hM_hi : |μ_hi| ≤ M - 1 := by
    have h1 : |μ_hi| ≤ max (max |μ_lo| |μ_hi|) 1 :=
      (le_max_right |μ_lo| |μ_hi|).trans (le_max_left _ 1)
    linarith
  have hSn_cap := upperProb_abs_div_ge_tendsto_zero hne hprob hμ hlim hM_lo hM_hi
  obtain ⟨hbdd_up, hbdd_low⟩ :=
    bounded_truncMean_of_tail_and_cap hne hprob hconv hcomp htail hSn_cap
  obtain ⟨R₁, hR₁⟩ := hbdd_low.subset_closedBall (0 : ℝ)
  obtain ⟨R₂, hR₂⟩ := hbdd_up.subset_closedBall (0 : ℝ)
  let B : ℝ := max (max R₁ R₂) (max |μ_lo| |μ_hi|) + 1
  have hlow_le_B : ∀ n, |lowerTruncMean 𝓟 n| ≤ B := fun n ↦ by
    have hm : lowerTruncMean 𝓟 n ∈ Metric.closedBall (0 : ℝ) R₁ := hR₁ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm
    exact hm.trans (((le_max_left R₁ R₂).trans (le_max_left _ _)).trans (by linarith))
  have hup_le_B : ∀ n, |upperTruncMean 𝓟 n| ≤ B := fun n ↦ by
    have hm : upperTruncMean 𝓟 n ∈ Metric.closedBall (0 : ℝ) R₂ := hR₂ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm
    exact hm.trans (((le_max_right R₁ R₂).trans (le_max_left _ _)).trans (by linarith))
  have hμlo_le_B : |μ_lo| ≤ B :=
    ((le_max_left |μ_lo| |μ_hi|).trans (le_max_right _ _)).trans (by linarith)
  have hμhi_le_B : |μ_hi| ≤ B :=
    ((le_max_right |μ_lo| |μ_hi|).trans (le_max_right _ _)).trans (by linarith)
  have hsSup_conv : ∀ (φ : ℝ →ᵇ ℝ), IsBoundedLip (⇑φ) →
      Filter.Tendsto (fun n : ℕ ↦
        sSup ((⇑φ) '' Set.Icc (lowerTruncMean 𝓟 n) (upperTruncMean 𝓟 n)))
        Filter.atTop (𝓝 (sSup ((⇑φ) '' Set.Icc μ_lo μ_hi))) := by
    intro φ hφ_lip
    have hdiff0 := tendsto_upperExpectation_canonicalPartialSum_div_sub_max
      hne hprob hconv hcomp htail hbdd_low hbdd_up φ
    have hdiff_signed : Filter.Tendsto (fun n : ℕ ↦
        ProbabilityTheory.upperExpectation 𝓟 (fun ω ↦ φ (canonicalPartialSum n ω / (n : ℝ))) -
        sSup ((⇑φ) '' Set.Icc (lowerTruncMean 𝓟 n) (upperTruncMean 𝓟 n)))
        Filter.atTop (𝓝 0) :=
      tendsto_zero_of_abs_tendsto_zero hdiff0
    have hlim_φ : Filter.Tendsto (fun n : ℕ ↦
        ProbabilityTheory.upperExpectation 𝓟 (fun ω ↦ φ (canonicalPartialSum n ω / (n : ℝ))))
        Filter.atTop (𝓝 (sSup ((⇑φ) '' Set.Icc μ_lo μ_hi))) :=
      hlim (⇑φ) hφ_lip
    simpa using hlim_φ.sub hdiff_signed
  have hup_lim : Filter.Tendsto (upperTruncMean 𝓟) Filter.atTop (𝓝 μ_hi) := by
    let φ_hi := clippedIdBCF B
    have h1 := hsSup_conv φ_hi (clippedIdBCF_isBoundedLip B)
    have heq_n : ∀ n : ℕ,
        sSup ((⇑φ_hi) '' Set.Icc (lowerTruncMean 𝓟 n) (upperTruncMean 𝓟 n)) =
          upperTruncMean 𝓟 n := by
      intro n
      have hlu := lowerTruncMean_le_upperTruncMean h𝓟_ne h𝓟_prob n
      apply le_antisymm
      · refine csSup_le ((Set.nonempty_Icc.mpr hlu).image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        have hx_abs : |x| ≤ B := abs_le.mpr
          ⟨by linarith [(abs_le.mp (hlow_le_B n)).1, hx.1],
           by linarith [(abs_le.mp (hup_le_B n)).2, hx.2]⟩
        rw [clippedIdBCF_eq_of_abs_le hx_abs]
        exact hx.2
      · exact le_csSup (isCompact_Icc.image φ_hi.continuous).bddAbove
          ⟨upperTruncMean 𝓟 n, Set.right_mem_Icc.mpr hlu, clippedIdBCF_eq_of_abs_le (hup_le_B n)⟩
    have heq_lim : sSup ((⇑φ_hi) '' Set.Icc μ_lo μ_hi) = μ_hi := by
      apply le_antisymm
      · refine csSup_le ((Set.nonempty_Icc.mpr hμ).image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        have hx_abs : |x| ≤ B := abs_le.mpr
          ⟨by linarith [(abs_le.mp hμlo_le_B).1, hx.1],
           by linarith [(abs_le.mp hμhi_le_B).2, hx.2]⟩
        rw [clippedIdBCF_eq_of_abs_le hx_abs]
        exact hx.2
      · exact le_csSup (isCompact_Icc.image φ_hi.continuous).bddAbove
          ⟨μ_hi, Set.right_mem_Icc.mpr hμ, clippedIdBCF_eq_of_abs_le hμhi_le_B⟩
    simp only [heq_n, heq_lim] at h1
    exact h1
  have hlow_lim : Filter.Tendsto (lowerTruncMean 𝓟) Filter.atTop (𝓝 μ_lo) := by
    let φ_lo : ℝ →ᵇ ℝ := -(clippedIdBCF B)
    have hφ_lo_lip : IsBoundedLip (⇑φ_lo) :=
      (clippedIdBCF_isBoundedLip B).neg
    have h1 := hsSup_conv φ_lo hφ_lo_lip
    have heq_n : ∀ n : ℕ,
        sSup ((⇑φ_lo) '' Set.Icc (lowerTruncMean 𝓟 n) (upperTruncMean 𝓟 n)) =
          -lowerTruncMean 𝓟 n := by
      intro n
      have hlu := lowerTruncMean_le_upperTruncMean h𝓟_ne h𝓟_prob n
      apply le_antisymm
      · refine csSup_le ((Set.nonempty_Icc.mpr hlu).image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        have hx_abs : |x| ≤ B := abs_le.mpr
          ⟨by linarith [(abs_le.mp (hlow_le_B n)).1, hx.1],
           by linarith [(abs_le.mp (hup_le_B n)).2, hx.2]⟩
        change -clippedIdBCF B x ≤ -lowerTruncMean 𝓟 n
        rw [clippedIdBCF_eq_of_abs_le hx_abs]
        linarith [hx.1]
      · refine le_csSup (isCompact_Icc.image φ_lo.continuous).bddAbove
          ⟨lowerTruncMean 𝓟 n, Set.left_mem_Icc.mpr hlu, ?_⟩
        change -clippedIdBCF B (lowerTruncMean 𝓟 n) = -lowerTruncMean 𝓟 n
        rw [clippedIdBCF_eq_of_abs_le (hlow_le_B n)]
    have heq_lim : sSup ((⇑φ_lo) '' Set.Icc μ_lo μ_hi) = -μ_lo := by
      apply le_antisymm
      · refine csSup_le ((Set.nonempty_Icc.mpr hμ).image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        have hx_abs : |x| ≤ B := abs_le.mpr
          ⟨by linarith [(abs_le.mp hμlo_le_B).1, hx.1],
           by linarith [(abs_le.mp hμhi_le_B).2, hx.2]⟩
        change -clippedIdBCF B x ≤ -μ_lo
        rw [clippedIdBCF_eq_of_abs_le hx_abs]
        linarith [hx.1]
      · refine le_csSup (isCompact_Icc.image φ_lo.continuous).bddAbove
          ⟨μ_lo, Set.left_mem_Icc.mpr hμ, ?_⟩
        change -clippedIdBCF B μ_lo = -μ_lo
        rw [clippedIdBCF_eq_of_abs_le hμlo_le_B]
    simp only [heq_n, heq_lim] at h1
    have hneg_neg : Filter.Tendsto (fun n : ℕ ↦ - -lowerTruncMean 𝓟 n)
        Filter.atTop (𝓝 (- -μ_lo)) := h1.neg
    simp only [neg_neg] at hneg_neg
    exact hneg_neg
  exact ⟨htail, hup_lim, hlow_lim⟩

/-- **Theorem 3.2 (equation `(3.3)`)**:
Let `𝓟₀ : Set (Measure ℝ)` be nonempty, convex, narrowly compact, and consist of probability
measures, and let `μ_lo ≤ μ_hi`. Under `𝓟 = canonicalIIDLawSet 𝓟₀`,
`∀ φ : ℝ →ᵇ ℝ, 𝔼^𝓟[φ(S_n / n)] → max_{μ_lo ≤ μ ≤ μ_hi} φ(μ)` as `n → ∞` if and only if:
1. `n * V(|X₀| ≥ n) → 0` as `n → ∞`;
2. `upperTruncMean 𝓟 n → μ_hi` as `n → ∞`;
3. `lowerTruncMean 𝓟 n → μ_lo` as `n → ∞`. -/
theorem tendsto_upperExpectation_canonicalPartialSum_div_iff
    {𝓟₀ : Set (Measure ℝ)} (hne : 𝓟₀.Nonempty)
    (hprob : ∀ ν ∈ 𝓟₀, IsProbabilityMeasure ν)
    (hconv : Convex ℝ≥0 𝓟₀)
    (hcomp : IsCompact {ν : ProbabilityMeasure ℝ | (ν : Measure ℝ) ∈ 𝓟₀})
    {μ_lo μ_hi : ℝ} (hμ : μ_lo ≤ μ_hi) :
    (∀ φ : ℝ →ᵇ ℝ, Filter.Tendsto (fun n : ℕ ↦
        ProbabilityTheory.upperExpectation (canonicalIIDLawSet 𝓟₀)
          (fun ω ↦ φ (canonicalPartialSum n ω / (n : ℝ))))
      Filter.atTop (𝓝 (sSup ((⇑φ) '' Set.Icc μ_lo μ_hi)))) ↔
    (Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) *
        ProbabilityTheory.upperProb (canonicalIIDLawSet 𝓟₀)
          {ω | (n : ℝ) ≤ |canonicalRV 0 ω|}) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (upperTruncMean (canonicalIIDLawSet 𝓟₀)) Filter.atTop (𝓝 μ_hi) ∧
      Filter.Tendsto (lowerTruncMean (canonicalIIDLawSet 𝓟₀)) Filter.atTop (𝓝 μ_lo)) := by
  let 𝓟 := canonicalIIDLawSet 𝓟₀
  have h𝓟_ne : 𝓟.Nonempty := nonempty_canonicalIIDLawSet hne hprob
  have h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P :=
    fun _ hP ↦ isProbabilityMeasure_of_mem_canonicalIIDLawSet hP
  constructor
  · intro hlim
    refine tendsto_conditions_of_tendsto_boundedLip hne hprob hconv hcomp hμ fun φ hφ ↦ ?_
    let φ_bcf : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup φ hφ.continuous
      (Classical.choose hφ.bdd_nonneg)
      (fun x ↦ by rw [Real.norm_eq_abs]; exact (Classical.choose_spec hφ.bdd_nonneg).2 x)
    exact hlim φ_bcf
  · rintro ⟨htail, hup, hlow⟩ φ
    have hdiff0 := tendsto_upperExpectation_canonicalPartialSum_div_sub_max
      hne hprob hconv hcomp htail
      (isBounded_range_of_tendsto hlow) (isBounded_range_of_tendsto hup) φ
    have hdiff_signed : Filter.Tendsto (fun n : ℕ ↦
        ProbabilityTheory.upperExpectation 𝓟 (fun ω ↦ φ (canonicalPartialSum n ω / (n : ℝ))) -
        sSup ((⇑φ) '' Set.Icc (lowerTruncMean 𝓟 n) (upperTruncMean 𝓟 n)))
        Filter.atTop (𝓝 0) :=
      tendsto_zero_of_abs_tendsto_zero hdiff0
    have hsSup_lim := tendsto_sSup_Icc_image φ
      (fun n ↦ lowerTruncMean_le_upperTruncMean h𝓟_ne h𝓟_prob n) hμ hlow hup
    simpa using hdiff_signed.add hsSup_lim

/-- Bounded-Lipschitz test-function variant of Theorem 3.2 (eq. `(3.3)`):
on `canonicalIIDLawSet 𝓟₀`, convergence for all `φ ∈ C_{b,Lip}(ℝ)` is equivalent to the same
three necessary and sufficient conditions `(i)`–`(iii)`. -/
theorem tendsto_upperExpectation_canonicalPartialSum_div_iff_boundedLip
    {𝓟₀ : Set (Measure ℝ)} (hne : 𝓟₀.Nonempty)
    (hprob : ∀ ν ∈ 𝓟₀, IsProbabilityMeasure ν)
    (hconv : Convex ℝ≥0 𝓟₀)
    (hcomp : IsCompact {ν : ProbabilityMeasure ℝ | (ν : Measure ℝ) ∈ 𝓟₀})
    {μ_lo μ_hi : ℝ} (hμ : μ_lo ≤ μ_hi) :
    (∀ φ : ℝ → ℝ, IsBoundedLip φ → Filter.Tendsto (fun n : ℕ ↦
        ProbabilityTheory.upperExpectation (canonicalIIDLawSet 𝓟₀)
          (fun ω ↦ φ (canonicalPartialSum n ω / (n : ℝ))))
      Filter.atTop (𝓝 (sSup (φ '' Set.Icc μ_lo μ_hi)))) ↔
    (Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) *
        ProbabilityTheory.upperProb (canonicalIIDLawSet 𝓟₀)
          {ω | (n : ℝ) ≤ |canonicalRV 0 ω|}) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (upperTruncMean (canonicalIIDLawSet 𝓟₀)) Filter.atTop (𝓝 μ_hi) ∧
      Filter.Tendsto (lowerTruncMean (canonicalIIDLawSet 𝓟₀)) Filter.atTop (𝓝 μ_lo)) := by
  constructor
  · exact tendsto_conditions_of_tendsto_boundedLip hne hprob hconv hcomp hμ
  · intro hconds φ hφ
    let φ_bcf : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup φ hφ.continuous
      (Classical.choose hφ.bdd_nonneg)
      (fun x ↦ by rw [Real.norm_eq_abs]; exact (Classical.choose_spec hφ.bdd_nonneg).2 x)
    exact ((tendsto_upperExpectation_canonicalPartialSum_div_iff hne hprob hconv hcomp hμ).mpr
      hconds) φ_bcf

end CanonicalPengLLNSection

end Papers.arxiv_2106_00902

end
