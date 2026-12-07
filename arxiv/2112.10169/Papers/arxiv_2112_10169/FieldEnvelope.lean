module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bálint Farkas, Béla Nagy, Szilárd Gy.
   Révész, "On the weighted Bojanov-Chebyshev Problem and the sum of translates method of
   Fenton", arXiv:2112.10169, https://arxiv.org/abs/2112.10169, DOI:
   https://doi.org/10.4213/sm9714e. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10169.SumOfTranslates

/-!
# Upper Semicontinuous Envelope of an $n$-Field Function

Definition and invariance properties of the upper semicontinuous envelope $J^*$ of an arbitrary
$n$-field function $J : [0, 1] \to \underline{\mathbb{R}}$, proving that $J^*$ is an upper
semicontinuous $n$-field function with identical interval maxima, regularity set, and difference
map $\Phi$ on $\overline{S}_n$ (`arXiv:2112.10169v3`, Section 2, lines 455–466).

## Main declarations

- `Papers.arxiv_2112_10169.uscEnvelope`: upper semicontinuous envelope $J^*$ on $[0, 1]$.
- `Papers.arxiv_2112_10169.le_uscEnvelope_of_mem_Icc`: pointwise inequality $J(t) \le J^*(t)$.
- `Papers.arxiv_2112_10169.upperSemicontinuousOn_uscEnvelope`: upper semicontinuity of $J^*$ on
  $[0, 1]$.
- `Papers.arxiv_2112_10169.isFieldFunction_uscEnvelope`: preservation of the $n$-field
  condition.
- `Papers.arxiv_2112_10169.intervalMax_uscEnvelope_eq`,
  `Papers.arxiv_2112_10169.maxIntervalMax_uscEnvelope_eq`,
  `Papers.arxiv_2112_10169.minIntervalMax_uscEnvelope_eq`,
  `Papers.arxiv_2112_10169.regularitySet_uscEnvelope_eq`,
  `Papers.arxiv_2112_10169.diffMap_uscEnvelope_eq_on_closedSimplex`: invariance of interval
  maxima, $Y$, and $\Phi$ under replacing $J$ by $J^*$.

## Source correspondence

Corresponds to `vegtelen-revision-arxiv.tex` (`arXiv:2112.10169v3`),
Section 2 (lines 455–466, reducing arbitrary $n$-field functions to upper semicontinuous
$n$-field functions).

## Formalization Notes

None.
-/

public section

open Set Filter
open scoped Topology

namespace Papers.arxiv_2112_10169

attribute [local instance 10] Classical.propDecidable

/-! ### 5. Upper Semicontinuous Envelope of an $n$-Field Function -/

/-- Upper semicontinuous envelope of $J$ relative to $[0, 1]$, defined on $[0, 1]$ by
$J^*(t) = \inf_{\delta > 0} \sup_{s \in [0, 1] \cap B(t, \delta)} J(s)$ and `⊥` off $[0, 1]$. -/
noncomputable def uscEnvelope (J : ℝ → WithBot ℝ) (t : ℝ) : WithBot ℝ :=
  if t ∈ Set.Icc (0 : ℝ) 1 then
    ⨅ δ : {δ : ℝ // 0 < δ}, sSup (J '' (Set.Icc (0 : ℝ) 1 ∩ Metric.ball t δ.1)) else ⊥
theorem uscEnvelope_def (J : ℝ → WithBot ℝ) (t : ℝ) :
    uscEnvelope J t = if t ∈ Set.Icc (0 : ℝ) 1 then
      ⨅ δ : {δ : ℝ // 0 < δ}, sSup (J '' (Set.Icc (0 : ℝ) 1 ∩ Metric.ball t δ.1)) else ⊥ := by rfl

private lemma uscEnvelope_of_mem_Icc (J : ℝ → WithBot ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    uscEnvelope J t =
      ⨅ δ : {δ : ℝ // 0 < δ}, sSup (J '' (Set.Icc (0 : ℝ) 1 ∩ Metric.ball t δ.1)) := by
  simp only [uscEnvelope_def, ht, ↓reduceIte]

section EnvelopeAPI

variable {n : ℕ} {K J : ℝ → WithBot ℝ} {r y : Fin n → ℝ}

/-- Pointwise domination $J(t) \le J^*(t)$ on $[0, 1]$ for any $n$-field function $J$. -/
theorem le_uscEnvelope_of_mem_Icc (hJ : IsFieldFunction n J) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : J t ≤ uscEnvelope J t := by
  rw [uscEnvelope_of_mem_Icc J ht]
  let _ : Nonempty {δ : ℝ // 0 < δ} := ⟨⟨1, zero_lt_one⟩⟩
  exact le_ciInf fun δ ↦
    le_csSup (hJ.bddAbove_image_Icc.mono (Set.image_mono Set.inter_subset_left))
      (Set.mem_image_of_mem _ ⟨ht, Metric.mem_ball_self δ.2⟩)

private lemma uscEnvelope_le_of_upper_bound {M : ℝ}
    (hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, J s ≤ (M : WithBot ℝ)) (t : ℝ) :
    uscEnvelope J t ≤ (M : WithBot ℝ) := by
  rw [uscEnvelope_def]; split_ifs with ht
  · refine (ciInf_le (OrderBot.bddBelow _) ⟨1, zero_lt_one⟩).trans (csSup_le' ?_)
    rintro _ ⟨s, ⟨hs, _⟩, rfl⟩; exact hM s hs
  · exact bot_le

/-- For any $n$-field function $J$, `uscEnvelope J` is upper semicontinuous on $[0, 1]$. -/
theorem upperSemicontinuousOn_uscEnvelope (hJ : IsFieldFunction n J) :
    UpperSemicontinuousOn (uscEnvelope J) (Set.Icc (0 : ℝ) 1) := by
  let _ : Nonempty {δ : ℝ // 0 < δ} := ⟨⟨1, zero_lt_one⟩⟩
  intro t ht b hb; rw [uscEnvelope_of_mem_Icc J ht] at hb
  have hex : ∃ δ : {δ : ℝ // 0 < δ},
      sSup (J '' (Set.Icc (0 : ℝ) 1 ∩ Metric.ball t δ.1)) < b := by
    by_contra hall; push Not at hall; exact not_le_of_gt hb (le_ciInf hall)
  obtain ⟨δ, hδ_lt⟩ := hex
  let δ' : {d : ℝ // 0 < d} := ⟨δ.1 / 2, half_pos δ.2⟩
  have hbdd_t := hJ.bddAbove_image_Icc.mono
    (Set.image_mono (Set.inter_subset_left (t := Metric.ball t δ.1)))
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds t δ'.2)] with s hsIcc hs_ball
  rw [uscEnvelope_of_mem_Icc J hsIcc]
  have hsub_ball : Metric.ball s δ'.1 ⊆ Metric.ball t δ.1 :=
    Metric.ball_subset_ball' (by
      have hd : dist s t < δ.1 / 2 := hs_ball; change δ.1 / 2 + dist s t ≤ δ.1; linarith)
  refine ((ciInf_le (OrderBot.bddBelow _) δ').trans (csSup_le' ?_)).trans_lt hδ_lt
  rintro _ ⟨u, ⟨huIcc, hu_ball⟩, rfl⟩
  exact le_csSup hbdd_t (Set.mem_image_of_mem _ ⟨huIcc, hsub_ball hu_ball⟩)

private lemma weightedPointCount_mono {A B : Set ℝ} (hAB : A ⊆ B) :
    weightedPointCount A ≤ weightedPointCount B := by
  rw [weightedPointCount_def, weightedPointCount_def, two_mul, two_mul]
  have h0 : (if (0 : ℝ) ∈ A then (1 : ℕ∞) else 0) ≤ if (0 : ℝ) ∈ B then 1 else 0 := by
    split_ifs with hA0 hB0 <;>
      [exact le_rfl; exact absurd (hAB hA0) hB0; exact zero_le; exact le_rfl]
  have h1 : (if (1 : ℝ) ∈ A then (1 : ℕ∞) else 0) ≤ if (1 : ℝ) ∈ B then 1 else 0 := by
    split_ifs with hA1 hB1 <;>
      [exact le_rfl; exact absurd (hAB hA1) hB1; exact zero_le; exact le_rfl]
  have henc := Set.encard_le_encard (Set.inter_subset_inter_left (Set.Ioo (0 : ℝ) 1) hAB)
  exact add_le_add (add_le_add h0 h1) (add_le_add henc henc)

/-- For any $n$-field function $J$, `uscEnvelope J` is also an $n$-field function. -/
theorem isFieldFunction_uscEnvelope (hJ : IsFieldFunction n J) :
    IsFieldFunction n (uscEnvelope J) := by
  rcases hJ.exists_upper_bound with ⟨M, hM⟩
  refine ⟨⟨M, fun t _ ↦ uscEnvelope_le_of_upper_bound hM t⟩,
    hJ.two_mul_lt_weightedPointCount.trans_le (weightedPointCount_mono fun t ht ↦ ?_)⟩
  rw [mem_finitenessSet_iff] at ht ⊢
  exact ⟨ht.1, ne_bot_of_le_ne_bot ht.2 (le_uscEnvelope_of_mem_Icc hJ ht.1)⟩

private lemma exists_open_inter_Icc_subset_nodeInterval (y : Fin n → ℝ) (j : Fin (n + 1)) {t : ℝ}
    (ht : t ∈ nodeInterval y j) (hne : ∀ i : Fin n, t ≠ y i) :
    ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧ V ∩ Set.Icc (0 : ℝ) 1 ⊆ nodeInterval y j := by
  obtain ⟨ht1, ht2⟩ := mem_nodeInterval_iff.mp ht
  refine ⟨(if j = 0 then Set.univ else Set.Ioi (extNode y j.castSucc)) ∩
    (if j = Fin.last n then Set.univ else Set.Iio (extNode y j.succ)),
    IsOpen.inter (by split_ifs <;> [exact isOpen_univ; exact isOpen_Ioi])
      (by split_ifs <;> [exact isOpen_univ; exact isOpen_Iio]), ⟨?_, ?_⟩, ?_⟩
  · split_ifs with hj0; · trivial
    obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hj0
    exact lt_of_le_of_ne ht1 fun h ↦ hne i (h.symm.trans (extNode_succ_castSucc y i))
  · split_ifs with hjl; · trivial
    obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hjl
    exact lt_of_le_of_ne ht2 fun h ↦ hne i (h.trans (extNode_castSucc_succ y i))
  · rintro s ⟨⟨hs1, hs2⟩, hsIcc⟩; refine mem_nodeInterval_iff.mpr ⟨?_, ?_⟩
    · by_cases hj0 : j = 0; · subst hj0; simpa using hsIcc.1
      simp only [hj0, ↓reduceIte, Set.mem_Ioi] at hs1; exact hs1.le
    · by_cases hjl : j = Fin.last n; · subst hjl; simpa [Fin.succ_last] using hsIcc.2
      simp only [hjl, ↓reduceIte, Set.mem_Iio] at hs2; exact hs2.le

/-- Replacing $J$ by `uscEnvelope J` leaves every interval maximum $m_j(\mathbf{y})$ unchanged on
$\overline{S}_n$ when $K$ is singular and $r_i > 0$. -/
theorem intervalMax_uscEnvelope_eq (hK : IsSingularKernel K) (hJ : IsFieldFunction n J)
    (hr : ∀ i, 0 < r i) (hy : y ∈ closedSimplex n) (j : Fin (n + 1)) :
    intervalMax K (uscEnvelope J) r y j = intervalMax K J r y j := by
  have hr0 : ∀ i, 0 ≤ r i := fun i ↦ (hr i).le
  refine le_antisymm (intervalMax_le fun t htj ↦ ?_) (intervalMax_le fun t htj ↦
    (sumOfTranslates_mono hr0 (le_uscEnvelope_of_mem_Icc hJ (nodeInterval_subset_Icc hy j htj))
      fun _ ↦ le_rfl).trans
      (le_intervalMax hK.toIsKernelFunction (isFieldFunction_uscEnvelope hJ) hr0 hy htj))
  have htIcc := nodeInterval_subset_Icc hy j htj
  by_cases hp_bot : pureSumOfTranslates K r y t = ⊥
  · rw [sumOfTranslates_def, hp_bot, WithBot.add_bot]; exact bot_le
  · by_cases hu_bot : uscEnvelope J t = ⊥
    · rw [sumOfTranslates_def, hu_bot, WithBot.bot_add]; exact bot_le
    · obtain ⟨V₁, hV₁_open, htV₁, hV₁_sub⟩ := exists_open_inter_Icc_subset_nodeInterval y j htj
        fun i heq ↦ hp_bot (pureSumOfTranslates_eq_bot_iff.mpr ⟨i, by
          rw [heq, sub_self, hK.zero_eq_bot]⟩)
      obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.isOpen_iff.mp hV₁_open t htV₁
      let u : ℝ := realVal (uscEnvelope J t); let p₀ : ℝ := realVal (pureSumOfTranslates K r y t)
      have hu_eq := (coe_realVal_of_ne_bot hu_bot).symm
      have hp_eq := (coe_realVal_of_ne_bot hp_bot).symm
      have hbound : ∀ ε > (0 : ℝ), ↑(u + p₀ - ε) ≤ intervalMax K J r y j := fun ε hε ↦ by
        obtain ⟨O, hO_open, htO, hO_sub⟩ := mem_nhdsWithin.mp
          ((continuousOn_pureSumOfTranslates_snd hK.toIsKernelFunction hr hy t htIcc
            ).preimage_mem_nhdsWithin
            (hp_eq ▸ Ioi_mem_nhds (WithBot.coe_lt_coe.mpr (by linarith : p₀ - ε / 2 < p₀))))
        obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hO_open t htO
        let δ : {d : ℝ // 0 < d} := ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁⟩
        have hu_lt : ((u - ε / 2 : ℝ) : WithBot ℝ) <
            sSup (J '' (Set.Icc (0 : ℝ) 1 ∩ Metric.ball t δ.1)) :=
          (WithBot.coe_lt_coe.mpr (by linarith)).trans_le
            (hu_eq ▸ uscEnvelope_of_mem_Icc J htIcc ▸ ciInf_le (OrderBot.bddBelow _) δ)
        have hnot_ub : ¬ ∀ s ∈ Set.Icc (0 : ℝ) 1 ∩ Metric.ball t δ.1,
            J s ≤ ((u - ε / 2 : ℝ) : WithBot ℝ) :=
          fun hub ↦ not_le_of_gt hu_lt (csSup_le' (by rintro _ ⟨s, hs, rfl⟩; exact hub s hs))
        push Not at hnot_ub; obtain ⟨s, ⟨hsIcc, hs_ball⟩, hs_gt⟩ := hnot_ub
        have hs_yj := hV₁_sub ⟨hball₀ (Metric.ball_subset_ball (min_le_left δ₀ δ₁) hs_ball), hsIcc⟩
        have hps := hO_sub ⟨hball₁ (Metric.ball_subset_ball (min_le_right δ₀ δ₁) hs_ball), hsIcc⟩
        exact ((by rw [← WithBot.coe_add]; congr 1; ring :
          ((u + p₀ - ε : ℝ) : WithBot ℝ) = ↑(u - ε / 2) + ↑(p₀ - ε / 2)).trans_le
          (add_le_add hs_gt.le hps.le)).trans
          (sumOfTranslates_def K J r y s ▸ le_intervalMax hK.toIsKernelFunction hJ hr0 hy hs_yj)
      have hm_ne_bot := ne_bot_of_le_ne_bot WithBot.coe_ne_bot (hbound 1 zero_lt_one)
      rw [sumOfTranslates_def, hu_eq, hp_eq, ← WithBot.coe_add,
        ← coe_realVal_of_ne_bot hm_ne_bot, WithBot.coe_le_coe]
      exact le_of_forall_pos_le_add fun ε hε ↦ by
        linarith [WithBot.coe_le_coe.mp (coe_realVal_of_ne_bot hm_ne_bot ▸ hbound ε hε)]

/-- `maxIntervalMax` is invariant under replacing $J$ by `uscEnvelope J` on $\overline{S}_n$. -/
theorem maxIntervalMax_uscEnvelope_eq (hK : IsSingularKernel K) (hJ : IsFieldFunction n J)
    (hr : ∀ i, 0 < r i) (hy : y ∈ closedSimplex n) :
    maxIntervalMax K (uscEnvelope J) r y = maxIntervalMax K J r y := by
  simp only [maxIntervalMax_def, intervalMax_uscEnvelope_eq hK hJ hr hy]

/-- `minIntervalMax` is invariant under replacing $J$ by `uscEnvelope J` on $\overline{S}_n$. -/
theorem minIntervalMax_uscEnvelope_eq (hK : IsSingularKernel K) (hJ : IsFieldFunction n J)
    (hr : ∀ i, 0 < r i) (hy : y ∈ closedSimplex n) :
    minIntervalMax K (uscEnvelope J) r y = minIntervalMax K J r y := by
  simp only [minIntervalMax_def, intervalMax_uscEnvelope_eq hK hJ hr hy]

/-- `regularitySet` is invariant under replacing $J$ by `uscEnvelope J` when $K$ is singular. -/
theorem regularitySet_uscEnvelope_eq (hK : IsSingularKernel K) (hJ : IsFieldFunction n J)
    (hr : ∀ i, 0 < r i) : regularitySet K (uscEnvelope J) r = regularitySet K J r := by
  ext y; rw [mem_regularitySet_iff, mem_regularitySet_iff]
  exact and_congr_right fun hy ↦ forall_congr' fun j ↦ by
    rw [intervalMax_uscEnvelope_eq hK hJ hr (openSimplex_subset_closedSimplex n hy) j]

/-- `diffMap` on $\overline{S}_n$ is invariant under replacing $J$ by `uscEnvelope J`. -/
theorem diffMap_uscEnvelope_eq_on_closedSimplex (hK : IsSingularKernel K)
    (hJ : IsFieldFunction n J) (hr : ∀ i, 0 < r i) :
    ∀ y ∈ closedSimplex n, diffMap K (uscEnvelope J) r y = diffMap K J r y := by
  intro y hy; ext k; simp only [diffMap_apply, intervalMax_uscEnvelope_eq hK hJ hr hy]

end EnvelopeAPI
end Papers.arxiv_2112_10169

end
