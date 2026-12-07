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
# Minimax and Maximin Equioscillation for Sum of Translates

This module establishes the minimax and maximin equioscillation theorems for weighted sums of
translates $F(\mathbf{y}, t) = J(t) + \sum_{j=0}^{n-1} r_j K(t - y_j)$ on $[0, 1]$ with positive
weights $r_j > 0$, a singular strictly concave strictly monotone kernel $K$, and an upper
semicontinuous external $n$-field function $J$:

1. **Minimax existence and equioscillation**:
`Papers.arxiv_2112_10169.exists_minimax_closedSimplex` shows
   that $\overline{m}$ attains its minimum $M(\overline{S}_n)$ on the compact simplex
   $\overline{S}_n$. `Papers.arxiv_2112_10169.isEquioscillationPoint_of_isMinOn_maxIntervalMax`,
   `Papers.arxiv_2112_10169.isEquioscillationPoint_of_maxIntervalMax_eq_minimaxVal`, and
   `Papers.arxiv_2112_10169.minimax_equioscillation` prove that every minimax node system
   $\mathbf{w} \in \overline{S}_n$ satisfies $m_0(\mathbf{w}) = \dots = m_n(\mathbf{w})$ and lies
   in the regularity set $Y \subseteq S_n$, yielding the minimax identity
   $M(Y) = M(S_n) = M(\overline{S}_n)$
   (`Papers.arxiv_2112_10169.minimaxVal_regularitySet_eq_openSimplex_of_strict`).
2. **Maximin existence and equioscillation**:
`Papers.arxiv_2112_10169.exists_maximin_closedSimplex` shows
   that $\underline{m}$ attains its maximum $m(\overline{S}_n)$ on $\overline{S}_n$.
   `Papers.arxiv_2112_10169.isEquioscillationPoint_of_isMaxOn_minIntervalMax`,
   `Papers.arxiv_2112_10169.isEquioscillationPoint_of_minIntervalMax_eq_maximinVal`, and
   `Papers.arxiv_2112_10169.maximin_equioscillation` prove that every maximin node system
   $\mathbf{y} \in \overline{S}_n$ belongs to $Y \subseteq S_n$ and is an equioscillation point.

## Main declarations

- `Papers.arxiv_2112_10169.isMinOn_maxIntervalMax_closedSimplex_iff`,
  `Papers.arxiv_2112_10169.isMaxOn_minIntervalMax_closedSimplex_iff`: characterizations of minimax
  and
  maximin node systems on $\overline{S}_n$ via `minimaxVal` and `maximinVal`.
- `Papers.arxiv_2112_10169.exists_minimax_closedSimplex`: attainment of $M(\overline{S}_n)$ on
  $\overline{S}_n$.
- `Papers.arxiv_2112_10169.isEquioscillationPoint_of_isMinOn_maxIntervalMax`,
  `Papers.arxiv_2112_10169.isEquioscillationPoint_of_maxIntervalMax_eq_minimaxVal`,
  `Papers.arxiv_2112_10169.minimax_equioscillation`: minimax equioscillation and membership in the
  regularity set $Y$.
- `Papers.arxiv_2112_10169.minimaxVal_regularitySet_eq_openSimplex_of_strict`: equality of minimax
  values
  $M(Y) = M(S_n) = M(\overline{S}_n)$.
- `Papers.arxiv_2112_10169.exists_maximin_closedSimplex`: attainment of $m(\overline{S}_n)$ on
  $\overline{S}_n$.
- `Papers.arxiv_2112_10169.isEquioscillationPoint_of_isMaxOn_minIntervalMax`,
  `Papers.arxiv_2112_10169.isEquioscillationPoint_of_minIntervalMax_eq_maximinVal`,
  `Papers.arxiv_2112_10169.maximin_equioscillation`: maximin regularity and equioscillation.

## Source correspondence

Anchored to `vegtelen-revision-arxiv.tex` (`arXiv:2112.10169v3`):

- `\label{sec:basics}` (lines 426–432):
  `Papers.arxiv_2112_10169.minimaxVal_regularitySet_eq_openSimplex_of_strict`.
- `\label{thm:EquiThm}`, `\eqref{eq:MSpoint}`, `\eqref{eq:equioscillation}` (lines 598–671):
  `Papers.arxiv_2112_10169.exists_minimax_closedSimplex`,
  `Papers.arxiv_2112_10169.isEquioscillationPoint_of_isMinOn_maxIntervalMax`,
  `Papers.arxiv_2112_10169.isEquioscillationPoint_of_maxIntervalMax_eq_minimaxVal`,
  `Papers.arxiv_2112_10169.minimax_equioscillation`.
- `\label{thm:maximinthm}` (lines 673–720):
  `Papers.arxiv_2112_10169.exists_maximin_closedSimplex`,
  `Papers.arxiv_2112_10169.isEquioscillationPoint_of_isMaxOn_minIntervalMax`,
  `Papers.arxiv_2112_10169.isEquioscillationPoint_of_minIntervalMax_eq_maximinVal`,
  `Papers.arxiv_2112_10169.maximin_equioscillation`.

## Formalization Notes

None.
-/

public section

open Set Filter
open scoped Topology

namespace Papers.arxiv_2112_10169

/-! ### 1. Minimax and Maximin Characterizations on the Closed Simplex -/

/-- A node system $\mathbf{w} \in \overline{S}_n$ minimizes $\overline{m}$ on $\overline{S}_n$ if
and only if $\overline{m}(\mathbf{w}) = M(\overline{S}_n)$. -/
theorem isMinOn_maxIntervalMax_closedSimplex_iff {n : ℕ} {K J : ℝ → WithBot ℝ}
    {r w : Fin n → ℝ} (hw : w ∈ closedSimplex n) :
    IsMinOn (maxIntervalMax K J r) (closedSimplex n) w ↔
      maxIntervalMax K J r w = minimaxVal K J r (closedSimplex n) := by
  rw [minimaxVal_def]
  refine ⟨fun hmin ↦ le_antisymm (le_csInf ((nonempty_closedSimplex n).image _) ?_)
    (csInf_le (OrderBot.bddBelow _) (Set.mem_image_of_mem _ hw)), fun heq z hz ↦ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; exact hmin hz
  · change maxIntervalMax K J r w ≤ maxIntervalMax K J r z
    exact heq ▸ csInf_le (OrderBot.bddBelow _) (Set.mem_image_of_mem _ hz)

/-- For a kernel function $K$, $n$-field $J$, and nonnegative weights $r_j \ge 0$, a node system
$\mathbf{y} \in \overline{S}_n$ maximizes $\underline{m}$ on $\overline{S}_n$ if and only if
$\underline{m}(\mathbf{y}) = m(\overline{S}_n)$. -/
theorem isMaxOn_minIntervalMax_closedSimplex_iff {n : ℕ} {K J : ℝ → WithBot ℝ}
    {r y : Fin n → ℝ} (hK : IsKernelFunction K) (hJ : IsFieldFunction n J)
    (hr : ∀ j : Fin n, 0 ≤ r j) (hy : y ∈ closedSimplex n) :
    IsMaxOn (minIntervalMax K J r) (closedSimplex n) y ↔
      minIntervalMax K J r y = maximinVal K J r (closedSimplex n) := by
  rw [maximinVal_def]
  refine ⟨fun hmax ↦ le_antisymm
    (le_csSup ⟨_, by rintro _ ⟨z, hz, rfl⟩; exact hmax hz⟩ (Set.mem_image_of_mem _ hy))
    (csSup_le' (by rintro _ ⟨z, hz, rfl⟩; exact hmax hz)), fun heq z hz ↦ ?_⟩
  rcases hK.exists_upper_bound with ⟨MK, hMK⟩
  rcases hJ.exists_upper_bound with ⟨MJ, hMJ⟩
  have hbdd : BddAbove (minIntervalMax K J r '' closedSimplex n) := by
    refine ⟨((MJ + ∑ i : Fin n, r i * MK : ℝ) : WithBot ℝ), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    refine (minIntervalMax_le_maxIntervalMax K J r x).trans ?_
    rw [maxIntervalMax_def]
    refine Finset.sup'_le _ _ fun j _ ↦ intervalMax_le fun t ht ↦ ?_
    have htIcc := nodeInterval_subset_Icc hx j ht
    rw [sumOfTranslates_def, pureSumOfTranslates_def, WithBot.coe_add]
    refine add_le_add (hMJ t htIcc) ?_
    have hsum_coe : ((∑ i : Fin n, r i * MK : ℝ) : WithBot ℝ) =
        ∑ i : Fin n, ((r i * MK : ℝ) : WithBot ℝ) := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => simp only [Finset.sum_insert ha, WithBot.coe_add, ih]
    rw [hsum_coe]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hxi := (mem_closedSimplex_iff.mp hx).1 i
    have hsub : t - x i ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [htIcc.1, hxi.2], by linarith [htIcc.2, hxi.1]⟩
    simpa only [posMulWithBot_coe] using posMulWithBot_mono (hr i) (hMK (t - x i) hsub)
  change minIntervalMax K J r z ≤ minIntervalMax K J r y
  exact heq ▸ le_csSup hbdd (Set.mem_image_of_mem _ hz)

/-! ### 2. Perturbation Infrastructure for Interval Maxima -/

private lemma extNode_castSucc_of_pos {n : ℕ} (z : Fin n → ℝ) {k : Fin (n + 1)}
    (hk0 : 0 < k.1) :
    extNode z k.castSucc = z ⟨k.1 - 1, by omega⟩ := by
  let idx : Fin n := ⟨k.1 - 1, by omega⟩
  have hk : k.castSucc = idx.castSucc.succ := by
    ext; simp only [Fin.val_castSucc, Fin.val_succ, idx]; omega
  rw [hk, extNode_castSucc_succ]

private lemma extNode_succ_of_lt {n : ℕ} (z : Fin n → ℝ) {k : Fin (n + 1)}
    (hkn : k.1 < n) :
    extNode z k.succ = z ⟨k.1, hkn⟩ := by
  let idx : Fin n := ⟨k.1, hkn⟩
  have hk : k.succ = idx.castSucc.succ := by
    ext; simp only [Fin.val_succ, Fin.val_castSucc, idx]
  rw [hk, extNode_castSucc_succ]

private lemma sum_posMulWithBot_of_nonempty {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (r : ι → ℝ) (x : WithBot ℝ) :
    (∑ i ∈ s, posMulWithBot (r i) x) = posMulWithBot (∑ i ∈ s, r i) x := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp only [Finset.sum_singleton]
  | cons a t hat hne ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ih, posMulWithBot_add_left]

private lemma upperSemicontinuousOn_translates_finset {n : ℕ} {K : ℝ → WithBot ℝ}
    (hK : IsKernelFunction K) {r z : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (hz : z ∈ closedSimplex n) (S : Finset (Fin n)) {E : Set ℝ}
    (hE : E ⊆ Set.Icc (0 : ℝ) 1) :
    UpperSemicontinuousOn (fun t ↦ ∑ i ∈ S, posMulWithBot (r i) (K (t - z i))) E := by
  refine upperSemicontinuousOn_finset_sum_withBot fun i _ ↦ ?_
  have hzi := (mem_closedSimplex_iff.mp hz).1 i
  have hcont : ContinuousOn (fun t : ℝ ↦ posMulWithBot (r i) (K (t - z i))) E :=
    (continuous_posMulWithBot (hr i)).comp_continuousOn
      (hK.continuousOn_Icc.comp (continuous_id.sub continuous_const).continuousOn
        fun t ht ↦ ⟨by linarith [(hE ht).1, hzi.2], by linarith [(hE ht).2, hzi.1]⟩)
  exact hcont.upperSemicontinuousOn

private lemma sSup_sumOfTranslates_lt_maxIntervalMax_of_lt {n : ℕ} {K J : ℝ → WithBot ℝ}
    {r w w' : Fin n → ℝ} (hK : IsKernelFunction K) (hJ : IsFieldFunction n J)
    (hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1)) (hr : ∀ i, 0 < r i)
    (hw : w ∈ closedSimplex n) (hw' : w' ∈ closedSimplex n)
    (S_act : Finset (Fin n)) (h_unchanged : ∀ i ∈ S_actᶜ, w' i = w i)
    {A B : Set ℝ} (hA : IsCompact A) (hB : IsCompact B) (hAne : A.Nonempty)
    (hAB : A ⊆ B) (hB_sub : B ⊆ Set.Icc (0 : ℝ) 1)
    (hlt : ∀ t ∈ A, (∑ i ∈ S_act, posMulWithBot (r i) (K (t - w' i))) <
      ∑ i ∈ S_act, posMulWithBot (r i) (K (t - w i))) :
    sSup ((fun t ↦ sumOfTranslates K J r w' t) '' A) < maxIntervalMax K J r w := by
  classical
  have hr0 : ∀ i, 0 ≤ r i := fun i ↦ (hr i).le
  let f_pert : ℝ → WithBot ℝ := fun t ↦ ∑ i ∈ S_act, posMulWithBot (r i) (K (t - w' i))
  let g_orig : ℝ → WithBot ℝ := fun t ↦ ∑ i ∈ S_act, posMulWithBot (r i) (K (t - w i))
  let h_bg : ℝ → WithBot ℝ := fun t ↦ J t + ∑ i ∈ S_actᶜ, posMulWithBot (r i) (K (t - w i))
  have heq_w' : ∀ t, sumOfTranslates K J r w' t = f_pert t + h_bg t := fun t ↦ by
    rw [sumOfTranslates_eq_add_sum_compl K J r w' t S_act]
    congr 2
    exact Finset.sum_congr rfl fun i hi ↦ by rw [h_unchanged i hi]
  have heq_w : ∀ t, sumOfTranslates K J r w t = g_orig t + h_bg t := fun t ↦
    sumOfTranslates_eq_add_sum_compl K J r w t S_act
  by_cases hh_ne : ∃ t ∈ A, h_bg t ≠ ⊥
  · have hf_usc : UpperSemicontinuousOn f_pert A :=
      upperSemicontinuousOn_translates_finset hK hr hw' S_act (hAB.trans hB_sub)
    have hg_usc : UpperSemicontinuousOn g_orig B :=
      upperSemicontinuousOn_translates_finset hK hr hw S_act hB_sub
    have hh_usc : UpperSemicontinuousOn h_bg B :=
      UpperSemicontinuousOn.add_withBot (hJ_usc.mono hB_sub)
        (upperSemicontinuousOn_translates_finset hK hr hw S_actᶜ hB_sub)
    have hsup_lt := sSup_lt_sSup_of_lt_on_compact_of_isCompact hf_usc hg_usc hh_usc
      hA hB hAne hAB hlt hh_ne
    have himg_A : ((fun t ↦ sumOfTranslates K J r w' t) '' A) =
        ((fun t ↦ f_pert t + h_bg t) '' A) := by
      ext x; simp only [Set.mem_image, heq_w']
    have himg_B : ((fun t ↦ g_orig t + h_bg t) '' B) =
        ((fun t ↦ sumOfTranslates K J r w t) '' B) := by
      ext x; simp only [Set.mem_image, heq_w]
    rw [himg_A]
    refine hsup_lt.trans_le ?_
    rw [himg_B]
    refine csSup_le' ?_
    rintro _ ⟨t, htB, rfl⟩
    obtain ⟨k, htk⟩ := exists_mem_nodeInterval w (hB_sub htB)
    exact (le_intervalMax hK hJ hr0 hw htk).trans (intervalMax_le_maxIntervalMax K J r w k)
  · push Not at hh_ne
    have hbot : sSup ((fun t ↦ sumOfTranslates K J r w' t) '' A) ≤ ⊥ := by
      refine csSup_le' ?_
      rintro _ ⟨t, htA, rfl⟩
      dsimp only
      rw [heq_w' t, hh_ne t htA, WithBot.add_bot]
    exact (le_bot_iff.mp hbot).trans_lt
      (bot_lt_iff_ne_bot.mpr (maxIntervalMax_ne_bot hK hJ hr0 hw))

private lemma maxIntervalMax_lt_of_sSup_lt_of_intervalMax_lt {n : ℕ} {K J : ℝ → WithBot ℝ}
    {r y : Fin n → ℝ} (hK : IsKernelFunction K) (hJ : IsFieldFunction n J)
    (hr : ∀ i, 0 ≤ r i) (hy : y ∈ closedSimplex n) {j : Fin (n + 1)}
    {A : Set ℝ} (hA_sub : A ⊆ Set.Icc (0 : ℝ) 1)
    (hcover : Set.Icc (0 : ℝ) 1 ⊆ A ∪ nodeInterval y j)
    {M : WithBot ℝ} (hA_lt : sSup ((fun t ↦ sumOfTranslates K J r y t) '' A) < M)
    (hj_lt : intervalMax K J r y j < M) :
    maxIntervalMax K J r y < M := by
  rw [maxIntervalMax_eq_sSup_Icc hK hJ hr hy]
  have hbddA := bddAbove_sumOfTranslates_subset_Icc hK hJ hr hy hA_sub
  have hbddJ := bddAbove_sumOfTranslates_subset_Icc hK hJ hr hy (nodeInterval_subset_Icc hy j)
  have hle : sSup ((fun t ↦ sumOfTranslates K J r y t) '' Set.Icc (0 : ℝ) 1) ≤
      max (sSup ((fun t ↦ sumOfTranslates K J r y t) '' A)) (intervalMax K J r y j) := by
    refine csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro _ ⟨t, htIcc, rfl⟩
    rcases hcover htIcc with htA | htj
    · exact (le_csSup hbddA (Set.mem_image_of_mem _ htA)).trans (le_max_left _ _)
    · rw [intervalMax_def]
      exact (le_csSup hbddJ (Set.mem_image_of_mem _ htj)).trans (le_max_right _ _)
  exact hle.trans_lt (max_lt hA_lt hj_lt)

private lemma intervalMax_lt_intervalMax_of_lt {n : ℕ} {K J : ℝ → WithBot ℝ}
    {r y y' : Fin n → ℝ} (hK : IsKernelFunction K) (hJ : IsFieldFunction n J)
    (hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1)) (hr : ∀ k, 0 < r k)
    (hy : y ∈ closedSimplex n) (hy' : y' ∈ closedSimplex n)
    (S_act : Finset (Fin n)) (h_unchanged : ∀ k ∈ S_actᶜ, y' k = y k)
    {i : Fin (n + 1)} (hi_ne_bot : intervalMax K J r y i ≠ ⊥)
    (hsub_int : nodeInterval y i ⊆ nodeInterval y' i)
    (hlt : ∀ t ∈ nodeInterval y i, (∑ k ∈ S_act, posMulWithBot (r k) (K (t - y k))) <
      ∑ k ∈ S_act, posMulWithBot (r k) (K (t - y' k))) :
    intervalMax K J r y i < intervalMax K J r y' i := by
  classical
  let f_orig : ℝ → WithBot ℝ := fun t ↦ ∑ k ∈ S_act, posMulWithBot (r k) (K (t - y k))
  let g_pert : ℝ → WithBot ℝ := fun t ↦ ∑ k ∈ S_act, posMulWithBot (r k) (K (t - y' k))
  let h_bg : ℝ → WithBot ℝ := fun t ↦ J t + ∑ k ∈ S_actᶜ, posMulWithBot (r k) (K (t - y k))
  have heq_y : ∀ t, sumOfTranslates K J r y t = f_orig t + h_bg t := fun t ↦
    sumOfTranslates_eq_add_sum_compl K J r y t S_act
  have heq_y' : ∀ t, sumOfTranslates K J r y' t = g_pert t + h_bg t := fun t ↦ by
    rw [sumOfTranslates_eq_add_sum_compl K J r y' t S_act]
    congr 2
    exact Finset.sum_congr rfl fun k hk ↦ by rw [h_unchanged k hk]
  have hh_ne : ∃ t ∈ nodeInterval y i, h_bg t ≠ ⊥ := by
    by_contra h_all_bot
    push Not at h_all_bot
    refine hi_ne_bot ((intervalMax_eq_bot_iff hK hJ (fun k ↦ (hr k).le) hy).mpr fun t ht ↦ ?_)
    rw [heq_y t, h_all_bot t ht, WithBot.add_bot]
  have hB_sub := nodeInterval_subset_Icc hy' i
  have hf_usc : UpperSemicontinuousOn f_orig (nodeInterval y i) :=
    upperSemicontinuousOn_translates_finset hK hr hy S_act (nodeInterval_subset_Icc hy i)
  have hg_usc : UpperSemicontinuousOn g_pert (nodeInterval y' i) :=
    upperSemicontinuousOn_translates_finset hK hr hy' S_act hB_sub
  have hh_usc : UpperSemicontinuousOn h_bg (nodeInterval y' i) :=
    UpperSemicontinuousOn.add_withBot (hJ_usc.mono hB_sub)
      (upperSemicontinuousOn_translates_finset hK hr hy S_actᶜ hB_sub)
  have hsup_lt := sSup_lt_sSup_of_lt_on_compact_of_isCompact hf_usc hg_usc hh_usc
    (isCompact_nodeInterval y i) (isCompact_nodeInterval y' i)
    (nonempty_nodeInterval_of_mem_closedSimplex hy i) hsub_int hlt hh_ne
  rw [intervalMax_def, intervalMax_def]
  convert hsup_lt using 2 <;> [ext x; ext x] <;> simp only [Set.mem_image, heq_y, heq_y']

private lemma eventually_intervalMax_lt_nhdsGT {n : ℕ} {K J : ℝ → WithBot ℝ}
    {r w : Fin n → ℝ} (hK_sing : IsSingularKernel K) (hJ : IsFieldFunction n J)
    (hr : ∀ i, 0 < r i) (hw : w ∈ closedSimplex n) {j : Fin (n + 1)} {M : WithBot ℝ}
    (hlt : intervalMax K J r w j < M) {γ : ℝ → Fin n → ℝ} (hγ_cont : Continuous γ)
    (hγ0 : γ 0 = w) (hγ_mem : ∀ᶠ h in 𝓝[>] (0 : ℝ), γ h ∈ closedSimplex n) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), intervalMax K J r (γ h) j < M := by
  have htend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[closedSimplex n] w) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ
      (hγ0 ▸ hγ_cont.continuousWithinAt) hγ_mem
  exact ((continuousOn_intervalMax hK_sing hJ hr j w hw).tendsto.comp htend).eventually
    (Iio_mem_nhds hlt)

private lemma eventually_lt_intervalMax_nhdsGT {n : ℕ} {K J : ℝ → WithBot ℝ}
    {r y : Fin n → ℝ} (hK_sing : IsSingularKernel K) (hJ : IsFieldFunction n J)
    (hr : ∀ i, 0 < r i) (hy : y ∈ closedSimplex n) {j : Fin (n + 1)} {M : WithBot ℝ}
    (hgt : M < intervalMax K J r y j) {γ : ℝ → Fin n → ℝ} (hγ_cont : Continuous γ)
    (hγ0 : γ 0 = y) (hγ_mem : ∀ᶠ h in 𝓝[>] (0 : ℝ), γ h ∈ closedSimplex n) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), M < intervalMax K J r (γ h) j := by
  have htend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[closedSimplex n] y) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ
      (hγ0 ▸ hγ_cont.continuousWithinAt) hγ_mem
  exact ((continuousOn_intervalMax hK_sing hJ hr j y hy).tendsto.comp htend).eventually
    (Ioi_mem_nhds hgt)

/-! ### 3. Minimax Existence and Equioscillation -/

private lemma eventually_minimax_interior_mem {n : ℕ} {w : Fin n → ℝ}
    (hw : w ∈ closedSimplex n) {j : Fin (n + 1)} (hj_pos : 0 < j.1) (hj_lt : j.1 < n)
    (ha0 : 0 < extNode w j.castSucc) (hb1 : extNode w j.succ < 1)
    {L_set R_set : Finset (Fin n)} [DecidablePred (· ∈ L_set)] [DecidablePred (· ∈ R_set)]
    (hL_mem : ∀ i : Fin n, i ∈ L_set ↔ i.1 < j.1 ∧ w i = extNode w j.castSucc)
    (hR_mem : ∀ i : Fin n, i ∈ R_set ↔ j.1 ≤ i.1 ∧ w i = extNode w j.succ)
    {L R : ℝ} (hL_pos : 0 < L) (hR_pos : 0 < R) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      0 < extNode w j.castSucc - R * h ∧ extNode w j.succ + L * h < 1 ∧
        (fun i ↦ if i ∈ L_set then extNode w j.castSucc - R * h
          else if i ∈ R_set then extNode w j.succ + L * h else w i) ∈ closedSimplex n := by
  let a := extNode w j.castSucc
  let b := extNode w j.succ
  have hab : a ≤ b := mem_closedSimplex_iff_extNode_mono.mp hw (Fin.castSucc_le_succ j)
  have hwiL₀ : w ⟨j.1 - 1, by omega⟩ = a := (extNode_castSucc_of_pos w hj_pos).symm
  have hwiR₀ : w ⟨j.1, hj_lt⟩ = b := (extNode_succ_of_lt w hj_lt).symm
  let γ : ℝ → Fin n → ℝ := fun h i ↦
    if i ∈ L_set then a - R * h else if i ∈ R_set then b + L * h else w i
  have hev_a : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < a - R * h := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos ha0 hR_pos)] with h hh
    linarith [(lt_div_iff₀ hR_pos).mp hh.2]
  have hev_b : ∀ᶠ h in 𝓝[>] (0 : ℝ), b + L * h < 1 := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos (sub_pos.mpr hb1) hL_pos)] with h hh
    linarith [(lt_div_iff₀ hL_pos).mp hh.2]
  have hev_sep : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ i : Fin n,
      (i.1 < j.1 → i ∉ L_set → w i ≤ a - R * h) ∧
        (j.1 ≤ i.1 → i ∉ R_set → b + L * h ≤ w i) := by
    rw [eventually_all]; intro i; refine Eventually.and ?_ ?_
    · by_cases hi : i.1 < j.1 ∧ i ∉ L_set
      · have hwi_le : w i ≤ a := hwiL₀ ▸ (mem_closedSimplex_iff.mp hw).2
          (show i.1 ≤ j.1 - 1 by omega)
        have hwi_lt : w i < a := lt_of_le_of_ne hwi_le
          fun heq ↦ hi.2 ((hL_mem i).mpr ⟨hi.1, heq⟩)
        filter_upwards [Ioo_mem_nhdsGT (div_pos (sub_pos.mpr hwi_lt) hR_pos)] with h hh
        intro _ _; linarith [(lt_div_iff₀ hR_pos).mp hh.2]
      · exact Eventually.of_forall fun _ h1 h2 ↦ False.elim (hi ⟨h1, h2⟩)
    · by_cases hi : j.1 ≤ i.1 ∧ i ∉ R_set
      · have hwi_ge : b ≤ w i := hwiR₀ ▸ (mem_closedSimplex_iff.mp hw).2 hi.1
        have hwi_gt : b < w i := lt_of_le_of_ne hwi_ge
          (Ne.symm fun heq ↦ hi.2 ((hR_mem i).mpr ⟨hi.1, heq⟩))
        filter_upwards [Ioo_mem_nhdsGT (div_pos (sub_pos.mpr hwi_gt) hL_pos)] with h hh
        intro _ _; linarith [(lt_div_iff₀ hL_pos).mp hh.2]
      · exact Eventually.of_forall fun _ h1 h2 ↦ False.elim (hi ⟨h1, h2⟩)
  filter_upwards [self_mem_nhdsWithin, hev_a, hev_b, hev_sep] with h hh hα0 hβ1 hsep
  refine ⟨hα0, hβ1, ?_⟩
  change γ h ∈ closedSimplex n
  have hh_pos : 0 < h := hh
  have ha_lt_one : a < 1 := hab.trans_lt hb1
  have hb_pos : 0 < b := ha0.trans_le hab
  have hRh_pos : 0 < R * h := mul_pos hR_pos hh_pos
  have hLh_pos : 0 < L * h := mul_pos hL_pos hh_pos
  have hleft_val : ∀ k : Fin n, k.1 < j.1 →
      γ h k = if k ∈ L_set then a - R * h else w k := fun k hk ↦ by
    have hkR : k ∉ R_set := fun hR ↦ not_le_of_gt hk ((hR_mem k).mp hR).1
    simp only [γ, hkR, ↓reduceIte]
  have hright_val : ∀ k : Fin n, j.1 ≤ k.1 →
      γ h k = if k ∈ R_set then b + L * h else w k := fun k hk ↦ by
    have hkL : k ∉ L_set := fun hL ↦ not_lt_of_ge hk ((hL_mem k).mp hL).1
    simp only [γ, hkL, ↓reduceIte]
  refine mem_closedSimplex_iff.mpr ⟨fun i ↦ ?_, fun i₁ i₂ hi₁₂ ↦ ?_⟩
  · dsimp only [γ]; split_ifs
    · exact ⟨hα0.le, by linarith⟩
    · exact ⟨by linarith, hβ1.le⟩
    · exact (mem_closedSimplex_iff.mp hw).1 i
  · by_cases hi₂_lt : i₂.1 < j.1
    · have hi₁_lt : i₁.1 < j.1 := lt_of_le_of_lt hi₁₂ hi₂_lt
      rw [hleft_val i₁ hi₁_lt, hleft_val i₂ hi₂_lt]
      by_cases hL1 : i₁ ∈ L_set <;> by_cases hL2 : i₂ ∈ L_set
      · simp only [hL1, hL2, ↓reduceIte, le_rfl]
      · exfalso
        have h1 : a ≤ w i₂ :=
          ((hL_mem i₁).mp hL1).2.symm.trans_le ((mem_closedSimplex_iff.mp hw).2 hi₁₂)
        have h2 : w i₂ ≤ a := hwiL₀ ▸ (mem_closedSimplex_iff.mp hw).2
          (show i₂.1 ≤ j.1 - 1 by omega)
        exact hL2 ((hL_mem i₂).mpr ⟨hi₂_lt, le_antisymm h2 h1⟩)
      · simp only [hL1, hL2, ↓reduceIte]; exact (hsep i₁).1 hi₁_lt hL1
      · simp only [hL1, hL2, ↓reduceIte]; exact (mem_closedSimplex_iff.mp hw).2 hi₁₂
    · have hj_le_i₂ : j.1 ≤ i₂.1 := Nat.le_of_not_lt hi₂_lt
      by_cases hi₁_lt : i₁.1 < j.1
      · rw [hleft_val i₁ hi₁_lt, hright_val i₂ hj_le_i₂]
        have hleft : (if i₁ ∈ L_set then a - R * h else w i₁) ≤ a - R * h := by
          split_ifs with hL1
          · exact le_rfl
          · exact (hsep i₁).1 hi₁_lt hL1
        have hright : b + L * h ≤ (if i₂ ∈ R_set then b + L * h else w i₂) := by
          split_ifs with hR2
          · exact le_rfl
          · exact (hsep i₂).2 hj_le_i₂ hR2
        exact hleft.trans ((by linarith : a - R * h ≤ b + L * h).trans hright)
      · have hj_le_i₁ : j.1 ≤ i₁.1 := Nat.le_of_not_lt hi₁_lt
        rw [hright_val i₁ hj_le_i₁, hright_val i₂ hj_le_i₂]
        by_cases hR1 : i₁ ∈ R_set <;> by_cases hR2 : i₂ ∈ R_set
        · simp only [hR1, hR2, ↓reduceIte, le_rfl]
        · simp only [hR1, hR2, ↓reduceIte]; exact (hsep i₂).2 hj_le_i₂ hR2
        · exfalso
          have h1 : w i₁ ≤ b :=
            ((mem_closedSimplex_iff.mp hw).2 hi₁₂).trans_eq ((hR_mem i₂).mp hR2).2
          have h2 : b ≤ w i₁ := hwiR₀ ▸ (mem_closedSimplex_iff.mp hw).2 hj_le_i₁
          exact hR1 ((hR_mem i₁).mpr ⟨hj_le_i₁, le_antisymm h1 h2⟩)
        · simp only [hR1, hR2, ↓reduceIte]; exact (mem_closedSimplex_iff.mp hw).2 hi₁₂

private lemma minimax_case_interior {n : ℕ} {K J : ℝ → WithBot ℝ} {r w : Fin n → ℝ}
    (hK_sing : IsSingularKernel K) (hK_sc : IsStrictlyConcaveKernel K)
    (hJ : IsFieldFunction n J) (hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1))
    (hr : ∀ i : Fin n, 0 < r i) (hw : w ∈ closedSimplex n)
    (hmin : IsMinOn (maxIntervalMax K J r) (closedSimplex n) w)
    {j : Fin (n + 1)} (hlt_j : intervalMax K J r w j < maxIntervalMax K J r w)
    (ha0 : 0 < extNode w j.castSucc) (hb1 : extNode w j.succ < 1) : False := by
  classical
  let a := extNode w j.castSucc
  let b := extNode w j.succ
  have hab : a ≤ b := mem_closedSimplex_iff_extNode_mono.mp hw (Fin.castSucc_le_succ j)
  have hj_pos : 0 < j.1 := by
    by_contra hj0
    have hjeq : j.castSucc = 0 := Fin.ext (by simp only [Fin.val_castSucc, Fin.val_zero]; omega)
    exact ha0.ne' (by rw [hjeq, extNode_zero])
  have hj_lt : j.1 < n := by
    by_contra hjn
    have hjeq : j.succ = Fin.last (n + 1) :=
      Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
    exact hb1.ne (by rw [hjeq, extNode_last])
  let iL₀ : Fin n := ⟨j.1 - 1, by omega⟩
  let iR₀ : Fin n := ⟨j.1, hj_lt⟩
  have hwiL₀ : w iL₀ = a := (extNode_castSucc_of_pos w hj_pos).symm
  have hwiR₀ : w iR₀ = b := (extNode_succ_of_lt w hj_lt).symm
  let L_set : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.1 < j.1 ∧ w i = a)
  let R_set : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ j.1 ≤ i.1 ∧ w i = b)
  have hL_ne : L_set.Nonempty := ⟨iL₀, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by change j.1 - 1 < j.1; omega, hwiL₀⟩⟩
  have hR_ne : R_set.Nonempty := ⟨iR₀, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, le_rfl, hwiR₀⟩⟩
  have hdisj : Disjoint L_set R_set := Finset.disjoint_filter.mpr fun i _ hL hR ↦ by omega
  let L : ℝ := ∑ i ∈ L_set, r i
  let R : ℝ := ∑ i ∈ R_set, r i
  have hL_pos : 0 < L := Finset.sum_pos (fun i _ ↦ hr i) hL_ne
  have hR_pos : 0 < R := Finset.sum_pos (fun i _ ↦ hr i) hR_ne
  let γ : ℝ → Fin n → ℝ := fun h i ↦
    if i ∈ L_set then a - R * h else if i ∈ R_set then b + L * h else w i
  have hγ_cont : Continuous γ := by
    refine continuous_pi fun i ↦ ?_; dsimp only [γ]; split_ifs <;> fun_prop
  have hγ0 : γ 0 = w := by
    ext i; dsimp only [γ]; split_ifs with hL hR
    · simp [(Finset.mem_filter.mp hL).2]
    · simp [(Finset.mem_filter.mp hR).2]
    · rfl
  have hev_bnd_mem := eventually_minimax_interior_mem hw hj_pos hj_lt ha0 hb1
    (L_set := L_set) (R_set := R_set)
    (fun i ↦ by simp only [L_set, Finset.mem_filter, Finset.mem_univ, true_and]; rfl)
    (fun i ↦ by simp only [R_set, Finset.mem_filter, Finset.mem_univ, true_and]; rfl)
    hL_pos hR_pos
  have hev_int := eventually_intervalMax_lt_nhdsGT hK_sing hJ hr hw hlt_j hγ_cont hγ0
    (hev_bnd_mem.mono fun _ hh ↦ hh.2.2)
  have hev_all : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      0 < h ∧ 0 < a - R * h ∧ b + L * h < 1 ∧ γ h ∈ closedSimplex n ∧
        intervalMax K J r (γ h) j < maxIntervalMax K J r w := by
    filter_upwards [self_mem_nhdsWithin, hev_bnd_mem, hev_int] with h hh hbm hi
    exact ⟨hh, hbm.1, hbm.2.1, hbm.2.2, hi⟩
  obtain ⟨h, hh_pos, hα0, hβ1, hw', hlt_w'⟩ := hev_all.exists
  let α := a - R * h
  let β := b + L * h
  have hαa : α < a := by dsimp [α]; nlinarith
  have hbβ : b < β := by dsimp [β]; nlinarith
  have hnod_w' : nodeInterval (γ h) j = Set.Icc α β := by
    rw [nodeInterval_def, extNode_castSucc_of_pos (γ h) hj_pos, extNode_succ_of_lt (γ h) hj_lt]
    have hiL_mem : iL₀ ∈ L_set := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by change j.1 - 1 < j.1; omega, hwiL₀⟩
    have hiR_mem : iR₀ ∈ R_set := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hwiR₀⟩
    have hiR_notL : iR₀ ∉ L_set := Finset.disjoint_right.mp hdisj hiR_mem
    have h1 : γ h ⟨j.1 - 1, by omega⟩ = α := by change γ h iL₀ = α; simp [γ, hiL_mem, α]
    have h2 : γ h ⟨j.1, hj_lt⟩ = β := by change γ h iR₀ = β; simp [γ, hiR_notL, hiR_mem, β]
    rw [h1, h2]
  let A : Set ℝ := Set.Icc 0 α ∪ Set.Icc β 1
  let B : Set ℝ := Set.Icc 0 a ∪ Set.Icc b 1
  have hA_comp : IsCompact A := isCompact_Icc.union isCompact_Icc
  have hB_comp : IsCompact B := isCompact_Icc.union isCompact_Icc
  have hAne : A.Nonempty := ⟨0, Or.inl ⟨le_rfl, hα0.le⟩⟩
  have hAB : A ⊆ B :=
    Set.union_subset_union (Set.Icc_subset_Icc_right hαa.le) (Set.Icc_subset_Icc_left hbβ.le)
  have hB_sub : B ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.union_subset (Set.Icc_subset_Icc_right (hab.trans hb1.le))
      (Set.Icc_subset_Icc_left (ha0.le.trans hab))
  have hμ : wideningRatio L R α a b β = 1 := by
    rw [wideningRatio_def]
    have h1 : a - α = R * h := by dsimp [α]; ring
    have h2 : β - b = L * h := by dsimp [β]; ring
    rw [h1, h2]
    field_simp [hL_pos.ne', hR_pos.ne', hh_pos.ne']
  have hact_lt : ∀ t ∈ A,
      (∑ i ∈ L_set ∪ R_set, posMulWithBot (r i) (K (t - γ h i))) <
        ∑ i ∈ L_set ∪ R_set, posMulWithBot (r i) (K (t - w i)) := by
    intro t htA
    rw [Finset.sum_union hdisj, Finset.sum_union hdisj]
    have hL_w' : (∑ i ∈ L_set, posMulWithBot (r i) (K (t - γ h i))) =
        posMulWithBot L (K (t - α)) :=
      (Finset.sum_congr rfl fun i hi ↦ by simp only [γ, hi, ↓reduceIte, α]).trans
        (sum_posMulWithBot_of_nonempty hL_ne r (K (t - α)))
    have hR_w' : (∑ i ∈ R_set, posMulWithBot (r i) (K (t - γ h i))) =
        posMulWithBot R (K (t - β)) :=
      (Finset.sum_congr rfl fun i hi ↦ by
        simp only [γ, Finset.disjoint_right.mp hdisj hi, hi, ↓reduceIte, β]).trans
        (sum_posMulWithBot_of_nonempty hR_ne r (K (t - β)))
    have hL_w : (∑ i ∈ L_set, posMulWithBot (r i) (K (t - w i))) =
        posMulWithBot L (K (t - a)) := by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2.2],
        sum_posMulWithBot_of_nonempty hL_ne]
    have hR_w : (∑ i ∈ R_set, posMulWithBot (r i) (K (t - w i))) =
        posMulWithBot R (K (t - b)) := by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2.2],
        sum_posMulWithBot_of_nonempty hR_ne]
    rw [hL_w', hR_w', hL_w, hR_w]
    exact widening_eq_one_lt_of_le hK_sc hα0 hαa hab hbβ hβ1 hR_pos hμ htA
  have h_unch : ∀ i ∈ (L_set ∪ R_set)ᶜ, γ h i = w i := by
    intro i hi
    rw [Finset.mem_compl, Finset.mem_union, not_or] at hi
    simp only [γ, hi.1, hi.2, ↓reduceIte]
  have hsup_A := sSup_sumOfTranslates_lt_maxIntervalMax_of_lt hK_sing.toIsKernelFunction hJ hJ_usc
    hr hw hw' (L_set ∪ R_set) h_unch hA_comp hB_comp hAne hAB hB_sub hact_lt
  have hcover : Set.Icc (0 : ℝ) 1 ⊆ A ∪ nodeInterval (γ h) j := by
    rw [hnod_w']
    intro t ht
    by_cases htα : t ≤ α
    · exact Or.inl (Or.inl ⟨ht.1, htα⟩)
    · by_cases htβ : β ≤ t
      · exact Or.inl (Or.inr ⟨htβ, ht.2⟩)
      · exact Or.inr ⟨le_of_not_ge htα, le_of_not_ge htβ⟩
  have hlt_max := maxIntervalMax_lt_of_sSup_lt_of_intervalMax_lt hK_sing.toIsKernelFunction hJ
    (fun i ↦ (hr i).le) hw' (hAB.trans hB_sub) hcover hsup_A hlt_w'
  exact hlt_max.not_ge (hmin hw')

private lemma minimax_case_left {n : ℕ} {K J : ℝ → WithBot ℝ} {r w : Fin n → ℝ}
    (hn : 0 < n) (hK_sing : IsSingularKernel K) (hK_sm : IsStrictlyMonotoneKernel K)
    (hJ : IsFieldFunction n J) (hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1))
    (hr : ∀ i : Fin n, 0 < r i) (hw : w ∈ closedSimplex n)
    (hmin : IsMinOn (maxIntervalMax K J r) (closedSimplex n) w)
    {j : Fin (n + 1)} (hlt_j : intervalMax K J r w j < maxIntervalMax K J r w)
    (hj0 : extNode w j.castSucc = 0) : False := by
  classical
  have hr0 : ∀ i, 0 ≤ r i := fun i ↦ (hr i).le
  have hw_mono := mem_closedSimplex_iff_extNode_mono.mp hw
  have hsub0 : nodeInterval w 0 ⊆ nodeInterval w j := by
    rw [nodeInterval_def, nodeInterval_def]
    exact Set.Icc_subset_Icc (by rw [Fin.castSucc_zero, extNode_zero, hj0])
      (hw_mono (Fin.succ_le_succ_iff.mpr (Fin.zero_le j)))
  have hlt_0 : intervalMax K J r w 0 < maxIntervalMax K J r w :=
    (intervalMax_le fun t ht ↦ le_intervalMax hK_sing.toIsKernelFunction hJ hr0 hw (hsub0 ht)
      ).trans_lt hlt_j
  let i₀ : Fin n := ⟨0, hn⟩
  let a := w i₀
  have ha_bnd := (mem_closedSimplex_iff.mp hw).1 i₀
  have ha1 : a < 1 := by
    refine lt_of_le_of_ne ha_bnd.2 fun ha_eq ↦ hlt_0.ne ?_
    have hw0_eq : w ⟨0, hn⟩ = 1 := ha_eq
    rw [intervalMax_def, nodeInterval_zero_of_pos hn, hw0_eq,
      maxIntervalMax_eq_sSup_Icc hK_sing.toIsKernelFunction hJ hr0 hw]
  let S_act : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ w i = a)
  have hS_ne : S_act.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let γ : ℝ → Fin n → ℝ := fun h i ↦ if i ∈ S_act then a + h else w i
  have hγ_cont : Continuous γ := by
    refine continuous_pi fun i ↦ ?_
    dsimp only [γ]; split_ifs <;> fun_prop
  have hγ0 : γ 0 = w := by
    ext i; dsimp only [γ]; split_ifs with hi
    · simp [(Finset.mem_filter.mp hi).2]
    · rfl
  have hev_sep : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ i : Fin n, i ∉ S_act → a + h ≤ w i := by
    rw [eventually_all]
    intro i
    by_cases hi : i ∉ S_act
    · have hle : a ≤ w i := (mem_closedSimplex_iff.mp hw).2 (Nat.zero_le i.1)
      have hne : a ≠ w i := fun heq ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩)
      have hlt_wi : a < w i := lt_of_le_of_ne hle hne
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hlt_wi)] with h hh _
      linarith [hh.2]
    · exact Eventually.of_forall fun _ hnot ↦ False.elim (hi hnot)
  have hev_mem : ∀ᶠ h in 𝓝[>] (0 : ℝ), γ h ∈ closedSimplex n := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ha1), hev_sep] with h hh hsep
    refine mem_closedSimplex_iff.mpr ⟨fun i ↦ ?_, fun i₁ i₂ hi₁₂ ↦ ?_⟩
    · dsimp only [γ]; split_ifs
      · exact ⟨by linarith [ha_bnd.1, hh.1], by linarith [hh.2]⟩
      · exact (mem_closedSimplex_iff.mp hw).1 i
    · dsimp only [γ]; split_ifs with h1 h2 h2'
      · exact le_rfl
      · exact hsep i₂ h2
      · exfalso
        have hw1 : a ≤ w i₁ := (mem_closedSimplex_iff.mp hw).2 (Nat.zero_le i₁.1)
        have hw2 : w i₁ ≤ a := (Finset.mem_filter.mp h2').2 ▸
          (mem_closedSimplex_iff.mp hw).2 hi₁₂
        exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm hw2 hw1⟩)
      · exact (mem_closedSimplex_iff.mp hw).2 hi₁₂
  have hev_int := eventually_intervalMax_lt_nhdsGT hK_sing hJ hr hw hlt_0 hγ_cont hγ0 hev_mem
  have hev_all : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      h ∈ Set.Ioo (0 : ℝ) (1 - a) ∧ γ h ∈ closedSimplex n ∧
        intervalMax K J r (γ h) 0 < maxIntervalMax K J r w := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ha1), hev_mem, hev_int] with h h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨h, hh_Ioo, hw', hlt_w'⟩ := hev_all.exists
  have hh_pos : 0 < h := hh_Ioo.1
  have hah1 : a + h < 1 := by linarith [hh_Ioo.2]
  let A : Set ℝ := Set.Icc (a + h) 1
  let B : Set ℝ := Set.Icc a 1
  have hAne : A.Nonempty := ⟨1, hah1.le, le_rfl⟩
  have hAB : A ⊆ B := Set.Icc_subset_Icc_left (by linarith)
  have hB_sub : B ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_left ha_bnd.1
  have hact_lt : ∀ t ∈ A, (∑ i ∈ S_act, posMulWithBot (r i) (K (t - γ h i))) <
      ∑ i ∈ S_act, posMulWithBot (r i) (K (t - w i)) := by
    intro t htA
    have hL : (∑ i ∈ S_act, posMulWithBot (r i) (K (t - γ h i))) =
        posMulWithBot (∑ i ∈ S_act, r i) (K (t - (a + h))) :=
      (Finset.sum_congr rfl fun i hi ↦ by simp only [γ, hi, ↓reduceIte]).trans
        (sum_posMulWithBot_of_nonempty hS_ne r (K (t - (a + h))))
    have hR : (∑ i ∈ S_act, posMulWithBot (r i) (K (t - w i))) =
        posMulWithBot (∑ i ∈ S_act, r i) (K (t - a)) := by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2],
        sum_posMulWithBot_of_nonempty hS_ne]
    rw [hL, hR]
    refine posMulWithBot_strictMono (Finset.sum_pos (fun i _ ↦ hr i) hS_ne) ?_
    exact hK_sm.strictMonoOn_Icc_pos ⟨by linarith [htA.1], by linarith [htA.2, ha_bnd.1]⟩
      ⟨by linarith [htA.1], by linarith [htA.2, ha_bnd.1]⟩ (by linarith)
  have h_unch : ∀ i ∈ S_actᶜ, γ h i = w i := fun i hi ↦ by
    simp only [γ, Finset.mem_compl.mp hi, ↓reduceIte]
  have hsup_A := sSup_sumOfTranslates_lt_maxIntervalMax_of_lt hK_sing.toIsKernelFunction hJ hJ_usc
    hr hw hw' S_act h_unch isCompact_Icc isCompact_Icc hAne hAB hB_sub hact_lt
  have hnod_w' : nodeInterval (γ h) 0 = Set.Icc 0 (a + h) := by
    rw [nodeInterval_zero_of_pos hn]
    have hi₀_mem : i₀ ∈ S_act := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    change Set.Icc 0 (γ h i₀) = Set.Icc 0 (a + h)
    simp only [γ, hi₀_mem, ↓reduceIte]
  have hcover : Set.Icc (0 : ℝ) 1 ⊆ A ∪ nodeInterval (γ h) 0 := by
    rw [hnod_w']
    intro t ht
    by_cases ht_le : t ≤ a + h
    · exact Or.inr ⟨ht.1, ht_le⟩
    · exact Or.inl ⟨le_of_not_ge ht_le, ht.2⟩
  have hlt_max := maxIntervalMax_lt_of_sSup_lt_of_intervalMax_lt hK_sing.toIsKernelFunction hJ hr0
    hw' (hAB.trans hB_sub) hcover hsup_A hlt_w'
  exact hlt_max.not_ge (hmin hw')

private lemma minimax_case_right {n : ℕ} {K J : ℝ → WithBot ℝ} {r w : Fin n → ℝ}
    (hn : 0 < n) (hK_sing : IsSingularKernel K) (hK_sm : IsStrictlyMonotoneKernel K)
    (hJ : IsFieldFunction n J) (hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1))
    (hr : ∀ i : Fin n, 0 < r i) (hw : w ∈ closedSimplex n)
    (hmin : IsMinOn (maxIntervalMax K J r) (closedSimplex n) w)
    {j : Fin (n + 1)} (hlt_j : intervalMax K J r w j < maxIntervalMax K J r w)
    (hj1 : extNode w j.succ = 1) : False := by
  classical
  have hr0 : ∀ i, 0 ≤ r i := fun i ↦ (hr i).le
  have hw_mono := mem_closedSimplex_iff_extNode_mono.mp hw
  have hsub_last : nodeInterval w (Fin.last n) ⊆ nodeInterval w j := by
    rw [nodeInterval_def, nodeInterval_def]
    exact Set.Icc_subset_Icc (hw_mono (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j)))
      (by rw [Fin.succ_last, extNode_last, hj1])
  have hlt_last : intervalMax K J r w (Fin.last n) < maxIntervalMax K J r w :=
    (intervalMax_le fun t ht ↦ le_intervalMax hK_sing.toIsKernelFunction hJ hr0 hw (hsub_last ht)
      ).trans_lt hlt_j
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let b := w i_last
  have hb_bnd := (mem_closedSimplex_iff.mp hw).1 i_last
  have hb0 : 0 < b := by
    refine lt_of_le_of_ne hb_bnd.1 fun hb_eq ↦ hlt_last.ne ?_
    have hwl_eq : w ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0 := hb_eq.symm
    rw [intervalMax_def, nodeInterval_last_of_pos hn, hwl_eq,
      maxIntervalMax_eq_sSup_Icc hK_sing.toIsKernelFunction hJ hr0 hw]
  let S_act : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ w i = b)
  have hS_ne : S_act.Nonempty := ⟨i_last, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let γ : ℝ → Fin n → ℝ := fun h i ↦ if i ∈ S_act then b - h else w i
  have hγ_cont : Continuous γ := by
    refine continuous_pi fun i ↦ ?_
    dsimp only [γ]; split_ifs <;> fun_prop
  have hγ0 : γ 0 = w := by
    ext i; dsimp only [γ]; split_ifs with hi
    · simp [(Finset.mem_filter.mp hi).2]
    · rfl
  have hev_sep : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ i : Fin n, i ∉ S_act → w i ≤ b - h := by
    rw [eventually_all]
    intro i
    by_cases hi : i ∉ S_act
    · have hle : w i ≤ b := (mem_closedSimplex_iff.mp hw).2 (show i.1 ≤ n - 1 by omega)
      have hne : w i ≠ b := fun heq ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
      have hlt_wi : w i < b := lt_of_le_of_ne hle hne
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hlt_wi)] with h hh _
      linarith [hh.2]
    · exact Eventually.of_forall fun _ hnot ↦ False.elim (hi hnot)
  have hev_mem : ∀ᶠ h in 𝓝[>] (0 : ℝ), γ h ∈ closedSimplex n := by
    filter_upwards [Ioo_mem_nhdsGT hb0, hev_sep] with h hh hsep
    refine mem_closedSimplex_iff.mpr ⟨fun i ↦ ?_, fun i₁ i₂ hi₁₂ ↦ ?_⟩
    · dsimp only [γ]; split_ifs
      · exact ⟨by linarith [hh.2], by linarith [hb_bnd.2, hh.1]⟩
      · exact (mem_closedSimplex_iff.mp hw).1 i
    · dsimp only [γ]; split_ifs with h1 h2 h2'
      · exact le_rfl
      · exfalso
        have hw1 : b ≤ w i₂ := (Finset.mem_filter.mp h1).2 ▸
          (mem_closedSimplex_iff.mp hw).2 hi₁₂
        have hw2 : w i₂ ≤ b := (mem_closedSimplex_iff.mp hw).2 (show i₂.1 ≤ n - 1 by omega)
        exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm hw2 hw1⟩)
      · exact hsep i₁ h1
      · exact (mem_closedSimplex_iff.mp hw).2 hi₁₂
  have hev_int := eventually_intervalMax_lt_nhdsGT hK_sing hJ hr hw hlt_last hγ_cont hγ0 hev_mem
  have hev_all : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      h ∈ Set.Ioo (0 : ℝ) b ∧ γ h ∈ closedSimplex n ∧
        intervalMax K J r (γ h) (Fin.last n) < maxIntervalMax K J r w := by
    filter_upwards [Ioo_mem_nhdsGT hb0, hev_mem, hev_int] with h h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨h, hh_Ioo, hw', hlt_w'⟩ := hev_all.exists
  have hh_pos : 0 < h := hh_Ioo.1
  have hbh0 : 0 < b - h := by linarith [hh_Ioo.2]
  let A : Set ℝ := Set.Icc 0 (b - h)
  let B : Set ℝ := Set.Icc 0 b
  have hAne : A.Nonempty := ⟨0, le_rfl, hbh0.le⟩
  have hAB : A ⊆ B := Set.Icc_subset_Icc_right (by linarith)
  have hB_sub : B ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_right hb_bnd.2
  have hact_lt : ∀ t ∈ A, (∑ i ∈ S_act, posMulWithBot (r i) (K (t - γ h i))) <
      ∑ i ∈ S_act, posMulWithBot (r i) (K (t - w i)) := by
    intro t htA
    have hL : (∑ i ∈ S_act, posMulWithBot (r i) (K (t - γ h i))) =
        posMulWithBot (∑ i ∈ S_act, r i) (K (t - (b - h))) :=
      (Finset.sum_congr rfl fun i hi ↦ by simp only [γ, hi, ↓reduceIte]).trans
        (sum_posMulWithBot_of_nonempty hS_ne r (K (t - (b - h))))
    have hR : (∑ i ∈ S_act, posMulWithBot (r i) (K (t - w i))) =
        posMulWithBot (∑ i ∈ S_act, r i) (K (t - b)) := by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2],
        sum_posMulWithBot_of_nonempty hS_ne]
    rw [hL, hR]
    refine posMulWithBot_strictMono (Finset.sum_pos (fun i _ ↦ hr i) hS_ne) ?_
    exact hK_sm.strictAntiOn_Icc_neg ⟨by linarith [htA.1, hb_bnd.2], by linarith [htA.2]⟩
      ⟨by linarith [htA.1, hb_bnd.2], by linarith [htA.2]⟩ (by linarith)
  have h_unch : ∀ i ∈ S_actᶜ, γ h i = w i := fun i hi ↦ by
    simp only [γ, Finset.mem_compl.mp hi, ↓reduceIte]
  have hsup_A := sSup_sumOfTranslates_lt_maxIntervalMax_of_lt hK_sing.toIsKernelFunction hJ hJ_usc
    hr hw hw' S_act h_unch isCompact_Icc isCompact_Icc hAne hAB hB_sub hact_lt
  have hnod_w' : nodeInterval (γ h) (Fin.last n) = Set.Icc (b - h) 1 := by
    rw [nodeInterval_last_of_pos hn]
    have hil_mem : i_last ∈ S_act := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    change Set.Icc (γ h i_last) 1 = Set.Icc (b - h) 1
    simp only [γ, hil_mem, ↓reduceIte]
  have hcover : Set.Icc (0 : ℝ) 1 ⊆ A ∪ nodeInterval (γ h) (Fin.last n) := by
    rw [hnod_w']
    intro t ht
    by_cases ht_le : t ≤ b - h
    · exact Or.inl ⟨ht.1, ht_le⟩
    · exact Or.inr ⟨le_of_not_ge ht_le, ht.2⟩
  have hlt_max := maxIntervalMax_lt_of_sSup_lt_of_intervalMax_lt hK_sing.toIsKernelFunction hJ hr0
    hw' (hAB.trans hB_sub) hcover hsup_A hlt_w'
  exact hlt_max.not_ge (hmin hw')

/-- For a singular kernel $K$, $n$-field $J$, and positive weights $r_j > 0$, there exists a
minimax node system $\mathbf{w} \in \overline{S}_n$ minimizing $\overline{m}$ on $\overline{S}_n$
and attaining $M(\overline{S}_n)$. -/
theorem exists_minimax_closedSimplex {n : ℕ} {K J : ℝ → WithBot ℝ} {r : Fin n → ℝ}
    (hK_sing : IsSingularKernel K) (hJ : IsFieldFunction n J) (hr : ∀ j : Fin n, 0 < r j) :
    ∃ w ∈ closedSimplex n, IsMinOn (maxIntervalMax K J r) (closedSimplex n) w ∧
      maxIntervalMax K J r w = minimaxVal K J r (closedSimplex n) :=
  exists_isMinOn_maxIntervalMax_closedSimplex hK_sing hJ hr

/-- Under a singular, strictly concave, strictly monotone kernel $K$, an upper semicontinuous
$n$-field $J$, and positive weights $r_j > 0$, every minimum point $\mathbf{w} \in \overline{S}_n$
of $\overline{m}$ is an equioscillation point and belongs to the regularity set $Y$. -/
theorem isEquioscillationPoint_of_isMinOn_maxIntervalMax {n : ℕ} {K J : ℝ → WithBot ℝ}
    {r w : Fin n → ℝ} (hK_sing : IsSingularKernel K) (hK_sc : IsStrictlyConcaveKernel K)
    (hK_sm : IsStrictlyMonotoneKernel K) (hJ : IsFieldFunction n J)
    (hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1)) (hr : ∀ j : Fin n, 0 < r j)
    (hw : w ∈ closedSimplex n)
    (hmin : IsMinOn (maxIntervalMax K J r) (closedSimplex n) w) :
    IsEquioscillationPoint K J r w ∧ w ∈ regularitySet K J r := by
  have heq : IsEquioscillationPoint K J r w := by
    rw [isEquioscillationPoint_iff_eq_maxIntervalMax]
    intro j
    by_contra hne_j
    have hlt_j : intervalMax K J r w j < maxIntervalMax K J r w :=
      lt_of_le_of_ne (intervalMax_le_maxIntervalMax K J r w j) hne_j
    have hn : 0 < n := by
      by_contra hn0
      have hn_eq : n = 0 := Nat.eq_zero_of_not_pos hn0
      subst hn_eq
      have hle : maxIntervalMax K J r w ≤ intervalMax K J r w j := by
        rw [maxIntervalMax_def]
        refine Finset.sup'_le _ _ fun i _ ↦ ?_
        have hij : i = j := Fin.ext (by omega)
        rw [hij]
      exact hlt_j.not_ge hle
    have hw_mono := mem_closedSimplex_iff_extNode_mono.mp hw
    have ha_nonneg : 0 ≤ extNode w j.castSucc := by
      simpa using hw_mono (Fin.zero_le j.castSucc)
    have hb_le_one : extNode w j.succ ≤ 1 := by
      simpa using hw_mono (Fin.le_last j.succ)
    rcases eq_or_lt_of_le ha_nonneg with ha0 | ha_pos
    · exact minimax_case_left hn hK_sing hK_sm hJ hJ_usc hr hw hmin hlt_j ha0.symm
    · rcases eq_or_lt_of_le hb_le_one with hb1 | hb_lt
      · exact minimax_case_right hn hK_sing hK_sm hJ hJ_usc hr hw hmin hlt_j hb1
      · exact minimax_case_interior hK_sing hK_sc hJ hJ_usc hr hw hmin hlt_j ha_pos hb_lt
  exact ⟨heq, mem_regularitySet_of_isEquioscillationPoint hK_sing hJ (fun i ↦ (hr i).le) hw heq⟩

/-- Under a singular, strictly concave, strictly monotone kernel $K$, an upper semicontinuous
$n$-field $J$, and positive weights $r_j > 0$, every node system $\mathbf{w} \in \overline{S}_n$
satisfying $\overline{m}(\mathbf{w}) = M(\overline{S}_n)$ is an equioscillation point and belongs
to the regularity set $Y$. -/
theorem isEquioscillationPoint_of_maxIntervalMax_eq_minimaxVal {n : ℕ} {K J : ℝ → WithBot ℝ}
    {r w : Fin n → ℝ} (hK_sing : IsSingularKernel K) (hK_sc : IsStrictlyConcaveKernel K)
    (hK_sm : IsStrictlyMonotoneKernel K) (hJ : IsFieldFunction n J)
    (hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1)) (hr : ∀ j : Fin n, 0 < r j)
    (hw : w ∈ closedSimplex n)
    (hmin : maxIntervalMax K J r w = minimaxVal K J r (closedSimplex n)) :
    IsEquioscillationPoint K J r w ∧ w ∈ regularitySet K J r :=
  isEquioscillationPoint_of_isMinOn_maxIntervalMax hK_sing hK_sc hK_sm hJ hJ_usc hr hw
    ((isMinOn_maxIntervalMax_closedSimplex_iff hw).mpr hmin)

/-- Minimax equioscillation: for any singular, strictly concave, strictly monotone kernel $K$,
upper semicontinuous $n$-field $J$, and positive weights $r_j > 0$, $\overline{m}$ attains its
minimum $M(\overline{S}_n)$ on $\overline{S}_n$, and every minimax point
$\mathbf{w} \in \overline{S}_n$ is an equioscillation point lying in $Y \subseteq S_n$. -/
theorem minimax_equioscillation {n : ℕ} {K J : ℝ → WithBot ℝ} {r : Fin n → ℝ}
    (hK_sing : IsSingularKernel K) (hK_sc : IsStrictlyConcaveKernel K)
    (hK_sm : IsStrictlyMonotoneKernel K) (hJ : IsFieldFunction n J)
    (hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1)) (hr : ∀ j : Fin n, 0 < r j) :
    (∃ w ∈ closedSimplex n, IsMinOn (maxIntervalMax K J r) (closedSimplex n) w ∧
      maxIntervalMax K J r w = minimaxVal K J r (closedSimplex n)) ∧
    ∀ w ∈ closedSimplex n, IsMinOn (maxIntervalMax K J r) (closedSimplex n) w →
      IsEquioscillationPoint K J r w ∧ w ∈ regularitySet K J r ∧ w ∈ openSimplex n :=
  ⟨exists_minimax_closedSimplex hK_sing hJ hr, fun w hw hmin ↦
    let ⟨heq, hreg⟩ :=
      isEquioscillationPoint_of_isMinOn_maxIntervalMax (w := w) hK_sing hK_sc hK_sm hJ hJ_usc hr
        hw hmin
    ⟨heq, hreg, (mem_regularitySet_iff.mp hreg).1⟩⟩

/-- Under a singular, strictly concave, strictly monotone kernel $K$, upper semicontinuous
$n$-field $J$, and positive weights $r_j > 0$, the minimax values over $Y$, $S_n$, and
$\overline{S}_n$ all coincide: $M(Y) = M(S_n) = M(\overline{S}_n)$. -/
theorem minimaxVal_regularitySet_eq_openSimplex_of_strict {n : ℕ} {K J : ℝ → WithBot ℝ}
    {r : Fin n → ℝ} (hK_sing : IsSingularKernel K) (hK_sc : IsStrictlyConcaveKernel K)
    (hK_sm : IsStrictlyMonotoneKernel K) (hJ : IsFieldFunction n J)
    (hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1)) (hr : ∀ j : Fin n, 0 < r j) :
    minimaxVal K J r (regularitySet K J r) = minimaxVal K J r (openSimplex n) ∧
      minimaxVal K J r (openSimplex n) = minimaxVal K J r (closedSimplex n) := by
  obtain ⟨w, hw, hmin, hw_eq⟩ := exists_minimax_closedSimplex hK_sing hJ hr
  have hreg :=
    (isEquioscillationPoint_of_isMinOn_maxIntervalMax hK_sing hK_sc hK_sm hJ hJ_usc hr hw hmin).2
  exact ⟨minimaxVal_regularitySet_eq_openSimplex hK_sing hJ hr ⟨w, hreg, hw_eq⟩,
    minimaxVal_openSimplex_eq_closedSimplex hK_sing hJ hr⟩

/-! ### 4. Maximin Existence and Equioscillation -/

private lemma eventually_maximin_interior_mem {n : ℕ} {r y : Fin n → ℝ}
    (hr : ∀ k : Fin n, 0 < r k) (hy_open : y ∈ openSimplex n) {j : Fin (n + 1)}
    (hj_pos : 0 < j.1) (hj_lt : j.1 < n) :
    let kL : Fin n := ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj_lt⟩
    let kR : Fin n := ⟨j.1, hj_lt⟩
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      y kL + h / r kL < y kR - h / r kR ∧
        (fun k ↦ if k = kL then y kL + h / r kL
          else if k = kR then y kR - h / r kR else y k) ∈ openSimplex n := by
  intro kL kR
  obtain ⟨hy_bnd, hy_strict⟩ := mem_openSimplex_iff.mp hy_open
  have hkLR : kL < kR := by change j.1 - 1 < j.1; omega
  let α := y kL
  let β := y kR
  have hα0 : 0 < α := (hy_bnd kL).1
  have hαβ : α < β := hy_strict hkLR
  have hβ1 : β < 1 := (hy_bnd kR).2
  let γ : ℝ → Fin n → ℝ := fun h k ↦
    if k = kL then α + h / r kL else if k = kR then β - h / r kR else y k
  let c_inv : ℝ := (r kL)⁻¹ + (r kR)⁻¹
  have hc_pos : 0 < c_inv := add_pos (inv_pos.mpr (hr kL)) (inv_pos.mpr (hr kR))
  have hev_ab : ∀ᶠ h in 𝓝[>] (0 : ℝ), α + h / r kL < β - h / r kR := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos (sub_pos.mpr hαβ) hc_pos)] with h hh
    have hmul : h * c_inv < β - α := (lt_div_iff₀ hc_pos).mp hh.2
    have hlin : h / r kL + h / r kR = h * c_inv := by
      dsimp [c_inv]; rw [mul_add, div_eq_mul_inv, div_eq_mul_inv]
    linarith
  filter_upwards [self_mem_nhdsWithin, hev_ab] with h hh hab_lt
  refine ⟨hab_lt, ?_⟩
  change γ h ∈ openSimplex n
  have hh_pos : 0 < h := hh
  have hdL : 0 < h / r kL := div_pos hh_pos (hr kL)
  have hdR : 0 < h / r kR := div_pos hh_pos (hr kR)
  refine mem_openSimplex_iff.mpr ⟨fun k ↦ ?_, fun k₁ k₂ hk₁₂ ↦ ?_⟩
  · dsimp only [γ]; split_ifs
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · exact hy_bnd k
  · dsimp only [γ]
    have hkL_ne_kR : kL ≠ kR := hkLR.ne
    split_ifs with h1L h2L h2R h1R h2L' h2R' h2L'' h2R''
    · exfalso; rw [h1L, h2L] at hk₁₂; exact lt_irrefl _ hk₁₂
    · exact hab_lt
    · subst h1L
      have hkR_le : kR ≤ k₂ := by change j.1 ≤ k₂.1; change j.1 - 1 < k₂.1 at hk₁₂; omega
      linarith [hy_strict (lt_of_le_of_ne hkR_le (Ne.symm h2R))]
    · exfalso; rw [h1R, h2L'] at hk₁₂; exact not_lt_of_gt hkLR hk₁₂
    · exfalso; rw [h1R, h2R'] at hk₁₂; exact lt_irrefl _ hk₁₂
    · subst h1R; linarith [hy_strict hk₁₂]
    · subst h2L''; linarith [hy_strict hk₁₂]
    · subst h2R''
      have hk₁_le : k₁ ≤ kL := by change k₁.1 ≤ j.1 - 1; change k₁.1 < j.1 at hk₁₂; omega
      linarith [hy_strict (lt_of_le_of_ne hk₁_le h1L)]
    · exact hy_strict hk₁₂

private lemma maximin_case_interior {n : ℕ} {K J : ℝ → WithBot ℝ} {r y : Fin n → ℝ}
    (hK_sing : IsSingularKernel K) (hK_sc : IsStrictlyConcaveKernel K)
    (hJ : IsFieldFunction n J) (hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1))
    (hr : ∀ k : Fin n, 0 < r k) (hy_reg : y ∈ regularitySet K J r)
    (hmax : IsMaxOn (minIntervalMax K J r) (closedSimplex n) y)
    {j : Fin (n + 1)} (hgt_j : minIntervalMax K J r y < intervalMax K J r y j)
    (hj_pos : 0 < j.1) (hj_lt : j.1 < n) : False := by
  classical
  obtain ⟨hy_open, hy_ne_bot⟩ := mem_regularitySet_iff.mp hy_reg
  have hy_cl := openSimplex_subset_closedSimplex n hy_open
  obtain ⟨hy_bnd, _⟩ := mem_openSimplex_iff.mp hy_open
  let kL : Fin n := ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj_lt⟩
  let kR : Fin n := ⟨j.1, hj_lt⟩
  have hkLR : kL < kR := by change j.1 - 1 < j.1; omega
  let α := y kL
  let β := y kR
  have hα0 : 0 < α := (hy_bnd kL).1
  have hβ1 : β < 1 := (hy_bnd kR).2
  let γ : ℝ → Fin n → ℝ := fun h k ↦
    if k = kL then α + h / r kL else if k = kR then β - h / r kR else y k
  have hγ_cont : Continuous γ := by
    refine continuous_pi fun k ↦ ?_; dsimp only [γ]; split_ifs <;> fun_prop
  have hγ0 : γ 0 = y := by
    ext k; dsimp only [γ]; split_ifs with h1 h2
    · subst h1; simp [α]
    · subst h2; simp [β]
    · rfl
  have hev_bm := eventually_maximin_interior_mem hr hy_open hj_pos hj_lt
  have hev_cl : ∀ᶠ h in 𝓝[>] (0 : ℝ), γ h ∈ closedSimplex n :=
    hev_bm.mono fun _ hh ↦ openSimplex_subset_closedSimplex n hh.2
  have hev_int := eventually_lt_intervalMax_nhdsGT hK_sing hJ hr hy_cl hgt_j hγ_cont hγ0 hev_cl
  have hev_all : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      0 < h ∧ α + h / r kL < β - h / r kR ∧ γ h ∈ openSimplex n ∧
        minIntervalMax K J r y < intervalMax K J r (γ h) j := by
    filter_upwards [self_mem_nhdsWithin, hev_bm, hev_int] with h hh hbm hi
    exact ⟨hh, hbm.1, hbm.2, hi⟩
  obtain ⟨h, hh_pos, hab_lt, hy'_open, hgt_j'⟩ := hev_all.exists
  have hy'_cl := openSimplex_subset_closedSimplex n hy'_open
  let a := α + h / r kL
  let b := β - h / r kR
  have hαa : α < a := by dsimp [a]; exact lt_add_of_pos_right α (div_pos hh_pos (hr kL))
  have hbβ : b < β := by dsimp [b]; exact sub_lt_self β (div_pos hh_pos (hr kR))
  have hμ : wideningRatio (r kL) (r kR) α a b β = 1 := by
    rw [wideningRatio_def]
    have h1 : a - α = h / r kL := by dsimp [a]; ring
    have h2 : β - b = h / r kR := by dsimp [b]; ring
    rw [h1, h2, mul_div_cancel₀ _ (hr kL).ne', mul_div_cancel₀ _ (hr kR).ne',
      div_self hh_pos.ne']
  let S_act : Finset (Fin n) := {kL, kR}
  have h_unch : ∀ k ∈ S_actᶜ, γ h k = y k := by
    intro k hk
    rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp only [γ, hk.1, hk.2, ↓reduceIte]
  have hy_mono := mem_closedSimplex_iff_extNode_mono.mp hy_cl
  have hall_gt : ∀ i : Fin (n + 1), minIntervalMax K J r y < intervalMax K J r (γ h) i := by
    intro i
    rcases eq_or_ne i j with rfl | hij
    · exact hgt_j'
    · refine (minIntervalMax_le_intervalMax K J r y i).trans_lt ?_
      have hsub_A : nodeInterval y i ⊆ Set.Icc 0 α ∪ Set.Icc β 1 := by
        rcases lt_or_gt_of_ne hij with hilt | higt
        · intro t ht
          refine Or.inl ⟨(nodeInterval_subset_Icc hy_cl i ht).1, ?_⟩
          have his : i.succ ≤ j.castSucc := by change i.1 + 1 ≤ j.1; exact hilt
          have hj_eq : extNode y j.castSucc = α := extNode_castSucc_of_pos y hj_pos
          exact (mem_nodeInterval_iff.mp ht).2.trans ((hy_mono his).trans_eq hj_eq)
        · intro t ht
          refine Or.inr ⟨?_, (nodeInterval_subset_Icc hy_cl i ht).2⟩
          have hjs : j.succ ≤ i.castSucc := by change j.1 + 1 ≤ i.1; exact higt
          have hj_eq : extNode y j.succ = β := extNode_succ_of_lt y hj_lt
          exact (hj_eq.symm.trans_le (hy_mono hjs)).trans (mem_nodeInterval_iff.mp ht).1
      have hsub_int : nodeInterval y i ⊆ nodeInterval (γ h) i := by
        rw [nodeInterval_def, nodeInterval_def]
        rcases lt_or_gt_of_ne hij with hilt | higt
        · have hi_lt_n : i.1 < n := lt_trans hilt hj_lt
          refine Set.Icc_subset_Icc ?_ ?_
          · rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
            · have hieq : i.castSucc = 0 := Fin.ext hi0
              rw [hieq, extNode_zero, extNode_zero]
            · rw [extNode_castSucc_of_pos (γ h) hipos, extNode_castSucc_of_pos y hipos]
              have hneL : (⟨i.1 - 1, by omega⟩ : Fin n) ≠ kL :=
                fun heq ↦ by have hv := congr_arg Fin.val heq; dsimp [kL] at hv; omega
              have hneR : (⟨i.1 - 1, by omega⟩ : Fin n) ≠ kR :=
                fun heq ↦ by have hv := congr_arg Fin.val heq; dsimp [kR] at hv; omega
              simp only [γ, hneL, hneR, ↓reduceIte, le_rfl]
          · rw [extNode_succ_of_lt (γ h) hi_lt_n, extNode_succ_of_lt y hi_lt_n]
            have hneR : (⟨i.1, hi_lt_n⟩ : Fin n) ≠ kR :=
              fun heq ↦ by
                have hv := congr_arg Fin.val heq; dsimp [kR] at hv
                change i.1 < j.1 at hilt; omega
            by_cases heqL : (⟨i.1, hi_lt_n⟩ : Fin n) = kL
            · simp only [γ, heqL, ↓reduceIte]; exact hαa.le
            · simp only [γ, heqL, hneR, ↓reduceIte, le_rfl]
        · have hipos : 0 < i.1 := lt_trans hj_pos higt
          refine Set.Icc_subset_Icc ?_ ?_
          · rw [extNode_castSucc_of_pos (γ h) hipos, extNode_castSucc_of_pos y hipos]
            have hneL : (⟨i.1 - 1, by omega⟩ : Fin n) ≠ kL :=
              fun heq ↦ by have hv := congr_arg Fin.val heq; dsimp [kL] at hv; omega
            by_cases heqR : (⟨i.1 - 1, by omega⟩ : Fin n) = kR
            · simp only [γ, heqR, hkLR.ne', ↓reduceIte]; exact hbβ.le
            · simp only [γ, hneL, heqR, ↓reduceIte, le_rfl]
          · by_cases hilast : i.1 = n
            · have hieq : i.succ = Fin.last (n + 1) :=
                Fin.ext (by simp only [Fin.val_succ, Fin.val_last, hilast])
              rw [hieq, extNode_last, extNode_last]
            · have hi_lt_n : i.1 < n := lt_of_le_of_ne (Nat.le_of_lt_succ i.2) hilast
              rw [extNode_succ_of_lt (γ h) hi_lt_n, extNode_succ_of_lt y hi_lt_n]
              have hneL : (⟨i.1, hi_lt_n⟩ : Fin n) ≠ kL :=
                fun heq ↦ by have hv := congr_arg Fin.val heq; dsimp [kL] at hv; omega
              have hneR : (⟨i.1, hi_lt_n⟩ : Fin n) ≠ kR :=
                fun heq ↦ by have hv := congr_arg Fin.val heq; dsimp [kR] at hv; omega
              simp only [γ, hneL, hneR, ↓reduceIte, le_rfl]
      refine intervalMax_lt_intervalMax_of_lt hK_sing.toIsKernelFunction hJ hJ_usc hr hy_cl hy'_cl
        S_act h_unch (hy_ne_bot i) hsub_int fun t ht ↦ ?_
      rw [Finset.sum_pair hkLR.ne, Finset.sum_pair hkLR.ne]
      have hγL : γ h kL = a := by simp only [γ, ↓reduceIte]; rfl
      have hγR : γ h kR = b := by simp only [γ, hkLR.ne', ↓reduceIte]; rfl
      rw [hγL, hγR]
      exact widening_eq_one_lt hK_sc hα0 hαa hab_lt hbβ hβ1 (hr kR) hμ (hsub_A ht)
  have hmin_lt : minIntervalMax K J r y < minIntervalMax K J r (γ h) := by
    rw [minIntervalMax_def K J r (γ h), Finset.lt_inf'_iff]
    exact fun i _ ↦ hall_gt i
  exact hmin_lt.not_ge (hmax hy'_cl)

private lemma maximin_case_left {n : ℕ} {K J : ℝ → WithBot ℝ} {r y : Fin n → ℝ}
    (hn : 0 < n) (hK_sing : IsSingularKernel K) (hK_sm : IsStrictlyMonotoneKernel K)
    (hJ : IsFieldFunction n J) (hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1))
    (hr : ∀ k : Fin n, 0 < r k) (hy_reg : y ∈ regularitySet K J r)
    (hmax : IsMaxOn (minIntervalMax K J r) (closedSimplex n) y)
    (hgt_0 : minIntervalMax K J r y < intervalMax K J r y 0) : False := by
  classical
  obtain ⟨hy_open, hy_ne_bot⟩ := mem_regularitySet_iff.mp hy_reg
  have hy_cl := openSimplex_subset_closedSimplex n hy_open
  obtain ⟨hy_bnd, hy_strict⟩ := mem_openSimplex_iff.mp hy_open
  let k₀ : Fin n := ⟨0, hn⟩
  let a := y k₀
  have ha0 : 0 < a := (hy_bnd k₀).1
  have ha1 : a < 1 := (hy_bnd k₀).2
  let γ : ℝ → Fin n → ℝ := fun h k ↦ if k = k₀ then a - h else y k
  have hγ_cont : Continuous γ := by
    refine continuous_pi fun k ↦ ?_
    dsimp only [γ]; split_ifs <;> fun_prop
  have hγ0 : γ 0 = y := by
    ext k; dsimp only [γ]; split_ifs with hk
    · subst hk; simp [a]
    · rfl
  have hev_open : ∀ᶠ h in 𝓝[>] (0 : ℝ), γ h ∈ openSimplex n := by
    filter_upwards [Ioo_mem_nhdsGT ha0] with h hh
    refine mem_openSimplex_iff.mpr ⟨fun k ↦ ?_, fun k₁ k₂ hk₁₂ ↦ ?_⟩
    · dsimp only [γ]; split_ifs
      · exact ⟨by linarith [hh.2], by linarith [hh.1]⟩
      · exact hy_bnd k
    · dsimp only [γ]; split_ifs with h1 h2 h2'
      · exfalso; rw [h1, h2] at hk₁₂; exact lt_irrefl _ hk₁₂
      · subst h1; linarith [hy_strict hk₁₂, hh.1]
      · exfalso; rw [h2'] at hk₁₂; exact Nat.not_lt_zero k₁.1 hk₁₂
      · exact hy_strict hk₁₂
  have hev_cl : ∀ᶠ h in 𝓝[>] (0 : ℝ), γ h ∈ closedSimplex n :=
    hev_open.mono fun _ hh ↦ openSimplex_subset_closedSimplex n hh
  have hev_int := eventually_lt_intervalMax_nhdsGT hK_sing hJ hr hy_cl hgt_0 hγ_cont hγ0 hev_cl
  have hev_all : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      h ∈ Set.Ioo (0 : ℝ) a ∧ γ h ∈ openSimplex n ∧
        minIntervalMax K J r y < intervalMax K J r (γ h) 0 := by
    filter_upwards [Ioo_mem_nhdsGT ha0, hev_open, hev_int] with h h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨h, hh_Ioo, hy'_open, hgt_0'⟩ := hev_all.exists
  have hh_pos : 0 < h := hh_Ioo.1
  have hah0 : 0 < a - h := by linarith [hh_Ioo.2]
  have hy'_cl := openSimplex_subset_closedSimplex n hy'_open
  let S_act : Finset (Fin n) := {k₀}
  have h_unch : ∀ k ∈ S_actᶜ, γ h k = y k := fun k hk ↦ by
    have hk_ne : k ≠ k₀ := Finset.mem_singleton.mpr.mt (Finset.mem_compl.mp hk)
    simp only [γ, hk_ne, ↓reduceIte]
  have hy_mono := mem_closedSimplex_iff_extNode_mono.mp hy_cl
  have hall_gt : ∀ i : Fin (n + 1), minIntervalMax K J r y < intervalMax K J r (γ h) i := by
    intro i
    rcases eq_or_ne i 0 with rfl | hi0
    · exact hgt_0'
    · have hipos : 0 < i.1 := Nat.pos_of_ne_zero fun hv ↦ hi0 (Fin.ext hv)
      refine (minIntervalMax_le_intervalMax K J r y i).trans_lt ?_
      have hsub_int : nodeInterval y i ⊆ nodeInterval (γ h) i := by
        rw [nodeInterval_def, nodeInterval_def]
        refine Set.Icc_subset_Icc ?_ ?_
        · rw [extNode_castSucc_of_pos (γ h) hipos, extNode_castSucc_of_pos y hipos]
          dsimp only [γ]; split_ifs with hk
          · rw [hk]; linarith
          · exact le_rfl
        · by_cases hilast : i.1 = n
          · have hieq : i.succ = Fin.last (n + 1) :=
              Fin.ext (by simp only [Fin.val_succ, Fin.val_last, hilast])
            rw [hieq, extNode_last, extNode_last]
          · have hi_lt_n : i.1 < n := lt_of_le_of_ne (Nat.le_of_lt_succ i.2) hilast
            rw [extNode_succ_of_lt (γ h) hi_lt_n, extNode_succ_of_lt y hi_lt_n]
            have hne0 : (⟨i.1, hi_lt_n⟩ : Fin n) ≠ k₀ :=
              fun heq ↦ by have hv := congr_arg Fin.val heq; dsimp [k₀] at hv; omega
            simp only [γ, hne0, ↓reduceIte, le_rfl]
      refine intervalMax_lt_intervalMax_of_lt hK_sing.toIsKernelFunction hJ hJ_usc hr hy_cl hy'_cl
        S_act h_unch (hy_ne_bot i) hsub_int fun t ht ↦ ?_
      rw [Finset.sum_singleton, Finset.sum_singleton]
      have hγ0_val : γ h k₀ = a - h := by simp only [γ, ↓reduceIte]
      rw [hγ0_val]
      have hat : a ≤ t := by
        have h0s : (0 : Fin (n + 1)).succ ≤ i.castSucc := by change 1 ≤ i.1; exact hipos
        have ha_eq : extNode y (0 : Fin (n + 1)).succ = a := extNode_succ_of_lt y hn
        exact (ha_eq.symm.trans_le (hy_mono h0s)).trans (mem_nodeInterval_iff.mp ht).1
      have ht1 : t ≤ 1 := (nodeInterval_subset_Icc hy_cl i ht).2
      refine posMulWithBot_strictMono (hr k₀) ?_
      exact hK_sm.strictMonoOn_Icc_pos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (by linarith)
  have hmin_lt : minIntervalMax K J r y < minIntervalMax K J r (γ h) := by
    rw [minIntervalMax_def K J r (γ h), Finset.lt_inf'_iff]
    exact fun i _ ↦ hall_gt i
  exact hmin_lt.not_ge (hmax hy'_cl)

private lemma maximin_case_right {n : ℕ} {K J : ℝ → WithBot ℝ} {r y : Fin n → ℝ}
    (hn : 0 < n) (hK_sing : IsSingularKernel K) (hK_sm : IsStrictlyMonotoneKernel K)
    (hJ : IsFieldFunction n J) (hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1))
    (hr : ∀ k : Fin n, 0 < r k) (hy_reg : y ∈ regularitySet K J r)
    (hmax : IsMaxOn (minIntervalMax K J r) (closedSimplex n) y)
    (hgt_last : minIntervalMax K J r y < intervalMax K J r y (Fin.last n)) : False := by
  classical
  obtain ⟨hy_open, hy_ne_bot⟩ := mem_regularitySet_iff.mp hy_reg
  have hy_cl := openSimplex_subset_closedSimplex n hy_open
  obtain ⟨hy_bnd, hy_strict⟩ := mem_openSimplex_iff.mp hy_open
  let k_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let b := y k_last
  have hb0 : 0 < b := (hy_bnd k_last).1
  have hb1 : b < 1 := (hy_bnd k_last).2
  let γ : ℝ → Fin n → ℝ := fun h k ↦ if k = k_last then b + h else y k
  have hγ_cont : Continuous γ := by
    refine continuous_pi fun k ↦ ?_
    dsimp only [γ]; split_ifs <;> fun_prop
  have hγ0 : γ 0 = y := by
    ext k; dsimp only [γ]; split_ifs with hk
    · subst hk; simp [b]
    · rfl
  have hev_open : ∀ᶠ h in 𝓝[>] (0 : ℝ), γ h ∈ openSimplex n := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hb1)] with h hh
    refine mem_openSimplex_iff.mpr ⟨fun k ↦ ?_, fun k₁ k₂ hk₁₂ ↦ ?_⟩
    · dsimp only [γ]; split_ifs
      · exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
      · exact hy_bnd k
    · dsimp only [γ]; split_ifs with h1 h2 h2'
      · exfalso; rw [h1, h2] at hk₁₂; exact lt_irrefl _ hk₁₂
      · exfalso
        have hk₂_lt : k₂.1 < n := k₂.2
        rw [h1] at hk₁₂; change n - 1 < k₂.1 at hk₁₂; omega
      · subst h2'; linarith [hy_strict hk₁₂, hh.1]
      · exact hy_strict hk₁₂
  have hev_cl : ∀ᶠ h in 𝓝[>] (0 : ℝ), γ h ∈ closedSimplex n :=
    hev_open.mono fun _ hh ↦ openSimplex_subset_closedSimplex n hh
  have hev_int := eventually_lt_intervalMax_nhdsGT hK_sing hJ hr hy_cl hgt_last hγ_cont hγ0 hev_cl
  have hev_all : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      h ∈ Set.Ioo (0 : ℝ) (1 - b) ∧ γ h ∈ openSimplex n ∧
        minIntervalMax K J r y < intervalMax K J r (γ h) (Fin.last n) := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hb1), hev_open, hev_int] with h h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨h, hh_Ioo, hy'_open, hgt_last'⟩ := hev_all.exists
  have hh_pos : 0 < h := hh_Ioo.1
  have hbh1 : b + h < 1 := by linarith [hh_Ioo.2]
  have hy'_cl := openSimplex_subset_closedSimplex n hy'_open
  let S_act : Finset (Fin n) := {k_last}
  have h_unch : ∀ k ∈ S_actᶜ, γ h k = y k := fun k hk ↦ by
    have hk_ne : k ≠ k_last := Finset.mem_singleton.mpr.mt (Finset.mem_compl.mp hk)
    simp only [γ, hk_ne, ↓reduceIte]
  have hy_mono := mem_closedSimplex_iff_extNode_mono.mp hy_cl
  have hall_gt : ∀ i : Fin (n + 1), minIntervalMax K J r y < intervalMax K J r (γ h) i := by
    intro i
    rcases eq_or_ne i (Fin.last n) with rfl | hilast
    · exact hgt_last'
    · have hilt : i.1 < n := lt_of_le_of_ne (Nat.le_of_lt_succ i.2)
        fun hv ↦ hilast (Fin.ext hv)
      refine (minIntervalMax_le_intervalMax K J r y i).trans_lt ?_
      have hsub_int : nodeInterval y i ⊆ nodeInterval (γ h) i := by
        rw [nodeInterval_def, nodeInterval_def]
        refine Set.Icc_subset_Icc ?_ ?_
        · rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
          · have hieq : i.castSucc = 0 := Fin.ext hi0
            rw [hieq, extNode_zero, extNode_zero]
          · rw [extNode_castSucc_of_pos (γ h) hipos, extNode_castSucc_of_pos y hipos]
            have hnel : (⟨i.1 - 1, by omega⟩ : Fin n) ≠ k_last :=
              fun heq ↦ by have hv := congr_arg Fin.val heq; dsimp [k_last] at hv; omega
            simp only [γ, hnel, ↓reduceIte, le_rfl]
        · rw [extNode_succ_of_lt (γ h) hilt, extNode_succ_of_lt y hilt]
          dsimp only [γ]; split_ifs with hk
          · rw [hk]; linarith
          · exact le_rfl
      refine intervalMax_lt_intervalMax_of_lt hK_sing.toIsKernelFunction hJ hJ_usc hr hy_cl hy'_cl
        S_act h_unch (hy_ne_bot i) hsub_int fun t ht ↦ ?_
      rw [Finset.sum_singleton, Finset.sum_singleton]
      have hγl_val : γ h k_last = b + h := by simp only [γ, ↓reduceIte]
      rw [hγl_val]
      have htb : t ≤ b := by
        have his : i.succ ≤ (Fin.last n).castSucc := by change i.1 + 1 ≤ n; omega
        have hb_eq : extNode y (Fin.last n).castSucc = b :=
          extNode_castSucc_of_pos y (by simp only [Fin.val_last]; exact hn)
        exact (mem_nodeInterval_iff.mp ht).2.trans ((hy_mono his).trans_eq hb_eq)
      have ht0 : 0 ≤ t := (nodeInterval_subset_Icc hy_cl i ht).1
      refine posMulWithBot_strictMono (hr k_last) ?_
      exact hK_sm.strictAntiOn_Icc_neg ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (by linarith)
  have hmin_lt : minIntervalMax K J r y < minIntervalMax K J r (γ h) := by
    rw [minIntervalMax_def K J r (γ h), Finset.lt_inf'_iff]
    exact fun i _ ↦ hall_gt i
  exact hmin_lt.not_ge (hmax hy'_cl)

/-- For a singular kernel $K$, $n$-field $J$, and positive weights $r_j > 0$, there exists a
maximin node system $\mathbf{y} \in \overline{S}_n$ maximizing $\underline{m}$ on $\overline{S}_n$
and attaining $m(\overline{S}_n)$. -/
theorem exists_maximin_closedSimplex {n : ℕ} {K J : ℝ → WithBot ℝ} {r : Fin n → ℝ}
    (hK_sing : IsSingularKernel K) (hJ : IsFieldFunction n J) (hr : ∀ j : Fin n, 0 < r j) :
    ∃ y ∈ closedSimplex n, IsMaxOn (minIntervalMax K J r) (closedSimplex n) y ∧
      minIntervalMax K J r y = maximinVal K J r (closedSimplex n) :=
  exists_isMaxOn_minIntervalMax_closedSimplex hK_sing hJ hr

/-- Under a singular, strictly concave, strictly monotone kernel $K$, an upper semicontinuous
$n$-field $J$, and positive weights $r_j > 0$, every maximum point $\mathbf{y} \in \overline{S}_n$
of $\underline{m}$ belongs to the regularity set $Y$ and is an equioscillation point. -/
theorem isEquioscillationPoint_of_isMaxOn_minIntervalMax {n : ℕ} {K J : ℝ → WithBot ℝ}
    {r y : Fin n → ℝ} (hK_sing : IsSingularKernel K) (hK_sc : IsStrictlyConcaveKernel K)
    (hK_sm : IsStrictlyMonotoneKernel K) (hJ : IsFieldFunction n J)
    (hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1)) (hr : ∀ j : Fin n, 0 < r j)
    (hy : y ∈ closedSimplex n)
    (hmax : IsMaxOn (minIntervalMax K J r) (closedSimplex n) y) :
    y ∈ regularitySet K J r ∧ IsEquioscillationPoint K J r y := by
  obtain ⟨w, hw, hmin, _⟩ := exists_minimax_closedSimplex hK_sing hJ hr
  obtain ⟨hw_eq, _⟩ :=
    isEquioscillationPoint_of_isMinOn_maxIntervalMax hK_sing hK_sc hK_sm hJ hJ_usc hr hw hmin
  have hw_min_ne_bot : minIntervalMax K J r w ≠ ⊥ := by
    rw [isEquioscillationPoint_iff_min_eq_max.mp hw_eq]
    exact maxIntervalMax_ne_bot hK_sing.toIsKernelFunction hJ (fun i ↦ (hr i).le) hw
  have hy_min_ne_bot : minIntervalMax K J r y ≠ ⊥ :=
    ne_bot_of_le_ne_bot hw_min_ne_bot (hmax hw)
  have hy_open : y ∈ openSimplex n := by
    by_contra hy_not
    exact hy_min_ne_bot (hK_sing.minIntervalMax_eq_bot_of_mem_degenerateSimplex J r
      (mem_degenerateSimplex_iff.mpr ⟨hy, hy_not⟩))
  have hy_reg : y ∈ regularitySet K J r := mem_regularitySet_iff.mpr ⟨hy_open, fun i ↦
    ne_bot_of_le_ne_bot hy_min_ne_bot (minIntervalMax_le_intervalMax K J r y i)⟩
  refine ⟨hy_reg, ?_⟩
  rw [isEquioscillationPoint_iff_eq_minIntervalMax]
  intro j
  by_contra hne_j
  have hgt_j : minIntervalMax K J r y < intervalMax K J r y j :=
    lt_of_le_of_ne (minIntervalMax_le_intervalMax K J r y j) (Ne.symm hne_j)
  have hn : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst hn_eq
    have hge : intervalMax K J r y j ≤ minIntervalMax K J r y := by
      rw [minIntervalMax_def]
      refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
      have hij : j = i := Fin.ext (by omega)
      rw [hij]
    exact hgt_j.not_ge hge
  rcases eq_or_ne j 0 with rfl | hj0
  · exact maximin_case_left hn hK_sing hK_sm hJ hJ_usc hr hy_reg hmax hgt_j
  · rcases eq_or_ne j (Fin.last n) with rfl | hjl
    · exact maximin_case_right hn hK_sing hK_sm hJ hJ_usc hr hy_reg hmax hgt_j
    · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero fun hv ↦ hj0 (Fin.ext hv)
      have hj_lt : j.1 < n := lt_of_le_of_ne (Nat.le_of_lt_succ j.2)
        fun hv ↦ hjl (Fin.ext hv)
      exact maximin_case_interior hK_sing hK_sc hJ hJ_usc hr hy_reg hmax hgt_j hj_pos hj_lt

/-- Under a singular, strictly concave, strictly monotone kernel $K$, an upper semicontinuous
$n$-field $J$, and positive weights $r_j > 0$, every node system $\mathbf{y} \in \overline{S}_n$
satisfying $\underline{m}(\mathbf{y}) = m(\overline{S}_n)$ belongs to the regularity set $Y$ and
is an equioscillation point. -/
theorem isEquioscillationPoint_of_minIntervalMax_eq_maximinVal {n : ℕ} {K J : ℝ → WithBot ℝ}
    {r y : Fin n → ℝ} (hK_sing : IsSingularKernel K) (hK_sc : IsStrictlyConcaveKernel K)
    (hK_sm : IsStrictlyMonotoneKernel K) (hJ : IsFieldFunction n J)
    (hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1)) (hr : ∀ j : Fin n, 0 < r j)
    (hy : y ∈ closedSimplex n)
    (hmax : minIntervalMax K J r y = maximinVal K J r (closedSimplex n)) :
    y ∈ regularitySet K J r ∧ IsEquioscillationPoint K J r y :=
  isEquioscillationPoint_of_isMaxOn_minIntervalMax hK_sing hK_sc hK_sm hJ hJ_usc hr hy
    ((isMaxOn_minIntervalMax_closedSimplex_iff hK_sing.toIsKernelFunction hJ
      (fun j ↦ (hr j).le) hy).mpr hmax)

/-- Maximin equioscillation: for any singular, strictly concave, strictly monotone kernel $K$,
upper semicontinuous $n$-field $J$, and positive weights $r_j > 0$, $\underline{m}$ attains its
maximum $m(\overline{S}_n)$ on $\overline{S}_n$, and every maximin point
$\mathbf{y} \in \overline{S}_n$ belongs to $Y \subseteq S_n$ and is an equioscillation point. -/
theorem maximin_equioscillation {n : ℕ} {K J : ℝ → WithBot ℝ} {r : Fin n → ℝ}
    (hK_sing : IsSingularKernel K) (hK_sc : IsStrictlyConcaveKernel K)
    (hK_sm : IsStrictlyMonotoneKernel K) (hJ : IsFieldFunction n J)
    (hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1)) (hr : ∀ j : Fin n, 0 < r j) :
    (∃ y ∈ closedSimplex n, IsMaxOn (minIntervalMax K J r) (closedSimplex n) y ∧
      minIntervalMax K J r y = maximinVal K J r (closedSimplex n)) ∧
    ∀ y ∈ closedSimplex n, IsMaxOn (minIntervalMax K J r) (closedSimplex n) y →
      y ∈ regularitySet K J r ∧ y ∈ openSimplex n ∧ IsEquioscillationPoint K J r y :=
  ⟨exists_maximin_closedSimplex hK_sing hJ hr, fun y hy hmax ↦
    let ⟨hreg, heq⟩ :=
      isEquioscillationPoint_of_isMaxOn_minIntervalMax (y := y) hK_sing hK_sc hK_sm hJ hJ_usc hr
        hy hmax
    ⟨hreg, (mem_regularitySet_iff.mp hreg).1, heq⟩⟩

end Papers.arxiv_2112_10169

end
