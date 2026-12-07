module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, Yimin Wei, "Generalized
   T-product Tensor Bernstein Bounds", arXiv:2109.10880, https://arxiv.org/abs/2109.10880.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10880.SymmetricGauge

/-!
# Strict-Positivity Approximation for Strong Log-Majorization

This module proves Lemma 12 of Hiai--König--Tomamichel as cited in `arXiv:2109.10880`: given
nonnegative antitone tuples `x ≺_{log} y` on `Fin r → ℝ` and a sequence `ySeq n → y` of strictly
positive antitone tuples, there exist `n₀ : ℕ` and strictly positive antitone tuples `xSeq n → x`
satisfying `StrongLogMajorizedBy (xSeq n) (ySeq n)` for all `n ≥ n₀`.

## Main declarations

* `Papers.arxiv_2109_10880.exists_pos_strongLogMajorized_seq`

## Source correspondence

Read against `TProd_Major_Ind_v3.tex` (`arXiv:2109.10880v2`):

* `\label{lma:Lemma 12 Gen Log Hiai}`: `exists_pos_strongLogMajorized_seq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_10880

open Filter Finset Function Topology

section LogMajorizationApprox

private lemma finset_tendsto_sum {ι α : Type*} {s : Finset ι} {l : Filter α}
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert j t hjt ih =>
    simp only [sum_insert hjt]
    exact (hf j (mem_insert_self j t)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma finset_tendsto_prod {ι α : Type*} {s : Finset ι} {l : Filter α}
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∏ i ∈ s, f i a) l (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert j t hjt ih =>
    simp only [prod_insert hjt]
    exact (hf j (mem_insert_self j t)).mul (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma convex_setOf_majorizedBy {p : ℕ} (w : Fin p → ℝ) :
    Convex ℝ {z : Fin p → ℝ | TauCeti.MajorizedBy z w} := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  change TauCeti.MajorizedBy z₁ w at hz₁
  change TauCeti.MajorizedBy z₂ w at hz₂
  change TauCeti.MajorizedBy (a • z₁ + b • z₂) w
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq] at hz₁ hz₂ ⊢
  refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun k ↦ ?_, ?_⟩
  · rw [← TauCeti.prefixSum_min k, ← TauCeti.prefixSum_min k (TauCeti.decSort w)]
    set m := min k p
    set z := a • z₁ + b • z₂
    set S : Finset (Fin p) :=
      (univ.filter fun i : Fin p ↦ i.val < m).map (Tuple.sortDesc z).toEmbedding
    have hScard : S.card = m := by
      rw [card_map]
      have hbij : (univ.filter fun i : Fin p ↦ i.val < m) =
          univ.map (Fin.castLEEmb (min_le_right k p)) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, Finset.mem_map]
        exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
      rw [hbij, card_map, card_fin]
    have hps : TauCeti.prefixSum m (TauCeti.decSort z) = ∑ j ∈ S, z j := by
      rw [TauCeti.prefixSum_def, sum_map]
      exact sum_congr rfl fun i _ ↦ by rw [TauCeti.decSort_eq_comp_sortDesc]; rfl
    have hz₁S : ∑ j ∈ S, z₁ j ≤ TauCeti.prefixSum m (TauCeti.decSort w) :=
      (hScard ▸ TauCeti.sum_le_prefixSum_decSort z₁ S).trans
        (TauCeti.weaklySubmajorizedBy_def.mp hz₁.1 m)
    have hz₂S : ∑ j ∈ S, z₂ j ≤ TauCeti.prefixSum m (TauCeti.decSort w) :=
      (hScard ▸ TauCeti.sum_le_prefixSum_decSort z₂ S).trans
        (TauCeti.weaklySubmajorizedBy_def.mp hz₂.1 m)
    calc
      TauCeti.prefixSum m (TauCeti.decSort z)
          = a * (∑ j ∈ S, z₁ j) + b * (∑ j ∈ S, z₂ j) := by
            rw [hps]
            simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
      _ ≤ a * TauCeti.prefixSum m (TauCeti.decSort w) +
          b * TauCeti.prefixSum m (TauCeti.decSort w) :=
            add_le_add (mul_le_mul_of_nonneg_left hz₁S ha) (mul_le_mul_of_nonneg_left hz₂S hb)
      _ = TauCeti.prefixSum m (TauCeti.decSort w) := by rw [← add_mul, hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      hz₁.2, hz₂.2, ← add_mul, hab, one_mul]

private lemma continuous_decSort {p : ℕ} :
    Continuous (TauCeti.decSort : (Fin p → ℝ) → (Fin p → ℝ)) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun x y ↦ ?_)
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro j
  have hxy : x ≤ (fun t ↦ t + dist x y) ∘ y := fun i ↦ by
    dsimp only [comp_apply]
    linarith [Real.dist_eq (x i) (y i) ▸ le_abs_self (x i - y i), dist_le_pi_dist x y i]
  have hyx : y ≤ (fun t ↦ t + dist x y) ∘ x := fun i ↦ by
    dsimp only [comp_apply]
    linarith [Real.dist_eq (x i) (y i) ▸ neg_le_abs (x i - y i), dist_le_pi_dist x y i]
  have h1 : TauCeti.decSort x j ≤ TauCeti.decSort y j + dist x y := by
    have hm := TauCeti.decSort_mono hxy j
    rwa [TauCeti.decSort_comp_monotone (f := fun t ↦ t + dist x y)
      (fun _ _ h ↦ by linarith) y] at hm
  have h2 : TauCeti.decSort y j ≤ TauCeti.decSort x j + dist x y := by
    have hm := TauCeti.decSort_mono hyx j
    rwa [TauCeti.decSort_comp_monotone (f := fun t ↦ t + dist x y)
      (fun _ _ h ↦ by linarith) x] at hm
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma exists_continuous_majorized_map_of_chain :
    ∀ (m : ℕ) {p : ℕ} (w : Fin (m + 1) → Fin p → ℝ),
      (∀ k : Fin m, TauCeti.IsAntitoneRobinHoodStep (w k.castSucc) (w k.succ)) →
      ∃ Φ : (Fin p → ℝ) → (Fin p → ℝ),
        Continuous Φ ∧ Φ (w 0) = w (Fin.last m) ∧ ∀ z : Fin p → ℝ, TauCeti.MajorizedBy (Φ z) z := by
  intro m
  induction m with
  | zero =>
    intro p w _
    exact ⟨id, continuous_id, rfl, TauCeti.MajorizedBy.refl⟩
  | succ m ih =>
    intro p w hstep
    obtain ⟨i, j, t, ht, hw1⟩ := (hstep 0).exists_convex_swap
    set T : (Fin p → ℝ) → (Fin p → ℝ) := fun z ↦ t • z + (1 - t) • (z ∘ Equiv.swap i j)
    have hT_cont : Continuous T :=
      continuous_pi fun k ↦
        (continuous_const.smul (continuous_apply k)).add
          (continuous_const.smul (continuous_apply (Equiv.swap i j k)))
    have hT_maj : ∀ z : Fin p → ℝ, TauCeti.MajorizedBy (T z) z := fun z ↦
      convex_setOf_majorizedBy z (TauCeti.MajorizedBy.refl z)
        ((TauCeti.MajorizedBy.refl z).comp_perm_left (Equiv.swap i j))
        ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)
    obtain ⟨Φ', hΦ'_cont, hΦ'_eq, hΦ'_maj⟩ :=
      ih (Fin.tail w) (fun k ↦ hstep k.succ)
    refine ⟨Φ' ∘ T, hΦ'_cont.comp hT_cont, ?_,
      fun z ↦ (hΦ'_maj (T z)).trans (hT_maj z)⟩
    simp only [comp_apply, T, Fin.castSucc_zero, Fin.succ_zero_eq_one] at hw1 ⊢
    rw [← hw1]
    simpa [Fin.tail, Fin.succ_last] using hΦ'_eq

private lemma exists_majorized_tendsto_of_majorizedBy {p : ℕ} {u v : Fin p → ℝ}
    (hu : Antitone u) (hv : Antitone v) (huv : TauCeti.MajorizedBy u v)
    {vSeq : ℕ → Fin p → ℝ} (hv_lim : Tendsto vSeq atTop (𝓝 v)) :
    ∃ uSeq : ℕ → Fin p → ℝ,
      (∀ n, Antitone (uSeq n)) ∧ Tendsto uSeq atTop (𝓝 u) ∧
      ∀ n, TauCeti.MajorizedBy (uSeq n) (vSeq n) := by
  obtain ⟨m, w, _, _, hw0, hwlast, _, hwstep⟩ :=
    TauCeti.exists_antitone_robinHood_chain_of_majorizedBy hu hv huv
  obtain ⟨Φ, hΦ_cont, hΦ_eq, hΦ_maj⟩ := exists_continuous_majorized_map_of_chain m w hwstep
  refine ⟨fun n ↦ TauCeti.decSort (Φ (vSeq n)),
    fun n ↦ TauCeti.decSort_antitone _, ?_, fun n ↦ ?_⟩
  · have hlim := (continuous_decSort.comp hΦ_cont).continuousAt.tendsto.comp hv_lim
    rwa [comp_apply, ← hw0, hΦ_eq, hwlast, TauCeti.decSort_eq_self_of_antitone hu] at hlim
  · dsimp only
    rw [TauCeti.decSort_eq_comp_sortDesc]
    exact (hΦ_maj (vSeq n)).comp_perm_left _

private lemma antitone_snoc {p : ℕ} {w : Fin p → ℝ} {a : ℝ}
    (hw : Antitone w) (ha : ∀ j : Fin p, a ≤ w j) :
    Antitone (Fin.snoc w a) := by
  intro i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · refine Fin.lastCases (fun _ ↦ by simp) (fun j' hij ↦ ?_) j
    exact absurd (hij.trans_lt j'.castSucc_lt_last) (lt_irrefl _)
  · refine Fin.lastCases (fun _ ↦ by simpa using ha i') (fun j' hij ↦ ?_) j
    simpa using hw (Fin.castSucc_le_castSucc_iff.mp hij)

private lemma prefixSum_snoc_of_le {p k : ℕ} (hk : k ≤ p) (w : Fin p → ℝ) (a : ℝ) :
    TauCeti.prefixSum k (Fin.snoc w a) = TauCeti.prefixSum k w := by
  rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
  refine sum_bij (fun j hj ↦ ⟨j.val, (mem_filter.mp hj).2.trans_le hk⟩)
    (fun j hj ↦ by simpa using (mem_filter.mp hj).2)
    (fun i j _ _ hij ↦ Fin.ext (by simpa using congr_arg Fin.val hij))
    (fun j hj ↦ ⟨j.castSucc, by simpa using (mem_filter.mp hj).2, rfl⟩)
    (fun j hj ↦ ?_)
  have hj_lt : j.val < p := (mem_filter.mp hj).2.trans_le hk
  have hcast : j = (⟨j.val, hj_lt⟩ : Fin p).castSucc := Fin.ext rfl
  conv_lhs => rw [hcast, Fin.snoc_castSucc]

private lemma exists_weaklySubmajorized_tendsto_of_weaklySubmajorizedBy {p : ℕ}
    {u v : Fin p → ℝ} (hu : Antitone u) (hv : Antitone v)
    (huv : TauCeti.WeaklySubmajorizedBy u v) {vSeq : ℕ → Fin p → ℝ}
    (hv_anti : ∀ n, Antitone (vSeq n)) (hv_lim : Tendsto vSeq atTop (𝓝 v)) :
    ∃ (n₁ : ℕ) (uSeq : ℕ → Fin p → ℝ),
      (∀ n, Antitone (uSeq n)) ∧ Tendsto uSeq atTop (𝓝 u) ∧
      ∀ n ≥ n₁, ∀ k, TauCeti.prefixSum k (uSeq n) ≤ TauCeti.prefixSum k (vSeq n) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact ⟨0, vSeq, hv_anti, Subsingleton.elim v u ▸ hv_lim, fun _ _ _ ↦ le_rfl⟩
  · set Su := ∑ j : Fin p, u j
    set Sv := ∑ j : Fin p, v j
    set lastP : Fin p := ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩
    set M : ℝ := min (u lastP + Su) (v lastP + Sv) - 1
    set uExt : Fin (p + 1) → ℝ := Fin.snoc u (M - Su)
    set vExt : Fin (p + 1) → ℝ := Fin.snoc v (M - Sv)
    have huExt_anti : Antitone uExt := antitone_snoc hu fun j ↦ by
      have hj : j ≤ lastP := Fin.le_def.mpr (by simp [lastP]; omega)
      linarith [hu hj, min_le_left (u lastP + Su) (v lastP + Sv)]
    have hvExt_anti : Antitone vExt := antitone_snoc hv fun j ↦ by
      have hj : j ≤ lastP := Fin.le_def.mpr (by simp [lastP]; omega)
      linarith [hv hj, min_le_right (u lastP + Su) (v lastP + Sv)]
    have hExt_maj : TauCeti.MajorizedBy uExt vExt := by
      rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_def,
        TauCeti.decSort_eq_self_of_antitone huExt_anti,
        TauCeti.decSort_eq_self_of_antitone hvExt_anti]
      have hsum_eq : ∑ j : Fin (p + 1), uExt j = ∑ j : Fin (p + 1), vExt j := by
        simp [uExt, vExt, Fin.sum_univ_castSucc, Su, Sv]
      refine ⟨fun k ↦ ?_, hsum_eq⟩
      rcases le_or_gt k p with hkp | hpk
      · rw [prefixSum_snoc_of_le hkp, prefixSum_snoc_of_le hkp]
        simpa [TauCeti.decSort_eq_self_of_antitone hu, TauCeti.decSort_eq_self_of_antitone hv]
          using TauCeti.weaklySubmajorizedBy_def.mp huv k
      · rw [TauCeti.prefixSum_of_le hpk, TauCeti.prefixSum_of_le hpk, hsum_eq]
    set vExtSeq : ℕ → Fin (p + 1) → ℝ := fun n ↦ Fin.snoc (vSeq n) (M - ∑ j : Fin p, vSeq n j)
    have hvExt_lim : Tendsto vExtSeq atTop (𝓝 vExt) := by
      rw [tendsto_pi_nhds] at hv_lim ⊢
      intro j
      refine Fin.lastCases ?_ (fun i ↦ by simpa [vExtSeq, vExt] using hv_lim i) j
      simpa [vExtSeq, vExt, Sv] using
        tendsto_const_nhds.sub (finset_tendsto_sum fun i _ ↦ hv_lim i)
    obtain ⟨uExtSeq, huExt_seq_anti, huExt_lim, huExt_maj⟩ :=
      exists_majorized_tendsto_of_majorizedBy huExt_anti hvExt_anti hExt_maj hvExt_lim
    have hgap_lim : Tendsto (fun n ↦ vSeq n lastP - (M - ∑ j : Fin p, vSeq n j)) atTop
        (𝓝 (v lastP - (M - Sv))) := by
      have hv_last := (tendsto_pi_nhds.mp hv_lim) lastP
      have hv_sum := finset_tendsto_sum (s := univ) fun i _ ↦ (tendsto_pi_nhds.mp hv_lim) i
      exact hv_last.sub (tendsto_const_nhds.sub hv_sum)
    have hgap_pos : 0 < v lastP - (M - Sv) := by
      linarith [min_le_right (u lastP + Su) (v lastP + Sv)]
    obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp (hgap_lim.eventually (lt_mem_nhds hgap_pos))
    refine ⟨n₁, fun n j ↦ uExtSeq n j.castSucc,
      fun n i j hij ↦ huExt_seq_anti n (Fin.castSucc_le_castSucc_iff.mpr hij), ?_,
      fun n hn k ↦ ?_⟩
    · rw [tendsto_pi_nhds]
      intro j
      simpa [uExt] using (tendsto_pi_nhds.mp huExt_lim) j.castSucc
    · have hvExt_n_anti : Antitone (vExtSeq n) := antitone_snoc (hv_anti n) fun j ↦ by
        have hj : j ≤ lastP := Fin.le_def.mpr (by simp [lastP]; omega)
        linarith [hv_anti n hj, hn₁ n hn]
      have hps_le : ∀ l ≤ p,
          TauCeti.prefixSum l (fun j : Fin p ↦ uExtSeq n j.castSucc) ≤
            TauCeti.prefixSum l (vSeq n) := fun l hlp ↦ by
        have hcast_u : uExtSeq n =
            Fin.snoc (fun j : Fin p ↦ uExtSeq n j.castSucc) (uExtSeq n (Fin.last p)) := by
          ext i
          exact Fin.lastCases (by simp) (fun i' ↦ by simp) i
        have hu_ps : TauCeti.prefixSum l (fun j : Fin p ↦ uExtSeq n j.castSucc) =
            TauCeti.prefixSum l (uExtSeq n) := by
          conv_rhs => rw [hcast_u]
          exact (prefixSum_snoc_of_le hlp _ _).symm
        have hv_ps : TauCeti.prefixSum l (vSeq n) = TauCeti.prefixSum l (vExtSeq n) :=
          (prefixSum_snoc_of_le hlp _ _).symm
        rw [hu_ps, hv_ps, ← TauCeti.decSort_eq_self_of_antitone (huExt_seq_anti n),
          ← TauCeti.decSort_eq_self_of_antitone hvExt_n_anti]
        exact TauCeti.weaklySubmajorizedBy_def.mp (huExt_maj n).weaklySubmajorizedBy l
      rw [← TauCeti.prefixSum_min k, ← TauCeti.prefixSum_min k (vSeq n)]
      exact hps_le (min k p) (min_le_right k p)

private lemma filter_pos_eq_filter_lt_card {r : ℕ} {x : Fin r → ℝ}
    (hx : Antitone x) :
    (univ.filter fun j : Fin r ↦ 0 < x j) =
      univ.filter fun j : Fin r ↦ j.val < #{i : Fin r | 0 < x i} := by
  set S := univ.filter fun j : Fin r ↦ 0 < x j
  set p := S.card
  have hp_le : p ≤ r := by simpa [p] using card_le_univ S
  set A := univ.filter fun j : Fin r ↦ j.val < p
  have hA_card : A.card = p := by
    have hbij : A = univ.map (Fin.castLEEmb hp_le) := by
      ext i
      simp only [A, mem_filter, mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hbij, card_map, card_fin]
  have hsub : S ⊆ A := fun j hjS ↦ by
    have hj := mem_filter.mp hjS
    rw [mem_filter]
    refine ⟨mem_univ j, ?_⟩
    by_contra hnot
    have hA_sub : A ⊆ S := fun i hi ↦ by
      rw [mem_filter] at hi ⊢
      exact ⟨mem_univ i, hj.2.trans_le (hx (Fin.le_def.mpr (by omega)))⟩
    have hj_not : j ∉ A := by simp [A, hnot]
    have hlt := card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hA_sub, fun heq ↦ hj_not (heq ▸ hjS)⟩)
    omega
  exact eq_of_subset_of_card_le hsub (by rw [hA_card])

private lemma prod_filter_range_split {r : ℕ} (f : Fin r → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∏ j : Fin r with j.val < b, f j) =
      (∏ j : Fin r with j.val < a, f j) * ∏ j : Fin r with a ≤ j.val ∧ j.val < b, f j := by
  have hdisj : Disjoint (univ.filter fun j : Fin r ↦ j.val < a)
      (univ.filter fun j : Fin r ↦ a ≤ j.val ∧ j.val < b) :=
    disjoint_left.mpr fun j h1 h2 ↦ by
      have := (mem_filter.mp h1).2
      have := (mem_filter.mp h2).2.1
      omega
  have hunion : (univ.filter fun j : Fin r ↦ j.val < b) =
      (univ.filter fun j : Fin r ↦ j.val < a) ∪
        (univ.filter fun j : Fin r ↦ a ≤ j.val ∧ j.val < b) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_union]
    omega
  rw [hunion, prod_union hdisj]

private lemma card_filter_Ico_fin {r a b : ℕ} (_hab : a ≤ b) (hbr : b ≤ r) :
    #(univ.filter fun j : Fin r ↦ a ≤ j.val ∧ j.val < b) = b - a := by
  have hbij : (univ.filter fun j : Fin r ↦ a ≤ j.val ∧ j.val < b) =
      (Ico a b).attach.map
        ⟨fun m ↦ ⟨m.1, (mem_Ico.mp m.2).2.trans_le hbr⟩,
          fun m₁ m₂ h ↦ Subtype.ext (congr_arg Fin.val h)⟩ := by
    ext j
    simp only [mem_filter, mem_univ, true_and, Finset.mem_map, mem_attach, Subtype.exists]
    exact ⟨fun hj ↦ ⟨j.val, mem_Ico.mpr hj, rfl⟩,
      fun ⟨m, hm, hmj⟩ ↦ by subst hmj; exact mem_Ico.mp hm⟩
  rw [hbij, card_map, card_attach, Nat.card_Ico]

/-- **Strict-positivity approximation for strong log-majorization**: if `x ≺_{log} y` on
`Fin r → ℝ` and `ySeq : ℕ → Fin r → ℝ` is a sequence of strictly positive antitone tuples
converging to `y`, then there exist `n₀ : ℕ` and `xSeq : ℕ → Fin r → ℝ` converging to `x`
such that for all `n ≥ n₀`, `xSeq n` is strictly positive, antitone, and strongly log-majorized
by `ySeq n`. -/
theorem exists_pos_strongLogMajorized_seq {r : ℕ} {x y : Fin r → ℝ}
    (hxy : StrongLogMajorizedBy x y) {ySeq : ℕ → Fin r → ℝ}
    (hy_anti : ∀ n, Antitone (ySeq n)) (hy_pos : ∀ n j, 0 < ySeq n j)
    (hy_lim : Tendsto ySeq atTop (𝓝 y)) :
    ∃ (n₀ : ℕ) (xSeq : ℕ → Fin r → ℝ),
      Tendsto xSeq atTop (𝓝 x) ∧
      ∀ n ≥ n₀, Antitone (xSeq n) ∧ (∀ j, 0 < xSeq n j) ∧
        StrongLogMajorizedBy (xSeq n) (ySeq n) := by
  rcases Nat.eq_zero_or_pos r with rfl | _hr
  · exact ⟨0, ySeq, Subsingleton.elim y x ▸ hy_lim, fun n _ ↦ ⟨hy_anti n, hy_pos n,
      StrongLogMajorizedBy.refl (hy_anti n) fun j ↦ (hy_pos n j).le⟩⟩
  · set p := #{j : Fin r | 0 < x j}
    have hp_le : p ≤ r := by simpa [p] using card_le_univ (univ.filter fun j : Fin r ↦ 0 < x j)
    have hx_pos_iff : ∀ j : Fin r, 0 < x j ↔ j.val < p := fun j ↦ by
      have hmem := Finset.ext_iff.mp (filter_pos_eq_filter_lt_card hxy.antitone_left) j
      simpa [p] using hmem
    have hx_zero_of_ge : ∀ j : Fin r, p ≤ j.val → x j = 0 := fun j hjp ↦
      le_antisymm (not_lt.mp (mt (hx_pos_iff j).mp (not_lt.mpr hjp))) (hxy.nonneg_left j)
    rcases hp_le.eq_or_lt with hpr | hp_lt
    · have hx_pos : ∀ j : Fin r, 0 < x j := fun j ↦ (hx_pos_iff j).mpr (by omega)
      have hy_all_pos : ∀ j : Fin r, 0 < y j := fun j ↦ by
        by_contra hnot
        have hyj0 : y j = 0 := le_antisymm (not_lt.mp hnot) (hxy.nonneg_right j)
        have hprod_pos : 0 < ∏ i : Fin r, x i := prod_pos fun i _ ↦ hx_pos i
        rw [hxy.prod_eq, prod_eq_zero (mem_univ j) hyj0] at hprod_pos
        exact lt_irrefl 0 hprod_pos
      have hlog_maj : TauCeti.MajorizedBy (Real.log ∘ x) (Real.log ∘ y) :=
        (strongLogMajorizedBy_iff_majorizedBy_log hxy.antitone_left hxy.antitone_right
          hx_pos hy_all_pos).mp hxy
      have hv_lim : Tendsto (fun n ↦ Real.log ∘ ySeq n) atTop (𝓝 (Real.log ∘ y)) := by
        rw [tendsto_pi_nhds]
        intro j
        exact (Real.continuousAt_log (hy_all_pos j).ne').tendsto.comp
          ((tendsto_pi_nhds.mp hy_lim) j)
      obtain ⟨uSeq, hu_anti, hu_lim, hu_maj⟩ := exists_majorized_tendsto_of_majorizedBy
        (antitone_log_comp_of_pos hxy.antitone_left hx_pos)
        (antitone_log_comp_of_pos hxy.antitone_right hy_all_pos) hlog_maj hv_lim
      refine ⟨0, fun n j ↦ Real.exp (uSeq n j), ?_, fun n _ ↦ ?_⟩
      · rw [tendsto_pi_nhds]
        intro j
        have hexp := Real.continuous_exp.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hu_lim) j)
        simpa [Function.comp_def, Real.exp_log (hx_pos j)] using hexp
      · have hx_n_anti : Antitone (fun j ↦ Real.exp (uSeq n j)) :=
          fun a b hab ↦ Real.exp_le_exp.mpr (hu_anti n hab)
        have hx_n_pos : ∀ j, 0 < Real.exp (uSeq n j) := fun _ ↦ Real.exp_pos _
        refine ⟨hx_n_anti, hx_n_pos,
          (strongLogMajorizedBy_iff_majorizedBy_log hx_n_anti (hy_anti n)
            hx_n_pos (hy_pos n)).mpr ?_⟩
        have hlog_exp : (Real.log ∘ fun j ↦ Real.exp (uSeq n j)) = uSeq n := by
          ext j; exact Real.log_exp (uSeq n j)
        rw [hlog_exp]
        exact hu_maj n
    · set xPre : Fin p → ℝ := fun j ↦ x (Fin.castLE hp_lt.le j)
      set yPre : Fin p → ℝ := fun j ↦ y (Fin.castLE hp_lt.le j)
      have hxPre_pos : ∀ j : Fin p, 0 < xPre j := fun j ↦ (hx_pos_iff _).mpr j.isLt
      have htake : TauCeti.IsLogMajorizedBy xPre yPre := hxy.isLogMajorizedBy.take hp_lt.le
      have hyPre_pos : ∀ j : Fin p, 0 < yPre j := fun j ↦ by
        by_contra hnot
        have hyj0 : yPre j = 0 := le_antisymm (not_lt.mp hnot) (htake.nonneg_right j)
        have hprod_le := htake.prod_le p
        have hlhs : (∏ i : Fin p with i.val < p, xPre i) = ∏ i : Fin p, xPre i := by
          congr 1; ext i; simp
        have hrhs : (∏ i : Fin p with i.val < p, yPre i) = ∏ i : Fin p, yPre i := by
          congr 1; ext i; simp
        rw [hlhs, hrhs, prod_eq_zero (mem_univ j) hyj0] at hprod_le
        linarith [prod_pos fun i (_ : i ∈ univ) ↦ hxPre_pos i]
      have hlog_sub : TauCeti.WeaklySubmajorizedBy (Real.log ∘ xPre) (Real.log ∘ yPre) :=
        (isLogMajorizedBy_iff_weaklySubmajorizedBy_log htake.antitone_left htake.antitone_right
          hxPre_pos hyPre_pos).mp htake
      set vSeq : ℕ → Fin p → ℝ := fun n j ↦ Real.log (ySeq n (Fin.castLE hp_lt.le j))
      have hv_anti : ∀ n, Antitone (vSeq n) := fun n a b hab ↦
        Real.log_le_log (hy_pos n _) (hy_anti n (Fin.le_def.mpr (Fin.le_def.mp hab)))
      have hv_lim : Tendsto vSeq atTop (𝓝 (Real.log ∘ yPre)) := by
        rw [tendsto_pi_nhds]
        intro j
        exact (Real.continuousAt_log (hyPre_pos j).ne').tendsto.comp
          ((tendsto_pi_nhds.mp hy_lim) (Fin.castLE hp_lt.le j))
      obtain ⟨n₁, uSeq, hu_anti, hu_lim, hu_ps⟩ :=
        exists_weaklySubmajorized_tendsto_of_weaklySubmajorizedBy
          (antitone_log_comp_of_pos htake.antitone_left hxPre_pos)
          (antitone_log_comp_of_pos htake.antitone_right hyPre_pos) hlog_sub hv_anti hv_lim
      set xTop : ℕ → Fin p → ℝ := fun n j ↦ Real.exp (uSeq n j)
      have hxTop_pos : ∀ n j, 0 < xTop n j := fun _ _ ↦ Real.exp_pos _
      have hxTop_anti : ∀ n, Antitone (xTop n) := fun n a b hab ↦
        Real.exp_le_exp.mpr (hu_anti n hab)
      have hxTop_lim : Tendsto xTop atTop (𝓝 xPre) := by
        rw [tendsto_pi_nhds]
        intro j
        have hexp := Real.continuous_exp.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hu_lim) j)
        simpa [Function.comp_def, xTop, Real.exp_log (hxPre_pos j)] using hexp
      set d : ℕ := r - p
      have hd_pos : 0 < d := Nat.sub_pos_of_lt hp_lt
      set q : ℕ → ℝ := fun n ↦ (∏ j : Fin r, ySeq n j) / (∏ i : Fin p, xTop n i)
      set c : ℕ → ℝ := fun n ↦ (q n) ^ (((d : ℝ))⁻¹)
      have hq_pos : ∀ n, 0 < q n := fun n ↦
        div_pos (prod_pos fun j _ ↦ hy_pos n j) (prod_pos fun i _ ↦ hxTop_pos n i)
      have hc_pos : ∀ n, 0 < c n := fun n ↦ Real.rpow_pos_of_pos (hq_pos n) _
      have hc_pow : ∀ n, (c n) ^ d = q n := fun n ↦ by
        have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        rw [← Real.rpow_natCast (c n) d, ← Real.rpow_mul (hq_pos n).le,
          inv_mul_cancel₀ hd_ne, Real.rpow_one]
      have hy_prod_zero : ∏ j : Fin r, y j = 0 := by
        rw [← hxy.prod_eq]
        exact prod_eq_zero (mem_univ ⟨p, hp_lt⟩) (hx_zero_of_ge ⟨p, hp_lt⟩ le_rfl)
      have hc_lim : Tendsto c atTop (𝓝 0) := by
        have hy_prod_lim : Tendsto (fun n ↦ ∏ j : Fin r, ySeq n j) atTop (𝓝 0) := by
          rw [← hy_prod_zero]
          exact finset_tendsto_prod fun j _ ↦ (tendsto_pi_nhds.mp hy_lim) j
        have hxTop_prod_lim : Tendsto (fun n ↦ ∏ i : Fin p, xTop n i) atTop
            (𝓝 (∏ i : Fin p, xPre i)) :=
          finset_tendsto_prod fun i _ ↦ (tendsto_pi_nhds.mp hxTop_lim) i
        have hxPre_prod_pos : 0 < ∏ i : Fin p, xPre i := prod_pos fun i _ ↦ hxPre_pos i
        have hq_lim : Tendsto q atTop (𝓝 0) := by
          have hdiv := hy_prod_lim.div hxTop_prod_lim hxPre_prod_pos.ne'
          rw [zero_div] at hdiv
          exact hdiv.congr fun _ ↦ rfl
        have hexp_pos : 0 < ((d : ℝ))⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hd_pos)
        have hpow_lim := (Real.continuous_rpow_const hexp_pos.le).continuousAt.tendsto.comp hq_lim
        simpa [Function.comp_def, c, Real.zero_rpow hexp_pos.ne'] using hpow_lim
      set xSeq : ℕ → Fin r → ℝ := fun n j ↦ if hj : j.val < p then xTop n ⟨j.val, hj⟩ else c n
      have hxSeq_lim : Tendsto xSeq atTop (𝓝 x) := by
        rw [tendsto_pi_nhds]
        intro j
        by_cases hj : j.val < p
        · have heq : (fun n ↦ xSeq n j) = fun n ↦ xTop n ⟨j.val, hj⟩ := by ext n; simp [xSeq, hj]
          rw [heq]
          have htarget : x j = xPre ⟨j.val, hj⟩ := rfl
          rw [htarget]
          exact (tendsto_pi_nhds.mp hxTop_lim) ⟨j.val, hj⟩
        · have heq : (fun n ↦ xSeq n j) = c := by ext n; simp [xSeq, hj]
          rw [heq, hx_zero_of_ge j (not_lt.mp hj)]
          exact hc_lim
      have hexists_n₂ : ∃ n₂ : ℕ, ∀ n ≥ n₂, ∀ i : Fin p, c n ≤ xTop n i := by
        rcases Nat.eq_zero_or_pos p with hp0 | hp_pos
        · exact ⟨0, fun _ _ i ↦ by rw [hp0] at i; exact Fin.elim0 i⟩
        · set lastI : Fin p := ⟨p - 1, Nat.sub_lt hp_pos zero_lt_one⟩
          have hdiff_lim : Tendsto (fun n ↦ xTop n lastI - c n) atTop (𝓝 (xPre lastI - 0)) :=
            ((tendsto_pi_nhds.mp hxTop_lim) lastI).sub hc_lim
          have hdiff_pos : 0 < xPre lastI - 0 := by simpa using hxPre_pos lastI
          obtain ⟨n₂, hn₂⟩ := eventually_atTop.mp (hdiff_lim.eventually (lt_mem_nhds hdiff_pos))
          refine ⟨n₂, fun n hn i ↦ ?_⟩
          have hi_le : i ≤ lastI := Fin.le_def.mpr (by simp [lastI]; omega)
          linarith [hn₂ n hn, hxTop_anti n hi_le]
      obtain ⟨n₂, hn₂⟩ := hexists_n₂
      refine ⟨max n₁ n₂, xSeq, hxSeq_lim, fun n hn ↦ ?_⟩
      have hn₁' : n₁ ≤ n := (le_max_left n₁ n₂).trans hn
      have hn₂' : n₂ ≤ n := (le_max_right n₁ n₂).trans hn
      have hxSeq_pos : ∀ j, 0 < xSeq n j := fun j ↦ by
        by_cases hj : j.val < p <;> simp [xSeq, hj, hxTop_pos, hc_pos]
      have hxSeq_anti : Antitone (xSeq n) := fun a b hab ↦ by
        by_cases hb : b.val < p
        · have ha : a.val < p := (Fin.le_def.mp hab).trans_lt hb
          simp only [xSeq, ha, hb, ↓reduceDIte]
          exact hxTop_anti n (Fin.le_def.mpr hab)
        · by_cases ha : a.val < p
          · simp only [xSeq, ha, hb, ↓reduceDIte]
            exact hn₂ n hn₂' ⟨a.val, ha⟩
          · simp [xSeq, ha, hb]
      have htop_prod_le : ∀ k ≤ p,
          (∏ j : Fin r with j.val < k, xSeq n j) ≤ ∏ j : Fin r with j.val < k, ySeq n j := by
        intro k hkp
        have hlhs : (∏ j : Fin r with j.val < k, xSeq n j) =
            ∏ i : Fin p with i.val < k, xTop n i :=
          prod_bij (fun j hj ↦ ⟨j.val, (mem_filter.mp hj).2.trans_le hkp⟩)
            (fun j hj ↦ by simpa using (mem_filter.mp hj).2)
            (fun i j _ _ hij ↦ Fin.ext (by simpa using congr_arg Fin.val hij))
            (fun i hi ↦ ⟨Fin.castLE hp_lt.le i, by simpa using (mem_filter.mp hi).2, rfl⟩)
            (fun j hj ↦ by simp [xSeq, (mem_filter.mp hj).2.trans_le hkp])
        have hrhs : (∏ j : Fin r with j.val < k, ySeq n j) =
            ∏ i : Fin p with i.val < k, ySeq n (Fin.castLE hp_lt.le i) :=
          prod_bij (fun j hj ↦ ⟨j.val, (mem_filter.mp hj).2.trans_le hkp⟩)
            (fun j hj ↦ by simpa using (mem_filter.mp hj).2)
            (fun i j _ _ hij ↦ Fin.ext (by simpa using congr_arg Fin.val hij))
            (fun i hi ↦ ⟨Fin.castLE hp_lt.le i, by simpa using (mem_filter.mp hi).2, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hlhs, hrhs]
        have hps := Real.exp_le_exp.mpr (hu_ps n hn₁' k)
        rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def, Real.exp_sum, Real.exp_sum] at hps
        simpa only [xTop, vSeq, Real.exp_log (hy_pos n _)] using hps
      have htop_prod_eq : (∏ j : Fin r with j.val < p, xSeq n j) = ∏ i : Fin p, xTop n i :=
        prod_bij (fun j hj ↦ ⟨j.val, (mem_filter.mp hj).2⟩) (fun _ _ ↦ mem_univ _)
          (fun i j _ _ hij ↦ Fin.ext (by simpa using congr_arg Fin.val hij))
          (fun i _ ↦ ⟨Fin.castLE hp_lt.le i, by simp, rfl⟩)
          (fun j hj ↦ by simp [xSeq, (mem_filter.mp hj).2])
      have hfull_prod_eq : (∏ j : Fin r, xSeq n j) = ∏ j : Fin r, ySeq n j := by
        have huniv : (univ : Finset (Fin r)) = univ.filter (fun j : Fin r ↦ j.val < r) := by
          ext j; simp
        calc
          ∏ j : Fin r, xSeq n j
              = ∏ j : Fin r with j.val < r, xSeq n j := by rw [← huniv]
          _ = (∏ j : Fin r with j.val < p, xSeq n j) *
              ∏ j : Fin r with p ≤ j.val ∧ j.val < r, xSeq n j :=
                prod_filter_range_split (xSeq n) hp_lt.le
          _ = (∏ i : Fin p, xTop n i) * (c n) ^ d := by
                rw [htop_prod_eq]
                congr 1
                have hc_const : ∏ j : Fin r with p ≤ j.val ∧ j.val < r, xSeq n j =
                    ∏ _j : Fin r with p ≤ _j.val ∧ _j.val < r, c n :=
                  prod_congr rfl fun j hj ↦ by simp [xSeq, not_lt.mpr (mem_filter.mp hj).2.1]
                rw [hc_const, prod_const, card_filter_Ico_fin hp_lt.le le_rfl]
          _ = ∏ j : Fin r, ySeq n j := by
                rw [hc_pow, mul_div_cancel₀ _ (prod_pos fun i _ ↦ hxTop_pos n i).ne']
      refine ⟨hxSeq_anti, hxSeq_pos, strongLogMajorizedBy_iff.mpr
        ⟨TauCeti.isLogMajorizedBy_iff.mpr ⟨hxSeq_anti, hy_anti n,
          fun j ↦ (hxSeq_pos j).le, fun j ↦ (hy_pos n j).le, fun k ↦ ?_⟩, hfull_prod_eq⟩⟩
      rcases le_or_gt k p with hkp | hpk
      · exact htop_prod_le k hkp
      · rcases le_or_gt r k with hrk | hkr
        · have hfilt (v : Fin r → ℝ) : (∏ j : Fin r with j.val < k, v j) = ∏ j : Fin r, v j := by
            congr 1; ext j; simp [j.isLt.trans_le hrk]
          rw [hfilt, hfilt, hfull_prod_eq]
        · set m := k - p
          have hd_split : d = (r - k) + m := by omega
          have hlhs_eq : (∏ j : Fin r with j.val < k, xSeq n j) =
              (∏ i : Fin p, xTop n i) * (c n) ^ m := by
            rw [prod_filter_range_split (xSeq n) hpk.le, htop_prod_eq]
            congr 1
            have hc_const : ∏ j : Fin r with p ≤ j.val ∧ j.val < k, xSeq n j =
                ∏ _j : Fin r with p ≤ _j.val ∧ _j.val < k, c n :=
              prod_congr rfl fun j hj ↦ by simp [xSeq, not_lt.mpr (mem_filter.mp hj).2.1]
            rw [hc_const, prod_const, card_filter_Ico_fin hpk.le hkr.le]
          rw [hlhs_eq]
          set A := ∏ i : Fin p, xTop n i
          set Y1 := ∏ j : Fin r with j.val < p, ySeq n j
          set Y2 := ∏ j : Fin r with p ≤ j.val ∧ j.val < k, ySeq n j
          set Y3 := ∏ j : Fin r with k ≤ j.val ∧ j.val < r, ySeq n j
          have hA_pos : 0 < A := prod_pos fun i _ ↦ hxTop_pos n i
          have hY1_pos : 0 < Y1 := prod_pos fun j _ ↦ hy_pos n j
          have hY2_pos : 0 < Y2 := prod_pos fun j _ ↦ hy_pos n j
          have hY3_pos : 0 < Y3 := prod_pos fun j _ ↦ hy_pos n j
          have hy_k : (∏ j : Fin r with j.val < k, ySeq n j) = Y1 * Y2 :=
            prod_filter_range_split (ySeq n) hpk.le
          have _hy_r : (∏ j : Fin r, ySeq n j) = Y1 * Y2 * Y3 := by
            have huniv : (univ : Finset (Fin r)) = univ.filter (fun j : Fin r ↦ j.val < r) := by
              ext j; simp
            rw [huniv, prod_filter_range_split (ySeq n) hkr.le, ← hy_k]
          rw [hy_k]
          refine (pow_le_pow_iff_left₀ (mul_nonneg hA_pos.le (pow_nonneg (hc_pos n).le m))
            (mul_nonneg hY1_pos.le hY2_pos.le) hd_pos.ne').mp ?_
          have hlhs_pow : (A * c n ^ m) ^ d = A ^ (r - k) * (Y1 * Y2) ^ m * Y3 ^ m := by
            calc
              (A * c n ^ m) ^ d = A ^ d * ((c n ^ d) ^ m) := by
                rw [mul_pow, ← pow_mul, mul_comm m d, pow_mul]
              _ = A ^ ((r - k) + m) * (q n) ^ m := by rw [hc_pow, hd_split]
              _ = A ^ (r - k) * (A ^ m * ((Y1 * Y2 * Y3) / A) ^ m) := by
                rw [pow_add, mul_assoc]
                congr 2; dsimp only [q]; rw [_hy_r]
              _ = A ^ (r - k) * (Y1 * Y2 * Y3) ^ m := by
                rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero m hA_pos.ne')]
              _ = A ^ (r - k) * (Y1 * Y2) ^ m * Y3 ^ m := by rw [mul_pow, mul_assoc]
          have hrhs_pow : (Y1 * Y2) ^ d = Y1 ^ (r - k) * (Y1 * Y2) ^ m * Y2 ^ (r - k) := by
            rw [hd_split, pow_add, mul_pow]
            ring
          rw [hlhs_pow, hrhs_pow]
          have hAY1 : A ≤ Y1 := by rw [← htop_prod_eq]; exact htop_prod_le p le_rfl
          have hY3_Y2 : Y3 ^ m ≤ Y2 ^ (r - k) := by
            have hprod_le : ∀ (s : Finset (Fin r)) (f₁ f₂ : Fin r → ℝ),
                (∀ j ∈ s, 0 ≤ f₁ j) → (∀ j ∈ s, f₁ j ≤ f₂ j) →
                ∏ j ∈ s, f₁ j ≤ ∏ j ∈ s, f₂ j := by
              intro s f₁ f₂ h0 hle
              induction s using Finset.induction_on with
              | empty => simp
              | insert a t hat ih =>
                rw [prod_insert hat, prod_insert hat]
                exact mul_le_mul (hle a (mem_insert_self a t))
                  (ih (fun j hj ↦ h0 j (mem_insert_of_mem hj))
                    fun j hj ↦ hle j (mem_insert_of_mem hj))
                  (prod_nonneg fun j hj ↦ h0 j (mem_insert_of_mem hj))
                  ((h0 a (mem_insert_self a t)).trans (hle a (mem_insert_self a t)))
            set pivot : Fin r := ⟨k - 1, by omega⟩
            have hY3_le : Y3 ≤ (ySeq n pivot) ^ (r - k) := by
              calc
                Y3 ≤ ∏ _j : Fin r with k ≤ _j.val ∧ _j.val < r, ySeq n pivot :=
                  hprod_le _ _ _ (fun j _ ↦ (hy_pos n j).le) fun j hj ↦
                    hy_anti n (Fin.le_def.mpr
                      (by have := (mem_filter.mp hj).2.1; simp [pivot]; omega))
                _ = (ySeq n pivot) ^ (r - k) := by
                  rw [prod_const, card_filter_Ico_fin hkr.le le_rfl]
            have hY2_ge : (ySeq n pivot) ^ m ≤ Y2 := by
              calc
                (ySeq n pivot) ^ m = ∏ _j : Fin r with p ≤ _j.val ∧ _j.val < k, ySeq n pivot := by
                  rw [prod_const, card_filter_Ico_fin hpk.le hkr.le]
                _ ≤ Y2 :=
                  hprod_le _ _ _ (fun _ _ ↦ (hy_pos n pivot).le) fun j hj ↦
                    hy_anti n (Fin.le_def.mpr
                      (by have := (mem_filter.mp hj).2.2; simp [pivot]; omega))
            calc
              Y3 ^ m ≤ ((ySeq n pivot) ^ (r - k)) ^ m := pow_le_pow_left₀ hY3_pos.le hY3_le m
              _ = ((ySeq n pivot) ^ m) ^ (r - k) := by rw [← pow_mul, mul_comm, pow_mul]
              _ ≤ Y2 ^ (r - k) :=
                pow_le_pow_left₀ (pow_nonneg (hy_pos n pivot).le m) hY2_ge (r - k)
          have h1 : A ^ (r - k) ≤ Y1 ^ (r - k) := pow_le_pow_left₀ hA_pos.le hAY1 (r - k)
          have hmid_pos : 0 ≤ (Y1 * Y2) ^ m := pow_nonneg (mul_nonneg hY1_pos.le hY2_pos.le) m
          nlinarith [mul_le_mul h1 hY3_Y2 (pow_nonneg hY3_pos.le m) (pow_nonneg hY1_pos.le (r - k))]

end LogMajorizationApprox

end Papers.arxiv_2109_10880
