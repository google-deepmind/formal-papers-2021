module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Shulga, "Rational approximations to
   two irrational numbers", arXiv:2104.03405, https://arxiv.org/abs/2104.03405, DOI:
   https://doi.org/10.2140/moscow.2022.11.1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03405.Word

/-!
# Run-Start Extraction and Eventual Alternation for `arXiv:2104.03405v2`

Proves the Case 2 infinite-word structural lemmas on `cfWord α β` under standard Lean axioms:
extracting arbitrarily large consecutive `Q`-run and `T`-run starts (`cfWord_inf_QQ_start`,
`cfWord_inf_TT_start`) and deducing eventual strict alternation of convergent denominators
$q_{n-1} < t_s < q_n < t_{s+1}$ once `B`, `QQ`, and `TT` subwords cease
(`cfWord_eventually_alternating`).

## Main declarations

- `cfWord_inf_QQ_start`, `cfWord_inf_TT_start`: extracts arbitrarily large run starts
  $q_{n-1} \le t_s < q_n < q_{n+1} < t_{s+1}$ (and symmetric $T$-runs).
- `cfWord_eventually_alternating`: deduces eventual strict alternation
  $q_{n_0+m-1} < t_{s_0+m} < q_{n_0+m} < t_{s_0+m+1}$ for all $m \ge 0$ in Case 2.

## Source correspondence

- `main.tex` (`arXiv:2104.03405v2`, Section 3, Case 2, L449–477):
  subword run-start extraction and eventual strict alternation.

## Formalization Notes

None.
-/

public section

open Filter Dynamics

namespace Papers.arxiv_2104_03405

/-! ### Run-Start Extraction for `QQ` and `TT` -/

section RunStart

/-- If `cfWord α β` has infinitely many consecutive pairs `.Q n, .Q (n + 1)`, then for any
`M : ℕ` there exist `n, s ≥ M` (`1 ≤ n`, `1 ≤ s`) with
`convDen α (n - 1) ≤ convDen β s < convDen α n < convDen α (n + 1) < convDen β (s + 1)`. -/
theorem cfWord_inf_QQ_start {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (hinf : {k : ℕ | ∃ n, cfWord α β k = .Q n ∧ cfWord α β (k + 1) = .Q (n + 1)}.Infinite)
    (M : ℕ) :
    ∃ n s : ℕ, M ≤ n ∧ M ≤ s ∧ 1 ≤ n ∧ 1 ≤ s ∧
      convDen α (n - 1) ≤ convDen β s ∧ convDen β s < convDen α n ∧
      convDen α n < convDen α (n + 1) ∧ convDen α (n + 1) < convDen β (s + 1) := by
  classical
  obtain ⟨s₁, hs₁⟩ := ((tendsto_convDen hβ).eventually_ge_atTop (convDen α (M + 2))).exists
  set s₀ := max (M + 2) s₁
  have hs₀_lo : M + 2 ≤ s₀ := le_max_left _ _
  have hs₀_a : convDen α (M + 2) ≤ convDen β s₀ :=
    hs₁.trans (convDen_mono hβ (le_max_right _ _))
  have hs₀_b : convDen β (M + 2) ≤ convDen β s₀ := convDen_mono hβ hs₀_lo
  obtain ⟨k₀, hk₀_eq⟩ := exists_cfWordVal_eq_convDen_right hα hβ s₀
  have hk₀_pos : 1 ≤ k₀ := by
    by_contra h0; have : k₀ = 0 := by omega
    rw [this, cfWordVal_zero] at hk₀_eq
    have := convDen_lt_of_pos_lt hβ (by omega : 1 ≤ 1) (by omega : 1 < s₀)
    have := one_le_convDen hβ 1
    omega
  have hk₀_notQ : ∀ n, cfWord α β k₀ ≠ .Q n := fun n hQn ↦
    ((cfWord_eq_Q_iff hα β hk₀_pos n).mp hQn).2 s₀ hk₀_eq.symm
  obtain ⟨k, hk⟩ := (hinf.sdiff (Set.finite_le_nat (k₀ + 1))).nonempty
  rcases hk with ⟨⟨n_k, hQk, hQk1⟩, hk_not⟩
  have hk_gt : k₀ + 1 < k := by
    have : ¬k ≤ k₀ + 1 := hk_not
    omega
  let S_nonQ := Finset.filter (fun j ↦ ∀ n, cfWord α β j ≠ .Q n) (Finset.range k)
  have hk₀_mem : k₀ ∈ S_nonQ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk₀_notQ⟩
  have hS_ne : S_nonQ.Nonempty := ⟨k₀, hk₀_mem⟩
  set j := S_nonQ.max' hS_ne
  have hj_mem := Finset.max'_mem S_nonQ hS_ne
  have hj_lt : j < k := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
  have hj_nonQ : ∀ n, cfWord α β j ≠ .Q n := (Finset.mem_filter.mp hj_mem).2
  have hj_ge : k₀ ≤ j := Finset.le_max' S_nonQ k₀ hk₀_mem
  have hj1_pos : 1 ≤ j := hk₀_pos.trans hj_ge
  have hj_plus1_Q : ∃ n, cfWord α β (j + 1) = .Q n := by
    rcases eq_or_lt_of_le (show j + 1 ≤ k by omega) with heq | hlt
    · exact ⟨n_k, heq ▸ hQk⟩
    · by_contra hnot
      push Not at hnot
      have hle := Finset.le_max' S_nonQ (j + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hnot⟩)
      omega
  obtain ⟨n, hQj1⟩ := hj_plus1_Q
  have hj_plus2_Q : ∃ m, cfWord α β (j + 2) = .Q m := by
    rcases lt_trichotomy (j + 1) k with hlt | heq | hgt
    · rcases eq_or_lt_of_le (show j + 2 ≤ k by omega) with heq2 | hlt2
      · exact ⟨n_k, heq2 ▸ hQk⟩
      · by_contra hnot
        push Not at hnot
        have hle := Finset.le_max' S_nonQ (j + 2)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt2, hnot⟩)
        omega
    · exact ⟨n_k + 1, by rw [show j + 2 = k + 1 by omega]; exact hQk1⟩
    · omega
  obtain ⟨m, hQj2⟩ := hj_plus2_Q
  have hj_B_or_T : ∃ s, convDen β s = cfWordVal α β j := by
    rcases cfWordVal_mem_union hα β j with ⟨na, hna⟩ | ⟨s, hs⟩
    · by_cases hex_b : ∃ s, convDen β s = cfWordVal α β j
      · exact hex_b
      · exfalso
        push Not at hex_b
        exact hj_nonQ na ((cfWord_eq_Q_iff hα β hj1_pos na).mpr ⟨hna, hex_b⟩)
    · exact ⟨s, hs⟩
  obtain ⟨s, hs_val⟩ := hj_B_or_T
  obtain ⟨hn_val, hn_notb⟩ := (cfWord_eq_Q_iff hα β (by omega) n).mp hQj1
  obtain ⟨hm_val, hm_notb⟩ := (cfWord_eq_Q_iff hα β (by omega) m).mp hQj2
  have hn_pos : 1 ≤ n := by
    by_contra h0; have : n = 0 := by omega
    have hv2 := two_le_cfWordVal hα β (show 1 ≤ j + 1 by omega)
    rw [this, convDen_zero] at hn_val; omega
  have hm_eq : m = n + 1 := by
    have hlt1 : convDen α n < convDen α m := by
      rw [hn_val, hm_val]; exact cfWordVal_lt_succ hα β (j + 1)
    have hnm : n < m := by
      by_contra hle; exact absurd hlt1 (not_lt.mpr (convDen_mono hα (not_lt.mp hle)))
    have hle_n1 : convDen α m ≤ convDen α (n + 1) := by
      by_contra hgt
      have h1 : cfWordVal α β (j + 1) < convDen α (n + 1) := by
        rw [← hn_val]; exact convDen_lt_succ_of_pos hα hn_pos
      have h2 : convDen α (n + 1) < cfWordVal α β (j + 2) := by
        rw [← hm_val]; exact not_le.mp hgt
      exact (not_mem_union_between_cfWordVal hα β (j + 1) (convDen α (n + 1)) h1 h2).1
        (n + 1) rfl
    have hmn1 : m ≤ n + 1 := by
      by_contra hgt
      have := convDen_lt_of_pos_lt hα (by omega : 1 ≤ n + 1) (by omega : n + 1 < m)
      omega
    omega
  subst hm_eq
  have hs_big : M + 2 ≤ s := by
    have hge_s₀ : convDen β (M + 2) ≤ convDen β s := by
      calc convDen β (M + 2) ≤ convDen β s₀ := hs₀_b
        _ = cfWordVal α β k₀ := hk₀_eq.symm
        _ ≤ cfWordVal α β j := (cfWordVal_strictMono hα β).monotone hj_ge
        _ = convDen β s := hs_val.symm
    by_contra hlt
    have hslt : s < M + 2 := Nat.lt_of_not_ge hlt
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · have := convDen_lt_of_pos_lt hβ (by omega : 1 ≤ 1) (by omega : 1 < M + 2)
      have := one_le_convDen hβ 1
      rw [convDen_zero] at hge_s₀; omega
    · have := convDen_lt_of_pos_lt hβ hs_pos hslt; omega
  have hn_big : M + 2 < n := by
    have hlt_a : convDen α (M + 2) < convDen α n := by
      calc convDen α (M + 2) ≤ convDen β s₀ := hs₀_a
        _ = cfWordVal α β k₀ := hk₀_eq.symm
        _ ≤ cfWordVal α β j := (cfWordVal_strictMono hα β).monotone hj_ge
        _ < cfWordVal α β (j + 1) := cfWordVal_lt_succ hα β j
        _ = convDen α n := hn_val.symm
    by_contra hle
    have := convDen_mono hα (not_lt.mp hle)
    omega
  have hprev : convDen α (n - 1) ≤ convDen β s := by
    by_cases hn1 : n = 1
    · subst hn1; rw [convDen_zero]; exact one_le_convDen hβ s
    · by_contra hlt
      have h1 : cfWordVal α β j < convDen α (n - 1) := by rw [← hs_val]; exact not_le.mp hlt
      have h2 : convDen α (n - 1) < cfWordVal α β (j + 1) := by
        rw [← hn_val]
        conv_rhs => rw [show n = (n - 1) + 1 by omega]
        exact convDen_lt_succ_of_pos hα (by omega)
      exact (not_mem_union_between_cfWordVal hα β j (convDen α (n - 1)) h1 h2).1 (n - 1) rfl
  have hqs : convDen β s < convDen α n := by
    rw [hs_val, hn_val]; exact cfWordVal_lt_succ hα β j
  have hqq : convDen α n < convDen α (n + 1) := by
    rw [hn_val, hm_val]; exact cfWordVal_lt_succ hα β (j + 1)
  have hqt : convDen α (n + 1) < convDen β (s + 1) := by
    have hle : convDen α (n + 1) ≤ convDen β (s + 1) := by
      by_contra hgt
      have h1 : cfWordVal α β j < convDen β (s + 1) := by
        rw [← hs_val]; exact convDen_lt_succ_of_pos hβ (by omega)
      have h2 : convDen β (s + 1) < cfWordVal α β (j + 2) := by
        rw [← hm_val]; exact not_le.mp hgt
      rcases lt_trichotomy (convDen β (s + 1)) (cfWordVal α β (j + 1)) with hlt | heq | hgt2
      · exact (not_mem_union_between_cfWordVal hα β j (convDen β (s + 1)) h1 hlt).2 (s + 1) rfl
      · exact hn_notb (s + 1) heq
      · exact (not_mem_union_between_cfWordVal hα β (j + 1) (convDen β (s + 1)) hgt2 h2).2
          (s + 1) rfl
    exact lt_of_le_of_ne hle fun heq ↦ hm_notb (s + 1) (heq.symm.trans hm_val)
  exact ⟨n, s, by omega, by omega, hn_pos, by omega, hprev, hqs, hqq, hqt⟩

/-- Symmetric run-start extraction: if `cfWord α β` has infinitely many consecutive pairs
`.T s, .T (s + 1)`, then for any `M : ℕ` there exist `n, s ≥ M` (`1 ≤ n`, `1 ≤ s`) with
`convDen β (s - 1) ≤ convDen α n < convDen β s < convDen β (s + 1) < convDen α (n + 1)`. -/
theorem cfWord_inf_TT_start {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (hinf : {k : ℕ | ∃ s, cfWord α β k = .T s ∧ cfWord α β (k + 1) = .T (s + 1)}.Infinite)
    (M : ℕ) :
    ∃ n s : ℕ, M ≤ n ∧ M ≤ s ∧ 1 ≤ n ∧ 1 ≤ s ∧
      convDen β (s - 1) ≤ convDen α n ∧ convDen α n < convDen β s ∧
      convDen β s < convDen β (s + 1) ∧ convDen β (s + 1) < convDen α (n + 1) := by
  have hinf_swap :
      {k : ℕ | ∃ s, cfWord β α k = .Q s ∧ cfWord β α (k + 1) = .Q (s + 1)}.Infinite := by
    have hset : {k : ℕ | ∃ s, cfWord β α k = .Q s ∧ cfWord β α (k + 1) = .Q (s + 1)} =
        {k : ℕ | ∃ s, cfWord α β k = .T s ∧ cfWord α β (k + 1) = .T (s + 1)} := by
      ext k; simp only [Set.mem_ofPred_eq, cfWord_eq_T_iff_swap hα hβ]
    rwa [hset]
  obtain ⟨s, n, hsM, hnM, hs1, hn1, h1, h2, h3, h4⟩ := cfWord_inf_QQ_start hβ hα hinf_swap M
  exact ⟨n, s, hnM, hsM, hn1, hs1, h1, h2, h3, h4⟩

end RunStart

/-! ### Eventual Strict Alternation in Case 2 -/

section EventualAlternation

private lemma cfWord_succ_of_Q {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    {k n : ℕ} (hk : 1 ≤ k) (hQ : cfWord α β k = .Q n) :
    1 ≤ n ∧
      (cfWord α β (k + 1) = .Q (n + 1) ∨
        ∃ s : ℕ, 1 ≤ s ∧ convDen β (s - 1) < convDen α n ∧ convDen α n < convDen β s ∧
          (cfWord α β (k + 1) = .T s ∨ cfWord α β (k + 1) = .B (n + 1) s)) := by
  obtain ⟨hn_val, hn_notb⟩ := (cfWord_eq_Q_iff hα β hk n).mp hQ
  have hv2 := two_le_cfWordVal hα β hk
  have hn1 : 1 ≤ n := by
    by_contra h0; have : n = 0 := by omega
    rw [this, convDen_zero] at hn_val; omega
  refine ⟨hn1, ?_⟩
  have hna : cfWordVal α β k < convDen α (n + 1) := by
    rw [← hn_val]; exact convDen_lt_succ_of_pos hα hn1
  have hnext_a : ∀ j, convDen α j = cfWordVal α β (k + 1) → j = n + 1 := fun j hj ↦ by
    have hj_gt : convDen α n < convDen α j := by
      rw [hn_val, hj]; exact cfWordVal_lt_succ hα β k
    have hj_lt_n1 : convDen α j ≤ convDen α (n + 1) := by
      by_contra hgt
      have h1 : cfWordVal α β k < convDen α (n + 1) := hna
      have h2 : convDen α (n + 1) < cfWordVal α β (k + 1) := by rw [← hj]; exact not_le.mp hgt
      exact (not_mem_union_between_cfWordVal hα β k (convDen α (n + 1)) h1 h2).1 (n + 1) rfl
    have hnj : n < j := by
      by_contra hle; exact absurd hj_gt (not_lt.mpr (convDen_mono hα (not_lt.mp hle)))
    have hjn1 : j ≤ n + 1 := by
      by_contra hgt
      have := convDen_lt_of_pos_lt hα (by omega : 1 ≤ n + 1) (by omega : n + 1 < j)
      omega
    omega
  have hk1 : 1 ≤ k + 1 := by omega
  rcases cfWordVal_mem_union hα β (k + 1) with ⟨j, hj⟩ | ⟨s, hs⟩
  · obtain rfl : j = n + 1 := hnext_a j hj
    by_cases hex_b : ∃ s, convDen β s = cfWordVal α β (k + 1)
    · obtain ⟨s, hs⟩ := hex_b
      have hs1 : 1 ≤ s := by
        have := two_le_cfWordVal hα β hk1
        by_contra h0; have : s = 0 := by omega
        rw [this, convDen_zero] at hs; omega
      have hns : convDen α n < convDen β s := by
        rw [hn_val, hs]; exact cfWordVal_lt_succ hα β k
      have hprev : convDen β (s - 1) < convDen α n := by
        by_contra hle
        have hle' : convDen α n ≤ convDen β (s - 1) := not_lt.mp hle
        rcases eq_or_lt_of_le hle' with heq | hlt
        · exact hn_notb (s - 1) (heq.symm.trans hn_val)
        · have h1 : cfWordVal α β k < convDen β (s - 1) := by rw [← hn_val]; exact hlt
          have hs_ne1 : 1 ≤ s - 1 := by
            by_contra h0; have : s - 1 = 0 := by omega
            rw [this, convDen_zero] at h1; omega
          have h2 : convDen β (s - 1) < cfWordVal α β (k + 1) := by
            rw [← hs]
            conv_rhs => rw [show s = (s - 1) + 1 by omega]
            exact convDen_lt_succ_of_pos hβ hs_ne1
          exact (not_mem_union_between_cfWordVal hα β k (convDen β (s - 1)) h1 h2).2 (s - 1) rfl
      exact Or.inr ⟨s, hs1, hprev, hns,
        Or.inr ((cfWord_eq_B_iff hα hβ hk1 (n + 1) s).mpr ⟨hj, hs⟩)⟩
    · push Not at hex_b
      exact Or.inl ((cfWord_eq_Q_iff hα β hk1 (n + 1)).mpr ⟨hj, hex_b⟩)
  · have hs1 : 1 ≤ s := by
      have := two_le_cfWordVal hα β hk1
      by_contra h0; have : s = 0 := by omega
      rw [this, convDen_zero] at hs; omega
    have hns : convDen α n < convDen β s := by
      rw [hn_val, hs]; exact cfWordVal_lt_succ hα β k
    have hprev : convDen β (s - 1) < convDen α n := by
      by_contra hle
      have hle' : convDen α n ≤ convDen β (s - 1) := not_lt.mp hle
      rcases eq_or_lt_of_le hle' with heq | hlt
      · exact hn_notb (s - 1) (heq.symm.trans hn_val)
      · have h1 : cfWordVal α β k < convDen β (s - 1) := by rw [← hn_val]; exact hlt
        have hs_ne1 : 1 ≤ s - 1 := by
          by_contra h0; have : s - 1 = 0 := by omega
          rw [this, convDen_zero] at h1; omega
        have h2 : convDen β (s - 1) < cfWordVal α β (k + 1) := by
          rw [← hs]
          conv_rhs => rw [show s = (s - 1) + 1 by omega]
          exact convDen_lt_succ_of_pos hβ hs_ne1
        exact (not_mem_union_between_cfWordVal hα β k (convDen β (s - 1)) h1 h2).2 (s - 1) rfl
    by_cases hex_a : ∃ j, convDen α j = cfWordVal α β (k + 1)
    · obtain ⟨j, hj⟩ := hex_a
      obtain rfl : j = n + 1 := hnext_a j hj
      exact Or.inr ⟨s, hs1, hprev, hns,
        Or.inr ((cfWord_eq_B_iff hα hβ hk1 (n + 1) s).mpr ⟨hj, hs⟩)⟩
    · push Not at hex_a
      exact Or.inr ⟨s, hs1, hprev, hns,
        Or.inl ((cfWord_eq_T_iff hα hβ hk1 s).mpr ⟨hs, hex_a⟩)⟩

private lemma cfWord_succ_of_T {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    {k s : ℕ} (hk : 1 ≤ k) (hT : cfWord α β k = .T s) :
    1 ≤ s ∧
      (cfWord α β (k + 1) = .T (s + 1) ∨
        ∃ n : ℕ, 1 ≤ n ∧ convDen α (n - 1) < convDen β s ∧ convDen β s < convDen α n ∧
          (cfWord α β (k + 1) = .Q n ∨ cfWord α β (k + 1) = .B n (s + 1))) := by
  have hQ : cfWord β α k = .Q s := (cfWord_eq_T_iff_swap hα hβ k s).mp hT
  rcases cfWord_succ_of_Q hβ hα hk hQ with ⟨hs1, hsucc | ⟨n, hn1, hprev, hsn, hTB⟩⟩
  · refine ⟨hs1, Or.inl ((cfWord_eq_T_iff_swap hα hβ (k + 1) (s + 1)).mpr hsucc)⟩
  · refine ⟨hs1, Or.inr ⟨n, hn1, hprev, hsn, ?_⟩⟩
    rcases hTB with hT' | hB'
    · exact Or.inl ((cfWord_eq_T_iff_swap hβ hα (k + 1) n).mp hT')
    · obtain ⟨hb, ha⟩ := (cfWord_eq_B_iff hβ hα (by omega) (s + 1) n).mp hB'
      rw [← cfWordVal_swap hα hβ (k + 1)] at hb ha
      exact Or.inr ((cfWord_eq_B_iff hα hβ (by omega) n (s + 1)).mpr ⟨ha, hb⟩)

private lemma qtq_step_to_tqt {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    {N₀ K₀ k n s : ℕ} (hk1 : 1 ≤ k) (hkK : K₀ ≤ k)
    (htail_a : ∀ i, N₀ < i → cfPartQuotNat α (i + 1) = 1)
    (htail_b : ∀ j, N₀ < j → cfPartQuotNat β (j + 1) = 1)
    (hno_QQ : ∀ r, K₀ ≤ r → ∀ j, ¬(cfWord α β r = .Q j ∧ cfWord α β (r + 1) = .Q (j + 1)))
    (hs1 : 1 ≤ s) (hnN : N₀ ≤ n) (hsN : N₀ < s)
    (hQk : cfWord α β k = .Q n) (hTk1 : cfWord α β (k + 1) = .T s)
    (hQk2 : cfWord α β (k + 2) = .Q (n + 1)) :
    convDen β (s - 1) < convDen α n ∧ convDen α n < convDen β s ∧
      convDen β s < convDen α (n + 1) ∧ convDen α (n + 1) < convDen β (s + 1) ∧
      convDen β (s + 1) < convDen α (n + 2) ∧ cfWord α β (k + 3) = .T (s + 1) := by
  obtain ⟨hn_v, _⟩ := (cfWord_eq_Q_iff hα β hk1 n).mp hQk
  obtain ⟨hs_v, _⟩ := (cfWord_eq_T_iff hα hβ (by omega) s).mp hTk1
  obtain ⟨hn1_v, hn1_nb⟩ := (cfWord_eq_Q_iff hα β (by omega) (n + 1)).mp hQk2
  have hqs : convDen α n < convDen β s := by
    rw [hn_v, hs_v]; exact cfWordVal_lt_succ hα β k
  have hsq : convDen β s < convDen α (n + 1) := by
    rw [hs_v, hn1_v]; exact cfWordVal_lt_succ hα β (k + 1)
  have hprev_s : convDen β (s - 1) < convDen α n := by
    rcases cfWord_succ_of_Q hα hβ hk1 hQk with ⟨_, hbad | ⟨s', _, hpr, _, hTB⟩⟩
    · rw [hTk1] at hbad; cases hbad
    · rcases hTB with hT' | hB'
      · rw [hTk1] at hT'; cases hT'; exact hpr
      · rw [hTk1] at hB'; cases hB'
  have hq_next : convDen α (n + 1) < convDen β (s + 1) := by
    by_contra hle
    have hle' : convDen β (s + 1) ≤ convDen α (n + 1) := not_lt.mp hle
    rcases eq_or_lt_of_le hle' with heq | hlt
    · exact hn1_nb (s + 1) (heq.trans hn1_v)
    · have h1 : cfWordVal α β (k + 1) < convDen β (s + 1) := by
        rw [← hs_v]; exact convDen_lt_succ_of_pos hβ hs1
      have h2 : convDen β (s + 1) < cfWordVal α β (k + 2) := by rw [← hn1_v]; exact hlt
      exact (not_mem_union_between_cfWordVal hα β (k + 1) (convDen β (s + 1)) h1 h2).2
        (s + 1) rfl
  have ha_rec : convDen α (n + 2) = convDen α (n + 1) + convDen α n := by
    rw [convDen_add_two, htail_a (n + 1) (by omega), one_mul]
  have hb_rec : convDen β (s + 1) = convDen β s + convDen β (s - 1) := by
    conv_lhs => rw [show s + 1 = (s - 1) + 2 by omega]
    rw [convDen_add_two, show s - 1 + 2 = s + 1 by omega, htail_b s hsN, one_mul,
      Nat.sub_add_cancel hs1]
  have htq2 : convDen β (s + 1) < convDen α (n + 2) := by omega
  refine ⟨hprev_s, hqs, hsq, hq_next, htq2, ?_⟩
  rcases cfWord_succ_of_Q hα hβ (by omega : 1 ≤ k + 2) hQk2 with
    ⟨_, hQQ | ⟨s', hs'1, hpr', hns', hTB⟩⟩
  · exact absurd ⟨hQk2, hQQ⟩ (hno_QQ (k + 2) (by omega) (n + 1))
  · have hs'_gt : s < s' := by
      have : convDen β s < convDen β s' := hsq.trans hns'
      by_contra hle; exact absurd this (not_lt.mpr (convDen_mono hβ (not_lt.mp hle)))
    have hs'_le : s' ≤ s + 1 := by
      by_contra hgt
      have : convDen β (s + 1) ≤ convDen β (s' - 1) := convDen_mono hβ (by omega)
      omega
    have hs'_eq : s' = s + 1 := by omega
    subst hs'_eq
    rcases hTB with hT3 | hB3
    · exact hT3
    · obtain ⟨ha2_v, hb1_v⟩ := (cfWord_eq_B_iff hα hβ (by omega) (n + 2) (s + 1)).mp hB3
      omega

private lemma tqt_step_to_qtq {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    {N₀ K₀ k n s : ℕ} (hk1 : 1 ≤ k) (hkK : K₀ ≤ k)
    (htail_a : ∀ i, N₀ < i → cfPartQuotNat α (i + 1) = 1)
    (htail_b : ∀ j, N₀ < j → cfPartQuotNat β (j + 1) = 1)
    (hno_TT : ∀ r, K₀ ≤ r → ∀ j, ¬(cfWord α β r = .T j ∧ cfWord α β (r + 1) = .T (j + 1)))
    (hn1 : 1 ≤ n) (hnN : N₀ < n) (hsN : N₀ ≤ s)
    (hTk : cfWord α β k = .T s) (hQk1 : cfWord α β (k + 1) = .Q n)
    (hTk2 : cfWord α β (k + 2) = .T (s + 1)) :
    convDen α (n - 1) < convDen β s ∧ convDen β s < convDen α n ∧
      convDen α n < convDen β (s + 1) ∧ convDen β (s + 1) < convDen α (n + 1) ∧
      convDen α (n + 1) < convDen β (s + 2) ∧ cfWord α β (k + 3) = .Q (n + 1) := by
  have hno_QQ' : ∀ r, K₀ ≤ r → ∀ j, ¬(cfWord β α r = .Q j ∧ cfWord β α (r + 1) = .Q (j + 1)) :=
    fun r hr j ⟨h1, h2⟩ ↦ hno_TT r hr j
      ⟨(cfWord_eq_T_iff_swap hα hβ r j).mpr h1, (cfWord_eq_T_iff_swap hα hβ (r + 1) (j + 1)).mpr h2⟩
  obtain ⟨h1, h2, h3, h4, h5, hQ3⟩ := qtq_step_to_tqt hβ hα hk1 hkK htail_b htail_a hno_QQ'
    hn1 hsN hnN ((cfWord_eq_T_iff_swap hα hβ k s).mp hTk)
    ((cfWord_eq_T_iff_swap hβ hα (k + 1) n).mpr hQk1)
    ((cfWord_eq_T_iff_swap hα hβ (k + 2) (s + 1)).mp hTk2)
  exact ⟨h1, h2, h3, h4, h5, (cfWord_eq_T_iff_swap hβ hα (k + 3) (n + 1)).mp hQ3⟩

private lemma qtq_chain {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    {N₀ K₀ k₀ n₀ s₀ : ℕ} (hk1 : 1 ≤ k₀) (hkK : K₀ ≤ k₀)
    (htail_a : ∀ i, N₀ < i → cfPartQuotNat α (i + 1) = 1)
    (htail_b : ∀ j, N₀ < j → cfPartQuotNat β (j + 1) = 1)
    (hno_QQ : ∀ r, K₀ ≤ r → ∀ j, ¬(cfWord α β r = .Q j ∧ cfWord α β (r + 1) = .Q (j + 1)))
    (hno_TT : ∀ r, K₀ ≤ r → ∀ j, ¬(cfWord α β r = .T j ∧ cfWord α β (r + 1) = .T (j + 1)))
    (hs1 : 1 ≤ s₀) (hnN : N₀ ≤ n₀) (hsN : N₀ < s₀)
    (hQ0 : cfWord α β k₀ = .Q n₀) (hT1 : cfWord α β (k₀ + 1) = .T s₀)
    (hQ2 : cfWord α β (k₀ + 2) = .Q (n₀ + 1)) :
    ∀ m : ℕ,
      cfWord α β (k₀ + 2 * m) = .Q (n₀ + m) ∧
      cfWord α β (k₀ + 2 * m + 1) = .T (s₀ + m) ∧
      cfWord α β (k₀ + 2 * m + 2) = .Q (n₀ + m + 1) ∧
      convDen α (n₀ + m) < convDen β (s₀ + m) ∧
      convDen β (s₀ + m) < convDen α (n₀ + m + 1) ∧
      convDen α (n₀ + m + 1) < convDen β (s₀ + m + 1) := by
  intro m
  induction m with
  | zero =>
    obtain ⟨_, h1, h2, h3, _, _⟩ := qtq_step_to_tqt hα hβ hk1 hkK htail_a htail_b hno_QQ
      hs1 hnN hsN hQ0 hT1 hQ2
    exact ⟨hQ0, hT1, hQ2, h1, h2, h3⟩
  | succ m ih =>
    rcases ih with ⟨hQm, hTm1, hQm2, _⟩
    obtain ⟨_, _, _, _, _, hTm3⟩ := qtq_step_to_tqt hα hβ (by omega) (by omega)
      htail_a htail_b hno_QQ (by omega) (by omega) (by omega) hQm hTm1 hQm2
    obtain ⟨_, _, h1, h2, h3, hQm4⟩ := tqt_step_to_qtq hα hβ (by omega) (by omega)
      htail_a htail_b hno_TT (by omega) (by omega) (by omega) hTm1 hQm2 hTm3
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Nat.mul_succ, Nat.add_assoc] using hQm2
    · simpa [Nat.mul_succ, Nat.add_assoc] using hTm3
    · simpa [Nat.mul_succ, Nat.add_assoc] using hQm4
    · simpa [Nat.add_assoc] using h1
    · simpa [Nat.add_assoc] using h2
    · simpa [Nat.add_assoc] using h3

private lemma qtq_of_BQ {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    {N₀ M₀ K₀ r n s : ℕ} (hr1 : 1 ≤ r) (hrK : K₀ ≤ r)
    (hnM : M₀ ≤ n) (hsM : M₀ ≤ s) (hnN : N₀ < n) (hsN : N₀ < s)
    (htail_a : ∀ i, N₀ < i → cfPartQuotNat α (i + 1) = 1)
    (htail_b : ∀ j, N₀ < j → cfPartQuotNat β (j + 1) = 1)
    (hno_skip_a : ∀ i j, M₀ ≤ i → M₀ ≤ j →
      ¬(convDen α i = convDen β j ∧ convDen α (i + 2) = convDen β (j + 1)))
    (hno_QQ : ∀ k, K₀ ≤ k → ∀ j, ¬(cfWord α β k = .Q j ∧ cfWord α β (k + 1) = .Q (j + 1)))
    (hno_TT : ∀ k, K₀ ≤ k → ∀ j, ¬(cfWord α β k = .T j ∧ cfWord α β (k + 1) = .T (j + 1)))
    (hB : cfWord α β r = .B n s) (hQr1 : cfWord α β (r + 1) = .Q (n + 1)) :
    cfWord α β (r + 2) = .T (s + 1) ∧ cfWord α β (r + 3) = .Q (n + 2) := by
  obtain ⟨_, hn1, hs1, hns_eq, hsucc⟩ := cfWord_succ_of_B hα hβ hr1 hB
  have hqn_lt : convDen α n < convDen α (n + 1) := convDen_lt_succ_of_pos hα hn1
  have hlt : convDen α (n + 1) < convDen β (s + 1) := by
    rcases hsucc with ⟨_, hbad⟩ | ⟨hlt, _⟩ | ⟨_, hbad⟩
    · rw [hQr1] at hbad; cases hbad
    · exact hlt
    · rw [hQr1] at hbad; cases hbad
  have hTr2 : cfWord α β (r + 2) = .T (s + 1) := by
    rcases cfWord_succ_of_Q hα hβ (by omega : 1 ≤ r + 1) hQr1 with
      ⟨_, hQQ | ⟨s', hs'1, hpr', hns', hTB⟩⟩
    · exact absurd ⟨hQr1, hQQ⟩ (hno_QQ (r + 1) (by omega) (n + 1))
    · have hs_lt : convDen β s < convDen β s' := by
        rw [← hns_eq]; exact hqn_lt.trans hns'
      have hs_s1 : s < s' := by
        by_contra hle; exact absurd hs_lt (not_lt.mpr (convDen_mono hβ (not_lt.mp hle)))
      have hs1_le : s' ≤ s + 1 := by
        by_contra hgt
        have : convDen β (s + 1) ≤ convDen β (s' - 1) := convDen_mono hβ (by omega)
        omega
      have hs'_eq : s' = s + 1 := by omega
      subst hs'_eq
      rcases hTB with hT2 | hB2
      · exact hT2
      · obtain ⟨ha2, hb1⟩ := (cfWord_eq_B_iff hα hβ (by omega) (n + 2) (s + 1)).mp hB2
        exact absurd ⟨hns_eq, ha2.trans hb1.symm⟩ (hno_skip_a n s hnM hsM)
  have hQr3 : cfWord α β (r + 3) = .Q (n + 2) := by
    have hb1_rec : convDen β (s + 1) = convDen β s + convDen β (s - 1) := by
      conv_lhs => rw [show s + 1 = (s - 1) + 2 by omega]
      rw [convDen_add_two, show s - 1 + 2 = s + 1 by omega, htail_b s hsN, one_mul,
        Nat.sub_add_cancel hs1]
    have ha2_rec : convDen α (n + 2) = convDen α (n + 1) + convDen α n := by
      rw [convDen_add_two, htail_a (n + 1) (by omega), one_mul]
    have hb2_rec : convDen β (s + 2) = convDen β (s + 1) + convDen β s := by
      rw [convDen_add_two, htail_b (s + 1) (by omega), one_mul]
    have hts_pred : convDen β (s - 1) < convDen β s := by
      by_cases hs2 : 2 ≤ s
      · conv_rhs => rw [show s = (s - 1) + 1 by omega]
        exact convDen_lt_succ_of_pos hβ (by omega)
      · have hs1' : s = 1 := by omega
        have hv2 := two_le_cfWordVal hα β hr1
        have hbv := ((cfWord_eq_B_iff hα hβ hr1 n s).mp hB).2
        rw [hs1', Nat.sub_self, convDen_zero]
        rw [hs1'] at hbv
        omega
    have ht1_lt_qa2 : convDen β (s + 1) < convDen α (n + 2) := by
      rw [hb1_rec, ha2_rec, ← hns_eq]
      have h1 : convDen β (s - 1) < convDen α (n + 1) :=
        hts_pred.trans (hns_eq ▸ hqn_lt)
      omega
    have hqa2_lt_tb2 : convDen α (n + 2) < convDen β (s + 2) := by omega
    have hs1_val := ((cfWord_eq_T_iff hα hβ (by omega) (s + 1)).mp hTr2).1
    rcases cfWord_succ_of_T hα hβ (by omega : 1 ≤ r + 2) hTr2 with
      ⟨_, hTT | ⟨n', hn'1, _, hsn', hQB⟩⟩
    · exact absurd ⟨hTr2, hTT⟩ (hno_TT (r + 2) (by omega) (s + 1))
    · have hn'_val : convDen α n' = cfWordVal α β (r + 3) := by
        rcases hQB with hQ3 | hB3
        · exact ((cfWord_eq_Q_iff hα β (by omega) n').mp hQ3).1
        · exact ((cfWord_eq_B_iff hα hβ (by omega) n' (s + 2)).mp hB3).1
      have hn1_lt : n + 1 < n' := by
        have hlt_a : convDen α (n + 1) < convDen α n' := hlt.trans hsn'
        by_contra hle; exact absurd hlt_a (not_lt.mpr (convDen_mono hα (not_lt.mp hle)))
      have hn'_le : n' ≤ n + 2 := by
        have hqa_le : convDen α n' ≤ convDen α (n + 2) := by
          by_contra hgt
          have h1 : cfWordVal α β (r + 2) < convDen α (n + 2) := by rw [← hs1_val]; exact ht1_lt_qa2
          have h2 : convDen α (n + 2) < cfWordVal α β (r + 3) := by
            rw [← hn'_val]; exact not_le.mp hgt
          exact (not_mem_union_between_cfWordVal hα β (r + 2) (convDen α (n + 2)) h1 h2).1
            (n + 2) rfl
        by_contra hgt
        have := convDen_lt_of_pos_lt hα (by omega : 1 ≤ n + 2) (by omega : n + 2 < n')
        omega
      have hn'_eq : n' = n + 2 := by omega
      subst hn'_eq
      rcases hQB with hQ3 | hB3
      · exact hQ3
      · obtain ⟨ha2, hb2⟩ := (cfWord_eq_B_iff hα hβ (by omega) (n + 2) (s + 2)).mp hB3
        omega
  exact ⟨hTr2, hQr3⟩

private lemma qtq_of_B {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    {N₀ M₀ K₀ r n s : ℕ} (hr1 : 1 ≤ r) (hrK : K₀ ≤ r)
    (hnM : M₀ ≤ n) (hsM : M₀ ≤ s) (hnN : N₀ < n) (hsN : N₀ < s)
    (htail_a : ∀ i, N₀ < i → cfPartQuotNat α (i + 1) = 1)
    (htail_b : ∀ j, N₀ < j → cfPartQuotNat β (j + 1) = 1)
    (hno_conseq : ∀ i j, M₀ ≤ i → M₀ ≤ j →
      ¬(convDen α i = convDen β j ∧ convDen α (i + 1) = convDen β (j + 1)))
    (hno_skip_a : ∀ i j, M₀ ≤ i → M₀ ≤ j →
      ¬(convDen α i = convDen β j ∧ convDen α (i + 2) = convDen β (j + 1)))
    (hno_skip_b : ∀ i j, M₀ ≤ i → M₀ ≤ j →
      ¬(convDen α i = convDen β j ∧ convDen α (i + 1) = convDen β (j + 2)))
    (hno_QQ : ∀ k, K₀ ≤ k → ∀ j, ¬(cfWord α β k = .Q j ∧ cfWord α β (k + 1) = .Q (j + 1)))
    (hno_TT : ∀ k, K₀ ≤ k → ∀ j, ¬(cfWord α β k = .T j ∧ cfWord α β (k + 1) = .T (j + 1)))
    (hB : cfWord α β r = .B n s) :
    ∃ k n' s' : ℕ, r < k ∧ 1 ≤ n' ∧ 1 ≤ s' ∧ n ≤ n' ∧ s ≤ s' ∧
      cfWord α β k = .Q n' ∧ cfWord α β (k + 1) = .T s' ∧ cfWord α β (k + 2) = .Q (n' + 1) := by
  obtain ⟨_, hn1, hs1, hns_eq, hsucc⟩ := cfWord_succ_of_B hα hβ hr1 hB
  rcases hsucc with ⟨h11, _⟩ | ⟨_, hQr1⟩ | ⟨_, hTr1⟩
  · exact absurd ⟨hns_eq, h11⟩ (hno_conseq n s hnM hsM)
  · obtain ⟨hTr2, hQr3⟩ := qtq_of_BQ hα hβ hr1 hrK hnM hsM hnN hsN
      htail_a htail_b hno_skip_a hno_QQ hno_TT hB hQr1
    exact ⟨r + 1, n + 1, s + 1, by omega, by omega, by omega, by omega, by omega, hQr1, hTr2, hQr3⟩
  · have hB' : cfWord β α r = .B s n := by
      obtain ⟨ha, hb⟩ := (cfWord_eq_B_iff hα hβ hr1 n s).mp hB
      rw [cfWordVal_swap hα hβ r] at ha hb
      exact (cfWord_eq_B_iff hβ hα hr1 s n).mpr ⟨hb, ha⟩
    have hno_skip' : ∀ i j, M₀ ≤ i → M₀ ≤ j →
        ¬(convDen β i = convDen α j ∧ convDen β (i + 2) = convDen α (j + 1)) :=
      fun i j hi hj ⟨h1, h2⟩ ↦ hno_skip_b j i hj hi ⟨h1.symm, h2.symm⟩
    have hno_QQ' : ∀ k, K₀ ≤ k → ∀ j, ¬(cfWord β α k = .Q j ∧ cfWord β α (k + 1) = .Q (j + 1)) :=
      fun k hk j ⟨h1, h2⟩ ↦ hno_TT k hk j
        ⟨(cfWord_eq_T_iff_swap hα hβ k j).mpr h1,
         (cfWord_eq_T_iff_swap hα hβ (k + 1) (j + 1)).mpr h2⟩
    have hno_TT' : ∀ k, K₀ ≤ k → ∀ j, ¬(cfWord β α k = .T j ∧ cfWord β α (k + 1) = .T (j + 1)) :=
      fun k hk j ⟨h1, h2⟩ ↦ hno_QQ k hk j
        ⟨(cfWord_eq_T_iff_swap hβ hα k j).mp h1, (cfWord_eq_T_iff_swap hβ hα (k + 1) (j + 1)).mp h2⟩
    obtain ⟨hQ2', hT3'⟩ := qtq_of_BQ hβ hα hr1 hrK hsM hnM hsN hnN
      htail_b htail_a hno_skip' hno_QQ' hno_TT' hB'
      ((cfWord_eq_T_iff_swap hα hβ (r + 1) (s + 1)).mp hTr1)
    have hQr2 := (cfWord_eq_T_iff_swap hβ hα (r + 2) (n + 1)).mp hQ2'
    have hTr3 := (cfWord_eq_T_iff_swap hα hβ (r + 3) (s + 2)).mpr hT3'
    obtain ⟨_, _, _, _, _, hQr4⟩ := tqt_step_to_qtq hα hβ (by omega : 1 ≤ r + 1) (by omega)
      htail_a htail_b hno_TT (by omega) (by omega) (by omega) hTr1 hQr2 hTr3
    exact ⟨r + 2, n + 1, s + 2, by omega, by omega, by omega, by omega, by omega,
      hQr2, hTr3, hQr4⟩

/-- When `a_{n+1} = b_{s+1} = 1` for all indices above `N₀` and consecutive shared-denominator,
skip-one shared-denominator, `QQ`, and `TT` patterns do not occur above `M₀` / `K₀`, the
convergent denominators of `α` and `β` strictly alternate indefinitely above any cutoff `M`:
`q_{n₀+m-1} < t_{s₀+m} < q_{n₀+m} < t_{s₀+m+1}` for all `m : ℕ`. -/
theorem cfWord_eventually_alternating {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    {N₀ M₀ K₀ M : ℕ}
    (htail_a : ∀ n, N₀ < n → cfPartQuotNat α (n + 1) = 1)
    (htail_b : ∀ s, N₀ < s → cfPartQuotNat β (s + 1) = 1)
    (hno_conseq : ∀ n s, M₀ ≤ n → M₀ ≤ s →
      ¬(convDen α n = convDen β s ∧ convDen α (n + 1) = convDen β (s + 1)))
    (hno_skip_a : ∀ n s, M₀ ≤ n → M₀ ≤ s →
      ¬(convDen α n = convDen β s ∧ convDen α (n + 2) = convDen β (s + 1)))
    (hno_skip_b : ∀ n s, M₀ ≤ n → M₀ ≤ s →
      ¬(convDen α n = convDen β s ∧ convDen α (n + 1) = convDen β (s + 2)))
    (hno_QQ : ∀ k, K₀ ≤ k → ∀ n, ¬(cfWord α β k = .Q n ∧ cfWord α β (k + 1) = .Q (n + 1)))
    (hno_TT : ∀ k, K₀ ≤ k → ∀ s, ¬(cfWord α β k = .T s ∧ cfWord α β (k + 1) = .T (s + 1))) :
    ∃ n₀ s₀ : ℕ, M ≤ n₀ ∧ M ≤ s₀ ∧ 1 ≤ n₀ ∧ 1 ≤ s₀ ∧ N₀ + 1 ≤ n₀ ∧ N₀ + 1 ≤ s₀ ∧
      ∀ m : ℕ,
        convDen α (n₀ + m - 1) < convDen β (s₀ + m) ∧
        convDen β (s₀ + m) < convDen α (n₀ + m) ∧
        convDen α (n₀ + m) < convDen β (s₀ + m + 1) := by
  set L := max (max M M₀) (N₀ + 2)
  have hLM : M ≤ L := (le_max_left M M₀).trans (le_max_left _ _)
  have hLM₀ : M₀ ≤ L := (le_max_right M M₀).trans (le_max_left _ _)
  have hLN₀ : N₀ + 2 ≤ L := le_max_right _ _
  obtain ⟨R₀, hR₀⟩ := ((cfWordVal_strictMono hα β).tendsto_atTop.eventually_gt_atTop
    (max (convDen α L) (convDen β L))).exists
  set R := max R₀ (max K₀ 1)
  have hRK : K₀ ≤ R := (le_max_left K₀ 1).trans (le_max_right _ _)
  have hR1 : 1 ≤ R := (le_max_right K₀ 1).trans (le_max_right _ _)
  have hRa : convDen α L < cfWordVal α β R :=
    (le_max_left _ _).trans_lt
      (hR₀.trans_le ((cfWordVal_strictMono hα β).monotone (le_max_left _ _)))
  have hRb : convDen β L < cfWordVal α β R :=
    (le_max_right _ _).trans_lt
      (hR₀.trans_le ((cfWordVal_strictMono hα β).monotone (le_max_left _ _)))
  have hL_lt_a : ∀ {r n}, R ≤ r → convDen α n = cfWordVal α β r → L < n := fun {r n} hr hn ↦ by
    have : convDen α L < convDen α n := hRa.trans_le
      (((cfWordVal_strictMono hα β).monotone hr).trans_eq hn.symm)
    by_contra hle; exact absurd this (not_lt.mpr (convDen_mono hα (not_lt.mp hle)))
  have hL_lt_b : ∀ {r s}, R ≤ r → convDen β s = cfWordVal α β r → L < s := fun {r s} hr hs ↦ by
    have : convDen β L < convDen β s := hRb.trans_le
      (((cfWordVal_strictMono hα β).monotone hr).trans_eq hs.symm)
    by_contra hle; exact absurd this (not_lt.mpr (convDen_mono hβ (not_lt.mp hle)))
  have hQTQ_found : ∃ k n s : ℕ, R ≤ k ∧ L < n ∧ L < s ∧
      cfWord α β k = .Q n ∧ cfWord α β (k + 1) = .T s ∧ cfWord α β (k + 2) = .Q (n + 1) := by
    have hfromB : ∀ {r n s}, R ≤ r → cfWord α β r = .B n s →
        ∃ k n' s' : ℕ, R ≤ k ∧ L < n' ∧ L < s' ∧
          cfWord α β k = .Q n' ∧ cfWord α β (k + 1) = .T s' ∧ cfWord α β (k + 2) = .Q (n' + 1) := by
      intro r n s hr hB
      obtain ⟨ha, hb⟩ := (cfWord_eq_B_iff hα hβ (hR1.trans hr) n s).mp hB
      have hnL := hL_lt_a hr ha
      have hsL := hL_lt_b hr hb
      obtain ⟨k, n', s', hrk, _, _, hnn', hss', h1, h2, h3⟩ := qtq_of_B hα hβ (hR1.trans hr)
        (hRK.trans hr) (hLM₀.trans hnL.le) (hLM₀.trans hsL.le) (by omega) (by omega)
        htail_a htail_b hno_conseq hno_skip_a hno_skip_b hno_QQ hno_TT hB
      exact ⟨k, n', s', by omega, by omega, by omega, h1, h2, h3⟩
    rcases hR_eq : cfWord α β R with ⟨n, s⟩ | ⟨n⟩ | ⟨s⟩
    · exact hfromB le_rfl hR_eq
    · have hnL : L < n := hL_lt_a le_rfl ((cfWord_eq_Q_iff hα β hR1 n).mp hR_eq).1
      rcases cfWord_succ_of_Q hα hβ hR1 hR_eq with ⟨hn1, hQQ | ⟨s, hs1, _, _, hTB⟩⟩
      · exact absurd ⟨hR_eq, hQQ⟩ (hno_QQ R hRK n)
      · rcases hTB with hT1 | hB1
        · obtain ⟨hs_val, _⟩ := (cfWord_eq_T_iff hα hβ (by omega) s).mp hT1
          have hsL : L < s := hL_lt_b (Nat.le_succ R) hs_val
          rcases cfWord_succ_of_T hα hβ (by omega : 1 ≤ R + 1) hT1 with
            ⟨_, hTT | ⟨n', hn'1, _, hsn', hQB⟩⟩
          · exact absurd ⟨hT1, hTT⟩ (hno_TT (R + 1) (by omega) s)
          · rcases hQB with hQ2 | hB2
            · have hn_val := ((cfWord_eq_Q_iff hα β hR1 n).mp hR_eq).1
              have hn'_val := ((cfWord_eq_Q_iff hα β (by omega) n').mp hQ2).1
              have hn_lt : n < n' := by
                have h1 : convDen α n < convDen α n' := by
                  rw [hn_val, hn'_val]
                  exact (cfWordVal_lt_succ hα β R).trans (cfWordVal_lt_succ hα β (R + 1))
                by_contra hle; exact absurd h1 (not_lt.mpr (convDen_mono hα (not_lt.mp hle)))
              have hn'_le : n' ≤ n + 1 := by
                have hqa_le : convDen α n' ≤ convDen α (n + 1) := by
                  by_contra hgt
                  have h1 : cfWordVal α β (R + 1) < convDen α (n + 1) := by
                    have := convDen_lt_succ_of_pos hα hn1
                    rcases lt_trichotomy (convDen α (n + 1)) (convDen β s) with h | he | h
                    · have hcf : convDen α n < convDen α (n + 1) := this
                      rw [hn_val] at hcf; rw [hs_val] at h
                      exact False.elim
                        ((not_mem_union_between_cfWordVal hα β R
                          (convDen α (n + 1)) hcf h).1 (n + 1) rfl)
                    · exact False.elim
                        (((cfWord_eq_T_iff hα hβ (by omega) s).mp hT1).2 (n + 1) (he.trans hs_val))
                    · rwa [hs_val] at h
                  have h2 : convDen α (n + 1) < cfWordVal α β (R + 2) := by
                    rw [← hn'_val]; exact not_le.mp hgt
                  exact (not_mem_union_between_cfWordVal hα β (R + 1) (convDen α (n + 1)) h1 h2).1
                    (n + 1) rfl
                by_contra hgt
                have := convDen_lt_of_pos_lt hα (by omega : 1 ≤ n + 1) (by omega : n + 1 < n')
                omega
              have hn'_eq : n' = n + 1 := by omega
              rw [hn'_eq] at hQ2
              exact ⟨R, n, s, le_rfl, hnL, hsL, hR_eq, hT1, hQ2⟩
            · exact hfromB (by omega) hB2
        · exact hfromB (by omega) hB1
    · have hsL : L < s := hL_lt_b le_rfl ((cfWord_eq_T_iff hα hβ hR1 s).mp hR_eq).1
      rcases cfWord_succ_of_T hα hβ hR1 hR_eq with ⟨hs1, hTT | ⟨n, hn1, _, _, hQB⟩⟩
      · exact absurd ⟨hR_eq, hTT⟩ (hno_TT R hRK s)
      · rcases hQB with hQ1 | hB1
        · obtain ⟨hn_val, _⟩ := (cfWord_eq_Q_iff hα β (by omega) n).mp hQ1
          have hnL : L < n := hL_lt_a (Nat.le_succ R) hn_val
          rcases cfWord_succ_of_Q hα hβ (by omega : 1 ≤ R + 1) hQ1 with
            ⟨_, hQQ | ⟨s', hs'1, _, hns', hTB⟩⟩
          · exact absurd ⟨hQ1, hQQ⟩ (hno_QQ (R + 1) (by omega) n)
          · rcases hTB with hT2 | hB2
            · have hs_val := ((cfWord_eq_T_iff hα hβ hR1 s).mp hR_eq).1
              have hs'_val := ((cfWord_eq_T_iff hα hβ (by omega) s').mp hT2).1
              have hs_lt : s < s' := by
                have h1 : convDen β s < convDen β s' := by
                  rw [hs_val, hs'_val]
                  exact (cfWordVal_lt_succ hα β R).trans (cfWordVal_lt_succ hα β (R + 1))
                by_contra hle; exact absurd h1 (not_lt.mpr (convDen_mono hβ (not_lt.mp hle)))
              have hs'_le : s' ≤ s + 1 := by
                have hqb_le : convDen β s' ≤ convDen β (s + 1) := by
                  by_contra hgt
                  have h1 : cfWordVal α β (R + 1) < convDen β (s + 1) := by
                    have hcb := convDen_lt_succ_of_pos hβ hs1
                    rcases lt_trichotomy (convDen β (s + 1)) (convDen α n) with h | he | h
                    · rw [hs_val] at hcb; rw [hn_val] at h
                      exact False.elim
                        ((not_mem_union_between_cfWordVal hα β R
                          (convDen β (s + 1)) hcb h).2 (s + 1) rfl)
                    · exact False.elim
                        (((cfWord_eq_Q_iff hα β (by omega) n).mp hQ1).2 (s + 1) (he.trans hn_val))
                    · rwa [hn_val] at h
                  have h2 : convDen β (s + 1) < cfWordVal α β (R + 2) := by
                    rw [← hs'_val]; exact not_le.mp hgt
                  exact (not_mem_union_between_cfWordVal hα β (R + 1) (convDen β (s + 1)) h1 h2).2
                    (s + 1) rfl
                by_contra hgt
                have := convDen_lt_of_pos_lt hβ (by omega : 1 ≤ s + 1) (by omega : s + 1 < s')
                omega
              have hs'_eq : s' = s + 1 := by omega
              rw [hs'_eq] at hT2
              obtain ⟨_, _, _, _, _, hQ3⟩ := tqt_step_to_qtq hα hβ hR1 hRK
                htail_a htail_b hno_TT hn1 (by omega) (by omega) hR_eq hQ1 hT2
              exact ⟨R + 1, n, s + 1, by omega, hnL, by omega, hQ1, hT2, hQ3⟩
            · exact hfromB (by omega) hB2
        · exact hfromB (by omega) hB1
  obtain ⟨k, n, s, hkR, hnL, hsL, hQ0, hT1, hQ2⟩ := hQTQ_found
  have hch := qtq_chain hα hβ (hR1.trans hkR) (hRK.trans hkR) htail_a htail_b hno_QQ hno_TT
    (by omega) (by omega) (by omega) hQ0 hT1 hQ2
  refine ⟨n + 1, s, by omega, by omega, by omega, by omega, by omega, by omega, fun m ↦ ?_⟩
  obtain ⟨_, _, _, h1, h2, _⟩ := hch m
  obtain ⟨_, _, _, h3, _, _⟩ := hch (m + 1)
  have h1' : convDen α (n + 1 + m - 1) < convDen β (s + m) := by
    simpa [show n + 1 + m - 1 = n + m by omega] using h1
  have h2' : convDen β (s + m) < convDen α (n + 1 + m) := by
    simpa [Nat.add_right_comm, Nat.add_assoc] using h2
  have h3' : convDen α (n + 1 + m) < convDen β (s + m + 1) := by
    simpa [Nat.add_right_comm, Nat.add_assoc] using h3
  exact ⟨h1', h2', h3'⟩

end EventualAlternation

end Papers.arxiv_2104_03405
