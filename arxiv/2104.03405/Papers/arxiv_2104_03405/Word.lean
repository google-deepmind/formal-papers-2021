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

public import Papers.arxiv_2104_03405.Auxiliary

/-!
# Merged Convergent-Denominator Word `W` for `arXiv:2104.03405v2`

Constructs the infinite word `cfWord α β` over the alphabet `{B^j_i, Q^j, T_i}` encoding the
ordered union $U = D_\alpha \cup D_\beta$ of convergent denominators (Section 3, Case 1.2 and
Section 3, Case 2 of `main.tex`, `arXiv:2104.03405v2`), together
with symmetry, `B`-transition, and gap extraction lemmas under standard Lean axioms.

## Main declarations

- `CfWordLetter`: alphabet `{B^j_i, Q^j, T_i}` with decidable equality.
- `cfWordVal`, `cfWord`: strictly increasing enumeration of $D_\alpha \cup D_\beta$ and the
  infinite word $W$ starting at $B^0_0$.
- `cfWordVal_swap`, `cfWord_eq_T_iff_swap`: symmetry under swapping $\alpha$ and $\beta$.
- `cfWord_succ_of_B`, `cfWord_next_B_gap`: structural transitions and gap decomposition between
  consecutive `B` letters in $W$.
- `case_one_two_gap_of_infinite`: extracts arbitrarily large gaps between `B`-letters.

## Source correspondence

- `main.tex` (`arXiv:2104.03405v2`, Section 3, Case 1.2, L319–390):
  construction of the word $W$ on $D_\alpha \cup D_\beta$ and gap decomposition.

## Formalization Notes

None.
-/

public section

open Filter Dynamics

namespace Papers.arxiv_2104_03405

/-! ### Alphabet and Ordered Union Enumeration -/

section WordDef

/-- Alphabet of the infinite word `W` on `D_α ∪ D_β`:
`B j i` when a value ≥ 1 belongs to both `D_α` (at index `j`) and `D_β` (at index `i`),
`Q j` when it belongs only to `D_α`, and `T i` when it belongs only to `D_β`. -/
inductive CfWordLetter : Type where
  | B (j i : ℕ) : CfWordLetter
  | Q (j : ℕ) : CfWordLetter
  | T (i : ℕ) : CfWordLetter
  deriving DecidableEq

private lemma exists_next_convDen {α : ℝ} (hα : Irrational α) (β : ℝ) (m : ℕ) :
    ∃ v : ℕ, m < v ∧ ((∃ j : ℕ, convDen α j = v) ∨ (∃ i : ℕ, convDen β i = v)) := by
  obtain ⟨n, hn⟩ := ((tendsto_convDen hα).eventually_gt_atTop m).exists
  exact ⟨convDen α n, hn, Or.inl ⟨n, rfl⟩⟩

/-- Strictly increasing enumeration `cfWordVal α β` of `D_α ∪ D_β`, starting at `1` (`k = 0`). -/
noncomputable def cfWordVal (α β : ℝ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => by
    classical
    exact
      if h : ∃ v : ℕ, cfWordVal α β k < v ∧
          ((∃ j : ℕ, convDen α j = v) ∨ (∃ i : ℕ, convDen β i = v))
        then Nat.find h else cfWordVal α β k + 1

/-- Base value `cfWordVal α β 0 = 1`. -/
@[simp, grind =]
theorem cfWordVal_zero (α β : ℝ) : cfWordVal α β 0 = 1 := by rfl

/-- Strict increase `cfWordVal α β k < cfWordVal α β (k + 1)` for irrational `α`. -/
theorem cfWordVal_lt_succ {α : ℝ} (hα : Irrational α) (β : ℝ) (k : ℕ) :
    cfWordVal α β k < cfWordVal α β (k + 1) := by
  classical
  have hex := exists_next_convDen hα β (cfWordVal α β k)
  rw [cfWordVal.eq_2, dite_eq_left hex]
  exact (Nat.find_spec hex).1

/-- Strict monotonicity of `cfWordVal α β` for irrational `α`. -/
theorem cfWordVal_strictMono {α : ℝ} (hα : Irrational α) (β : ℝ) :
    StrictMono (cfWordVal α β) :=
  strictMono_nat_of_lt_succ (cfWordVal_lt_succ hα β)

/-- Every `cfWordVal α β k` (`k ≥ 1`) is at least `2`. -/
theorem two_le_cfWordVal {α : ℝ} (hα : Irrational α) (β : ℝ)
    {k : ℕ} (hk : 1 ≤ k) : 2 ≤ cfWordVal α β k := by
  have hlt := cfWordVal_strictMono hα β (show 0 < k by omega)
  rw [cfWordVal_zero] at hlt
  omega

/-- Every value `cfWordVal α β k` belongs to `D_α ∪ D_β`. -/
theorem cfWordVal_mem_union {α : ℝ} (hα : Irrational α) (β : ℝ) (k : ℕ) :
    (∃ j, convDen α j = cfWordVal α β k) ∨ (∃ i, convDen β i = cfWordVal α β k) := by
  classical
  cases k with
  | zero => exact Or.inl ⟨0, by simp⟩
  | succ m =>
    have hex := exists_next_convDen hα β (cfWordVal α β m)
    rw [cfWordVal.eq_2, dite_eq_left hex]
    exact (Nat.find_spec hex).2

/-- Minimality: no value strictly between `cfWordVal α β k` and `cfWordVal α β (k + 1)` lies
in `D_α ∪ D_β`. -/
theorem not_mem_union_between_cfWordVal {α : ℝ} (hα : Irrational α) (β : ℝ)
    (k v : ℕ) (hlo : cfWordVal α β k < v) (hhi : v < cfWordVal α β (k + 1)) :
    (∀ j, convDen α j ≠ v) ∧ (∀ i, convDen β i ≠ v) := by
  classical
  have hex := exists_next_convDen hα β (cfWordVal α β k)
  rw [cfWordVal.eq_2, dite_eq_left hex] at hhi
  have hnot := Nat.find_min hex hhi
  exact ⟨fun j hj ↦ hnot ⟨hlo, Or.inl ⟨j, hj⟩⟩, fun i hi ↦ hnot ⟨hlo, Or.inr ⟨i, hi⟩⟩⟩

/-- Surjectivity: every convergent denominator `convDen α j` equals `cfWordVal α β k` for some
`k`. -/
theorem exists_cfWordVal_eq_convDen_left {α : ℝ} (hα : Irrational α) (β : ℝ)
    (j : ℕ) : ∃ k : ℕ, cfWordVal α β k = convDen α j := by
  classical
  have hex : ∃ m : ℕ, convDen α j < cfWordVal α β m := by
    obtain ⟨m, hm⟩ :=
      ((cfWordVal_strictMono hα β).tendsto_atTop.eventually_gt_atTop (convDen α j)).exists
    exact ⟨m, hm⟩
  have hm0 : Nat.find hex ≠ 0 := fun h0 ↦ by
    have hs := Nat.find_spec hex
    rw [h0, cfWordVal_zero] at hs
    have := one_le_convDen hα j
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hle : cfWordVal α β k ≤ convDen α j := by
    by_contra hlt
    exact Nat.find_min hex (hk ▸ Nat.lt_succ_self k) (not_le.mp hlt)
  have hgt : convDen α j < cfWordVal α β (k + 1) := by
    have hk' : Nat.find hex = k + 1 := hk
    exact hk' ▸ Nat.find_spec hex
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact ⟨k, heq⟩
  · exfalso
    exact (not_mem_union_between_cfWordVal hα β k (convDen α j) hlt hgt).1 j rfl

/-- Surjectivity: every convergent denominator `convDen β i` equals `cfWordVal α β k` for some
`k`. -/
theorem exists_cfWordVal_eq_convDen_right {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (i : ℕ) : ∃ k : ℕ, cfWordVal α β k = convDen β i := by
  classical
  have hex : ∃ m : ℕ, convDen β i < cfWordVal α β m := by
    obtain ⟨m, hm⟩ :=
      ((cfWordVal_strictMono hα β).tendsto_atTop.eventually_gt_atTop (convDen β i)).exists
    exact ⟨m, hm⟩
  have hm0 : Nat.find hex ≠ 0 := fun h0 ↦ by
    have hs := Nat.find_spec hex
    rw [h0, cfWordVal_zero] at hs
    have := one_le_convDen hβ i
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hle : cfWordVal α β k ≤ convDen β i := by
    by_contra hlt
    exact Nat.find_min hex (hk ▸ Nat.lt_succ_self k) (not_le.mp hlt)
  have hgt : convDen β i < cfWordVal α β (k + 1) := by
    have hk' : Nat.find hex = k + 1 := hk
    exact hk' ▸ Nat.find_spec hex
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact ⟨k, heq⟩
  · exfalso
    exact (not_mem_union_between_cfWordVal hα β k (convDen β i) hlt hgt).2 i rfl

/-- Symmetry `cfWordVal α β k = cfWordVal β α k` for irrational `α, β`. -/
theorem cfWordVal_swap {α β : ℝ} (hα : Irrational α) (hβ : Irrational β) (k : ℕ) :
    cfWordVal α β k = cfWordVal β α k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have h1 : cfWordVal α β (m + 1) ≤ cfWordVal β α (m + 1) := by
      by_contra hlt
      have hgt : cfWordVal β α (m + 1) < cfWordVal α β (m + 1) := Nat.lt_of_not_ge hlt
      have hlo : cfWordVal α β m < cfWordVal β α (m + 1) := by
        rw [ih]; exact cfWordVal_lt_succ hβ α m
      have hnot := not_mem_union_between_cfWordVal hα β m (cfWordVal β α (m + 1)) hlo hgt
      rcases cfWordVal_mem_union hβ α (m + 1) with ⟨j, hj⟩ | ⟨i, hi⟩
      · exact hnot.2 j hj
      · exact hnot.1 i hi
    have h2 : cfWordVal β α (m + 1) ≤ cfWordVal α β (m + 1) := by
      by_contra hlt
      have hgt : cfWordVal α β (m + 1) < cfWordVal β α (m + 1) := Nat.lt_of_not_ge hlt
      have hlo : cfWordVal β α m < cfWordVal α β (m + 1) := by
        rw [← ih]; exact cfWordVal_lt_succ hα β m
      have hnot := not_mem_union_between_cfWordVal hβ α m (cfWordVal α β (m + 1)) hlo hgt
      rcases cfWordVal_mem_union hα β (m + 1) with ⟨j, hj⟩ | ⟨i, hi⟩
      · exact hnot.2 j hj
      · exact hnot.1 i hi
    exact le_antisymm h1 h2

/-- Infinite word `W` on `{B^j_i, Q^j, T_i}` starting with `B^0_0` at `k = 0`. -/
noncomputable def cfWord (α β : ℝ) : ℕ → CfWordLetter
  | 0 => .B 0 0
  | k + 1 => by
    classical
    let v := cfWordVal α β (k + 1)
    exact
      if hαv : ∃ j : ℕ, convDen α j = v then
        if hβv : ∃ i : ℕ, convDen β i = v then
          .B (Classical.choose hαv) (Classical.choose hβv)
        else .Q (Classical.choose hαv)
      else
        if hβv : ∃ i : ℕ, convDen β i = v then .T (Classical.choose hβv)
        else .B 0 0

/-- Initial letter `cfWord α β 0 = B 0 0`. -/
@[simp, grind =]
theorem cfWord_zero (α β : ℝ) : cfWord α β 0 = .B 0 0 := by rfl

private lemma choose_convDen_eq {ξ : ℝ} (hξ : Irrational ξ) {v : ℕ} (hv : 2 ≤ v)
    (h : ∃ n : ℕ, convDen ξ n = v) {n : ℕ} (hn : convDen ξ n = v) :
    Classical.choose h = n := by
  set m := Classical.choose h
  have hm_eq : convDen ξ m = v := Classical.choose_spec h
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hm_z : m = 0 := by omega
    rw [hm_z, convDen_zero] at hm_eq
    omega
  have hn1 : 1 ≤ n := by
    by_contra hn0
    have hn_z : n = 0 := by omega
    rw [hn_z, convDen_zero] at hn
    omega
  exact convDen_inj_of_pos hξ hm1 hn1 (hm_eq.trans hn.symm)

/-- Characterization of `cfWord α β k = .B n s` for `k ≥ 1`. -/
theorem cfWord_eq_B_iff {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    {k : ℕ} (hk : 1 ≤ k) (n s : ℕ) :
    cfWord α β k = .B n s ↔ convDen α n = cfWordVal α β k ∧ convDen β s = cfWordVal α β k := by
  classical
  rcases k with _ | m
  · omega
  · have hv2 : 2 ≤ cfWordVal α β (m + 1) := two_le_cfWordVal hα β hk
    constructor
    · intro hB
      by_cases hαv : ∃ j : ℕ, convDen α j = cfWordVal α β (m + 1)
      · by_cases hβv : ∃ i : ℕ, convDen β i = cfWordVal α β (m + 1)
        · simp only [cfWord, hαv, hβv, ↓reduceDIte] at hB
          injection hB with hn hs
          exact ⟨hn ▸ Classical.choose_spec hαv, hs ▸ Classical.choose_spec hβv⟩
        · simp only [cfWord, hαv, hβv, ↓reduceDIte] at hB; cases hB
      · by_cases hβv : ∃ i : ℕ, convDen β i = cfWordVal α β (m + 1)
        · simp only [cfWord, hαv, hβv, ↓reduceDIte] at hB; cases hB
        · exfalso
          rcases cfWordVal_mem_union hα β (m + 1) with h | h
          · exact hαv h
          · exact hβv h
    · rintro ⟨hn, hs⟩
      have hαv : ∃ j : ℕ, convDen α j = cfWordVal α β (m + 1) := ⟨n, hn⟩
      have hβv : ∃ i : ℕ, convDen β i = cfWordVal α β (m + 1) := ⟨s, hs⟩
      simp only [cfWord, hαv, hβv, ↓reduceDIte]
      congr 1
      · exact choose_convDen_eq hα hv2 hαv hn
      · exact choose_convDen_eq hβ hv2 hβv hs

/-- Characterization of `cfWord α β k = .Q n` for `k ≥ 1`. -/
theorem cfWord_eq_Q_iff {α : ℝ} (hα : Irrational α) (β : ℝ)
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    cfWord α β k = .Q n ↔
      convDen α n = cfWordVal α β k ∧ ∀ i : ℕ, convDen β i ≠ cfWordVal α β k := by
  classical
  rcases k with _ | m
  · omega
  · have hv2 : 2 ≤ cfWordVal α β (m + 1) := two_le_cfWordVal hα β hk
    constructor
    · intro hQ
      by_cases hαv : ∃ j : ℕ, convDen α j = cfWordVal α β (m + 1)
      · by_cases hβv : ∃ i : ℕ, convDen β i = cfWordVal α β (m + 1)
        · simp only [cfWord, hαv, hβv, ↓reduceDIte] at hQ; cases hQ
        · simp only [cfWord, hαv, hβv, ↓reduceDIte] at hQ
          injection hQ with hn
          exact ⟨hn ▸ Classical.choose_spec hαv, fun i hi ↦ hβv ⟨i, hi⟩⟩
      · by_cases hβv : ∃ i : ℕ, convDen β i = cfWordVal α β (m + 1)
        · simp only [cfWord, hαv, hβv, ↓reduceDIte] at hQ; cases hQ
        · simp only [cfWord, hαv, hβv, ↓reduceDIte] at hQ; cases hQ
    · rintro ⟨hn, hnot⟩
      have hαv : ∃ j : ℕ, convDen α j = cfWordVal α β (m + 1) := ⟨n, hn⟩
      have hβv : ¬∃ i : ℕ, convDen β i = cfWordVal α β (m + 1) := fun ⟨i, hi⟩ ↦ hnot i hi
      simp only [cfWord, hαv, hβv, ↓reduceDIte]
      congr 1
      exact choose_convDen_eq hα hv2 hαv hn

/-- Characterization of `cfWord α β k = .T s` for `k ≥ 1`. -/
theorem cfWord_eq_T_iff {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    cfWord α β k = .T s ↔
      convDen β s = cfWordVal α β k ∧ ∀ j : ℕ, convDen α j ≠ cfWordVal α β k := by
  classical
  rcases k with _ | m
  · omega
  · have hv2 : 2 ≤ cfWordVal α β (m + 1) := two_le_cfWordVal hα β hk
    constructor
    · intro hT
      by_cases hαv : ∃ j : ℕ, convDen α j = cfWordVal α β (m + 1)
      · by_cases hβv : ∃ i : ℕ, convDen β i = cfWordVal α β (m + 1)
        · simp only [cfWord, hαv, hβv, ↓reduceDIte] at hT; cases hT
        · simp only [cfWord, hαv, hβv, ↓reduceDIte] at hT; cases hT
      · by_cases hβv : ∃ i : ℕ, convDen β i = cfWordVal α β (m + 1)
        · simp only [cfWord, hαv, hβv, ↓reduceDIte] at hT
          injection hT with hs
          exact ⟨hs ▸ Classical.choose_spec hβv, fun j hj ↦ hαv ⟨j, hj⟩⟩
        · simp only [cfWord, hαv, hβv, ↓reduceDIte] at hT; cases hT
    · rintro ⟨hs, hnot⟩
      have hαv : ¬∃ j : ℕ, convDen α j = cfWordVal α β (m + 1) := fun ⟨j, hj⟩ ↦ hnot j hj
      have hβv : ∃ i : ℕ, convDen β i = cfWordVal α β (m + 1) := ⟨s, hs⟩
      simp only [cfWord, hαv, hβv, ↓reduceDIte]
      congr 1
      exact choose_convDen_eq hβ hv2 hβv hs

/-- Symmetry of `.T` vs `.Q` letters under swapping `α` and `β`. -/
theorem cfWord_eq_T_iff_swap {α β : ℝ} (hα : Irrational α) (hβ : Irrational β) (k s : ℕ) :
    cfWord α β k = .T s ↔ cfWord β α k = .Q s := by
  cases k with
  | zero => simp
  | succ m =>
    rw [cfWord_eq_T_iff hα hβ (by omega) s, cfWord_eq_Q_iff hβ α (by omega) s,
      cfWordVal_swap hα hβ (m + 1)]

/-- Any letter `cfWord α β k` (`k ≥ 1`) with `convDen α n = convDen β s = cfWordVal α β k`
yields `cfWord α β k = .B n s` and `1 ≤ n, 1 ≤ s`. -/
theorem cfWord_exists_B_of_eq {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    {n s : ℕ} (h2 : 2 ≤ convDen α n) (heq : convDen α n = convDen β s) :
    ∃ k : ℕ, 1 ≤ k ∧ cfWord α β k = .B n s := by
  obtain ⟨k, hk_eq⟩ := exists_cfWordVal_eq_convDen_left hα β n
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_z : k = 0 := by omega
    rw [hk_z, cfWordVal_zero] at hk_eq
    omega
  exact ⟨k, hk1, (cfWord_eq_B_iff hα hβ hk1 n s).mpr ⟨hk_eq.symm, heq.symm.trans hk_eq.symm⟩⟩

end WordDef

/-! ### Structural Transitions and Gap Extraction -/

section Transitions

/-- For `1 ≤ k`, `cfWord α β k = .B n s` determines the next letter `cfWord α β (k + 1)`
and advances the convergent index in `α` and/or `β` by `+1`. -/
theorem cfWord_succ_of_B {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    {k n s : ℕ} (hk : 1 ≤ k) (hB : cfWord α β k = .B n s) :
    2 ≤ convDen α n ∧ 1 ≤ n ∧ 1 ≤ s ∧ convDen α n = convDen β s ∧
      ((convDen α (n + 1) = convDen β (s + 1) ∧ cfWord α β (k + 1) = .B (n + 1) (s + 1)) ∨
       (convDen α (n + 1) < convDen β (s + 1) ∧ cfWord α β (k + 1) = .Q (n + 1)) ∨
       (convDen β (s + 1) < convDen α (n + 1) ∧ cfWord α β (k + 1) = .T (s + 1))) := by
  obtain ⟨hnv, hsv⟩ := (cfWord_eq_B_iff hα hβ hk n s).mp hB
  have hv2 := two_le_cfWordVal hα β hk
  have hn1 : 1 ≤ n := by
    by_contra h0; have : n = 0 := by omega
    rw [this, convDen_zero] at hnv; omega
  have hs1 : 1 ≤ s := by
    by_contra h0; have : s = 0 := by omega
    rw [this, convDen_zero] at hsv; omega
  refine ⟨hnv.symm ▸ hv2, hn1, hs1, hnv.trans hsv.symm, ?_⟩
  have hna : cfWordVal α β k < convDen α (n + 1) := by
    rw [← hnv]; exact convDen_lt_succ_of_pos hα hn1
  have hsb : cfWordVal α β k < convDen β (s + 1) := by
    rw [← hsv]; exact convDen_lt_succ_of_pos hβ hs1
  have hnext_le : cfWordVal α β (k + 1) ≤ min (convDen α (n + 1)) (convDen β (s + 1)) := by
    by_contra hgt
    have h1 : min (convDen α (n + 1)) (convDen β (s + 1)) < cfWordVal α β (k + 1) := not_le.mp hgt
    rcases min_cases (convDen α (n + 1)) (convDen β (s + 1)) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm] at h1
      exact (not_mem_union_between_cfWordVal hα β k (convDen α (n + 1)) hna h1).1 (n + 1) rfl
    · rw [hm] at h1
      exact (not_mem_union_between_cfWordVal hα β k (convDen β (s + 1)) hsb h1).2 (s + 1) rfl
  have hval_mem : ∀ j, convDen α j = cfWordVal α β (k + 1) → j = n + 1 := fun j hj ↦ by
    have hj_gt : convDen α n < convDen α j := by
      rw [hnv, hj]; exact cfWordVal_lt_succ hα β k
    have hj_le : convDen α j ≤ convDen α (n + 1) := by
      rw [hj]; exact hnext_le.trans (min_le_left _ _)
    have hnj : n < j := by
      by_contra hle
      exact absurd hj_gt (not_lt.mpr (convDen_mono hα (not_lt.mp hle)))
    have hjn1 : j ≤ n + 1 := by
      by_contra hgt
      have := convDen_lt_of_pos_lt hα (show 1 ≤ n + 1 by omega) (by omega : n + 1 < j)
      omega
    omega
  have hval_mem_b : ∀ i, convDen β i = cfWordVal α β (k + 1) → i = s + 1 := fun i hi ↦ by
    have hi_gt : convDen β s < convDen β i := by
      rw [hsv, hi]; exact cfWordVal_lt_succ hα β k
    have hi_le : convDen β i ≤ convDen β (s + 1) := by
      rw [hi]; exact hnext_le.trans (min_le_right _ _)
    have hsi : s < i := by
      by_contra hle
      exact absurd hi_gt (not_lt.mpr (convDen_mono hβ (not_lt.mp hle)))
    have his1 : i ≤ s + 1 := by
      by_contra hgt
      have := convDen_lt_of_pos_lt hβ (show 1 ≤ s + 1 by omega) (by omega : s + 1 < i)
      omega
    omega
  rcases lt_trichotomy (convDen α (n + 1)) (convDen β (s + 1)) with hlt | heq | hgt
  · right; left
    have hmin : cfWordVal α β (k + 1) = convDen α (n + 1) := by
      have hle : cfWordVal α β (k + 1) ≤ convDen α (n + 1) := hnext_le.trans (min_le_left _ _)
      rcases cfWordVal_mem_union hα β (k + 1) with ⟨j, hj⟩ | ⟨i, hi⟩
      · rw [← hj, hval_mem j hj]
      · rw [← hi, hval_mem_b i hi] at hle; omega
    refine ⟨hlt, (cfWord_eq_Q_iff hα β (by omega) (n + 1)).mpr ⟨hmin.symm, fun i hi ↦ ?_⟩⟩
    rw [hmin] at hi
    rw [hval_mem_b i (hi.trans hmin.symm)] at hi
    omega
  · left
    have hmin : cfWordVal α β (k + 1) = convDen α (n + 1) := by
      have hle : cfWordVal α β (k + 1) ≤ convDen α (n + 1) := hnext_le.trans (min_le_left _ _)
      rcases cfWordVal_mem_union hα β (k + 1) with ⟨j, hj⟩ | ⟨i, hi⟩
      · rw [← hj, hval_mem j hj]
      · rw [← hi, hval_mem_b i hi, ← heq]
    exact ⟨heq, (cfWord_eq_B_iff hα hβ (by omega) (n + 1) (s + 1)).mpr
      ⟨hmin.symm, heq.symm.trans hmin.symm⟩⟩
  · right; right
    have hmin : cfWordVal α β (k + 1) = convDen β (s + 1) := by
      have hle : cfWordVal α β (k + 1) ≤ convDen β (s + 1) := hnext_le.trans (min_le_right _ _)
      rcases cfWordVal_mem_union hα β (k + 1) with ⟨j, hj⟩ | ⟨i, hi⟩
      · rw [← hj, hval_mem j hj] at hle; omega
      · rw [← hi, hval_mem_b i hi]
    refine ⟨hgt, (cfWord_eq_T_iff hα hβ (by omega) (s + 1)).mpr ⟨hmin.symm, fun j hj ↦ ?_⟩⟩
    rw [hmin] at hj
    rw [hval_mem j (hj.trans hmin.symm)] at hj
    omega

/-- Between a letter `cfWord α β k = .B n s` (`1 ≤ k`) and the next letter `cfWord α β p = .B n' s'`
(`k < p`, with no `.B` strictly in between), every intermediate letter is `.Q` or `.T` and the
indices advance cumulatively to `n' = n + u + 1` and `s' = s + v + 1`. -/
theorem cfWord_next_B_gap {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    {k p n s n' s' : ℕ} (hk : 1 ≤ k) (hkp : k < p)
    (hBk : cfWord α β k = .B n s) (hBp : cfWord α β p = .B n' s')
    (hnoB : ∀ r, k < r → r < p → ∀ j i, cfWord α β r ≠ .B j i) :
    ∃ u v : ℕ, n' = n + u + 1 ∧ s' = s + v + 1 ∧
      (∀ i, 1 ≤ i → i ≤ u → ∃ r, k < r ∧ r < p ∧ cfWord α β r = .Q (n + i)) ∧
      (∀ j, 1 ≤ j → j ≤ v → ∃ r, k < r ∧ r < p ∧ cfWord α β r = .T (s + j)) ∧
      (u = 0 ∨ convDen β s < convDen α (n + 1)) ∧
      (v = 0 ∨ convDen α n < convDen β (s + 1)) := by
  obtain ⟨hnv, hsv⟩ := (cfWord_eq_B_iff hα hβ hk n s).mp hBk
  obtain ⟨hn'v, hs'v⟩ := (cfWord_eq_B_iff hα hβ (by omega) n' s').mp hBp
  have hv2 := two_le_cfWordVal hα β hk
  have hn1 : 1 ≤ n := by
    by_contra h0; have : n = 0 := by omega
    rw [this, convDen_zero] at hnv; omega
  have hs1 : 1 ≤ s := by
    by_contra h0; have : s = 0 := by omega
    rw [this, convDen_zero] at hsv; omega
  have hn_lt : n < n' := by
    have : convDen α n < convDen α n' := by
      rw [hnv, hn'v]; exact cfWordVal_strictMono hα β hkp
    by_contra hle; exact absurd this (not_lt.mpr (convDen_mono hα (not_lt.mp hle)))
  have hs_lt : s < s' := by
    have : convDen β s < convDen β s' := by
      rw [hsv, hs'v]; exact cfWordVal_strictMono hα β hkp
    by_contra hle; exact absurd this (not_lt.mpr (convDen_mono hβ (not_lt.mp hle)))
  refine ⟨n' - n - 1, s' - s - 1, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro i hi1 hiu
    obtain ⟨r, hr⟩ := exists_cfWordVal_eq_convDen_left hα β (n + i)
    have hr1 : 1 ≤ r := by
      by_contra hr0; have : r = 0 := by omega
      have h2 := convDen_lt_of_pos_lt hα hn1 (by omega : n < n + i)
      rw [this, cfWordVal_zero] at hr; omega
    have hkr : k < r := by
      have : cfWordVal α β k < cfWordVal α β r := by
        rw [← hnv, hr]; exact convDen_lt_of_pos_lt hα hn1 (by omega)
      by_contra hle
      exact absurd this (not_lt.mpr ((cfWordVal_strictMono hα β).monotone (not_lt.mp hle)))
    have hrp : r < p := by
      have : cfWordVal α β r < cfWordVal α β p := by
        rw [hr, ← hn'v]; exact convDen_lt_of_pos_lt hα (by omega : 1 ≤ n + i) (by omega)
      by_contra hle
      exact absurd this (not_lt.mpr ((cfWordVal_strictMono hα β).monotone (not_lt.mp hle)))
    have hnot_b : ∀ l, convDen β l ≠ cfWordVal α β r := fun l hl ↦ by
      have hl_b := (cfWord_eq_B_iff hα hβ hr1 (n + i) l).mpr ⟨hr.symm, hl⟩
      exact hnoB r hkr hrp (n + i) l hl_b
    exact ⟨r, hkr, hrp, (cfWord_eq_Q_iff hα β hr1 (n + i)).mpr ⟨hr.symm, hnot_b⟩⟩
  · intro j hj1 hjv
    obtain ⟨r, hr⟩ := exists_cfWordVal_eq_convDen_right hα hβ (s + j)
    have hr1 : 1 ≤ r := by
      by_contra hr0; have : r = 0 := by omega
      have h2 := convDen_lt_of_pos_lt hβ hs1 (by omega : s < s + j)
      rw [this, cfWordVal_zero] at hr; omega
    have hkr : k < r := by
      have : cfWordVal α β k < cfWordVal α β r := by
        rw [← hsv, hr]; exact convDen_lt_of_pos_lt hβ hs1 (by omega)
      by_contra hle
      exact absurd this (not_lt.mpr ((cfWordVal_strictMono hα β).monotone (not_lt.mp hle)))
    have hrp : r < p := by
      have : cfWordVal α β r < cfWordVal α β p := by
        rw [hr, ← hs'v]; exact convDen_lt_of_pos_lt hβ (by omega : 1 ≤ s + j) (by omega)
      by_contra hle
      exact absurd this (not_lt.mpr ((cfWordVal_strictMono hα β).monotone (not_lt.mp hle)))
    have hnot_a : ∀ l, convDen α l ≠ cfWordVal α β r := fun l hl ↦ by
      have hl_b := (cfWord_eq_B_iff hα hβ hr1 l (s + j)).mpr ⟨hl, hr.symm⟩
      exact hnoB r hkr hrp l (s + j) hl_b
    exact ⟨r, hkr, hrp, (cfWord_eq_T_iff hα hβ hr1 (s + j)).mpr ⟨hr.symm, hnot_a⟩⟩
  · by_cases hu : n' - n - 1 = 0
    · exact Or.inl hu
    · right; rw [hsv, ← hnv]; exact convDen_lt_succ_of_pos hα hn1
  · by_cases hv : s' - s - 1 = 0
    · exact Or.inl hv
    · right; rw [hnv, ← hsv]; exact convDen_lt_succ_of_pos hβ hs1

/-- Gap extraction between consecutive shared-denominator letters: given infinitely many
`a_{n+1} ≥ 2`, shared-denominator matching for partial quotients `≥ 2` above `N`, and finite
cutoffs avoiding `B_n^s B_{n+1}^{s+1}`, `B_n^s Q^{n+1} B_{n+2}^{s+1}`, and
`B_n^s T_{s+1} B_{n+1}^{s+2}`, there exist `n, s ≥ M` (`n, s > N`) and `u, v` realizing one of
`v = 0 ∧ 2 ≤ u`, `u = 0 ∧ 2 ≤ v`, or `1 ≤ u ∧ 1 ≤ v ∧ q_{n+1} ≠ t_{s+1}`. -/
theorem case_one_two_gap_of_infinite {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    {N M : ℕ}
    (h12_a : ∀ n, N < n → 2 ≤ cfPartQuotNat α (n + 1) → ∃ s, convDen α n = convDen β s)
    (h12_b : ∀ m, N < m → 2 ≤ cfPartQuotNat β (m + 1) → ∃ r, convDen β m = convDen α r)
    (hinf_a : ∀ K, ∃ n, K ≤ n ∧ 2 ≤ cfPartQuotNat α (n + 1))
    (hno_conseq : ∀ n s, M ≤ n → M ≤ s →
      ¬(convDen α n = convDen β s ∧ convDen α (n + 1) = convDen β (s + 1)))
    (hno_skip_a : ∀ n s, M ≤ n → M ≤ s →
      ¬(convDen α n = convDen β s ∧ convDen α (n + 2) = convDen β (s + 1)))
    (hno_skip_b : ∀ n s, M ≤ n → M ≤ s →
      ¬(convDen α n = convDen β s ∧ convDen α (n + 1) = convDen β (s + 2))) :
    ∃ n s u v : ℕ, M ≤ n ∧ M ≤ s ∧ N < n ∧ N < s ∧ 2 ≤ cfPartQuotNat α (n + 1) ∧
      convDen α n = convDen β s ∧
      convDen α (n + u + 1) = convDen β (s + v + 1) ∧
      (∀ i, 1 ≤ i → i ≤ u → cfPartQuotNat α (n + 1 + i) = 1) ∧
      (∀ j, 1 ≤ j → j ≤ v → cfPartQuotNat β (s + 1 + j) = 1) ∧
      ((v = 0 ∧ 2 ≤ u ∧ convDen β (s + 1) = convDen α (n + u + 1)) ∨
       (u = 0 ∧ 2 ≤ v ∧ convDen α (n + 1) = convDen β (s + v + 1)) ∨
       (1 ≤ u ∧ 1 ≤ v ∧ convDen α (n + 1) ≠ convDen β (s + 1))) := by
  classical
  obtain ⟨s₀, hs₀⟩ := ((tendsto_convDen hα).eventually_gt_atTop (convDen β (max N M))).exists
  obtain ⟨n, hn_big, ha_ge2⟩ := hinf_a (max (max N M) s₀ + 2)
  have hn_base : max N M + 2 ≤ n :=
    (Nat.add_le_add_right (le_max_left (max N M) s₀) 2).trans hn_big
  have hs₀_le : s₀ ≤ n := (le_max_right (max N M) s₀).trans (by omega)
  have hMn : M ≤ n := (le_max_right N M).trans (by omega)
  have hNn : N < n := lt_of_le_of_lt (le_max_left N M) (by omega)
  obtain ⟨s, hns_eq⟩ := h12_a n hNn ha_ge2
  have hqn_gt : convDen β (max N M) < convDen α n := lt_of_lt_of_le hs₀ (convDen_mono hα hs₀_le)
  have hmax_lt_s : max N M < s := by
    by_contra hle
    have := convDen_mono hβ (not_lt.mp hle)
    omega
  have hMs : M ≤ s := (le_max_right N M).trans hmax_lt_s.le
  have hNs : N < s := lt_of_le_of_lt (le_max_left N M) hmax_lt_s
  have h2_qn : 2 ≤ convDen α n := by
    have := convDen_lt_of_pos_lt hα (by omega : 1 ≤ 1) (by omega : 1 < n)
    have := one_le_convDen hα 1
    omega
  obtain ⟨k, hk1, hBk⟩ := cfWord_exists_B_of_eq hα hβ h2_qn hns_eq
  obtain ⟨n₂, hn₂_big, ha₂⟩ := hinf_a (n + 1)
  obtain ⟨s₂, hns₂_eq⟩ := h12_a n₂ (by omega) ha₂
  have h2_qn₂ : 2 ≤ convDen α n₂ := by
    have := convDen_lt_of_pos_lt hα (by omega : 1 ≤ 1) (by omega : 1 < n₂)
    have := one_le_convDen hα 1
    omega
  obtain ⟨k₂, hk₂1, hBk₂⟩ := cfWord_exists_B_of_eq hα hβ h2_qn₂ hns₂_eq
  have hkk₂ : k < k₂ := by
    have hv_lt : cfWordVal α β k < cfWordVal α β k₂ := by
      have hk_v := ((cfWord_eq_B_iff hα hβ hk1 n s).mp hBk).1
      have hk₂_v := ((cfWord_eq_B_iff hα hβ hk₂1 n₂ s₂).mp hBk₂).1
      rw [← hk_v, ← hk₂_v]
      exact convDen_lt_of_pos_lt hα (by omega) (by omega)
    by_contra hle
    exact absurd hv_lt (not_lt.mpr ((cfWordVal_strictMono hα β).monotone (not_lt.mp hle)))
  have hex_next : ∃ p, k < p ∧ ∃ j i, cfWord α β p = .B j i := ⟨k₂, hkk₂, n₂, s₂, hBk₂⟩
  set p := Nat.find hex_next
  obtain ⟨hkp, n', s', hBp⟩ := Nat.find_spec hex_next
  have hnoB : ∀ r, k < r → r < p → ∀ j i, cfWord α β r ≠ .B j i := fun r hkr hrp j i hBr ↦
    Nat.find_min hex_next hrp ⟨hkr, j, i, hBr⟩
  obtain ⟨u, v, rfl, rfl, hQs, hTs, _, _⟩ := cfWord_next_B_gap hα hβ hk1 hkp hBk hBp hnoB
  obtain ⟨h_end_a, h_end_b⟩ := (cfWord_eq_B_iff hα hβ (by omega) (n + u + 1) (s + v + 1)).mp hBp
  have h_end_eq : convDen α (n + u + 1) = convDen β (s + v + 1) := h_end_a.trans h_end_b.symm
  have ha_ones : ∀ i, 1 ≤ i → i ≤ u → cfPartQuotNat α (n + 1 + i) = 1 := fun i hi1 hiu ↦ by
    obtain ⟨r, hkr, hrp, hQr⟩ := hQs i hi1 hiu
    have hq_not_b := ((cfWord_eq_Q_iff hα β (by omega) (n + i)).mp hQr).2
    have hq_not_in : ∀ l, convDen β l ≠ convDen α (n + i) := fun l hl ↦
      hq_not_b l (hl.trans ((cfWord_eq_Q_iff hα β (by omega) (n + i)).mp hQr).1)
    have hge1 := one_le_cfPartQuotNat_succ hα (n + i)
    by_contra hne1
    rw [Nat.add_right_comm n 1 i] at hne1
    obtain ⟨l, hl⟩ := h12_a (n + i) (by omega) (by omega)
    exact hq_not_in l hl.symm
  have hb_ones : ∀ j, 1 ≤ j → j ≤ v → cfPartQuotNat β (s + 1 + j) = 1 := fun j hj1 hjv ↦ by
    obtain ⟨r, hkr, hrp, hTr⟩ := hTs j hj1 hjv
    have ht_not_a := ((cfWord_eq_T_iff hα hβ (by omega) (s + j)).mp hTr).2
    have ht_not_in : ∀ l, convDen α l ≠ convDen β (s + j) := fun l hl ↦
      ht_not_a l (hl.trans ((cfWord_eq_T_iff hα hβ (by omega) (s + j)).mp hTr).1)
    have hge1 := one_le_cfPartQuotNat_succ hβ (s + j)
    by_contra hne1
    rw [Nat.add_right_comm s 1 j] at hne1
    obtain ⟨l, hl⟩ := h12_b (s + j) (by omega) (by omega)
    exact ht_not_in l hl.symm
  refine ⟨n, s, u, v, hMn, hMs, hNn, hNs, ha_ge2, hns_eq, h_end_eq, ha_ones, hb_ones, ?_⟩
  rcases Nat.eq_zero_or_pos u with rfl | hu <;> rcases Nat.eq_zero_or_pos v with rfl | hv
  · exact absurd ⟨hns_eq, by simpa using h_end_eq⟩ (hno_conseq n s hMn hMs)
  · rcases eq_or_lt_of_le (show 1 ≤ v by exact hv) with rfl | hv2
    · exact absurd ⟨hns_eq, by simpa [add_assoc] using h_end_eq⟩ (hno_skip_b n s hMn hMs)
    · right; left; exact ⟨rfl, hv2, by simpa using h_end_eq⟩
  · rcases eq_or_lt_of_le (show 1 ≤ u by exact hu) with rfl | hu2
    · exact absurd ⟨hns_eq, by simpa [add_assoc] using h_end_eq⟩ (hno_skip_a n s hMn hMs)
    · left; exact ⟨rfl, hu2, by simpa using h_end_eq.symm⟩
  · right; right
    refine ⟨hu, hv, fun h11 ↦ ?_⟩
    obtain ⟨r, hkr, hrp, hQr⟩ := hQs 1 le_rfl hu
    have hq_not_b := ((cfWord_eq_Q_iff hα β (by omega) (n + 1)).mp hQr).2
    have hqv := ((cfWord_eq_Q_iff hα β (by omega) (n + 1)).mp hQr).1
    exact hq_not_b (s + 1) (h11.symm.trans hqv)

end Transitions

end Papers.arxiv_2104_03405
