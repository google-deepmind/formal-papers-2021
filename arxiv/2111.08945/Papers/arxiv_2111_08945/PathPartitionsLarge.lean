module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davood Bakhshesh, Michael A. Henning,
   Dinabandhu Pradhan, "On the coalition number of trees", arXiv:2111.08945 (v3),
   https://arxiv.org/abs/2111.08945. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08945.PathPartitionsSmall

import Mathlib.Tactic.FinCases

/-!
# Large-Order Path Coalition Partitions

Formalizes Propositions 9–11 (`\label{prop6}`–`\label{prop8}`) of `arXiv:2111.08945v3` under
standard Lean axioms:

1. **Paths of order $k \ge 8$**: explicit coalition partitions of $P_k$ defining
   $2K_2$ (`twoK2Graph`) for $8 \le k \le 11$ and all $k \ge 12$.
2. **Paths of order $k \ge 9$**: explicit coalition partitions of $P_k$ defining
   $F_2$ (`panGraph 4`), the bull graph $B_1$ (`bullGraph`), and the double star $S(2,1)$
   (`doubleStar 1 2`) for all $k \ge 9$.
3. **Paths of order $k \ge 10$**: explicit coalition partitions of $P_k$
   defining the double star $S(2,2)$ (`doubleStar 2 2`) for all $k \ge 10$.

## Main declarations

- **$k \ge 8$ construction**: `definesCPGraph_twoK2Graph_of_eight_le`.
- **$k \ge 9$ constructions**: `definesCPGraph_panGraph_four_of_nine_le`,
  `definesCPGraph_bullGraph_of_nine_le`, `definesCPGraph_doubleStar_one_two_of_nine_le`.
- **$k \ge 10$ construction**: `definesCPGraph_doubleStar_two_two_of_ten_le`.

## Source correspondence

Corresponds to `coalition-31-October-2022-R2.tex`, Section 4:
- `\label{prop6}`: `definesCPGraph_twoK2Graph_of_eight_le`.
- `\label{prop7}`: `definesCPGraph_panGraph_four_of_nine_le`,
  `definesCPGraph_bullGraph_of_nine_le`, `definesCPGraph_doubleStar_one_two_of_nine_le`.
- `\label{prop8}`: `definesCPGraph_doubleStar_two_two_of_ten_le`.

## Formalization Notes

In the proof of Proposition 9 in `arXiv:2111.08945v3` for $k \ge 12$, the
upper summation limit $\lceil k/2 \rceil - 2$ in $D$ includes $s_{k-3} \in A$ whenever
$k \ge 13$ is odd (giving $A \cap D = \{s_{k-3}\}$). `definesCPGraph_twoK2Graph_of_eight_le`
uses the corrected upper bound $\lfloor k/2 \rfloor - 2$ in $D$ for $k \ge 12$, ensuring
$A \cap D = \emptyset$ and yielding a valid coalition partition defining $2K_2$ for all
$k \ge 12$.
-/

public section

namespace Papers.arxiv_2111_08945

open SimpleGraph

/-! ### 1. Prefix-Alternation Builder and Concrete Witness Helpers -/

section Helpers

private lemma step_dom_of_prefix_alt {k m B c₁ c₂ shift : ℕ} {V : Type*}
    {H : SimpleGraph V} [DecidableRel H.Adj] {e : Fin m ≃ V} (color : ℕ → ℕ)
    (prefColor : Fin B → ℕ)
    (hk : B ≤ k) (hB : 1 ≤ B)
    (hpref_eq : ∀ n : Fin B, color n.val = prefColor n)
    (hpref_ok : prefDomCheckBool B m (fun i j ↦ decide (H.Adj (e i) (e j)))
      prefColor none = true)
    (hsuff_ok : suffDomCheckBool 0 m (fun i j ↦ decide (H.Adj (e i) (e j)))
      Fin.elim0 none = true)
    (hedge_ok : edgeCoverCheckBool m c₁ c₂ (fun i j ↦ decide (H.Adj (e i) (e j))) = true)
    (hmid : ∀ m : ℕ, B - 1 ≤ m → m < k → color m = if (m + shift) % 2 = 0 then c₁ else c₂)
    {i j : Fin m} (hG : H.Adj (e i) (e j)) :
    (∀ n < k, color n ≠ i.val → color n ≠ j.val →
      (0 < n ∧ (color (n - 1) = i.val ∨ color (n - 1) = j.val)) ∨
      (n + 1 < k ∧ (color (n + 1) = i.val ∨ color (n + 1) = j.val))) ↔ H.Adj (e i) (e j) :=
  step_dom_of_prefix_suffix_alt (B := B) (S := 0) (c₁ := c₁) (c₂ := c₂) (shift := shift) color
    prefColor Fin.elim0 none none (by omega) hB hpref_eq hpref_ok (fun _ hr ↦ by cases hr)
    (fun s ↦ Fin.elim0 s) hsuff_ok (fun _ hl ↦ by cases hl) hedge_ok
    (fun m hm1 hm2 ↦ hmid m hm1 (by omega)) hG

private lemma fin4_elim {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3

private lemma fin5_elim {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) : ∀ i : Fin 5, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3 | ⟨4, _⟩ => h4

private lemma fin6_elim {P : Fin 6 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : P 3) (h4 : P 4) (h5 : P 5) : ∀ i : Fin 6, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3 | ⟨4, _⟩ => h4 | ⟨5, _⟩ => h5

private lemma fin4_pairs {P : Fin 4 → Fin 4 → Prop}
    (h01 : P 0 1) (h02 : P 0 2) (h03 : P 0 3) (h12 : P 1 2) (h13 : P 1 3) (h23 : P 2 3) :
    ∀ i j : Fin 4, i < j → P i j := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; have hij' : i < j := hij
  match i, j with
  | 0, 1 => exact h01 | 0, 2 => exact h02 | 0, 3 => exact h03
  | 1, 2 => exact h12 | 1, 3 => exact h13 | 2, 3 => exact h23
  | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => omega
  | _ + 4, _ => omega | _, _ + 4 => omega

private lemma fin5_pairs {P : Fin 5 → Fin 5 → Prop}
    (h01 : P 0 1) (h02 : P 0 2) (h03 : P 0 3) (h04 : P 0 4)
    (h12 : P 1 2) (h13 : P 1 3) (h14 : P 1 4) (h23 : P 2 3) (h24 : P 2 4) (h34 : P 3 4) :
    ∀ i j : Fin 5, i < j → P i j := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; have hij' : i < j := hij
  match i, j with
  | 0, 1 => exact h01 | 0, 2 => exact h02 | 0, 3 => exact h03 | 0, 4 => exact h04
  | 1, 2 => exact h12 | 1, 3 => exact h13 | 1, 4 => exact h14
  | 2, 3 => exact h23 | 2, 4 => exact h24 | 3, 4 => exact h34
  | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => omega | _ + 5, _ => omega | _, _ + 5 => omega

private lemma fin6_pairs {P : Fin 6 → Fin 6 → Prop}
    (h01 : P 0 1) (h02 : P 0 2) (h03 : P 0 3) (h04 : P 0 4) (h05 : P 0 5)
    (h12 : P 1 2) (h13 : P 1 3) (h14 : P 1 4) (h15 : P 1 5)
    (h23 : P 2 3) (h24 : P 2 4) (h25 : P 2 5)
    (h34 : P 3 4) (h35 : P 3 5) (h45 : P 4 5) :
    ∀ i j : Fin 6, i < j → P i j := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; have hij' : i < j := hij
  match i, j with
  | 0, 1 => exact h01 | 0, 2 => exact h02 | 0, 3 => exact h03
  | 0, 4 => exact h04 | 0, 5 => exact h05
  | 1, 2 => exact h12 | 1, 3 => exact h13 | 1, 4 => exact h14 | 1, 5 => exact h15
  | 2, 3 => exact h23 | 2, 4 => exact h24 | 2, 5 => exact h25
  | 3, 4 => exact h34 | 3, 5 => exact h35 | 4, 5 => exact h45
  | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 => omega
  | _ + 6, _ => omega | _, _ + 6 => omega

private lemma not_dom_of_eq {k : ℕ} (color : ℕ → ℕ) (i w : ℕ) (hw : w < k)
    (h0 : color w ≠ i) (hprev : 0 < w → color (w - 1) ≠ i)
    (hnext : w + 1 < k → color (w + 1) ≠ i) :
    ¬ (pathGraph k).IsDominatingSet {x : Fin k | color x.val = i} := by
  intro hdom
  obtain ⟨v, hv, hadj⟩ := hdom ⟨w, hw⟩ (by simp [h0])
  rw [Set.mem_ofPred_eq] at hv
  rcases pathGraph_adj.mp hadj with h1 | h2
  · dsimp only at h1; exact hnext (by omega) (h1 ▸ hv)
  · dsimp only at h2
    have hv' : v.val = w - 1 := by omega
    exact hprev (by omega) (hv' ▸ hv)

private lemma not_step_dom_iff_of_eq {k a b : ℕ} {P : Prop} (color : ℕ → ℕ)
    (hP : ¬ P) (w : ℕ) (hw : w < k)
    (h0 : color w ≠ a ∧ color w ≠ b)
    (hprev : 0 < w → color (w - 1) ≠ a ∧ color (w - 1) ≠ b)
    (hnext : w + 1 < k → color (w + 1) ≠ a ∧ color (w + 1) ≠ b) :
    (∀ n < k, color n ≠ a → color n ≠ b →
      (0 < n ∧ (color (n - 1) = a ∨ color (n - 1) = b)) ∨
      (n + 1 < k ∧ (color (n + 1) = a ∨ color (n + 1) = b))) ↔ P := by
  refine iff_of_false (fun hall ↦ ?_) hP
  rcases hall w hw h0.1 h0.2 with ⟨hpos, hmem | hmem⟩ | ⟨hlt, hmem | hmem⟩
  · exact (hprev hpos).1 hmem
  · exact (hprev hpos).2 hmem
  · exact (hnext hlt).1 hmem
  · exact (hnext hlt).2 hmem

private lemma not_dom_at_zero {k i : ℕ} (color : ℕ → ℕ) (hk : 0 < k)
    (h0 : color 0 ≠ i) (h1 : color 1 ≠ i) :
    ¬ (pathGraph k).IsDominatingSet {x : Fin k | color x.val = i} :=
  not_dom_of_eq color i 0 hk h0 (fun h ↦ absurd h (by omega)) (fun _ ↦ h1)

private lemma not_dom_at_pos {k i w : ℕ} (color : ℕ → ℕ) (hw : w < k)
    (h0 : color w ≠ i) (hprev : color (w - 1) ≠ i) (hnext : color (w + 1) ≠ i) :
    ¬ (pathGraph k).IsDominatingSet {x : Fin k | color x.val = i} :=
  not_dom_of_eq color i w hw h0 (fun _ ↦ hprev) (fun _ ↦ hnext)

private lemma not_step_dom_at_zero {k a b : ℕ} {P : Prop} (color : ℕ → ℕ)
    (hP : ¬ P) (hk : 0 < k) (h0 : color 0 ≠ a ∧ color 0 ≠ b)
    (h1 : color 1 ≠ a ∧ color 1 ≠ b) :
    (∀ n < k, color n ≠ a → color n ≠ b →
      (0 < n ∧ (color (n - 1) = a ∨ color (n - 1) = b)) ∨
      (n + 1 < k ∧ (color (n + 1) = a ∨ color (n + 1) = b))) ↔ P :=
  not_step_dom_iff_of_eq color hP 0 hk h0 (fun h ↦ absurd h (by omega)) (fun _ ↦ h1)

private lemma not_step_dom_at_pos {k a b : ℕ} {P : Prop} (color : ℕ → ℕ)
    (hP : ¬ P) (w : ℕ) (hw : w < k) (h0 : color w ≠ a ∧ color w ≠ b)
    (hprev : color (w - 1) ≠ a ∧ color (w - 1) ≠ b)
    (hnext : color (w + 1) ≠ a ∧ color (w + 1) ≠ b) :
    (∀ n < k, color n ≠ a → color n ≠ b →
      (0 < n ∧ (color (n - 1) = a ∨ color (n - 1) = b)) ∨
      (n + 1 < k ∧ (color (n + 1) = a ∨ color (n + 1) = b))) ↔ P :=
  not_step_dom_iff_of_eq color hP w hw h0 (fun _ ↦ hprev) (fun _ ↦ hnext)

private def prefix9Color (pref : Fin 9 → ℕ) (shift n : ℕ) : ℕ :=
  if h : n < 9 then pref ⟨n, h⟩ else if (n + shift) % 2 = 0 then 0 else 1

private lemma prefix9Color_lt_five (pref : Fin 9 → ℕ) (hpref : ∀ i : Fin 9, pref i < 5)
    (shift n : ℕ) : prefix9Color pref shift n < 5 := by
  dsimp only [prefix9Color]
  split_ifs with h1 h2
  · exact hpref ⟨n, h1⟩
  · omega
  · omega

private lemma step_dom_of_prefix9 {k : ℕ} {V : Type*} {H : SimpleGraph V}
    [DecidableRel H.Adj] {e : Fin 5 ≃ V} (pref : Fin 9 → ℕ) (shift : ℕ) (hk : 9 ≤ k)
    (hlast : pref ⟨8, by omega⟩ = if (8 + shift) % 2 = 0 then 0 else 1)
    (hpref_ok : prefDomCheckBool 9 5 (fun i j ↦ decide (H.Adj (e i) (e j))) pref none = true)
    (hsuff_ok : suffDomCheckBool 0 5 (fun i j ↦ decide (H.Adj (e i) (e j)))
      Fin.elim0 none = true)
    (hedge_ok : edgeCoverCheckBool 5 0 1 (fun i j ↦ decide (H.Adj (e i) (e j))) = true)
    {i j : Fin 5} (hG : H.Adj (e i) (e j)) :
    (∀ n < k, prefix9Color pref shift n ≠ i.val → prefix9Color pref shift n ≠ j.val →
      (0 < n ∧ (prefix9Color pref shift (n - 1) = i.val ∨
        prefix9Color pref shift (n - 1) = j.val)) ∨
      (n + 1 < k ∧ (prefix9Color pref shift (n + 1) = i.val ∨
        prefix9Color pref shift (n + 1) = j.val))) ↔ H.Adj (e i) (e j) :=
  step_dom_of_prefix_alt (B := 9) (c₁ := 0) (c₂ := 1) (shift := shift)
    (prefix9Color pref shift) pref hk (by omega)
    (fun ⟨n, hn⟩ ↦ by simp [prefix9Color, hn]) hpref_ok hsuff_ok hedge_ok
    (fun m hm _ ↦ by
      by_cases h9 : m < 9
      · have hm8 : m = 8 := by omega
        subst hm8; simpa [prefix9Color] using hlast
      · simp [prefix9Color, h9]) hG

end Helpers

/-! ### 2. Paths of Order at Least Eight -/

section OrderEight

private def twoK2Equiv : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
  Equiv.mk (fun | 0 => .inl 0 | 1 => .inr 0 | 2 => .inl 1 | 3 => .inr 1)
    (fun | .inl 0 => 0 | .inl 1 => 2 | .inr 0 => 1 | .inr 1 => 3) (by decide) (by decide)

private def twoK2Color (k n : ℕ) : ℕ :=
  if n = 0 then 0 else if n = k - 4 then 0 else if n = k - 2 then 0
  else if n = 1 then 1 else if n = 3 then 1 else if n = k - 1 then 1
  else if n = k - 3 then 3 else if n % 2 = 0 then 2 else 3

private lemma definesCPGraph_twoK2Graph_twelve_le {k : ℕ} (hk : 12 ≤ k) :
    DefinesCPGraph k twoK2Graph := by
  let pref : Fin 5 → ℕ :=
    fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 1 | ⟨4, _⟩ => 2
  let suff : Fin 4 → ℕ := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 1
  let adjMat : Fin 4 → Fin 4 → Bool :=
    fun i j ↦ decide (twoK2Graph.Adj (twoK2Equiv i) (twoK2Equiv j))
  have hmid : ∀ m : ℕ, 4 ≤ m → m + 4 < k →
      twoK2Color k m = if (m + 0) % 2 = 0 then 2 else 3 := fun m hm1 hm2 ↦ by
    dsimp only [twoK2Color]; split_ifs <;> omega
  have hc0 : twoK2Color k 0 = 0 := by dsimp [twoK2Color]
  have hc1 : twoK2Color k 1 = 1 := by dsimp [twoK2Color]; split_ifs <;> omega
  have hc2 : twoK2Color k 2 = 2 := by dsimp [twoK2Color]; split_ifs <;> omega
  have hc3 : twoK2Color k 3 = 1 := by dsimp [twoK2Color]; split_ifs <;> omega
  have hc4 : twoK2Color k 4 = 2 := by rw [hmid 4 (by omega) (by omega)]; rfl
  have hc5 : twoK2Color k 5 = 3 := by rw [hmid 5 (by omega) (by omega)]; rfl
  have hc6 : twoK2Color k 6 = 2 := by rw [hmid 6 (by omega) (by omega)]; rfl
  have hck4 : twoK2Color k (k - 4) = 0 := by dsimp [twoK2Color]; split_ifs <;> omega
  have hck3 : twoK2Color k (k - 3) = 3 := by dsimp [twoK2Color]; split_ifs <;> omega
  have hck2 : twoK2Color k (k - 2) = 0 := by dsimp [twoK2Color]; split_ifs <;> omega
  have hck1 : twoK2Color k (k - 1) = 1 := by dsimp [twoK2Color]; split_ifs <;> omega
  have hadj_pos {i j : Fin 4} (hG : twoK2Graph.Adj (twoK2Equiv i) (twoK2Equiv j)) :=
    step_dom_of_prefix_suffix_alt (B := 5) (S := 4) (c₁ := 2) (c₂ := 3) (shift := 0)
      (twoK2Color k) pref suff none none (by omega) (by omega)
      (fun ⟨n, hn⟩ ↦ by
        rcases n with _ | _ | _ | _ | _ | _
        · exact hc0
        · exact hc1
        · exact hc2
        · exact hc3
        · exact hc4
        · exfalso; omega)
      (by decide : prefDomCheckBool 5 4 adjMat pref none = true)
      (fun _ hr ↦ by cases hr)
      (fun ⟨s, hs⟩ ↦ by
        rcases s with _ | _ | _ | _ | _
        · dsimp only [suff]; rw [show k - 4 + 0 = k - 4 by omega]; exact hck4
        · dsimp only [suff]; rw [show k - 4 + 1 = k - 3 by omega]; exact hck3
        · dsimp only [suff]; rw [show k - 4 + 2 = k - 2 by omega]; exact hck2
        · dsimp only [suff]; rw [show k - 4 + 3 = k - 1 by omega]; exact hck1
        · exfalso; omega)
      (by decide : suffDomCheckBool 4 4 adjMat suff none = true)
      (fun _ hl ↦ by cases hl)
      (by decide : edgeCoverCheckBool 4 2 3 adjMat = true) hmid hG
  refine definesCPGraph_of_nat_color k 4 twoK2Graph twoK2Equiv (twoK2Color k)
    (fun n _ ↦ by dsimp [twoK2Color]; split_ifs <;> omega)
    (fin4_elim ⟨0, by omega, hc0⟩ ⟨1, by omega, hc1⟩ ⟨2, by omega, hc2⟩ ⟨k - 3, by omega, hck3⟩)
    (fin4_elim
      (not_dom_at_pos (twoK2Color k) (w := 2) (by omega) (by omega)
        (by dsimp; omega) (by dsimp; omega))
      (not_dom_at_pos (twoK2Color k) (w := k - 3) (by omega) (by omega)
        (by rw [show k - 3 - 1 = k - 4 by omega]; omega)
        (by rw [show k - 3 + 1 = k - 2 by omega]; omega))
      (not_dom_at_pos (twoK2Color k) (w := k - 2) (by omega) (by omega)
        (by rw [show k - 2 - 1 = k - 3 by omega]; omega)
        (by rw [show k - 2 + 1 = k - 1 by omega]; omega))
      (not_dom_at_pos (twoK2Color k) (w := 1) (by omega) (by omega)
        (by dsimp; omega) (by dsimp; omega)))
    (by decide)
    (fin4_pairs
      (not_step_dom_at_pos (twoK2Color k) (by decide) 5 (by omega)
        (by omega) (by dsimp; omega) (by dsimp; omega))
      (hadj_pos (by decide))
      (not_step_dom_at_pos (twoK2Color k) (by decide) 2 (by omega)
        (by omega) (by dsimp; omega) (by dsimp; omega))
      (not_step_dom_at_pos (twoK2Color k) (by decide) (k - 3) (by omega) (by omega)
        (by rw [show k - 3 - 1 = k - 4 by omega]; omega)
        (by rw [show k - 3 + 1 = k - 2 by omega]; omega))
      (hadj_pos (by decide))
      (not_step_dom_at_zero (twoK2Color k) (by decide) (by omega) (by omega) (by omega)))

/-- For $k \ge 8$, the path $P_k$ defines $2K_2$. -/
theorem definesCPGraph_twoK2Graph_of_eight_le {k : ℕ} (hk : 8 ≤ k) :
    DefinesCPGraph k twoK2Graph := by
  by_cases hk8 : k = 8
  · subst hk8
    exact definesCPGraph_of_surj
      (fun x : Fin 8 ↦ if x.val = 0 ∨ x.val = 6 then 0 else if x.val = 1 ∨ x.val = 7 then 1
        else if x.val = 2 ∨ x.val = 3 then 2 else 3)
      (by decide) twoK2Equiv (by decide) (by decide) (by decide)
  by_cases hk9 : k = 9
  · subst hk9
    exact definesCPGraph_of_surj
      (fun x : Fin 9 ↦ if x.val = 0 ∨ x.val = 7 then 0
        else if x.val = 1 ∨ x.val = 3 ∨ x.val = 8 then 1
        else if x.val = 2 ∨ x.val = 4 then 2 else 3)
      (by decide) twoK2Equiv (by decide) (by decide) (by decide)
  by_cases hk10 : k = 10
  · subst hk10
    exact definesCPGraph_of_surj
      (fun x : Fin 10 ↦ if x.val = 0 ∨ x.val = 8 then 0
        else if x.val = 1 ∨ x.val = 3 ∨ x.val = 9 then 1
        else if x.val = 2 ∨ x.val = 4 ∨ x.val = 5 then 2 else 3)
      (by decide) twoK2Equiv (by decide) (by decide) (by decide)
  by_cases hk11 : k = 11
  · subst hk11
    exact definesCPGraph_of_surj
      (fun x : Fin 11 ↦ if x.val = 0 ∨ x.val = 9 then 0
        else if x.val = 1 ∨ x.val = 3 ∨ x.val = 10 then 1
        else if x.val = 2 ∨ x.val = 4 ∨ x.val = 6 then 2 else 3)
      (by decide) twoK2Equiv (by decide) (by decide) (by decide)
  exact definesCPGraph_twoK2Graph_twelve_le (by omega)

end OrderEight

/-! ### 3. Paths of Order at Least Nine and Ten -/

section OrderNineTen

private def panFourEquiv : Fin 5 ≃ Option (Fin 4) :=
  Equiv.mk (fun | 0 => some 2 | 1 => some 0 | 2 => some 1 | 3 => some 3 | 4 => none)
    (fun | none => 4 | some 0 => 1 | some 1 => 2 | some 2 => 0 | some 3 => 3)
    (by decide) (by decide)

private def panFourPref : Fin 9 → ℕ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3 | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 2 | ⟨6, _⟩ => 3 | ⟨7, _⟩ => 1 | ⟨8, _⟩ => 0

private abbrev panFourColor : ℕ → ℕ := prefix9Color panFourPref 0

/-- For $k \ge 9$, the path $P_k$ defines $F_2$ (`panGraph 4`). -/
theorem definesCPGraph_panGraph_four_of_nine_le {k : ℕ} (hk : 9 ≤ k) :
    DefinesCPGraph k (panGraph 4) := by
  have hadj_pos {i j : Fin 5} (hG : (panGraph 4).Adj (panFourEquiv i) (panFourEquiv j)) :=
    step_dom_of_prefix9 panFourPref 0 hk rfl (by decide) (by decide) (by decide) hG
  refine definesCPGraph_of_nat_color k 5 (panGraph 4) panFourEquiv panFourColor
    (fun n _ ↦ prefix9Color_lt_five panFourPref (by decide) 0 n)
    (fin5_elim ⟨0, by omega, rfl⟩ ⟨1, by omega, rfl⟩ ⟨2, by omega, rfl⟩
      ⟨3, by omega, rfl⟩ ⟨4, by omega, rfl⟩)
    (fin5_elim
      (not_dom_at_pos panFourColor (w := 3) (by omega) (by decide) (by decide) (by decide))
      (not_dom_at_pos panFourColor (w := 3) (by omega) (by decide) (by decide) (by decide))
      (not_dom_at_zero panFourColor (by omega) (by decide) (by decide))
      (not_dom_at_zero panFourColor (by omega) (by decide) (by decide))
      (not_dom_at_zero panFourColor (by omega) (by decide) (by decide)))
    (by decide)
    (fin5_pairs
      (not_step_dom_at_pos panFourColor (by decide) 3 (by omega)
        (by decide) (by decide) (by decide))
      (hadj_pos (by decide)) (hadj_pos (by decide))
      (not_step_dom_at_pos panFourColor (by decide) 2 (by omega)
        (by decide) (by decide) (by decide))
      (hadj_pos (by decide)) (hadj_pos (by decide)) (hadj_pos (by decide))
      (not_step_dom_at_zero panFourColor (by decide) (by omega) (by decide) (by decide))
      (not_step_dom_at_zero panFourColor (by decide) (by omega) (by decide) (by decide))
      (not_step_dom_at_zero panFourColor (by decide) (by omega) (by decide) (by decide)))

private def bullEquiv : Fin 5 ≃ Fin 5 :=
  Equiv.mk (fun | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 2 | 4 => 3)
    (fun | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4 | 4 => 2) (by decide) (by decide)

private def bullPref : Fin 9 → ℕ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 0 | ⟨4, _⟩ => 3
  | ⟨5, _⟩ => 1 | ⟨6, _⟩ => 4 | ⟨7, _⟩ => 0 | ⟨8, _⟩ => 1

private abbrev bullColor : ℕ → ℕ := prefix9Color bullPref 1

/-- For $k \ge 9$, the path $P_k$ defines the bull graph $B_1$ (`bullGraph`). -/
theorem definesCPGraph_bullGraph_of_nine_le {k : ℕ} (hk : 9 ≤ k) :
    DefinesCPGraph k bullGraph := by
  have hadj_pos {i j : Fin 5} (hG : bullGraph.Adj (bullEquiv i) (bullEquiv j)) :=
    step_dom_of_prefix9 bullPref 1 hk rfl (by decide) (by decide) (by decide) hG
  refine definesCPGraph_of_nat_color k 5 bullGraph bullEquiv bullColor
    (fun n _ ↦ prefix9Color_lt_five bullPref (by decide) 1 n)
    (fin5_elim ⟨0, by omega, rfl⟩ ⟨1, by omega, rfl⟩ ⟨2, by omega, rfl⟩
      ⟨4, by omega, rfl⟩ ⟨6, by omega, rfl⟩)
    (fin5_elim
      (not_dom_at_pos bullColor (w := 5) (by omega) (by decide) (by decide) (by decide))
      (not_dom_at_pos bullColor (w := 3) (by omega) (by decide) (by decide) (by decide))
      (not_dom_at_zero bullColor (by omega) (by decide) (by decide))
      (not_dom_at_zero bullColor (by omega) (by decide) (by decide))
      (not_dom_at_zero bullColor (by omega) (by decide) (by decide)))
    (by decide)
    (fin5_pairs
      (hadj_pos (by decide))
      (not_step_dom_at_pos bullColor (by decide) 5 (by omega)
        (by decide) (by decide) (by decide))
      (hadj_pos (by decide)) (hadj_pos (by decide))
      (hadj_pos (by decide)) (hadj_pos (by decide))
      (not_step_dom_at_pos bullColor (by decide) 3 (by omega)
        (by decide) (by decide) (by decide))
      (not_step_dom_at_zero bullColor (by decide) (by omega) (by decide) (by decide))
      (not_step_dom_at_zero bullColor (by decide) (by omega) (by decide) (by decide))
      (not_step_dom_at_zero bullColor (by decide) (by omega) (by decide) (by decide)))

private def ds12Equiv : Fin 5 ≃ Option (Fin 1) ⊕ Option (Fin 2) :=
  Equiv.mk
    (fun | 0 => .inr none | 1 => .inl none | 2 => .inr (some 0)
         | 3 => .inr (some 1) | 4 => .inl (some 0))
    (fun | .inl none => 1 | .inl (some _) => 4 | .inr none => 0
         | .inr (some 0) => 2 | .inr (some 1) => 3)
    (by decide) (by decide)

private def ds12Pref : Fin 9 → ℕ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3 | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 0 | ⟨6, _⟩ => 4 | ⟨7, _⟩ => 0 | ⟨8, _⟩ => 1

private abbrev ds12Color : ℕ → ℕ := prefix9Color ds12Pref 1

/-- For $k \ge 9$, the path $P_k$ defines the double star $S(2,1)$ (`doubleStar 1 2`). -/
theorem definesCPGraph_doubleStar_one_two_of_nine_le {k : ℕ} (hk : 9 ≤ k) :
    DefinesCPGraph k (doubleStar 1 2) := by
  have hadj_pos {i j : Fin 5} (hG : (doubleStar 1 2).Adj (ds12Equiv i) (ds12Equiv j)) :=
    step_dom_of_prefix9 ds12Pref 1 hk rfl (by decide) (by decide) (by decide) hG
  refine definesCPGraph_of_nat_color k 5 (doubleStar 1 2) ds12Equiv ds12Color
    (fun n _ ↦ prefix9Color_lt_five ds12Pref (by decide) 1 n)
    (fin5_elim ⟨0, by omega, rfl⟩ ⟨1, by omega, rfl⟩ ⟨2, by omega, rfl⟩
      ⟨3, by omega, rfl⟩ ⟨6, by omega, rfl⟩)
    (fin5_elim
      (not_dom_at_pos ds12Color (w := 2) (by omega) (by decide) (by decide) (by decide))
      (not_dom_at_pos ds12Color (w := 6) (by omega) (by decide) (by decide) (by decide))
      (not_dom_at_zero ds12Color (by omega) (by decide) (by decide))
      (not_dom_at_zero ds12Color (by omega) (by decide) (by decide))
      (not_dom_at_zero ds12Color (by omega) (by decide) (by decide)))
    (by decide)
    (fin5_pairs
      (hadj_pos (by decide)) (hadj_pos (by decide)) (hadj_pos (by decide))
      (not_step_dom_at_pos ds12Color (by decide) 2 (by omega)
        (by decide) (by decide) (by decide))
      (not_step_dom_at_pos ds12Color (by decide) 6 (by omega)
        (by decide) (by decide) (by decide))
      (not_step_dom_at_pos ds12Color (by decide) 6 (by omega)
        (by decide) (by decide) (by decide))
      (hadj_pos (by decide))
      (not_step_dom_at_zero ds12Color (by decide) (by omega) (by decide) (by decide))
      (not_step_dom_at_zero ds12Color (by decide) (by omega) (by decide) (by decide))
      (not_step_dom_at_zero ds12Color (by decide) (by omega) (by decide) (by decide)))

private def ds22Equiv : Fin 6 ≃ Option (Fin 2) ⊕ Option (Fin 2) :=
  Equiv.mk
    (fun | 0 => .inl none | 1 => .inr none | 2 => .inl (some 0)
         | 3 => .inl (some 1) | 4 => .inr (some 0) | 5 => .inr (some 1))
    (fun | .inl none => 0 | .inl (some 0) => 2 | .inl (some 1) => 3
         | .inr none => 1 | .inr (some 0) => 4 | .inr (some 1) => 5)
    (by decide) (by decide)

private def ds22Color (n : ℕ) : ℕ :=
  match n with
  | 0 | 5 | 8 => 0 | 1 | 4 => 1 | 2 => 2 | 3 => 3 | 6 => 4 | 7 => 5
  | n + 9 => if (n + 9) % 2 = 0 then 0 else 1

/-- For $k \ge 10$, the path $P_k$ defines the double star $S(2,2)$ (`doubleStar 2 2`). -/
theorem definesCPGraph_doubleStar_two_two_of_ten_le {k : ℕ} (hk : 10 ≤ k) :
    DefinesCPGraph k (doubleStar 2 2) := by
  let pref : Fin 10 → ℕ :=
    fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3 | ⟨4, _⟩ => 1
        | ⟨5, _⟩ => 0 | ⟨6, _⟩ => 4 | ⟨7, _⟩ => 5 | ⟨8, _⟩ => 0 | ⟨9, _⟩ => 1
  let adjMat : Fin 6 → Fin 6 → Bool :=
    fun i j ↦ decide ((doubleStar 2 2).Adj (ds22Equiv i) (ds22Equiv j))
  have hadj_pos {i j : Fin 6} (hG : (doubleStar 2 2).Adj (ds22Equiv i) (ds22Equiv j)) :=
    step_dom_of_prefix_alt (B := 10) (c₁ := 0) (c₂ := 1) (shift := 0) ds22Color pref
      (by omega) (by omega)
      (fun ⟨n, hn⟩ ↦ by
        rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          first | rfl | (exfalso; omega))
      (by decide : prefDomCheckBool 10 6 adjMat pref none = true)
      (by decide : suffDomCheckBool 0 6 adjMat Fin.elim0 none = true)
      (by decide : edgeCoverCheckBool 6 0 1 adjMat = true)
      (fun m hm _ ↦ by
        obtain ⟨d, rfl⟩ : ∃ d, m = d + 9 := ⟨m - 9, by omega⟩; rfl) hG
  refine definesCPGraph_of_nat_color k 6 (doubleStar 2 2) ds22Equiv ds22Color
    (fun n _ ↦ by
      rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> dsimp [ds22Color] <;>
        first | omega | (split_ifs <;> omega))
    (fin6_elim ⟨0, by omega, rfl⟩ ⟨1, by omega, rfl⟩ ⟨2, by omega, rfl⟩
      ⟨3, by omega, rfl⟩ ⟨6, by omega, rfl⟩ ⟨7, by omega, rfl⟩)
    (fin6_elim
      (not_dom_at_pos ds22Color (w := 2) (by omega) (by decide) (by decide) (by decide))
      (not_dom_at_pos ds22Color (w := 6) (by omega) (by decide) (by decide) (by decide))
      (not_dom_at_zero ds22Color (by omega) (by decide) (by decide))
      (not_dom_at_zero ds22Color (by omega) (by decide) (by decide))
      (not_dom_at_zero ds22Color (by omega) (by decide) (by decide))
      (not_dom_at_zero ds22Color (by omega) (by decide) (by decide)))
    (by decide)
    (fin6_pairs
      (hadj_pos (by decide)) (hadj_pos (by decide)) (hadj_pos (by decide))
      (not_step_dom_at_pos ds22Color (by decide) 2 (by omega)
        (by decide) (by decide) (by decide))
      (not_step_dom_at_pos ds22Color (by decide) 2 (by omega)
        (by decide) (by decide) (by decide))
      (not_step_dom_at_pos ds22Color (by decide) 6 (by omega)
        (by decide) (by decide) (by decide))
      (not_step_dom_at_pos ds22Color (by decide) 6 (by omega)
        (by decide) (by decide) (by decide))
      (hadj_pos (by decide)) (hadj_pos (by decide))
      (not_step_dom_at_pos ds22Color (by decide) 6 (by omega)
        (by decide) (by decide) (by decide))
      (not_step_dom_at_pos ds22Color (by decide) 8 (by omega)
        (by decide) (by decide) (by decide))
      (not_step_dom_at_zero ds22Color (by decide) (by omega) (by decide) (by decide))
      (not_step_dom_at_zero ds22Color (by decide) (by omega) (by decide) (by decide))
      (not_step_dom_at_zero ds22Color (by decide) (by omega) (by decide) (by decide))
      (not_step_dom_at_zero ds22Color (by decide) (by omega) (by decide) (by decide)))

end OrderNineTen

end Papers.arxiv_2111_08945
