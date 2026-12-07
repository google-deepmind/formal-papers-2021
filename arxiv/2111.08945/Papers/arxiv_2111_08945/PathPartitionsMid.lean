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
# Medium-Order Path Coalition Partitions

Formalizes Propositions 7 and 8 (`\label{prop4}` and `\label{prop5}`) of `arXiv:2111.08945v3`
under standard Lean axioms:

1. **Paths of order $k \ge 6$**: explicit coalition partitions of $P_k$ defining
   $K_{1,3}$ (`starGraph (0 : Fin 4)`), $K_3$ (`⊤ : SimpleGraph (Fin 3)`), $K_4 - e$
   (`diamondGraph`), and $P_2 \cup P_3$ (`pathGraph 2 ⊕g pathGraph 3`).
2. **Paths of order $k \ge 7$**: explicit coalition partitions of $P_k$ defining
   $P_4$ (`pathGraph 4`) and $P_5$ (`pathGraph 5`).

## Main declarations

- **Order $k \ge 6$**: `definesCPGraph_starGraph_four_of_six_le`,
  `definesCPGraph_top_fin_three_of_six_le`, `definesCPGraph_diamondGraph_of_six_le`,
  `definesCPGraph_pathGraph_two_sum_three_of_six_le`.
- **Order $k \ge 7$**: `definesCPGraph_pathGraph_four_of_seven_le`,
  `definesCPGraph_pathGraph_five_of_seven_le`.

## Source correspondence

Corresponds to `coalition-31-October-2022-R2.tex`, Section 4:
- `\label{prop4}`: `definesCPGraph_starGraph_four_of_six_le`,
  `definesCPGraph_top_fin_three_of_six_le`, `definesCPGraph_diamondGraph_of_six_le`,
  `definesCPGraph_pathGraph_two_sum_three_of_six_le`.
- `\label{prop5}`: `definesCPGraph_pathGraph_four_of_seven_le`,
  `definesCPGraph_pathGraph_five_of_seven_le`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2111_08945

open SimpleGraph

/-! ### 1. Paths of Order at Least Six -/

section OrderSix

private lemma fin3_elim {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2

private lemma fin4_elim {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3

private lemma fin5_elim {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) : ∀ i : Fin 5, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3 | ⟨4, _⟩ => h4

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

private def star4Color (k n : ℕ) : ℕ :=
  if n = k - 4 then 1 else if n = k - 3 then 2 else if n = k - 2 then 3 else 0

/-- For $k \ge 6$, the path $P_k$ defines $K_{1,3}$. -/
theorem definesCPGraph_starGraph_four_of_six_le {k : ℕ} (hk : 6 ≤ k) :
    DefinesCPGraph k (starGraph (0 : Fin 4)) := by
  let pref : Fin 1 → ℕ := fun _ ↦ 0
  let suff : Fin 5 → ℕ := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3 | ⟨4, _⟩ => 0
  let adjMat : Fin 4 → Fin 4 → Bool :=
    fun i j ↦ decide ((starGraph (0 : Fin 4)).Adj (Equiv.refl (Fin 4) i) (Equiv.refl (Fin 4) j))
  have hc0 : star4Color k 0 = 0 := by dsimp only [star4Color]; repeat first | omega | split
  have hc1 : star4Color k 1 = 0 := by dsimp only [star4Color]; repeat first | omega | split
  have hck5 : star4Color k (k - 5) = 0 := by dsimp only [star4Color]; repeat first | omega | split
  have hck4 : star4Color k (k - 4) = 1 := by dsimp only [star4Color]; repeat first | omega | split
  have hck3 : star4Color k (k - 3) = 2 := by dsimp only [star4Color]; repeat first | omega | split
  have hck2 : star4Color k (k - 2) = 3 := by dsimp only [star4Color]; repeat first | omega | split
  have hck1 : star4Color k (k - 1) = 0 := by dsimp only [star4Color]; repeat first | omega | split
  have hadj_pos {i j : Fin 4}
      (hG : (starGraph (0 : Fin 4)).Adj (Equiv.refl (Fin 4) i) (Equiv.refl (Fin 4) j)) :=
    step_dom_of_prefix_suffix_bool (B := 1) (S := 5) (c₁ := 0) (c₂ := 0) (star4Color k)
      pref suff none none (by omega)
      (fun ⟨n, hn⟩ ↦ by rcases n with _ | _ <;> first | exact hc0 | (exfalso; omega))
      (by decide : prefDomCheckBool 1 4 adjMat pref none = true)
      (fun _ hr ↦ by cases hr)
      (fun ⟨s, hs⟩ ↦ by
        rcases s with _ | _ | _ | _ | _ | _
        · rw [show k - 5 + 0 = k - 5 by omega]; exact hck5
        · rw [show k - 5 + 1 = k - 4 by omega]; exact hck4
        · rw [show k - 5 + 2 = k - 3 by omega]; exact hck3
        · rw [show k - 5 + 3 = k - 2 by omega]; exact hck2
        · rw [show k - 5 + 4 = k - 1 by omega]; exact hck1
        · exfalso; omega)
      (by decide : suffDomCheckBool 5 4 adjMat suff none = true)
      (fun _ hl ↦ by cases hl)
      (by decide : edgeCoverCheckBool 4 0 0 adjMat = true)
      (fun n hnB hnS ↦ Or.inl ⟨by dsimp only [star4Color]; repeat first | omega | split,
        Or.inl ⟨by omega, by dsimp only [star4Color]; repeat first | omega | split⟩⟩)
      hG
  have hnd0 (i : ℕ) (hi : i ≠ 0) :
      ¬ (pathGraph k).IsDominatingSet {x : Fin k | star4Color k x.val = i} :=
    not_dom_of_eq (star4Color k) i 0 (by omega) (by omega) (fun h ↦ absurd h (by omega))
      (fun _ ↦ by rw [Nat.zero_add, hc1]; omega)
  have hnadj0 {a b : ℕ} {P : Prop} (hP : ¬ P) (ha : a ≠ 0) (hb : b ≠ 0) :
      (∀ n < k, star4Color k n ≠ a → star4Color k n ≠ b →
        (0 < n ∧ (star4Color k (n - 1) = a ∨ star4Color k (n - 1) = b)) ∨
        (n + 1 < k ∧ (star4Color k (n + 1) = a ∨ star4Color k (n + 1) = b))) ↔ P :=
    not_step_dom_iff_of_eq (star4Color k) hP 0 (by omega) (by omega)
      (fun h ↦ absurd h (by omega)) (fun _ ↦ by rw [Nat.zero_add, hc1]; omega)
  refine definesCPGraph_of_nat_color k 4 (starGraph (0 : Fin 4)) (Equiv.refl (Fin 4))
    (star4Color k) (fun n _ ↦ by dsimp only [star4Color]; repeat first | omega | split)
    (fin4_elim ⟨0, by omega, hc0⟩ ⟨k - 4, by omega, hck4⟩
      ⟨k - 3, by omega, hck3⟩ ⟨k - 2, by omega, hck2⟩)
    (fin4_elim
      (not_dom_of_eq (star4Color k) 0 (k - 3) (by omega) (by omega)
        (fun _ ↦ by rw [show k - 3 - 1 = k - 4 by omega]; omega)
        (fun _ ↦ by rw [show k - 3 + 1 = k - 2 by omega]; omega))
      (hnd0 1 (by omega)) (hnd0 2 (by omega)) (hnd0 3 (by omega)))
    (by decide)
    (fin4_pairs
      (hadj_pos (by decide)) (hadj_pos (by decide)) (hadj_pos (by decide))
      (hnadj0 (by decide) (by omega) (by omega))
      (hnadj0 (by decide) (by omega) (by omega))
      (hnadj0 (by decide) (by omega) (by omega)))

private def k3Color (k n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n = k - 3 then 0
  else if n = 1 then 1
  else if n = k - 1 then 1
  else if n = k - 2 then 2
  else if n = k - 4 then 2
  else (k - 1 - n) % 3

private lemma step_dom_K3 {k : ℕ} (hk : 6 ≤ k) (color : ℕ → ℕ)
    (hpref : ∀ n < 2, color n = n)
    (hsuff0 : color (k - 4) = 2)
    (hsuff1 : color (k - 3) = 0)
    (hsuff2 : color (k - 2) = 2)
    (hsuff3 : color (k - 1) = 1)
    (hmid : ∀ n, 2 ≤ n → n + 4 < k → color n = (k - 1 - n) % 3)
    {i j : Fin 3} (hij : i < j) :
    (∀ n < k, color n ≠ i.val → color n ≠ j.val →
      (0 < n ∧ (color (n - 1) = i.val ∨ color (n - 1) = j.val)) ∨
      (n + 1 < k ∧ (color (n + 1) = i.val ∨ color (n + 1) = j.val))) ↔
      (⊤ : SimpleGraph (Fin 3)).Adj i j := by
  refine iff_of_true (fun n hn hni hnj ↦ ?_) (Fin.ne_of_lt hij)
  have hi3 : i.val < 3 := i.isLt
  have hj3 : j.val < 3 := j.isLt
  have hij' : i.val < j.val := hij
  by_cases hn2 : n < 2
  · have hcn : color n = n := hpref n hn2
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · right; refine ⟨by omega, ?_⟩; rw [hpref 1 (by omega)]; omega
    · left; refine ⟨by omega, ?_⟩; rw [hpref 0 (by omega)]; omega
  · by_cases hn4 : n + 4 < k
    · right; refine ⟨by omega, ?_⟩
      by_cases hn5 : n + 5 < k
      · rw [hmid n (by omega) hn4, hmid (n + 1) (by omega) hn5] at *; omega
      · have hn_eq : n = k - 5 := by omega
        have hn1_eq : n + 1 = k - 4 := by omega
        have hc5 : color n = 1 := by rw [hmid n (by omega) hn4, hn_eq]; omega
        rw [hn1_eq, hsuff0]; omega
    · rcases (by omega : n = k - 4 ∨ n = k - 3 ∨ n = k - 2 ∨ n = k - 1) with
        rfl | rfl | rfl | rfl
      · right; refine ⟨by omega, ?_⟩
        rw [show k - 4 + 1 = k - 3 by omega, hsuff1]; omega
      · right; refine ⟨by omega, ?_⟩
        rw [show k - 3 + 1 = k - 2 by omega, hsuff2]; omega
      · right; refine ⟨by omega, ?_⟩
        rw [show k - 2 + 1 = k - 1 by omega, hsuff3]; omega
      · left; refine ⟨by omega, ?_⟩
        rw [show k - 1 - 1 = k - 2 by omega, hsuff2]; omega

/-- For $k \ge 6$, the path $P_k$ defines $K_3$. -/
theorem definesCPGraph_top_fin_three_of_six_le {k : ℕ} (hk : 6 ≤ k) :
    DefinesCPGraph k (⊤ : SimpleGraph (Fin 3)) := by
  have hc0 : k3Color k 0 = 0 := rfl
  have hc1 : k3Color k 1 = 1 := by dsimp only [k3Color]; repeat first | omega | split
  have hck4 : k3Color k (k - 4) = 2 := by dsimp only [k3Color]; repeat first | omega | split
  have hck3 : k3Color k (k - 3) = 0 := by dsimp only [k3Color]; repeat first | omega | split
  have hck2 : k3Color k (k - 2) = 2 := by dsimp only [k3Color]; repeat first | omega | split
  have hck1 : k3Color k (k - 1) = 1 := by dsimp only [k3Color]; repeat first | omega | split
  refine definesCPGraph_of_nat_color k 3 (⊤ : SimpleGraph (Fin 3)) (Equiv.refl (Fin 3))
    (k3Color k) (fun n _ ↦ by dsimp only [k3Color]; repeat first | omega | split)
    (fin3_elim ⟨0, by omega, hc0⟩ ⟨1, by omega, hc1⟩ ⟨k - 2, by omega, hck2⟩)
    (fin3_elim
      (not_dom_of_eq (k3Color k) 0 (k - 1) (by omega) (by omega)
        (fun _ ↦ by rw [show k - 1 - 1 = k - 2 by omega]; omega)
        (fun hlt ↦ absurd hlt (by omega)))
      (not_dom_of_eq (k3Color k) 1 (k - 3) (by omega) (by omega)
        (fun _ ↦ by rw [show k - 3 - 1 = k - 4 by omega]; omega)
        (fun _ ↦ by rw [show k - 3 + 1 = k - 2 by omega]; omega))
      (not_dom_of_eq (k3Color k) 2 0 (by omega) (by omega)
        (fun h ↦ absurd h (by omega)) (fun _ ↦ by rw [Nat.zero_add, hc1]; omega)))
    (by decide)
    (fun i j hij ↦ step_dom_K3 hk (k3Color k)
      (fun n hn ↦ by rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> assumption)
      hck4 hck3 hck2 hck1
      (fun n hn1 hn2 ↦ by dsimp only [k3Color]; repeat first | omega | split) hij)

private def diamondEquiv : Fin 4 ≃ Fin 4 :=
  Equiv.mk (fun | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3)
    (fun | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 3) (by decide) (by decide)

private def diamondColor (k n : ℕ) : ℕ :=
  if n = k - 4 then 2 else if n = k - 3 then 3 else if n % 2 = 0 then 0 else 1

/-- For $k \ge 6$, the path $P_k$ defines $K_4 - e$ (`diamondGraph`). -/
theorem definesCPGraph_diamondGraph_of_six_le {k : ℕ} (hk : 6 ≤ k) :
    DefinesCPGraph k diamondGraph := by
  let pref : Fin 2 → ℕ := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1
  let suffEven : Fin 4 → ℕ := fun | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 1
  let suffOdd : Fin 4 → ℕ := fun | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 0
  let adjMat : Fin 4 → Fin 4 → Bool :=
    fun i j ↦ decide (diamondGraph.Adj (diamondEquiv i) (diamondEquiv j))
  have hc0 : diamondColor k 0 = 0 := by dsimp only [diamondColor]; repeat first | omega | split
  have hc1 : diamondColor k 1 = 1 := by dsimp only [diamondColor]; repeat first | omega | split
  have hck4 : diamondColor k (k - 4) = 2 := by
    dsimp only [diamondColor]; repeat first | omega | split
  have hck3 : diamondColor k (k - 3) = 3 := by
    dsimp only [diamondColor]; repeat first | omega | split
  have hmid : ∀ m : ℕ, 1 ≤ m → m + 4 < k →
      diamondColor k m = if (m + 0) % 2 = 0 then 0 else 1 := fun m hm1 hm4 ↦ by
    dsimp only [diamondColor]; repeat first | omega | split
  have hpref_eq : ∀ n : Fin 2, diamondColor k n.val = pref n := fun ⟨n, hn⟩ ↦ by
    rcases n with _ | _ | _ <;> first | exact hc0 | exact hc1 | (exfalso; omega)
  have hstep_suff (suff : Fin 4 → ℕ) (leftCol : Option ℕ)
      (hsuff_eq : ∀ s : Fin 4, diamondColor k (k - 4 + s.val) = suff s)
      (hsuff_ok : suffDomCheckBool 4 4 adjMat suff leftCol = true)
      (hleft_ok : ∀ l, leftCol = some l → 0 < k - 4 ∧ diamondColor k (k - 4 - 1) = l)
      {i j : Fin 4} (hG : diamondGraph.Adj (diamondEquiv i) (diamondEquiv j)) :=
    step_dom_of_prefix_suffix_alt (B := 2) (S := 4) (c₁ := 0) (c₂ := 1) (shift := 0)
      (diamondColor k) pref suff none leftCol (by omega) (by omega) hpref_eq
      (by decide : prefDomCheckBool 2 4 adjMat pref none = true) (fun _ hr ↦ by cases hr)
      hsuff_eq hsuff_ok hleft_ok (by decide : edgeCoverCheckBool 4 0 1 adjMat = true) hmid hG
  have hadj_pos {i j : Fin 4} (hG : diamondGraph.Adj (diamondEquiv i) (diamondEquiv j)) :
      (∀ n < k, diamondColor k n ≠ i.val → diamondColor k n ≠ j.val →
        (0 < n ∧ (diamondColor k (n - 1) = i.val ∨ diamondColor k (n - 1) = j.val)) ∨
        (n + 1 < k ∧ (diamondColor k (n + 1) = i.val ∨ diamondColor k (n + 1) = j.val))) ↔
        diamondGraph.Adj (diamondEquiv i) (diamondEquiv j) := by
    by_cases hpar : k % 2 = 0
    · have hck5 : diamondColor k (k - 5) = 1 := by
        rw [hmid (k - 5) (by omega) (by omega)]; split <;> omega
      have hck2 : diamondColor k (k - 2) = 0 := by
        dsimp only [diamondColor]; repeat first | omega | split
      have hck1 : diamondColor k (k - 1) = 1 := by
        dsimp only [diamondColor]; repeat first | omega | split
      exact hstep_suff suffEven (some 1)
        (fun ⟨s, hs⟩ ↦ by
          rcases s with _ | _ | _ | _ | _
          · rw [show k - 4 + 0 = k - 4 by omega]; exact hck4
          · rw [show k - 4 + 1 = k - 3 by omega]; exact hck3
          · rw [show k - 4 + 2 = k - 2 by omega]; exact hck2
          · rw [show k - 4 + 3 = k - 1 by omega]; exact hck1
          · exfalso; omega)
        (by decide)
        (fun l hl ↦ ⟨by omega, by
          cases hl; rw [show k - 4 - 1 = k - 5 by omega]; exact hck5⟩) hG
    · have hck5 : diamondColor k (k - 5) = 0 := by
        rw [hmid (k - 5) (by omega) (by omega)]; split <;> omega
      have hck2 : diamondColor k (k - 2) = 1 := by
        dsimp only [diamondColor]; repeat first | omega | split
      have hck1 : diamondColor k (k - 1) = 0 := by
        dsimp only [diamondColor]; repeat first | omega | split
      exact hstep_suff suffOdd (some 0)
        (fun ⟨s, hs⟩ ↦ by
          rcases s with _ | _ | _ | _ | _
          · rw [show k - 4 + 0 = k - 4 by omega]; exact hck4
          · rw [show k - 4 + 1 = k - 3 by omega]; exact hck3
          · rw [show k - 4 + 2 = k - 2 by omega]; exact hck2
          · rw [show k - 4 + 3 = k - 1 by omega]; exact hck1
          · exfalso; omega)
        (by decide)
        (fun l hl ↦ ⟨by omega, by
          cases hl; rw [show k - 4 - 1 = k - 5 by omega]; exact hck5⟩) hG
  have hnd0 (i : ℕ) (hi0 : i ≠ 0) (hi1 : i ≠ 1) :
      ¬ (pathGraph k).IsDominatingSet {x : Fin k | diamondColor k x.val = i} :=
    not_dom_of_eq (diamondColor k) i 0 (by omega) (by omega) (fun h ↦ absurd h (by omega))
      (fun _ ↦ by rw [Nat.zero_add, hc1]; omega)
  refine definesCPGraph_of_nat_color k 4 diamondGraph diamondEquiv (diamondColor k)
    (fun n _ ↦ by dsimp only [diamondColor]; repeat first | omega | split)
    (fin4_elim ⟨0, by omega, hc0⟩ ⟨1, by omega, hc1⟩ ⟨k - 4, by omega, hck4⟩
      ⟨k - 3, by omega, hck3⟩)
    (fin4_elim
      (by by_cases hpar : k % 2 = 0
          · have hck5 : diamondColor k (k - 5) = 1 := by
              rw [hmid (k - 5) (by omega) (by omega)]; split <;> omega
            exact not_dom_of_eq (diamondColor k) 0 (k - 4) (by omega) (by omega)
              (fun _ ↦ by rw [show k - 4 - 1 = k - 5 by omega]; omega)
              (fun _ ↦ by rw [show k - 4 + 1 = k - 3 by omega]; omega)
          · have hck2 : diamondColor k (k - 2) = 1 := by
              dsimp only [diamondColor]; repeat first | omega | split
            exact not_dom_of_eq (diamondColor k) 0 (k - 3) (by omega) (by omega)
              (fun _ ↦ by rw [show k - 3 - 1 = k - 4 by omega]; omega)
              (fun _ ↦ by rw [show k - 3 + 1 = k - 2 by omega]; omega))
      (by by_cases hpar : k % 2 = 0
          · have hck2 : diamondColor k (k - 2) = 0 := by
              dsimp only [diamondColor]; repeat first | omega | split
            exact not_dom_of_eq (diamondColor k) 1 (k - 3) (by omega) (by omega)
              (fun _ ↦ by rw [show k - 3 - 1 = k - 4 by omega]; omega)
              (fun _ ↦ by rw [show k - 3 + 1 = k - 2 by omega]; omega)
          · have hck5 : diamondColor k (k - 5) = 0 := by
              rw [hmid (k - 5) (by omega) (by omega)]; split <;> omega
            exact not_dom_of_eq (diamondColor k) 1 (k - 4) (by omega) (by omega)
              (fun _ ↦ by rw [show k - 4 - 1 = k - 5 by omega]; omega)
              (fun _ ↦ by rw [show k - 4 + 1 = k - 3 by omega]; omega))
      (hnd0 2 (by omega) (by omega)) (hnd0 3 (by omega) (by omega)))
    (by decide)
    (fin4_pairs
      (hadj_pos (by decide)) (hadj_pos (by decide)) (hadj_pos (by decide))
      (hadj_pos (by decide)) (hadj_pos (by decide))
      (not_step_dom_iff_of_eq (diamondColor k) (by decide) 0 (by omega) (by omega)
        (fun h ↦ absurd h (by omega)) (fun _ ↦ by rw [Nat.zero_add, hc1]; omega)))

private def sumP2P3Equiv : Fin 5 ≃ Fin 2 ⊕ Fin 3 :=
  Equiv.mk (fun | 0 => .inr 1 | 1 => .inl 0 | 2 => .inr 0 | 3 => .inr 2 | 4 => .inl 1)
    (fun | .inl 0 => 1 | .inl 1 => 4 | .inr 0 => 2 | .inr 1 => 0 | .inr 2 => 3)
    (by decide) (by decide)

private def sumP2P3Color (d n : ℕ) : ℕ :=
  if n = 1 ∨ n = 2 * d + 5 then 1
  else if n = 2 * d + 6 then 2
  else if n = 2 * d + 7 then 3
  else if n = 2 * d + 9 ∨ (n < 2 * d + 8 ∧ n % 2 = 0) then 0
  else 4

private lemma definesCPGraph_pathGraph_two_sum_three_of_even_base {k d : ℕ}
    (hkd : k = 2 * d + 10 ∨ k = 2 * d + 11) :
    DefinesCPGraph k (pathGraph 2 ⊕g pathGraph 3) := by
  let pref : Fin 3 → ℕ := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 0
  let suffEven : Fin 6 → ℕ :=
    fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3 | ⟨4, _⟩ => 4 | ⟨5, _⟩ => 0
  let suffOdd : Fin 7 → ℕ := fun
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3
    | ⟨4, _⟩ => 4 | ⟨5, _⟩ => 0 | ⟨6, _⟩ => 4
  let adjMat : Fin 5 → Fin 5 → Bool :=
    fun i j ↦ decide ((pathGraph 2 ⊕g pathGraph 3).Adj (sumP2P3Equiv i) (sumP2P3Equiv j))
  have hc0 : sumP2P3Color d 0 = 0 := by dsimp only [sumP2P3Color]; repeat first | omega | split
  have hc1 : sumP2P3Color d 1 = 1 := by dsimp only [sumP2P3Color]; repeat first | omega | split
  have hc2 : sumP2P3Color d 2 = 0 := by dsimp only [sumP2P3Color]; repeat first | omega | split
  have hc3 : sumP2P3Color d 3 = 4 := by dsimp only [sumP2P3Color]; repeat first | omega | split
  have hmid_d : ∀ x : ℕ, 2 ≤ x → x < 2 * d + 4 →
      sumP2P3Color d x = if (x + 0) % 2 = 0 then 0 else 4 := fun x hx2 hx4 ↦ by
    dsimp only [sumP2P3Color]; repeat first | omega | split
  have hcd3 : sumP2P3Color d (2 * d + 3) = 4 := by
    dsimp only [sumP2P3Color]; repeat first | omega | split
  have hcd4 : sumP2P3Color d (2 * d + 4) = 0 := by
    dsimp only [sumP2P3Color]; repeat first | omega | split
  have hcd5 : sumP2P3Color d (2 * d + 5) = 1 := by
    dsimp only [sumP2P3Color]; repeat first | omega | split
  have hcd6 : sumP2P3Color d (2 * d + 6) = 2 := by
    dsimp only [sumP2P3Color]; repeat first | omega | split
  have hcd7 : sumP2P3Color d (2 * d + 7) = 3 := by
    dsimp only [sumP2P3Color]; repeat first | omega | split
  have hcd8 : sumP2P3Color d (2 * d + 8) = 4 := by
    dsimp only [sumP2P3Color]; repeat first | omega | split
  have hcd9 : sumP2P3Color d (2 * d + 9) = 0 := by
    dsimp only [sumP2P3Color]; repeat first | omega | split
  have hcd10 : sumP2P3Color d (2 * d + 10) = 4 := by
    dsimp only [sumP2P3Color]; repeat first | omega | split
  have hpref_eq : ∀ n : Fin 3, sumP2P3Color d n.val = pref n := fun ⟨n, hn⟩ ↦ by
    rcases n with _ | _ | _ | _ <;>
      first | exact hc0 | exact hc1 | exact hc2 | (exfalso; omega)
  have hadj_pos {i j : Fin 5}
      (hG : (pathGraph 2 ⊕g pathGraph 3).Adj (sumP2P3Equiv i) (sumP2P3Equiv j)) :
      (∀ n < k, sumP2P3Color d n ≠ i.val → sumP2P3Color d n ≠ j.val →
        (0 < n ∧ (sumP2P3Color d (n - 1) = i.val ∨ sumP2P3Color d (n - 1) = j.val)) ∨
        (n + 1 < k ∧ (sumP2P3Color d (n + 1) = i.val ∨ sumP2P3Color d (n + 1) = j.val))) ↔
        (pathGraph 2 ⊕g pathGraph 3).Adj (sumP2P3Equiv i) (sumP2P3Equiv j) := by
    rcases hkd with rfl | rfl
    · refine step_dom_of_prefix_suffix_alt (B := 3) (S := 6) (c₁ := 0) (c₂ := 4) (shift := 0)
        (sumP2P3Color d) pref suffEven (some 4) (some 4) (by omega) (by omega) hpref_eq
        (by decide : prefDomCheckBool 3 5 adjMat pref (some 4) = true)
        (fun r hr ↦ ⟨by omega, by cases hr; exact hc3⟩)
        (fun ⟨s, hs⟩ ↦ by
          rcases s with _ | _ | _ | _ | _ | _ | _
          · rw [show 2 * d + 10 - 6 + 0 = 2 * d + 4 by omega]; exact hcd4
          · rw [show 2 * d + 10 - 6 + 1 = 2 * d + 5 by omega]; exact hcd5
          · rw [show 2 * d + 10 - 6 + 2 = 2 * d + 6 by omega]; exact hcd6
          · rw [show 2 * d + 10 - 6 + 3 = 2 * d + 7 by omega]; exact hcd7
          · rw [show 2 * d + 10 - 6 + 4 = 2 * d + 8 by omega]; exact hcd8
          · rw [show 2 * d + 10 - 6 + 5 = 2 * d + 9 by omega]; exact hcd9
          · exfalso; omega)
        (by decide : suffDomCheckBool 6 5 adjMat suffEven (some 4) = true)
        (fun l hl ↦ ⟨by omega, by
          cases hl; rw [show 2 * d + 10 - 6 - 1 = 2 * d + 3 by omega]; exact hcd3⟩)
        (by decide : edgeCoverCheckBool 5 0 4 adjMat = true)
        (fun x hx2 hx6 ↦ hmid_d x hx2 (by omega)) hG
    · refine step_dom_of_prefix_suffix_alt (B := 3) (S := 7) (c₁ := 0) (c₂ := 4) (shift := 0)
        (sumP2P3Color d) pref suffOdd (some 4) (some 4) (by omega) (by omega) hpref_eq
        (by decide : prefDomCheckBool 3 5 adjMat pref (some 4) = true)
        (fun r hr ↦ ⟨by omega, by cases hr; exact hc3⟩)
        (fun ⟨s, hs⟩ ↦ by
          rcases s with _ | _ | _ | _ | _ | _ | _ | _
          · rw [show 2 * d + 11 - 7 + 0 = 2 * d + 4 by omega]; exact hcd4
          · rw [show 2 * d + 11 - 7 + 1 = 2 * d + 5 by omega]; exact hcd5
          · rw [show 2 * d + 11 - 7 + 2 = 2 * d + 6 by omega]; exact hcd6
          · rw [show 2 * d + 11 - 7 + 3 = 2 * d + 7 by omega]; exact hcd7
          · rw [show 2 * d + 11 - 7 + 4 = 2 * d + 8 by omega]; exact hcd8
          · rw [show 2 * d + 11 - 7 + 5 = 2 * d + 9 by omega]; exact hcd9
          · rw [show 2 * d + 11 - 7 + 6 = 2 * d + 10 by omega]; exact hcd10
          · exfalso; omega)
        (by decide : suffDomCheckBool 7 5 adjMat suffOdd (some 4) = true)
        (fun l hl ↦ ⟨by omega, by
          cases hl; rw [show 2 * d + 11 - 7 - 1 = 2 * d + 3 by omega]; exact hcd3⟩)
        (by decide : edgeCoverCheckBool 5 0 4 adjMat = true)
        (fun x hx2 hx7 ↦ hmid_d x hx2 (by omega)) hG
  have hnd0 (i : ℕ) (hi0 : i ≠ 0) (hi1 : i ≠ 1) :
      ¬ (pathGraph k).IsDominatingSet {x : Fin k | sumP2P3Color d x.val = i} :=
    not_dom_of_eq (sumP2P3Color d) i 0 (by omega) (by omega) (fun h ↦ absurd h (by omega))
      (fun _ ↦ by rw [Nat.zero_add, hc1]; omega)
  have hnadj0 {a b : ℕ} {P : Prop} (hP : ¬ P)
      (ha0 : a ≠ 0) (ha1 : a ≠ 1) (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
      (∀ n < k, sumP2P3Color d n ≠ a → sumP2P3Color d n ≠ b →
        (0 < n ∧ (sumP2P3Color d (n - 1) = a ∨ sumP2P3Color d (n - 1) = b)) ∨
        (n + 1 < k ∧ (sumP2P3Color d (n + 1) = a ∨ sumP2P3Color d (n + 1) = b))) ↔ P :=
    not_step_dom_iff_of_eq (sumP2P3Color d) hP 0 (by omega) (by omega)
      (fun h ↦ absurd h (by omega)) (fun _ ↦ by rw [Nat.zero_add, hc1]; omega)
  have hnadj_end {a b : ℕ} {P : Prop} (hP : ¬ P)
      (ha0 : a ≠ 0) (ha4 : a ≠ 4) (hb0 : b ≠ 0) (hb4 : b ≠ 4) :
      (∀ n < k, sumP2P3Color d n ≠ a → sumP2P3Color d n ≠ b →
        (0 < n ∧ (sumP2P3Color d (n - 1) = a ∨ sumP2P3Color d (n - 1) = b)) ∨
        (n + 1 < k ∧ (sumP2P3Color d (n + 1) = a ∨ sumP2P3Color d (n + 1) = b))) ↔ P :=
    not_step_dom_iff_of_eq (sumP2P3Color d) hP (2 * d + 9) (by omega) (by omega)
      (fun _ ↦ by rw [show 2 * d + 9 - 1 = 2 * d + 8 by omega]; omega)
      (fun _ ↦ by rw [show 2 * d + 9 + 1 = 2 * d + 10 by omega]; omega)
  refine definesCPGraph_of_nat_color k 5 (pathGraph 2 ⊕g pathGraph 3) sumP2P3Equiv
    (sumP2P3Color d) (fun n _ ↦ by dsimp only [sumP2P3Color]; repeat first | omega | split)
    (fin5_elim ⟨0, by omega, hc0⟩ ⟨1, by omega, hc1⟩ ⟨2 * d + 6, by omega, hcd6⟩
      ⟨2 * d + 7, by omega, hcd7⟩ ⟨2 * d + 8, by omega, hcd8⟩)
    (fin5_elim
      (not_dom_of_eq (sumP2P3Color d) 0 (2 * d + 6) (by omega) (by omega)
        (fun _ ↦ by rw [show 2 * d + 6 - 1 = 2 * d + 5 by omega]; omega)
        (fun _ ↦ by rw [show 2 * d + 6 + 1 = 2 * d + 7 by omega]; omega))
      (not_dom_of_eq (sumP2P3Color d) 1 (2 * d + 8) (by omega) (by omega)
        (fun _ ↦ by rw [show 2 * d + 8 - 1 = 2 * d + 7 by omega]; omega)
        (fun _ ↦ by rw [show 2 * d + 8 + 1 = 2 * d + 9 by omega]; omega))
      (hnd0 2 (by omega) (by omega)) (hnd0 3 (by omega) (by omega)) (hnd0 4 (by omega) (by omega)))
    (by decide)
    (fin5_pairs
      (not_step_dom_iff_of_eq (sumP2P3Color d) (by decide) (2 * d + 7) (by omega) (by omega)
        (fun _ ↦ by rw [show 2 * d + 7 - 1 = 2 * d + 6 by omega]; omega)
        (fun _ ↦ by rw [show 2 * d + 7 + 1 = 2 * d + 8 by omega]; omega))
      (hadj_pos (by decide)) (hadj_pos (by decide))
      (not_step_dom_iff_of_eq (sumP2P3Color d) (by decide) (2 * d + 6) (by omega) (by omega)
        (fun _ ↦ by rw [show 2 * d + 6 - 1 = 2 * d + 5 by omega]; omega)
        (fun _ ↦ by rw [show 2 * d + 6 + 1 = 2 * d + 7 by omega]; omega))
      (hnadj_end (by decide) (by omega) (by omega) (by omega) (by omega))
      (hnadj_end (by decide) (by omega) (by omega) (by omega) (by omega))
      (hadj_pos (by decide))
      (hnadj0 (by decide) (by omega) (by omega) (by omega) (by omega))
      (hnadj0 (by decide) (by omega) (by omega) (by omega) (by omega))
      (hnadj0 (by decide) (by omega) (by omega) (by omega) (by omega)))

/-- For $k \ge 6$, the path $P_k$ defines $P_2 \cup P_3$. -/
theorem definesCPGraph_pathGraph_two_sum_three_of_six_le {k : ℕ} (hk : 6 ≤ k) :
    DefinesCPGraph k (pathGraph 2 ⊕g pathGraph 3) := by
  rcases (by omega : k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ 10 ≤ k) with
    rfl | rfl | rfl | rfl | hk10
  · exact definesCPGraph_of_surj ![0, 1, 2, 3, 4, 0] (by decide) sumP2P3Equiv
      (by decide) (by decide) (by decide)
  · exact definesCPGraph_of_surj ![0, 1, 2, 3, 4, 0, 4] (by decide) sumP2P3Equiv
      (by decide) (by decide) (by decide)
  · exact definesCPGraph_of_surj ![0, 1, 0, 1, 2, 3, 4, 0] (by decide) sumP2P3Equiv
      (by decide) (by decide) (by decide)
  · exact definesCPGraph_of_surj ![0, 1, 0, 1, 2, 3, 4, 0, 4] (by decide) sumP2P3Equiv
      (by decide) (by decide) (by decide)
  · exact definesCPGraph_pathGraph_two_sum_three_of_even_base (d := (k - 10) / 2) (by omega)

end OrderSix

/-! ### 2. Paths of Order at Least Seven -/

section OrderSeven

private def pathFourEquiv : Fin 4 ≃ Fin 4 :=
  Equiv.mk (fun | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3)
    (fun | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 3) (by decide) (by decide)

private def pathFourColor (k n : ℕ) : ℕ :=
  if n = 0 ∨ n = k - 3 ∨ n = k - 1 then 0
  else if n = 1 ∨ n = k - 4 then 1
  else if n = k - 5 then 2
  else if n = k - 2 then 3
  else if (k - 1 - n) % 2 = 0 then 0
  else 1

private lemma definesCPGraph_pathGraph_four_of_nine_le {k : ℕ} (hk : 9 ≤ k) :
    DefinesCPGraph k (pathGraph 4) := by
  let prefEven : Fin 3 → ℕ := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1
  let prefOdd : Fin 3 → ℕ := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 0
  let suff : Fin 5 → ℕ := fun | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 3 | ⟨4, _⟩ => 0
  let adjMat : Fin 4 → Fin 4 → Bool :=
    fun i j ↦ decide ((pathGraph 4).Adj (pathFourEquiv i) (pathFourEquiv j))
  have hc0 : pathFourColor k 0 = 0 := by dsimp only [pathFourColor]; repeat first | omega | split
  have hc1 : pathFourColor k 1 = 1 := by dsimp only [pathFourColor]; repeat first | omega | split
  have hmid_raw : ∀ m : ℕ, 2 ≤ m → m + 5 < k →
      pathFourColor k m = if (k - 1 - m) % 2 = 0 then 0 else 1 := fun m hm2 hm5 ↦ by
    dsimp only [pathFourColor]; repeat first | omega | split
  have hck6 : pathFourColor k (k - 6) = 1 := by
    rw [hmid_raw (k - 6) (by omega) (by omega)]; split <;> omega
  have hck5 : pathFourColor k (k - 5) = 2 := by
    dsimp only [pathFourColor]; repeat first | omega | split
  have hck4 : pathFourColor k (k - 4) = 1 := by
    dsimp only [pathFourColor]; repeat first | omega | split
  have hck3 : pathFourColor k (k - 3) = 0 := by
    dsimp only [pathFourColor]; repeat first | omega | split
  have hck2 : pathFourColor k (k - 2) = 3 := by
    dsimp only [pathFourColor]; repeat first | omega | split
  have hck1 : pathFourColor k (k - 1) = 0 := by
    dsimp only [pathFourColor]; repeat first | omega | split
  have hsuff_eq : ∀ s : Fin 5, pathFourColor k (k - 5 + s.val) = suff s := fun ⟨s, hs⟩ ↦ by
    rcases s with _ | _ | _ | _ | _ | _
    · rw [show k - 5 + 0 = k - 5 by omega]; exact hck5
    · rw [show k - 5 + 1 = k - 4 by omega]; exact hck4
    · rw [show k - 5 + 2 = k - 3 by omega]; exact hck3
    · rw [show k - 5 + 3 = k - 2 by omega]; exact hck2
    · rw [show k - 5 + 4 = k - 1 by omega]; exact hck1
    · exfalso; omega
  have hleft_ok : ∀ l, (some 1 : Option ℕ) = some l →
      0 < k - 5 ∧ pathFourColor k (k - 5 - 1) = l :=
    fun l hl ↦ ⟨by omega, by cases hl; rw [show k - 5 - 1 = k - 6 by omega]; exact hck6⟩
  have hstep_pref (shift : ℕ) (pref : Fin 3 → ℕ) (rightCol : Option ℕ)
      (hpref_eq : ∀ n : Fin 3, pathFourColor k n.val = pref n)
      (hpref_ok : prefDomCheckBool 3 4 adjMat pref rightCol = true)
      (hright_ok : ∀ r, rightCol = some r → 3 < k ∧ pathFourColor k 3 = r)
      (hmid : ∀ m : ℕ, 2 ≤ m → m + 5 < k →
        pathFourColor k m = if (m + shift) % 2 = 0 then 0 else 1)
      {i j : Fin 4} (hG : (pathGraph 4).Adj (pathFourEquiv i) (pathFourEquiv j)) :=
    step_dom_of_prefix_suffix_alt (B := 3) (S := 5) (c₁ := 0) (c₂ := 1) (shift := shift)
      (pathFourColor k) pref suff rightCol (some 1) (by omega) (by omega) hpref_eq hpref_ok
      hright_ok hsuff_eq (by decide : suffDomCheckBool 5 4 adjMat suff (some 1) = true) hleft_ok
      (by decide : edgeCoverCheckBool 4 0 1 adjMat = true) hmid hG
  have hadj_pos {i j : Fin 4} (hG : (pathGraph 4).Adj (pathFourEquiv i) (pathFourEquiv j)) :
      (∀ n < k, pathFourColor k n ≠ i.val → pathFourColor k n ≠ j.val →
        (0 < n ∧ (pathFourColor k (n - 1) = i.val ∨ pathFourColor k (n - 1) = j.val)) ∨
        (n + 1 < k ∧ (pathFourColor k (n + 1) = i.val ∨ pathFourColor k (n + 1) = j.val))) ↔
        (pathGraph 4).Adj (pathFourEquiv i) (pathFourEquiv j) := by
    by_cases hpar : k % 2 = 0
    · have hmid_even : ∀ m : ℕ, 2 ≤ m → m + 5 < k →
          pathFourColor k m = if (m + 1) % 2 = 0 then 0 else 1 := fun m hm2 hm5 ↦ by
        rw [hmid_raw m hm2 hm5]; split <;> split <;> omega
      have hc2 : pathFourColor k 2 = 1 := by rw [hmid_even 2 (by omega) (by omega)]; rfl
      have hc3 : pathFourColor k 3 = 0 := by rw [hmid_even 3 (by omega) (by omega)]; rfl
      exact hstep_pref 1 prefEven (some 0)
        (fun ⟨n, hn⟩ ↦ by
          rcases n with _ | _ | _ | _ <;>
            first | exact hc0 | exact hc1 | exact hc2 | (exfalso; omega))
        (by decide) (fun r hr ↦ ⟨by omega, by cases hr; exact hc3⟩) hmid_even hG
    · have hmid_odd : ∀ m : ℕ, 2 ≤ m → m + 5 < k →
          pathFourColor k m = if (m + 0) % 2 = 0 then 0 else 1 := fun m hm2 hm5 ↦ by
        rw [hmid_raw m hm2 hm5]; split <;> split <;> omega
      have hc2 : pathFourColor k 2 = 0 := by rw [hmid_odd 2 (by omega) (by omega)]; rfl
      have hc3 : pathFourColor k 3 = 1 := by rw [hmid_odd 3 (by omega) (by omega)]; rfl
      exact hstep_pref 0 prefOdd (some 1)
        (fun ⟨n, hn⟩ ↦ by
          rcases n with _ | _ | _ | _ <;>
            first | exact hc0 | exact hc1 | exact hc2 | (exfalso; omega))
        (by decide) (fun r hr ↦ ⟨by omega, by cases hr; exact hc3⟩) hmid_odd hG
  have hnd0 (i : ℕ) (hi0 : i ≠ 0) (hi1 : i ≠ 1) :
      ¬ (pathGraph k).IsDominatingSet {x : Fin k | pathFourColor k x.val = i} :=
    not_dom_of_eq (pathFourColor k) i 0 (by omega) (by omega) (fun h ↦ absurd h (by omega))
      (fun _ ↦ by rw [Nat.zero_add, hc1]; omega)
  refine definesCPGraph_of_nat_color k 4 (pathGraph 4) pathFourEquiv (pathFourColor k)
    (fun n _ ↦ by dsimp only [pathFourColor]; repeat first | omega | split)
    (fin4_elim ⟨0, by omega, hc0⟩ ⟨1, by omega, hc1⟩ ⟨k - 5, by omega, hck5⟩
      ⟨k - 2, by omega, hck2⟩)
    (fin4_elim
      (not_dom_of_eq (pathFourColor k) 0 (k - 5) (by omega) (by omega)
        (fun _ ↦ by rw [show k - 5 - 1 = k - 6 by omega]; omega)
        (fun _ ↦ by rw [show k - 5 + 1 = k - 4 by omega]; omega))
      (not_dom_of_eq (pathFourColor k) 1 (k - 2) (by omega) (by omega)
        (fun _ ↦ by rw [show k - 2 - 1 = k - 3 by omega]; omega)
        (fun _ ↦ by rw [show k - 2 + 1 = k - 1 by omega]; omega))
      (hnd0 2 (by omega) (by omega)) (hnd0 3 (by omega) (by omega)))
    (by decide)
    (fin4_pairs
      (hadj_pos (by decide)) (hadj_pos (by decide))
      (not_step_dom_iff_of_eq (pathFourColor k) (by decide) (k - 5) (by omega) (by omega)
        (fun _ ↦ by rw [show k - 5 - 1 = k - 6 by omega]; omega)
        (fun _ ↦ by rw [show k - 5 + 1 = k - 4 by omega]; omega))
      (not_step_dom_iff_of_eq (pathFourColor k) (by decide) (k - 2) (by omega) (by omega)
        (fun _ ↦ by rw [show k - 2 - 1 = k - 3 by omega]; omega)
        (fun _ ↦ by rw [show k - 2 + 1 = k - 1 by omega]; omega))
      (hadj_pos (by decide))
      (not_step_dom_iff_of_eq (pathFourColor k) (by decide) 0 (by omega) (by omega)
        (fun h ↦ absurd h (by omega)) (fun _ ↦ by rw [Nat.zero_add, hc1]; omega)))

/-- For $k \ge 7$, the path $P_k$ defines $P_4$. -/
theorem definesCPGraph_pathGraph_four_of_seven_le {k : ℕ} (hk : 7 ≤ k) :
    DefinesCPGraph k (pathGraph 4) := by
  rcases (by omega : k = 7 ∨ k = 8 ∨ 9 ≤ k) with rfl | rfl | hk9
  · exact definesCPGraph_of_surj ![0, 1, 2, 1, 0, 3, 0] (by decide) pathFourEquiv
      (by decide) (by decide) (by decide)
  · exact definesCPGraph_of_surj ![0, 1, 1, 2, 1, 0, 3, 0] (by decide) pathFourEquiv
      (by decide) (by decide) (by decide)
  · exact definesCPGraph_pathGraph_four_of_nine_le hk9

private def pathFiveEquiv : Fin 5 ≃ Fin 5 :=
  Equiv.mk (fun | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 2 | 4 => 4)
    (fun | 0 => 2 | 1 => 0 | 2 => 3 | 3 => 1 | 4 => 4) (by decide) (by decide)

private def pathFiveColor (n : ℕ) : ℕ :=
  match n with
  | 0 | 5 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | n + 6 => if (n + 6) % 2 = 1 then 0 else 1

/-- For $k \ge 7$, the path $P_k$ defines $P_5$. -/
theorem definesCPGraph_pathGraph_five_of_seven_le {k : ℕ} (hk : 7 ≤ k) :
    DefinesCPGraph k (pathGraph 5) := by
  let pref : Fin 7 → ℕ := fun
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3
    | ⟨4, _⟩ => 4 | ⟨5, _⟩ => 0 | ⟨6, _⟩ => 1
  let adjMat : Fin 5 → Fin 5 → Bool :=
    fun i j ↦ decide ((pathGraph 5).Adj (pathFiveEquiv i) (pathFiveEquiv j))
  have hadj_pos {i j : Fin 5} (hG : (pathGraph 5).Adj (pathFiveEquiv i) (pathFiveEquiv j)) :=
    step_dom_of_prefix_suffix_alt (B := 7) (S := 0) (c₁ := 0) (c₂ := 1) (shift := 1)
      pathFiveColor pref Fin.elim0 none none (by omega) (by omega)
      (fun ⟨n, hn⟩ ↦ by
        rcases n with _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | (exfalso; omega))
      (by decide : prefDomCheckBool 7 5 adjMat pref none = true)
      (fun _ hr ↦ by cases hr) (fun s ↦ Fin.elim0 s)
      (by decide : suffDomCheckBool 0 5 adjMat Fin.elim0 none = true) (fun _ hl ↦ by cases hl)
      (by decide : edgeCoverCheckBool 5 0 1 adjMat = true)
      (fun m hm6 _ ↦ by
        obtain ⟨d, rfl⟩ : ∃ d, m = d + 6 := ⟨m - 6, by omega⟩
        dsimp only [pathFiveColor]; split <;> split <;> omega)
      hG
  have hnd3 (i : ℕ) (hi : i < 2) :
      ¬ (pathGraph k).IsDominatingSet {x : Fin k | pathFiveColor x.val = i} :=
    not_dom_of_eq pathFiveColor i 3 (by omega) (by change 3 ≠ i; omega)
      (fun _ ↦ by change 2 ≠ i; omega) (fun _ ↦ by change 4 ≠ i; omega)
  have hnd0 (i : ℕ) (hi : 2 ≤ i) :
      ¬ (pathGraph k).IsDominatingSet {x : Fin k | pathFiveColor x.val = i} :=
    not_dom_of_eq pathFiveColor i 0 (by omega) (by change 0 ≠ i; omega)
      (fun h ↦ absurd h (by omega)) (fun _ ↦ by change 1 ≠ i; omega)
  have hnadj0 {a b : ℕ} {P : Prop} (hP : ¬ P) (ha : 2 ≤ a) (hb : 2 ≤ b) :
      (∀ n < k, pathFiveColor n ≠ a → pathFiveColor n ≠ b →
        (0 < n ∧ (pathFiveColor (n - 1) = a ∨ pathFiveColor (n - 1) = b)) ∨
        (n + 1 < k ∧ (pathFiveColor (n + 1) = a ∨ pathFiveColor (n + 1) = b))) ↔ P :=
    not_step_dom_iff_of_eq pathFiveColor hP 0 (by omega) (by change 0 ≠ a ∧ 0 ≠ b; omega)
      (fun h ↦ absurd h (by omega)) (fun _ ↦ by change 1 ≠ a ∧ 1 ≠ b; omega)
  refine definesCPGraph_of_nat_color k 5 (pathGraph 5) pathFiveEquiv pathFiveColor
    (fun n _ ↦ by
      rcases n with _ | _ | _ | _ | _ | _ | n <;> dsimp only [pathFiveColor] <;>
        first | omega | (split <;> omega))
    (fin5_elim ⟨0, by omega, rfl⟩ ⟨1, by omega, rfl⟩ ⟨2, by omega, rfl⟩
      ⟨3, by omega, rfl⟩ ⟨4, by omega, rfl⟩)
    (fin5_elim (hnd3 0 (by omega)) (hnd3 1 (by omega))
      (hnd0 2 (by omega)) (hnd0 3 (by omega)) (hnd0 4 (by omega)))
    (by decide)
    (fin5_pairs
      (not_step_dom_iff_of_eq pathFiveColor (by decide) 3 (by omega) (by decide)
        (fun _ ↦ by decide) (fun _ ↦ by decide))
      (hadj_pos (by decide)) (hadj_pos (by decide))
      (not_step_dom_iff_of_eq pathFiveColor (by decide) 2 (by omega) (by decide)
        (fun _ ↦ by decide) (fun _ ↦ by decide))
      (not_step_dom_iff_of_eq pathFiveColor (by decide) 4 (by omega) (by decide)
        (fun _ ↦ by decide) (fun _ ↦ by decide))
      (hadj_pos (by decide)) (hadj_pos (by decide))
      (hnadj0 (by decide) (by omega) (by omega))
      (hnadj0 (by decide) (by omega) (by omega))
      (hnadj0 (by decide) (by omega) (by omega)))

end OrderSeven

end Papers.arxiv_2111_08945
