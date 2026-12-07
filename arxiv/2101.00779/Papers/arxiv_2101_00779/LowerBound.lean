module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Matija Bucić and Amir Khamseh,
"The (t-1)-chromatic Ramsey number for paths", arXiv:2101.00779 (v2),
https://arxiv.org/abs/2101.00779. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_00779.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower Bound Construction for Asymmetric $(t-1)$-Chromatic Path Ramsey Numbers

Formalization of the lower bound $p(\ell_1, \dots, \ell_t) \ge s(\ell_1, \dots, \ell_t)$ in
the non-stabilizing regime $\ell_t < p(\ell_1, \dots, \ell_{t-1})$ from Subsection 3.1 of Matija
Bucić and Amir Khamseh, *The $(t-1)$-chromatic Ramsey number for paths* (`arXiv:2101.00779v2`).

## Main declarations

- `maxPartLabeling`, `maxPartLabeling_def`, `maxPartLabeling_get`,
  `compl_labelGraph_maxPartLabeling_adj`: complete-graph edge labeling assigning
  $\max(\pi(u), \pi(v))$ to each edge $\{u, v\}$ and characterization of color-$j$-avoiding
  adjacency.
- `card_le_max_add_two_mul_of_copy_compl_maxPartLabeling`,
  `not_pathGraph_isContained_compl_maxPartLabeling`: upper bound $\max(1, |A|) + 2|C|$ on the
  order of any path avoiding color $j$ under `maxPartLabeling π`.
- `pathRamseyBound_le_pathChromaticRamsey` (Proposition 3.2): lower bound
  $s(\ell_1, \dots, \ell_t) \le p(\ell_1, \dots, \ell_t)$ for $3 \le t$,
  $2 \le \ell_1 \le \dots \le \ell_t$, and $\ell_t < p(\ell_1, \dots, \ell_{t-1})$.
-/

public section

namespace Papers.arxiv_2101_00779

open SimpleGraph

/-! ### 1. Max-Part Edge Labeling and Color-Avoiding Path Order Bound -/

/-- Complete-graph edge labeling induced by a map `π : V → κ` into a linearly ordered color type
`κ`, assigning color `max (π u) (π v)` to each edge between distinct vertices `u` and `v`. -/
def maxPartLabeling {V κ : Type*} [LinearOrder κ] (π : V → κ) : TopEdgeLabeling V κ :=
  EdgeLabeling.mk (fun u v _ ↦ max (π u) (π v)) (fun u v _ ↦ max_comm (π v) (π u))

/-- Definitional unfolding of `maxPartLabeling`. -/
lemma maxPartLabeling_def {V κ : Type*} [LinearOrder κ] (π : V → κ) :
    maxPartLabeling π =
      EdgeLabeling.mk (fun u v _ ↦ max (π u) (π v)) (fun u v _ ↦ max_comm (π v) (π u)) := by
  rfl

/-- Evaluation of `maxPartLabeling` on a pair of distinct vertices `u ≠ v`. -/
@[simp, grind =]
theorem maxPartLabeling_get {V κ : Type*} [LinearOrder κ] (π : V → κ) {u v : V} (h : u ≠ v) :
    (maxPartLabeling π).get u v h = max (π u) (π v) := by
  rfl

/-- Characterization of adjacency in the color-`j`-avoiding subgraph
`((maxPartLabeling π).labelGraph j)ᶜ`: distinct vertices `u` and `v` are adjacent if and only if
either both lie strictly below `j` or at least one lies strictly above `j`. -/
theorem compl_labelGraph_maxPartLabeling_adj {V κ : Type*} [LinearOrder κ] (π : V → κ) (j : κ)
    (u v : V) :
    ((maxPartLabeling π).labelGraph j)ᶜ.Adj u v ↔
      u ≠ v ∧ ((π u < j ∧ π v < j) ∨ j < π u ∨ j < π v) := by
  rw [compl_adj, TopEdgeLabeling.labelGraph_adj, not_exists]
  refine and_congr_right fun hne ↦ ?_
  simp only [maxPartLabeling_get]
  refine ⟨fun hmax ↦ ?_, ?_⟩
  · rcases lt_or_gt_of_ne (hmax hne) with hlt | hgt
    · exact Or.inl (max_lt_iff.mp hlt)
    · exact Or.inr (lt_max_iff.mp hgt)
  · rintro (⟨hu, hv⟩ | hu | hv)
    · exact fun _ ↦ ne_of_lt (max_lt hu hv)
    · exact fun _ ↦ ne_of_gt (lt_max_of_lt_left hu)
    · exact fun _ ↦ ne_of_gt (lt_max_of_lt_right hv)

/-- Every copy of `pathGraph m` in the color-`j`-avoiding subgraph
`((maxPartLabeling π).labelGraph j)ᶜ` of a finite vertex type `V` has order
`m ≤ max 1 #{v | π v < j} + 2 * #{v | j < π v}`. -/
theorem card_le_max_add_two_mul_of_copy_compl_maxPartLabeling {V κ : Type*} [Fintype V]
    [LinearOrder κ] (π : V → κ) (j : κ) {m : ℕ}
    (f : Copy (pathGraph m) ((maxPartLabeling π).labelGraph j)ᶜ) :
    m ≤ max 1 (Finset.univ.filter (fun v ↦ π v < j)).card +
      2 * (Finset.univ.filter (fun v ↦ j < π v)).card := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.zero_le _
  set A : Finset V := Finset.univ.filter (fun v ↦ π v < j)
  set C : Finset V := Finset.univ.filter (fun v ↦ j < π v)
  let IA : Finset (Fin m) := Finset.univ.filter (fun r ↦ π (f r) < j)
  let IB : Finset (Fin m) := Finset.univ.filter (fun r ↦ π (f r) = j)
  let IC : Finset (Fin m) := Finset.univ.filter (fun r ↦ j < π (f r))
  have hpart : m = IA.card + IB.card + IC.card := by
    have hdisjAB : Disjoint IA IB :=
      Finset.disjoint_filter.mpr fun _ _ hlt heq ↦ ne_of_lt hlt heq
    have hunionAB : IA ∪ IB = Finset.univ.filter (fun r ↦ π (f r) ≤ j) := by
      ext r; simp [IA, IB, le_iff_lt_or_eq]
    have hdisjABC : Disjoint (IA ∪ IB) IC := by
      rw [hunionAB]
      exact Finset.disjoint_filter.mpr fun _ _ hle hgt ↦ not_lt_of_ge hle hgt
    have hunionABC : (IA ∪ IB) ∪ IC = Finset.univ := by
      rw [hunionAB]; ext r; simp [IC, le_or_gt]
    calc m = (Finset.univ : Finset (Fin m)).card := by simp
      _ = ((IA ∪ IB) ∪ IC).card := by rw [hunionABC]
      _ = (IA ∪ IB).card + IC.card := Finset.card_union_of_disjoint hdisjABC
      _ = IA.card + IB.card + IC.card := by rw [Finset.card_union_of_disjoint hdisjAB]
  have hcard_le : ∀ (P : V → Prop) [DecidablePred P],
      (Finset.univ.filter fun r : Fin m ↦ P (f r)).card ≤ (Finset.univ.filter P).card := by
    intro P _
    rw [← Finset.card_map f.toEmbedding]
    refine Finset.card_le_card fun v hv ↦ ?_
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
  have hIA_le : IA.card ≤ A.card := hcard_le (fun v ↦ π v < j)
  have hIC_le : IC.card ≤ C.card := hcard_le (fun v ↦ j < π v)
  have hB_adj : ∀ {r s : Fin m}, r ∈ IB → (pathGraph m).Adj r s → s ∈ IC := by
    intro r s hr hadj
    have hfr : π (f r) = j := (Finset.mem_filter.mp hr).2
    have hadj' := (compl_labelGraph_maxPartLabeling_adj π j (f r) (f s)).mp (f.toHom.map_adj hadj)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hadj'.2 with ⟨hlt, _⟩ | hgt | hgt
    · exact False.elim (ne_of_lt hlt hfr)
    · exact False.elim (ne_of_gt hgt hfr)
    · exact hgt
  rcases IA.eq_empty_or_nonempty with hIA_empty | ⟨r₀, hr₀⟩
  · have hIA0 : IA.card = 0 := by simp [hIA_empty]
    let z₀ : Fin m := ⟨0, hm⟩
    set IB' : Finset (Fin m) := IB.erase z₀ with hIB'_def
    have hIB_erase : IB.card ≤ IB'.card + 1 := by
      rw [hIB'_def]
      by_cases hz : z₀ ∈ IB
      · rw [Finset.card_erase_add_one hz]
      · rw [Finset.erase_eq_of_notMem hz]; omega
    let φ : {r : Fin m // r ∈ IB'} → {s : Fin m // s ∈ IC} := fun x ↦
      have hx : x.1 ∈ IB.erase z₀ := by rw [← hIB'_def]; exact x.2
      have hr_ne : x.1 ≠ z₀ := Finset.ne_of_mem_erase hx
      have hr_pos : 0 < x.1.val := Nat.pos_of_ne_zero fun hv ↦ hr_ne (Fin.ext hv)
      ⟨⟨x.1.val - 1, by omega⟩, hB_adj (Finset.mem_of_mem_erase hx)
        (pathGraph_adj.mpr (Or.inr (by dsimp; omega)))⟩
    have hφ : Function.Injective φ := by
      intro x₁ x₂ heq
      have hx₁ : x₁.1 ∈ IB.erase z₀ := by rw [← hIB'_def]; exact x₁.2
      have hx₂ : x₂.1 ∈ IB.erase z₀ := by rw [← hIB'_def]; exact x₂.2
      have hne₁ : x₁.1.val ≠ 0 := fun hv ↦ Finset.ne_of_mem_erase hx₁ (Fin.ext hv)
      have hne₂ : x₂.1.val ≠ 0 := fun hv ↦ Finset.ne_of_mem_erase hx₂ (Fin.ext hv)
      have hval : x₁.1.val - 1 = x₂.1.val - 1 := congrArg (fun x ↦ x.1.val) heq
      exact Subtype.ext (Fin.ext (by omega))
    have hIB'_le : IB'.card ≤ IC.card := by
      simpa using Fintype.card_le_of_injective φ hφ
    have h1 : 1 ≤ max 1 A.card := le_max_left 1 A.card
    omega
  · have hr₀_lt : π (f r₀) < j := (Finset.mem_filter.mp hr₀).2
    have hr_ne_r₀ : ∀ {r : Fin m}, r ∈ IB → r ≠ r₀ :=
      fun {r} hr heq ↦ ne_of_lt hr₀_lt (heq ▸ (Finset.mem_filter.mp hr).2)
    have hIC_ne_r₀ : ∀ {s : Fin m}, s ∈ IC → s ≠ r₀ :=
      fun {s} hs heq ↦ not_lt_of_gt (heq ▸ (Finset.mem_filter.mp hs).2) hr₀_lt
    have hgt_of_not_lt : ∀ {x : {r : Fin m // r ∈ IB}}, ¬ x.1.val < r₀.val → r₀.val < x.1.val :=
      fun {x} hlt ↦ Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) fun hv ↦ hr_ne_r₀ x.2 (Fin.ext hv.symm)
    let ψ : {r : Fin m // r ∈ IB} → {s : Fin m // s ∈ IC} := fun x ↦
      if hlt : x.1.val < r₀.val then
        ⟨⟨x.1.val + 1, lt_of_le_of_lt hlt r₀.isLt⟩, hB_adj x.2 (pathGraph_adj.mpr (Or.inl rfl))⟩
      else
        have hgt := hgt_of_not_lt hlt
        ⟨⟨x.1.val - 1, by omega⟩, hB_adj x.2 (pathGraph_adj.mpr (Or.inr (by dsimp; omega)))⟩
    have hψ_val : ∀ x : {r : Fin m // r ∈ IB},
        (ψ x).1.val = if x.1.val < r₀.val then x.1.val + 1 else x.1.val - 1 := by
      intro x; dsimp [ψ]; split_ifs <;> rfl
    have hψ_side : ∀ x : {r : Fin m // r ∈ IB}, (ψ x).1.val < r₀.val ↔ x.1.val < r₀.val := by
      intro x
      have hs_ne : (ψ x).1.val ≠ r₀.val := fun hv ↦ hIC_ne_r₀ (ψ x).2 (Fin.ext hv)
      have hval := hψ_val x
      by_cases hlt : x.1.val < r₀.val
      · simp only [hlt, ↓reduceIte] at hval; omega
      · have hgt := hgt_of_not_lt hlt; simp only [hlt, ↓reduceIte] at hval; omega
    have hψ : Function.Injective ψ := by
      intro x₁ x₂ heq
      have hval_eq : (ψ x₁).1.val = (ψ x₂).1.val := congrArg (fun y ↦ y.1.val) heq
      by_cases hlt₁ : x₁.1.val < r₀.val
      · have hlt₂ : x₂.1.val < r₀.val := (hψ_side x₂).mp (hval_eq ▸ (hψ_side x₁).mpr hlt₁)
        rw [hψ_val x₁, hψ_val x₂] at hval_eq
        simp only [hlt₁, hlt₂, ↓reduceIte] at hval_eq
        exact Subtype.ext (Fin.ext (by omega))
      · have hlt₂ : ¬ x₂.1.val < r₀.val :=
          fun h₂ ↦ hlt₁ ((hψ_side x₁).mp (hval_eq.symm ▸ (hψ_side x₂).mpr h₂))
        have hgt₁ := hgt_of_not_lt hlt₁
        have hgt₂ := hgt_of_not_lt hlt₂
        rw [hψ_val x₁, hψ_val x₂] at hval_eq
        simp only [hlt₁, hlt₂, ↓reduceIte] at hval_eq
        exact Subtype.ext (Fin.ext (by omega))
    have hIB_le : IB.card ≤ IC.card := by
      simpa using Fintype.card_le_of_injective ψ hψ
    have hA : A.card ≤ max 1 A.card := le_max_right 1 A.card
    omega

/-- If `max 1 #{v | π v < j} + 2 * #{v | j < π v} < m`, then the color-`j`-avoiding subgraph
`((maxPartLabeling π).labelGraph j)ᶜ` contains no copy of `pathGraph m`. -/
theorem not_pathGraph_isContained_compl_maxPartLabeling {V κ : Type*} [Fintype V]
    [LinearOrder κ] (π : V → κ) (j : κ) {m : ℕ}
    (hm : max 1 (Finset.univ.filter (fun v ↦ π v < j)).card +
      2 * (Finset.univ.filter (fun v ↦ j < π v)).card < m) :
    ¬ (pathGraph m ⊑ ((maxPartLabeling π).labelGraph j)ᶜ) := by
  rintro ⟨f⟩
  exact absurd (card_le_max_add_two_mul_of_copy_compl_maxPartLabeling π j f) (not_le_of_gt hm)

/-! ### 2. Parameter Selection and Arithmetic Verification -/

private def tailSizeAux (t : ℕ) (L : ℕ → ℤ) (s : ℤ) : ℕ → ℤ
  | 0 => s - L (t - 1)
  | d + 1 => 2 * tailSizeAux t L s d + L (t - 1 - d) - L (t - 1 - (d + 1))

private def tailSize (t : ℕ) (L : ℕ → ℤ) (s : ℤ) (i : ℕ) : ℤ :=
  tailSizeAux t L s (t - 1 - i)

private lemma tailSize_props {t : ℕ} (ht : 3 ≤ t) {L : ℕ → ℤ} {s : ℤ}
    (hL_mono : ∀ {i j : ℕ}, i ≤ j → j < t → L i ≤ L j) (hLt_le_s : L (t - 1) ≤ s) :
    tailSize t L s (t - 1) = s - L (t - 1) ∧
      (∀ {i : ℕ}, i + 1 < t → tailSize t L s i = 2 * tailSize t L s (i + 1) + L (i + 1) - L i) ∧
      (∀ i < t, 0 ≤ tailSize t L s i) ∧
      (∑ i ∈ Finset.Ico 2 t, tailSize t L s i) =
        ((2 : ℤ) ^ (t - 2) - 1) * s - ∑ i ∈ Finset.Ico 2 t, (2 : ℤ) ^ (i - 2) * L i := by
  have hb_nonneg : ∀ d ≤ t - 1, 0 ≤ tailSizeAux t L s d := by
    intro d
    induction d with
    | zero => intro _; simp only [tailSizeAux]; omega
    | succ d ih =>
      intro hd
      simp only [tailSizeAux]
      have hd' : 0 ≤ tailSizeAux t L s d := ih (by omega)
      have hstep : L (t - 1 - (d + 1)) ≤ L (t - 1 - d) := hL_mono (by omega) (by omega)
      omega
  have haTail_last : tailSize t L s (t - 1) = s - L (t - 1) := by
    simp [tailSize, tailSizeAux]
  have haTail_step : ∀ {i : ℕ}, i + 1 < t →
      tailSize t L s i = 2 * tailSize t L s (i + 1) + L (i + 1) - L i := by
    intro i hi
    have hsub : t - 1 - i = (t - 1 - (i + 1)) + 1 := by omega
    have h1 : t - 1 - (t - 1 - (i + 1)) = i + 1 := by omega
    have h2 : t - 1 - ((t - 1 - (i + 1)) + 1) = i := by omega
    dsimp [tailSize]
    rw [hsub, tailSizeAux, h1, h2]
  have haTail_nonneg : ∀ i < t, 0 ≤ tailSize t L s i := fun i _ ↦ hb_nonneg (t - 1 - i) (by omega)
  let S : ℤ := ∑ i ∈ Finset.Ico 2 t, tailSize t L s i
  let G : ℕ → ℤ := fun k ↦
    - (∑ i ∈ Finset.Ico 2 k, (2 : ℤ) ^ (i - 2) * L i) +
      ((2 : ℤ) ^ (k - 2) - 1) * L k +
      ((2 : ℤ) ^ (k - 1) - 1) * tailSize t L s k +
      ∑ i ∈ Finset.Ico (k + 1) t, tailSize t L s i
  have hG2 : G 2 = S := by
    dsimp [G, S]
    rw [Finset.Ico_self, Finset.sum_empty, Finset.sum_eq_sum_Ico_succ_bot (by omega : 2 < t)]
    norm_num
  have hpow_step : ∀ {n : ℕ}, 2 ≤ n → (2 : ℤ) ^ (n - 1) = 2 * (2 : ℤ) ^ (n - 2) := by
    intro n hn; rw [show n - 1 = (n - 2) + 1 by omega, pow_add]; ring
  have hG_step : ∀ {k : ℕ}, 2 ≤ k → k + 1 < t → G k = G (k + 1) := by
    intro k hk2 hkt
    dsimp [G]
    rw [Finset.sum_Ico_succ_top hk2, Finset.sum_eq_sum_Ico_succ_bot hkt, haTail_step hkt]
    have hk_sub2 : (2 : ℤ) ^ (k + 1 - 2) = 2 * (2 : ℤ) ^ (k - 2) := by
      rw [show k + 1 - 2 = k - 1 by omega]; exact hpow_step hk2
    have hk_sub3 : (2 : ℤ) ^ k = 4 * (2 : ℤ) ^ (k - 2) := by
      conv_lhs => rw [show k = (k - 2) + 2 by omega]
      rw [pow_add]; ring
    rw [hpow_step hk2, hk_sub2, hk_sub3]
    ring
  have hG_const : ∀ d : ℕ, 2 + d ≤ t - 1 → G (2 + d) = G 2 := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      rw [show 2 + (d + 1) = (2 + d) + 1 by omega, ← hG_step (by omega) (by omega)]
      exact ih (by omega)
  refine ⟨haTail_last, haTail_step, haTail_nonneg, ?_⟩
  have hGm : S = G (t - 1) := by
    have := hG_const (t - 3) (by omega)
    rw [show 2 + (t - 3) = t - 1 by omega, hG2] at this
    exact this.symm
  change S = _
  rw [hGm]
  dsimp [G]
  rw [show t - 1 + 1 = t by omega, Finset.Ico_self, Finset.sum_empty, haTail_last]
  have hsum_split : (∑ i ∈ Finset.Ico 2 t, (2 : ℤ) ^ (i - 2) * L i) =
      (∑ i ∈ Finset.Ico 2 (t - 1), (2 : ℤ) ^ (i - 2) * L i) +
        (2 : ℤ) ^ (t - 1 - 2) * L (t - 1) := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega]
    exact Finset.sum_Ico_succ_top (by omega : 2 ≤ t - 1) _
  have hm2 : (2 : ℤ) ^ (t - 2) = 2 * (2 : ℤ) ^ (t - 1 - 2) := by
    rw [show t - 2 = (t - 1) - 1 by omega]; exact hpow_step (by omega)
  rw [hsum_split, hpow_step (by omega : 2 ≤ t - 1), hm2]
  ring

private lemma four_mul_tailSum_le {t : ℕ} (ht : 3 ≤ t) {ℓ : Fin t → ℕ} (h₂ : ∀ i, 2 ≤ ℓ i)
    {L : ℕ → ℤ} (hL_eq : ∀ i : Fin t, L i.val = (ℓ i : ℤ)) {S : ℤ}
    (hS_formula : S = ((2 : ℤ) ^ (t - 2) - 1) * (pathRamseyBound ℓ : ℤ) -
      ∑ i ∈ Finset.Ico 2 t, (2 : ℤ) ^ (i - 2) * L i) :
    4 * S + 2 * (pathRamseyBound ℓ : ℤ) + 2 ≤ L 0 + 2 * L 1 := by
  set s : ℕ := pathRamseyBound ℓ with hs_def
  have hpow_t : 4 ≤ 2 ^ t :=
    le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right zero_lt_two (by omega))
  have hsum_ge2 : 2 ≤ ∑ i : Fin t, 2 ^ i.val * ℓ i := by
    have hle := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (2 ^ i.val * ℓ i))
      (Finset.mem_univ (⟨0, by omega⟩ : Fin t))
    simp only [pow_zero, one_mul] at hle
    exact le_trans (h₂ _) hle
  have hs_mul_nat : s * (2 ^ t - 2) ≤ (∑ i : Fin t, 2 ^ i.val * ℓ i) - 2 := by
    rw [hs_def, pathRamseyBound_def]; exact Nat.div_mul_le_self _ _
  have hs_mul_int : ((2 : ℤ) ^ t - 2) * (s : ℤ) ≤
      (∑ i : Fin t, (2 : ℤ) ^ i.val * (ℓ i : ℤ)) - 2 := by
    have hcast := Int.ofNat_le.mpr hs_mul_nat
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ 2 ^ t),
      Nat.cast_sub hsum_ge2, Nat.cast_pow] at hcast
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast
    linarith
  have hsum_L : (∑ i : Fin t, (2 : ℤ) ^ i.val * (ℓ i : ℤ)) =
      ∑ i ∈ Finset.range t, (2 : ℤ) ^ i * L i := by
    calc (∑ i : Fin t, (2 : ℤ) ^ i.val * (ℓ i : ℤ))
        = ∑ i : Fin t, (2 : ℤ) ^ i.val * L i.val :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hL_eq i]
      _ = ∑ i ∈ Finset.range t, (2 : ℤ) ^ i * L i :=
          Fin.sum_univ_eq_sum_range (fun i ↦ (2 : ℤ) ^ i * L i) t
  have hsplit_range : (∑ i ∈ Finset.range t, (2 : ℤ) ^ i * L i) =
      L 0 + 2 * L 1 + 4 * ∑ i ∈ Finset.Ico 2 t, (2 : ℤ) ^ (i - 2) * L i := by
    rw [← Finset.sum_range_add_sum_Ico (fun i ↦ (2 : ℤ) ^ i * L i) (by omega : 2 ≤ t)]
    have hr2 : (∑ i ∈ Finset.range 2, (2 : ℤ) ^ i * L i) = L 0 + 2 * L 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]; ring
    have hico : (∑ i ∈ Finset.Ico 2 t, (2 : ℤ) ^ i * L i) =
        4 * ∑ i ∈ Finset.Ico 2 t, (2 : ℤ) ^ (i - 2) * L i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi2 : 2 ≤ i := (Finset.mem_Ico.mp hi).1
      have hpow_i : (2 : ℤ) ^ i = 4 * (2 : ℤ) ^ (i - 2) := by
        conv_lhs => rw [show i = (i - 2) + 2 by omega]
        rw [pow_add]; ring
      rw [hpow_i]; ring
    rw [hr2, hico]
  have ht_pow : (2 : ℤ) ^ t = 4 * (2 : ℤ) ^ (t - 2) := by
    conv_lhs => rw [show t = (t - 2) + 2 by omega]
    rw [pow_add]; ring
  rw [hsum_L, hsplit_range, ht_pow] at hs_mul_int
  have h4S_eq : 4 * ∑ i ∈ Finset.Ico 2 t, (2 : ℤ) ^ (i - 2) * L i =
      4 * ((2 : ℤ) ^ (t - 2) * (s : ℤ)) - 4 * (s : ℤ) - 4 * S := by rw [hS_formula]; ring
  have hlhs_eq : (4 * (2 : ℤ) ^ (t - 2) - 2) * (s : ℤ) =
      4 * ((2 : ℤ) ^ (t - 2) * (s : ℤ)) - 2 * (s : ℤ) := by ring
  linarith

private lemma exists_lowerBound_part_sizes {t : ℕ} (ht : 3 ≤ t) {ℓ : Fin t → ℕ}
    (h₂ : ∀ i, 2 ≤ ℓ i) (hmono : Monotone ℓ)
    (hℓs : ℓ ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht) Nat.zero_lt_one⟩ ≤ pathRamseyBound ℓ) :
    ∃ a : Fin t → ℕ,
      (∑ i : Fin t, a i) = pathRamseyBound ℓ - 1 ∧
        ∀ j : Fin t,
          max 1 (∑ r ∈ Finset.univ.filter (· < j), a r) +
            2 * (∑ r ∈ Finset.univ.filter (j < ·), a r) ≤ ℓ j - 1 := by
  set s : ℕ := pathRamseyBound ℓ
  have hs2 : 2 ≤ s := le_trans (h₂ _) hℓs
  let L : ℕ → ℤ := fun i ↦ if hi : i < t then (ℓ ⟨i, hi⟩ : ℤ) else 0
  have hL_eq : ∀ i : Fin t, L i.val = (ℓ i : ℤ) := fun i ↦ by simp [L, i.isLt]
  have hL_mono : ∀ {i j : ℕ}, i ≤ j → j < t → L i ≤ L j := by
    intro i j hij hj
    have hi : i < t := lt_of_le_of_lt hij hj
    simp only [L, hi, hj, ↓reduceDIte, Nat.cast_le]
    exact hmono (Fin.mk_le_mk.mpr hij)
  have hL0 : 2 ≤ L 0 := by
    have h0 : (0 : ℕ) < t := by omega
    simpa [L, h0] using h₂ ⟨0, h0⟩
  have hL01 : L 0 ≤ L 1 := hL_mono (by omega) (by omega)
  have hL1t : L 1 ≤ L (t - 1) := hL_mono (by omega) (by omega)
  have hLt_le_s : L (t - 1) ≤ (s : ℤ) := by
    have hlast : t - 1 < t := by omega
    simpa [L, hlast] using hℓs
  let aTail : ℕ → ℤ := tailSize t L (s : ℤ)
  obtain ⟨haTail_last, haTail_step, haTail_nonneg, hS_formula⟩ :=
    tailSize_props ht hL_mono hLt_le_s
  let S : ℤ := ∑ i ∈ Finset.Ico 2 t, aTail i
  have h4S : 4 * S + 2 * (s : ℤ) + 2 ≤ L 0 + 2 * L 1 :=
    four_mul_tailSum_le ht h₂ hL_eq hS_formula
  let a₀ : ℤ := -((- (2 * (s : ℤ) - 2 * S + L 1 - L 0 - 1)) / 3)
  let a₁ : ℤ := ((s : ℤ) - S + L 0 - L 1 - 2) / 3
  have ha0_pos : 1 ≤ a₀ := by omega
  have ha1_nonneg : 0 ≤ a₁ := by omega
  have ha01S : a₀ + a₁ + S = (s : ℤ) - 1 := by omega
  have hbound0 : 1 + 2 * (a₁ + S) ≤ L 0 - 1 := by omega
  have hbound1 : a₀ + 2 * S ≤ L 1 - 1 := by omega
  let aInt : ℕ → ℤ := fun i ↦ if i = 0 then a₀ else if i = 1 then a₁ else aTail i
  have haInt_nonneg : ∀ i < t, 0 ≤ aInt i := by
    intro i hi; dsimp [aInt]; split_ifs
    · omega
    · exact ha1_nonneg
    · exact haTail_nonneg i hi
  have haInt_of_ge2 : ∀ {i : ℕ}, 2 ≤ i → aInt i = aTail i := by
    intro i hi
    have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    simp [aInt, h0, h1]
  have hsum_aInt_Ico : ∀ {k : ℕ}, 2 ≤ k →
      (∑ i ∈ Finset.Ico k t, aInt i) = ∑ i ∈ Finset.Ico k t, aTail i :=
    fun hk ↦ Finset.sum_congr rfl fun i hi ↦ haInt_of_ge2 (le_trans hk (Finset.mem_Ico.mp hi).1)
  have hsum_aInt : (∑ i ∈ Finset.range t, aInt i) = (s : ℤ) - 1 := by
    rw [← Finset.sum_range_add_sum_Ico aInt (by omega : 2 ≤ t), hsum_aInt_Ico le_rfl,
      Finset.sum_range_succ, Finset.sum_range_one]
    simpa [aInt, S] using ha01S
  have heq_ge2 : ∀ d : ℕ, 2 ≤ t - 1 - d →
      (∑ r ∈ Finset.range (t - 1 - d), aInt r) +
        2 * (∑ r ∈ Finset.Ico (t - 1 - d + 1) t, aInt r) = L (t - 1 - d) - 1 := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      rw [show t - 1 + 1 = t by omega, Finset.Ico_self, Finset.sum_empty]
      have htot := hsum_aInt
      rw [show t = (t - 1) + 1 by omega, Finset.sum_range_succ] at htot
      have hlast_eq : aInt (t - 1) = (s : ℤ) - L (t - 1) := by
        rw [haInt_of_ge2 (by omega)]; exact haTail_last
      linarith
    | succ d ih =>
      intro hd
      set j := t - 1 - (d + 1)
      have hj_succ : t - 1 - d = j + 1 := by omega
      have hih := ih (by omega)
      rw [hj_succ] at hih
      have hj_lt : j + 1 < t := by omega
      have hrec : aInt j = 2 * aInt (j + 1) + L (j + 1) - L j := by
        rw [haInt_of_ge2 hd, haInt_of_ge2 (by omega : 2 ≤ j + 1)]; exact haTail_step hj_lt
      rw [Finset.sum_range_succ] at hih
      have hico : (∑ r ∈ Finset.Ico (j + 1) t, aInt r) =
          aInt (j + 1) + ∑ r ∈ Finset.Ico (j + 1 + 1) t, aInt r :=
        Finset.sum_eq_sum_Ico_succ_bot hj_lt aInt
      linarith
  have hex_nat : ∀ i : Fin t, ∃ n : ℕ, (n : ℤ) = aInt i.val :=
    fun i ↦ ⟨_, Int.toNat_of_nonneg (haInt_nonneg i.val i.isLt)⟩
  choose a ha using hex_nat
  refine ⟨a, ?_, fun j ↦ ?_⟩
  · apply Int.ofNat_inj.mp
    rw [Nat.cast_sum, Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
    calc (∑ i : Fin t, (a i : ℤ))
        = ∑ i : Fin t, aInt i.val := Finset.sum_congr rfl fun i _ ↦ ha i
      _ = ∑ i ∈ Finset.range t, aInt i := Fin.sum_univ_eq_sum_range aInt t
      _ = (s : ℤ) - 1 := hsum_aInt
  · have hlt_sum : (∑ r ∈ Finset.univ.filter (· < j), (a r : ℤ)) =
        ∑ r ∈ Finset.range j.val, aInt r := by
      have hmap : (Finset.univ.filter (· < j)).map ⟨Fin.val, Fin.val_injective⟩ =
          Finset.range j.val := by
        ext r
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Finset.mem_range]
        exact ⟨fun ⟨i, hi, hr⟩ ↦ hr ▸ hi, fun hr ↦ ⟨⟨r, lt_trans hr j.isLt⟩, hr, rfl⟩⟩
      rw [← hmap, Finset.sum_map]
      exact Finset.sum_congr rfl fun r _ ↦ ha r
    have hgt_sum : (∑ r ∈ Finset.univ.filter (j < ·), (a r : ℤ)) =
        ∑ r ∈ Finset.Ico (j.val + 1) t, aInt r := by
      have hmap : (Finset.univ.filter (j < ·)).map ⟨Fin.val, Fin.val_injective⟩ =
          Finset.Ico (j.val + 1) t := by
        ext r
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Finset.mem_Ico]
        exact ⟨fun ⟨i, hi, hr⟩ ↦ ⟨hr ▸ hi, hr ▸ i.isLt⟩, fun ⟨hr1, hrt⟩ ↦ ⟨⟨r, hrt⟩, hr1, rfl⟩⟩
      rw [← hmap, Finset.sum_map]
      exact Finset.sum_congr rfl fun r _ ↦ ha r
    apply Int.ofNat_le.mp
    have hj_ge2 : 2 ≤ ℓ j := h₂ j
    rw [Nat.cast_add, Nat.cast_max, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sum, Nat.cast_sum, hlt_sum, hgt_sum, Nat.cast_sub (by omega : 1 ≤ ℓ j),
      Nat.cast_one, ← hL_eq j]
    rcases eq_or_ne j.val 0 with hj0 | hj_ne0
    · rw [hj0, Finset.range_zero, Finset.sum_empty]
      have hico1 : (∑ r ∈ Finset.Ico 1 t, aInt r) = a₁ + S := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < t), hsum_aInt_Ico le_rfl]
        simp [aInt, S]
      rw [zero_add, hico1]; omega
    · rcases eq_or_ne j.val 1 with hj1 | hj_ne1
      · rw [hj1, Finset.sum_range_one, show (1 : ℕ) + 1 = 2 from rfl, hsum_aInt_Ico le_rfl]
        dsimp [aInt, S] at *; omega
      · have hj2 : 2 ≤ j.val := by omega
        have hpos_pref : 1 ≤ ∑ r ∈ Finset.range j.val, aInt r := by
          have h0_le := Finset.single_le_sum
            (fun r hr ↦ haInt_nonneg r (lt_trans (Finset.mem_range.mp hr) j.isLt))
            (Finset.mem_range.mpr (by omega : 0 < j.val))
          have haInt0 : aInt 0 = a₀ := rfl
          rw [haInt0] at h0_le; omega
        have heq := heq_ge2 (t - 1 - j.val) (by omega)
        rw [show t - 1 - (t - 1 - j.val) = j.val by omega] at heq
        omega

private lemma exists_partition_card_eq {t N : ℕ} {a : Fin t → ℕ} (hN : (∑ i : Fin t, a i) = N) :
    ∃ π : Fin N → Fin t,
      ∀ j : Fin t,
        (Finset.univ.filter (fun v ↦ π v < j)).card =
            (∑ r ∈ Finset.univ.filter (· < j), a r) ∧
          (Finset.univ.filter (fun v ↦ j < π v)).card =
            (∑ r ∈ Finset.univ.filter (j < ·), a r) := by
  let W := Σ i : Fin t, Fin (a i)
  have hcard : Fintype.card W = N := by simp [W, hN]
  let e : Fin N ≃ W := ((Fintype.equivFin W).trans (finCongr hcard)).symm
  let π : Fin N → Fin t := fun v ↦ (e v).1
  have hfilter : ∀ (P : Fin t → Prop) [DecidablePred P],
      (Finset.univ.filter (fun v : Fin N ↦ P (π v))).card =
        ∑ r ∈ Finset.univ.filter P, a r := by
    intro P _
    have hbij : (Finset.univ.filter (fun v : Fin N ↦ P (π v))).card =
        (Finset.univ.filter (fun w : W ↦ P w.1)).card := by
      rw [← Finset.card_map e.toEmbedding]
      congr 1; ext w
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply, π]
      exact ⟨fun ⟨v, hv, hw⟩ ↦ hw ▸ hv,
        fun hw ↦ ⟨e.symm w, by simpa using hw, e.apply_symm_apply w⟩⟩
    have hsigma : Finset.univ.filter (fun w : Σ i : Fin t, Fin (a i) ↦ P w.1) =
        (Finset.univ.filter P).sigma (fun i ↦ (Finset.univ : Finset (Fin (a i)))) := by
      ext w; simp
    rw [hbij, hsigma, Finset.card_sigma]
    simp
  exact ⟨π, fun j ↦ ⟨hfilter (· < j), hfilter (j < ·)⟩⟩

/-! ### 3. Main Lower Bound -/

/-- Lower bound for asymmetric `(t - 1)`-chromatic path Ramsey numbers: for `3 ≤ t`, a monotone
path-length tuple `ℓ : Fin t → ℕ` with `2 ≤ ℓ i` for all `i`, and
`ℓ ⟨t - 1, _⟩ < pathChromaticRamsey (fun i : Fin (t - 1) ↦ ℓ (Fin.castLE _ i))`, we have
`pathRamseyBound ℓ ≤ pathChromaticRamsey ℓ`. -/
theorem pathRamseyBound_le_pathChromaticRamsey {t : ℕ} (ht : 3 ≤ t) {ℓ : Fin t → ℕ}
    (h₂ : ∀ i, 2 ≤ ℓ i) (hmono : Monotone ℓ)
    (hlt : ℓ ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht) Nat.zero_lt_one⟩ <
      pathChromaticRamsey (fun i : Fin (t - 1) ↦ ℓ (Fin.castLE (Nat.sub_le t 1) i))) :
    pathRamseyBound ℓ ≤ pathChromaticRamsey ℓ := by
  set s : ℕ := pathRamseyBound ℓ
  rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
  · omega
  suffices hnot : ¬ (⊤ : SimpleGraph (Fin (s - 1))).IsAvoidColorRamsey
      (fun j ↦ pathGraph (ℓ j)) by
    have hlt_full : s - 1 < pathChromaticRamsey ℓ :=
      (lt_pathChromaticRamsey_iff (by simp; omega)).mpr hnot
    omega
  rw [isAvoidColorRamsey_top_iff]
  set j_last : Fin t := ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht) Nat.zero_lt_one⟩
  by_cases hℓs : ℓ j_last ≤ s
  · obtain ⟨a, hsum, hbounds⟩ := exists_lowerBound_part_sizes ht h₂ hmono hℓs
    obtain ⟨π, hπ⟩ := exists_partition_card_eq hsum
    intro hfull
    obtain ⟨j, hj⟩ := hfull (maxPartLabeling π)
    have hlt_j : max 1 (Finset.univ.filter (fun v ↦ π v < j)).card +
        2 * (Finset.univ.filter (fun v ↦ j < π v)).card < ℓ j := by
      rw [(hπ j).1, (hπ j).2]
      have hj2 : 2 ≤ ℓ j := h₂ j
      have hjb := hbounds j
      omega
    exact not_pathGraph_isContained_compl_maxPartLabeling π j hlt_j hj
  · have hs_lt_pre : s - 1 <
        pathChromaticRamsey (fun i : Fin (t - 1) ↦ ℓ (Fin.castLE (Nat.sub_le t 1) i)) := by
      omega
    have hnot_pre : ¬ (⊤ : SimpleGraph (Fin (s - 1))).IsAvoidColorRamsey
        (fun i : Fin (t - 1) ↦ pathGraph (ℓ (Fin.castLE (Nat.sub_le t 1) i))) :=
      (lt_pathChromaticRamsey_iff (by simp; omega)).mp hs_lt_pre
    rw [isAvoidColorRamsey_top_iff] at hnot_pre
    simp only [not_forall, not_exists] at hnot_pre
    obtain ⟨C₀, hC₀⟩ := hnot_pre
    intro hfull
    let C : TopEdgeLabeling (Fin (s - 1)) (Fin t) :=
      C₀.compRight (Fin.castLE (Nat.sub_le t 1))
    obtain ⟨j, hj⟩ := hfull C
    by_cases hjlt : j.val < t - 1
    · let i : Fin (t - 1) := ⟨j.val, hjlt⟩
      have hcast : Fin.castLE (Nat.sub_le t 1) i = j := by ext; rfl
      have hlg : C.labelGraph j = C₀.labelGraph i := by
        rw [← hcast]
        exact C₀.labelGraph_compRight_of_injective (Fin.castLEEmb (Nat.sub_le t 1)).injective i
      exact hC₀ i (hlg ▸ hcast ▸ hj)
    · have hj_eq : j = j_last := by ext; dsimp [j_last]; omega
      rw [hj_eq] at hj
      obtain ⟨f⟩ := hj
      have hcard : Fintype.card (Fin (ℓ j_last)) ≤ Fintype.card (Fin (s - 1)) :=
        Fintype.card_le_of_injective f f.injective
      simp only [Fintype.card_fin] at hcard
      omega

end Papers.arxiv_2101_00779

end
