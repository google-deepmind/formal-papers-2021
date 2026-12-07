module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Geneson, Eunjeong Yi, "The distance-k
   dimension of graphs", arXiv:2106.08303v2, https://arxiv.org/abs/2106.08303. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Combinatorics.SimpleGraph.DistanceKMetric
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2106_08303.CycleBounds

import Mathlib.Tactic.FinCases

/-!
# Distance-$k$ Dimension of Paths and Sharpened Diameter Upper Bound

Formalization of the path and diameter-bound results in Section 5 of Jesse
Geneson and Eunjeong Yi, *"The distance-$k$ dimension of graphs"* (`arXiv:2106.08303v2`,
`main.tex`, lines 604--668):

* **Proposition 5.13**: `adim_p`.
* **Lemma 5.14**: `IsPathGap`, `IsPathInitialGap`, `IsPathTerminalGap`,
  `lem_path`.
* **Theorem 5.15**: `kdim_path`.
* **Corollary 5.16**: `upper_diam2`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_08303

open SimpleGraph Finset

private lemma pathGraph_walk_abs_le {n : ℕ} {x y : Fin n} (p : (pathGraph n).Walk x y) :
    Int.natAbs ((x : ℤ) - (y : ℤ)) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    rw [pathGraph_adj] at hab; rw [Walk.length_cons]
    rcases hab with h | h <;> omega

private lemma exists_pathGraph_walk_of_le {n : ℕ} :
    ∀ (d : ℕ) (x y : Fin n), (x : ℕ) ≤ (y : ℕ) → (y : ℕ) - (x : ℕ) = d →
      ∃ p : (pathGraph n).Walk x y, p.length = d
  | 0, x, y, hxy, hd => by
    have heq : x = y := Fin.ext (by omega); subst heq; exact ⟨.nil, rfl⟩
  | d + 1, x, y, hxy, hd => by
    have hadj : (pathGraph n).Adj x ⟨(x : ℕ) + 1, by omega⟩ := pathGraph_adj.mpr (Or.inl rfl)
    obtain ⟨q, hq⟩ := exists_pathGraph_walk_of_le d ⟨(x : ℕ) + 1, by omega⟩ y
      (by change (x : ℕ) + 1 ≤ (y : ℕ); omega) (by change (y : ℕ) - ((x : ℕ) + 1) = d; omega)
    exact ⟨Walk.cons hadj q, by simp [hq]⟩

private lemma pathGraph_dist_eq {n : ℕ} (x y : Fin n) :
    (pathGraph n).dist x y = Int.natAbs ((x : ℤ) - (y : ℤ)) := by
  rcases n with _ | m
  · exact x.elim0
  · have hconn := connected_pathGraph_add_one m
    refine le_antisymm ?_ ?_
    · rcases le_total (x : ℕ) (y : ℕ) with hxy | hyx
      · obtain ⟨p, hp⟩ := exists_pathGraph_walk_of_le ((y : ℕ) - (x : ℕ)) x y hxy rfl
        exact (dist_le p).trans (by omega)
      · obtain ⟨p, hp⟩ := exists_pathGraph_walk_of_le ((x : ℕ) - (y : ℕ)) y x hyx rfl
        rw [(pathGraph (m + 1)).dist_comm]; exact (dist_le p).trans (by omega)
    · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x y
      rw [← hp]; exact pathGraph_walk_abs_le p


/-! ### 4. Paths, Diameter Bound, Wheels, and Fans -/

section PathsAndJoins

private lemma pathGraph_isDistKResolvingSet_iff {n k : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n)) :
    (pathGraph n).IsDistKResolvingSet k (S : Set (Fin n)) ↔
      ∀ {u v : Fin n}, u ≠ v →
        ∃ m ∈ S, min ((pathGraph n).dist m u) (k + 1) ≠ min ((pathGraph n).dist m v) (k + 1) := by
  have hconn : (pathGraph n).Connected := by
    have heq : n - 1 + 1 = n := by omega
    rw [← heq]; exact connected_pathGraph_add_one (n - 1)
  rw [hconn.isDistKResolvingSet_iff_dist]
  exact ⟨fun h u v huv ↦ by obtain ⟨m, hm, hd⟩ := h huv; exact ⟨m, Finset.mem_coe.mp hm, hd⟩,
    fun h u v huv ↦ by obtain ⟨m, hm, hd⟩ := h huv; exact ⟨m, Finset.mem_coe.mpr hm, hd⟩⟩

/-- An interior gap of `g` consecutive vertices `{a, …, a + g - 1}` in `pathGraph n` with respect
to `M`: `a - 1 ∈ M` (`1 ≤ a`), `a + g ∈ M` (`a + g < n`), and `a + t ∉ M` for all `t < g`. -/
def IsPathGap (n : ℕ) (M : Set (Fin n)) (a g : ℕ) : Prop :=
  ∃ (ha : 1 ≤ a) (hag : a + g < n),
    (⟨a - 1, by omega⟩ : Fin n) ∈ M ∧
    (⟨a + g, hag⟩ : Fin n) ∈ M ∧
    ∀ t (ht : t < g), (⟨a + t, by omega⟩ : Fin n) ∉ M

/-- Definitional expansion of `IsPathGap`. -/
theorem isPathGap_def (n : ℕ) (M : Set (Fin n)) (a g : ℕ) :
    IsPathGap n M a g ↔
      ∃ (ha : 1 ≤ a) (hag : a + g < n),
        (⟨a - 1, by omega⟩ : Fin n) ∈ M ∧
        (⟨a + g, hag⟩ : Fin n) ∈ M ∧
        ∀ t (ht : t < g), (⟨a + t, by omega⟩ : Fin n) ∉ M := Iff.rfl

/-- The initial gap `{0, …, x - 1}` of `x` vertices at the start of `pathGraph n` with respect
to `M`: `x ∈ M` (`x < n`) and `t ∉ M` for all `t < x`. -/
def IsPathInitialGap (n : ℕ) (M : Set (Fin n)) (x : ℕ) : Prop :=
  ∃ (hx : x < n), (⟨x, hx⟩ : Fin n) ∈ M ∧ ∀ t (ht : t < x), (⟨t, by omega⟩ : Fin n) ∉ M

/-- Definitional expansion of `IsPathInitialGap`. -/
theorem isPathInitialGap_def (n : ℕ) (M : Set (Fin n)) (x : ℕ) :
    IsPathInitialGap n M x ↔
      ∃ (hx : x < n), (⟨x, hx⟩ : Fin n) ∈ M ∧
        ∀ t (ht : t < x), (⟨t, by omega⟩ : Fin n) ∉ M := Iff.rfl

/-- The terminal gap `{n - y, …, n - 1}` of `y` vertices at the end of `pathGraph n` with respect
to `M`: `n - 1 - y ∈ M` (`y < n`) and `n - 1 - t ∉ M` for all `t < y`. -/
def IsPathTerminalGap (n : ℕ) (M : Set (Fin n)) (y : ℕ) : Prop :=
  ∃ (hy : y < n), (⟨n - 1 - y, by omega⟩ : Fin n) ∈ M ∧
    ∀ t (ht : t < y), (⟨n - 1 - t, by omega⟩ : Fin n) ∉ M

/-- Definitional expansion of `IsPathTerminalGap`. -/
theorem isPathTerminalGap_def (n : ℕ) (M : Set (Fin n)) (y : ℕ) :
    IsPathTerminalGap n M y ↔
      ∃ (hy : y < n), (⟨n - 1 - y, by omega⟩ : Fin n) ∈ M ∧
        ∀ t (ht : t < y), (⟨n - 1 - t, by omega⟩ : Fin n) ∉ M := Iff.rfl

private lemma pathDist_ge_of_isPathGap {n : ℕ} {M : Set (Fin n)} {a g : ℕ}
    (hgap : IsPathGap n M a g) {m : Fin n} (hm : m ∈ M) {t : ℕ} (ht : t < g) :
    min (t + 1) (g - t) ≤ (pathGraph n).dist m ⟨a + t, by have := hgap.2.1; omega⟩ := by
  rcases hgap with ⟨ha, hag, _, _, hInt⟩
  rw [pathGraph_dist_eq]; dsimp only
  have houtside : m.val ≤ a - 1 ∨ a + g ≤ m.val := by
    by_contra hnot; push Not at hnot
    exact hInt (m.val - a) (by omega)
      ((show (⟨a + (m.val - a), by omega⟩ : Fin n) = m from Fin.ext (by dsimp; omega)) ▸ hm)
  omega

private lemma pathDist_ge_of_isPathInitialGap {n : ℕ} {M : Set (Fin n)} {x : ℕ}
    (hgap : IsPathInitialGap n M x) {m : Fin n} (hm : m ∈ M) {t : ℕ} (ht : t < x) :
    x - t ≤ (pathGraph n).dist m ⟨t, by have := hgap.1; omega⟩ := by
  rcases hgap with ⟨hx, _, hInt⟩
  rw [pathGraph_dist_eq]; dsimp only
  have hge : x ≤ m.val := by
    by_contra hlt; exact hInt m.val (by omega) ((show (⟨m.val, m.isLt⟩ : Fin n) = m from rfl) ▸ hm)
  omega

private lemma pathDist_ge_of_isPathTerminalGap {n : ℕ} {M : Set (Fin n)} {y : ℕ}
    (hgap : IsPathTerminalGap n M y) {m : Fin n} (hm : m ∈ M) {t : ℕ} (ht : t < y) :
    y - t ≤ (pathGraph n).dist m ⟨n - 1 - t, by have := m.pos; omega⟩ := by
  rcases hgap with ⟨hy, _, hInt⟩
  rw [pathGraph_dist_eq]; dsimp only
  have hle : m.val ≤ n - 1 - y := by
    by_contra hgt; push Not at hgt
    exact hInt (n - 1 - m.val) (by omega)
      ((show (⟨n - 1 - (n - 1 - m.val), by omega⟩ : Fin n) = m from
        Fin.ext (by dsimp; have := m.isLt; omega)) ▸ hm)
  omega

/-- **Lemma 5.14**: Gap, initial gap, terminal gap, and union gap bounds on
any distance-`k` resolving set `M` of `pathGraph n` (`1 ≤ k`, `k + 3 ≤ n`). -/
theorem lem_path {n k : ℕ} (hk : 1 ≤ k) (hn : k + 3 ≤ n) {M : Finset (Fin n)}
    (hM_res : (pathGraph n).IsDistKResolvingSet k (M : Set (Fin n))) :
    (∀ {a g : ℕ}, IsPathGap n (M : Set (Fin n)) a g → g ≤ 2 * k + 1) ∧
    (∀ {x : ℕ}, IsPathInitialGap n (M : Set (Fin n)) x → x ≤ k + 1) ∧
    (∀ {y : ℕ}, IsPathTerminalGap n (M : Set (Fin n)) y → y ≤ k + 1) ∧
    (∀ {a₁ a₂ : ℕ}, IsPathGap n (M : Set (Fin n)) a₁ (2 * k + 1) →
      IsPathGap n (M : Set (Fin n)) a₂ (2 * k + 1) → a₁ = a₂) ∧
    (∀ {x y : ℕ}, IsPathInitialGap n (M : Set (Fin n)) x →
      IsPathTerminalGap n (M : Set (Fin n)) y → x + y ≤ 2 * k + 1) ∧
    (∀ {a x y : ℕ}, IsPathGap n (M : Set (Fin n)) a (2 * k + 1) →
      IsPathInitialGap n (M : Set (Fin n)) x →
      IsPathTerminalGap n (M : Set (Fin n)) y → x + y ≠ 2 * k + 1) ∧
    (∀ {a₁ a₂ g₁ g₂ : ℕ}, IsPathGap n (M : Set (Fin n)) a₁ g₁ →
      IsPathGap n (M : Set (Fin n)) a₂ g₂ →
      (a₂ = a₁ + g₁ + 1 ∨ a₁ = a₂ + g₂ + 1) →
      k + 1 ≤ g₁ → g₂ ≤ k) ∧
    (∀ {x a g : ℕ}, IsPathInitialGap n (M : Set (Fin n)) x →
      IsPathGap n (M : Set (Fin n)) a g → a = x + 1 → 1 ≤ x → g ≤ k) ∧
    (∀ {y a g : ℕ}, IsPathTerminalGap n (M : Set (Fin n)) y →
      IsPathGap n (M : Set (Fin n)) a g → a + g + 1 + y = n → 1 ≤ y → g ≤ k) := by
  have hres : ∀ {u v : Fin n}, u ≠ v →
      ∃ m ∈ M, min ((pathGraph n).dist m u) (k + 1) ≠ min ((pathGraph n).dist m v) (k + 1) :=
    (pathGraph_isDistKResolvingSet_iff (by omega) M).mp hM_res
  have hg_le : ∀ {a g : ℕ}, IsPathGap n (M : Set (Fin n)) a g → g ≤ 2 * k + 1 := by
    intro a g hgap; have ha := hgap.1; have hag := hgap.2.1; by_contra hgt; push Not at hgt
    obtain ⟨m, hm, hd⟩ := hres (u := ⟨a + k, by omega⟩) (v := ⟨a + k + 1, by omega⟩)
      (by simp [Fin.ext_iff])
    have h1 := pathDist_ge_of_isPathGap hgap hm (t := k) (by omega)
    have h2 := pathDist_ge_of_isPathGap hgap hm (t := k + 1) (by omega)
    rw [show (⟨a + (k + 1), by omega⟩ : Fin n) = ⟨a + k + 1, by omega⟩ from
      Fin.ext (by dsimp; omega)] at h2
    omega
  have hx_le : ∀ {x : ℕ}, IsPathInitialGap n (M : Set (Fin n)) x → x ≤ k + 1 := by
    intro x hgap; have hx := hgap.1; by_contra hgt; push Not at hgt
    obtain ⟨m, hm, hd⟩ := hres (u := ⟨0, by omega⟩) (v := ⟨1, by omega⟩) (by simp [Fin.ext_iff])
    have h1 := pathDist_ge_of_isPathInitialGap hgap hm (t := 0) (by omega)
    have h2 := pathDist_ge_of_isPathInitialGap hgap hm (t := 1) (by omega)
    omega
  have hy_le : ∀ {y : ℕ}, IsPathTerminalGap n (M : Set (Fin n)) y → y ≤ k + 1 := by
    intro y hgap; have hy := hgap.1; by_contra hgt; push Not at hgt
    obtain ⟨m, hm, hd⟩ := hres (u := ⟨n - 1, by omega⟩) (v := ⟨n - 2, by omega⟩)
      (by simp [Fin.ext_iff]; omega)
    have h1 := pathDist_ge_of_isPathTerminalGap hgap hm (t := 0) (by omega)
    have h2 := pathDist_ge_of_isPathTerminalGap hgap hm (t := 1) (by omega)
    rw [show (⟨n - 1 - 0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ from Fin.ext (by simp)] at h1
    rw [show (⟨n - 1 - 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ from
      Fin.ext (by dsimp; omega)] at h2
    omega
  refine ⟨hg_le, hx_le, hy_le, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a₁ a₂ hgap₁ hgap₂; by_contra ha12
    have ha1 := hgap₁.1; have hag1 := hgap₁.2.1; have ha2 := hgap₂.1; have hag2 := hgap₂.2.1
    obtain ⟨m, hm, hd⟩ := hres (u := ⟨a₁ + k, by omega⟩) (v := ⟨a₂ + k, by omega⟩)
      (by simp [Fin.ext_iff]; omega)
    have h1 := pathDist_ge_of_isPathGap hgap₁ hm (t := k) (by omega)
    have h2 := pathDist_ge_of_isPathGap hgap₂ hm (t := k) (by omega)
    omega
  · intro x y hgx hgy; have hx := hx_le hgx; have hy := hy_le hgy; by_contra hgt; push Not at hgt
    obtain ⟨m, hm, hd⟩ := hres (u := ⟨0, by omega⟩) (v := ⟨n - 1, by omega⟩)
      (by simp [Fin.ext_iff]; omega)
    have h1 := pathDist_ge_of_isPathInitialGap hgx hm (t := 0) (by omega)
    have h2 := pathDist_ge_of_isPathTerminalGap hgy hm (t := 0) (by omega)
    rw [show (⟨n - 1 - 0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ from Fin.ext (by simp)] at h2
    omega
  · intro a x y hga hgx hgy hxy
    have hx := hx_le hgx; have hy := hy_le hgy; have ha := hga.1; have hag := hga.2.1
    by_cases hxk1 : x = k + 1
    · obtain ⟨m, hm, hd⟩ := hres (u := ⟨a + k, by omega⟩) (v := ⟨0, by omega⟩)
        (by simp [Fin.ext_iff]; omega)
      have h1 := pathDist_ge_of_isPathGap hga hm (t := k) (by omega)
      have h2 := pathDist_ge_of_isPathInitialGap hgx hm (t := 0) (by omega)
      omega
    · obtain ⟨m, hm, hd⟩ := hres (u := ⟨a + k, by omega⟩) (v := ⟨n - 1, by omega⟩)
        (by simp [Fin.ext_iff]; omega)
      have h1 := pathDist_ge_of_isPathGap hga hm (t := k) (by omega)
      have h2 := pathDist_ge_of_isPathTerminalGap hgy hm (t := 0) (by omega)
      rw [show (⟨n - 1 - 0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ from Fin.ext (by simp)] at h2
      omega
  · suffices hright : ∀ {a₁ a₂ g₁ g₂ : ℕ}, IsPathGap n (M : Set (Fin n)) a₁ g₁ →
        IsPathGap n (M : Set (Fin n)) a₂ g₂ → a₂ = a₁ + g₁ + 1 → k + 1 ≤ g₁ → g₂ ≤ k by
      intro a₁ a₂ g₁ g₂ hgap₁ hgap₂ hnb hg₁
      rcases hnb with h12 | h21
      · exact hright hgap₁ hgap₂ h12 hg₁
      · by_contra hgt; have := hright hgap₂ hgap₁ h21 (by omega); omega
    intro a₁ a₂ g₁ g₂ hgap₁ hgap₂ ha₂ hg₁
    rcases hgap₁ with ⟨ha1, hag1, _, _, hInt1⟩; rcases hgap₂ with ⟨ha2, hag2, _, _, hInt2⟩
    by_contra hgt; push Not at hgt
    obtain ⟨m, hm, hd⟩ := hres (u := ⟨a₁ + g₁ - 1, by omega⟩) (v := ⟨a₂, by omega⟩)
      (by simp [Fin.ext_iff]; omega)
    rw [pathGraph_dist_eq, pathGraph_dist_eq] at hd; dsimp only at hd
    by_cases hmw : m.val = a₁ + g₁
    · omega
    · have hout : m.val ≤ a₁ - 1 ∨ a₂ + g₂ ≤ m.val := by
        by_contra hnot; push Not at hnot
        rcases lt_or_gt_of_ne hmw with hlt | hgt'
        · exact hInt1 (m.val - a₁) (by omega)
            ((show (⟨a₁ + (m.val - a₁), by omega⟩ : Fin n) = m from Fin.ext (by dsimp; omega)) ▸ hm)
        · exact hInt2 (m.val - a₂) (by omega)
            ((show (⟨a₂ + (m.val - a₂), by omega⟩ : Fin n) = m from Fin.ext (by dsimp; omega)) ▸ hm)
      omega
  · intro x a g hgx hga hax hx1
    rcases hgx with ⟨hx, _, hIntx⟩; rcases hga with ⟨ha, hag, _, _, hInta⟩
    by_contra hgt; push Not at hgt
    obtain ⟨m, hm, hd⟩ := hres (u := ⟨x - 1, by omega⟩) (v := ⟨a, by omega⟩)
      (by simp [Fin.ext_iff]; omega)
    rw [pathGraph_dist_eq, pathGraph_dist_eq] at hd; dsimp only at hd
    by_cases hmx : m.val = x
    · omega
    · have hge : a + g ≤ m.val := by
        by_contra hlt; push Not at hlt
        rcases lt_or_gt_of_ne hmx with hlt' | hgt'
        · exact hIntx m.val (by omega) ((show (⟨m.val, m.isLt⟩ : Fin n) = m from rfl) ▸ hm)
        · exact hInta (m.val - a) (by omega)
            ((show (⟨a + (m.val - a), by omega⟩ : Fin n) = m from Fin.ext (by dsimp; omega)) ▸ hm)
      omega
  · intro y a g hgy hga hsum hy1
    rcases hgy with ⟨hy, _, hInty⟩; rcases hga with ⟨ha, hag, _, _, hInta⟩
    by_contra hgt; push Not at hgt
    obtain ⟨m, hm, hd⟩ := hres (u := ⟨a + g - 1, by omega⟩) (v := ⟨n - y, by omega⟩)
      (by simp [Fin.ext_iff]; omega)
    rw [pathGraph_dist_eq, pathGraph_dist_eq] at hd; dsimp only at hd
    by_cases hmy : m.val = a + g
    · omega
    · have hle : m.val ≤ a - 1 := by
        by_contra hgt'; push Not at hgt'
        rcases lt_or_gt_of_ne hmy with hlt' | hgt''
        · exact hInta (m.val - a) (by omega)
            ((show (⟨a + (m.val - a), by omega⟩ : Fin n) = m from Fin.ext (by dsimp; omega)) ▸ hm)
        · exact hInty (n - 1 - m.val) (by omega)
            ((show (⟨n - 1 - (n - 1 - m.val), by omega⟩ : Fin n) = m from
              Fin.ext (by dsimp; have := m.isLt; omega)) ▸ hm)
      omega

private lemma two_le_card_of_isDistKResolvingSet_pathGraph {n k : ℕ} (hn : k + 3 ≤ n) (hk : 1 ≤ k)
    {S : Finset (Fin n)} (hres : (pathGraph n).IsDistKResolvingSet k (S : Set (Fin n))) :
    2 ≤ S.card := by
  have hres' : ∀ {u v : Fin n}, u ≠ v →
      ∃ m ∈ S, min ((pathGraph n).dist m u) (k + 1) ≠ min ((pathGraph n).dist m v) (k + 1) :=
    (pathGraph_isDistKResolvingSet_iff (by omega) S).mp hres
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  by_contra hlt
  obtain ⟨v, hv⟩ := Finset.card_le_one_iff_subset_singleton.mp (show S.card ≤ 1 by omega)
  by_cases hv0 : v.val = 0
  · obtain ⟨w, hw, hd⟩ := hres' (u := ⟨k + 1, by omega⟩) (v := ⟨k + 2, by omega⟩)
      (by simp [Fin.ext_iff])
    have hwv := Finset.mem_singleton.mp (hv (Finset.mem_coe.mp hw)); subst hwv
    rw [pathGraph_dist_eq, pathGraph_dist_eq] at hd; dsimp only at hd; omega
  · by_cases hv_end : v.val + 1 = n
    · obtain ⟨w, hw, hd⟩ := hres' (u := ⟨0, by omega⟩) (v := ⟨1, by omega⟩)
        (by simp [Fin.ext_iff])
      have hwv := Finset.mem_singleton.mp (hv (Finset.mem_coe.mp hw)); subst hwv
      rw [pathGraph_dist_eq, pathGraph_dist_eq] at hd; dsimp only at hd; omega
    · obtain ⟨w, hw, hd⟩ := hres' (u := ⟨v.val - 1, by omega⟩) (v := ⟨v.val + 1, by omega⟩)
        (by simp [Fin.ext_iff])
      have hwv := Finset.mem_singleton.mp (hv (Finset.mem_coe.mp hw)); subst hwv
      rw [pathGraph_dist_eq, pathGraph_dist_eq] at hd; dsimp only at hd; omega

/-- **Theorem 5.15**: Exact distance-`k` dimension (`1 ≤ k`) of
`pathGraph n` for `2 ≤ n`. -/
theorem kdim_path {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    (pathGraph n).distKDim k =
      if n ≤ k + 2 then 1
      else if n ≤ 3 * k + 3 then 2
      else if k + 3 ≤ n % (3 * k + 2) ∧ n % (3 * k + 2) ≤ (3 * k + 6) / 2 - 1 then
        (2 * n + 4 * k - 1) / (3 * k + 2)
      else (2 * n + 3 * k - 1) / (3 * k + 2) := by
  by_cases hn1 : n ≤ k + 2
  · rw [ite_eq_left hn1]
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    refine le_antisymm ?_ ((pathGraph n).one_le_distKDim_of_nontrivial k)
    let u₀ : Fin n := ⟨0, by omega⟩
    have hres : (pathGraph n).IsDistKResolvingSet k ({u₀} : Finset (Fin n)) :=
      (pathGraph_isDistKResolvingSet_iff (by omega) {u₀}).mpr fun {x y} hxy ↦ ⟨u₀, by simp, by
        have hx := x.isLt; have hy := y.isLt; rw [pathGraph_dist_eq, pathGraph_dist_eq]
        intro h; apply hxy; ext; dsimp [u₀] at h; omega⟩
    exact (distKDim_le_of_isDistKResolvingSet hres).trans_eq (Finset.card_singleton _)
  · rw [ite_eq_right hn1]; push Not at hn1
    by_cases hn2 : n ≤ 3 * k + 3
    · rw [ite_eq_left hn2]
      refine le_antisymm ?_ ?_
      · let α := min (2 * k + 1) (n - 1)
        let uk : Fin n := ⟨k, by omega⟩; let uα : Fin n := ⟨α, by omega⟩
        have hres : (pathGraph n).IsDistKResolvingSet k ({uk, uα} : Finset (Fin n)) :=
          (pathGraph_isDistKResolvingSet_iff (by omega) {uk, uα}).mpr fun {x y} hxy ↦ by
            by_contra hall; push Not at hall
            have h1 := hall uk (by simp); have h2 := hall uα (by simp)
            have hx := x.isLt; have hy := y.isLt; rw [pathGraph_dist_eq, pathGraph_dist_eq] at h1 h2
            apply hxy; ext; dsimp [uk, uα, α] at h1 h2; omega
        exact (distKDim_le_of_isDistKResolvingSet hres).trans Finset.card_le_two
      · obtain ⟨S, hScard, hS⟩ := (pathGraph n).exists_finset_card_eq_distKDim k
        rw [← hScard]; exact two_le_card_of_isDistKResolvingSet_pathGraph hn1 hk hS
    · rw [ite_eq_right hn2]; push Not at hn2
      suffices heq_cyc : (pathGraph n).distKDim k = (cycleGraph n).distKDim k by
        rw [heq_cyc, kdim_cycle (by omega) hk, ite_eq_right (show ¬ n ≤ 3 * k + 3 by omega)]
      refine le_antisymm ?_ ?_
      · obtain ⟨S, hres_c, hScard, a, g, hg_long, hgap⟩ :=
          exists_cycleGraph_distKResolvingSet_with_long_gap hn2 hk
        let c := finAddNat a k
        let S' : Finset (Fin n) := S.map (cycleGraphShiftIso c).symm.toEquiv.toEmbedding
        have hS'_res_c : (cycleGraph n).IsDistKResolvingSet k (S' : Set (Fin n)) := by
          have hcoe : (S' : Set (Fin n)) = (cycleGraphShiftIso c).symm '' (S : Set (Fin n)) := by
            ext z; simp [S']
          rw [hcoe]; exact ((cycleGraphShiftIso c).symm.isDistKResolvingSet_iff).mpr hres_c
        have hS'_bounds : ∀ m ∈ S', k ≤ m.val ∧ m.val + k < n := by
          intro m hm; obtain ⟨w, hwS, rfl⟩ := Finset.mem_map.mp hm
          have hgap' := isCycleGap_iff_finAddNat.mp hgap
          let m' : Fin n := finAddNat w (n - c.val)
          have hw_ak : w = finAddNat a (k + m'.val) := by
            have hw_c : finAddNat c m'.val = w := by
              ext; simp only [finAddNat_def, m']
              rw [Nat.add_mod c.val, Nat.mod_mod, ← Nat.add_mod,
                show c.val + (w.val + (n - c.val)) = w.val + n by have := c.isLt; omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt w.isLt]
            rw [← hw_c]; dsimp [c]; rw [finAddNat_add]
          by_contra hnot; push Not at hnot
          rcases lt_or_ge m'.val k with hmk | hmk
          · exact hgap'.2.2 (k + m'.val) (by omega) (hw_ak ▸ Finset.mem_coe.mpr hwS)
          · have hsum_ge : n ≤ m'.val + k := hnot hmk
            have hw_eq : w = finAddNat a (m'.val - (n - k)) := by
              rw [hw_ak]; ext; simp only [finAddNat_def]
              have hm'lt := m'.isLt
              rw [show a.val + (k + m'.val) = a.val + (m'.val - (n - k)) + n by omega,
                Nat.add_mod_right]
            exact hgap'.2.2 (m'.val - (n - k)) (by omega) (hw_eq ▸ Finset.mem_coe.mpr hwS)
        have hres_p : (pathGraph n).IsDistKResolvingSet k (S' : Set (Fin n)) := by
          rw [pathGraph_isDistKResolvingSet_iff (by omega)]
          intro u v huv
          have hconn_c := cycleGraph_connected (by omega : 1 ≤ n)
          obtain ⟨m, hmS', hd_c⟩ :=
            (hconn_c.isDistKResolvingSet_iff_dist k (S' : Set (Fin n))).mp hS'_res_c huv
          refine ⟨m, hmS', ?_⟩
          have hmb := hS'_bounds m hmS'
          have hdist_eq : ∀ z : Fin n,
              min ((pathGraph n).dist m z) (k + 1) = min (cycDist n m z) (k + 1) := fun z ↦ by
            have hz := z.isLt; rw [pathGraph_dist_eq]
            rw [cycDist_def]; simp only [cycFwd_eq_ite]; split_ifs <;> omega
          rw [cycleGraph_dist_eq (by omega), cycleGraph_dist_eq (by omega)] at hd_c
          rwa [hdist_eq u, hdist_eq v]
        calc (pathGraph n).distKDim k ≤ S'.card := distKDim_le_of_isDistKResolvingSet hres_p
          _ = S.card := Finset.card_map _
          _ = (cycleGraph n).distKDim k := by
              rw [hScard, kdim_cycle (by omega) hk, ite_eq_right (show ¬ n ≤ 3 * k + 3 by omega)]
      · obtain ⟨S, hScard, hS⟩ := (pathGraph n).exists_finset_card_eq_distKDim k
        rw [← hScard]
        have hS2 := two_le_card_of_isDistKResolvingSet_pathGraph hn1 hk hS
        have hlem := lem_path hk hn1 hS
        have hne_S : S.Nonempty := Finset.card_pos.mp (by omega)
        let u_min := S.min' hne_S; let u_max := S.max' hne_S
        have hmin_mem : u_min ∈ S := Finset.min'_mem S hne_S
        have hmax_mem : u_max ∈ S := Finset.max'_mem S hne_S
        have hmin_le : ∀ w ∈ S, u_min.val ≤ w.val := fun w hw ↦ Finset.min'_le S w hw
        have hle_max : ∀ w ∈ S, w.val ≤ u_max.val := fun w hw ↦ Finset.le_max' S w hw
        have hinit_gap : IsPathInitialGap n (S : Set (Fin n)) u_min.val :=
          ⟨u_min.isLt, by convert hmin_mem, fun t ht hm ↦ by
            have := hmin_le ⟨t, by omega⟩ hm; simp at this; omega⟩
        have hterm_gap : IsPathTerminalGap n (S : Set (Fin n)) (n - 1 - u_max.val) :=
          ⟨by omega, by
            have heq_max : (⟨n - 1 - (n - 1 - u_max.val), by omega⟩ : Fin n) = u_max :=
              Fin.ext (by dsimp; have := u_max.isLt; omega)
            rw [heq_max]; exact Finset.mem_coe.mpr hmax_mem,
            fun t ht hm ↦ by
              have := hle_max ⟨n - 1 - t, by omega⟩ hm; simp at this; omega⟩
        have hstep_lt_max : ∀ u ∈ S, u ≠ u_max →
            cycStep S hS2 u = (finAddNat u (cycStep S hS2 u)).val - u.val := by
          intro u hu humax
          have hlt_max : u.val < u_max.val :=
            lt_of_le_of_ne (hle_max u hu) (Fin.val_ne_of_ne humax)
          have hle1 := cycStep_le_cycFwd S hS2 hmax_mem (Ne.symm humax)
          have hfwd_max : cycFwd u u_max = u_max.val - u.val := by
            simp only [cycFwd_eq_ite, ite_eq_left (le_of_lt hlt_max)]
          have hpos := cycStep_pos_lt S hS2 u
          have hval : (finAddNat u (cycStep S hS2 u)).val = u.val + cycStep S hS2 u := by
            rw [finAddNat_def]; exact Nat.mod_eq_of_lt (by omega)
          omega
        have hstep_max : finAddNat u_max (cycStep S hS2 u_max) = u_min ∧
            cycStep S hS2 u_max - 1 = u_min.val + (n - 1 - u_max.val) := by
          have humax_min : u_max ≠ u_min := fun h ↦ by
            have hsub : S ⊆ {u_min} := fun w hw ↦ Finset.mem_singleton.mpr <| Fin.ext <| by
              have := hmin_le w hw; have := hle_max w hw; rw [h] at this; omega
            have := (Finset.card_le_card hsub).trans (Finset.card_singleton _).le; omega
          have hle1 := cycStep_le_cycFwd S hS2 hmin_mem humax_min.symm
          have hfwd_min : cycFwd u_max u_min = u_min.val + n - u_max.val := by
            have := hmin_le u_max hmax_mem
            simp only [cycFwd_eq_ite, ite_eq_right (show ¬ u_max.val ≤ u_min.val by omega)]
          obtain ⟨w, hw, hfw⟩ := Finset.mem_image.mp (cycStep_mem_image S hS2 u_max)
          obtain ⟨hwu, hwS⟩ := Finset.mem_erase.mp hw
          have hmin_w := hmin_le w hwS; have hmax_w := hle_max w hwS
          have hw_eq : w = u_min := Fin.ext <| by
            simp only [cycFwd_eq_ite] at hfw; split_ifs at hfw <;> omega
          subst hw_eq
          refine ⟨by rw [← hfw, finAddNat_cycFwd], ?_⟩
          have := u_max.isLt; omega
        have hint_gap : ∀ u ∈ S, u ≠ u_max →
            IsPathGap n (S : Set (Fin n)) (u.val + 1) (cycStep S hS2 u - 1) := by
          intro u hu humax
          have hstep_eq := hstep_lt_max u hu humax
          have hwS := finAddNat_cycStep_mem S hS2 u
          have hpos := cycStep_pos_lt S hS2 u
          have heq1 : (⟨u.val + 1 - 1, by omega⟩ : Fin n) = u := Fin.ext (by simp)
          have heq2 : (⟨u.val + 1 + (cycStep S hS2 u - 1), by omega⟩ : Fin n) =
              finAddNat u (cycStep S hS2 u) := Fin.ext (by dsimp; omega)
          refine ⟨by omega, by omega, heq1 ▸ Finset.mem_coe.mpr hu,
            heq2 ▸ Finset.mem_coe.mpr hwS, fun t ht hm ↦ ?_⟩
          have hne : (⟨u.val + 1 + t, by omega⟩ : Fin n) ≠ u := by simp [Fin.ext_iff]; omega
          have hle := cycStep_le_cycFwd S hS2 hm hne
          have hfwd_t : cycFwd u ⟨u.val + 1 + t, by omega⟩ = 1 + t := by
            simp only [cycFwd_eq_ite, ite_eq_left (show u.val ≤ u.val + 1 + t by omega)]; omega
          omega
        have hS3 : 3 ≤ S.card := by
          by_contra hlt; push Not at hlt
          obtain ⟨u, v, huv, hSuv⟩ := Finset.card_eq_two.mp (by omega : S.card = 2)
          have humin_max : u_min ≠ u_max := fun h ↦ by
            have hsub : S ⊆ {u_min} := fun w hw ↦ Finset.mem_singleton.mpr <| Fin.ext <| by
              have := hmin_le w hw; have := hle_max w hw; rw [← h] at this; omega
            have := (Finset.card_le_card hsub).trans (Finset.card_singleton _).le; omega
          have hS_eq : S = {u_min, u_max} := by
            refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) (by simp [humin_max]; omega)
            have hw1 : w = u ∨ w = v := by simpa [hSuv] using hw
            have h1 : u_min = u ∨ u_min = v := by simpa [hSuv] using hmin_mem
            have h2 : u_max = u ∨ u_max = v := by simpa [hSuv] using hmax_mem
            rcases hw1 with rfl | rfl <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · exact absurd (h1.trans h2.symm) humin_max
            · exact Finset.mem_insert.mpr (Or.inl h1.symm)
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h2.symm)
            · exact absurd (h1.trans h2.symm) humin_max
            · exact absurd (h1.trans h2.symm) humin_max
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h2.symm)
            · exact Finset.mem_insert.mpr (Or.inl h1.symm)
            · exact absurd (h1.trans h2.symm) humin_max
          have hnxt_min : finAddNat u_min (cycStep S hS2 u_min) = u_max := by
            have hm' := (Finset.ext_iff.mp hS_eq _).mp (finAddNat_cycStep_mem S hS2 u_min)
            have hne : finAddNat u_min (cycStep S hS2 u_min) ≠ u_min := fun h ↦ by
              have h1 := congrArg (cycFwd u_min) h
              rw [cycFwd_finAddNat u_min (cycStep_pos_lt S hS2 u_min).2] at h1
              simp [cycFwd_eq_ite] at h1; have := (cycStep_pos_lt S hS2 u_min).1; omega
            simpa [hne] using hm'
          have hgap_min := hint_gap u_min hmin_mem humin_max
          have hstep_eq := hstep_lt_max u_min hmin_mem humin_max
          rw [hnxt_min] at hstep_eq
          have h1 := hlem.1 hgap_min; have h2 := hlem.2.2.2.2.1 hinit_gap hterm_gap
          by_cases hx0 : u_min.val = 0
          · by_cases hy0 : n - 1 - u_max.val = 0
            · omega
            · have := hlem.2.2.2.2.2.2.2.2 hterm_gap hgap_min (by omega) (by omega); omega
          · have := hlem.2.2.2.2.2.2.2.1 hinit_gap hgap_min (by omega) (by omega); omega
        let g : Fin n → ℕ := fun u ↦ cycStep S hS2 u - 1
        have hsum_g : ∑ u ∈ S, g u + S.card = n := by
          have hpos : ∀ u ∈ S, 1 ≤ cycStep S hS2 u := fun u _ ↦ (cycStep_pos_lt S hS2 u).1
          calc ∑ u ∈ S, g u + S.card = ∑ u ∈ S, (g u + 1) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
            _ = ∑ u ∈ S, cycStep S hS2 u :=
                Finset.sum_congr rfl fun u hu ↦ by dsimp [g]; have := hpos u hu; omega
            _ = n := cycStep_sum_eq S hS2
        let S₀ := S.erase u_max
        have hS₀_card : S₀.card = S.card - 1 := Finset.card_erase_of_mem hmax_mem
        have hsplit_max : ∑ u ∈ S, g u = g u_max + ∑ u ∈ S₀, g u :=
          (Finset.add_sum_erase S g hmax_mem).symm
        let x := u_min.val; let y := n - 1 - u_max.val
        have hg_max : g u_max = x + y := hstep_max.2
        have hx_le : x ≤ k + 1 := hlem.2.1 hinit_gap
        have hy_le : y ≤ k + 1 := hlem.2.2.1 hterm_gap
        have hxy_le : x + y ≤ 2 * k + 1 := hlem.2.2.2.2.1 hinit_gap hterm_gap
        let L₀ := S₀.filter fun u ↦ k + 1 ≤ g u
        have hno_2k1_end : (x = k + 1 ∨ y = k + 1) → ∀ u ∈ L₀, g u ≠ 2 * k + 1 := by
          intro hend u huL hgu
          obtain ⟨huS₀, _⟩ := Finset.mem_filter.mp huL
          obtain ⟨humax, huS⟩ := Finset.mem_erase.mp huS₀
          have hgap := (show cycStep S hS2 u - 1 = 2 * k + 1 from hgu) ▸ hint_gap u huS humax
          have hres' : ∀ {u v : Fin n}, u ≠ v →
              ∃ m ∈ S, min ((pathGraph n).dist m u) (k + 1) ≠
                min ((pathGraph n).dist m v) (k + 1) :=
            (pathGraph_isDistKResolvingSet_iff (by omega) S).mp hS
          have ha := hgap.1; have hag := hgap.2.1
          rcases hend with hxk1 | hyk1
          · obtain ⟨m, hm, hd⟩ := hres' (u := ⟨u.val + 1 + k, by omega⟩) (v := ⟨0, by omega⟩)
              (by simp [Fin.ext_iff])
            have h1 := pathDist_ge_of_isPathGap hgap hm (t := k) (by omega)
            have h2 := pathDist_ge_of_isPathInitialGap hinit_gap hm (t := 0) (by omega); omega
          · obtain ⟨m, hm, hd⟩ := hres' (u := ⟨u.val + 1 + k, by omega⟩) (v := ⟨n - 1, by omega⟩)
              (by simp [Fin.ext_iff]; omega)
            have h1 := pathDist_ge_of_isPathGap hgap hm (t := k) (by omega)
            have h2 := pathDist_ge_of_isPathTerminalGap hterm_gap hm (t := 0) (by omega)
            rw [show (⟨n - 1 - 0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ from
              Fin.ext (by simp)] at h2
            omega
        have hL₀_sum : ∑ u ∈ L₀, g u ≤
            if x + y = 2 * k + 1 ∨ x = k + 1 ∨ y = k + 1 then 2 * k * L₀.card
            else 2 * k * L₀.card + 1 := by
          split_ifs with hcond
          · calc ∑ u ∈ L₀, g u ≤ ∑ _u ∈ L₀, (2 * k) := Finset.sum_le_sum fun u huL ↦ by
                  obtain ⟨huS₀, _⟩ := Finset.mem_filter.mp huL
                  obtain ⟨humax, huS⟩ := Finset.mem_erase.mp huS₀
                  have hle := hlem.1 (hint_gap u huS humax)
                  have hne : g u ≠ 2 * k + 1 := by
                    rcases hcond with hxy2k | hend
                    · exact fun hgu ↦ hlem.2.2.2.2.2.1
                        ((show cycStep S hS2 u - 1 = 2 * k + 1 from hgu) ▸ hint_gap u huS humax)
                        hinit_gap hterm_gap hxy2k
                    · exact hno_2k1_end hend u huL
                  dsimp [g] at hle hne ⊢; omega
              _ = 2 * k * L₀.card := by simp [Nat.mul_comm]
          · by_cases hex : ∃ u ∈ L₀, g u = 2 * k + 1
            · obtain ⟨u₀, hu₀L, hgu₀⟩ := hex
              have hsum_rest : ∑ u ∈ L₀ \ {u₀}, g u ≤ ∑ _u ∈ L₀ \ {u₀}, (2 * k) := by
                refine Finset.sum_le_sum fun u hu ↦ ?_
                obtain ⟨huL, hu_ne⟩ := Finset.mem_sdiff.mp hu
                obtain ⟨huS₀, _⟩ := Finset.mem_filter.mp huL
                obtain ⟨humax, huS⟩ := Finset.mem_erase.mp huS₀
                have hle := hlem.1 (hint_gap u huS humax)
                have hne : g u ≠ 2 * k + 1 := fun heq ↦ hu_ne <| Finset.mem_singleton.mpr <| by
                  obtain ⟨hu₀S₀, _⟩ := Finset.mem_filter.mp hu₀L
                  obtain ⟨hu₀max, hu₀S⟩ := Finset.mem_erase.mp hu₀S₀
                  have := hlem.2.2.2.1
                    ((show cycStep S hS2 u - 1 = 2 * k + 1 from heq) ▸ hint_gap u huS humax)
                    ((show cycStep S hS2 u₀ - 1 = 2 * k + 1 from hgu₀) ▸ hint_gap u₀ hu₀S hu₀max)
                  ext; omega
                dsimp [g] at hle hne ⊢; omega
              rw [← Finset.add_sum_erase L₀ g hu₀L, Finset.erase_eq]
              simp only [Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset
                (Finset.singleton_subset_iff.mpr hu₀L), Finset.card_singleton,
                Nat.mul_comm _ (2 * k)] at hsum_rest
              have hL_pos : 1 ≤ L₀.card := Finset.card_pos.mpr ⟨u₀, hu₀L⟩
              have hmul : 2 * k * (L₀.card - 1) + 2 * k = 2 * k * L₀.card := by
                conv_rhs => rw [show L₀.card = (L₀.card - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
              calc g u₀ + ∑ u ∈ L₀ \ {u₀}, g u
                  ≤ (2 * k + 1) + 2 * k * (L₀.card - 1) := Nat.add_le_add (le_of_eq hgu₀) hsum_rest
                _ = 2 * k * L₀.card + 1 := by omega
            · push Not at hex
              calc ∑ u ∈ L₀, g u ≤ ∑ _u ∈ L₀, (2 * k) := Finset.sum_le_sum fun u huL ↦ by
                    obtain ⟨huS₀, _⟩ := Finset.mem_filter.mp huL
                    obtain ⟨humax, huS⟩ := Finset.mem_erase.mp huS₀
                    have hle := hlem.1 (hint_gap u huS humax)
                    have hne := hex u huL; dsimp [g] at hle hne ⊢; omega
                _ = 2 * k * L₀.card := by simp [Nat.mul_comm]
                _ ≤ 2 * k * L₀.card + 1 := by omega
        have hR₀_sum : ∑ u ∈ S₀ \ L₀, g u ≤ k * (S₀.card - L₀.card) := by
          calc ∑ u ∈ S₀ \ L₀, g u ≤ ∑ _u ∈ S₀ \ L₀, k := Finset.sum_le_sum fun u hu ↦ by
                obtain ⟨huS₀, hu_not⟩ := Finset.mem_sdiff.mp hu
                have hlt : ¬ k + 1 ≤ g u := fun hge ↦ hu_not (Finset.mem_filter.mpr ⟨huS₀, hge⟩)
                dsimp [g] at hlt ⊢; omega
            _ = k * (S₀.card - L₀.card) := by
                rw [Finset.sum_const, smul_eq_mul,
                  Finset.card_sdiff_of_subset (Finset.filter_subset (fun u ↦ k + 1 ≤ g u) S₀),
                  Nat.mul_comm]
        have htot₀ : ∑ u ∈ S₀, g u = ∑ u ∈ L₀, g u + ∑ u ∈ S₀ \ L₀, g u := by
          rw [← Finset.sum_sdiff (Finset.filter_subset (fun u ↦ k + 1 ≤ g u) S₀), add_comm]
        let nxt : Fin n → Fin n := fun u ↦ finAddNat u (cycStep S hS2 u)
        have hinj_L₀ : Set.InjOn nxt (L₀ : Set (Fin n)) :=
          (cycNext_injOn S hS3).mono fun u hu ↦
            Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_filter.mp hu).1)
        have hnxt_props : ∀ u ∈ L₀, nxt u ∈ S \ L₀ ∧ (1 ≤ y → nxt u ≠ u_max) ∧ nxt u ≠ u_min := by
          intro u huL
          obtain ⟨huS₀, hgu⟩ := Finset.mem_filter.mp huL
          obtain ⟨humax, huS⟩ := Finset.mem_erase.mp huS₀
          have hwS : nxt u ∈ S := finAddNat_cycStep_mem S hS2 u
          have hw_ne_min : nxt u ≠ u_min := fun h ↦
            humax (cycNext_injOn S hS3 huS hmax_mem (h.trans hstep_max.1.symm))
          have hw_ne_max : 1 ≤ y → nxt u ≠ u_max := fun hy1 hwm ↦ by
            have hstep_eq := hstep_lt_max u huS humax
            have hwm' : finAddNat u (cycStep S hS2 u) = u_max := hwm
            rw [hwm'] at hstep_eq
            have := u_max.isLt; have := hle_max u huS
            have hle := hlem.2.2.2.2.2.2.2.2 hterm_gap (hint_gap u huS humax) (by omega) hy1
            dsimp [g] at hgu; omega
          refine ⟨Finset.mem_sdiff.mpr ⟨hwS, ?_⟩, hw_ne_max, hw_ne_min⟩
          by_cases hwm : nxt u = u_max
          · simp [L₀, S₀, hwm]
          · simp only [L₀, S₀, Finset.mem_filter, Finset.mem_erase, not_and_or, not_le]
            have hstep_eq := hstep_lt_max u huS humax
            have hpos := cycStep_pos_lt S hS2 u
            have hlt_max : u.val < u_max.val :=
              lt_of_le_of_ne (hle_max u huS) (Fin.val_ne_of_ne humax)
            have hnxt_val : (nxt u).val = u.val + cycStep S hS2 u := by
              dsimp [nxt]; rw [finAddNat_def]
              exact Nat.mod_eq_of_lt (by have := u_max.isLt; omega)
            have hle := hlem.2.2.2.2.2.2.1 (hint_gap u huS humax) (hint_gap (nxt u) hwS hwm)
              (Or.inl (by omega)) hgu
            dsimp [g]; exact Or.inr (by omega)
        have hmin_not_L₀ : 1 ≤ x → u_min ∉ L₀ := fun hx1 hminL ↦ by
          obtain ⟨huS₀, hgu⟩ := Finset.mem_filter.mp hminL
          obtain ⟨humax, _⟩ := Finset.mem_erase.mp huS₀
          have hle := hlem.2.2.2.2.2.2.2.1 hinit_gap (hint_gap u_min hmin_mem humax) rfl hx1
          dsimp [g] at hgu; omega
        have hL₀_bound : 2 * L₀.card ≤
            S.card - (if 1 ≤ x then 1 else 0) - (if 1 ≤ y then 1 else 0) := by
          let T : Finset (Fin n) := if 1 ≤ y then S₀ else S
          let B : Finset (Fin n) := if 1 ≤ x then T \ {u_min} else T
          have hL₀_sub_B : L₀ ⊆ B := by
            intro u hu; have huS₀ := (Finset.mem_filter.mp hu).1
            have huT : u ∈ T := by
              dsimp [T]; split_ifs
              · exact huS₀
              · exact Finset.mem_of_mem_erase huS₀
            dsimp [B]; split_ifs with hx1
            · exact Finset.mem_sdiff.mpr ⟨huT, by
                rw [Finset.mem_singleton]; exact fun h ↦ hmin_not_L₀ hx1 (h ▸ hu)⟩
            · exact huT
          have himg_sub : L₀.image nxt ⊆ B \ L₀ := by
            intro w hw; obtain ⟨u, huL, rfl⟩ := Finset.mem_image.mp hw
            obtain ⟨hwS, hwmax, hwmin⟩ := hnxt_props u huL
            rw [Finset.mem_sdiff] at hwS ⊢
            refine ⟨?_, hwS.2⟩
            have hwT : nxt u ∈ T := by
              dsimp [T]; split_ifs with hy1
              · exact Finset.mem_erase.mpr ⟨hwmax hy1, hwS.1⟩
              · exact hwS.1
            dsimp [B]; split_ifs
            · exact Finset.mem_sdiff.mpr ⟨hwT, by simp [hwmin]⟩
            · exact hwT
          have hle :=
            (Finset.card_image_of_injOn hinj_L₀).symm.trans_le (Finset.card_le_card himg_sub)
          rw [Finset.card_sdiff_of_subset hL₀_sub_B] at hle
          have hT_card : T.card = S.card - (if 1 ≤ y then 1 else 0) := by
            dsimp [T]; split_ifs <;> simp [hS₀_card]
          have hB_card : B.card = T.card - (if 1 ≤ x then 1 else 0) := by
            dsimp [B]; split_ifs with hx1
            · rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr _),
                Finset.card_singleton]
              dsimp [T]; split_ifs
              · exact Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by omega), hmin_mem⟩
              · exact hmin_mem
            · simp
          omega
        rw [kdim_cycle (by omega) hk]
        simp only [ite_eq_right (show ¬ n ≤ 3 * k + 3 by omega)]
        refine distKDim_lower_bound_of_gap_sum hn2 hk (fun l hl ↦ ?_) (fun l hl ↦ ?_)
        · have hl_pos : 1 ≤ l := by omega
          have hkl : k * L₀.card ≤ k * l := Nat.mul_le_mul_left k (by omega)
          have h2kL : (2 * k) * L₀.card = k * L₀.card + k * L₀.card := by ring
          have hkS₀ : k * S₀.card = 2 * (k * l) - k := by
            rw [hS₀_card, hl, Nat.mul_sub, show k * (2 * l) = 2 * (k * l) by ring, mul_one]
          have hR_sum : k * (S₀.card - L₀.card) + k * L₀.card = 2 * (k * l) - k := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (Finset.card_filter_le _ _), hkS₀]
          have htot_bound : ∑ u ∈ S, g u ≤ 3 * (k * l) + 1 := by
            by_cases hxy0 : x = 0 ∧ y = 0
            · split_ifs at hL₀_sum <;> omega
            · have hxy_ind : 1 ≤ (if 1 ≤ x then 1 else 0) + (if 1 ≤ y then 1 else 0) := by
                split_ifs <;> omega
              have hkl1 : k * L₀.card ≤ k * (l - 1) := Nat.mul_le_mul_left k (by omega)
              have hk_sub : k * (l - 1) + k = k * l := by
                rw [← Nat.mul_add_one, show l - 1 + 1 = l by omega]
              split_ifs at hL₀_sum <;> omega
          rw [show (3 * k + 2) * l = 3 * (k * l) + 2 * l by ring]; omega
        · have hl_pos : 1 ≤ l := by omega
          have hkl : k * L₀.card ≤ k * l := Nat.mul_le_mul_left k (by omega)
          have h2kL : (2 * k) * L₀.card = k * L₀.card + k * L₀.card := by ring
          have hkS₀ : k * S₀.card = 2 * (k * l) := by
            rw [hS₀_card, hl, show 2 * l + 1 - 1 = 2 * l by omega]; ring
          have hR_sum : k * (S₀.card - L₀.card) + k * L₀.card = 2 * (k * l) := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (Finset.card_filter_le _ _), hkS₀]
          have htot_bound : ∑ u ∈ S, g u ≤ 3 * (k * l) + k + 1 := by
            by_cases hx1 : 1 ≤ x <;> by_cases hy1 : 1 ≤ y
            · have hxy_ind : (if 1 ≤ x then 1 else 0) = 1 ∧ (if 1 ≤ y then 1 else 0) = 1 :=
                ⟨ite_eq_left hx1, ite_eq_left hy1⟩
              have hkl1 : k * L₀.card ≤ k * (l - 1) := Nat.mul_le_mul_left k (by omega)
              have hk_sub : k * (l - 1) + k = k * l := by
                rw [← Nat.mul_add_one, show l - 1 + 1 = l by omega]
              split_ifs at hL₀_sum <;> omega
            · split_ifs at hL₀_sum <;> omega
            · split_ifs at hL₀_sum <;> omega
            · split_ifs at hL₀_sum <;> omega
          rw [show (3 * k + 2) * (2 * l + 1) = 6 * (k * l) + 3 * k + 4 * l + 2 by ring]; omega

/-- **Proposition 5.13**: For `4 ≤ n`,
`(pathGraph n).distKDim 1 = (2 * n + 2) / 5`. -/
theorem adim_p {n : ℕ} (hn : 4 ≤ n) : (pathGraph n).distKDim 1 = (2 * n + 2) / 5 := by
  rw [kdim_path (by omega) le_rfl]; split_ifs with h1 h2 h3 <;> omega

/-- **Corollary 5.16**: If `G` is a connected finite graph of order
`n ≥ 2` and diameter `d ≥ 1`, then `G.distKDim k ≤ n - (d + 1 - ⌊(2(d+1) + 4k - 1)/(3k+2)⌋)`. -/
theorem upper_diam2 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) (hd : 1 ≤ G.diam)
    {k : ℕ} (hk : 1 ≤ k) :
    G.distKDim k ≤
      Fintype.card V - (G.diam + 1 - (2 * (G.diam + 1) + 4 * k - 1) / (3 * k + 2)) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u, v, huv_diam⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp_len⟩ := hconn.exists_walk_length_eq_dist u v
  rw [huv_diam] at hp_len
  let f : Fin (G.diam + 1) → V := fun i ↦ p.getVert i.val
  have hdist_f : ∀ i j : Fin (G.diam + 1),
      G.dist (f i) (f j) = (pathGraph (G.diam + 1)).dist i j := by
    suffices hle : ∀ i j : Fin (G.diam + 1), i.val ≤ j.val → G.dist (f i) (f j) = j.val - i.val by
      intro i j; rw [pathGraph_dist_eq]
      rcases le_total i.val j.val with hij | hji
      · rw [hle i j hij]; omega
      · rw [G.dist_comm, hle j i hji]; omega
    intro i j hij
    have hget : (p.drop i.val).getVert (j.val - i.val) = f j := by
      rw [Walk.drop_getVert, show i.val + (j.val - i.val) = j.val by omega]
    let w12 : G.Walk (f i) (f j) := ((p.drop i.val).take (j.val - i.val)).copy rfl hget
    have hw12_len : w12.length = j.val - i.val := by
      dsimp [w12]; simp [Walk.take_length, Walk.drop_length, hp_len]; omega
    have h1 : G.dist (f i) (f j) ≤ j.val - i.val := (dist_le w12).trans_eq hw12_len
    have h2 : G.dist u (f i) ≤ i.val := by
      have hlen : (p.take i.val).length = i.val := by rw [Walk.take_length, hp_len]; omega
      exact (dist_le (p.take i.val)).trans_eq hlen
    have h3 : G.dist (f j) v ≤ G.diam - j.val := by
      have hlen : (p.drop j.val).length = G.diam - j.val := by rw [Walk.drop_length, hp_len]
      exact (dist_le (p.drop j.val)).trans_eq hlen
    have htri : G.dist u v ≤ G.dist u (f i) + G.dist (f i) (f j) + G.dist (f j) v := by
      obtain ⟨q1, hq1⟩ := (hconn u (f i)).exists_walk_length_eq_dist
      obtain ⟨q2, hq2⟩ := (hconn (f i) (f j)).exists_walk_length_eq_dist
      obtain ⟨q3, hq3⟩ := (hconn (f j) v).exists_walk_length_eq_dist
      have hlen : ((q1.append q2).append q3).length =
          G.dist u (f i) + G.dist (f i) (f j) + G.dist (f j) v := by
        simp [hq1, hq2, hq3]
      exact (dist_le ((q1.append q2).append q3)).trans_eq hlen
    omega
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have h0 : G.dist (f i) (f j) = 0 := by rw [hij, G.dist_self]
    rw [hdist_f, pathGraph_dist_eq] at h0; exact Fin.ext (by omega)
  have hd_le_card : G.diam + 1 ≤ Fintype.card V := by
    simpa using Fintype.card_le_of_injective f hf_inj
  obtain ⟨S₀, hS₀_card, hS₀_res⟩ := (pathGraph (G.diam + 1)).exists_finset_card_eq_distKDim k
  have hS₀_le_d : S₀.card ≤ G.diam + 1 :=
    hS₀_card ▸ (Finset.card_le_univ S₀).trans_eq (Fintype.card_fin _)
  have hS₀_le_bound : S₀.card ≤ (2 * (G.diam + 1) + 4 * k - 1) / (3 * k + 2) := by
    rw [hS₀_card, kdim_path (by omega) hk]
    split_ifs with h1 h2 h3
    · rw [Nat.le_div_iff_mul_le (by omega)]; omega
    · rw [Nat.le_div_iff_mul_le (by omega)]; omega
    · exact le_rfl
    · exact Nat.div_le_div_right (by omega)
  let X : Finset V := Finset.univ.image f
  let S : Finset V := (Finset.univ \ X) ∪ S₀.image f
  have hres_G : G.IsDistKResolvingSet k (S : Set V) := by
    rw [hconn.isDistKResolvingSet_iff_dist]
    intro x y hxy
    by_cases hxS : x ∈ S
    · exact ⟨x, Finset.mem_coe.mpr hxS,
        by rw [G.dist_self]; have := hconn.pos_dist_of_ne hxy; omega⟩
    by_cases hyS : y ∈ S
    · exact ⟨y, Finset.mem_coe.mpr hyS,
        by rw [G.dist_self]; have := hconn.pos_dist_of_ne hxy.symm; omega⟩
    have hxX : x ∈ X := by
      by_contra hxX
      exact hxS (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxX⟩))
    have hyX : y ∈ X := by
      by_contra hyX
      exact hyS (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyX⟩))
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxX
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyX
    have hij : i ≠ j := fun h ↦ hxy (congrArg f h)
    obtain ⟨m, hmS₀, hd⟩ := (pathGraph_isDistKResolvingSet_iff (by omega) S₀).mp hS₀_res hij
    refine ⟨f m, Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmS₀)), ?_⟩
    rwa [hdist_f m i, hdist_f m j]
  have hScard : S.card = Fintype.card V - (G.diam + 1 - S₀.card) := by
    have hdisj : Disjoint (Finset.univ \ X) (S₀.image f) :=
      Finset.disjoint_left.mpr fun z hz1 hz2 ↦
        (Finset.mem_sdiff.mp hz1).2 (Finset.image_subset_image (Finset.subset_univ S₀) hz2)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset (Finset.subset_univ X),
      Finset.card_univ, Finset.card_image_of_injective _ hf_inj,
      Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    omega
  exact (distKDim_le_of_isDistKResolvingSet hres_G).trans (by omega)

end PathsAndJoins

end Papers.arxiv_2106_08303
