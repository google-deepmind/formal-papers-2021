module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debarun Ghosh, Ervin Győri, Addisu Paulos,
   Chuanqi Xiao, "Planar Tur\'an Number of Double Stars", arXiv:2110.10515,
   https://arxiv.org/abs/2110.10515. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_10515.Defs

import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower-Bound Construction for $S_{3,3}$ (`arXiv:2110.10515`, Section 6)

Formalizes the extremal construction $G_n$ from Section 6 of
Ghosh–Győri–Paulos–Xiao (`arXiv:2110.10515v3`) under standard Lean axioms on canonical
`SimpleGraph`, `SimpleGraph.doubleStar`, `SimpleGraph.IsTopologicallyPlanar`, and
`SimpleGraph.planarExtremalNumber` carriers.

## Main declarations

* `Papers.«arxiv-2110.10515».s33LowerGraph`: explicit `(m + 2)`-vertex graph joining two hub
  vertices to a maximal matching on `m` vertices (`G_n` for `n = m + 2`).
* `Papers.«arxiv-2110.10515».isTopologicallyPlanar_s33LowerGraph`,
  `Papers.«arxiv-2110.10515».free_doubleStar_three_three_s33LowerGraph`,
  `Papers.«arxiv-2110.10515».card_edgeFinset_s33LowerGraph`: topological planarity,
  `S_{3,3}`-freeness, and exact edge count `2 * m + m / 2 = 5 * n / 2 - 5`.
* `Papers.«arxiv-2110.10515».theorem_doublestarsmain_v_lower_even`,
  `Papers.«arxiv-2110.10515».theorem_doublestarsmain_v_lower_repaired`: lower bounds
  `5 / 2 * n - 5 ≤ planarExtremalNumber n (doubleStar 3 3)` for even `n ≥ 4` and the sharp
  floored lower bound `⌊5 / 2 * n⌋ - 5 ≤ planarExtremalNumber n (doubleStar 3 3)` for all
  `n ≥ 3`.

## Source correspondence

Corresponds to `main.tex` line 164 (`Theorem \ref{doublestarsmain}`
(v)) and lines 1014–1061 (`\section{Planar Tur\'an number of $S_{3,3}$}`, Figure `\ref{exte1}`).

## Formalization notes

See `README.md#formalization-notes` (at `n = 11`, `ex_P(11, S_{3,3}) ≤ 22 < 22.5`, so the
lower bound in `Theorem \ref{doublestarsmain}(v)` requires the floor `⌊5 / 2 * n⌋ - 5`).
-/

@[expose] public section

namespace Papers.arxiv_2110_10515

open SimpleGraph Finset

section LowerBound

private lemma s33MatchAdj_ne {m : ℕ} {a b : Fin m}
    (h : (a.1 % 2 = 0 ∧ b.1 = a.1 + 1) ∨ (b.1 % 2 = 0 ∧ a.1 = b.1 + 1)) : a ≠ b := by
  rintro rfl
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

/-- Extremal lower-bound construction `G_n` (`n = m + 2`) for forbidding `doubleStar 3 3`: two
non-adjacent hub vertices `Sum.inl 0`, `Sum.inl 1` joined to all `m` vertices `Sum.inr j`,
together with a maximal matching `(2k, 2k + 1)` on `Fin m`. -/
def s33LowerGraph (m : ℕ) : SimpleGraph (Fin 2 ⊕ Fin m) where
  Adj u v := match u, v with
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr a, .inr b => (a.1 % 2 = 0 ∧ b.1 = a.1 + 1) ∨ (b.1 % 2 = 0 ∧ a.1 = b.1 + 1)
    | .inl _, .inl _ => False
  symm := ⟨fun {u v} h ↦ by
    rcases u with i | a <;> rcases v with j | b
    · exact h
    · trivial
    · trivial
    · exact h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases u with i | a
    · exact h
    · exact s33MatchAdj_ne h rfl⟩

/-- No edge joins the two hubs of `s33LowerGraph m`. -/
@[simp] theorem s33LowerGraph_adj_inl_inl (m : ℕ) (i j : Fin 2) :
    (s33LowerGraph m).Adj (.inl i) (.inl j) ↔ False := Iff.rfl

/-- Every hub vertex is adjacent to every matching vertex in `s33LowerGraph m`. -/
@[simp] theorem s33LowerGraph_adj_inl_inr (m : ℕ) (i : Fin 2) (b : Fin m) :
    (s33LowerGraph m).Adj (.inl i) (.inr b) ↔ True := Iff.rfl

/-- Every matching vertex is adjacent to every hub vertex in `s33LowerGraph m`. -/
@[simp] theorem s33LowerGraph_adj_inr_inl (m : ℕ) (a : Fin m) (j : Fin 2) :
    (s33LowerGraph m).Adj (.inr a) (.inl j) ↔ True := Iff.rfl

/-- Adjacency between matching vertices in `s33LowerGraph m`. -/
@[simp] theorem s33LowerGraph_adj_inr_inr (m : ℕ) (a b : Fin m) :
    (s33LowerGraph m).Adj (.inr a) (.inr b) ↔
      (a.1 % 2 = 0 ∧ b.1 = a.1 + 1) ∨ (b.1 % 2 = 0 ∧ a.1 = b.1 + 1) := Iff.rfl

/-- Decidable adjacency for `s33LowerGraph m`. -/
instance instDecidableRelS33LowerGraphAdj (m : ℕ) :
    DecidableRel (s33LowerGraph m).Adj := fun u v ↦ by
  rcases u with i | a <;> rcases v with j | b
  · exact decidable_of_iff False (s33LowerGraph_adj_inl_inl m i j).symm
  · exact decidable_of_iff True (s33LowerGraph_adj_inl_inr m i b).symm
  · exact decidable_of_iff True (s33LowerGraph_adj_inr_inl m a j).symm
  · exact decidable_of_iff
      ((a.1 % 2 = 0 ∧ b.1 = a.1 + 1) ∨ (b.1 % 2 = 0 ∧ a.1 = b.1 + 1))
      (s33LowerGraph_adj_inr_inr m a b).symm

private noncomputable def s33PlanarVertex (m : ℕ) : Fin 2 ⊕ Fin m → ℂ
  | .inl 0 => (-4 : ℂ)
  | .inl 1 => (4 : ℂ)
  | .inr j => (((j.1 : ℝ) + 1 : ℝ) : ℂ) * Complex.I

private lemma s33PlanarVertex_re_im {m : ℕ} (v : Fin 2 ⊕ Fin m) :
    ((s33PlanarVertex m v).re = match v with
      | .inl 0 => (-4 : ℝ)
      | .inl 1 => (4 : ℝ)
      | .inr _ => 0) ∧
    ((s33PlanarVertex m v).im = match v with
      | .inl _ => 0
      | .inr j => (j.1 : ℝ) + 1) := by
  rcases v with i | j
  · fin_cases i <;> simp [s33PlanarVertex]
  · simp [s33PlanarVertex]

private lemma injective_s33PlanarVertex (m : ℕ) : Function.Injective (s33PlanarVertex m) := by
  intro u v h
  have hre := (s33PlanarVertex_re_im u).1.symm.trans
    ((congrArg Complex.re h).trans (s33PlanarVertex_re_im v).1)
  have him := (s33PlanarVertex_re_im u).2.symm.trans
    ((congrArg Complex.im h).trans (s33PlanarVertex_re_im v).2)
  rcases u with i | a <;> rcases v with j | b
  · fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; linarith)
  · fin_cases i <;> (exfalso; linarith)
  · fin_cases j <;> (exfalso; linarith)
  · have ha : a.1 = b.1 := by exact_mod_cast (by linarith : (a.1 : ℝ) = (b.1 : ℝ))
    exact congrArg Sum.inr (Fin.ext ha)

private lemma s33_seg_re_im {m : ℕ} {u v : Fin 2 ⊕ Fin m} {t : unitInterval}
    {z : ℂ} (hz : _root_.Path.segment (s33PlanarVertex m u) (s33PlanarVertex m v) t = z) :
    z.re = (1 - (t : ℝ)) * (s33PlanarVertex m u).re + (t : ℝ) * (s33PlanarVertex m v).re ∧
    z.im = (1 - (t : ℝ)) * (s33PlanarVertex m u).im + (t : ℝ) * (s33PlanarVertex m v).im := by
  subst hz
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im]
  constructor <;> ring

private lemma s33_match_im_interval {m : ℕ} {a b : Fin m}
    (hab : (a.1 % 2 = 0 ∧ b.1 = a.1 + 1) ∨ (b.1 % 2 = 0 ∧ a.1 = b.1 + 1))
    {t : unitInterval} (ht0 : (0 : ℝ) < (t : ℝ)) (ht1 : (t : ℝ) < 1) {z : ℂ}
    (hz : _root_.Path.segment (s33PlanarVertex m (.inr a)) (s33PlanarVertex m (.inr b)) t = z) :
    z.re = 0 ∧ ((min a.1 b.1 : ℕ) : ℝ) + 1 < z.im ∧ z.im < ((min a.1 b.1 : ℕ) : ℝ) + 2 ∧
      (min a.1 b.1) % 2 = 0 ∧ max a.1 b.1 = min a.1 b.1 + 1 := by
  obtain ⟨hre, him⟩ := s33_seg_re_im hz
  rw [(s33PlanarVertex_re_im (.inr a)).1, (s33PlanarVertex_re_im (.inr b)).1] at hre
  rw [(s33PlanarVertex_re_im (.inr a)).2, (s33PlanarVertex_re_im (.inr b)).2] at him
  have hre0 : z.re = 0 := by linarith
  rcases hab with ⟨ha2, hba⟩ | ⟨hb2, hab⟩
  · have hmin : min a.1 b.1 = a.1 := by omega
    have hmax : max a.1 b.1 = a.1 + 1 := by omega
    have hb_cast : (b.1 : ℝ) = (a.1 : ℝ) + 1 := by exact_mod_cast hba
    refine ⟨hre0, ?_, ?_, ?_, ?_⟩
    · rw [hmin]; nlinarith
    · rw [hmin]; nlinarith
    · rw [hmin]; exact ha2
    · rw [hmin, hmax]
  · have hmin : min a.1 b.1 = b.1 := by omega
    have hmax : max a.1 b.1 = b.1 + 1 := by omega
    have ha_cast : (a.1 : ℝ) = (b.1 : ℝ) + 1 := by exact_mod_cast hab
    refine ⟨hre0, ?_, ?_, ?_, ?_⟩
    · rw [hmin]; nlinarith
    · rw [hmin]; nlinarith
    · rw [hmin]; exact hb2
    · rw [hmin, hmax]

private lemma s33_match_sym2_eq_of_min_eq {m : ℕ} {a b a' b' : Fin m}
    (h1 : min a.1 b.1 = min a'.1 b'.1) (h2 : max a.1 b.1 = min a.1 b.1 + 1)
    (h3 : max a'.1 b'.1 = min a'.1 b'.1 + 1) :
    s((Sum.inr a : Fin 2 ⊕ Fin m), Sum.inr b) = s(Sum.inr a', Sum.inr b') := by
  have hcase : (a.1 = a'.1 ∧ b.1 = b'.1) ∨ (a.1 = b'.1 ∧ b.1 = a'.1) := by omega
  rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [Fin.ext ha, Fin.ext hb]
  · rw [Fin.ext ha, Fin.ext hb, Sym2.eq_swap]

private lemma s33_hub_seg_coords {m : ℕ} {u v : Fin 2 ⊕ Fin m} (huv : (s33LowerGraph m).Adj u v)
    {t : unitInterval} (ht0 : (0 : ℝ) < (t : ℝ)) (ht1 : (t : ℝ) < 1) {z : ℂ}
    (hz : _root_.Path.segment (s33PlanarVertex m u) (s33PlanarVertex m v) t = z) :
    (∃ j : Fin m, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ z.re = -4 * r ∧ z.im = (1 - r) * ((j.1 : ℝ) + 1) ∧
      s(u, v) = s(.inl 0, .inr j)) ∨
    (∃ j : Fin m, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ z.re = 4 * r ∧ z.im = (1 - r) * ((j.1 : ℝ) + 1) ∧
      s(u, v) = s(.inl 1, .inr j)) ∨
    (∃ a b : Fin m, ((a.1 % 2 = 0 ∧ b.1 = a.1 + 1) ∨ (b.1 % 2 = 0 ∧ a.1 = b.1 + 1)) ∧ z.re = 0 ∧
      ((min a.1 b.1 : ℕ) : ℝ) + 1 < z.im ∧ z.im < ((min a.1 b.1 : ℕ) : ℝ) + 2 ∧
      max a.1 b.1 = min a.1 b.1 + 1 ∧ s(u, v) = s(.inr a, .inr b)) := by
  obtain ⟨hre, him⟩ := s33_seg_re_im hz
  rw [(s33PlanarVertex_re_im u).1, (s33PlanarVertex_re_im v).1] at hre
  rw [(s33PlanarVertex_re_im u).2, (s33PlanarVertex_re_im v).2] at him
  rcases u with i | a <;> rcases v with j | b
  · exact False.elim ((s33LowerGraph_adj_inl_inl m i j).mp huv)
  · fin_cases i
    · left; refine ⟨b, 1 - (t : ℝ), by linarith, by linarith, ?_, ?_, rfl⟩ <;> linarith
    · right; left; refine ⟨b, 1 - (t : ℝ), by linarith, by linarith, ?_, ?_, rfl⟩ <;> linarith
  · fin_cases j
    · left; refine ⟨a, (t : ℝ), ht0, ht1, ?_, ?_, Sym2.eq_swap⟩ <;> linarith
    · right; left; refine ⟨a, (t : ℝ), ht0, ht1, ?_, ?_, Sym2.eq_swap⟩ <;> linarith
  · right; right
    have huv' := (s33LowerGraph_adj_inr_inr m a b).mp huv
    obtain ⟨hre0, hlt1, hlt2, _, hmax⟩ := s33_match_im_interval huv' ht0 ht1 hz
    exact ⟨a, b, huv', hre0, hlt1, hlt2, hmax, rfl⟩

/-- The lower-bound graph `s33LowerGraph m` is topologically planar for every `m`. -/
theorem isTopologicallyPlanar_s33LowerGraph (m : ℕ) :
    (s33LowerGraph m).IsTopologicallyPlanar := by
  refine isTopologicallyPlanar_iff.mpr ⟨s33PlanarVertex m,
    fun u v _ ↦ _root_.Path.segment (s33PlanarVertex m u) (s33PlanarVertex m v),
    isPlanarDrawing_iff.mpr ⟨injective_s33PlanarVertex m,
      fun _ _ h ↦ _root_.Path.segment_injective_of_ne
        ((injective_s33PlanarVertex m).ne h.ne), ?_, ?_, ?_⟩⟩
  · intro u v _; rw [← _root_.Path.segment_symm, _root_.Path.symm_range]
  · intro u v huv w ⟨t, ht, htw⟩
    rcases s33_hub_seg_coords huv ht.1 ht.2 htw with
      ⟨_, r, hr0, hr1, hre, _⟩ | ⟨_, r, hr0, hr1, hre, _⟩ | ⟨a, b, _, hre, h1, h2, hmax, _⟩
    · rcases w with k | c
      · rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
        · linarith [(s33PlanarVertex_re_im (m := m) (.inl 0)).1]
        · linarith [(s33PlanarVertex_re_im (m := m) (.inl 1)).1]
      · linarith [(s33PlanarVertex_re_im (m := m) (.inr c)).1]
    · rcases w with k | c
      · rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
        · linarith [(s33PlanarVertex_re_im (m := m) (.inl 0)).1]
        · linarith [(s33PlanarVertex_re_im (m := m) (.inl 1)).1]
      · linarith [(s33PlanarVertex_re_im (m := m) (.inr c)).1]
    · rcases w with k | c
      · rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
        · linarith [(s33PlanarVertex_re_im (m := m) (.inl 0)).1]
        · linarith [(s33PlanarVertex_re_im (m := m) (.inl 1)).1]
      · have him := (s33PlanarVertex_re_im (m := m) (.inr c)).2
        have hlt1 : ((min a.1 b.1 : ℕ) : ℝ) < (c.1 : ℝ) := by linarith
        have hlt2 : (c.1 : ℝ) < ((min a.1 b.1 : ℕ) : ℝ) + 1 := by linarith
        have hlt1' : min a.1 b.1 < c.1 := by exact_mod_cast hlt1
        have hlt2' : c.1 < min a.1 b.1 + 1 := by exact_mod_cast hlt2
        omega
  · intro u v u' v' huv huv' hne
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨s, hs, hzs⟩ ⟨t, ht, hzt⟩
    rcases s33_hub_seg_coords huv hs.1 hs.2 hzs with
      ⟨j₁, r₁, hr₁0, hr₁1, hre₁, him₁, he₁⟩ |
      ⟨j₁, r₁, hr₁0, hr₁1, hre₁, him₁, he₁⟩ |
      ⟨a₁, b₁, _, hre₁, hlt₁1, hlt₁2, hmax₁, he₁⟩ <;>
    rcases s33_hub_seg_coords huv' ht.1 ht.2 hzt with
      ⟨j₂, r₂, hr₂0, hr₂1, hre₂, him₂, he₂⟩ |
      ⟨j₂, r₂, hr₂0, hr₂1, hre₂, him₂, he₂⟩ |
      ⟨a₂, b₂, _, hre₂, hlt₂1, hlt₂2, hmax₂, he₂⟩
    · have hr : r₁ = r₂ := by linarith
      subst hr
      have hdiff : (1 - r₁) * ((j₁.1 : ℝ) - (j₂.1 : ℝ)) = 0 := by linarith
      rcases mul_eq_zero.mp hdiff with h1 | hj
      · linarith
      · have hj' : j₁ = j₂ := Fin.ext (by exact_mod_cast (by linarith : (j₁.1 : ℝ) = (j₂.1 : ℝ)))
        exact hne (by rw [he₁, he₂, hj'])
    · linarith
    · linarith
    · linarith
    · have hr : r₁ = r₂ := by linarith
      subst hr
      have hdiff : (1 - r₁) * ((j₁.1 : ℝ) - (j₂.1 : ℝ)) = 0 := by linarith
      rcases mul_eq_zero.mp hdiff with h1 | hj
      · linarith
      · have hj' : j₁ = j₂ := Fin.ext (by exact_mod_cast (by linarith : (j₁.1 : ℝ) = (j₂.1 : ℝ)))
        exact hne (by rw [he₁, he₂, hj'])
    · linarith
    · linarith
    · linarith
    · have h1 : ((min a₁.1 b₁.1 : ℕ) : ℝ) < ((min a₂.1 b₂.1 : ℕ) : ℝ) + 1 := by linarith
      have h2 : ((min a₂.1 b₂.1 : ℕ) : ℝ) < ((min a₁.1 b₁.1 : ℕ) : ℝ) + 1 := by linarith
      have h1' : min a₁.1 b₁.1 < min a₂.1 b₂.1 + 1 := by exact_mod_cast h1
      have h2' : min a₂.1 b₂.1 < min a₁.1 b₁.1 + 1 := by exact_mod_cast h2
      have hmin : min a₁.1 b₁.1 = min a₂.1 b₂.1 := by omega
      exact hne (by rw [he₁, he₂]; exact s33_match_sym2_eq_of_min_eq hmin hmax₁ hmax₂)

private lemma degree_s33LowerGraph_inr_le_three (m : ℕ) (a : Fin m) :
    (s33LowerGraph m).degree (.inr a) ≤ 3 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let S : Finset (Fin 2 ⊕ Fin m) :=
    if h : a.1 % 2 = 0 then
      if ha : a.1 + 1 < m then {.inl 0, .inl 1, .inr ⟨a.1 + 1, ha⟩}
      else {.inl 0, .inl 1}
    else
      {.inl 0, .inl 1, .inr ⟨a.1 - 1, by omega⟩}
  have hsub : (s33LowerGraph m).neighborFinset (.inr a) ⊆ S := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    rcases w with i | b
    · fin_cases i <;> dsimp [S] <;> split_ifs <;> simp
    · rcases (s33LowerGraph_adj_inr_inr m a b).mp hw with ⟨ha2, hba⟩ | ⟨hb2, hab⟩
      · have ha1 : a.1 + 1 < m := by omega
        have hb_eq : b = ⟨a.1 + 1, ha1⟩ := Fin.ext hba
        simp only [S, ha2, ↓reduceDIte, ha1, hb_eq, Finset.mem_insert,
          Finset.mem_singleton, or_true]
      · have ha_ne : a.1 % 2 ≠ 0 := by omega
        have hb_eq : b = ⟨a.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        simp only [S, ha_ne, ↓reduceDIte, hb_eq, Finset.mem_insert,
          Finset.mem_singleton, or_true]
  have hS : S.card ≤ 3 := by
    dsimp [S]
    split_ifs
    · exact Finset.card_le_three
    · exact Finset.card_le_two.trans (by omega)
    · exact Finset.card_le_three
  exact (Finset.card_le_card hsub).trans hS

/-- The lower-bound graph `s33LowerGraph m` is `(doubleStar 3 3)`-free for every `m`. -/
theorem free_doubleStar_three_three_s33LowerGraph (m : ℕ) :
    (doubleStar 3 3).Free (s33LowerGraph m) := by
  classical
  intro hcopy
  obtain ⟨u, v, huv, hdu, hdv, -⟩ :=
    doubleStar_isContained_iff_exists_adj_degree_card_union.mp hcopy
  rcases u with i | a <;> rcases v with j | b
  · exact False.elim ((s33LowerGraph_adj_inl_inl m i j).mp huv)
  · have hle := degree_s33LowerGraph_inr_le_three m b
    omega
  · have hle := degree_s33LowerGraph_inr_le_three m a
    omega
  · have hle := degree_s33LowerGraph_inr_le_three m a
    omega

private lemma degree_s33LowerGraph_inl (m : ℕ) (i : Fin 2) :
    (s33LowerGraph m).degree (.inl i) = m := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (s33LowerGraph m).neighborFinset (.inl i) = Finset.univ.image Sum.inr := by
    ext (j | b) <;> simp
  rw [hset, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin]

private lemma degree_s33LowerGraph_inr (m : ℕ) (a : Fin m) :
    (s33LowerGraph m).degree (.inr a) =
      2 + if a.1 % 2 = 0 then (if a.1 + 1 < m then 1 else 0) else 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let M : Finset (Fin m) := Finset.univ.filter fun b : Fin m ↦
    (a.1 % 2 = 0 ∧ b.1 = a.1 + 1) ∨ (b.1 % 2 = 0 ∧ a.1 = b.1 + 1)
  have hsplit : (s33LowerGraph m).neighborFinset (.inr a) =
      ({.inl 0, .inl 1} : Finset (Fin 2 ⊕ Fin m)) ∪ (M.image Sum.inr) := by
    ext (j | b)
    · rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
        simp [M, s33LowerGraph_adj_inr_inl]
    · simp [M, s33LowerGraph_adj_inr_inr]
  have hdisj : Disjoint ({.inl 0, .inl 1} : Finset (Fin 2 ⊕ Fin m)) (M.image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rcases Finset.mem_image.mp hw2 with ⟨b, _, rfl⟩
    simp at hw1
  rw [hsplit, Finset.card_union_of_disjoint hdisj,
    Finset.card_pair (by simp : (Sum.inl 0 : Fin 2 ⊕ Fin m) ≠ Sum.inl 1),
    Finset.card_image_of_injective _ Sum.inr_injective]
  congr 1
  by_cases ha : a.1 % 2 = 0
  · simp only [ha, ↓reduceIte]
    by_cases ha1 : a.1 + 1 < m
    · simp only [ha1, ↓reduceIte]
      have hset : M = {⟨a.1 + 1, ha1⟩} := by
        ext b
        simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]
        constructor
        · rintro (⟨_, h⟩ | ⟨hb2, hab⟩)
          · exact h
          · omega
        · intro h
          left; exact ⟨ha, h⟩
      rw [hset, Finset.card_singleton]
    · simp only [ha1, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro b hb
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      rcases hb with ⟨_, h⟩ | ⟨hb2, hab⟩
      · exact ha1 (h ▸ b.isLt)
      · omega
  · simp only [ha, ↓reduceIte]
    have hset : M = {⟨a.1 - 1, by omega⟩} := by
      ext b
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]
      constructor
      · rintro (⟨ha2, _⟩ | ⟨_, hab⟩)
        · exact absurd ha2 ha
        · omega
      · intro h
        right; refine ⟨by omega, by omega⟩
    rw [hset, Finset.card_singleton]

private lemma sum_s33LowerGraph_match (m : ℕ) :
    (∑ a : Fin m, if a.1 % 2 = 0 then (if a.1 + 1 < m then 1 else 0) else 1) = 2 * (m / 2) := by
  have hbij : (∑ a : Fin m, if a.1 % 2 = 0 then (if a.1 + 1 < m then 1 else 0) else 1) =
      ((Finset.univ.filter (fun a : Fin m ↦ a.1 % 2 = 0 ∧ a.1 + 1 < m)).card +
        (Finset.univ.filter (fun a : Fin m ↦ a.1 % 2 = 1)).card) := by
    have h1 : ∀ a : Fin m,
        (if a.1 % 2 = 0 then (if a.1 + 1 < m then (1 : ℕ) else 0) else 1) =
          (if a.1 % 2 = 0 ∧ a.1 + 1 < m then 1 else 0) + (if a.1 % 2 = 1 then 1 else 0) := by
      intro a
      by_cases h0 : a.1 % 2 = 0
      · have h1 : a.1 % 2 ≠ 1 := by omega
        by_cases hlt : a.1 + 1 < m <;> simp [h0, hlt]
      · have h1 : a.1 % 2 = 1 := by omega
        simp [h1]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
  rw [hbij]
  have heven : (Finset.univ.filter (fun a : Fin m ↦ a.1 % 2 = 0 ∧ a.1 + 1 < m)).card = m / 2 := by
    refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (m / 2))))
      (fun a ha ↦ ⟨a.1 / 2, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha; omega⟩)
      ?_ ?_ ?_).trans (Finset.card_fin (m / 2))
    · intro _ _; exact Finset.mem_univ _
    · intro a₁ ha₁ a₂ ha₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
      have h1 : a₁.1 / 2 = a₂.1 / 2 := congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro k _
      refine ⟨⟨2 * k.1, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · exact Fin.ext (by dsimp; omega)
  have hodd : (Finset.univ.filter (fun a : Fin m ↦ a.1 % 2 = 1)).card = m / 2 := by
    refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (m / 2))))
      (fun a ha ↦ ⟨a.1 / 2, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha; omega⟩)
      ?_ ?_ ?_).trans (Finset.card_fin (m / 2))
    · intro _ _; exact Finset.mem_univ _
    · intro a₁ ha₁ a₂ ha₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
      have h1 : a₁.1 / 2 = a₂.1 / 2 := congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro k _
      refine ⟨⟨2 * k.1 + 1, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · exact Fin.ext (by dsimp; omega)
  rw [heven, hodd, two_mul]

/-- Exact edge count of `s33LowerGraph m`: `2 * m + m / 2`. -/
theorem card_edgeFinset_s33LowerGraph (m : ℕ) :
    (s33LowerGraph m).edgeFinset.card = 2 * m + m / 2 := by
  have hsum := (s33LowerGraph m).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hsum
  simp_rw [degree_s33LowerGraph_inl, degree_s33LowerGraph_inr, Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    sum_s33LowerGraph_match] at hsum
  omega

/-- Lower bound for even `n ≥ 4`: `5 / 2 * n - 5 ≤ planarExtremalNumber n (doubleStar 3 3)`. -/
theorem theorem_doublestarsmain_v_lower_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    5 / 2 * (n : ℝ) - 5 ≤ (planarExtremalNumber n (doubleStar 3 3) : ℝ) := by
  refine real_le_planarExtremalNumber_of_exists (G := s33LowerGraph (n - 2)) ?_
    (isTopologicallyPlanar_s33LowerGraph (n - 2))
    (free_doubleStar_three_three_s33LowerGraph (n - 2)) ?_
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  · rw [card_edgeFinset_s33LowerGraph (n - 2)]
    rcases heven with ⟨k, rfl⟩
    have hdiv : (k + k - 2) / 2 = k - 1 := by omega
    rw [hdiv]
    have hk1 : 1 ≤ k := by omega
    have hn2 : 2 ≤ k + k := by omega
    push_cast
    rw [Nat.cast_sub hn2, Nat.cast_sub hk1]
    push_cast
    linarith

/-- Sharp repaired lower bound for `doubleStar 3 3` for all `n ≥ 3`:
`⌊5 / 2 * n⌋ - 5 ≤ planarExtremalNumber n (doubleStar 3 3)`. -/
theorem theorem_doublestarsmain_v_lower_repaired {n : ℕ} (hn : 3 ≤ n) :
    ((5 * n / 2 : ℕ) : ℝ) - 5 ≤ (planarExtremalNumber n (doubleStar 3 3) : ℝ) := by
  refine real_le_planarExtremalNumber_of_exists (G := s33LowerGraph (n - 2)) ?_
    (isTopologicallyPlanar_s33LowerGraph (n - 2))
    (free_doubleStar_three_three_s33LowerGraph (n - 2)) ?_
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  · rw [card_edgeFinset_s33LowerGraph (n - 2)]
    have hcast : ((5 * n / 2 : ℕ) : ℝ) ≤
        ((2 * (n - 2) + (n - 2) / 2 + 5 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 5 * n / 2 ≤ 2 * (n - 2) + (n - 2) / 2 + 5)
    push_cast at hcast ⊢
    linarith

end LowerBound

end Papers.arxiv_2110_10515
