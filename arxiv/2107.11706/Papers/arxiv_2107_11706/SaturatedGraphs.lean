module
/- Source paper attribution (adapted work):
   Adapted from Noam Benson-Tilsen, Samuel Brock, Brandon Faunce, Monish Kumar, Noah Dokko Stein,
   and Joshua Zelinsky, "Total Difference Chromatic Numbers of Regular Infinite Graphs" ("Total
   Difference Labeling of Regular Infinite Graphs"), arXiv:2107.11706v3 (arXiv:2107.11706),
   https://arxiv.org/abs/2107.11706 (DOI: 10.2140/involve.2023.16.765).
   Copyright © 2021 the authors. Licensed under Creative Commons Attribution 4.0 International
   (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ and
   https://creativecommons.org/licenses/by/4.0/legalcode (provided without warranties; see
   Section 5 Disclaimer of Warranties). This Lean 4 file is an AI-generated formalization adapted
   from the source paper with modifications; no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Combinatorics.DistanceSpectrum.Barbell
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Papers.arxiv_2107_11706.ElementaryFamilies
public import Papers.arxiv_2107_11706.StarElimination

import Mathlib.Data.Fin.Tuple.Basic

/-!
# Saturated and Supersaturable Total Difference Labelings

This module formalizes Section 5 ("Saturated graphs") of Benson-Tilsen, Brock, Faunce, Kumar,
Stein, and Zelinsky, *Total Difference Chromatic Numbers of Regular Infinite Graphs*
(`arXiv:2107.11706v3`), under standard Lean axioms (with order-at-most-`6` saturability
separated into `Papers.arxiv_2107_11706.OrderSixSaturable`).

A finite graph $G$ on $n$ vertices is **saturable** if $\chi_{td}(G) = n$ and $G$ admits an
$n$-total difference vertex labeling whose range is $\{1, \dots, n\}$ (equivalently, an injective
$n$-total difference vertex labeling), and **supersaturable** if every $n$-total difference vertex
labeling of $G$ is saturated.

## Main declarations

- **Saturated and supersaturable graphs**: `IsSaturatedLabeling`,
  `isSaturatedLabeling_iff_injective`, `IsSaturable`, `IsSaturatedLabeling.comp_iso`,
  `isSaturable_iff_of_iso`, `IsSupersaturable`, `IsSupersaturable.isSaturable`,
  `isSupersaturable_iff_of_iso`, `IsSaturable.isSupersaturable_of_ediam_le_two`.
- **Examples and counterexamples**: `isSaturatedLabeling_pathGraph_four`,
  `isSaturable_pathGraph_four`, `isTotalDiffVertexLabeling_pathGraph_four_nonsat`,
  `not_isSaturatedLabeling_pathGraph_four_nonsat`, `not_isSupersaturable_pathGraph_four`,
  `connected_pathGraph_four`, `ediam_pathGraph_four`,
  `pathGraph_four_saturable_not_isSupersaturable`, `ediam_cycleGraph_five`,
  `isSaturable_cycleGraph_five`, `isSupersaturable_cycleGraph_five`,
  `ediam_kneserGraph_fin_five_two`, `totalDiffChromaticNumber_kneserGraph_fin_five_two`,
  `isSaturable_kneserGraph_fin_five_two`, `isSupersaturable_kneserGraph_fin_five_two`,
  `triforceGraph`, `connected_triforceGraph`, `ediam_triforceGraph`,
  `isTotalDiffVertexLabeling_triforceGraph_six_iff`, `totalDiffChromaticNumber_triforceGraph`,
  `isSupersaturable_triforceGraph`.
- **Order-8 counterexample**: `graphI` (defined as canonical `SimpleGraph.barbellGraph 4 0 4`),
  `connected_graphI`, `totalDiffChromaticNumber_graphI`, `not_isSaturable_graphI`,
  `totalDiffChromaticNumber_graphI_and_not_isSaturable`.

## Source correspondence

Corresponds to Section 5 ("Saturated graphs", lines 1220–1468) of `arXiv:2107.11706v3`
(`main.tex`), excluding the order-$\le 6$ computer check proved in
`Papers.arxiv_2107_11706.OrderSixSaturable`:
- Lines 1222–1258: `IsSaturatedLabeling`, `isSaturatedLabeling_iff_injective`, `IsSaturable`,
  `IsSupersaturable`, `isSaturatedLabeling_pathGraph_four`, `isSaturable_pathGraph_four`,
  `isTotalDiffVertexLabeling_pathGraph_four_nonsat`,
  `not_isSaturatedLabeling_pathGraph_four_nonsat`, `not_isSupersaturable_pathGraph_four`,
  `isSaturable_cycleGraph_five`, `isSupersaturable_cycleGraph_five`.
- Theorem 21 (lines 1259–1263): `IsSaturable.isSupersaturable_of_ediam_le_two`.
- Lines 1265–1357 (Figures 14–15, modified triforce graph): `triforceGraph`,
  `connected_triforceGraph`, `ediam_triforceGraph`,
  `isTotalDiffVertexLabeling_triforceGraph_six_iff`, `totalDiffChromaticNumber_triforceGraph`,
  `isSupersaturable_triforceGraph`.
- Line 1222 & Figure 16 (lines 1359–1390, Petersen graph): `ediam_kneserGraph_fin_five_two`,
  `totalDiffChromaticNumber_kneserGraph_fin_five_two`, `isSaturable_kneserGraph_fin_five_two`,
  `isSupersaturable_kneserGraph_fin_five_two`.
- Proposition 22 (lines 1429–1465, Figures 17–18, graph $I$ via canonical
  `SimpleGraph.barbellGraph 4 0 4`): `graphI`, `connected_graphI`,
  `totalDiffChromaticNumber_graphI`, `not_isSaturable_graphI`,
  `totalDiffChromaticNumber_graphI_and_not_isSaturable`.

## Formalization Notes

- Section 5, lines 1394–1396 claim that there exist only seven saturable graphs of order less
  than six and that all saturable graphs of order less than six have diameter at most `2` and are
  therefore supersaturable. Even on `4` vertices, `pathGraph 4` (`P_4`, already discussed in
  lines 1225–1257) is connected and saturable (`isSaturable_pathGraph_four`), has extended
  diameter `3 > 2` (`ediam_pathGraph_four`), and is not supersaturable
  (`not_isSupersaturable_pathGraph_four`, `pathGraph_four_saturable_not_isSupersaturable`). Even
  restricting to connected simple graphs of order strictly less than `6`, at least `10` pairwise
  non-isomorphic saturable graphs exist (see `exists_ten_connected_saturable_card_lt_six` in
  `Papers.arxiv_2107_11706.SmallSaturable`).
-/

public section

namespace Papers.arxiv_2107_11706

open SimpleGraph

/-! ### 1. Saturated and Supersaturable Labelings -/

section SaturatedDefs

variable {V W : Type*}

/-- A vertex labeling `f : V → ℕ` of a finite simple graph `G` is a *saturated labeling* if
`totalDiffChromaticNumber G = Fintype.card V`, `f` is a proper `(Fintype.card V)`-total
difference vertex labeling of `G`, and `Set.range f = Set.Icc 1 (Fintype.card V)`. -/
def IsSaturatedLabeling [Fintype V] (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  totalDiffChromaticNumber G = (Fintype.card V : ℕ∞) ∧
    IsTotalDiffVertexLabeling G (Fintype.card V) f ∧ Set.range f = Set.Icc 1 (Fintype.card V)

/-- Definitional expansion of `IsSaturatedLabeling`. -/
lemma isSaturatedLabeling_def [Fintype V] (G : SimpleGraph V) (f : V → ℕ) :
    IsSaturatedLabeling G f = (totalDiffChromaticNumber G = (Fintype.card V : ℕ∞) ∧
      IsTotalDiffVertexLabeling G (Fintype.card V) f ∧
      Set.range f = Set.Icc 1 (Fintype.card V)) := by rfl

@[simp, grind =]
theorem isSaturatedLabeling_iff [Fintype V] {G : SimpleGraph V} {f : V → ℕ} :
    IsSaturatedLabeling G f ↔ totalDiffChromaticNumber G = (Fintype.card V : ℕ∞) ∧
      IsTotalDiffVertexLabeling G (Fintype.card V) f ∧
      Set.range f = Set.Icc 1 (Fintype.card V) := by rfl

/-- Characterization of `IsSaturatedLabeling` via injectivity of `f`: since
`IsTotalDiffVertexLabeling G (Fintype.card V) f` maps `V` into `Finset.Icc 1 (Fintype.card V)`
(two finite sets of equal cardinality), `Set.range f = Set.Icc 1 (Fintype.card V)` holds if and
only if `f` is injective. -/
theorem isSaturatedLabeling_iff_injective [Fintype V] {G : SimpleGraph V} {f : V → ℕ} :
    IsSaturatedLabeling G f ↔ totalDiffChromaticNumber G = (Fintype.card V : ℕ∞) ∧
      IsTotalDiffVertexLabeling G (Fintype.card V) f ∧ Function.Injective f := by
  classical
  rw [isSaturatedLabeling_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hf, hrange⟩ ↦ ⟨hf, ?_⟩, fun ⟨hf, hinj⟩ ↦ ⟨hf, ?_⟩⟩
  · have himg : Finset.univ.image f = Finset.Icc 1 (Fintype.card V) := by
      rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Finset.coe_Icc, hrange]
    intro u v huv
    exact Finset.injOn_of_card_image_eq (by rw [himg, Finset.card_univ]; simp)
      (Finset.mem_univ u) (Finset.mem_univ v) huv
  · have hsub : Finset.univ.image f ⊆ Finset.Icc 1 (Fintype.card V) := fun y hy ↦ by
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_Icc.mpr ((isTotalDiffVertexLabeling_iff.mp hf).1 v)
    have himg := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]; simp)
    rw [← Finset.coe_Icc, ← himg, Finset.coe_image, Finset.coe_univ, Set.image_univ]

/-- A finite simple graph `G` is *saturable* if it admits at least one saturated labeling. -/
def IsSaturable [Fintype V] (G : SimpleGraph V) : Prop := ∃ f, IsSaturatedLabeling G f

/-- Definitional expansion of `IsSaturable`. -/
lemma isSaturable_def [Fintype V] (G : SimpleGraph V) :
    IsSaturable G = ∃ f, IsSaturatedLabeling G f := by rfl

@[simp, grind =]
theorem isSaturable_iff [Fintype V] {G : SimpleGraph V} :
    IsSaturable G ↔ ∃ f, IsSaturatedLabeling G f := by rfl

/-- Pullback of a saturated labeling along a graph isomorphism. -/
theorem IsSaturatedLabeling.comp_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (e : G ≃g G') {f : W → ℕ}
    (hf : IsSaturatedLabeling G' f) : IsSaturatedLabeling G (f ∘ e) := by
  rw [isSaturatedLabeling_iff_injective] at hf ⊢
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  exact ⟨by rw [totalDiffChromaticNumber_eq_of_iso e, hcard]; exact hf.1,
    hcard.symm ▸ hf.2.1.comp_injective_hom e.toHom e.injective, hf.2.2.comp e.injective⟩

/-- Graph isomorphisms preserve `IsSaturable`. -/
theorem isSaturable_iff_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') : IsSaturable G ↔ IsSaturable G' :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨f ∘ e.symm, hf.comp_iso e.symm⟩, fun ⟨f, hf⟩ ↦ ⟨f ∘ e, hf.comp_iso e⟩⟩

/-- A finite simple graph `G` is *supersaturable* if
`totalDiffChromaticNumber G = Fintype.card V` and every `(Fintype.card V)`-total difference vertex
labeling of `G` is saturated. -/
def IsSupersaturable [Fintype V] (G : SimpleGraph V) : Prop :=
  totalDiffChromaticNumber G = (Fintype.card V : ℕ∞) ∧
    ∀ f, IsTotalDiffVertexLabeling G (Fintype.card V) f → IsSaturatedLabeling G f

/-- Definitional expansion of `IsSupersaturable`. -/
lemma isSupersaturable_def [Fintype V] (G : SimpleGraph V) :
    IsSupersaturable G = (totalDiffChromaticNumber G = (Fintype.card V : ℕ∞) ∧
      ∀ f, IsTotalDiffVertexLabeling G (Fintype.card V) f → IsSaturatedLabeling G f) := by rfl

@[simp, grind =]
theorem isSupersaturable_iff [Fintype V] {G : SimpleGraph V} :
    IsSupersaturable G ↔ totalDiffChromaticNumber G = (Fintype.card V : ℕ∞) ∧
      ∀ f, IsTotalDiffVertexLabeling G (Fintype.card V) f → IsSaturatedLabeling G f := by rfl

/-- Every supersaturable graph is saturable. -/
theorem IsSupersaturable.isSaturable [Fintype V] {G : SimpleGraph V} (hs : IsSupersaturable G) :
    IsSaturable G := by
  obtain ⟨f, hf⟩ := hasTotalDiffLabeling_iff_vertex.mp
    (totalDiffChromaticNumber_le_coe_iff.mp (le_of_eq hs.1))
  exact ⟨f, hs.2 f hf⟩

/-- Graph isomorphisms preserve `IsSupersaturable`. -/
theorem isSupersaturable_iff_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (e : G ≃g G') : IsSupersaturable G ↔ IsSupersaturable G' := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  refine ⟨fun ⟨hchi, hall⟩ ↦ ⟨by rw [← totalDiffChromaticNumber_eq_of_iso e, ← hcard]; exact hchi,
      fun f hf ↦ ?_⟩,
    fun ⟨hchi, hall⟩ ↦ ⟨by rw [totalDiffChromaticNumber_eq_of_iso e, hcard]; exact hchi,
      fun f hf ↦ ?_⟩⟩
  · simpa [Function.comp_assoc] using
      (hall (f ∘ e) (hcard.symm ▸ hf.comp_injective_hom e.toHom e.injective)).comp_iso e.symm
  · simpa [Function.comp_assoc] using
      (hall (f ∘ e.symm) (hcard ▸ hf.comp_injective_hom e.symm.toHom e.symm.injective)).comp_iso e

/-- Every saturable graph with extended diameter at most `2` is supersaturable. -/
theorem IsSaturable.isSupersaturable_of_ediam_le_two [Fintype V] {G : SimpleGraph V}
    (hsat : IsSaturable G) (hd : G.ediam ≤ 2) : IsSupersaturable G := by
  obtain ⟨f₀, hf₀⟩ := hsat
  have hchi := (isSaturatedLabeling_iff.mp hf₀).1
  exact ⟨hchi, fun f hf ↦ isSaturatedLabeling_iff_injective.mpr
    ⟨hchi, hf, hf.injective_of_ediam_le_two hd⟩⟩

end SaturatedDefs

/-! ### 2. Helper Combinatorics for Small Finite Graphs -/

section Helpers

private def graphOfEdges {n : ℕ} (es : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ es ∨ (v, u) ∈ es)
  symm.symm := fun _ _ ⟨hne, hmem⟩ ↦ ⟨hne.symm, hmem.symm⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private instance instDecidableRelGraphOfEdges {n : ℕ} (es : List (Fin n × Fin n)) :
    DecidableRel (graphOfEdges es).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ((u, v) ∈ es ∨ (v, u) ∈ es)))

private lemma isTotalDiffVertexLabeling_fin_of_check {n k : ℕ} {G : SimpleGraph (Fin n)}
    (f : Fin n → ℕ) (h1 : ∀ v : Fin n, f v ∈ Set.Icc 1 k)
    (h2 : ∀ p : Fin n × Fin n,
      G.Adj p.1 p.2 → f p.1 ≠ f p.2 ∧ f p.1 ≠ 2 * f p.2 ∧ f p.2 ≠ 2 * f p.1)
    (h3 : ∀ v : Fin n, ∀ p : Fin n × Fin n,
      G.Adj p.1 v → G.Adj v p.2 → p.1 ≠ p.2 → Nat.dist (f p.1) (f v) ≠ Nat.dist (f v) (f p.2)) :
    IsTotalDiffVertexLabeling G k f := by
  rw [isTotalDiffVertexLabeling_iff_dist_ne]
  exact ⟨h1, fun u v huv ↦ h2 (u, v) huv, fun u v w huv hvw huw ↦ h3 v (u, w) huv hvw huw⟩

private lemma tdl_sandwich_ne {V : Type*} {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hf : IsTotalDiffVertexLabeling G k f) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : a ≠ c) : f a ≠ f c :=
  fun heq ↦ (isTotalDiffVertexLabeling_iff.mp hf).2.2.2.1
    (hasLabelSandwich_iff.mpr ⟨a, b, c, hab, hbc, hac, heq⟩)

private lemma tdl_staircase_ne {V : Type*} {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hf : IsTotalDiffVertexLabeling G k f) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : a ≠ c) : f a + f c ≠ 2 * f b :=
  fun hadd ↦ (isTotalDiffVertexLabeling_iff.mp hf).2.2.2.2
    (hasLabelStaircase_iff.mpr ⟨a, b, c, hab, hbc, hac, hadd⟩)

private lemma not_diamond_sub_tdl_five {V : Type*} {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsTotalDiffVertexLabeling G 5 f) {a b c d : V} (hbc : a ≠ b) (hcd : c ≠ d)
    (hac : G.Adj a c) (had : G.Adj a d) (hbc_adj : G.Adj b c) (hbd : G.Adj b d)
    (hcd_adj : G.Adj c d) : False := by
  have hf' := isTotalDiffVertexLabeling_iff_dist_ne.mp hf
  have ha := Set.mem_Icc.mp (hf'.1 a); have hb := Set.mem_Icc.mp (hf'.1 b)
  have hc := Set.mem_Icc.mp (hf'.1 c); have hd := Set.mem_Icc.mp (hf'.1 d)
  have hab_f := tdl_sandwich_ne hf hac hbc_adj.symm hbc
  have e1 := hf'.2.1 hac; have e2 := hf'.2.1 had; have e3 := hf'.2.1 hbc_adj
  have e4 := hf'.2.1 hbd; have e5 := hf'.2.1 hcd_adj
  have s1 := tdl_staircase_ne hf hac hbc_adj.symm hbc
  have s2 := tdl_staircase_ne hf hac hcd_adj had.ne
  have s3 := tdl_staircase_ne hf hbc_adj hcd_adj hbd.ne
  have s4 := tdl_staircase_ne hf had hbd.symm hbc
  have s5 := tdl_staircase_ne hf had hcd_adj.symm hac.ne
  have s6 := tdl_staircase_ne hf hbd hcd_adj.symm hbc_adj.ne
  have s7 := tdl_staircase_ne hf hac.symm had hcd
  have s8 := tdl_staircase_ne hf hbc_adj.symm hbd hcd
  generalize f a = ca, f b = cb, f c = cc, f d = cd at *; omega

private lemma deg_four_in_six_mem_of_adj {V : Type*} {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsTotalDiffVertexLabeling G 6 f) {c x₁ x₂ x₃ x₄ : V}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄)
    (hc1 : G.Adj c x₁) (hc2 : G.Adj c x₂) (hc3 : G.Adj c x₃) (hc4 : G.Adj c x₄) :
    f c = 1 ∨ f c = 5 ∨ f c = 6 := by
  have hf' := isTotalDiffVertexLabeling_iff_dist_ne.mp hf
  have hfc := Set.mem_Icc.mp (hf'.1 c)
  have hx1 := Set.mem_Icc.mp (hf'.1 x₁); have hx2 := Set.mem_Icc.mp (hf'.1 x₂)
  have hx3 := Set.mem_Icc.mp (hf'.1 x₃); have hx4 := Set.mem_Icc.mp (hf'.1 x₄)
  have n12 := tdl_sandwich_ne hf hc1.symm hc2 h12
  have n13 := tdl_sandwich_ne hf hc1.symm hc3 h13
  have n14 := tdl_sandwich_ne hf hc1.symm hc4 h14
  have n23 := tdl_sandwich_ne hf hc2.symm hc3 h23
  have n24 := tdl_sandwich_ne hf hc2.symm hc4 h24
  have n34 := tdl_sandwich_ne hf hc3.symm hc4 h34
  have e1 := hf'.2.1 hc1; have e2 := hf'.2.1 hc2
  have e3 := hf'.2.1 hc3; have e4 := hf'.2.1 hc4
  have s12 := tdl_staircase_ne hf hc1.symm hc2 h12
  have s13 := tdl_staircase_ne hf hc1.symm hc3 h13
  have s14 := tdl_staircase_ne hf hc1.symm hc4 h14
  have s23 := tdl_staircase_ne hf hc2.symm hc3 h23
  have s24 := tdl_staircase_ne hf hc2.symm hc4 h24
  have s34 := tdl_staircase_ne hf hc3.symm hc4 h34
  generalize f c = cc, f x₁ = cx1, f x₂ = cx2, f x₃ = cx3, f x₄ = cx4 at *
  rcases (show cc = 1 ∨ cc = 2 ∨ cc = 3 ∨ cc = 4 ∨ cc = 5 ∨ cc = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> omega

end Helpers

/-! ### 3. Concrete Examples and Counterexamples: $P_4$, $C_5$, Petersen, and Triforce -/

section ConcreteExamples

/-- `![4, 1, 3, 2]` is a saturated labeling of `pathGraph 4`. -/
theorem isSaturatedLabeling_pathGraph_four :
    IsSaturatedLabeling (pathGraph 4) ![4, 1, 3, 2] := by
  rw [isSaturatedLabeling_iff_injective, totalDiffChromaticNumber_pathGraph (by decide)]
  exact ⟨rfl, isTotalDiffVertexLabeling_fin_of_check _ (by decide) (by decide)
    (fun v ↦ by fin_cases v <;> decide), fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩

/-- `pathGraph 4` is saturable. -/
theorem isSaturable_pathGraph_four : IsSaturable (pathGraph 4) :=
  ⟨![4, 1, 3, 2], isSaturatedLabeling_pathGraph_four⟩

/-- `![1, 4, 3, 1]` is a proper `4`-total difference vertex labeling of `pathGraph 4`. -/
theorem isTotalDiffVertexLabeling_pathGraph_four_nonsat :
    IsTotalDiffVertexLabeling (pathGraph 4) 4 ![1, 4, 3, 1] :=
  isTotalDiffVertexLabeling_fin_of_check _ (by decide) (by decide)
    (fun v ↦ by fin_cases v <;> decide)

/-- `![1, 4, 3, 1]` is not a saturated labeling of `pathGraph 4` because it repeats `1`. -/
theorem not_isSaturatedLabeling_pathGraph_four_nonsat :
    ¬ IsSaturatedLabeling (pathGraph 4) ![1, 4, 3, 1] := fun hsat ↦ by
  have h03 : (0 : Fin 4) = 3 := (isSaturatedLabeling_iff_injective.mp hsat).2.2 (by decide)
  revert h03; decide

/-- `pathGraph 4` is not supersaturable. -/
theorem not_isSupersaturable_pathGraph_four : ¬ IsSupersaturable (pathGraph 4) := fun hsup ↦
  not_isSaturatedLabeling_pathGraph_four_nonsat
    ((isSupersaturable_iff.mp hsup).2 _ isTotalDiffVertexLabeling_pathGraph_four_nonsat)

/-- `pathGraph 4` is connected. -/
theorem connected_pathGraph_four : (pathGraph 4).Connected :=
  connected_pathGraph.mpr (by decide)

/-- `pathGraph 4` has extended diameter `3`. -/
theorem ediam_pathGraph_four : (pathGraph 4).ediam = 3 := by
  have h12 : (pathGraph 4).edist 1 2 ≤ 1 :=
    (edist_eq_one_iff_adj.mpr (by decide : (pathGraph 4).Adj 1 2)).le
  have h01 : ∀ u : Fin 4, (pathGraph 4).edist u (if u.val ≤ 1 then 1 else 2) ≤ 1 := fun u ↦ by
    fin_cases u <;> simp only [Fin.isValue, Nat.reduceLeDiff, ↓reduceIte]
    · exact (edist_eq_one_iff_adj.mpr (by decide : (pathGraph 4).Adj 0 1)).le
    · simp
    · simp
    · exact (edist_eq_one_iff_adj.mpr (by decide : (pathGraph 4).Adj 3 2)).le
  refine le_antisymm (ediam_le_of_edist_le fun u v ↦ ?_) ?_
  · set a : Fin 4 := if u.val ≤ 1 then 1 else 2
    set b : Fin 4 := if v.val ≤ 1 then 1 else 2
    have hab : (pathGraph 4).edist a b ≤ 1 := by
      dsimp [a, b]; split_ifs <;> simp [h12, edist_comm]
    have hbv : (pathGraph 4).edist b v ≤ 1 := by rw [edist_comm]; exact h01 v
    calc (pathGraph 4).edist u v
        ≤ (pathGraph 4).edist u a + (pathGraph 4).edist a v := SimpleGraph.edist_triangle
      _ ≤ (pathGraph 4).edist u a + ((pathGraph 4).edist a b + (pathGraph 4).edist b v) :=
          add_le_add le_rfl SimpleGraph.edist_triangle
      _ ≤ 1 + (1 + 1) := add_le_add (h01 u) (add_le_add hab hbv)
      _ = 3 := rfl
  · suffices hlt : (2 : ℕ∞) < (pathGraph 4).edist 0 3 from
      (Order.add_one_le_of_lt hlt).trans edist_le_ediam
    rw [two_lt_edist_iff]
    refine ⟨by decide, by decide, ?_⟩
    ext x; simp only [mem_commonNeighbors, Set.mem_empty_iff_false, iff_false, not_and]
    fin_cases x <;> decide

/-- `pathGraph 4` provides an order-`4 < 6` connected saturable graph with extended diameter
`3 > 2` that is not supersaturable. -/
theorem pathGraph_four_saturable_not_isSupersaturable :
    Fintype.card (Fin 4) < 6 ∧ (pathGraph 4).Connected ∧ IsSaturable (pathGraph 4) ∧
      2 < (pathGraph 4).ediam ∧ ¬ IsSupersaturable (pathGraph 4) :=
  ⟨by decide, connected_pathGraph_four, isSaturable_pathGraph_four,
    by rw [ediam_pathGraph_four]; decide, not_isSupersaturable_pathGraph_four⟩

/-- The $5$-cycle `cycleGraph 5` has extended diameter `2`. -/
theorem ediam_cycleGraph_five : (cycleGraph 5).ediam = 2 := by
  refine le_antisymm (ediam_le_of_edist_le fun u v ↦ ?_) ?_
  · by_cases huv : u = v
    · subst huv; simp
    · by_cases hadj : (cycleGraph 5).Adj u v
      · exact (edist_eq_one_iff_adj.mpr hadj).le.trans (by decide)
      · have hex : ∀ a b : Fin 5, a ≠ b → ¬ (cycleGraph 5).Adj a b →
            ∃ x : Fin 5, (cycleGraph 5).Adj a x ∧ (cycleGraph 5).Adj x b := by decide
        obtain ⟨x, hux, hxv⟩ := hex u v huv hadj
        exact (Walk.cons hux (.cons hxv .nil)).edist_le
  · have hpos : (0 : ℕ∞) < (cycleGraph 5).edist 0 2 := edist_pos_of_ne (by decide)
    have hne1 : (cycleGraph 5).edist 0 2 ≠ 1 := by
      simpa [edist_eq_one_iff_adj] using (by decide : ¬ (cycleGraph 5).Adj 0 2)
    exact (Order.add_one_le_of_lt (lt_of_le_of_ne (Order.one_le_iff_pos.mpr hpos)
      hne1.symm)).trans edist_le_ediam

/-- `cycleGraph 5` is saturable, witnessed by `![3, 2, 5, 4, 1]`. -/
theorem isSaturable_cycleGraph_five : IsSaturable (cycleGraph 5) := by
  refine ⟨![3, 2, 5, 4, 1], isSaturatedLabeling_iff_injective.mpr ⟨?_, ?_, ?_⟩⟩
  · simpa using totalDiffChromaticNumber_cycleGraph (n := 5) (by decide)
  · exact isTotalDiffVertexLabeling_fin_of_check _ (by decide) (by decide)
      (fun v ↦ by fin_cases v <;> decide)
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- `cycleGraph 5` is supersaturable. -/
theorem isSupersaturable_cycleGraph_five : IsSupersaturable (cycleGraph 5) :=
  isSaturable_cycleGraph_five.isSupersaturable_of_ediam_le_two ediam_cycleGraph_five.le

private def petersenEdges : List (Fin 10 × Fin 10) :=
  [(0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 9), (2, 4), (2, 6),
   (2, 8), (3, 4), (3, 5), (3, 7), (4, 9), (5, 8), (6, 7)]

private abbrev petersenTen : SimpleGraph (Fin 10) := graphOfEdges petersenEdges

private def fin10ToFin5Pair : Fin 10 → {s : Finset (Fin 5) // s.card = 2}
  | 0 => ⟨{0, 1}, by decide⟩ | 1 => ⟨{0, 2}, by decide⟩ | 2 => ⟨{0, 3}, by decide⟩
  | 3 => ⟨{0, 4}, by decide⟩ | 4 => ⟨{1, 2}, by decide⟩ | 5 => ⟨{1, 3}, by decide⟩
  | 6 => ⟨{1, 4}, by decide⟩ | 7 => ⟨{2, 3}, by decide⟩ | 8 => ⟨{2, 4}, by decide⟩
  | 9 => ⟨{3, 4}, by decide⟩

private lemma fin10ToFin5Pair_injective : Function.Injective fin10ToFin5Pair := fun i j hij ↦
  (by decide : ∀ p : Fin 10 × Fin 10,
    fin10ToFin5Pair p.1 = fin10ToFin5Pair p.2 → p.1 = p.2) (i, j) hij

private lemma fin10ToFin5Pair_adj_iff (i j : Fin 10) :
    (kneserGraph (Fin 5) 2).Adj (fin10ToFin5Pair i) (fin10ToFin5Pair j) ↔ petersenTen.Adj i j :=
  (by decide : ∀ p : Fin 10 × Fin 10,
    (kneserGraph (Fin 5) 2).Adj (fin10ToFin5Pair p.1) (fin10ToFin5Pair p.2) ↔
      petersenTen.Adj p.1 p.2) (i, j)

private noncomputable def petersenTenIsoKneser : petersenTen ≃g kneserGraph (Fin 5) 2 where
  toEquiv := Equiv.ofBijective fin10ToFin5Pair
    ((Fintype.bijective_iff_injective_and_card fin10ToFin5Pair).mpr
      ⟨fin10ToFin5Pair_injective, by rw [Fintype.card_fin, card_finset_card_eq]; decide⟩)
  map_rel_iff' {i j} := fin10ToFin5Pair_adj_iff i j

private lemma petersenTen_isSaturatedLabeling :
    IsTotalDiffVertexLabeling petersenTen 10 ![1, 2, 9, 6, 7, 10, 5, 4, 8, 3] :=
  isTotalDiffVertexLabeling_fin_of_check _ (by decide) (by decide)
    (fun v ↦ by fin_cases v <;> decide)

/-- The Petersen graph `kneserGraph (Fin 5) 2` has extended diameter `2`. -/
theorem ediam_kneserGraph_fin_five_two : (kneserGraph (Fin 5) 2).ediam = 2 := by
  refine le_antisymm (ediam_le_of_edist_le fun s t ↦ ?_) ?_
  · by_cases hst : s = t
    · subst hst; simp
    · by_cases hadj : (kneserGraph (Fin 5) 2).Adj s t
      · exact (edist_eq_one_iff_adj.mpr hadj).le.trans (by decide)
      · have hndisj : ¬ Disjoint s.1 t.1 := fun hdj ↦
          hadj ((kneserGraph_adj_iff_disjoint (by decide) s t).mpr hdj)
        have hinter : 1 ≤ (s.1 ∩ t.1).card :=
          Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hndisj)
        have hunion : (s.1 ∪ t.1).card ≤ 3 := by
          have h := Finset.card_union_add_card_inter s.1 t.1; rw [s.2, t.2] at h; omega
        have hcomp : 2 ≤ (Finset.univ \ (s.1 ∪ t.1)).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨w₀, hw₀_sub, hw₀_card⟩ := Finset.exists_subset_card_eq hcomp
        let w : {u : Finset (Fin 5) // u.card = 2} := ⟨w₀, hw₀_card⟩
        have hadj_sw : (kneserGraph (Fin 5) 2).Adj s w :=
          (kneserGraph_adj_iff_disjoint (by decide) s w).mpr <| Finset.disjoint_left.mpr
            fun x hxs hxw ↦ (Finset.mem_sdiff.mp (hw₀_sub hxw)).2 (Finset.mem_union_left _ hxs)
        have hadj_wt : (kneserGraph (Fin 5) 2).Adj w t :=
          (kneserGraph_adj_iff_disjoint (by decide) w t).mpr <| Finset.disjoint_left.mpr
            fun x hxw hxt ↦ (Finset.mem_sdiff.mp (hw₀_sub hxw)).2 (Finset.mem_union_right _ hxt)
        exact (Walk.cons hadj_sw (.cons hadj_wt .nil)).edist_le
  · let s : {u : Finset (Fin 5) // u.card = 2} := ⟨{0, 1}, by decide⟩
    let t : {u : Finset (Fin 5) // u.card = 2} := ⟨{0, 2}, by decide⟩
    have hpos : (0 : ℕ∞) < (kneserGraph (Fin 5) 2).edist s t := edist_pos_of_ne (by decide)
    have hne1 : (kneserGraph (Fin 5) 2).edist s t ≠ 1 := by
      simpa [edist_eq_one_iff_adj] using (by decide : ¬ (kneserGraph (Fin 5) 2).Adj s t)
    exact (Order.add_one_le_of_lt (lt_of_le_of_ne (Order.one_le_iff_pos.mpr hpos)
      hne1.symm)).trans edist_le_ediam

/-- The Petersen graph `kneserGraph (Fin 5) 2` has total difference chromatic number `10`. -/
theorem totalDiffChromaticNumber_kneserGraph_fin_five_two :
    totalDiffChromaticNumber (kneserGraph (Fin 5) 2) = 10 := by
  apply le_antisymm
  · rw [← totalDiffChromaticNumber_eq_of_iso petersenTenIsoKneser,
      show (10 : ℕ∞) = ((10 : ℕ) : ℕ∞) from rfl, totalDiffChromaticNumber_le_coe_iff,
      hasTotalDiffLabeling_iff_vertex]
    exact ⟨_, petersenTen_isSaturatedLabeling⟩
  · have hcard : Fintype.card {s : Finset (Fin 5) // s.card = 2} = 10 := by
      rw [card_finset_card_eq]; decide
    simpa [hcard] using
      card_le_totalDiffChromaticNumber_of_ediam_le_two ediam_kneserGraph_fin_five_two.le

/-- The Petersen graph `kneserGraph (Fin 5) 2` is saturable. -/
theorem isSaturable_kneserGraph_fin_five_two : IsSaturable (kneserGraph (Fin 5) 2) := by
  rw [← isSaturable_iff_of_iso petersenTenIsoKneser]
  refine ⟨![1, 2, 9, 6, 7, 10, 5, 4, 8, 3], isSaturatedLabeling_iff_injective.mpr ⟨?_, ?_, ?_⟩⟩
  · rw [totalDiffChromaticNumber_eq_of_iso petersenTenIsoKneser,
      totalDiffChromaticNumber_kneserGraph_fin_five_two, Fintype.card_fin]; norm_num
  · simpa [Fintype.card_fin] using petersenTen_isSaturatedLabeling
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- The Petersen graph `kneserGraph (Fin 5) 2` is supersaturable. -/
theorem isSupersaturable_kneserGraph_fin_five_two :
    IsSupersaturable (kneserGraph (Fin 5) 2) :=
  isSaturable_kneserGraph_fin_five_two.isSupersaturable_of_ediam_le_two
    ediam_kneserGraph_fin_five_two.le

/-- The modified triforce graph on `Fin 6` with edges
`{0,1}, {0,2}, {1,2}, {1,4}, {2,4}, {2,5}, {3,4}, {4,5}`. -/
def triforceGraph : SimpleGraph (Fin 6) where
  Adj u v := s(u, v) ∈
    ({s(0, 1), s(0, 2), s(1, 2), s(1, 4), s(2, 4), s(2, 5), s(3, 4), s(4, 5)} :
      Finset (Sym2 (Fin 6)))
  symm.symm u v h := by rw [Sym2.eq_swap (a := v) (b := u)]; exact h
  loopless := ⟨fun u h ↦ by fin_cases u <;> revert h <;> decide⟩

/-- Definitional expansion of `triforceGraph` adjacency. -/
lemma triforceGraph_def : triforceGraph.Adj = fun u v ↦ s(u, v) ∈
    ({s(0, 1), s(0, 2), s(1, 2), s(1, 4), s(2, 4), s(2, 5), s(3, 4), s(4, 5)} :
      Finset (Sym2 (Fin 6))) := by rfl

@[simp, grind =]
theorem triforceGraph_adj (u v : Fin 6) : triforceGraph.Adj u v ↔ s(u, v) ∈
    ({s(0, 1), s(0, 2), s(1, 2), s(1, 4), s(2, 4), s(2, 5), s(3, 4), s(4, 5)} :
      Finset (Sym2 (Fin 6))) := by rfl

/-- Decidable adjacency for `triforceGraph`. -/
instance instDecidableRelTriforceGraphAdj : DecidableRel triforceGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (s(u, v) ∈
    ({s(0, 1), s(0, 2), s(1, 2), s(1, 4), s(2, 4), s(2, 5), s(3, 4), s(4, 5)} :
      Finset (Sym2 (Fin 6)))))

/-- `triforceGraph` is connected. -/
theorem connected_triforceGraph : triforceGraph.Connected := by
  rw [connected_iff_exists_forall_reachable]; refine ⟨4, fun v ↦ ?_⟩
  fin_cases v <;> first | exact Reachable.refl 4 |
    exact (by decide : triforceGraph.Adj 4 _).reachable |
    exact ⟨Walk.cons (by decide : triforceGraph.Adj 4 1)
      (.cons (by decide : triforceGraph.Adj 1 0) .nil)⟩

/-- `triforceGraph` has extended diameter `3`. -/
theorem ediam_triforceGraph : triforceGraph.ediam = 3 := by
  have h4_adj : ∀ w : Fin 6, w ≠ 0 → w ≠ 4 → triforceGraph.Adj 4 w := fun w hw0 hw4 ↦ by
    fin_cases w <;> first | exact (hw0 rfl).elim | exact (hw4 rfl).elim | decide
  have h04 : triforceGraph.edist 0 4 ≤ 2 :=
    (Walk.cons (by decide : triforceGraph.Adj 0 1)
      (.cons (by decide : triforceGraph.Adj 1 4) .nil)).edist_le.trans (by decide)
  have h4w : ∀ w : Fin 6, triforceGraph.edist 4 w ≤ if w = 0 then 2 else 1 := fun w ↦ by
    split_ifs with hw0
    · subst hw0; rw [edist_comm]; exact h04
    · rcases eq_or_ne w 4 with rfl | hw4
      · simp
      · exact (edist_eq_one_iff_adj.mpr (h4_adj w hw0 hw4)).le
  refine le_antisymm (ediam_le_of_edist_le fun u v ↦ ?_) ?_
  · have htri := SimpleGraph.edist_triangle (G := triforceGraph) (u := u) (v := 4) (w := v)
    have hu : triforceGraph.edist u 4 ≤ if u = 0 then 2 else 1 := by rw [edist_comm]; exact h4w u
    have hv := h4w v
    rcases eq_or_ne u 0 with rfl | hu0 <;> rcases eq_or_ne v 0 with rfl | hv0
    · simp
    · simp only [↓reduceIte, hv0] at hu hv
      exact htri.trans ((add_le_add hu hv).trans (by decide))
    · simp only [hu0, ↓reduceIte] at hu hv
      exact htri.trans ((add_le_add hu hv).trans (by decide))
    · simp only [hu0, hv0, ↓reduceIte] at hu hv
      exact htri.trans ((add_le_add hu hv).trans (by decide))
  · suffices hlt : (2 : ℕ∞) < triforceGraph.edist 0 3 from
      (Order.add_one_le_of_lt hlt).trans edist_le_ediam
    rw [two_lt_edist_iff]; refine ⟨by decide, by decide, ?_⟩
    ext x; simp only [mem_commonNeighbors, Set.mem_empty_iff_false, iff_false, not_and]
    fin_cases x <;> decide

private lemma triforce_c124_cases {c1 c2 c4 : ℕ}
    (hc1 : 1 ≤ c1 ∧ c1 ≤ 6) (hc2 : c2 = 1 ∨ c2 = 5 ∨ c2 = 6) (hc4 : c4 = 1 ∨ c4 = 5 ∨ c4 = 6)
    (e12 : c1 ≠ c2 ∧ c1 ≠ 2 * c2 ∧ c2 ≠ 2 * c1) (e14 : c1 ≠ c4 ∧ c1 ≠ 2 * c4 ∧ c4 ≠ 2 * c1)
    (e24 : c2 ≠ c4 ∧ c2 ≠ 2 * c4 ∧ c4 ≠ 2 * c2)
    (s124 : c1 + c4 ≠ 2 * c2) (s142 : c1 + c2 ≠ 2 * c4) (s214 : c2 + c4 ≠ 2 * c1) :
    (c2 = 1 ∧ c4 = 5 ∧ (c1 = 4 ∨ c1 = 6)) ∨ (c2 = 1 ∧ c4 = 6 ∧ (c1 = 4 ∨ c1 = 5)) ∨
    (c2 = 5 ∧ c4 = 1 ∧ (c1 = 4 ∨ c1 = 6)) ∨ (c2 = 5 ∧ c4 = 6 ∧ (c1 = 1 ∨ c1 = 2)) ∨
    (c2 = 6 ∧ c4 = 1 ∧ (c1 = 4 ∨ c1 = 5)) ∨ (c2 = 6 ∧ c4 = 5 ∧ (c1 = 1 ∨ c1 = 2)) := by
  have hc1' : c1 = 1 ∨ c1 = 2 ∨ c1 = 3 ∨ c1 = 4 ∨ c1 = 5 ∨ c1 = 6 := by omega
  rcases hc2 with rfl | rfl | rfl <;> rcases hc4 with rfl | rfl | rfl <;>
    rcases hc1' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl e12.1 | exact absurd rfl e12.2.1 | exact absurd rfl e12.2.2 |
      exact absurd rfl e14.1 | exact absurd rfl e14.2.1 | exact absurd rfl e14.2.2 |
      exact absurd rfl e24.1 | exact absurd rfl s124 | exact absurd rfl s142 |
      exact absurd rfl s214 | simp

private lemma triforce_c0_from_c124 {c0 c1 c2 c4 : ℕ} (hc0 : 1 ≤ c0 ∧ c0 ≤ 6)
    (e01 : c0 ≠ c1 ∧ c0 ≠ 2 * c1 ∧ c1 ≠ 2 * c0) (e02 : c0 ≠ c2 ∧ c0 ≠ 2 * c2 ∧ c2 ≠ 2 * c0)
    (n04 : c0 ≠ c4) (s012 : c0 + c2 ≠ 2 * c1) (s021 : c0 + c1 ≠ 2 * c2)
    (s102 : c1 + c2 ≠ 2 * c0) (s014 : c0 + c4 ≠ 2 * c1) (s024 : c0 + c4 ≠ 2 * c2)
    (hc124 : (c2 = 1 ∧ c4 = 5 ∧ (c1 = 4 ∨ c1 = 6)) ∨
      (c2 = 1 ∧ c4 = 6 ∧ (c1 = 4 ∨ c1 = 5)) ∨ (c2 = 5 ∧ c4 = 1 ∧ (c1 = 4 ∨ c1 = 6)) ∨
      (c2 = 5 ∧ c4 = 6 ∧ (c1 = 1 ∨ c1 = 2)) ∨ (c2 = 6 ∧ c4 = 1 ∧ (c1 = 4 ∨ c1 = 5)) ∨
      (c2 = 6 ∧ c4 = 5 ∧ (c1 = 1 ∨ c1 = 2))) :
    (c0 = 4 ∧ c1 = 6 ∧ c2 = 1 ∧ c4 = 5) ∨ (c0 = 6 ∧ c1 = 4 ∧ c2 = 1 ∧ c4 = 5) ∨
    (c0 = 3 ∧ c1 = 4 ∧ c2 = 1 ∧ c4 = 6) ∨ (c0 = 5 ∧ c1 = 4 ∧ c2 = 1 ∧ c4 = 6) ∨
    (c0 = 2 ∧ c1 = 6 ∧ c2 = 5 ∧ c4 = 1) ∨ (c0 = 3 ∧ c1 = 2 ∧ c2 = 5 ∧ c4 = 6) ∨
    (c0 = 2 ∧ c1 = 5 ∧ c2 = 6 ∧ c4 = 1) ∨ (c0 = 4 ∧ c1 = 1 ∧ c2 = 6 ∧ c4 = 5) := by
  have hc0' : c0 = 1 ∨ c0 = 2 ∨ c0 = 3 ∨ c0 = 4 ∨ c0 = 5 ∨ c0 = 6 := by omega
  rcases hc124 with ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ |
    ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ |
    ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ <;>
    rcases hc0' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl e01.1 | exact absurd rfl e01.2.1 | exact absurd rfl e01.2.2 |
      exact absurd rfl e02.1 | exact absurd rfl e02.2.1 | exact absurd rfl e02.2.2 |
      exact absurd rfl n04 | exact absurd rfl s012 | exact absurd rfl s021 |
      exact absurd rfl s102 | exact absurd rfl s014 | exact absurd rfl s024 | simp

private lemma triforce_c35_from_c0124 {c0 c1 c2 c3 c4 c5 : ℕ}
    (hc3 : 1 ≤ c3 ∧ c3 ≤ 6) (hc5 : 1 ≤ c5 ∧ c5 ≤ 6)
    (e25 : c2 ≠ c5 ∧ c2 ≠ 2 * c5 ∧ c5 ≠ 2 * c2) (e34 : c3 ≠ c4 ∧ c3 ≠ 2 * c4 ∧ c4 ≠ 2 * c3)
    (e45 : c4 ≠ c5 ∧ c4 ≠ 2 * c5 ∧ c5 ≠ 2 * c4)
    (n05 : c0 ≠ c5) (n13 : c1 ≠ c3) (n15 : c1 ≠ c5) (n23 : c2 ≠ c3) (n35 : c3 ≠ c5)
    (s125 : c1 + c5 ≠ 2 * c2) (s143 : c1 + c3 ≠ 2 * c4) (s243 : c2 + c3 ≠ 2 * c4)
    (s254 : c2 + c4 ≠ 2 * c5) (s425 : c4 + c5 ≠ 2 * c2)
    (hc0124 : (c0 = 4 ∧ c1 = 6 ∧ c2 = 1 ∧ c4 = 5) ∨
      (c0 = 6 ∧ c1 = 4 ∧ c2 = 1 ∧ c4 = 5) ∨ (c0 = 3 ∧ c1 = 4 ∧ c2 = 1 ∧ c4 = 6) ∨
      (c0 = 5 ∧ c1 = 4 ∧ c2 = 1 ∧ c4 = 6) ∨ (c0 = 2 ∧ c1 = 6 ∧ c2 = 5 ∧ c4 = 1) ∨
      (c0 = 3 ∧ c1 = 2 ∧ c2 = 5 ∧ c4 = 6) ∨ (c0 = 2 ∧ c1 = 5 ∧ c2 = 6 ∧ c4 = 1) ∨
      (c0 = 4 ∧ c1 = 1 ∧ c2 = 6 ∧ c4 = 5)) :
    (c0 = 3 ∧ c1 = 4 ∧ c2 = 1 ∧ c3 = 2 ∧ c4 = 6 ∧ c5 = 5) ∨
    (c0 = 3 ∧ c1 = 2 ∧ c2 = 5 ∧ c3 = 4 ∧ c4 = 6 ∧ c5 = 1) ∨
    (c0 = 2 ∧ c1 = 5 ∧ c2 = 6 ∧ c3 = 3 ∧ c4 = 1 ∧ c5 = 4) ∨
    (c0 = 4 ∧ c1 = 1 ∧ c2 = 6 ∧ c3 = 3 ∧ c4 = 5 ∧ c5 = 2) := by
  have hc3' : c3 = 1 ∨ c3 = 2 ∨ c3 = 3 ∨ c3 = 4 ∨ c3 = 5 ∨ c3 = 6 := by omega
  have hc5' : c5 = 1 ∨ c5 = 2 ∨ c5 = 3 ∨ c5 = 4 ∨ c5 = 5 ∨ c5 = 6 := by omega
  rcases hc0124 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    rcases hc5' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hc3' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl n05 | exact absurd rfl n13 | exact absurd rfl n15 |
      exact absurd rfl n23 | exact absurd rfl n35 | exact absurd rfl e25.1 |
      exact absurd rfl e25.2.1 | exact absurd rfl e25.2.2 | exact absurd rfl e34.1 |
      exact absurd rfl e34.2.1 | exact absurd rfl e34.2.2 | exact absurd rfl e45.1 |
      exact absurd rfl e45.2.1 | exact absurd rfl s125 | exact absurd rfl s143 |
      exact absurd rfl s243 | exact absurd rfl s254 | exact absurd rfl s425 | simp

/-- Classification of all proper `6`-total difference vertex labelings of `triforceGraph`: there
are exactly four, namely `![3, 4, 1, 2, 6, 5]`, `![3, 2, 5, 4, 6, 1]`, `![2, 5, 6, 3, 1, 4]`,
and `![4, 1, 6, 3, 5, 2]`. -/
theorem isTotalDiffVertexLabeling_triforceGraph_six_iff (f : Fin 6 → ℕ) :
    IsTotalDiffVertexLabeling triforceGraph 6 f ↔
      f = ![3, 4, 1, 2, 6, 5] ∨ f = ![3, 2, 5, 4, 6, 1] ∨
        f = ![2, 5, 6, 3, 1, 4] ∨ f = ![4, 1, 6, 3, 5, 2] := by
  constructor
  · intro hf
    have ha2 := deg_four_in_six_mem_of_adj hf (c := 2) (x₁ := 0) (x₂ := 1) (x₃ := 4) (x₄ := 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have ha4 := deg_four_in_six_mem_of_adj hf (c := 4) (x₁ := 3) (x₂ := 1) (x₃ := 2) (x₄ := 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have hf' := isTotalDiffVertexLabeling_iff_dist_ne.mp hf
    have st : ∀ {a b c : Fin 6}, triforceGraph.Adj a b → triforceGraph.Adj b c → a ≠ c →
        f a + f c ≠ 2 * f b := tdl_staircase_ne hf
    have sw : ∀ {a b c : Fin 6}, triforceGraph.Adj a b → triforceGraph.Adj b c → a ≠ c →
        f a ≠ f c := tdl_sandwich_ne hf
    have hc124 := triforce_c124_cases (Set.mem_Icc.mp (hf'.1 1)) ha2 ha4
      (hf'.2.1 (by decide : triforceGraph.Adj 1 2)) (hf'.2.1 (by decide : triforceGraph.Adj 1 4))
      (hf'.2.1 (by decide : triforceGraph.Adj 2 4))
      (st (a := 1) (b := 2) (c := 4) (by decide) (by decide) (by decide))
      (st (a := 1) (b := 4) (c := 2) (by decide) (by decide) (by decide))
      (st (a := 2) (b := 1) (c := 4) (by decide) (by decide) (by decide))
    have hc0124 := triforce_c0_from_c124 (Set.mem_Icc.mp (hf'.1 0))
      (hf'.2.1 (by decide : triforceGraph.Adj 0 1)) (hf'.2.1 (by decide : triforceGraph.Adj 0 2))
      (sw (a := 0) (b := 1) (c := 4) (by decide) (by decide) (by decide))
      (st (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide))
      (st (a := 0) (b := 2) (c := 1) (by decide) (by decide) (by decide))
      (st (a := 1) (b := 0) (c := 2) (by decide) (by decide) (by decide))
      (st (a := 0) (b := 1) (c := 4) (by decide) (by decide) (by decide))
      (st (a := 0) (b := 2) (c := 4) (by decide) (by decide) (by decide)) hc124
    have hcases := triforce_c35_from_c0124 (Set.mem_Icc.mp (hf'.1 3)) (Set.mem_Icc.mp (hf'.1 5))
      (hf'.2.1 (by decide : triforceGraph.Adj 2 5)) (hf'.2.1 (by decide : triforceGraph.Adj 3 4))
      (hf'.2.1 (by decide : triforceGraph.Adj 4 5))
      (sw (a := 0) (b := 2) (c := 5) (by decide) (by decide) (by decide))
      (sw (a := 1) (b := 4) (c := 3) (by decide) (by decide) (by decide))
      (sw (a := 1) (b := 2) (c := 5) (by decide) (by decide) (by decide))
      (sw (a := 2) (b := 4) (c := 3) (by decide) (by decide) (by decide))
      (sw (a := 3) (b := 4) (c := 5) (by decide) (by decide) (by decide))
      (st (a := 1) (b := 2) (c := 5) (by decide) (by decide) (by decide))
      (st (a := 1) (b := 4) (c := 3) (by decide) (by decide) (by decide))
      (st (a := 2) (b := 4) (c := 3) (by decide) (by decide) (by decide))
      (st (a := 2) (b := 5) (c := 4) (by decide) (by decide) (by decide))
      (st (a := 4) (b := 2) (c := 5) (by decide) (by decide) (by decide)) hc0124
    rcases hcases with ⟨h0', h1', h2', h3', h4', h5'⟩ | ⟨h0', h1', h2', h3', h4', h5'⟩ |
        ⟨h0', h1', h2', h3', h4', h5'⟩ | ⟨h0', h1', h2', h3', h4', h5'⟩ <;>
      [left; (right; left); (right; right; left); (right; right; right)] <;>
      ext i <;> fin_cases i <;> simp [h0', h1', h2', h3', h4', h5']
  · rintro (rfl | rfl | rfl | rfl) <;>
      exact isTotalDiffVertexLabeling_fin_of_check _ (by decide) (by decide)
        (fun v ↦ by fin_cases v <;> decide)

/-- `triforceGraph` has total difference chromatic number `6`. -/
theorem totalDiffChromaticNumber_triforceGraph :
    totalDiffChromaticNumber triforceGraph = 6 := by
  rw [show (6 : ℕ∞) = ((6 : ℕ) : ℕ∞) from rfl, totalDiffChromaticNumber_eq_coe_iff]
  refine ⟨hasTotalDiffLabeling_iff_vertex.mpr
      ⟨_, (isTotalDiffVertexLabeling_triforceGraph_six_iff _).mpr (Or.inl rfl)⟩,
    fun m hm htdl ↦ ?_⟩
  obtain ⟨f, hf⟩ := hasTotalDiffLabeling_iff_vertex.mp (htdl.mono (by omega : m ≤ 5))
  exact not_diamond_sub_tdl_five hf (by decide : (1 : Fin 6) ≠ 5) (by decide : (2 : Fin 6) ≠ 4)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `triforceGraph` is supersaturable, even though `triforceGraph.ediam = 3 > 2`. -/
theorem isSupersaturable_triforceGraph : IsSupersaturable triforceGraph := by
  have hchi : totalDiffChromaticNumber triforceGraph = (Fintype.card (Fin 6) : ℕ∞) := by
    rw [totalDiffChromaticNumber_triforceGraph, Fintype.card_fin]; norm_num
  refine ⟨hchi, fun f hf ↦ isSaturatedLabeling_iff_injective.mpr ⟨hchi, hf, ?_⟩⟩
  have hf6 : IsTotalDiffVertexLabeling triforceGraph 6 f := by simpa [Fintype.card_fin] using hf
  have hinjVec : ∀ v : Fin 6 → ℕ, (∀ p : Fin 6 × Fin 6, v p.1 = v p.2 → p.1 = p.2) →
      Function.Injective v := fun v hv i j h ↦ hv (i, j) h
  rcases (isTotalDiffVertexLabeling_triforceGraph_six_iff f).mp hf6 with rfl | rfl | rfl | rfl
  · exact hinjVec _ (by decide)
  · exact hinjVec _ (by decide)
  · exact hinjVec _ (by decide)
  · exact hinjVec _ (by decide)

end ConcreteExamples

/-! ### 4. Order-8 Counterexample: Graph $I$ -/

section GraphICounterexample

/-- Graph $I$, defined canonically as `SimpleGraph.barbellGraph 4 0 4`, consisting of two disjoint
$K_4$ cliques `.inl (i : Fin 4)` and `.inr (.inr (i : Fin 4))` joined by the single bridge edge
between `.inl 0` and `.inr (.inr 0)`. -/
abbrev graphI : SimpleGraph (Fin 4 ⊕ Fin 0 ⊕ Fin 4) := SimpleGraph.barbellGraph 4 0 4

/-- `graphI` is connected. -/
theorem connected_graphI : graphI.Connected :=
  SimpleGraph.connected_barbellGraph (by decide) (by decide)

private def graphILabel : Fin 4 ⊕ Fin 0 ⊕ Fin 4 → ℕ
  | .inl i => ![1, 8, 5, 7] i
  | .inr (.inl i) => Fin.elim0 i
  | .inr (.inr i) => ![3, 7, 8, 2] i

private lemma graphI_tdl_eight : IsTotalDiffVertexLabeling graphI 8 graphILabel := by
  rw [isTotalDiffVertexLabeling_iff_dist_ne]
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | (i | i))
    · fin_cases i <;> decide
    · exact i.elim0
    · fin_cases i <;> decide
  · intro u v huv
    (rcases u with a | (i | a) <;> (try exact i.elim0)) <;>
      (rcases v with b | (j | b) <;> (try exact j.elim0)) <;>
      · simp only [graphI, SimpleGraph.barbellGraph_adj_inl_inl,
          SimpleGraph.barbellGraph_adj_inr_inr_inr_inr,
          SimpleGraph.barbellGraph_adj_inl_inr_inr,
          SimpleGraph.barbellGraph_adj_inr_inr_inl] at huv
        revert a b huv; decide
  · intro u v w huv hvw huw
    (rcases u with a | (i | a) <;> (try exact i.elim0)) <;>
      (rcases v with b | (j | b) <;> (try exact j.elim0)) <;>
      (rcases w with c | (k | c) <;> (try exact k.elim0)) <;>
      · simp only [graphI, SimpleGraph.barbellGraph_adj_inl_inl,
          SimpleGraph.barbellGraph_adj_inr_inr_inr_inr,
          SimpleGraph.barbellGraph_adj_inl_inr_inr,
          SimpleGraph.barbellGraph_adj_inr_inr_inl] at huv hvw
        revert a b c huv hvw huw; decide

private abbrev graphILeft : Finset (Fin 4 ⊕ Fin 0 ⊕ Fin 4) :=
  {.inl 0, .inl 1, .inl 2, .inl 3}

private abbrev graphIRight : Finset (Fin 4 ⊕ Fin 0 ⊕ Fin 4) :=
  {.inr (.inr 0), .inr (.inr 1), .inr (.inr 2), .inr (.inr 3)}

private lemma graphI_isClique_left :
    graphI.IsClique (graphILeft : Set (Fin 4 ⊕ Fin 0 ⊕ Fin 4)) := by
  intro u hu v hv huv
  rcases u with a | (i | a)
  · rcases v with b | (j | b)
    · exact SimpleGraph.barbellGraph_adj_inl_inl.mpr (fun h ↦ huv (congrArg Sum.inl h))
    · exact j.elim0
    · simp at hv
  · exact i.elim0
  · simp at hu

private lemma graphI_isClique_right :
    graphI.IsClique (graphIRight : Set (Fin 4 ⊕ Fin 0 ⊕ Fin 4)) := by
  intro u hu v hv huv
  rcases u with a | (i | a)
  · simp at hu
  · exact i.elim0
  · rcases v with b | (j | b)
    · simp at hv
    · exact j.elim0
    · exact SimpleGraph.barbellGraph_adj_inr_inr_inr_inr.mpr
        (fun h ↦ huv (congrArg (fun x ↦ Sum.inr (Sum.inr x)) h))

/-- `graphI` has total difference chromatic number `8`. -/
theorem totalDiffChromaticNumber_graphI : totalDiffChromaticNumber graphI = 8 := by
  rw [show (8 : ℕ∞) = ((8 : ℕ) : ℕ∞) from rfl, totalDiffChromaticNumber_eq_coe_iff]
  refine ⟨hasTotalDiffLabeling_iff_vertex.mpr ⟨_, graphI_tdl_eight⟩, fun m _ htdl ↦ ?_⟩
  obtain ⟨f, hf⟩ := hasTotalDiffLabeling_iff_vertex.mp htdl
  have hle := minWellSpacedMax_le_of_isClique hf graphI_isClique_left
  have hc : graphILeft.card = 4 := by decide
  rw [hc, minWellSpacedMax_four] at hle; omega

/-- `graphI` is not saturable, since any `8`-total difference labeling must place `8` in both
disjoint $4$-cliques `{.inl 0, .inl 1, .inl 2, .inl 3}` and
`{.inr (.inr 0), .inr (.inr 1), .inr (.inr 2), .inr (.inr 3)}`. -/
theorem not_isSaturable_graphI : ¬ IsSaturable graphI := by
  rintro ⟨f, hsat⟩
  obtain ⟨-, hf, hinj⟩ := isSaturatedLabeling_iff_injective.mp hsat
  have hcard : Fintype.card (Fin 4 ⊕ Fin 0 ⊕ Fin 4) = 8 := by decide
  rw [hcard] at hf
  obtain ⟨hwsrL, hcardL, hleL⟩ := isWellSpacedFinset_image_of_isClique hf graphI_isClique_left
  obtain ⟨hwsrR, hcardR, hleR⟩ := isWellSpacedFinset_image_of_isClique hf graphI_isClique_right
  obtain ⟨u, hu, hfu⟩ := Finset.mem_image.mp
    (eight_mem_of_isWellSpacedFinset_card_four hwsrL (by rw [hcardL]; decide) hleL)
  obtain ⟨v, hv, hfv⟩ := Finset.mem_image.mp
    (eight_mem_of_isWellSpacedFinset_card_four hwsrR (by rw [hcardR]; decide) hleR)
  have huv : u = v := hinj (hfu.trans hfv.symm)
  subst huv
  rcases u with a | (i | a)
  · simp at hv
  · exact i.elim0
  · simp at hu

/-- Graph `graphI` satisfies `totalDiffChromaticNumber graphI = 8`, is connected, has order
`8 = totalDiffChromaticNumber graphI`, and is not saturable. -/
theorem totalDiffChromaticNumber_graphI_and_not_isSaturable :
    totalDiffChromaticNumber graphI = 8 ∧ graphI.Connected ∧
      (Fintype.card (Fin 4 ⊕ Fin 0 ⊕ Fin 4) : ℕ∞) = totalDiffChromaticNumber graphI ∧
      ¬ IsSaturable graphI :=
  ⟨totalDiffChromaticNumber_graphI, connected_graphI,
    by rw [totalDiffChromaticNumber_graphI]; simp only [Fintype.card_sum, Fintype.card_fin]
       norm_num,
    not_isSaturable_graphI⟩

end GraphICounterexample

end Papers.arxiv_2107_11706

end
