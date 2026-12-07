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

public import Papers.arxiv_2107_11706.SaturatedGraphs

import Mathlib.Data.Fin.Tuple.Basic

/-!
# Saturability for Finite Graphs of Order at Most Six

This module proves that every finite simple graph $G$ on $|V| \le 6$ vertices admits an
injective proper $k$-total difference vertex labeling whenever $|V| \le k$ and
`HasTotalDiffLabeling G k` (`exists_injective_totalDiffVertexLabeling_of_card_le_six`), and in
particular is saturable whenever `totalDiffChromaticNumber G = (Fintype.card V : ℕ∞)`
(`isSaturable_of_card_le_six`), under standard Lean axioms.

The proof proceeds by induction on $|V| \le 6$: isolated vertices allow inductive removal and
fresh label insertion, whereas without isolated vertices a non-injective labeling yields two
non-adjacent vertices with the same label and disjoint neighborhoods. Case analysis on the
remaining adjacencies embeds `G` into maximal template graphs or rules out small obstructions
($K_4$, the $5$-vertex graph $H_5$, and the $5$-vertex graph $H_{5b}$).

## Main declarations

- `exists_injective_totalDiffVertexLabeling_of_card_le_six`: injective $k$-total difference
  vertex labelings exist for all finite graphs of order at most `6` and `Fintype.card V ≤ k`.
- `isSaturable_of_card_le_six`: every finite simple graph of order at most `6` with
  `totalDiffChromaticNumber G = (Fintype.card V : ℕ∞)` is saturable.

## Source correspondence

Corresponds to Section 5 ("Saturated graphs", lines 1392–1396) of `arXiv:2107.11706v3`
(`main.tex`), replacing the computer enumeration of all `112`
order-`6` graphs (including the `32` with $\chi_{td}(G) = 6$) by an exhaustive formal proof.

## Formalization Notes

- Section 5, lines 1394–1396 assert that all saturable graphs of order less than `6` have
  diameter at most `2` and are supersaturable; `pathGraph_four_saturable_not_isSupersaturable` in
  `Papers.arxiv_2107_11706.SaturatedGraphs` exhibits the counterexample `pathGraph 4`, while
  saturability itself holds for all orders at most `6` (`isSaturable_of_card_le_six`).
-/

public section

namespace Papers.arxiv_2107_11706

open SimpleGraph

/-! ### 1. Embedding Helpers and Small Forbidden Subgraphs -/

section Helpers

private def graphWithoutEdges {n : ℕ} (bad : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (u, v) ∉ bad ∧ (v, u) ∉ bad
  symm.symm := fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private instance instDecidableRelGraphWithoutEdges {n : ℕ} (bad : List (Fin n × Fin n)) :
    DecidableRel (graphWithoutEdges bad).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (u, v) ∉ bad ∧ (v, u) ∉ bad))

private def AllNonAdj {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Fin n) :
    List (Fin n × Fin n) → Prop
  | [] => True
  | (i, j) :: es => ¬ G.Adj (p i) (p j) ∧ AllNonAdj G p es

private lemma allNonAdj_mem {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Fin n} :
    ∀ {bad : List (Fin n × Fin n)}, AllNonAdj G p bad → ∀ e ∈ bad, ¬ G.Adj (p e.1) (p e.2)
  | [], _, _, he => absurd he List.not_mem_nil
  | (_, _) :: _, ⟨h, hs⟩, _, he => by
    rcases List.mem_cons.mp he with rfl | he'; exacts [h, allNonAdj_mem hs _ he']

private lemma satFin {n k k₀ : ℕ} (hk : k₀ ≤ k) {G : SimpleGraph (Fin n)}
    (bad : List (Fin n × Fin n)) (g : Fin n → ℕ)
    (p : Fin n → Fin n) (hp : Function.Injective p) (hbad : AllNonAdj G p bad)
    (h1 : ∀ v, g v ∈ Set.Icc 1 k₀ := by decide)
    (h2 : ∀ q : Fin n × Fin n, (graphWithoutEdges bad).Adj q.1 q.2 →
      g q.1 ≠ g q.2 ∧ g q.1 ≠ 2 * g q.2 ∧ g q.2 ≠ 2 * g q.1 := by decide)
    (h3 : ∀ v, ∀ q : Fin n × Fin n, (graphWithoutEdges bad).Adj q.1 v →
      (graphWithoutEdges bad).Adj v q.2 → q.1 ≠ q.2 →
      Nat.dist (g q.1) (g v) ≠ Nat.dist (g v) (g q.2) := by
      intro v; fin_cases v <;> decide)
    (hginj : ∀ q : Fin n × Fin n, g q.1 = g q.2 → q.1 = q.2 := by decide) :
    ∃ f : Fin n → ℕ, IsTotalDiffVertexLabeling G k f ∧ Function.Injective f := by
  let e : Fin n ≃ Fin n := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp)
  have hmem := allNonAdj_mem hbad
  let φ : G →g graphWithoutEdges bad := ⟨e.symm, fun {x y} hxy ↦ by
    have h1' : p (e.symm x) = x := e.apply_symm_apply x
    have h2' : p (e.symm y) = y := e.apply_symm_apply y
    have hG : G.Adj (p (e.symm x)) (p (e.symm y)) := h1'.symm ▸ h2'.symm ▸ hxy
    exact ⟨e.symm.injective.ne hxy.ne, fun hm ↦ hmem _ hm hG, fun hm ↦ hmem _ hm hG.symm⟩⟩
  have hg : IsTotalDiffVertexLabeling (graphWithoutEdges bad) k₀ g :=
    isTotalDiffVertexLabeling_iff_dist_ne.mpr
      ⟨h1, fun u v huv ↦ h2 (u, v) huv, fun u v w h1' h2' huw ↦ h3 v (u, w) h1' h2' huw⟩
  exact ⟨g ∘ e.symm, (hg.mono hk).comp_injective_hom φ e.symm.injective,
    Function.Injective.comp (fun i j hij ↦ hginj (i, j) hij) e.symm.injective⟩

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

private lemma deg_four_in_six_mem_of_adj {V : Type*} {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsTotalDiffVertexLabeling G 6 f) {c x₁ x₂ x₃ x₄ : V}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄)
    (hc1 : G.Adj c x₁) (hc2 : G.Adj c x₂) (hc3 : G.Adj c x₃) (hc4 : G.Adj c x₄) :
    f c = 1 ∨ f c = 5 ∨ f c = 6 := by
  have hf' := isTotalDiffVertexLabeling_iff_dist_ne.mp hf
  have hfc := Set.mem_Icc.mp (hf'.1 c); have hx1 := Set.mem_Icc.mp (hf'.1 x₁)
  have hx2 := Set.mem_Icc.mp (hf'.1 x₂); have hx3 := Set.mem_Icc.mp (hf'.1 x₃)
  have hx4 := Set.mem_Icc.mp (hf'.1 x₄)
  have sw : ∀ {a b c}, G.Adj a b → G.Adj b c → a ≠ c → f a ≠ f c := tdl_sandwich_ne hf
  have n12 := sw hc1.symm hc2 h12; have n13 := sw hc1.symm hc3 h13
  have n14 := sw hc1.symm hc4 h14; have n23 := sw hc2.symm hc3 h23
  have n24 := sw hc2.symm hc4 h24; have n34 := sw hc3.symm hc4 h34
  have e1 := hf'.2.1 hc1; have e2 := hf'.2.1 hc2; have e3 := hf'.2.1 hc3; have e4 := hf'.2.1 hc4
  have st : ∀ {a b c}, G.Adj a b → G.Adj b c → a ≠ c → f a + f c ≠ 2 * f b := tdl_staircase_ne hf
  have s12 := st hc1.symm hc2 h12; have s13 := st hc1.symm hc3 h13
  have s14 := st hc1.symm hc4 h14; have s23 := st hc2.symm hc3 h23
  have s24 := st hc2.symm hc4 h24; have s34 := st hc3.symm hc4 h34; clear sw st
  generalize f c = cc, f x₁ = cx1, f x₂ = cx2, f x₃ = cx3, f x₄ = cx4 at *
  rcases (show cc = 1 ∨ cc = 2 ∨ cc = 3 ∨ cc = 4 ∨ cc = 5 ∨ cc = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma injective_vec4 {α : Type*} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Function.Injective ![a, b, c, d] := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all

private lemma injective_vec5 {α : Type*} {a b c d e : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d)
    (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    Function.Injective ![a, b, c, d, e] := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all

private lemma injective_vec6 {α : Type*} {a b c d e f : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    Function.Injective ![a, b, c, d, e, f] := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all

private lemma inj5_swap34 {α : Type*} {x₀ x₁ x₂ x₃ x₄ : α}
    (h : Function.Injective ![x₀, x₁, x₂, x₃, x₄]) :
    Function.Injective ![x₀, x₁, x₂, x₄, x₃] :=
  (show ![x₀, x₁, x₂, x₄, x₃] = ![x₀, x₁, x₂, x₃, x₄] ∘ Equiv.swap 3 4 from
    funext fun i ↦ by fin_cases i <;> rfl) ▸ h.comp (Equiv.injective _)

private lemma inj6_comp {α : Type*} (σ : Equiv.Perm (Fin 6)) {p q : Fin 6 → α}
    (hq : Function.Injective q) (hpq : p = q ∘ σ := by ext i; fin_cases i <;> rfl) :
    Function.Injective p := hpq ▸ hq.comp σ.injective

private lemma not_four_clique_tdl_le_seven {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : k ≤ 7)
    {f : V → ℕ} (hf : IsTotalDiffVertexLabeling G k f) {a b c d : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d)
    (hbc : G.Adj b c) (hbd : G.Adj b d) (hcd : G.Adj c d) : False := by
  classical
  have hcl : G.IsClique (({a, b, c, d} : Finset V) : Set V) := fun s hs t ht hst ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hs ht
    rcases hs with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl
    all_goals first | exact (hst rfl).elim | exact hab | exact hab.symm | exact hac |
      exact hac.symm | exact had | exact had.symm | exact hbc | exact hbc.symm | exact hbd |
      exact hbd.symm | exact hcd | exact hcd.symm
  have hle := minWellSpacedMax_le_of_isClique hf hcl
  have hc4 : ({a, b, c, d} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab.ne, hac.ne, had.ne]),
      Finset.card_insert_of_notMem (by simp [hbc.ne, hbd.ne]), Finset.card_pair hcd.ne]
  rw [hc4, minWellSpacedMax_four] at hle; omega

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

private lemma not_H5_sub_tdl_six {V : Type*} {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsTotalDiffVertexLabeling G 6 f) {a b x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hab : G.Adj a b) (hax : G.Adj a x) (hay : G.Adj a y) (haz : G.Adj a z)
    (hbx : G.Adj b x) (hby : G.Adj b y) (hbz : G.Adj b z) : False := by
  have ha_mem := deg_four_in_six_mem_of_adj hf hbx.ne hby.ne hbz.ne hxy hxz hyz hab hax hay haz
  have hb_mem :=
    deg_four_in_six_mem_of_adj hf hax.ne hay.ne haz.ne hxy hxz hyz hab.symm hbx hby hbz
  have hf' := isTotalDiffVertexLabeling_iff_dist_ne.mp hf
  have hfa := Set.mem_Icc.mp (hf'.1 a); have hfb := Set.mem_Icc.mp (hf'.1 b)
  have hfx := Set.mem_Icc.mp (hf'.1 x); have hfy := Set.mem_Icc.mp (hf'.1 y)
  have hfz := Set.mem_Icc.mp (hf'.1 z)
  have eab := hf'.2.1 hab; have eax := hf'.2.1 hax; have eay := hf'.2.1 hay
  have eaz := hf'.2.1 haz; have ebx := hf'.2.1 hbx; have eby := hf'.2.1 hby
  have ebz := hf'.2.1 hbz
  have nxy := tdl_sandwich_ne hf hax.symm hay hxy; have nxz := tdl_sandwich_ne hf hax.symm haz hxz
  have nyz := tdl_sandwich_ne hf hay.symm haz hyz
  have st : ∀ {u v w}, G.Adj u v → G.Adj v w → u ≠ w → f u + f w ≠ 2 * f v := tdl_staircase_ne hf
  have s1 := st hab.symm hax hbx.ne; have s2 := st hab.symm hay hby.ne
  have s3 := st hab.symm haz hbz.ne; have s4 := st hax.symm hay hxy
  have s5 := st hax.symm haz hxz; have s6 := st hay.symm haz hyz
  have s7 := st hab hbx hax.ne; have s8 := st hab hby hay.ne; have s9 := st hab hbz haz.ne
  have s10 := st hbx.symm hby hxy; have s11 := st hbx.symm hbz hxz
  have s12 := st hby.symm hbz hyz; clear st
  generalize f a = ca, f b = cb, f x = cx, f y = cy, f z = cz at *
  rcases ha_mem with rfl | rfl | rfl <;> rcases hb_mem with rfl | rfl | rfl <;> omega

private lemma not_H5b_sub_tdl_six {V : Type*} {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsTotalDiffVertexLabeling G 6 f) {u a₁ a₂ b₁ b₂ : V}
    (ha12 : a₁ ≠ a₂) (hb12 : b₁ ≠ b₂)
    (hua1 : G.Adj u a₁) (hua2 : G.Adj u a₂) (hub1 : G.Adj u b₁) (hub2 : G.Adj u b₂)
    (ha1b1 : G.Adj a₁ b₁) (ha1b2 : G.Adj a₁ b₂) (ha2b1 : G.Adj a₂ b₁) (ha2b2 : G.Adj a₂ b₂) :
    False := by
  have hu_mem := deg_four_in_six_mem_of_adj hf ha12 ha1b1.ne ha1b2.ne ha2b1.ne ha2b2.ne hb12
    hua1 hua2 hub1 hub2
  have hf' := isTotalDiffVertexLabeling_iff_dist_ne.mp hf
  have hfu := Set.mem_Icc.mp (hf'.1 u); have hfa1 := Set.mem_Icc.mp (hf'.1 a₁)
  have hfa2 := Set.mem_Icc.mp (hf'.1 a₂); have hfb1 := Set.mem_Icc.mp (hf'.1 b₁)
  have hfb2 := Set.mem_Icc.mp (hf'.1 b₂)
  have na := tdl_sandwich_ne hf hua1.symm hua2 ha12
  have nb := tdl_sandwich_ne hf hub1.symm hub2 hb12
  have e1 := hf'.2.1 hua1; have e2 := hf'.2.1 hua2; have e3 := hf'.2.1 hub1
  have e4 := hf'.2.1 hub2; have e5 := hf'.2.1 ha1b1; have e6 := hf'.2.1 ha1b2
  have e7 := hf'.2.1 ha2b1; have e8 := hf'.2.1 ha2b2
  have st : ∀ {a b c}, G.Adj a b → G.Adj b c → a ≠ c → f a + f c ≠ 2 * f b := tdl_staircase_ne hf
  have s1 := st hua1.symm hua2 ha12; have s2 := st hua1.symm hub1 ha1b1.ne
  have s3 := st hua1.symm hub2 ha1b2.ne; have s4 := st hua2.symm hub1 ha2b1.ne
  have s5 := st hua2.symm hub2 ha2b2.ne; have s6 := st hub1.symm hub2 hb12
  have s7 := st hua1 ha1b1 hub1.ne; have s8 := st hua1 ha1b2 hub2.ne
  have s9 := st ha1b1.symm ha1b2 hb12; have s10 := st hua2 ha2b1 hub1.ne
  have s11 := st hua2 ha2b2 hub2.ne; have s12 := st ha2b1.symm ha2b2 hb12
  have s13 := st hub1 ha1b1.symm hua1.ne; have s14 := st hub1 ha2b1.symm hua2.ne
  have s15 := st ha1b1 ha2b1.symm ha12; have s16 := st hub2 ha1b2.symm hua1.ne
  have s17 := st hub2 ha2b2.symm hua2.ne; have s18 := st ha1b2 ha2b2.symm ha12
  clear st
  generalize f u = cu, f a₁ = ca₁, f a₂ = ca₂, f b₁ = cb₁, f b₂ = cb₂ at *
  rcases hu_mem with rfl | rfl | rfl <;>
    rcases (show ca₁ = 1 ∨ ca₁ = 2 ∨ ca₁ = 3 ∨ ca₁ = 4 ∨ ca₁ = 5 ∨ ca₁ = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma degree_add_le_card_sub_two {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u w : Fin n} (huw : u ≠ w) (hnadj : ¬ G.Adj u w)
    (hdisj : Disjoint (G.neighborFinset u) (G.neighborFinset w)) :
    G.degree u + G.degree w ≤ n - 2 := by
  have hsub : G.neighborFinset u ∪ G.neighborFinset w ⊆ Finset.univ \ {u, w} := fun z hz ↦ by
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; refine ⟨Finset.mem_univ z, ?_⟩
    rcases Finset.mem_union.mp hz with hzu | hzw
    · rw [mem_neighborFinset] at hzu; rintro (rfl | rfl); exacts [hzu.ne rfl, hnadj hzu]
    · rw [mem_neighborFinset] at hzw; rintro (rfl | rfl); exacts [hnadj hzw.symm, hzw.ne rfl]
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← Finset.card_union_of_disjoint hdisj]
  exact (Finset.card_le_card hsub).trans_eq (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_pair huw])

end Helpers

/-! ### 2. Template Graph Labelings and Structural Case Elimination -/

section Templates

private lemma isSaturable_fin_four {k : ℕ} (hk : 4 ≤ k) {G : SimpleGraph (Fin 4)}
    [DecidableRel G.Adj] (u w : Fin 4) (huw : u ≠ w) (hnadj : ¬ G.Adj u w)
    (hdisj : Disjoint (G.neighborFinset u) (G.neighborFinset w))
    (hdu : 1 ≤ G.degree u) (hdw : 1 ≤ G.degree w) :
    ∃ f : Fin 4 → ℕ, IsTotalDiffVertexLabeling G k f ∧ Function.Injective f := by
  have hcard_sum := degree_add_le_card_sub_two G huw hnadj hdisj
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show (G.neighborFinset u).card = 1 by
    rw [card_neighborFinset_eq_degree]; omega)
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (show (G.neighborFinset w).card = 1 by
    rw [card_neighborFinset_eq_degree]; omega)
  have hux : G.Adj u x := (mem_neighborFinset G u x).mp (by rw [hx]; simp)
  have hwy : G.Adj w y := (mem_neighborFinset G w y).mp (by rw [hy]; simp)
  have hxy : x ≠ y := fun h ↦ Finset.disjoint_left.mp hdisj
    (hx ▸ Finset.mem_singleton_self x) (hy ▸ h ▸ Finset.mem_singleton_self y)
  have hp_inj := injective_vec4 huw hux.ne (fun h ↦ hnadj (h ▸ hwy).symm)
    (fun h ↦ hnadj (h.symm ▸ hux)) hwy.ne hxy
  have hnu : ∀ z, G.Adj u z → z = x := fun z hz ↦
    Finset.mem_singleton.mp (hx ▸ (mem_neighborFinset G u z).mpr hz)
  have hnw : ∀ z, G.Adj w z → z = y := fun z hz ↦
    Finset.mem_singleton.mp (hy ▸ (mem_neighborFinset G w z).mpr hz)
  exact satFin hk [(0, 1), (0, 3), (1, 2)] ![4, 2, 1, 3] ![u, w, x, y] hp_inj
    ⟨hnadj, fun h ↦ hxy (hnu y h).symm, fun h ↦ hxy (hnw x h), trivial⟩

private lemma isSaturable_fin_five {k : ℕ} (hk5 : 5 ≤ k) {G : SimpleGraph (Fin 5)}
    [DecidableRel G.Adj] {f : Fin 5 → ℕ} (hf : IsTotalDiffVertexLabeling G k f)
    (u w : Fin 5) (huw : u ≠ w) (hnadj : ¬ G.Adj u w)
    (hdisj : Disjoint (G.neighborFinset u) (G.neighborFinset w))
    (hdu : 1 ≤ G.degree u) (hd_le : G.degree u ≤ G.degree w) :
    ∃ g : Fin 5 → ℕ, IsTotalDiffVertexLabeling G k g ∧ Function.Injective g := by
  have hcard_sum := degree_add_le_card_sub_two G huw hnadj hdisj
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show (G.neighborFinset u).card = 1 by
    rw [card_neighborFinset_eq_degree]; omega)
  have hux : G.Adj u x := (mem_neighborFinset G u x).mp (by rw [hx]; simp)
  have hnu : ∀ z, G.Adj u z → z = x := fun z hz ↦
    Finset.mem_singleton.mp (hx ▸ (mem_neighborFinset G u z).mpr hz)
  have hx_ne_w : x ≠ w := fun h ↦ hnadj (h ▸ hux)
  have hrest_card : (Finset.univ \ ({u, w, x} : Finset (Fin 5))).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem (by simp [huw, hux.ne]),
      Finset.card_insert_of_notMem (by simp [hx_ne_w.symm]), Finset.card_singleton]
  obtain ⟨y, z, hyz, hrest_eq⟩ := Finset.card_eq_two.mp hrest_card
  have hy_mem : y ∈ Finset.univ \ ({u, w, x} : Finset (Fin 5)) := by rw [hrest_eq]; simp
  have hz_mem : z ∈ Finset.univ \ ({u, w, x} : Finset (Fin 5)) := by rw [hrest_eq]; simp
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    not_or, true_and] at hy_mem hz_mem
  have hnot_uy : ¬ G.Adj u y := fun h ↦ hy_mem.2.2 (hnu y h)
  have hnot_uz : ¬ G.Adj u z := fun h ↦ hz_mem.2.2 (hnu z h)
  have hnot_wx : ¬ G.Adj w x := fun h ↦ Finset.disjoint_left.mp hdisj
    (hx ▸ Finset.mem_singleton_self x) ((mem_neighborFinset G w x).mpr h)
  have hp0 : Function.Injective ![u, w, x, y, z] := injective_vec5 huw hux.ne
    (Ne.symm hy_mem.1) (Ne.symm hz_mem.1) hx_ne_w.symm (Ne.symm hy_mem.2.1) (Ne.symm hz_mem.2.1)
    (Ne.symm hy_mem.2.2) (Ne.symm hz_mem.2.2) hyz
  have hpinj : ∀ {y' z' : Fin 5},
      (y' = y ∧ z' = z ∨ y' = z ∧ z' = y) → Function.Injective ![u, w, x, y', z'] := by
    rintro y' z' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [hp0, inj5_swap34 hp0]
  rcases eq_or_lt_of_le hk5 with rfl | hlt5
  · have hcase : ∀ {y' z' : Fin 5}, (y' = y ∧ z' = z ∨ y' = z ∧ z' = y) →
        (¬ G.Adj w y' ∨ ¬ G.Adj x y') →
        ∃ g : Fin 5 → ℕ, IsTotalDiffVertexLabeling G 5 g ∧ Function.Injective g := by
      intro y' z' hord hb
      have h03 : ¬ G.Adj u y' := by rcases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have h04 : ¬ G.Adj u z' := by rcases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      rcases hb with hnwy' | hnxy'
      exacts [satFin le_rfl [(0, 1), (0, 3), (0, 4), (1, 2), (1, 3)] ![2, 3, 5, 4, 1]
          ![u, w, x, y', z'] (hpinj hord) ⟨hnadj, h03, h04, hnot_wx, hnwy', trivial⟩,
        satFin le_rfl [(0, 1), (0, 3), (0, 4), (1, 2), (2, 3)] ![1, 2, 4, 3, 5]
          ![u, w, x, y', z'] (hpinj hord) ⟨hnadj, h03, h04, hnot_wx, hnxy', trivial⟩]
    by_cases hwy : G.Adj w y
    · by_cases hwz : G.Adj w z
      · by_cases hxy_adj : G.Adj x y
        · by_cases hxz_adj : G.Adj x z
          · by_cases hyz_adj : G.Adj y z
            · exact (not_diamond_sub_tdl_five hf hx_ne_w.symm hyz hwy hwz hxy_adj
                hxz_adj hyz_adj).elim
            · exact satFin le_rfl [(0, 1), (0, 3), (0, 4), (1, 2), (3, 4)] ![2, 4, 5, 1, 3]
                ![u, w, x, y, z] hp0 ⟨hnadj, hnot_uy, hnot_uz, hnot_wx, hyz_adj, trivial⟩
          · exact hcase (Or.inr ⟨rfl, rfl⟩) (Or.inr hxz_adj)
        · exact hcase (Or.inl ⟨rfl, rfl⟩) (Or.inr hxy_adj)
      · exact hcase (Or.inr ⟨rfl, rfl⟩) (Or.inl hwz)
    · exact hcase (Or.inl ⟨rfl, rfl⟩) (Or.inl hwy)
  · exact satFin hlt5 [(0, 1), (0, 3), (0, 4), (1, 2)] ![1, 3, 6, 2, 5] ![u, w, x, y, z] hp0
      ⟨hnadj, hnot_uy, hnot_uz, hnot_wx, trivial⟩

private lemma isSaturable_fin_six_two_two {k : ℕ} (hk6 : 6 ≤ k) {G : SimpleGraph (Fin 6)}
    [DecidableRel G.Adj] {f : Fin 6 → ℕ} (hf : IsTotalDiffVertexLabeling G k f)
    (u w : Fin 6) (huw : u ≠ w) (hnadj : ¬ G.Adj u w)
    (hdisj : Disjoint (G.neighborFinset u) (G.neighborFinset w))
    (hdu : G.degree u = 2) (hdw : G.degree w = 2) :
    ∃ g : Fin 6 → ℕ, IsTotalDiffVertexLabeling G k g ∧ Function.Injective g := by
  obtain ⟨x₁, x₂, hx12, hx_eq⟩ := Finset.card_eq_two.mp (show (G.neighborFinset u).card = 2 by
    rw [card_neighborFinset_eq_degree]; exact hdu)
  obtain ⟨y₁, y₂, hy12, hy_eq⟩ := Finset.card_eq_two.mp (show (G.neighborFinset w).card = 2 by
    rw [card_neighborFinset_eq_degree]; exact hdw)
  have haux : ∀ (a b c₁ c₂ d₁ d₂ : Fin 6), a ≠ b → c₁ ≠ c₂ → d₁ ≠ d₂ →
      G.neighborFinset a = {c₁, c₂} → G.neighborFinset b = {d₁, d₂} → ¬ G.Adj a b →
      Disjoint (G.neighborFinset a) (G.neighborFinset b) →
      (¬ G.Adj c₁ c₂ ∧ ¬ G.Adj d₁ d₂) ∨ G.Adj c₁ c₂ →
      ∃ g : Fin 6 → ℕ, IsTotalDiffVertexLabeling G k g ∧ Function.Injective g := by
    intro a b c₁ c₂ d₁ d₂ hab hc12 hd12 hc_eq hd_eq hnab hdj hbranch
    have hac1 : G.Adj a c₁ := (mem_neighborFinset G a c₁).mp (by rw [hc_eq]; simp)
    have hac2 : G.Adj a c₂ := (mem_neighborFinset G a c₂).mp (by rw [hc_eq]; simp)
    have hbd1 : G.Adj b d₁ := (mem_neighborFinset G b d₁).mp (by rw [hd_eq]; simp)
    have hbd2 : G.Adj b d₂ := (mem_neighborFinset G b d₂).mp (by rw [hd_eq]; simp)
    have hdj_ne : ∀ s ∈ ({c₁, c₂} : Finset (Fin 6)), ∀ t ∈ ({d₁, d₂} : Finset (Fin 6)), s ≠ t :=
      fun s hs t ht hst ↦ Finset.disjoint_left.mp hdj (hc_eq ▸ hs) (hd_eq ▸ hst ▸ ht)
    have hc1d1 := hdj_ne c₁ (by simp) d₁ (by simp); have hc1d2 := hdj_ne c₁ (by simp) d₂ (by simp)
    have hc2d1 := hdj_ne c₂ (by simp) d₁ (by simp); have hc2d2 := hdj_ne c₂ (by simp) d₂ (by simp)
    have hp_inj := injective_vec6 hab hac1.ne hac2.ne (fun h ↦ hnab (h ▸ hbd1).symm)
      (fun h ↦ hnab (h ▸ hbd2).symm) (fun h ↦ hnab (h ▸ hac1)) (fun h ↦ hnab (h ▸ hac2))
      hbd1.ne hbd2.ne hc12 hc1d1 hc1d2 hc2d1 hc2d2 hd12
    have hna : ∀ t, G.Adj a t → t = c₁ ∨ t = c₂ := fun t ht ↦ by
      have hm := (mem_neighborFinset G a t).mpr ht; rw [hc_eq] at hm; simpa using hm
    have hnb : ∀ t, G.Adj b t → t = d₁ ∨ t = d₂ := fun t ht ↦ by
      have hm := (mem_neighborFinset G b t).mpr ht; rw [hd_eq] at hm; simpa using hm
    have hnad1 : ¬ G.Adj a d₁ := fun h ↦ (hna d₁ h).elim (hc1d1 ·.symm) (hc2d1 ·.symm)
    have hnad2 : ¬ G.Adj a d₂ := fun h ↦ (hna d₂ h).elim (hc1d2 ·.symm) (hc2d2 ·.symm)
    have hnbc1 : ¬ G.Adj b c₁ := fun h ↦ (hnb c₁ h).elim hc1d1 hc1d2
    have hnbc2 : ¬ G.Adj b c₂ := fun h ↦ (hnb c₂ h).elim hc2d1 hc2d2
    rcases le_or_gt 8 k with hk8 | hk7
    · exact satFin hk8 [(0, 1), (0, 4), (0, 5), (1, 2), (1, 3)] ![1, 5, 3, 8, 2, 7]
        ![a, b, c₁, c₂, d₁, d₂] hp_inj ⟨hnab, hnad1, hnad2, hnbc1, hnbc2, trivial⟩
    · rcases hbranch with ⟨hnc, hnd⟩ | hc_adj
      · exact satFin hk6 [(0, 1), (0, 4), (0, 5), (1, 2), (1, 3), (2, 3), (4, 5)]
          ![3, 4, 1, 2, 5, 6] ![a, b, c₁, c₂, d₁, d₂] hp_inj
          ⟨hnab, hnad1, hnad2, hnbc1, hnbc2, hnc, hnd, trivial⟩
      · have hcross : ∀ (c₁' c₂' d₁' d₂' : Fin 6),
            (c₁' = c₁ ∧ c₂' = c₂ ∨ c₁' = c₂ ∧ c₂' = c₁) →
            (d₁' = d₁ ∧ d₂' = d₂ ∨ d₁' = d₂ ∧ d₂' = d₁) → ¬ G.Adj c₂' d₂' →
            ∃ g : Fin 6 → ℕ, IsTotalDiffVertexLabeling G k g ∧ Function.Injective g := by
          intro c₁' c₂' d₁' d₂' hc_ord hd_ord hncd
          have hp' : Function.Injective ![a, b, c₁', c₂', d₁', d₂'] := by
            rcases hc_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              rcases hd_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [hp_inj, inj6_comp (Equiv.swap 4 5) hp_inj,
              inj6_comp (Equiv.swap 2 3) hp_inj,
              inj6_comp (Equiv.swap 2 3 * Equiv.swap 4 5) hp_inj]
          have ha4 : ¬ G.Adj a d₁' := by rcases hd_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have ha5 : ¬ G.Adj a d₂' := by rcases hd_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have hb2 : ¬ G.Adj b c₁' := by rcases hc_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have hb3 : ¬ G.Adj b c₂' := by rcases hc_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          exact satFin hk6 [(0, 1), (0, 4), (0, 5), (1, 2), (1, 3), (3, 5)] ![2, 3, 6, 5, 1, 4]
            ![a, b, c₁', c₂', d₁', d₂'] hp' ⟨hnab, ha4, ha5, hb2, hb3, hncd, trivial⟩
        by_cases h11 : G.Adj c₁ d₁
        · by_cases h12' : G.Adj c₁ d₂
          · by_cases h21 : G.Adj c₂ d₁
            · by_cases h22 : G.Adj c₂ d₂
              · rcases eq_or_lt_of_le hk6 with rfl | hk7'
                · exact (not_H5_sub_tdl_six hf (fun h ↦ hnab (h ▸ hbd1).symm)
                    (fun h ↦ hnab (h ▸ hbd2).symm) hd12 hc_adj hac1.symm h11 h12'
                    hac2.symm h21 h22).elim
                · obtain rfl : k = 7 := by omega
                  by_cases hd_adj : G.Adj d₁ d₂
                  · exact (not_four_clique_tdl_le_seven (by omega) hf hc_adj h11 h12'
                      h21 h22 hd_adj).elim
                  · exact satFin le_rfl [(0, 1), (0, 4), (0, 5), (1, 2), (1, 3), (4, 5)]
                      ![1, 5, 6, 7, 2, 4] ![a, b, c₁, c₂, d₁, d₂] hp_inj
                      ⟨hnab, hnad1, hnad2, hnbc1, hnbc2, hd_adj, trivial⟩
              · exact hcross c₁ c₂ d₁ d₂ (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) h22
            · exact hcross c₁ c₂ d₂ d₁ (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) h21
          · exact hcross c₂ c₁ d₁ d₂ (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) h12'
        · exact hcross c₂ c₁ d₂ d₁ (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) h11
  by_cases hxadj : G.Adj x₁ x₂
  · exact haux u w x₁ x₂ y₁ y₂ huw hx12 hy12 hx_eq hy_eq hnadj hdisj (Or.inr hxadj)
  · by_cases hyadj : G.Adj y₁ y₂
    · exact haux w u y₁ y₂ x₁ x₂ huw.symm hy12 hx12 hy_eq hx_eq (fun h ↦ hnadj h.symm)
        hdisj.symm (Or.inr hyadj)
    · exact haux u w x₁ x₂ y₁ y₂ huw hx12 hy12 hx_eq hy_eq hnadj hdisj (Or.inl ⟨hxadj, hyadj⟩)

private lemma isSaturable_fin_six_one_le_two {k : ℕ} (hk6 : 6 ≤ k) {G : SimpleGraph (Fin 6)}
    [DecidableRel G.Adj] {f : Fin 6 → ℕ} (hf : IsTotalDiffVertexLabeling G k f)
    (u w x : Fin 6) (huw : u ≠ w) (hnadj : ¬ G.Adj u w) (hx_eq : G.neighborFinset u = {x})
    (hdisj : Disjoint (G.neighborFinset u) (G.neighborFinset w)) (hdw : G.degree w ≤ 2) :
    ∃ g : Fin 6 → ℕ, IsTotalDiffVertexLabeling G k g ∧ Function.Injective g := by
  have hux : G.Adj u x := (mem_neighborFinset G u x).mp (by rw [hx_eq]; simp)
  have hnu : ∀ t, G.Adj u t → t = x := fun t ht ↦
    Finset.mem_singleton.mp (hx_eq ▸ (mem_neighborFinset G u t).mpr ht)
  have hx_ne_w : x ≠ w := fun h ↦ hnadj (h ▸ hux)
  have hnot_wx : ¬ G.Adj w x := fun h ↦ Finset.disjoint_left.mp hdisj
    (hx_eq ▸ Finset.mem_singleton_self x) ((mem_neighborFinset G w x).mpr h)
  let R : Finset (Fin 6) := Finset.univ \ {u, w, x}
  have hR_card : R.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem (by simp [huw, hux.ne]),
      Finset.card_insert_of_notMem (by simp [hx_ne_w.symm]), Finset.card_singleton]
  obtain ⟨a, b, c, hab, hac, hbc, hR_eq⟩ := Finset.card_eq_three.mp hR_card
  have htri_eq : ∀ {s t r : Fin 6}, ({s, t, r} : Finset (Fin 6)) = {a, b, c} →
      ({s, t, r} : Finset (Fin 6)) = R := fun h ↦ h.trans hR_eq.symm
  have hex_non_w : ∃ y₁ y₂ z : Fin 6, y₁ ≠ y₂ ∧ y₁ ≠ z ∧ y₂ ≠ z ∧
      ({y₁, y₂, z} : Finset (Fin 6)) = R ∧ ¬ G.Adj w z := by
    by_cases hwa : G.Adj w a
    · by_cases hwb : G.Adj w b
      · refine ⟨a, b, c, hab, hac, hbc, hR_eq.symm, fun hwc ↦ ?_⟩
        have hc3 : 3 ≤ (G.neighborFinset w).card := by
          have h3 : ({a, b, c} : Finset (Fin 6)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
          refine h3 ▸ Finset.card_le_card fun t ht ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rw [mem_neighborFinset]
          rcases ht with rfl | rfl | rfl <;> assumption
        rw [card_neighborFinset_eq_degree] at hc3; omega
      · exact ⟨a, c, b, hac, hab, hbc.symm, htri_eq (by ext; simp; tauto), hwb⟩
    · exact ⟨b, c, a, hbc, hab.symm, hac.symm, htri_eq (by ext; simp; tauto), hwa⟩
  obtain ⟨y₁, y₂, z, hy12, hy1z, hy2z, hyR, hnwz⟩ := hex_non_w
  have hmemR : ∀ t ∈ ({y₁, y₂, z} : Finset (Fin 6)), t ≠ u ∧ t ≠ w ∧ t ≠ x := fun t ht ↦ by
    rw [hyR, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ht
    push Not at ht; exact ht.2
  have hmk : ∀ (p₁ p₂ q : Fin 6), ({p₁, p₂, q} : Finset (Fin 6)) = {y₁, y₂, z} →
      p₁ ≠ p₂ → p₁ ≠ q → p₂ ≠ q → Function.Injective ![u, w, x, p₁, p₂, q] ∧
        ¬ G.Adj u p₁ ∧ ¬ G.Adj u p₂ ∧ ¬ G.Adj u q := by
    intro p₁ p₂ q hp_eq hp12 hp1q hp2q
    have hp1 := hmemR p₁ (by rw [← hp_eq]; simp); have hp2 := hmemR p₂ (by rw [← hp_eq]; simp)
    have hq := hmemR q (by rw [← hp_eq]; simp)
    exact ⟨injective_vec6 huw hux.ne hp1.1.symm hp2.1.symm hq.1.symm hx_ne_w.symm
      hp1.2.1.symm hp2.2.1.symm hq.2.1.symm hp1.2.2.symm hp2.2.2.symm hq.2.2.symm hp12 hp1q hp2q,
      fun h ↦ hp1.2.2 (hnu p₁ h), fun h ↦ hp2.2.2 (hnu p₂ h), fun h ↦ hq.2.2 (hnu q h)⟩
  obtain ⟨hp_inj0, h03_0, h04_0, h05_0⟩ := hmk y₁ y₂ z rfl hy12 hy1z hy2z
  rcases le_or_gt 8 k with hk8 | hk7
  · exact satFin hk8 [(0, 1), (0, 3), (0, 4), (0, 5), (1, 2), (1, 5)] ![1, 5, 3, 2, 7, 8]
      ![u, w, x, y₁, y₂, z] hp_inj0 ⟨hnadj, h03_0, h04_0, h05_0, hnot_wx, hnwz, trivial⟩
  · have hcore : ∀ (p₁ p₂ q : Fin 6), ({p₁, p₂, q} : Finset (Fin 6)) = {y₁, y₂, z} →
        p₁ ≠ p₂ → p₁ ≠ q → p₂ ≠ q → ¬ G.Adj w q →
        (¬ G.Adj p₂ q ∨ ¬ G.Adj p₁ p₂ ∨ ¬ G.Adj x p₂) →
        ∃ g : Fin 6 → ℕ, IsTotalDiffVertexLabeling G k g ∧ Function.Injective g := by
      intro p₁ p₂ q hp_eq hp12 hp1q hp2q hnwq hbranch
      obtain ⟨hp_inj, h03, h04, h05⟩ := hmk p₁ p₂ q hp_eq hp12 hp1q hp2q
      rcases hbranch with hnp2q | hnp12 | hnxp2
      exacts [satFin hk6 [(0, 1), (0, 3), (0, 4), (0, 5), (1, 2), (1, 5), (4, 5)]
          ![2, 3, 6, 1, 4, 5] ![u, w, x, p₁, p₂, q] hp_inj
          ⟨hnadj, h03, h04, h05, hnot_wx, hnwq, hnp2q, trivial⟩,
        satFin hk6 [(0, 1), (0, 3), (0, 4), (0, 5), (1, 2), (1, 5), (3, 4)]
          ![2, 3, 6, 4, 5, 1] ![u, w, x, p₁, p₂, q] hp_inj
          ⟨hnadj, h03, h04, h05, hnot_wx, hnwq, hnp12, trivial⟩,
        satFin hk6 [(0, 1), (0, 3), (0, 4), (0, 5), (1, 2), (1, 5), (2, 4)]
          ![2, 3, 5, 1, 4, 6] ![u, w, x, p₁, p₂, q] hp_inj
          ⟨hnadj, h03, h04, h05, hnot_wx, hnwq, hnxp2, trivial⟩]
    by_cases h2z : G.Adj y₂ z
    · by_cases h1z : G.Adj y₁ z
      · by_cases h12 : G.Adj y₁ y₂
        · by_cases hx1 : G.Adj x y₁
          · by_cases hx2 : G.Adj x y₂
            · have hnxz : ¬ G.Adj x z := fun hxz ↦
                not_four_clique_tdl_le_seven (by omega) hf hx1 hx2 hxz h12 h1z h2z
              rcases eq_or_lt_of_le hk6 with rfl | hk7'
              · by_cases hw1 : G.Adj w y₁
                · by_cases hw2 : G.Adj w y₂
                  · have hz_mem := hmemR z (by simp)
                    exact (not_H5_sub_tdl_six hf hx_ne_w.symm hz_mem.2.1.symm hz_mem.2.2.symm
                      h12 hw1.symm hx1.symm h1z hw2.symm hx2.symm h2z).elim
                  · exact hcore y₁ z y₂ (by ext; simp; tauto) hy1z hy12 hy2z.symm hw2
                      (Or.inr (Or.inr hnxz))
                · exact hcore y₂ z y₁ (by ext; simp; tauto) hy2z hy12.symm hy1z.symm hw1
                    (Or.inr (Or.inr hnxz))
              · obtain rfl : k = 7 := by omega
                exact satFin le_rfl [(0, 1), (0, 3), (0, 4), (0, 5), (1, 2), (1, 5), (2, 5)]
                  ![1, 3, 5, 2, 7, 6] ![u, w, x, y₁, y₂, z] hp_inj0
                  ⟨hnadj, h03_0, h04_0, h05_0, hnot_wx, hnwz, hnxz, trivial⟩
            · exact hcore y₁ y₂ z rfl hy12 hy1z hy2z hnwz (Or.inr (Or.inr hx2))
          · exact hcore y₂ y₁ z (by ext; simp; tauto)
              hy12.symm hy2z hy1z hnwz (Or.inr (Or.inr hx1))
        · exact hcore y₁ y₂ z rfl hy12 hy1z hy2z hnwz (Or.inr (Or.inl h12))
      · exact hcore y₂ y₁ z (by ext; simp; tauto) hy12.symm hy2z hy1z hnwz (Or.inl h1z)
    · exact hcore y₁ y₂ z rfl hy12 hy1z hy2z hnwz (Or.inl h2z)

private lemma isSaturable_fin_six_one_three {k : ℕ} (hk6 : 6 ≤ k) {G : SimpleGraph (Fin 6)}
    [DecidableRel G.Adj] {f : Fin 6 → ℕ} (hf : IsTotalDiffVertexLabeling G k f)
    (u w : Fin 6) (huw : u ≠ w) (hnadj : ¬ G.Adj u w)
    (hdisj : Disjoint (G.neighborFinset u) (G.neighborFinset w))
    (hdu : G.degree u = 1) (hdw : G.degree w = 3) :
    ∃ g : Fin 6 → ℕ, IsTotalDiffVertexLabeling G k g ∧ Function.Injective g := by
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp (show (G.neighborFinset u).card = 1 by
    rw [card_neighborFinset_eq_degree]; exact hdu)
  obtain ⟨a, b, c, hab, hac, hbc, hwy_eq⟩ := Finset.card_eq_three.mp
    (show (G.neighborFinset w).card = 3 by rw [card_neighborFinset_eq_degree]; exact hdw)
  have hux : G.Adj u x := (mem_neighborFinset G u x).mp (by rw [hx_eq]; simp)
  have hnu : ∀ t, G.Adj u t → t = x := fun t ht ↦
    Finset.mem_singleton.mp (hx_eq ▸ (mem_neighborFinset G u t).mpr ht)
  have hx_ne_w : x ≠ w := fun h ↦ hnadj (h ▸ hux)
  have hnot_wx : ¬ G.Adj w x := fun h ↦ Finset.disjoint_left.mp hdisj
    (hx_eq ▸ Finset.mem_singleton_self x) ((mem_neighborFinset G w x).mpr h)
  have hmem : ∀ t ∈ ({a, b, c} : Finset (Fin 6)),
      G.Adj w t ∧ x ≠ t ∧ u ≠ t ∧ ¬ G.Adj u t := by
    intro t ht
    have hwt : G.Adj w t := (mem_neighborFinset G w t).mp (hwy_eq ▸ ht)
    have hxt : x ≠ t := fun h ↦ Finset.disjoint_left.mp hdisj
      (hx_eq ▸ Finset.mem_singleton_self x) (hwy_eq ▸ h ▸ ht)
    have hut : u ≠ t := fun h ↦ hnadj (h ▸ hwt).symm
    exact ⟨hwt, hxt, hut, fun h ↦ hxt (hnu t h).symm⟩
  obtain ⟨hwa, hxa, hua, hnua⟩ := hmem a (by simp)
  obtain ⟨hwb, hxb, hub, hnub⟩ := hmem b (by simp)
  obtain ⟨hwc, hxc, huc, hnuc⟩ := hmem c (by simp)
  rcases le_or_gt 8 k with hk8 | hk7
  · exact satFin hk8 [(0, 1), (0, 3), (0, 4), (0, 5), (1, 2)] ![2, 5, 3, 1, 7, 8]
      ![u, w, x, a, b, c] (injective_vec6 huw hux.ne hua hub huc hx_ne_w.symm hwa.ne hwb.ne
        hwc.ne hxa hxb hxc hab hac hbc) ⟨hnadj, hnua, hnub, hnuc, hnot_wx, trivial⟩
  · have hstep : ∀ (p₁ p₂ p₃ : Fin 6), ({p₁, p₂, p₃} : Finset (Fin 6)) = {a, b, c} →
        p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → ¬ G.Adj p₂ p₃ →
        ∃ g : Fin 6 → ℕ, IsTotalDiffVertexLabeling G k g ∧ Function.Injective g := by
      intro p₁ p₂ p₃ hp_eq hp12 hp13 hp23 hn23
      obtain ⟨hwp1, hxp1, hup1, hnup1⟩ := hmem p₁ (by rw [← hp_eq]; simp)
      obtain ⟨hwp2, hxp2, hup2, hnup2⟩ := hmem p₂ (by rw [← hp_eq]; simp)
      obtain ⟨hwp3, hxp3, hup3, hnup3⟩ := hmem p₃ (by rw [← hp_eq]; simp)
      have hpinj := injective_vec6 huw hux.ne hup1 hup2 hup3 hx_ne_w.symm hwp1.ne hwp2.ne hwp3.ne
        hxp1 hxp2 hxp3 hp12 hp13 hp23
      rcases eq_or_lt_of_le hk6 with rfl | hk7'
      · have hcase_34_or_24 : ∀ (q₂ q₃ : Fin 6), (q₂ = p₂ ∧ q₃ = p₃ ∨ q₂ = p₃ ∧ q₃ = p₂) →
            (¬ G.Adj p₁ q₂ ∨ ¬ G.Adj x q₂) →
            ∃ g : Fin 6 → ℕ, IsTotalDiffVertexLabeling G 6 g ∧ Function.Injective g := by
          intro q₂ q₃ hq_ord hbranch
          have hpinj' : Function.Injective ![u, w, x, p₁, q₂, q₃] := by
            rcases hq_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [hpinj, inj6_comp (Equiv.swap 4 5) hpinj]
          have huq2 : ¬ G.Adj u q₂ := by rcases hq_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have huq3 : ¬ G.Adj u q₃ := by rcases hq_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have hnq23 : ¬ G.Adj q₂ q₃ := by
            rcases hq_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [hn23, fun h ↦ hn23 h.symm]
          rcases hbranch with hnp1q2 | hnxq2
          exacts [satFin le_rfl [(0, 1), (0, 3), (0, 4), (0, 5), (1, 2), (3, 4), (4, 5)]
              ![2, 4, 5, 1, 3, 6] ![u, w, x, p₁, q₂, q₃] hpinj'
              ⟨hnadj, hnup1, huq2, huq3, hnot_wx, hnp1q2, hnq23, trivial⟩,
            satFin le_rfl [(0, 1), (0, 3), (0, 4), (0, 5), (1, 2), (2, 4), (4, 5)]
              ![2, 4, 5, 1, 3, 6] ![u, w, x, p₁, q₂, q₃] hpinj'
              ⟨hnadj, hnup1, huq2, huq3, hnot_wx, hnxq2, hnq23, trivial⟩]
        by_cases hp12_adj : G.Adj p₁ p₂
        · by_cases hp13_adj : G.Adj p₁ p₃
          · by_cases hxp2_adj : G.Adj x p₂
            · by_cases hxp3_adj : G.Adj x p₃
              · by_cases hxp1_adj : G.Adj x p₁
                · exact (not_H5b_sub_tdl_six hf hx_ne_w.symm hp23 hwp1.symm hxp1_adj.symm
                    hp12_adj hp13_adj hwp2 hwp3 hxp2_adj hxp3_adj).elim
                · exact satFin le_rfl [(0, 1), (0, 3), (0, 4), (0, 5), (1, 2), (2, 3), (4, 5)]
                    ![3, 1, 2, 4, 5, 6] ![u, w, x, p₁, p₂, p₃] hpinj
                    ⟨hnadj, hnup1, hnup2, hnup3, hnot_wx, hxp1_adj, hn23, trivial⟩
              · exact hcase_34_or_24 p₃ p₂ (Or.inr ⟨rfl, rfl⟩) (Or.inr hxp3_adj)
            · exact hcase_34_or_24 p₂ p₃ (Or.inl ⟨rfl, rfl⟩) (Or.inr hxp2_adj)
          · exact hcase_34_or_24 p₃ p₂ (Or.inr ⟨rfl, rfl⟩) (Or.inl hp13_adj)
        · exact hcase_34_or_24 p₂ p₃ (Or.inl ⟨rfl, rfl⟩) (Or.inl hp12_adj)
      · obtain rfl : k = 7 := by omega
        exact satFin le_rfl [(0, 1), (0, 3), (0, 4), (0, 5), (1, 2), (4, 5)] ![1, 5, 6, 7, 2, 4]
          ![u, w, x, p₁, p₂, p₃] hpinj ⟨hnadj, hnup1, hnup2, hnup3, hnot_wx, hn23, trivial⟩
    by_cases hbc_adj : G.Adj b c
    · by_cases hac_adj : G.Adj a c
      · by_cases hab_adj : G.Adj a b
        · exact (not_four_clique_tdl_le_seven (by omega) hf hwa hwb hwc
            hab_adj hac_adj hbc_adj).elim
        · exact hstep c a b (by ext; simp; tauto) hac.symm hbc.symm hab hab_adj
      · exact hstep b a c (by ext; simp; tauto) hab.symm hbc hac hac_adj
    · exact hstep a b c rfl hab hac hbc hbc_adj

private lemma isSaturable_fin_six {k : ℕ} (hk6 : 6 ≤ k) {G : SimpleGraph (Fin 6)}
    [DecidableRel G.Adj] {f : Fin 6 → ℕ} (hf : IsTotalDiffVertexLabeling G k f)
    (u w : Fin 6) (huw : u ≠ w) (hnadj : ¬ G.Adj u w)
    (hdisj : Disjoint (G.neighborFinset u) (G.neighborFinset w))
    (hdu : 1 ≤ G.degree u) (hdw : 1 ≤ G.degree w) (hd_le : G.degree u ≤ G.degree w) :
    ∃ g : Fin 6 → ℕ, IsTotalDiffVertexLabeling G k g ∧ Function.Injective g := by
  have hcard_sum := degree_add_le_card_sub_two G huw hnadj hdisj
  rcases (show G.degree u = 2 ∧ G.degree w = 2 ∨ G.degree u = 1 ∧ G.degree w ≤ 2 ∨
      G.degree u = 1 ∧ G.degree w = 3 by omega) with ⟨hu2, hw2⟩ | ⟨hu1, hw2⟩ | ⟨hu1, hw3⟩
  · exact isSaturable_fin_six_two_two hk6 hf u w huw hnadj hdisj hu2 hw2
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show (G.neighborFinset u).card = 1 by
      rw [card_neighborFinset_eq_degree]; exact hu1)
    exact isSaturable_fin_six_one_le_two hk6 hf u w x huw hnadj hx hdisj hw2
  · exact isSaturable_fin_six_one_three hk6 hf u w huw hnadj hdisj hu1 hw3

private lemma exists_inj_tdl_of_le_six :
    ∀ n : ℕ, ∀ {k : ℕ}, n ≤ k → ∀ (G : SimpleGraph (Fin n)),
      (∃ f : Fin n → ℕ, IsTotalDiffVertexLabeling G k f) →
      n ≤ 6 → ∃ f : Fin n → ℕ, IsTotalDiffVertexLabeling G k f ∧ Function.Injective f
  | 0, _, _, _, ⟨f, hf⟩, _ => ⟨f, hf, fun i ↦ i.elim0⟩
  | 1, _, _, _, ⟨f, hf⟩, _ => ⟨f, hf, fun i j _ ↦ Subsingleton.elim i j⟩
  | 2, k, hnk, G, ⟨f, hf⟩, _ => by
    by_cases hinj : Function.Injective f
    · exact ⟨f, hf, hinj⟩
    · have h01 : f 0 = f 1 := by_contra fun hne ↦
        hinj fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
      have hnadj : ¬ G.Adj 0 1 := fun h ↦ (isTotalDiffVertexLabeling_iff.mp hf).2.1 h h01
      have hno : ∀ a b : Fin 2, ¬ G.Adj a b := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;>
          first | exact G.loopless.irrefl _ hab | exact hnadj hab | exact hnadj hab.symm
      refine ⟨![1, 2], isTotalDiffVertexLabeling_iff_dist_ne.mpr ⟨fun v ↦ Set.mem_Icc.mpr
          ⟨by fin_cases v <;> decide, by fin_cases v <;> dsimp <;> omega⟩,
          fun u v huv ↦ (hno u v huv).elim, fun u v _ h1 _ _ ↦ (hno u v h1).elim⟩,
        fun i j hij ↦ (by decide : ∀ p : Fin 2 × Fin 2,
          ![1, 2] p.1 = ![1, 2] p.2 → p.1 = p.2) (i, j) hij⟩
  | m + 3, k, hnk, G, ⟨f, hf⟩, hle6 => by
    classical
    by_cases hinj : Function.Injective f
    · exact ⟨f, hf, hinj⟩
    · by_cases hiso : ∃ v : Fin (m + 3), ∀ w, ¬ G.Adj v w
      · obtain ⟨v, hv⟩ := hiso
        let G' : SimpleGraph (Fin (m + 2)) :=
          { Adj := fun i j ↦ G.Adj (v.succAbove i) (v.succAbove j)
            symm.symm := fun _ _ h ↦ h.symm
            loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h⟩ }
        have hG' : IsTotalDiffVertexLabeling G' k (f ∘ v.succAbove) :=
          hf.comp_injective_hom ⟨v.succAbove, fun h ↦ h⟩ Fin.succAbove_right_injective
        obtain ⟨g', hg', hginj⟩ :=
          exists_inj_tdl_of_le_six (m + 2) (by omega) G' ⟨_, hG'⟩ (by omega)
        have hdiff : (Finset.Icc 1 k \ Finset.univ.image g').Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff_of_subset fun y hy ↦ by
              obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
              exact Finset.mem_Icc.mpr ((isTotalDiffVertexLabeling_iff.mp hg').1 j),
            Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
          simp only [Nat.card_Icc]; omega
        obtain ⟨c, hc_mem⟩ := hdiff
        rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_image] at hc_mem
        let g : Fin (m + 3) → ℕ := v.insertNth c g'
        have hne_v : ∀ {a b : Fin (m + 3)}, G.Adj a b → a ≠ v := fun h h' ↦ hv _ (h' ▸ h)
        have hg'_dist := isTotalDiffVertexLabeling_iff_dist_ne.mp hg'
        refine ⟨g, isTotalDiffVertexLabeling_iff_dist_ne.mpr ⟨fun x ↦ ?_, fun a b hab ↦ ?_,
            fun a b d h1 h2 had ↦ ?_⟩, fun x y hxy ↦ ?_⟩
        · rcases eq_or_ne x v with rfl | hxv
          · simpa [g] using hc_mem.1
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxv; simpa [g] using hg'_dist.1 j
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (hne_v hab)
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (hne_v hab.symm)
          simpa [g] using hg'_dist.2.1 (show G'.Adj i j from hab)
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (hne_v h1)
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (hne_v h1.symm)
          obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq (hne_v h2.symm)
          simpa [g] using hg'_dist.2.2 (show G'.Adj i j from h1) (show G'.Adj j l from h2)
            (fun h ↦ had (congrArg v.succAbove h))
        · rcases eq_or_ne x v with hxv | hxv <;> rcases eq_or_ne y v with hyv | hyv
          · exact hxv.trans hyv.symm
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hyv; rw [hxv] at hxy
            simp only [g, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hxy
            exact (hc_mem.2 ⟨j, Finset.mem_univ j, hxy.symm⟩).elim
          · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxv; rw [hyv] at hxy
            simp only [g, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hxy
            exact (hc_mem.2 ⟨i, Finset.mem_univ i, hxy⟩).elim
          · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxv
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hyv
            simp only [g, Fin.insertNth_apply_succAbove] at hxy
            exact congrArg v.succAbove (hginj hxy)
      · push Not at hiso
        have hdeg_pos : ∀ v : Fin (m + 3), 1 ≤ G.degree v := fun v ↦
          let ⟨w, hw⟩ := hiso v; Finset.card_pos.mpr ⟨w, (mem_neighborFinset G v w).mpr hw⟩
        have ⟨u₀, w₀, huw₀, hfuw₀⟩ : ∃ u w : Fin (m + 3), u ≠ w ∧ f u = f w := by
          by_contra h; push Not at h
          exact hinj fun u w huw ↦ by_contra fun hne ↦ h u w hne huw
        have ⟨u, w, huw, hfuw, hd_le⟩ :
            ∃ u w : Fin (m + 3), u ≠ w ∧ f u = f w ∧ G.degree u ≤ G.degree w :=
          (le_total (G.degree u₀) (G.degree w₀)).elim
            (⟨u₀, w₀, huw₀, hfuw₀, ·⟩) (⟨w₀, u₀, huw₀.symm, hfuw₀.symm, ·⟩)
        have hnadj : ¬ G.Adj u w := fun h ↦ (isTotalDiffVertexLabeling_iff.mp hf).2.1 h hfuw
        have hdisj : Disjoint (G.neighborFinset u) (G.neighborFinset w) :=
          Finset.disjoint_left.mpr fun z hzu hzw ↦
            (isTotalDiffVertexLabeling_iff.mp hf).2.2.2.1
              (hasLabelSandwich_iff.mpr ⟨u, z, w, (mem_neighborFinset G u z).mp hzu,
                ((mem_neighborFinset G w z).mp hzw).symm, huw, hfuw⟩)
        have hsum := degree_add_le_card_sub_two G huw hnadj hdisj
        have hdu := hdeg_pos u; have hdw := hdeg_pos w
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl | rfl
        · omega
        · exact isSaturable_fin_four hnk u w huw hnadj hdisj hdu hdw
        · exact isSaturable_fin_five hnk hf u w huw hnadj hdisj hdu hd_le
        · exact isSaturable_fin_six hnk hf u w huw hnadj hdisj hdu hdw hd_le

end Templates

/-! ### 3. Public Order-at-Most-Six Theorems -/

section OrderSixMain

/-- Every finite simple graph `G` with `Fintype.card V ≤ 6` admitting a proper `k`-total
difference labeling with `Fintype.card V ≤ k` admits an injective proper `k`-total difference
vertex labeling. -/
theorem exists_injective_totalDiffVertexLabeling_of_card_le_six {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcard : Fintype.card V ≤ 6) {k : ℕ} (hk : Fintype.card V ≤ k)
    (htdl : HasTotalDiffLabeling G k) :
    ∃ f : V → ℕ, IsTotalDiffVertexLabeling G k f ∧ Function.Injective f := by
  let e := Fintype.equivFin V
  let H : SimpleGraph (Fin (Fintype.card V)) :=
    { Adj := fun i j ↦ G.Adj (e.symm i) (e.symm j)
      symm.symm := fun _ _ h ↦ G.adj_symm h
      loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h⟩ }
  let iso : G ≃g H := ⟨e, fun {a b} ↦ by
    change G.Adj (e.symm (e a)) (e.symm (e b)) ↔ G.Adj a b; simp⟩
  obtain ⟨g, hg⟩ := hasTotalDiffLabeling_iff_vertex.mp htdl
  have hH : IsTotalDiffVertexLabeling H k (g ∘ e.symm) :=
    hg.comp_injective_hom iso.symm.toHom iso.symm.injective
  obtain ⟨f, hf, hinj⟩ := exists_inj_tdl_of_le_six (Fintype.card V) hk H ⟨_, hH⟩ hcard
  exact ⟨f ∘ e, hf.comp_injective_hom iso.toHom iso.injective, hinj.comp e.injective⟩

/-- Every finite simple graph `G` with `Fintype.card V ≤ 6` and
`totalDiffChromaticNumber G = (Fintype.card V : ℕ∞)` is saturable. -/
theorem isSaturable_of_card_le_six {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V ≤ 6) (hchi : totalDiffChromaticNumber G = (Fintype.card V : ℕ∞)) :
    IsSaturable G := by
  obtain ⟨f, hf, hinj⟩ := exists_injective_totalDiffVertexLabeling_of_card_le_six hcard le_rfl
    (totalDiffChromaticNumber_le_coe_iff.mp (le_of_eq hchi))
  exact isSaturable_iff.mpr ⟨f, isSaturatedLabeling_iff_injective.mpr ⟨hchi, hf, hinj⟩⟩

end OrderSixMain

end Papers.arxiv_2107_11706
