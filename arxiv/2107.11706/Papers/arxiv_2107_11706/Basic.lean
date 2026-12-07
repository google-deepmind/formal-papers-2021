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

public import PaperLib.Combinatorics.EdgeColoring.TotalColoring
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Nat.Dist

/-!
# Total Difference Labelings and Total Difference Chromatic Numbers

This module develops the foundational definitions and general structural bounds for proper total
difference labelings and the total difference chromatic number $\chi_{td}(G)$ of a simple graph
$G$ (finite or infinite) under standard Lean axioms.

A proper $k$-total labeling of $G$ assigns labels in $\{1, \dots, k\}$ to vertices and edges of
$G$ so that adjacent elements of `G.totalGraph` receive distinct labels. A proper $k$-total
difference labeling additionally requires every edge $\{u, v\}$ to receive the absolute difference
$|f(u) - f(v)|$ of its endpoint labels. Because edge labels are uniquely determined by vertex
labels, proper $k$-total difference labelings correspond bijectively to proper vertex labelings in
$\{1, \dots, k\}$ avoiding doubles ($f(u) = 2 f(v)$ across an edge), sandwiches ($f(u) = f(w)$ on
a path $u\text{--}v\text{--}w$ with $u \neq w$), and staircases ($f(u) + f(w) = 2 f(v)$ on a path
$u\text{--}v\text{--}w$ with $u \neq w$).

We also formalize edge-coloring $k$-vertex weightings ($\mu'(G)$ and $\mu''(G)$), prove that every
proper $k$-total difference vertex labeling satisfies proper adjacent-edge-sum distinctness under
vertex-only $k$-boundedness, and establish subgraph monotonicity, the exponential upper bound
$\chi_{td}(G) \le 3^{|V| - 1}$, and the diameter-$2$ injectivity and cardinality lower bound.
Exact evaluations on paths, cycles, and stars, the literal-codomain edge-weighting counterexample
on $P_4$, and the strict Brooks inequality $\chi(G) < \chi_{td}(G)$ are proved in
`Papers.arxiv_2107_11706.ElementaryFamilies`.

## Main declarations

- **Total labelings and total difference labelings**:
  `IsProperTotalLabeling`, `IsProperTotalLabeling.colorable_totalGraph`, `IsTotalDiffLabeling`,
  `IsTotalDiffLabeling.isProperTotalLabeling`.
- **Forbidden configurations and vertex-labeling equivalence**:
  `HasLabelDouble`, `HasLabelSandwich`, `HasLabelStaircase`, `IsTotalDiffVertexLabeling`,
  `isTotalDiffVertexLabeling_iff_dist_ne`, `IsTotalDiffVertexLabeling.mono`,
  `IsTotalDiffVertexLabeling.comp_injective_hom`, `totalDiffExtension`,
  `isTotalDiffVertexLabeling_iff_extension`, `isTotalDiffLabeling_iff_vertex`.
- **Total difference chromatic number**:
  `HasTotalDiffLabeling`, `hasTotalDiffLabeling_iff_vertex`, `HasTotalDiffLabeling.mono`,
  `HasTotalDiffLabeling.of_injective_hom`, `hasTotalDiffLabeling_iff_of_iso`,
  `totalDiffChromaticNumber`, `totalDiffChromaticNumber_le_coe_iff`,
  `coe_lt_totalDiffChromaticNumber_iff`, `totalDiffChromaticNumber_eq_coe_iff`,
  `totalDiffChromaticNumber_eq_zero_iff`, `totalDiffChromaticNumber_bot`,
  `totalDiffChromaticNumber_eq_of_iso`,
  `chromaticNumber_totalGraph_le_totalDiffChromaticNumber`,
  `chromaticNumber_le_totalDiffChromaticNumber`.
- **Edge-coloring vertex weightings**:
  `IsEdgeColoringVertexWeighting`, `IsProperEdgeColoringVertexWeighting`,
  `IsProperEdgeColoringVertexWeighting.isEdgeColoringVertexWeighting`, `edgeWeightingNumber`,
  `properEdgeWeightingNumber`, `edgeWeightingNumber_le_properEdgeWeightingNumber`,
  `IsTotalDiffVertexLabeling.proper_edgeSum_ne`.
- **Monotonicity, exponential upper bound, and diameter-$2$ lower bound**:
  `totalDiffChromaticNumber_le_of_injective_hom`, `totalDiffChromaticNumber_mono`,
  `totalDiffChromaticNumber_le_of_embedding`, `totalDiffChromaticNumber_subgraph_coe_le`,
  `totalDiffChromaticNumber_le_three_pow_card_sub_one`,
  `IsTotalDiffVertexLabeling.injective_of_ediam_le_two`,
  `card_le_totalDiffChromaticNumber_of_ediam_le_two`.

## Source correspondence

Corresponds to the Introduction and Section 1 ("Earlier work", lines 43–150 and 165–166) of
`arXiv:2107.11706v3` (`main.tex`):
- Lines 43–57: `IsProperTotalLabeling`, `IsTotalDiffLabeling`, `HasTotalDiffLabeling`,
  `totalDiffChromaticNumber`.
- Line 91: `IsEdgeColoringVertexWeighting`, `IsProperEdgeColoringVertexWeighting`,
  `edgeWeightingNumber`, `properEdgeWeightingNumber`,
  `edgeWeightingNumber_le_properEdgeWeightingNumber`,
  `IsTotalDiffVertexLabeling.proper_edgeSum_ne`.
- Lines 95–138: `HasLabelDouble`,
  `HasLabelSandwich`, `HasLabelStaircase`, `IsTotalDiffVertexLabeling`, `totalDiffExtension`,
  `isTotalDiffVertexLabeling_iff_extension`, `isTotalDiffLabeling_iff_vertex`.
- Proposition 1 (`\label{RZ Xtd inequality for subgraphs}`, line 144):
  `totalDiffChromaticNumber_le_of_injective_hom`, `totalDiffChromaticNumber_mono`,
  `totalDiffChromaticNumber_le_of_embedding`, `totalDiffChromaticNumber_subgraph_coe_le`.
- Proposition 2 (`\label{RZ upper bound for Kn}`, line 147):
  `totalDiffChromaticNumber_le_three_pow_card_sub_one`.
- Proposition 6 (`\label{Diameter 2 bound}`, line 165):
  `IsTotalDiffVertexLabeling.injective_of_ediam_le_two`,
  `card_le_totalDiffChromaticNumber_of_ediam_le_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_11706

open SimpleGraph
open scoped Finset

/-! ### 1. Total Labelings and Total Difference Labelings -/

section TotalDiffLabeling

variable {V : Type*}

/-- A *proper $k$-total labeling* of a simple graph `G` assigns labels in `Set.Icc 1 k` to
vertices and edges of `G` so that adjacent elements of `G.totalGraph` receive distinct labels. -/
def IsProperTotalLabeling (G : SimpleGraph V) (k : ℕ) (F : V ⊕ G.edgeSet → ℕ) : Prop :=
  (∀ x, F x ∈ Set.Icc 1 k) ∧ ∀ ⦃x y⦄, G.totalGraph.Adj x y → F x ≠ F y

/-- Definitional expansion of `IsProperTotalLabeling`. -/
lemma isProperTotalLabeling_def (G : SimpleGraph V) (k : ℕ) (F : V ⊕ G.edgeSet → ℕ) :
    IsProperTotalLabeling G k F =
      ((∀ x, F x ∈ Set.Icc 1 k) ∧ ∀ ⦃x y⦄, G.totalGraph.Adj x y → F x ≠ F y) := by rfl

@[simp, grind =]
theorem isProperTotalLabeling_iff {G : SimpleGraph V} {k : ℕ} {F : V ⊕ G.edgeSet → ℕ} :
    IsProperTotalLabeling G k F ↔
      (∀ x, F x ∈ Set.Icc 1 k) ∧ ∀ ⦃x y⦄, G.totalGraph.Adj x y → F x ≠ F y := by rfl

/-- Every proper `k`-total labeling of `G` induces a proper `k`-coloring of `G.totalGraph`. -/
theorem IsProperTotalLabeling.colorable_totalGraph {G : SimpleGraph V} {k : ℕ}
    {F : V ⊕ G.edgeSet → ℕ} (hF : IsProperTotalLabeling G k F) : G.totalGraph.Colorable k := by
  rcases isEmpty_or_nonempty V with hV | hne
  · have hE : IsEmpty G.edgeSet := ⟨fun ⟨e, _⟩ ↦ by
      induction e using Sym2.ind with | _ u _ => exact isEmptyElim u⟩
    exact Colorable.of_isEmpty k
  · obtain ⟨_⟩ := hne
    refine ⟨Coloring.mk (fun x ↦ ⟨F x - 1, ?_⟩) ?_⟩
    · have hx := Set.mem_Icc.mp (hF.1 x)
      omega
    · intro x y hadj hcol
      have hx := (Set.mem_Icc.mp (hF.1 x)).1
      have hy := (Set.mem_Icc.mp (hF.1 y)).1
      have hval : F x - 1 = F y - 1 := congrArg Fin.val hcol
      exact hF.2 hadj (by omega)

/-- A *proper $k$-total difference labeling* of `G` assigns labels in `Set.Icc 1 k` to vertices
and edges such that every edge `{u, v}` receives `Nat.dist (F (.inl u)) (F (.inl v))` and no two
adjacent vertices, incident edges, or incident vertex-edge pairs share a label. -/
def IsTotalDiffLabeling (G : SimpleGraph V) (k : ℕ) (F : V ⊕ G.edgeSet → ℕ) : Prop :=
  (∀ x, F x ∈ Set.Icc 1 k) ∧
  (∀ ⦃u v : V⦄ (h : G.Adj u v),
    F (.inr ⟨s(u, v), h⟩) = Nat.dist (F (.inl u)) (F (.inl v))) ∧
  (∀ ⦃u v : V⦄, G.Adj u v → F (.inl u) ≠ F (.inl v)) ∧
  (∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ≠ e₂ →
    (∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) → F (.inr e₁) ≠ F (.inr e₂)) ∧
  ∀ ⦃u : V⦄ ⦃e : G.edgeSet⦄, u ∈ (e : Sym2 V) → F (.inl u) ≠ F (.inr e)

/-- Definitional expansion of `IsTotalDiffLabeling`. -/
lemma isTotalDiffLabeling_def (G : SimpleGraph V) (k : ℕ) (F : V ⊕ G.edgeSet → ℕ) :
    IsTotalDiffLabeling G k F =
      ((∀ x, F x ∈ Set.Icc 1 k) ∧
      (∀ ⦃u v : V⦄ (h : G.Adj u v),
        F (.inr ⟨s(u, v), h⟩) = Nat.dist (F (.inl u)) (F (.inl v))) ∧
      (∀ ⦃u v : V⦄, G.Adj u v → F (.inl u) ≠ F (.inl v)) ∧
      (∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ≠ e₂ →
        (∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) → F (.inr e₁) ≠ F (.inr e₂)) ∧
      ∀ ⦃u : V⦄ ⦃e : G.edgeSet⦄, u ∈ (e : Sym2 V) → F (.inl u) ≠ F (.inr e)) := by rfl

@[simp, grind =]
theorem isTotalDiffLabeling_iff {G : SimpleGraph V} {k : ℕ} {F : V ⊕ G.edgeSet → ℕ} :
    IsTotalDiffLabeling G k F ↔
      (∀ x, F x ∈ Set.Icc 1 k) ∧
      (∀ ⦃u v : V⦄ (h : G.Adj u v),
        F (.inr ⟨s(u, v), h⟩) = Nat.dist (F (.inl u)) (F (.inl v))) ∧
      (∀ ⦃u v : V⦄, G.Adj u v → F (.inl u) ≠ F (.inl v)) ∧
      (∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ≠ e₂ →
        (∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) → F (.inr e₁) ≠ F (.inr e₂)) ∧
      ∀ ⦃u : V⦄ ⦃e : G.edgeSet⦄, u ∈ (e : Sym2 V) → F (.inl u) ≠ F (.inr e) := by rfl

/-- Every proper `k`-total difference labeling of `G` is a proper `k`-total labeling of `G`. -/
theorem IsTotalDiffLabeling.isProperTotalLabeling {G : SimpleGraph V} {k : ℕ}
    {F : V ⊕ G.edgeSet → ℕ} (hF : IsTotalDiffLabeling G k F) : IsProperTotalLabeling G k F := by
  refine ⟨hF.1, ?_⟩
  rintro (u | e₁) (v | e₂) hadj
  · exact hF.2.2.1 (totalGraph_adj_inl_inl.mp hadj)
  · exact hF.2.2.2.2 (totalGraph_adj_inl_inr.mp hadj)
  · exact (hF.2.2.2.2 (totalGraph_adj_inr_inl.mp hadj)).symm
  · obtain ⟨hne, hex⟩ := totalGraph_adj_inr_inr.mp hadj
    exact hF.2.2.2.1 hne hex

end TotalDiffLabeling

/-! ### 2. Doubles, Sandwiches, Staircases, and Vertex-Labeling Equivalence -/

section VertexLabelingEquiv

variable {V W : Type*}

private lemma nat_dist_eq_sub_add_sub (a b : ℕ) : Nat.dist a b = (a - b) + (b - a) := rfl

private lemma nat_dist_mem_Icc {a b k : ℕ} (ha : a ∈ Set.Icc 1 k) (hb : b ∈ Set.Icc 1 k)
    (hne : a ≠ b) : Nat.dist a b ∈ Set.Icc 1 k := by
  rw [Set.mem_Icc] at ha hb ⊢
  rw [nat_dist_eq_sub_add_sub]
  omega

private lemma nat_dist_eq_left_iff_of_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Nat.dist a b = a ↔ b = 2 * a := by
  rw [nat_dist_eq_sub_add_sub]
  omega

private lemma nat_dist_eq_nat_dist_iff {a b c : ℕ} :
    Nat.dist a b = Nat.dist b c ↔ a = c ∨ a + c = 2 * b := by
  rw [nat_dist_eq_sub_add_sub, nat_dist_eq_sub_add_sub]
  omega

/-- A vertex labeling `f : V → ℕ` has a *double* in `G` if two adjacent vertices satisfy
`f u = 2 * f v`. -/
def HasLabelDouble (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  ∃ u v, G.Adj u v ∧ f u = 2 * f v

/-- Definitional expansion of `HasLabelDouble`. -/
lemma hasLabelDouble_def (G : SimpleGraph V) (f : V → ℕ) :
    HasLabelDouble G f = (∃ u v, G.Adj u v ∧ f u = 2 * f v) := by rfl

@[simp, grind =]
theorem hasLabelDouble_iff {G : SimpleGraph V} {f : V → ℕ} :
    HasLabelDouble G f ↔ ∃ u v, G.Adj u v ∧ f u = 2 * f v := by rfl

/-- A vertex labeling `f : V → ℕ` has a *sandwich* in `G` if a length-`2` path `u - v - w` with
`u ≠ w` satisfies `f u = f w`. -/
def HasLabelSandwich (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  ∃ u v w, G.Adj u v ∧ G.Adj v w ∧ u ≠ w ∧ f u = f w

/-- Definitional expansion of `HasLabelSandwich`. -/
lemma hasLabelSandwich_def (G : SimpleGraph V) (f : V → ℕ) :
    HasLabelSandwich G f = (∃ u v w, G.Adj u v ∧ G.Adj v w ∧ u ≠ w ∧ f u = f w) := by rfl

@[simp, grind =]
theorem hasLabelSandwich_iff {G : SimpleGraph V} {f : V → ℕ} :
    HasLabelSandwich G f ↔ ∃ u v w, G.Adj u v ∧ G.Adj v w ∧ u ≠ w ∧ f u = f w := by rfl

/-- A vertex labeling `f : V → ℕ` has a *staircase* in `G` if a length-`2` path `u - v - w` with
`u ≠ w` forms an arithmetic progression `f u + f w = 2 * f v`. -/
def HasLabelStaircase (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  ∃ u v w, G.Adj u v ∧ G.Adj v w ∧ u ≠ w ∧ f u + f w = 2 * f v

/-- Definitional expansion of `HasLabelStaircase`. -/
lemma hasLabelStaircase_def (G : SimpleGraph V) (f : V → ℕ) :
    HasLabelStaircase G f =
      (∃ u v w, G.Adj u v ∧ G.Adj v w ∧ u ≠ w ∧ f u + f w = 2 * f v) := by rfl

@[simp, grind =]
theorem hasLabelStaircase_iff {G : SimpleGraph V} {f : V → ℕ} :
    HasLabelStaircase G f ↔ ∃ u v w, G.Adj u v ∧ G.Adj v w ∧ u ≠ w ∧ f u + f w = 2 * f v := by
  rfl

/-- A *proper $k$-total difference vertex labeling* of `G` is a proper vertex labeling in
`Set.Icc 1 k` that avoids doubles, sandwiches, and staircases. -/
def IsTotalDiffVertexLabeling (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) : Prop :=
  (∀ v, f v ∈ Set.Icc 1 k) ∧ (∀ ⦃u v⦄, G.Adj u v → f u ≠ f v) ∧
  ¬ HasLabelDouble G f ∧ ¬ HasLabelSandwich G f ∧ ¬ HasLabelStaircase G f

/-- Definitional expansion of `IsTotalDiffVertexLabeling`. -/
lemma isTotalDiffVertexLabeling_def (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) :
    IsTotalDiffVertexLabeling G k f =
      ((∀ v, f v ∈ Set.Icc 1 k) ∧ (∀ ⦃u v⦄, G.Adj u v → f u ≠ f v) ∧
      ¬ HasLabelDouble G f ∧ ¬ HasLabelSandwich G f ∧ ¬ HasLabelStaircase G f) := by rfl

@[simp, grind =]
theorem isTotalDiffVertexLabeling_iff {G : SimpleGraph V} {k : ℕ} {f : V → ℕ} :
    IsTotalDiffVertexLabeling G k f ↔
      (∀ v, f v ∈ Set.Icc 1 k) ∧ (∀ ⦃u v⦄, G.Adj u v → f u ≠ f v) ∧
      ¬ HasLabelDouble G f ∧ ¬ HasLabelSandwich G f ∧ ¬ HasLabelStaircase G f := by rfl

/-- Characterization of `IsTotalDiffVertexLabeling` via pairwise inequalities along edges and
distinct `Nat.dist` values along adjacent edges. -/
theorem isTotalDiffVertexLabeling_iff_dist_ne {G : SimpleGraph V} {k : ℕ} {f : V → ℕ} :
    IsTotalDiffVertexLabeling G k f ↔
      (∀ v, f v ∈ Set.Icc 1 k) ∧
      (∀ ⦃u v⦄, G.Adj u v → f u ≠ f v ∧ f u ≠ 2 * f v ∧ f v ≠ 2 * f u) ∧
      ∀ ⦃u v w⦄, G.Adj u v → G.Adj v w → u ≠ w →
        Nat.dist (f u) (f v) ≠ Nat.dist (f v) (f w) := by
  constructor
  · rintro ⟨hIcc, hne, hnd, hns, hnst⟩
    refine ⟨hIcc, fun u v h ↦ ⟨hne h, fun h2 ↦ hnd ⟨u, v, h, h2⟩,
      fun h2 ↦ hnd ⟨v, u, h.symm, h2⟩⟩, fun u v w h₁ h₂ huw hdist ↦ ?_⟩
    rcases nat_dist_eq_nat_dist_iff.mp hdist with heq | hap
    · exact hns ⟨u, v, w, h₁, h₂, huw, heq⟩
    · exact hnst ⟨u, v, w, h₁, h₂, huw, hap⟩
  · rintro ⟨hIcc, hadj, hdist⟩
    refine ⟨hIcc, fun u v h ↦ (hadj h).1, fun ⟨u, v, h, h2⟩ ↦ (hadj h).2.1 h2,
      fun ⟨u, v, w, h₁, h₂, huw, heq⟩ ↦
        hdist h₁ h₂ huw (nat_dist_eq_nat_dist_iff.mpr (Or.inl heq)),
      fun ⟨u, v, w, h₁, h₂, huw, hap⟩ ↦
        hdist h₁ h₂ huw (nat_dist_eq_nat_dist_iff.mpr (Or.inr hap))⟩

/-- Monotonicity of `IsTotalDiffVertexLabeling` in the label bound `k`. -/
theorem IsTotalDiffVertexLabeling.mono {G : SimpleGraph V} {k k' : ℕ} {f : V → ℕ} (hk : k ≤ k')
    (hf : IsTotalDiffVertexLabeling G k f) : IsTotalDiffVertexLabeling G k' f :=
  ⟨fun v ↦ Set.Icc_subset_Icc_right hk (hf.1 v), hf.2⟩

/-- Pullback of a proper `k`-total difference vertex labeling along an injective graph
homomorphism. -/
theorem IsTotalDiffVertexLabeling.comp_injective_hom {G : SimpleGraph V} {G' : SimpleGraph W}
    {k : ℕ} {f : V → ℕ} (hf : IsTotalDiffVertexLabeling G k f) (φ : G' →g G)
    (hφ : Function.Injective φ) : IsTotalDiffVertexLabeling G' k (f ∘ φ) := by
  rw [isTotalDiffVertexLabeling_iff_dist_ne] at hf ⊢
  exact ⟨fun w ↦ hf.1 (φ w), fun u v h ↦ hf.2.1 (φ.map_rel h),
    fun u v w h₁ h₂ huw ↦ hf.2.2 (φ.map_rel h₁) (φ.map_rel h₂) (hφ.ne huw)⟩

/-- Canonical extension of a vertex labeling `f : V → ℕ` to a total difference labeling on
`V ⊕ G.edgeSet` by assigning `Nat.dist (f u) (f v)` to each edge `s(u, v)`. -/
def totalDiffExtension (G : SimpleGraph V) (f : V → ℕ) : V ⊕ G.edgeSet → ℕ
  | .inl v => f v
  | .inr e => Sym2.lift ⟨fun u v ↦ Nat.dist (f u) (f v), fun u v ↦ Nat.dist_comm (f u) (f v)⟩ e.1

/-- Definitional expansion of `totalDiffExtension`. -/
lemma totalDiffExtension_def (G : SimpleGraph V) (f : V → ℕ) (x : V ⊕ G.edgeSet) :
    totalDiffExtension G f x =
      match x with
      | .inl v => f v
      | .inr e =>
          Sym2.lift ⟨fun u v ↦ Nat.dist (f u) (f v),
            fun u v ↦ Nat.dist_comm (f u) (f v)⟩ e.1 := by
  rfl

@[simp, grind =]
theorem totalDiffExtension_inl (G : SimpleGraph V) (f : V → ℕ) (v : V) :
    totalDiffExtension G f (.inl v) = f v := by rfl

@[simp, grind =]
theorem totalDiffExtension_inr_mk (G : SimpleGraph V) (f : V → ℕ) {u v : V} (h : G.Adj u v) :
    totalDiffExtension G f (.inr ⟨s(u, v), h⟩) = Nat.dist (f u) (f v) := by rfl

/-- A vertex labeling `f` is a proper `k`-total difference vertex labeling if and only if its
canonical difference extension `totalDiffExtension G f` is a proper `k`-total difference
labeling. -/
theorem isTotalDiffVertexLabeling_iff_extension {G : SimpleGraph V} {k : ℕ} {f : V → ℕ} :
    IsTotalDiffVertexLabeling G k f ↔ IsTotalDiffLabeling G k (totalDiffExtension G f) := by
  rw [isTotalDiffVertexLabeling_iff_dist_ne]
  constructor
  · rintro ⟨hIcc, hadj, hdist⟩
    refine ⟨?_, fun u v h ↦ rfl, fun u v h ↦ (hadj h).1, ?_, ?_⟩
    · rintro (v | ⟨e, he⟩)
      · exact hIcc v
      · induction e using Sym2.ind with | _ u v =>
        exact nat_dist_mem_Icc (hIcc u) (hIcc v) (hadj he).1
    · rintro ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ hne ⟨v, hv₁, hv₂⟩
      have hex₁ : ∃ u, e₁ = s(u, v) := by
        induction e₁ using Sym2.ind with | _ a b =>
        rcases Sym2.mem_iff.mp hv₁ with rfl | rfl
        · exact ⟨b, Sym2.eq_swap⟩
        · exact ⟨a, rfl⟩
      have hex₂ : ∃ w, e₂ = s(v, w) := by
        induction e₂ using Sym2.ind with | _ a b =>
        rcases Sym2.mem_iff.mp hv₂ with rfl | rfl
        · exact ⟨b, rfl⟩
        · exact ⟨a, Sym2.eq_swap⟩
      obtain ⟨u, rfl⟩ := hex₁
      obtain ⟨w, rfl⟩ := hex₂
      have huw : u ≠ w := fun h ↦ by subst h; exact hne (Subtype.ext Sym2.eq_swap)
      have huv : G.Adj u v := by simpa using h₁
      have hvw : G.Adj v w := by simpa using h₂
      exact hdist huv hvw huw
    · rintro u ⟨e, he⟩ hu hEq
      have hex : ∃ v, e = s(u, v) := by
        induction e using Sym2.ind with | _ a b =>
        rcases Sym2.mem_iff.mp hu with rfl | rfl
        · exact ⟨b, rfl⟩
        · exact ⟨a, Sym2.eq_swap⟩
      obtain ⟨v, rfl⟩ := hex
      have huv : G.Adj u v := by simpa using he
      change f u = Nat.dist (f u) (f v) at hEq
      exact (hadj huv).2.2 ((nat_dist_eq_left_iff_of_pos (hIcc u).1 (hIcc v).1).mp hEq.symm)
  · rintro ⟨hIcc, -, hne, hEdge, hInc⟩
    refine ⟨fun v ↦ hIcc (.inl v), fun u v h ↦ ⟨hne h, ?_, ?_⟩, fun u v w h₁ h₂ huw ↦ ?_⟩
    · intro h2
      have hEq : f v = Nat.dist (f u) (f v) := by
        rw [Nat.dist_comm]
        exact ((nat_dist_eq_left_iff_of_pos (hIcc (.inl v)).1 (hIcc (.inl u)).1).mpr h2).symm
      exact hInc (e := ⟨s(u, v), h⟩) (Sym2.mem_mk_right u v) hEq
    · intro h2
      have hEq : f u = Nat.dist (f u) (f v) :=
        ((nat_dist_eq_left_iff_of_pos (hIcc (.inl u)).1 (hIcc (.inl v)).1).mpr h2).symm
      exact hInc (e := ⟨s(u, v), h⟩) (Sym2.mem_mk_left u v) hEq
    · let e₁ : G.edgeSet := ⟨s(u, v), h₁⟩
      let e₂ : G.edgeSet := ⟨s(v, w), h₂⟩
      have he_ne : e₁ ≠ e₂ := fun hEq ↦ by
        rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact h₁.ne rfl
        · exact huw rfl
      exact hEdge he_ne ⟨v, Sym2.mem_mk_right u v, Sym2.mem_mk_left v w⟩

/-- A total function `F : V ⊕ G.edgeSet → ℕ` is a proper `k`-total difference labeling of `G` if
and only if its vertex restriction `F ∘ Sum.inl` is a proper `k`-total difference vertex labeling
and `F` equals `totalDiffExtension G (F ∘ Sum.inl)`. -/
theorem isTotalDiffLabeling_iff_vertex {G : SimpleGraph V} {k : ℕ} {F : V ⊕ G.edgeSet → ℕ} :
    IsTotalDiffLabeling G k F ↔
      IsTotalDiffVertexLabeling G k (F ∘ Sum.inl) ∧ F = totalDiffExtension G (F ∘ Sum.inl) := by
  constructor
  · intro hF
    have hExt : F = totalDiffExtension G (F ∘ Sum.inl) := by
      funext x
      rcases x with v | ⟨e, he⟩
      · rfl
      · induction e using Sym2.ind with | _ u v => exact hF.2.1 he
    refine ⟨isTotalDiffVertexLabeling_iff_extension.mpr ?_, hExt⟩
    rwa [← hExt]
  · rintro ⟨hf, hExt⟩
    rw [hExt]
    exact isTotalDiffVertexLabeling_iff_extension.mp hf

end VertexLabelingEquiv

/-! ### 3. Existence Predicate and Total Difference Chromatic Number -/

section ChromaticNumber

variable {V W : Type*}

private lemma sInf_natCast_le_iff {P : ℕ → Prop} (hmono : ∀ ⦃a b⦄, a ≤ b → P a → P b) {k : ℕ} :
    sInf {n : ℕ∞ | ∃ m : ℕ, (m : ℕ∞) = n ∧ P m} ≤ (k : ℕ∞) ↔ P k := by
  classical
  refine ⟨fun h ↦ ?_, fun hk ↦ sInf_le ⟨k, rfl, hk⟩⟩
  have hex : ∃ m, P m := by
    by_contra hne
    have hemp : {n : ℕ∞ | ∃ m : ℕ, (m : ℕ∞) = n ∧ P m} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨m, _, hm⟩ ↦ hne ⟨m, hm⟩
    rw [hemp, sInf_empty, top_le_iff] at h
    exact ENat.natCast_ne_top k h
  have hle : (Nat.find hex : ℕ∞) ≤ sInf {n : ℕ∞ | ∃ m : ℕ, (m : ℕ∞) = n ∧ P m} := by
    refine le_sInf ?_
    rintro _ ⟨m, rfl, hm⟩
    exact Nat.cast_le.mpr (Nat.find_min' hex hm)
  exact hmono (Nat.cast_le.mp (hle.trans h)) (Nat.find_spec hex)

/-- `HasTotalDiffLabeling G k` states that `G` admits a proper `k`-total difference labeling. -/
def HasTotalDiffLabeling (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ F, IsTotalDiffLabeling G k F

/-- Definitional expansion of `HasTotalDiffLabeling`. -/
lemma hasTotalDiffLabeling_def (G : SimpleGraph V) (k : ℕ) :
    HasTotalDiffLabeling G k = ∃ F, IsTotalDiffLabeling G k F := by rfl

theorem hasTotalDiffLabeling_iff {G : SimpleGraph V} {k : ℕ} :
    HasTotalDiffLabeling G k ↔ ∃ F, IsTotalDiffLabeling G k F := by rfl

@[simp, grind =]
theorem hasTotalDiffLabeling_iff_vertex {G : SimpleGraph V} {k : ℕ} :
    HasTotalDiffLabeling G k ↔ ∃ f, IsTotalDiffVertexLabeling G k f :=
  ⟨fun ⟨F, hF⟩ ↦ ⟨F ∘ Sum.inl, (isTotalDiffLabeling_iff_vertex.mp hF).1⟩,
    fun ⟨f, hf⟩ ↦ ⟨totalDiffExtension G f, isTotalDiffVertexLabeling_iff_extension.mp hf⟩⟩

/-- Monotonicity of `HasTotalDiffLabeling` in the label bound `k`. -/
theorem HasTotalDiffLabeling.mono {G : SimpleGraph V} {k k' : ℕ} (h : k ≤ k') :
    HasTotalDiffLabeling G k → HasTotalDiffLabeling G k' := by
  rw [hasTotalDiffLabeling_iff_vertex, hasTotalDiffLabeling_iff_vertex]
  rintro ⟨f, hf⟩
  exact ⟨f, hf.mono h⟩

/-- Pullback of `HasTotalDiffLabeling` along an injective graph homomorphism. -/
theorem HasTotalDiffLabeling.of_injective_hom {G : SimpleGraph V} {G' : SimpleGraph W} {k : ℕ}
    (φ : G' →g G) (hφ : Function.Injective φ) (h : HasTotalDiffLabeling G k) :
    HasTotalDiffLabeling G' k := by
  obtain ⟨f, hf⟩ := hasTotalDiffLabeling_iff_vertex.mp h
  exact hasTotalDiffLabeling_iff_vertex.mpr ⟨f ∘ φ, hf.comp_injective_hom φ hφ⟩

/-- Graph isomorphisms preserve `HasTotalDiffLabeling`. -/
theorem hasTotalDiffLabeling_iff_of_iso {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {k : ℕ} : HasTotalDiffLabeling G k ↔ HasTotalDiffLabeling G' k :=
  ⟨HasTotalDiffLabeling.of_injective_hom e.symm.toHom e.symm.injective,
    HasTotalDiffLabeling.of_injective_hom e.toHom e.injective⟩

/-- The *total difference chromatic number* $\chi_{td}(G) \in \mathbb{N}_\infty$ of a simple graph
`G` is the least `k : ℕ` (cast to `ℕ∞`) such that `G` admits a proper `k`-total difference
labeling, or `⊤` if no finite `k` suffices. -/
noncomputable def totalDiffChromaticNumber (G : SimpleGraph V) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = n ∧ HasTotalDiffLabeling G k}

/-- Definitional expansion of `totalDiffChromaticNumber`. -/
lemma totalDiffChromaticNumber_def (G : SimpleGraph V) :
    totalDiffChromaticNumber G =
      sInf {n : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = n ∧ HasTotalDiffLabeling G k} := by rfl

@[simp, grind =]
theorem totalDiffChromaticNumber_le_coe_iff {G : SimpleGraph V} {k : ℕ} :
    totalDiffChromaticNumber G ≤ (k : ℕ∞) ↔ HasTotalDiffLabeling G k :=
  sInf_natCast_le_iff fun _ _ h ↦ HasTotalDiffLabeling.mono h

@[simp, grind =]
theorem coe_lt_totalDiffChromaticNumber_iff {G : SimpleGraph V} {k : ℕ} :
    (k : ℕ∞) < totalDiffChromaticNumber G ↔ ¬ HasTotalDiffLabeling G k := by
  rw [← not_le, totalDiffChromaticNumber_le_coe_iff]

/-- Characterization of `totalDiffChromaticNumber G = (k : ℕ∞)` via existence at `k` and
nonexistence below `k`. -/
theorem totalDiffChromaticNumber_eq_coe_iff {G : SimpleGraph V} {k : ℕ} :
    totalDiffChromaticNumber G = (k : ℕ∞) ↔
      HasTotalDiffLabeling G k ∧ ∀ m < k, ¬ HasTotalDiffLabeling G m := by
  rw [eq_iff_le_not_lt, totalDiffChromaticNumber_le_coe_iff]
  refine and_congr_right' ⟨fun hnot m hm hk ↦ hnot ?_, fun hall hlt ↦ ?_⟩
  · exact lt_of_le_of_lt (totalDiffChromaticNumber_le_coe_iff.mpr hk) (Nat.cast_lt.mpr hm)
  · have hne : totalDiffChromaticNumber G ≠ ⊤ := ne_top_of_lt hlt
    lift totalDiffChromaticNumber G to ℕ using hne with m hm_eq
    exact hall m (Nat.cast_lt.mp hlt) (totalDiffChromaticNumber_le_coe_iff.mp (by rw [← hm_eq]))

/-- A simple graph has total difference chromatic number `0` if and only if its vertex type is
empty. -/
theorem totalDiffChromaticNumber_eq_zero_iff {G : SimpleGraph V} :
    totalDiffChromaticNumber G = 0 ↔ IsEmpty V := by
  rw [← nonpos_iff_eq_zero, show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl,
     totalDiffChromaticNumber_le_coe_iff, hasTotalDiffLabeling_iff_vertex]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun v ↦ ?_⟩
    have hv := Set.mem_Icc.mp (hf.1 v)
    omega
  · intro hE
    exact ⟨fun v ↦ isEmptyElim v, fun v ↦ isEmptyElim v, fun u ↦ isEmptyElim u,
      fun ⟨u, _⟩ ↦ isEmptyElim u, fun ⟨u, _⟩ ↦ isEmptyElim u, fun ⟨u, _⟩ ↦ isEmptyElim u⟩

/-- The edgeless graph on any nonempty vertex type has total difference chromatic number `1`. -/
@[simp]
theorem totalDiffChromaticNumber_bot [Nonempty V] :
    totalDiffChromaticNumber (⊥ : SimpleGraph V) = 1 := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, totalDiffChromaticNumber_eq_coe_iff]
  refine ⟨hasTotalDiffLabeling_iff_vertex.mpr ⟨fun _ ↦ 1, ?_⟩, fun m hm htdl ↦ ?_⟩
  · exact ⟨fun _ ↦ by simp, fun _ _ h ↦ False.elim h, fun ⟨_, _, h, _⟩ ↦ h,
      fun ⟨_, _, _, h, _⟩ ↦ h, fun ⟨_, _, _, h, _⟩ ↦ h⟩
  · have hm0 : m = 0 := by omega
    subst hm0
    have h0 : totalDiffChromaticNumber (⊥ : SimpleGraph V) = 0 :=
      nonpos_iff_eq_zero.mp (totalDiffChromaticNumber_le_coe_iff.mpr htdl)
    exact not_isEmpty_of_nonempty V (totalDiffChromaticNumber_eq_zero_iff.mp h0)

/-- Isomorphic graphs have equal total difference chromatic numbers. -/
theorem totalDiffChromaticNumber_eq_of_iso {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') : totalDiffChromaticNumber G = totalDiffChromaticNumber G' := by
  simp only [totalDiffChromaticNumber_def, hasTotalDiffLabeling_iff_of_iso e]

/-- The total chromatic number `G.totalGraph.chromaticNumber` is at most the total difference
chromatic number `totalDiffChromaticNumber G`. -/
theorem chromaticNumber_totalGraph_le_totalDiffChromaticNumber (G : SimpleGraph V) :
    G.totalGraph.chromaticNumber ≤ totalDiffChromaticNumber G := by
  refine le_sInf ?_
  rintro _ ⟨k, rfl, F, hF⟩
  exact hF.isProperTotalLabeling.colorable_totalGraph.chromaticNumber_le

/-- The vertex chromatic number `G.chromaticNumber` is at most the total difference chromatic
number `totalDiffChromaticNumber G`. -/
theorem chromaticNumber_le_totalDiffChromaticNumber (G : SimpleGraph V) :
    G.chromaticNumber ≤ totalDiffChromaticNumber G :=
  (chromaticNumber_le_chromaticNumber_totalGraph G).trans
    (chromaticNumber_totalGraph_le_totalDiffChromaticNumber G)

end ChromaticNumber

/-! ### 4. Edge-Coloring Vertex Weightings -/

section EdgeWeighting

variable {V : Type*}

/-- An *edge-coloring $k$-vertex weighting* of `G` assigns weights in `Set.Icc 1 k` to vertices
such that every edge sum `f u + f v` is at most `k` and distinct incident edges have distinct
sums. -/
def IsEdgeColoringVertexWeighting (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) : Prop :=
  (∀ v, f v ∈ Set.Icc 1 k) ∧
  (∀ ⦃u v⦄, G.Adj u v → f u + f v ≤ k) ∧
  ∀ ⦃u v w⦄, G.Adj u v → G.Adj v w → u ≠ w → f u + f v ≠ f v + f w

/-- Definitional expansion of `IsEdgeColoringVertexWeighting`. -/
lemma isEdgeColoringVertexWeighting_def (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) :
    IsEdgeColoringVertexWeighting G k f =
      ((∀ v, f v ∈ Set.Icc 1 k) ∧
      (∀ ⦃u v⦄, G.Adj u v → f u + f v ≤ k) ∧
      ∀ ⦃u v w⦄, G.Adj u v → G.Adj v w → u ≠ w → f u + f v ≠ f v + f w) := by rfl

@[simp, grind =]
theorem isEdgeColoringVertexWeighting_iff {G : SimpleGraph V} {k : ℕ} {f : V → ℕ} :
    IsEdgeColoringVertexWeighting G k f ↔
      (∀ v, f v ∈ Set.Icc 1 k) ∧
      (∀ ⦃u v⦄, G.Adj u v → f u + f v ≤ k) ∧
      ∀ ⦃u v w⦄, G.Adj u v → G.Adj v w → u ≠ w → f u + f v ≠ f v + f w := by rfl

/-- A *proper edge-coloring $k$-vertex weighting* is an edge-coloring `k`-vertex weighting that is
also a proper vertex labeling. -/
def IsProperEdgeColoringVertexWeighting (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) : Prop :=
  IsEdgeColoringVertexWeighting G k f ∧ ∀ ⦃u v⦄, G.Adj u v → f u ≠ f v

/-- Definitional expansion of `IsProperEdgeColoringVertexWeighting`. -/
lemma isProperEdgeColoringVertexWeighting_def (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) :
    IsProperEdgeColoringVertexWeighting G k f =
      (IsEdgeColoringVertexWeighting G k f ∧ ∀ ⦃u v⦄, G.Adj u v → f u ≠ f v) := by rfl

@[simp, grind =]
theorem isProperEdgeColoringVertexWeighting_iff {G : SimpleGraph V} {k : ℕ} {f : V → ℕ} :
    IsProperEdgeColoringVertexWeighting G k f ↔
      IsEdgeColoringVertexWeighting G k f ∧ ∀ ⦃u v⦄, G.Adj u v → f u ≠ f v := by rfl

/-- Every proper edge-coloring `k`-vertex weighting is an edge-coloring `k`-vertex weighting. -/
theorem IsProperEdgeColoringVertexWeighting.isEdgeColoringVertexWeighting {G : SimpleGraph V}
    {k : ℕ} {f : V → ℕ} (hf : IsProperEdgeColoringVertexWeighting G k f) :
    IsEdgeColoringVertexWeighting G k f := hf.1

/-- The *edge-weighting number* $\mu'(G) \in \mathbb{N}_\infty$ is the least `k : ℕ` for which `G`
admits an edge-coloring `k`-vertex weighting. -/
noncomputable def edgeWeightingNumber (G : SimpleGraph V) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = n ∧ ∃ f, IsEdgeColoringVertexWeighting G k f}

/-- Definitional expansion of `edgeWeightingNumber`. -/
lemma edgeWeightingNumber_def (G : SimpleGraph V) :
    edgeWeightingNumber G =
      sInf {n : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = n ∧ ∃ f, IsEdgeColoringVertexWeighting G k f} := by rfl

@[simp, grind =]
theorem edgeWeightingNumber_le_coe_iff {G : SimpleGraph V} {k : ℕ} :
    edgeWeightingNumber G ≤ (k : ℕ∞) ↔ ∃ f, IsEdgeColoringVertexWeighting G k f :=
  sInf_natCast_le_iff fun _ _ hk ⟨f, hf₁, hf₂, hf₃⟩ ↦
    ⟨f, fun v ↦ Set.Icc_subset_Icc_right hk (hf₁ v), fun _ _ h ↦ (hf₂ h).trans hk, hf₃⟩

/-- The *proper edge-weighting number* $\mu''(G) \in \mathbb{N}_\infty$ is the least `k : ℕ` for
which `G` admits a proper edge-coloring `k`-vertex weighting. -/
noncomputable def properEdgeWeightingNumber (G : SimpleGraph V) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = n ∧ ∃ f, IsProperEdgeColoringVertexWeighting G k f}

/-- Definitional expansion of `properEdgeWeightingNumber`. -/
lemma properEdgeWeightingNumber_def (G : SimpleGraph V) :
    properEdgeWeightingNumber G =
      sInf {n : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = n ∧ ∃ f, IsProperEdgeColoringVertexWeighting G k f} := by
  rfl

@[simp, grind =]
theorem properEdgeWeightingNumber_le_coe_iff {G : SimpleGraph V} {k : ℕ} :
    properEdgeWeightingNumber G ≤ (k : ℕ∞) ↔ ∃ f, IsProperEdgeColoringVertexWeighting G k f :=
  sInf_natCast_le_iff fun _ _ hk ⟨f, ⟨hf₁, hf₂, hf₃⟩, hf₄⟩ ↦
    ⟨f, ⟨fun v ↦ Set.Icc_subset_Icc_right hk (hf₁ v), fun _ _ h ↦ (hf₂ h).trans hk, hf₃⟩, hf₄⟩

/-- For every simple graph `G`, $\mu'(G) \le \mu''(G)$. -/
theorem edgeWeightingNumber_le_properEdgeWeightingNumber (G : SimpleGraph V) :
    edgeWeightingNumber G ≤ properEdgeWeightingNumber G := by
  refine le_sInf ?_
  rintro _ ⟨k, rfl, f, hf⟩
  exact edgeWeightingNumber_le_coe_iff.mpr ⟨f, hf.1⟩

/-- Under vertex-only `k`-boundedness (`∀ v, f v ∈ Set.Icc 1 k` without bounding `f u + f v ≤ k`),
every proper `k`-total difference vertex labeling is proper on vertices and assigns distinct sums
`f u + f v ≠ f v + f w` to distinct incident edges by sandwich avoidance. -/
theorem IsTotalDiffVertexLabeling.proper_edgeSum_ne {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hf : IsTotalDiffVertexLabeling G k f) :
    (∀ v, f v ∈ Set.Icc 1 k) ∧ (∀ ⦃u v⦄, G.Adj u v → f u ≠ f v) ∧
      ∀ ⦃u v w⦄, G.Adj u v → G.Adj v w → u ≠ w → f u + f v ≠ f v + f w :=
  ⟨hf.1, hf.2.1, fun u v w h₁ h₂ huw hsum ↦
    hf.2.2.2.1 ⟨u, v, w, h₁, h₂, huw, by omega⟩⟩

end EdgeWeighting

/-! ### 5. Subgraph Monotonicity, Exponential Upper Bound, and Diameter-2 Lower Bound -/

section SubgraphsUpperBoundAndDiameterTwo

variable {V W : Type*}

/-- Subgraph monotonicity of $\chi_{td}$ along injective graph homomorphisms. -/
theorem totalDiffChromaticNumber_le_of_injective_hom {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G' →g G) (hφ : Function.Injective φ) :
    totalDiffChromaticNumber G' ≤ totalDiffChromaticNumber G := by
  refine le_sInf ?_
  rintro _ ⟨k, rfl, hk⟩
  exact totalDiffChromaticNumber_le_coe_iff.mpr (hk.of_injective_hom φ hφ)

/-- Spanning-subgraph monotonicity: if `G' ≤ G`, then
`totalDiffChromaticNumber G' ≤ totalDiffChromaticNumber G`. -/
theorem totalDiffChromaticNumber_mono {G' G : SimpleGraph V} (h : G' ≤ G) :
    totalDiffChromaticNumber G' ≤ totalDiffChromaticNumber G :=
  totalDiffChromaticNumber_le_of_injective_hom (Hom.ofLE h) Function.injective_id

/-- Induced-embedding monotonicity: if `G' ↪g G`, then
`totalDiffChromaticNumber G' ≤ totalDiffChromaticNumber G`. -/
theorem totalDiffChromaticNumber_le_of_embedding {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G' ↪g G) : totalDiffChromaticNumber G' ≤ totalDiffChromaticNumber G :=
  totalDiffChromaticNumber_le_of_injective_hom φ.toHom φ.injective

/-- Subgraph monotonicity for `G.Subgraph`:
`totalDiffChromaticNumber H.coe ≤ totalDiffChromaticNumber G`. -/
theorem totalDiffChromaticNumber_subgraph_coe_le {G : SimpleGraph V} (H : G.Subgraph) :
    totalDiffChromaticNumber H.coe ≤ totalDiffChromaticNumber G :=
  totalDiffChromaticNumber_le_of_injective_hom H.hom Subtype.val_injective

private lemma pow_three_ne_two_mul_pow_three {a b : ℕ} : 3 ^ a ≠ 2 * 3 ^ b := by
  rcases le_or_gt a b with hab | hba
  · have hle : 3 ^ a ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) hab
    have hpos : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by decide)
    omega
  · have hle : 3 * 3 ^ b ≤ 3 ^ a := by
      simpa [pow_succ'] using Nat.pow_le_pow_right (by decide : 0 < 3) hba
    have hpos : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by decide)
    omega

private lemma pow_three_add_ne_two_mul_pow_three {a b c : ℕ} (hab : a ≠ b) (hcb : c ≠ b) :
    3 ^ a + 3 ^ c ≠ 2 * 3 ^ b := by
  rcases lt_or_gt_of_ne hab with ha_lt | ha_gt
  · rcases lt_or_gt_of_ne hcb with hc_lt | hc_gt
    · have ha_le : 3 ^ a ≤ 3 ^ (b - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hc_le : 3 ^ c ≤ 3 ^ (b - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hb_eq : 3 ^ b = 3 * 3 ^ (b - 1) := by
        conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
      have hpos : 1 ≤ 3 ^ (b - 1) := Nat.one_le_pow (b - 1) 3 (by decide)
      omega
    · have hc_ge : 3 * 3 ^ b ≤ 3 ^ c := by
        simpa [pow_succ'] using Nat.pow_le_pow_right (by decide : 0 < 3) hc_gt
      have hpos : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by decide)
      exact (lt_of_lt_of_le (by omega : 2 * 3 ^ b < 3 * 3 ^ b)
        (hc_ge.trans (Nat.le_add_left _ _))).ne'
  · have ha_ge : 3 * 3 ^ b ≤ 3 ^ a := by
      simpa [pow_succ'] using Nat.pow_le_pow_right (by decide : 0 < 3) ha_gt
    have hpos : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by decide)
    exact (lt_of_lt_of_le (by omega : 2 * 3 ^ b < 3 * 3 ^ b)
      (ha_ge.trans (Nat.le_add_right _ _))).ne'

/-- Every finite simple graph `G` on `V` satisfies
`totalDiffChromaticNumber G ≤ (3 ^ (Fintype.card V - 1) : ℕ)`. -/
theorem totalDiffChromaticNumber_le_three_pow_card_sub_one [Fintype V] (G : SimpleGraph V) :
    totalDiffChromaticNumber G ≤ (3 ^ (Fintype.card V - 1) : ℕ) := by
  rw [totalDiffChromaticNumber_le_coe_iff, hasTotalDiffLabeling_iff_vertex]
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine ⟨fun v ↦ 3 ^ (e v).val,
    fun v ↦ ⟨Nat.one_le_pow _ 3 (by decide),
      Nat.pow_le_pow_right (by decide) (Nat.le_sub_one_of_lt (e v).isLt)⟩,
    fun u v hadj hEq ↦ hadj.ne (e.injective (Fin.ext (Nat.pow_right_injective (by decide) hEq))),
    fun ⟨_, _, _, h2⟩ ↦ pow_three_ne_two_mul_pow_three h2,
    fun ⟨_, _, _, _, _, huw, hEq⟩ ↦
      huw (e.injective (Fin.ext (Nat.pow_right_injective (by decide) hEq))),
    fun ⟨u, v, w, h₁, h₂, _, hap⟩ ↦ pow_three_add_ne_two_mul_pow_three
      (fun h ↦ h₁.ne (e.injective (Fin.ext h)))
      (fun h ↦ h₂.symm.ne (e.injective (Fin.ext h))) hap⟩

/-- If `f` is a proper `k`-total difference vertex labeling of a graph `G` with extended diameter
`G.ediam ≤ 2`, then `f` is injective. -/
theorem IsTotalDiffVertexLabeling.injective_of_ediam_le_two {G : SimpleGraph V} {k : ℕ}
    {f : V → ℕ} (hd : G.ediam ≤ 2) (hf : IsTotalDiffVertexLabeling G k f) :
    Function.Injective f := by
  intro u w hfuw
  by_contra huw
  have hed : G.edist u w ≤ 2 := edist_le_ediam.trans hd
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by decide) hed)
  have hlen : p.length ≤ 2 := Nat.cast_le.mp (hp ▸ hed : (p.length : ℕ∞) ≤ (2 : ℕ))
  match p, hlen with
  | .nil, _ => exact huw rfl
  | .cons h₁ .nil, _ => exact hf.2.1 h₁ hfuw
  | .cons h₁ (.cons h₂ .nil), _ => exact hf.2.2.2.1 ⟨u, _, w, h₁, h₂, huw, hfuw⟩

/-- Every finite simple graph `G` of extended diameter `G.ediam ≤ 2` has total difference
chromatic number at least `Fintype.card V`. -/
theorem card_le_totalDiffChromaticNumber_of_ediam_le_two [Fintype V] {G : SimpleGraph V}
    (hd : G.ediam ≤ 2) : (Fintype.card V : ℕ∞) ≤ totalDiffChromaticNumber G := by
  classical
  refine le_sInf ?_
  rintro _ ⟨k, rfl, hk⟩
  obtain ⟨f, hf⟩ := hasTotalDiffLabeling_iff_vertex.mp hk
  have hinj := hf.injective_of_ediam_le_two hd
  have hsub : Finset.univ.image f ⊆ Finset.Icc 1 k := fun y hy ↦ by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_Icc.mpr (hf.1 v)
  refine Nat.cast_le.mpr ?_
  calc Fintype.card V = (Finset.univ.image f).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ (Finset.Icc 1 k).card := Finset.card_le_card hsub
    _ = k := by simp

end SubgraphsUpperBoundAndDiameterTwo

end Papers.arxiv_2107_11706

end
