module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theodore P. Papalexopoulos, Christian
   Tjandraatmadja, Ross Anderson, Juan Pablo Vielma, and David Belanger, "Constrained Discrete
   Black-Box Optimization using Mixed-Integer Programming", arXiv:2110.09569 (v3),
   https://arxiv.org/abs/2110.09569. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Optimization.BigM.IntervalIndicator

/-!
# NAS-Bench-101 Cell Domain and MILP Formulation

Formalization of the NAS-Bench-101 neural architecture search cell domain, its exact mixed-integer
linear programming (MILP) characterization, the literal printed flow-bound index discrepancy and its
repair, symmetry-breaking canonicalization, and concrete `V = 7, M = 9, S = 3` witnesses from
Papalexopoulos, Tjandraatmadja, Anderson, Vielma, and Belanger, *"Constrained Discrete Black-Box
Optimization using Mixed-Integer Programming"* (arXiv:2110.09569v3).

## Main declarations

- **NAS-Bench-101 cell domain**:
  - `Papers.arxiv_2110_09569.NasOp`, `Papers.arxiv_2110_09569.nasOpEquivFinThree`: the three
    intermediate operations `conv1x1`, `conv3x3`, `maxpool3x3` and equivalence with `Fin 3`.
  - `Papers.arxiv_2110_09569.NasCell`, `Papers.arxiv_2110_09569.NasCellIso`,
    `Papers.arxiv_2110_09569.nasCellSetoid`: valid cell DAGs modeled on `Digraph` with bounded
    vertex/arc counts, distinct `src`/`dst`, intermediate operations in `Fin S`, and
    `src →* v →* dst` path membership for every vertex, together with cell isomorphisms.
- **Literal printed MILP & infeasibility note**:
  - `Papers.arxiv_2110_09569.SatisfiesNasBenchMilpPrinted`: literal encoding of Constraints
    `(1)`–`(7)` from `ms.tex:797–803`.
  - `Papers.arxiv_2110_09569.not_satisfiesNasBenchMilpPrinted`: unconditional infeasibility proof
    for all `V ≥ 2`, showing the boundary failures at `j = 0` (`1`-indexed `j = 1`) and
    `i = V - 1` (`1`-indexed `i = V`).
- **Repaired MILP `(1)–(7')` and symmetry breaking `(8)`**:
  - `Papers.arxiv_2110_09569.SatisfiesNasBenchMilp`,
    `Papers.arxiv_2110_09569.SatisfiesNasBenchSymmetry`: repaired exact MILP and null-sorting
    symmetry-breaking constraints.
  - `Papers.arxiv_2110_09569.activeDigraph`, `Papers.arxiv_2110_09569.toNasCell`: soundness
    (null-node disconnection, acyclicity, arc bound `≤ M`, `src →* u →* dst` path membership,
    existence of an active `src →+ dst` path, and valid cell decoding).
  - `Papers.arxiv_2110_09569.exists_satisfiesNasBenchMilp_symmetry_nasCellIso`,
    `Papers.arxiv_2110_09569.exists_milp_representative_iff_symmetry`,
    `Papers.arxiv_2110_09569.SatisfiesNasBenchSymmetry.lt_of_zero_of_one`: completeness via
    topological numbering, symmetry-breaking canonicalization across isomorphism classes, and
    strict precedence of active intermediate nodes before null nodes.
- **Concrete `V = 7, M = 9, S = 3` witnesses**:
  - `Papers.arxiv_2110_09569.witnessNasCell`, `Papers.arxiv_2110_09569.witnessM`,
    `Papers.arxiv_2110_09569.witnessW`, `Papers.arxiv_2110_09569.witnessZ`,
    `Papers.arxiv_2110_09569.witness_satisfiesNasBenchMilp_and_symmetry`,
    `Papers.arxiv_2110_09569.witness_toNasCell_iso`,
    `Papers.arxiv_2110_09569.negWitnessM`,
    `Papers.arxiv_2110_09569.negWitness_not_satisfiesNasBenchMilp`.

## Source correspondence

Corresponds to `ms.tex` (`arXiv:2110.09569v3`):
- Section 6 (`\label{sec:nas}`), Appendix G (`\label{sec:nasbench_formulation}`), Appendix G.1
  (`\label{sec:app_nasbench_background}`), and Appendix G.2 (`\label{sec:app_nasbench_form}`):
  `NasOp`, `NasCell`, `NasCellIso`.
- Appendix G.2 (`\label{eq:inout}`–`\label{eq:flowout}`, Eqs. `(1)–(7)`):
  `SatisfiesNasBenchMilpPrinted` (literal), `SatisfiesNasBenchMilp` (repaired `(1)–(7')`),
  `activeDigraph`, `toNasCell`, and completeness.
- Appendix G.2 (`\label{eq:symmetry}`, Eq. `(8)`), Appendix G.3
  (`\label{sec:app_nasbench_results}`): `SatisfiesNasBenchSymmetry`,
  `exists_satisfiesNasBenchMilp_symmetry_nasCellIso`, `exists_milp_representative_iff_symmetry`.

## Formalization notes

In `ms.tex` (`arXiv:2110.09569v3`), Appendix G.2
(Eqs. `(6)`–`(7)`, lines 802–803; note that Appendix G.2 resets the equation counter to `0`)
states the flow constraints `∑_{i=1}^{j-1} m_{i,j} ≥ 1 - z_j` for `1 ≤ j ≤ V` and
`∑_{j=i+1}^V m_{i,j} ≥ 1 - z_i` for `1 ≤ i ≤ V`. Including the endpoints `j = 1` and `i = V` makes
the literal system unsatisfiable for every `V ≥ 2`: by Eq. `(1)`, `z_1 = z_V = 0`,
while the sums at `j = 1` and `i = V` are empty (`0`), yielding `0 ≥ 1`. This is proved formally in
`not_satisfiesNasBenchMilpPrinted`. Excluding the input from incoming flow (`1 < j ≤ V`, i.e.
`0 < j.1`) and the output from outgoing flow (`1 ≤ i < V`, i.e. `i.1 + 1 < V`) yields the repaired
exact formulation `SatisfiesNasBenchMilp` matching the prose in line 807.
-/

@[expose] public section

open Finset Function Optimization Relation

namespace Papers.arxiv_2110_09569

/-! ### Operations and NAS-Bench-101 Cell Domain -/

section Domain

/-- The three intermediate node operations in NAS-Bench-101: `1x1` convolution, `3x3`
convolution, and `3x3` max-pooling. -/
inductive NasOp : Type where
  /-- `1x1` convolution operation. -/
  | conv1x1 : NasOp
  /-- `3x3` convolution operation. -/
  | conv3x3 : NasOp
  /-- `3x3` max-pooling operation. -/
  | maxpool3x3 : NasOp
  deriving DecidableEq, Repr

/-- Finite enumeration instance for `NasOp`. -/
instance instFintypeNasOp : Fintype NasOp where
  elems := {.conv1x1, .conv3x3, .maxpool3x3}
  complete x := by cases x <;> simp

/-- Equivalence between `NasOp` and `Fin 3`. -/
def nasOpEquivFinThree : NasOp ≃ Fin 3 where
  toFun
    | .conv1x1 => 0
    | .conv3x3 => 1
    | .maxpool3x3 => 2
  invFun
    | ⟨0, _⟩ => .conv1x1
    | ⟨1, _⟩ => .conv3x3
    | ⟨2, _⟩ => .maxpool3x3
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

@[simp, grind =] lemma nasOpEquivFinThree_conv1x1 : nasOpEquivFinThree .conv1x1 = 0 := rfl
@[simp, grind =] lemma nasOpEquivFinThree_conv3x3 : nasOpEquivFinThree .conv3x3 = 1 := rfl
@[simp, grind =] lemma nasOpEquivFinThree_maxpool3x3 : nasOpEquivFinThree .maxpool3x3 = 2 := rfl
@[simp, grind =] lemma nasOpEquivFinThree_symm_zero : nasOpEquivFinThree.symm 0 = .conv1x1 := rfl
@[simp, grind =] lemma nasOpEquivFinThree_symm_one : nasOpEquivFinThree.symm 1 = .conv3x3 := rfl
@[simp, grind =]
lemma nasOpEquivFinThree_symm_two : nasOpEquivFinThree.symm 2 = .maxpool3x3 := rfl

@[simp]
theorem card_nasOp : Fintype.card NasOp = 3 := by
  simpa using Fintype.card_congr nasOpEquivFinThree

/-- A valid NAS-Bench-101 cell architecture with at most `V` vertices, at most `M` directed edges,
and `S` intermediate operation choices, modeled on a finite acyclic digraph in which every vertex
lies on a directed path from `src` to `dst`. -/
structure NasCell (V M S : ℕ) where
  /-- Finite vertex type of the cell. -/
  Vertex : Type
  /-- Fintype instance on `Vertex`. -/
  [fintypeVertex : Fintype Vertex]
  /-- Directed graph structure on `Vertex`. -/
  digraph : Digraph Vertex
  /-- Designated input vertex. -/
  src : Vertex
  /-- Designated output vertex. -/
  dst : Vertex
  /-- Operation assigned to each intermediate vertex distinct from `src` and `dst`. -/
  op : {v : Vertex // v ≠ src ∧ v ≠ dst} → Fin S
  /-- Input and output vertices are distinct. -/
  src_ne_dst : src ≠ dst
  /-- Number of vertices is at most `V`. -/
  card_le : Fintype.card Vertex ≤ V
  /-- Underlying directed graph is acyclic. -/
  isAcyclic : digraph.IsAcyclic
  /-- Total number of directed edges is at most `M`. -/
  arcCount_le : digraph.arcCount ≤ M
  /-- Every vertex lies on a directed path from `src` to `dst`. -/
  on_src_dst_path : ∀ v : Vertex,
    ReflTransGen digraph.Adj src v ∧ ReflTransGen digraph.Adj v dst

/-- `Fintype` instance on the vertex type `C.Vertex` of a `NasCell`. -/
instance instFintypeNasCellVertex {V M S : ℕ} (C : NasCell V M S) : Fintype C.Vertex :=
  C.fintypeVertex

/-- Every valid NAS-Bench-101 cell has at least `2` vertices (`src` and `dst`). -/
theorem NasCell.two_le_card {V M S : ℕ} (C : NasCell V M S) : 2 ≤ Fintype.card C.Vertex := by
  have h1 : 1 < Fintype.card C.Vertex := Fintype.one_lt_card_iff.mpr ⟨C.src, C.dst, C.src_ne_dst⟩
  omega

/-- Every NAS-Bench-101 cell parameter `V` hosting a valid cell satisfies `2 ≤ V`. -/
theorem NasCell.two_le_V {V M S : ℕ} (C : NasCell V M S) : 2 ≤ V :=
  C.two_le_card.trans C.card_le

/-- The designated input vertex `C.src` has no incoming arcs. -/
theorem NasCell.isSource_src {V M S : ℕ} (C : NasCell V M S) : C.digraph.IsSource C.src := by
  rw [Digraph.isSource_iff]
  intro u husrc
  exact C.isAcyclic C.src (TransGen.tail' (C.on_src_dst_path u).1 husrc)

/-- The designated output vertex `C.dst` has no outgoing arcs. -/
theorem NasCell.isSink_dst {V M S : ℕ} (C : NasCell V M S) : C.digraph.IsSink C.dst := by
  rw [Digraph.isSink_iff]
  intro w hdstw
  exact C.isAcyclic C.dst (TransGen.head' hdstw (C.on_src_dst_path w).2)

/-- `C.src` is the unique source vertex in `C.digraph`. -/
theorem NasCell.isSource_iff {V M S : ℕ} (C : NasCell V M S) {v : C.Vertex} :
    C.digraph.IsSource v ↔ v = C.src :=
  ⟨fun hv ↦ (hv.eq_of_reflTransGen (C.on_src_dst_path v).1).symm, fun h ↦ h ▸ C.isSource_src⟩

/-- `C.dst` is the unique sink vertex in `C.digraph`. -/
theorem NasCell.isSink_iff {V M S : ℕ} (C : NasCell V M S) {v : C.Vertex} :
    C.digraph.IsSink v ↔ v = C.dst :=
  ⟨fun hv ↦ (hv.eq_of_reflTransGen (C.on_src_dst_path v).2).symm, fun h ↦ h ▸ C.isSink_dst⟩

/-- `C.src` is the unique vertex with in-degree `0` in `C.digraph`. -/
theorem NasCell.inDegree_eq_zero_iff {V M S : ℕ} (C : NasCell V M S) {v : C.Vertex} :
    C.digraph.inDegree v = 0 ↔ v = C.src :=
  (Digraph.isSource_iff_inDegree_eq_zero).symm.trans C.isSource_iff

/-- `C.dst` is the unique vertex with out-degree `0` in `C.digraph`. -/
theorem NasCell.outDegree_eq_zero_iff {V M S : ℕ} (C : NasCell V M S) {v : C.Vertex} :
    C.digraph.outDegree v = 0 ↔ v = C.dst :=
  (Digraph.isSink_iff_outDegree_eq_zero).symm.trans C.isSink_iff

/-- Any topological numbering `σ : C.Vertex ≃ Fin (Fintype.card C.Vertex)` sends `C.src` to `0`. -/
theorem NasCell.equiv_fin_src_val {V M S : ℕ} (C : NasCell V M S)
    (σ : C.Vertex ≃ Fin (Fintype.card C.Vertex))
    (hσ : ∀ ⦃u v : C.Vertex⦄, C.digraph.Adj u v → σ u < σ v) :
    (σ C.src).1 = 0 := by
  have hk : 0 < Fintype.card C.Vertex := Nat.lt_of_lt_of_le (by decide) C.two_le_card
  let u₀ : C.Vertex := σ.symm ⟨0, hk⟩
  have hsrc : C.digraph.IsSource u₀ := by
    rw [Digraph.isSource_iff]
    intro w hwu
    have hlt := hσ hwu
    have h0 : (σ u₀).1 = 0 := by simp [u₀]
    omega
  rw [← C.isSource_iff.mp hsrc]
  simp [u₀]

/-- Any topological numbering `σ : C.Vertex ≃ Fin (Fintype.card C.Vertex)` sends `C.dst` to
`Fintype.card C.Vertex - 1`. -/
theorem NasCell.equiv_fin_dst_val {V M S : ℕ} (C : NasCell V M S)
    (σ : C.Vertex ≃ Fin (Fintype.card C.Vertex))
    (hσ : ∀ ⦃u v : C.Vertex⦄, C.digraph.Adj u v → σ u < σ v) :
    (σ C.dst).1 = Fintype.card C.Vertex - 1 := by
  have hk : 2 ≤ Fintype.card C.Vertex := C.two_le_card
  let v₀ : C.Vertex := σ.symm ⟨Fintype.card C.Vertex - 1, by omega⟩
  have hdst : C.digraph.IsSink v₀ := by
    rw [Digraph.isSink_iff]
    intro w hvw
    have hlt := hσ hvw
    have hv₀ : (σ v₀).1 = Fintype.card C.Vertex - 1 := by simp [v₀]
    have hwl : (σ w).1 < Fintype.card C.Vertex := (σ w).isLt
    omega
  rw [← C.isSink_iff.mp hdst]
  simp [v₀]

/-- `Fin.last` form of `NasCell.equiv_fin_dst_val` when `Fintype.card C.Vertex = n + 1`. -/
theorem NasCell.equiv_fin_dst_eq_last {V M S n : ℕ} (C : NasCell V M S)
    (hcard : Fintype.card C.Vertex = n + 1)
    (σ : C.Vertex ≃ Fin (Fintype.card C.Vertex))
    (hσ : ∀ ⦃u v : C.Vertex⦄, C.digraph.Adj u v → σ u < σ v) :
    Fin.cast hcard (σ C.dst) = Fin.last n := by
  ext
  simpa [hcard] using C.equiv_fin_dst_val σ hσ

/-- An isomorphism between NAS-Bench-101 cells `C₁` and `C₂`: a digraph isomorphism preserving
`src`, `dst`, and intermediate vertex operations `op`. -/
structure NasCellIso {V M S : ℕ} (C₁ C₂ : NasCell V M S) where
  /-- Underlying digraph isomorphism on vertex sets. -/
  toDigraphIso : C₁.digraph.Iso C₂.digraph
  /-- Preservation of the input vertex. -/
  map_src : toDigraphIso C₁.src = C₂.src
  /-- Preservation of the output vertex. -/
  map_dst : toDigraphIso C₁.dst = C₂.dst
  /-- Preservation of intermediate node operations. -/
  map_op : ∀ (v : C₁.Vertex) (hs : v ≠ C₁.src) (hd : v ≠ C₁.dst),
    C₂.op ⟨toDigraphIso v,
      fun h ↦ hs (toDigraphIso.injective (h.trans map_src.symm)),
      fun h ↦ hd (toDigraphIso.injective (h.trans map_dst.symm))⟩ =
    C₁.op ⟨v, hs, hd⟩

@[ext]
theorem NasCellIso.ext {V M S : ℕ} {C₁ C₂ : NasCell V M S} {e₁ e₂ : NasCellIso C₁ C₂}
    (h : ∀ v : C₁.Vertex, e₁.toDigraphIso v = e₂.toDigraphIso v) : e₁ = e₂ := by
  cases e₁ with
  | mk iso₁ ms₁ md₁ mo₁ =>
    cases e₂ with
    | mk iso₂ ms₂ md₂ mo₂ =>
      have hiso : iso₁ = iso₂ := RelIso.ext h
      subst hiso
      rfl

/-- Identity isomorphism on a NAS-Bench-101 cell. -/
def NasCellIso.refl {V M S : ℕ} (C : NasCell V M S) : NasCellIso C C where
  toDigraphIso := RelIso.refl C.digraph.Adj
  map_src := rfl
  map_dst := rfl
  map_op _ _ _ := rfl

/-- Inverse of a NAS-Bench-101 cell isomorphism. -/
def NasCellIso.symm {V M S : ℕ} {C₁ C₂ : NasCell V M S} (e : NasCellIso C₁ C₂) :
    NasCellIso C₂ C₁ where
  toDigraphIso := e.toDigraphIso.symm
  map_src := e.toDigraphIso.symm_apply_eq.mpr e.map_src.symm
  map_dst := e.toDigraphIso.symm_apply_eq.mpr e.map_dst.symm
  map_op w hs hd := by
    have hs' : e.toDigraphIso.symm w ≠ C₁.src := fun h ↦
      hs ((e.toDigraphIso.symm_apply_eq.mp h).trans e.map_src)
    have hd' : e.toDigraphIso.symm w ≠ C₁.dst := fun h ↦
      hd ((e.toDigraphIso.symm_apply_eq.mp h).trans e.map_dst)
    have h := e.map_op (e.toDigraphIso.symm w) hs' hd'
    have hval : C₂.op ⟨e.toDigraphIso (e.toDigraphIso.symm w),
        fun h1 ↦ hs' (e.toDigraphIso.injective (h1.trans e.map_src.symm)),
        fun h2 ↦ hd' (e.toDigraphIso.injective (h2.trans e.map_dst.symm))⟩ =
        C₂.op ⟨w, hs, hd⟩ :=
      congrArg C₂.op (Subtype.ext (e.toDigraphIso.apply_symm_apply w))
    exact h.symm.trans hval

/-- Composition of two NAS-Bench-101 cell isomorphisms. -/
def NasCellIso.trans {V M S : ℕ} {C₁ C₂ C₃ : NasCell V M S}
    (e₁ : NasCellIso C₁ C₂) (e₂ : NasCellIso C₂ C₃) : NasCellIso C₁ C₃ where
  toDigraphIso := e₁.toDigraphIso.trans e₂.toDigraphIso
  map_src := by simp [e₁.map_src, e₂.map_src]
  map_dst := by simp [e₁.map_dst, e₂.map_dst]
  map_op v hs hd := by
    have hs2 : e₁.toDigraphIso v ≠ C₂.src := fun h ↦
      hs (e₁.toDigraphIso.injective (h.trans e₁.map_src.symm))
    have hd2 : e₁.toDigraphIso v ≠ C₂.dst := fun h ↦
      hd (e₁.toDigraphIso.injective (h.trans e₁.map_dst.symm))
    exact (e₂.map_op (e₁.toDigraphIso v) hs2 hd2).trans (e₁.map_op v hs hd)

@[simp]
theorem NasCellIso.refl_toDigraphIso {V M S : ℕ} (C : NasCell V M S) :
    (NasCellIso.refl C).toDigraphIso = RelIso.refl C.digraph.Adj := rfl

@[simp]
theorem NasCellIso.symm_toDigraphIso {V M S : ℕ} {C₁ C₂ : NasCell V M S} (e : NasCellIso C₁ C₂) :
    e.symm.toDigraphIso = e.toDigraphIso.symm := rfl

@[simp]
theorem NasCellIso.trans_toDigraphIso {V M S : ℕ} {C₁ C₂ C₃ : NasCell V M S}
    (e₁ : NasCellIso C₁ C₂) (e₂ : NasCellIso C₂ C₃) :
    (e₁.trans e₂).toDigraphIso = e₁.toDigraphIso.trans e₂.toDigraphIso := rfl

/-- Cell isomorphisms preserve and reflect directed adjacency. -/
theorem NasCellIso.map_adj_iff {V M S : ℕ} {C₁ C₂ : NasCell V M S} (e : NasCellIso C₁ C₂)
    (u v : C₁.Vertex) :
    C₂.digraph.Adj (e.toDigraphIso u) (e.toDigraphIso v) ↔ C₁.digraph.Adj u v :=
  e.toDigraphIso.map_rel_iff

/-- Setoid of NAS-Bench-101 cells up to cell isomorphism. -/
def nasCellSetoid (V M S : ℕ) : Setoid (NasCell V M S) where
  r C₁ C₂ := Nonempty (NasCellIso C₁ C₂)
  iseqv :=
    { refl := fun C ↦ ⟨NasCellIso.refl C⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

@[simp, grind =]
theorem nasCellSetoid_iff {V M S : ℕ} {C₁ C₂ : NasCell V M S} :
    nasCellSetoid V M S C₁ C₂ ↔ Nonempty (NasCellIso C₁ C₂) := Iff.rfl

end Domain

/-! ### Literal Printed MILP `(1)–(7)` and Infeasibility Erratum -/

section PrintedMilp

/-- Shared core `(1)`–`(5)` of the NAS-Bench-101 MILP: binary variables, input/output clamping
`(1)`, one-hot encoding `(2)`, edge budget `(3)`, and null-node disconnection `(4)`–`(5)`. -/
def SatisfiesNasBenchCore (V M S : ℕ) (m : Fin V → Fin V → ℝ)
    (w : Fin V → Fin S → ℝ) (z : Fin V → ℝ) : Prop :=
  (∀ i j : Fin V, i < j → IsBinary (m i j)) ∧
  (∀ i : Fin V, ∀ k : Fin S, IsBinary (w i k)) ∧
  (∀ i : Fin V, IsBinary (z i)) ∧
  (∀ hV : 2 ≤ V,
    (∀ k : Fin S, w ⟨0, by omega⟩ k = 0 ∧ w ⟨V - 1, by omega⟩ k = 0) ∧
    z ⟨0, by omega⟩ = 0 ∧ z ⟨V - 1, by omega⟩ = 0) ∧
  (∀ i : Fin V, 0 < i.1 → i.1 + 1 < V → z i + ∑ k : Fin S, w i k = 1) ∧
  (∑ i : Fin V, ∑ j : Fin V, if i < j then m i j else 0) ≤ (M : ℝ) ∧
  (∀ i j : Fin V, i < j → m i j ≤ 1 - z j) ∧
  (∀ i j : Fin V, i < j → m i j ≤ 1 - z i)

lemma satisfiesNasBenchCore_def (V M S : ℕ) (m : Fin V → Fin V → ℝ)
    (w : Fin V → Fin S → ℝ) (z : Fin V → ℝ) :
    SatisfiesNasBenchCore V M S m w z =
      ((∀ i j : Fin V, i < j → IsBinary (m i j)) ∧
      (∀ i : Fin V, ∀ k : Fin S, IsBinary (w i k)) ∧ (∀ i : Fin V, IsBinary (z i)) ∧
      (∀ hV : 2 ≤ V, (∀ k : Fin S, w ⟨0, by omega⟩ k = 0 ∧ w ⟨V - 1, by omega⟩ k = 0) ∧
        z ⟨0, by omega⟩ = 0 ∧ z ⟨V - 1, by omega⟩ = 0) ∧
      (∀ i : Fin V, 0 < i.1 → i.1 + 1 < V → z i + ∑ k : Fin S, w i k = 1) ∧
      (∑ i : Fin V, ∑ j : Fin V, if i < j then m i j else 0) ≤ (M : ℝ) ∧
      (∀ i j : Fin V, i < j → m i j ≤ 1 - z j) ∧ (∀ i j : Fin V, i < j → m i j ≤ 1 - z i)) := rfl

@[simp, grind =]
theorem satisfiesNasBenchCore_iff (V M S : ℕ) (m : Fin V → Fin V → ℝ)
    (w : Fin V → Fin S → ℝ) (z : Fin V → ℝ) :
    SatisfiesNasBenchCore V M S m w z ↔
      (∀ i j : Fin V, i < j → IsBinary (m i j)) ∧
      (∀ i : Fin V, ∀ k : Fin S, IsBinary (w i k)) ∧ (∀ i : Fin V, IsBinary (z i)) ∧
      (∀ hV : 2 ≤ V, (∀ k : Fin S, w ⟨0, by omega⟩ k = 0 ∧ w ⟨V - 1, by omega⟩ k = 0) ∧
        z ⟨0, by omega⟩ = 0 ∧ z ⟨V - 1, by omega⟩ = 0) ∧
      (∀ i : Fin V, 0 < i.1 → i.1 + 1 < V → z i + ∑ k : Fin S, w i k = 1) ∧
      (∑ i : Fin V, ∑ j : Fin V, if i < j then m i j else 0) ≤ (M : ℝ) ∧
      (∀ i j : Fin V, i < j → m i j ≤ 1 - z j) ∧ (∀ i j : Fin V, i < j → m i j ≤ 1 - z i) :=
  Iff.rfl

/-- Literal printed encoding of the NAS-Bench-101 MILP constraints `(1)`–`(7)` where incoming flow
`(6)` ranges over all `j : Fin V` (`1 ≤ j ≤ V`) and outgoing flow `(7)` ranges over all
`i : Fin V` (`1 ≤ i ≤ V`). -/
def SatisfiesNasBenchMilpPrinted (V M S : ℕ) (m : Fin V → Fin V → ℝ)
    (w : Fin V → Fin S → ℝ) (z : Fin V → ℝ) : Prop :=
  SatisfiesNasBenchCore V M S m w z ∧
  (∀ j : Fin V, 1 - z j ≤ ∑ i : Fin V, if i < j then m i j else 0) ∧
  (∀ i : Fin V, 1 - z i ≤ ∑ j : Fin V, if i < j then m i j else 0)

lemma satisfiesNasBenchMilpPrinted_def (V M S : ℕ) (m : Fin V → Fin V → ℝ)
    (w : Fin V → Fin S → ℝ) (z : Fin V → ℝ) :
    SatisfiesNasBenchMilpPrinted V M S m w z =
      (SatisfiesNasBenchCore V M S m w z ∧
      (∀ j : Fin V, 1 - z j ≤ ∑ i : Fin V, if i < j then m i j else 0) ∧
      (∀ i : Fin V, 1 - z i ≤ ∑ j : Fin V, if i < j then m i j else 0)) := rfl

@[simp, grind =]
theorem satisfiesNasBenchMilpPrinted_iff (V M S : ℕ) (m : Fin V → Fin V → ℝ)
    (w : Fin V → Fin S → ℝ) (z : Fin V → ℝ) :
    SatisfiesNasBenchMilpPrinted V M S m w z ↔
      SatisfiesNasBenchCore V M S m w z ∧
      (∀ j : Fin V, 1 - z j ≤ ∑ i : Fin V, if i < j then m i j else 0) ∧
      (∀ i : Fin V, 1 - z i ≤ ∑ j : Fin V, if i < j then m i j else 0) := Iff.rfl

/-- At `j = 0` (`1`-indexed `j = 1`), the literal incoming flow constraint `(6)` evaluates to
`1 ≤ 0`. -/
theorem SatisfiesNasBenchMilpPrinted.flowin_zero_absurd {V M S : ℕ} (hV : 2 ≤ V)
    {m : Fin V → Fin V → ℝ} {w : Fin V → Fin S → ℝ} {z : Fin V → ℝ}
    (h : SatisfiesNasBenchMilpPrinted V M S m w z) : (1 : ℝ) ≤ 0 := by
  have hz0 : z ⟨0, by omega⟩ = 0 := (h.1.2.2.2.1 hV).2.1
  have h6 := h.2.1 ⟨0, by omega⟩
  have hsum : (∑ i : Fin V, if i < ⟨0, by omega⟩ then m i ⟨0, by omega⟩ else (0 : ℝ)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have hnot : ¬ i < ⟨0, by omega⟩ := fun hlt ↦ by change i.1 < 0 at hlt; omega
      simp [hnot]
  linarith

/-- At `i = V - 1` (`1`-indexed `i = V`), the literal outgoing flow constraint `(7)` evaluates to
`1 ≤ 0`. -/
theorem SatisfiesNasBenchMilpPrinted.flowout_last_absurd {V M S : ℕ} (hV : 2 ≤ V)
    {m : Fin V → Fin V → ℝ} {w : Fin V → Fin S → ℝ} {z : Fin V → ℝ}
    (h : SatisfiesNasBenchMilpPrinted V M S m w z) : (1 : ℝ) ≤ 0 := by
  have hzL : z ⟨V - 1, by omega⟩ = 0 := (h.1.2.2.2.1 hV).2.2
  have h7 := h.2.2 ⟨V - 1, by omega⟩
  have hsum :
      (∑ j : Fin V, if ⟨V - 1, by omega⟩ < j then m ⟨V - 1, by omega⟩ j else (0 : ℝ)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      have hnot : ¬ ⟨V - 1, by omega⟩ < j := fun hlt ↦ by
        have := j.isLt; change V - 1 < j.1 at hlt; omega
      simp [hnot]
  linarith

/-- Erratum theorem: for all `V ≥ 2`, `M`, `S`, and any `(m, w, z)`, the literal printed MILP
constraints `(1)`–`(7)` are unsatisfiable (both `j = 0` in `(6)` and `i = V - 1` in `(7)` yield
`1 ≤ 0`). -/
theorem not_satisfiesNasBenchMilpPrinted {V : ℕ} (hV : 2 ≤ V) (M S : ℕ)
    (m : Fin V → Fin V → ℝ) (w : Fin V → Fin S → ℝ) (z : Fin V → ℝ) :
    ¬ SatisfiesNasBenchMilpPrinted V M S m w z :=
  fun h ↦ absurd (h.flowin_zero_absurd hV) (by norm_num)

end PrintedMilp

/-! ### Repaired NAS-Bench-101 MILP `(1)–(7')` and Symmetry Breaking `(8)` -/

section RepairedMilp

/-- Repaired exact MILP characterization `(1)`–`(7')` of valid NAS-Bench-101 cell architectures
with at most `V` nodes, at most `M` edges, and `S` intermediate operation choices, restricting
`(6')` to `0 < j.1` (`1 < j ≤ V`) and `(7')` to `i.1 + 1 < V` (`1 ≤ i < V`), and requiring `2 ≤ V`
so the input node `0` and output node `V - 1` are distinct. -/
def SatisfiesNasBenchMilp (V M S : ℕ) (m : Fin V → Fin V → ℝ)
    (w : Fin V → Fin S → ℝ) (z : Fin V → ℝ) : Prop :=
  2 ≤ V ∧ SatisfiesNasBenchCore V M S m w z ∧
  (∀ j : Fin V, 0 < j.1 → 1 - z j ≤ ∑ i : Fin V, if i < j then m i j else 0) ∧
  (∀ i : Fin V, i.1 + 1 < V → 1 - z i ≤ ∑ j : Fin V, if i < j then m i j else 0)

lemma satisfiesNasBenchMilp_def (V M S : ℕ) (m : Fin V → Fin V → ℝ)
    (w : Fin V → Fin S → ℝ) (z : Fin V → ℝ) :
    SatisfiesNasBenchMilp V M S m w z =
      (2 ≤ V ∧ SatisfiesNasBenchCore V M S m w z ∧
      (∀ j : Fin V, 0 < j.1 → 1 - z j ≤ ∑ i : Fin V, if i < j then m i j else 0) ∧
      (∀ i : Fin V, i.1 + 1 < V → 1 - z i ≤ ∑ j : Fin V, if i < j then m i j else 0)) := rfl

@[simp, grind =]
theorem satisfiesNasBenchMilp_iff (V M S : ℕ) (m : Fin V → Fin V → ℝ)
    (w : Fin V → Fin S → ℝ) (z : Fin V → ℝ) :
    SatisfiesNasBenchMilp V M S m w z ↔
      2 ≤ V ∧ SatisfiesNasBenchCore V M S m w z ∧
      (∀ j : Fin V, 0 < j.1 → 1 - z j ≤ ∑ i : Fin V, if i < j then m i j else 0) ∧
      (∀ i : Fin V, i.1 + 1 < V → 1 - z i ≤ ∑ j : Fin V, if i < j then m i j else 0) :=
  Iff.rfl

section Accessors
variable {V M S : ℕ} {m : Fin V → Fin V → ℝ} {w : Fin V → Fin S → ℝ} {z : Fin V → ℝ}

lemma SatisfiesNasBenchMilp.two_le (h : SatisfiesNasBenchMilp V M S m w z) : 2 ≤ V := h.1

lemma SatisfiesNasBenchMilp.m_binary (h : SatisfiesNasBenchMilp V M S m w z)
    {i j : Fin V} (hij : i < j) : IsBinary (m i j) := h.2.1.1 i j hij

lemma SatisfiesNasBenchMilp.w_binary (h : SatisfiesNasBenchMilp V M S m w z)
    (i : Fin V) (k : Fin S) : IsBinary (w i k) := h.2.1.2.1 i k

lemma SatisfiesNasBenchMilp.z_binary (h : SatisfiesNasBenchMilp V M S m w z) (i : Fin V) :
    IsBinary (z i) := h.2.1.2.2.1 i

lemma SatisfiesNasBenchMilp.w_zero_eq_zero (h : SatisfiesNasBenchMilp V M S m w z) (k : Fin S) :
    w ⟨0, Nat.lt_of_lt_of_le (by decide) h.two_le⟩ k = 0 := (h.2.1.2.2.2.1 h.two_le).1 k |>.1

lemma SatisfiesNasBenchMilp.w_last_eq_zero (h : SatisfiesNasBenchMilp V M S m w z) (k : Fin S) :
    w ⟨V - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) h.two_le) Nat.one_pos⟩ k = 0 :=
  (h.2.1.2.2.2.1 h.two_le).1 k |>.2

lemma SatisfiesNasBenchMilp.z_zero_eq_zero (h : SatisfiesNasBenchMilp V M S m w z) :
    z ⟨0, Nat.lt_of_lt_of_le (by decide) h.two_le⟩ = 0 := (h.2.1.2.2.2.1 h.two_le).2.1

lemma SatisfiesNasBenchMilp.z_last_eq_zero (h : SatisfiesNasBenchMilp V M S m w z) :
    z ⟨V - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) h.two_le) Nat.one_pos⟩ = 0 :=
  (h.2.1.2.2.2.1 h.two_le).2.2

lemma SatisfiesNasBenchMilp.onehot (h : SatisfiesNasBenchMilp V M S m w z)
    {i : Fin V} (hi0 : 0 < i.1) (hiV : i.1 + 1 < V) : z i + ∑ k : Fin S, w i k = 1 :=
  h.2.1.2.2.2.2.1 i hi0 hiV

lemma SatisfiesNasBenchMilp.arcCount_sum_le (h : SatisfiesNasBenchMilp V M S m w z) :
    (∑ i : Fin V, ∑ j : Fin V, if i < j then m i j else 0) ≤ (M : ℝ) :=
  h.2.1.2.2.2.2.2.1

lemma SatisfiesNasBenchMilp.nullin (h : SatisfiesNasBenchMilp V M S m w z)
    {i j : Fin V} (hij : i < j) : m i j ≤ 1 - z j := h.2.1.2.2.2.2.2.2.1 i j hij

lemma SatisfiesNasBenchMilp.nullout (h : SatisfiesNasBenchMilp V M S m w z)
    {i j : Fin V} (hij : i < j) : m i j ≤ 1 - z i := h.2.1.2.2.2.2.2.2.2 i j hij

lemma SatisfiesNasBenchMilp.flowin (h : SatisfiesNasBenchMilp V M S m w z)
    {j : Fin V} (hj : 0 < j.1) : 1 - z j ≤ ∑ i : Fin V, if i < j then m i j else 0 :=
  h.2.2.1 j hj

lemma SatisfiesNasBenchMilp.flowout (h : SatisfiesNasBenchMilp V M S m w z)
    {i : Fin V} (hi : i.1 + 1 < V) : 1 - z i ≤ ∑ j : Fin V, if i < j then m i j else 0 :=
  h.2.2.2 i hi

end Accessors

/-- Symmetry-breaking constraints `(8)` forcing null vertices to follow active intermediate
vertices: `z_i ≤ z_{i+1}` for all `1 < i < V - 1` (`0 < i.1` and `i.1 + 2 < V` in `Fin V`). -/
def SatisfiesNasBenchSymmetry (V : ℕ) (z : Fin V → ℝ) : Prop :=
  ∀ i : Fin V, 0 < i.1 → ∀ hi2 : i.1 + 2 < V, z i ≤ z ⟨i.1 + 1, by omega⟩

lemma satisfiesNasBenchSymmetry_def (V : ℕ) (z : Fin V → ℝ) :
    SatisfiesNasBenchSymmetry V z =
      ∀ i : Fin V, 0 < i.1 → ∀ hi2 : i.1 + 2 < V, z i ≤ z ⟨i.1 + 1, by omega⟩ := rfl

@[simp, grind =]
theorem satisfiesNasBenchSymmetry_iff (V : ℕ) (z : Fin V → ℝ) :
    SatisfiesNasBenchSymmetry V z ↔
      ∀ i : Fin V, 0 < i.1 → ∀ hi2 : i.1 + 2 < V, z i ≤ z ⟨i.1 + 1, by omega⟩ := Iff.rfl

/-- Under `SatisfiesNasBenchSymmetry V z`, `z` is monotone nondecreasing across intermediate
vertices `0 < i.1 ≤ j.1 < V - 1`. -/
theorem SatisfiesNasBenchSymmetry.mono {V : ℕ} {z : Fin V → ℝ}
    (hsym : SatisfiesNasBenchSymmetry V z) {i j : Fin V}
    (hi0 : 0 < i.1) (hjV : j.1 + 1 < V) (hij : i ≤ j) : z i ≤ z j := by
  have hdiff : ∀ d : ℕ, ∀ a b : Fin V, 0 < a.1 → b.1 + 1 < V → a.1 + d = b.1 → z a ≤ z b := by
    intro d
    induction d with
    | zero =>
      intro a b _ _ hab
      rw [Fin.ext hab]
    | succ d ih =>
      intro a b ha0 hbV hab
      have ha' : (⟨a.1 + 1, by have := b.isLt; omega⟩ : Fin V).1 = a.1 + 1 := rfl
      have hstep : z a ≤ z ⟨a.1 + 1, by have := b.isLt; omega⟩ := hsym a ha0 (by omega)
      have hrest : z ⟨a.1 + 1, by have := b.isLt; omega⟩ ≤ z b :=
        ih ⟨a.1 + 1, by have := b.isLt; omega⟩ b (by omega) hbV (by omega)
      exact hstep.trans hrest
  exact hdiff (j.1 - i.1) i j hi0 hjV (Nat.add_sub_of_le hij)

/-- Under `SatisfiesNasBenchSymmetry V z`, every non-null (`z i = 0`) node with `i + 1 < V`
precedes every null (`z j = 1`) node with `0 < j`. -/
theorem SatisfiesNasBenchSymmetry.lt_of_zero_of_one {V : ℕ} {z : Fin V → ℝ}
    (hsym : SatisfiesNasBenchSymmetry V z) {i j : Fin V}
    (hiV : i.1 + 1 < V) (hj0 : 0 < j.1) (hzi : z i = 0) (hzj : z j = 1) : i < j := by
  by_contra hnot
  have hle : z j ≤ z i := hsym.mono hj0 hiV (le_of_not_gt hnot)
  linarith

end RepairedMilp

/-! ### Soundness: Disconnection, Acyclicity, Path Reachability, and Cell Decoding -/

section Soundness

/-- Null-node incoming disconnection: if `i < j` and `z j = 1`, then `m i j = 0`. -/
theorem SatisfiesNasBenchMilp.eq_zero_of_z_eq_one_right {V M S : ℕ}
    {m : Fin V → Fin V → ℝ} {w : Fin V → Fin S → ℝ} {z : Fin V → ℝ}
    (h : SatisfiesNasBenchMilp V M S m w z) {i j : Fin V} (hij : i < j) (hzj : z j = 1) :
    m i j = 0 := by
  have hle : m i j ≤ 0 := by linarith [h.nullin hij]
  rcases h.m_binary hij with hm | hm <;> linarith

/-- Null-node outgoing disconnection: if `i < j` and `z i = 1`, then `m i j = 0`. -/
theorem SatisfiesNasBenchMilp.eq_zero_of_z_eq_one_left {V M S : ℕ}
    {m : Fin V → Fin V → ℝ} {w : Fin V → Fin S → ℝ} {z : Fin V → ℝ}
    (h : SatisfiesNasBenchMilp V M S m w z) {i j : Fin V} (hij : i < j) (hzi : z i = 1) :
    m i j = 0 := by
  have hle : m i j ≤ 0 := by linarith [h.nullout hij]
  rcases h.m_binary hij with hm | hm <;> linarith

/-- Any active arc `m i j = 1` with `i < j` joins two non-null nodes (`z i = 0` and `z j = 0`). -/
theorem SatisfiesNasBenchMilp.z_eq_zero_of_m_eq_one {V M S : ℕ}
    {m : Fin V → Fin V → ℝ} {w : Fin V → Fin S → ℝ} {z : Fin V → ℝ}
    (h : SatisfiesNasBenchMilp V M S m w z) {i j : Fin V} (hij : i < j) (hm : m i j = 1) :
    z i = 0 ∧ z j = 0 :=
  ⟨(h.z_binary i).eq_zero_of_ne_one fun hzi ↦ by linarith [h.eq_zero_of_z_eq_one_left hij hzi],
   (h.z_binary j).eq_zero_of_ne_one fun hzj ↦ by linarith [h.eq_zero_of_z_eq_one_right hij hzj]⟩

/-- The induced digraph on active (`z i = 0`) nodes of a MILP vector `(m, z)`, whose arcs are
upper-triangular entries `u.1 < v.1` with `m u.1 v.1 = 1`. -/
def activeDigraph {V : ℕ} (m : Fin V → Fin V → ℝ) (z : Fin V → ℝ) :
    Digraph {i : Fin V // z i = 0} where
  Adj u v := u.1 < v.1 ∧ m u.1 v.1 = 1

lemma activeDigraph_def {V : ℕ} (m : Fin V → Fin V → ℝ) (z : Fin V → ℝ) :
    activeDigraph m z = ⟨fun u v ↦ u.1 < v.1 ∧ m u.1 v.1 = 1⟩ := rfl

@[simp, grind =]
theorem activeDigraph_adj {V : ℕ} (m : Fin V → Fin V → ℝ) (z : Fin V → ℝ)
    (u v : {i : Fin V // z i = 0}) :
    (activeDigraph m z).Adj u v ↔ u.1 < v.1 ∧ m u.1 v.1 = 1 := Iff.rfl

/-- `activeDigraph m z` is always acyclic, because every arc strictly increases the vertex index in
`Fin V`. -/
theorem isAcyclic_activeDigraph {V : ℕ} (m : Fin V → Fin V → ℝ) (z : Fin V → ℝ) :
    (activeDigraph m z).IsAcyclic := by
  have hlt : ∀ {u v : {i : Fin V // z i = 0}},
      TransGen (activeDigraph m z).Adj u v → u.1 < v.1 := by
    intro u v ht
    induction ht with
    | single hadj => exact (activeDigraph_adj m z _ _).mp hadj |>.1
    | tail _ hadj ih => exact ih.trans ((activeDigraph_adj m z _ _).mp hadj |>.1)
  rw [Digraph.isAcyclic_iff]
  exact fun v hv ↦ lt_irrefl v.1 (hlt hv)

/-- Exact identity equating the real-cast arc count of `activeDigraph m z` with the MILP edge sum
whenever `m` is binary on `i < j` and `m i j = 1` forces `z i = 0` and `z j = 0`. -/
private theorem cast_arcCount_activeDigraph_eq_sum {V : ℕ} {m : Fin V → Fin V → ℝ}
    {z : Fin V → ℝ} (hm : ∀ i j : Fin V, i < j → IsBinary (m i j))
    (hz : ∀ i j : Fin V, i < j → m i j = 1 → z i = 0 ∧ z j = 0) :
    ((activeDigraph m z).arcCount : ℝ) = ∑ i : Fin V, ∑ j : Fin V, if i < j then m i j else 0 := by
  classical
  rw [Digraph.arcCount_eq_card_filter]
  let S : Finset (Fin V × Fin V) :=
    Finset.univ.filter fun p : Fin V × Fin V ↦ p.1 < p.2 ∧ m p.1 p.2 = 1
  have hcard :
      #{p : {i : Fin V // z i = 0} × {i : Fin V // z i = 0} | (activeDigraph m z).Adj p.1 p.2} =
        S.card := by
    refine Finset.card_bij (fun p _ ↦ (p.1.1, p.2.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, activeDigraph_adj] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
    · intro _ _ _ _ heq
      exact Prod.ext (Subtype.ext (congrArg Prod.fst heq)) (Subtype.ext (congrArg Prod.snd heq))
    · rintro ⟨i, j⟩ hij
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hij
      obtain ⟨hzi, hzj⟩ := hz i j hij.1 hij.2
      exact ⟨(⟨i, hzi⟩, ⟨j, hzj⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩
  rw [hcard, Finset.card_filter, Nat.cast_sum]
  have hterm : ∀ p : Fin V × Fin V,
      ((if p.1 < p.2 ∧ m p.1 p.2 = 1 then 1 else 0 : ℕ) : ℝ) =
        if p.1 < p.2 then m p.1 p.2 else 0 := by
    intro ⟨i, j⟩
    by_cases hij : i < j
    · rcases hm i j hij with hm0 | hm1
      · simp [hij, hm0]
      · simp [hm1]
    · simp [hij]
  calc
    ∑ p : Fin V × Fin V, ((if p.1 < p.2 ∧ m p.1 p.2 = 1 then 1 else 0 : ℕ) : ℝ)
        = ∑ p : Fin V × Fin V, if p.1 < p.2 then m p.1 p.2 else 0 :=
          Finset.sum_congr rfl fun p _ ↦ hterm p
    _ = ∑ i : Fin V, ∑ j : Fin V, if i < j then m i j else 0 :=
          Fintype.sum_prod_type fun p : Fin V × Fin V ↦ if p.1 < p.2 then m p.1 p.2 else 0

/-- The active digraph `activeDigraph m z` of any feasible MILP point has at most `M` edges. -/
theorem SatisfiesNasBenchMilp.arcCount_activeDigraph_le {V M S : ℕ}
    {m : Fin V → Fin V → ℝ} {w : Fin V → Fin S → ℝ} {z : Fin V → ℝ}
    (h : SatisfiesNasBenchMilp V M S m w z) :
    (activeDigraph m z).arcCount ≤ M := by
  have hcast : ((activeDigraph m z).arcCount : ℝ) ≤ (M : ℝ) := by
    rw [cast_arcCount_activeDigraph_eq_sum (fun _ _ hij ↦ h.m_binary hij)
      (fun _ _ hij hm1 ↦ h.z_eq_zero_of_m_eq_one hij hm1)]
    exact h.arcCount_sum_le
  exact Nat.cast_le.mp hcast

private theorem exists_lt_m_eq_one_of_one_le_sum {V : ℕ} {m : Fin V → Fin V → ℝ}
    {j : Fin V} (hbin : ∀ i : Fin V, i < j → IsBinary (m i j))
    (hsum : (1 : ℝ) ≤ ∑ i : Fin V, if i < j then m i j else 0) :
    ∃ i : Fin V, i < j ∧ m i j = 1 := by
  by_contra hnot
  push Not at hnot
  have hzero : (∑ i : Fin V, if i < j then m i j else (0 : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hij : i < j
    · simp [hij, (hbin i hij).eq_zero_of_ne_one (hnot i hij)]
    · simp [hij]
  linarith

private theorem exists_gt_m_eq_one_of_one_le_sum {V : ℕ} {m : Fin V → Fin V → ℝ}
    {i : Fin V} (hbin : ∀ j : Fin V, i < j → IsBinary (m i j))
    (hsum : (1 : ℝ) ≤ ∑ j : Fin V, if i < j then m i j else 0) :
    ∃ j : Fin V, i < j ∧ m i j = 1 := by
  by_contra hnot
  push Not at hnot
  have hzero : (∑ j : Fin V, if i < j then m i j else (0 : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i < j
    · simp [hij, (hbin j hij).eq_zero_of_ne_one (hnot j hij)]
    · simp [hij]
  linarith

/-- Every active vertex (`z u = 0`) is reachable from the input vertex `0` along
`activeDigraph m z`. -/
theorem SatisfiesNasBenchMilp.reflTransGen_src_activeDigraph {V M S : ℕ}
    {m : Fin V → Fin V → ℝ} {w : Fin V → Fin S → ℝ} {z : Fin V → ℝ}
    (h : SatisfiesNasBenchMilp V M S m w z) (u : {i : Fin V // z i = 0}) :
    ReflTransGen (activeDigraph m z).Adj
      ⟨⟨0, Nat.lt_of_lt_of_le (by decide) h.two_le⟩, h.z_zero_eq_zero⟩ u := by
  have hind : ∀ n : ℕ, ∀ u : {i : Fin V // z i = 0}, u.1.1 = n →
      ReflTransGen (activeDigraph m z).Adj
        ⟨⟨0, Nat.lt_of_lt_of_le (by decide) h.two_le⟩, h.z_zero_eq_zero⟩ u := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u hu
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · have heq : u = ⟨⟨0, Nat.lt_of_lt_of_le (by decide) h.two_le⟩, h.z_zero_eq_zero⟩ :=
          Subtype.ext (Fin.ext hu)
        rw [heq]
      · have hflow : (1 : ℝ) ≤ ∑ i : Fin V, if i < u.1 then m i u.1 else 0 := by
          linarith [h.flowin (hu ▸ hpos), u.2]
        obtain ⟨i, hiu, hmi⟩ :=
          exists_lt_m_eq_one_of_one_le_sum (fun _ hi ↦ h.m_binary hi) hflow
        obtain ⟨hzi, -⟩ := h.z_eq_zero_of_m_eq_one hiu hmi
        exact (ih i.1 (by rw [← hu]; exact hiu) ⟨i, hzi⟩ rfl).tail
          ((activeDigraph_adj m z ⟨i, hzi⟩ u).mpr ⟨hiu, hmi⟩)
  exact hind u.1.1 u rfl

/-- Every active vertex (`z u = 0`) reaches the output vertex `V - 1` along `activeDigraph m z`. -/
theorem SatisfiesNasBenchMilp.reflTransGen_activeDigraph_dst {V M S : ℕ}
    {m : Fin V → Fin V → ℝ} {w : Fin V → Fin S → ℝ} {z : Fin V → ℝ}
    (h : SatisfiesNasBenchMilp V M S m w z) (u : {i : Fin V // z i = 0}) :
    ReflTransGen (activeDigraph m z).Adj u
      ⟨⟨V - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) h.two_le) Nat.one_pos⟩,
        h.z_last_eq_zero⟩ := by
  have hV := h.two_le
  have hind : ∀ d : ℕ, ∀ u : {i : Fin V // z i = 0}, V - 1 - u.1.1 = d →
      ReflTransGen (activeDigraph m z).Adj u
        ⟨⟨V - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hV) Nat.one_pos⟩,
          h.z_last_eq_zero⟩ := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro u hu
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · have hult : u.1.1 < V := u.1.isLt
        have heq :
            u = ⟨⟨V - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hV) Nat.one_pos⟩,
              h.z_last_eq_zero⟩ := Subtype.ext (Fin.ext (by dsimp; omega))
        rw [heq]
      · have hult : u.1.1 < V := u.1.isLt
        have hflow : (1 : ℝ) ≤ ∑ j : Fin V, if u.1 < j then m u.1 j else 0 := by
          linarith [h.flowout (by omega : u.1.1 + 1 < V), u.2]
        obtain ⟨j, huj, hmj⟩ :=
          exists_gt_m_eq_one_of_one_le_sum (fun _ hj ↦ h.m_binary hj) hflow
        obtain ⟨-, hzj⟩ := h.z_eq_zero_of_m_eq_one huj hmj
        have hjlt : j.1 < V := j.isLt
        have hd_lt : V - 1 - j.1 < d := by change u.1.1 < j.1 at huj; omega
        exact (ih (V - 1 - j.1) hd_lt ⟨j, hzj⟩ rfl).head
          ((activeDigraph_adj m z u ⟨j, hzj⟩).mpr ⟨huj, hmj⟩)
  exact hind (V - 1 - u.1.1) u rfl

/-- There is always a positive-length directed path from input `0` to output `V - 1` using only
non-null nodes. -/
theorem SatisfiesNasBenchMilp.exists_directed_path_src_dst {V M S : ℕ}
    {m : Fin V → Fin V → ℝ} {w : Fin V → Fin S → ℝ} {z : Fin V → ℝ}
    (h : SatisfiesNasBenchMilp V M S m w z) :
    TransGen (activeDigraph m z).Adj
      ⟨⟨0, Nat.lt_of_lt_of_le (by decide) h.two_le⟩, h.z_zero_eq_zero⟩
      ⟨⟨V - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) h.two_le) Nat.one_pos⟩,
        h.z_last_eq_zero⟩ := by
  have hrt := h.reflTransGen_src_activeDigraph
    ⟨⟨V - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) h.two_le) Nat.one_pos⟩, h.z_last_eq_zero⟩
  rcases reflTransGen_iff_eq_or_transGen.mp hrt with heq | htr
  · have hV := h.two_le
    have h0 := congrArg (fun x : {i : Fin V // z i = 0} ↦ x.1.1) heq
    dsimp at h0
    omega
  · exact htr

/-- There is always a directed `TauCeti.ArrowWalk` from input `0` to output `V - 1` using only
non-null nodes. -/
theorem SatisfiesNasBenchMilp.nonempty_arrowWalk_src_dst {V M S : ℕ}
    {m : Fin V → Fin V → ℝ} {w : Fin V → Fin S → ℝ} {z : Fin V → ℝ}
    (h : SatisfiesNasBenchMilp V M S m w z) :
    Nonempty (TauCeti.ArrowWalk (activeDigraph m z).AdjHom
      ⟨⟨0, Nat.lt_of_lt_of_le (by decide) h.two_le⟩, h.z_zero_eq_zero⟩
      ⟨⟨V - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) h.two_le) Nat.one_pos⟩,
        h.z_last_eq_zero⟩) :=
  Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr h.exists_directed_path_src_dst.to_reflTransGen

private theorem existsUnique_eq_one_of_isBinary_sum_eq_one {S : ℕ} {f : Fin S → ℝ}
    (hbin : ∀ k : Fin S, IsBinary (f k)) (hsum : ∑ k : Fin S, f k = 1) :
    ∃! k : Fin S, f k = 1 := by
  have hex : ∃ k : Fin S, f k = 1 := by
    by_contra hnot
    push Not at hnot
    have hzero : ∑ k : Fin S, f k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ (hbin k).eq_zero_of_ne_one (hnot k)
    linarith
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, hk, fun k' hk' ↦ ?_⟩
  by_contra hne
  have hge : f k + f k' ≤ ∑ x : Fin S, f x := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({k, k'} : Finset _))
      fun x _ _ ↦ (hbin x).nonneg
    simpa [Finset.sum_pair (Ne.symm hne)] using hle
  linarith

/-- Every non-null intermediate vertex has a unique operation `k : Fin S` with `w i k = 1`. -/
theorem SatisfiesNasBenchMilp.existsUnique_op_eq_one {V M S : ℕ}
    {m : Fin V → Fin V → ℝ} {w : Fin V → Fin S → ℝ} {z : Fin V → ℝ}
    (h : SatisfiesNasBenchMilp V M S m w z) {i : Fin V}
    (hi0 : 0 < i.1) (hiV : i.1 + 1 < V) (hzi : z i = 0) :
    ∃! k : Fin S, w i k = 1 := by
  have hsum : ∑ k : Fin S, w i k = 1 := by linarith [h.onehot hi0 hiV]
  exact existsUnique_eq_one_of_isBinary_sum_eq_one (fun k ↦ h.w_binary i k) hsum

/-- Decode any feasible MILP point `(m, w, z)` satisfying `SatisfiesNasBenchMilp V M S m w z` into
a valid `NasCell V M S`. -/
noncomputable def toNasCell {V M S : ℕ} (m : Fin V → Fin V → ℝ) (w : Fin V → Fin S → ℝ)
    (z : Fin V → ℝ) (hsat : SatisfiesNasBenchMilp V M S m w z) : NasCell V M S where
  Vertex := {i : Fin V // z i = 0}
  digraph := activeDigraph m z
  src := ⟨⟨0, Nat.lt_of_lt_of_le (by decide) hsat.two_le⟩, hsat.z_zero_eq_zero⟩
  dst := ⟨⟨V - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsat.two_le) Nat.one_pos⟩,
    hsat.z_last_eq_zero⟩
  op v :=
    have hv0 : 0 < v.1.1.1 := by
      rcases Nat.eq_zero_or_pos v.1.1.1 with h0 | hpos
      · exact False.elim (v.2.1 (Subtype.ext (Fin.ext h0)))
      · exact hpos
    have hvV : v.1.1.1 + 1 < V := by
      have hV := hsat.two_le
      have hlt := v.1.1.isLt
      by_contra hnot
      exact v.2.2 (Subtype.ext (Fin.ext (by change v.1.1.1 = V - 1; omega)))
    Classical.choose (hsat.existsUnique_op_eq_one hv0 hvV v.1.2).exists
  src_ne_dst := by
    intro heq
    have hV := hsat.two_le
    have h0 := congrArg (fun x : {i : Fin V // z i = 0} ↦ x.1.1) heq
    change 0 = V - 1 at h0
    omega
  card_le := by simpa using (Fintype.card_subtype_le fun i : Fin V ↦ z i = 0)
  isAcyclic := isAcyclic_activeDigraph m z
  arcCount_le := hsat.arcCount_activeDigraph_le
  on_src_dst_path u :=
    ⟨hsat.reflTransGen_src_activeDigraph u, hsat.reflTransGen_activeDigraph_dst u⟩

@[simp]
theorem toNasCell_digraph {V M S : ℕ} (m : Fin V → Fin V → ℝ) (w : Fin V → Fin S → ℝ)
    (z : Fin V → ℝ) (hsat : SatisfiesNasBenchMilp V M S m w z) :
    (toNasCell m w z hsat).digraph = activeDigraph m z := rfl

@[simp]
theorem toNasCell_src {V M S : ℕ} (m : Fin V → Fin V → ℝ) (w : Fin V → Fin S → ℝ)
    (z : Fin V → ℝ) (hsat : SatisfiesNasBenchMilp V M S m w z) :
    (toNasCell m w z hsat).src =
      (⟨⟨0, Nat.lt_of_lt_of_le (by decide) hsat.two_le⟩, hsat.z_zero_eq_zero⟩ :
        {i : Fin V // z i = 0}) := rfl

@[simp]
theorem toNasCell_dst {V M S : ℕ} (m : Fin V → Fin V → ℝ) (w : Fin V → Fin S → ℝ)
    (z : Fin V → ℝ) (hsat : SatisfiesNasBenchMilp V M S m w z) :
    (toNasCell m w z hsat).dst =
      (⟨⟨V - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsat.two_le) Nat.one_pos⟩,
        hsat.z_last_eq_zero⟩ : {i : Fin V // z i = 0}) := rfl

@[simp]
theorem toNasCell_op_eq_iff {V M S : ℕ} (m : Fin V → Fin V → ℝ) (w : Fin V → Fin S → ℝ)
    (z : Fin V → ℝ) (hsat : SatisfiesNasBenchMilp V M S m w z)
    (v : {i : Fin V // z i = 0})
    (hs : v ≠ (toNasCell m w z hsat).src) (hd : v ≠ (toNasCell m w z hsat).dst)
    (k : Fin S) :
    (toNasCell m w z hsat).op ⟨v, hs, hd⟩ = k ↔ w v.1 k = 1 := by
  have hv0 : 0 < v.1.1 := by
    rcases Nat.eq_zero_or_pos v.1.1 with h0 | hpos
    · exact False.elim (hs (Subtype.ext (Fin.ext h0)))
    · exact hpos
  have hvV : v.1.1 + 1 < V := by
    have hV := hsat.two_le
    have hlt := v.1.isLt
    by_contra hnot
    exact hd (Subtype.ext (Fin.ext (by change v.1.1 = V - 1; omega)))
  have huniq := hsat.existsUnique_op_eq_one hv0 hvV v.2
  have hchosen : w v.1 ((toNasCell m w z hsat).op ⟨v, hs, hd⟩) = 1 :=
    Classical.choose_spec huniq.exists
  exact ⟨fun heq ↦ heq ▸ hchosen, fun hk ↦ huniq.unique hchosen hk⟩

end Soundness

/-! ### Completeness with Symmetry Breaking `(1)–(8)` and Canonicalization -/

section Completeness

private def canonicalEmbed {k V : ℕ} (hk : 2 ≤ k) (hkV : k ≤ V) (r : Fin k) : Fin V :=
  if r.1 + 1 = k then ⟨V - 1, by omega⟩ else ⟨r.1, by omega⟩

private theorem canonicalEmbed_strictMono {k V : ℕ} (hk : 2 ≤ k) (hkV : k ≤ V) :
    StrictMono (canonicalEmbed hk hkV) := by
  intro r₁ r₂ hlt
  have h1 := r₁.isLt
  have h2 := r₂.isLt
  dsimp only [canonicalEmbed]
  split_ifs <;> simp only [Fin.lt_def] at hlt ⊢ <;> omega

private theorem canonicalEmbed_zero {k V : ℕ} (hk : 2 ≤ k) (hkV : k ≤ V) :
    (canonicalEmbed hk hkV ⟨0, by omega⟩).1 = 0 := by
  simp [canonicalEmbed, show 0 + 1 ≠ k by omega]

private theorem canonicalEmbed_last {k V : ℕ} (hk : 2 ≤ k) (hkV : k ≤ V) :
    (canonicalEmbed hk hkV ⟨k - 1, by omega⟩).1 = V - 1 := by
  simp [canonicalEmbed, show k - 1 + 1 = k by omega]

private theorem canonicalEmbed_mem_range_iff {k V : ℕ} (hk : 2 ≤ k) (hkV : k ≤ V) (i : Fin V) :
    (∃ r : Fin k, canonicalEmbed hk hkV r = i) ↔ i.1 + 1 < k ∨ i.1 = V - 1 := by
  constructor
  · rintro ⟨r, rfl⟩
    have hr := r.isLt
    dsimp only [canonicalEmbed]
    split_ifs with hlast
    · exact Or.inr rfl
    · exact Or.inl (by dsimp; omega)
  · rintro (hik | hiV)
    · refine ⟨⟨i.1, by omega⟩, Fin.ext ?_⟩
      simp [canonicalEmbed, show i.1 + 1 ≠ k by omega]
    · refine ⟨⟨k - 1, by omega⟩, Fin.ext ?_⟩
      simp [canonicalEmbed, show k - 1 + 1 = k by omega, hiV]

private def canonicalUnembed {k V : ℕ} (hk : 2 ≤ k) (i : Fin V)
    (hi : i.1 + 1 < k ∨ i.1 = V - 1) : Fin k :=
  if hlast : i.1 = V - 1 then ⟨k - 1, by omega⟩
  else ⟨i.1, by have := hi.resolve_right hlast; omega⟩

private theorem canonicalEmbed_inv {k V : ℕ} (hk : 2 ≤ k) (hkV : k ≤ V) (i : Fin V)
    (hi : i.1 + 1 < k ∨ i.1 = V - 1) :
    canonicalEmbed hk hkV (canonicalUnembed hk i hi) = i := by
  ext
  dsimp only [canonicalUnembed]
  split_ifs with hlast
  · rw [canonicalEmbed_last hk hkV, hlast]
  · have hik : i.1 + 1 < k := hi.resolve_right hlast
    simp [canonicalEmbed, show i.1 + 1 ≠ k by omega]

private theorem canonicalEmbed_left_inv {k V : ℕ} (hk : 2 ≤ k) (hkV : k ≤ V) (r : Fin k) :
    canonicalUnembed hk (canonicalEmbed hk hkV r)
      ((canonicalEmbed_mem_range_iff hk hkV _).mp ⟨r, rfl⟩) = r := by
  apply (canonicalEmbed_strictMono hk hkV).injective
  exact canonicalEmbed_inv hk hkV _ ((canonicalEmbed_mem_range_iff hk hkV _).mp ⟨r, rfl⟩)

private def canonicalZ (k V : ℕ) (i : Fin V) : ℝ :=
  if i.1 + 1 < k ∨ i.1 = V - 1 then 0 else 1

private theorem canonicalZ_binary (k V : ℕ) (i : Fin V) : IsBinary (canonicalZ k V i) := by
  dsimp [canonicalZ]; split_ifs <;> [exact isBinary_zero; exact isBinary_one]

private theorem canonicalZ_symmetry (k V : ℕ) : SatisfiesNasBenchSymmetry V (canonicalZ k V) := by
  intro i hi0 hi2
  dsimp [canonicalZ]
  split_ifs with h1 h2 h2 <;> try exact le_rfl
  · exact zero_le_one
  · exfalso; rcases h2 with h2a | h2b
    · exact h1 (Or.inl (by omega))
    · change i.1 + 1 = V - 1 at h2b; omega

private theorem ite_lt_nonneg {V : ℕ} (p : Fin V → Fin V → ℝ)
    (hp : ∀ i j : Fin V, i < j → 0 ≤ p i j) (i j : Fin V) :
    0 ≤ if i < j then p i j else 0 := by
  split_ifs with hij
  · exact hp i j hij
  · exact le_rfl

private noncomputable def canonicalActiveEquiv {V M S : ℕ} (C : NasCell V M S)
    (σ : C.Vertex ≃ Fin (Fintype.card C.Vertex)) :
    C.Vertex ≃ {i : Fin V // canonicalZ (Fintype.card C.Vertex) V i = 0} := by
  classical
  let k := Fintype.card C.Vertex
  have hk : 2 ≤ k := C.two_le_card
  have hkV : k ≤ V := C.card_le
  let pos : C.Vertex → Fin V := fun v ↦ canonicalEmbed hk hkV (σ v)
  have hz_pos : ∀ v : C.Vertex, canonicalZ k V (pos v) = 0 := fun v ↦ by
    simp [canonicalZ, (canonicalEmbed_mem_range_iff hk hkV (pos v)).mp ⟨σ v, rfl⟩]
  have hz_mem : ∀ {i : Fin V}, canonicalZ k V i = 0 → i.1 + 1 < k ∨ i.1 = V - 1 := fun {i} hi ↦ by
    by_contra hnot
    have hz1 : canonicalZ k V i = 1 := by simp [canonicalZ, hnot]
    linarith
  exact
    { toFun := fun v ↦ ⟨pos v, hz_pos v⟩
      invFun := fun ⟨i, hi⟩ ↦ σ.symm (canonicalUnembed hk i (hz_mem hi))
      left_inv := fun v ↦ by simp [pos, canonicalEmbed_left_inv hk hkV]
      right_inv := fun ⟨i, hi⟩ ↦ by
        ext1
        exact (congrArg (canonicalEmbed hk hkV) (σ.apply_symm_apply _)).trans
          (canonicalEmbed_inv hk hkV i (hz_mem hi)) }

private noncomputable def canonicalM {V M S : ℕ} (C : NasCell V M S) [DecidableRel C.digraph.Adj]
    (e : C.Vertex ≃ {i : Fin V // canonicalZ (Fintype.card C.Vertex) V i = 0})
    (i j : Fin V) : ℝ :=
  if hi : canonicalZ (Fintype.card C.Vertex) V i = 0 then
    if hj : canonicalZ (Fintype.card C.Vertex) V j = 0 then
      if C.digraph.Adj (e.symm ⟨i, hi⟩) (e.symm ⟨j, hj⟩) then 1 else 0
    else 0
  else 0

private noncomputable def canonicalW {V M S : ℕ} (C : NasCell V M S) [DecidableEq C.Vertex]
    (e : C.Vertex ≃ {i : Fin V // canonicalZ (Fintype.card C.Vertex) V i = 0})
    (i : Fin V) (s : Fin S) : ℝ :=
  if hi : canonicalZ (Fintype.card C.Vertex) V i = 0 then
    if hs : e.symm ⟨i, hi⟩ ≠ C.src then
      if hd : e.symm ⟨i, hi⟩ ≠ C.dst then
        if C.op ⟨e.symm ⟨i, hi⟩, hs, hd⟩ = s then 1 else 0
      else 0
    else 0
  else 0

private theorem canonicalM_eq {V M S : ℕ} (C : NasCell V M S) [DecidableRel C.digraph.Adj]
    (e : C.Vertex ≃ {i : Fin V // canonicalZ (Fintype.card C.Vertex) V i = 0})
    {i j : Fin V} (hi : canonicalZ (Fintype.card C.Vertex) V i = 0)
    (hj : canonicalZ (Fintype.card C.Vertex) V j = 0) :
    canonicalM C e i j = if C.digraph.Adj (e.symm ⟨i, hi⟩) (e.symm ⟨j, hj⟩) then 1 else 0 := by
  simp [canonicalM, hi, hj]

private theorem canonicalW_eq_zero_of_ne {V M S : ℕ} (C : NasCell V M S) [DecidableEq C.Vertex]
    (e : C.Vertex ≃ {i : Fin V // canonicalZ (Fintype.card C.Vertex) V i = 0})
    {i : Fin V} (hi : canonicalZ (Fintype.card C.Vertex) V i ≠ 0) (s : Fin S) :
    canonicalW C e i s = 0 := by
  simp [canonicalW, hi]

private theorem canonicalW_eq_ite {V M S : ℕ} (C : NasCell V M S) [DecidableEq C.Vertex]
    (e : C.Vertex ≃ {i : Fin V // canonicalZ (Fintype.card C.Vertex) V i = 0})
    {i : Fin V} (hi : canonicalZ (Fintype.card C.Vertex) V i = 0)
    (hs : e.symm ⟨i, hi⟩ ≠ C.src) (hd : e.symm ⟨i, hi⟩ ≠ C.dst) (s : Fin S) :
    canonicalW C e i s = if C.op ⟨e.symm ⟨i, hi⟩, hs, hd⟩ = s then 1 else 0 := by
  simp [canonicalW, hi, hs, hd]

/-- Completeness with symmetry breaking `(1)`–`(8)`: every valid `NasCell V M S` admits a binary
MILP representation `(m, w, z)` satisfying both `SatisfiesNasBenchMilp V M S m w z` and
`SatisfiesNasBenchSymmetry V z`, whose decoded `toNasCell` is isomorphic (`NasCellIso`) to `C`. -/
theorem exists_satisfiesNasBenchMilp_symmetry_nasCellIso {V M S : ℕ} (C : NasCell V M S) :
    ∃ (m : Fin V → Fin V → ℝ) (w : Fin V → Fin S → ℝ) (z : Fin V → ℝ)
      (hsat : SatisfiesNasBenchMilp V M S m w z),
      SatisfiesNasBenchSymmetry V z ∧ Nonempty (NasCellIso (toNasCell m w z hsat) C) := by
  classical
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp C.isAcyclic
  have hk : 2 ≤ Fintype.card C.Vertex := C.two_le_card
  have hkV : Fintype.card C.Vertex ≤ V := C.card_le
  have hV : 2 ≤ V := C.two_le_V
  let e := canonicalActiveEquiv C σ
  let m : Fin V → Fin V → ℝ := canonicalM C e
  let w : Fin V → Fin S → ℝ := canonicalW C e
  let z : Fin V → ℝ := canonicalZ (Fintype.card C.Vertex) V
  have hpos_val : ∀ v : C.Vertex, (e v).1 = canonicalEmbed hk hkV (σ v) := fun _ ↦ rfl
  have hpos_strict : ∀ ⦃u v : C.Vertex⦄, C.digraph.Adj u v → (e u).1 < (e v).1 := fun u v huv ↦
    canonicalEmbed_strictMono hk hkV (hσ huv)
  have hpos_src : (e C.src).1.1 = 0 := by
    have h0 : σ C.src = ⟨0, by omega⟩ := Fin.ext (C.equiv_fin_src_val σ hσ)
    rw [hpos_val C.src, h0]; exact canonicalEmbed_zero hk hkV
  have hpos_dst : (e C.dst).1.1 = V - 1 := by
    have hL : σ C.dst = ⟨Fintype.card C.Vertex - 1, by omega⟩ :=
      Fin.ext (C.equiv_fin_dst_val σ hσ)
    rw [hpos_val C.dst, hL]; exact canonicalEmbed_last hk hkV
  have he_val : ∀ (i : Fin V) (hi : z i = 0), (e (e.symm ⟨i, hi⟩)).1 = i := fun i hi ↦
    congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
  have hz0 : z ⟨0, by omega⟩ = 0 := by
    have h0k : (0 : ℕ) + 1 < Fintype.card C.Vertex := by omega
    simp [z, canonicalZ, h0k]
  have hzL : z ⟨V - 1, by omega⟩ = 0 := by simp [z, canonicalZ]
  have he_src : e.symm ⟨⟨0, by omega⟩, hz0⟩ = C.src := by
    rw [show (⟨⟨0, by omega⟩, hz0⟩ : {i : Fin V // z i = 0}) = e C.src from
      Subtype.ext (Fin.ext hpos_src.symm)]
    exact e.symm_apply_apply C.src
  have he_dst : e.symm ⟨⟨V - 1, by omega⟩, hzL⟩ = C.dst := by
    rw [show (⟨⟨V - 1, by omega⟩, hzL⟩ : {i : Fin V // z i = 0}) = e C.dst from
      Subtype.ext (Fin.ext hpos_dst.symm)]
    exact e.symm_apply_apply C.dst
  have hm_bin : ∀ i j : Fin V, i < j → IsBinary (m i j) := fun i j _ ↦ by
    dsimp [m, canonicalM]; split_ifs <;> first | exact isBinary_one | exact isBinary_zero
  have hw_bin : ∀ i : Fin V, ∀ s : Fin S, IsBinary (w i s) := fun i s ↦ by
    dsimp [w, canonicalW]; split_ifs <;> first | exact isBinary_one | exact isBinary_zero
  have hz_bin : ∀ i : Fin V, IsBinary (z i) := canonicalZ_binary (Fintype.card C.Vertex) V
  have hw0L : ∀ s : Fin S, w ⟨0, by omega⟩ s = 0 ∧ w ⟨V - 1, by omega⟩ s = 0 := fun s ↦ by
    have hz0' : canonicalZ (Fintype.card C.Vertex) V ⟨0, by omega⟩ = 0 := hz0
    have hzL' : canonicalZ (Fintype.card C.Vertex) V ⟨V - 1, by omega⟩ = 0 := hzL
    exact ⟨by simp [w, canonicalW, hz0', he_src], by simp [w, canonicalW, hzL', he_dst]⟩
  have honehot : ∀ i : Fin V, 0 < i.1 → i.1 + 1 < V → z i + ∑ s : Fin S, w i s = 1 := by
    intro i hi0 hiV
    by_cases hzi : z i = 0
    · have hne_src : e.symm ⟨i, hzi⟩ ≠ C.src := fun heq ↦ by
        have hp := congrArg (fun v ↦ (e v).1.1) heq; rw [he_val, hpos_src] at hp; omega
      have hne_dst : e.symm ⟨i, hzi⟩ ≠ C.dst := fun heq ↦ by
        have hp := congrArg (fun v ↦ (e v).1.1) heq; rw [he_val, hpos_dst] at hp; omega
      let s₀ := C.op ⟨e.symm ⟨i, hzi⟩, hne_src, hne_dst⟩
      have hsum : ∑ s : Fin S, w i s = ∑ s : Fin S, if s₀ = s then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun s _ ↦
          canonicalW_eq_ite C e hzi hne_src hne_dst s
      rw [hzi, zero_add, hsum]; simp
    · rw [(hz_bin i).eq_one_of_ne_zero hzi,
        Finset.sum_eq_zero fun s _ ↦ canonicalW_eq_zero_of_ne C e hzi s, add_zero]
  have hnull_m : ∀ i j : Fin V, i < j → m i j = 1 → z i = 0 ∧ z j = 0 := by
    intro i j _ hm1; dsimp [m, canonicalM] at hm1
    split_ifs at hm1 with hzi hzj
    · exact ⟨hzi, hzj⟩
    all_goals norm_num at hm1
  have hnullin : ∀ i j : Fin V, i < j → m i j ≤ 1 - z j := fun i j hij ↦ by
    rcases hm_bin i j hij with hm0 | hm1
    · rw [hm0]; linarith [(hz_bin j).le_one]
    · rw [hm1, (hnull_m i j hij hm1).2]; norm_num
  have hnullout : ∀ i j : Fin V, i < j → m i j ≤ 1 - z i := fun i j hij ↦ by
    rcases hm_bin i j hij with hm0 | hm1
    · rw [hm0]; linarith [(hz_bin i).le_one]
    · rw [hm1, (hnull_m i j hij hm1).1]; norm_num
  have hm_nonneg : ∀ i j : Fin V, i < j → 0 ≤ m i j := fun i j hij ↦ (hm_bin i j hij).nonneg
  have hflowin : ∀ j : Fin V, 0 < j.1 → 1 - z j ≤ ∑ i : Fin V, if i < j then m i j else 0 := by
    intro j hj0
    by_cases hzj : z j = 0
    · have hv_ne : e.symm ⟨j, hzj⟩ ≠ C.src := fun heq ↦ by
        have hp := congrArg (fun v ↦ (e v).1.1) heq; rw [he_val, hpos_src] at hp; omega
      have hnot_src := mt C.isSource_iff.mp hv_ne
      rw [Digraph.isSource_iff] at hnot_src; push Not at hnot_src
      obtain ⟨u, huv⟩ := hnot_src
      have hiu_lt : (e u).1 < j := by simpa [he_val j hzj] using hpos_strict huv
      have hm_one : m (e u).1 j = 1 := by
        rw [show m (e u).1 j = canonicalM C e (e u).1 j from rfl,
          canonicalM_eq C e (e u).2 hzj]
        simp [e.symm_apply_apply u, huv]
      have hle_sum : (if (e u).1 < j then m (e u).1 j else 0) ≤
          ∑ i : Fin V, if i < j then m i j else 0 :=
        Finset.single_le_sum (fun i _ ↦ ite_lt_nonneg m hm_nonneg i j) (Finset.mem_univ (e u).1)
      simp only [hiu_lt, ↓reduceIte, hm_one] at hle_sum; linarith
    · rw [(hz_bin j).eq_one_of_ne_zero hzj, sub_self]
      exact Finset.sum_nonneg fun i _ ↦ ite_lt_nonneg m hm_nonneg i j
  have hflowout :
      ∀ i : Fin V, i.1 + 1 < V → 1 - z i ≤ ∑ j : Fin V, if i < j then m i j else 0 := by
    intro i hiV
    by_cases hzi : z i = 0
    · have hu_ne : e.symm ⟨i, hzi⟩ ≠ C.dst := fun heq ↦ by
        have hp := congrArg (fun v ↦ (e v).1.1) heq; rw [he_val, hpos_dst] at hp; omega
      have hnot_dst := mt C.isSink_iff.mp hu_ne
      rw [Digraph.isSink_iff] at hnot_dst; push Not at hnot_dst
      obtain ⟨v, huv⟩ := hnot_dst
      have huj_lt : i < (e v).1 := by simpa [he_val i hzi] using hpos_strict huv
      have hm_one : m i (e v).1 = 1 := by
        rw [show m i (e v).1 = canonicalM C e i (e v).1 from rfl,
          canonicalM_eq C e hzi (e v).2]
        simp [e.symm_apply_apply v, huv]
      have hle_sum : (if i < (e v).1 then m i (e v).1 else 0) ≤
          ∑ j : Fin V, if i < j then m i j else 0 :=
        Finset.single_le_sum (fun j _ ↦ ite_lt_nonneg m hm_nonneg i j) (Finset.mem_univ (e v).1)
      simp only [huj_lt, ↓reduceIte, hm_one] at hle_sum; linarith
    · rw [(hz_bin i).eq_one_of_ne_zero hzi, sub_self]
      exact Finset.sum_nonneg fun j _ ↦ ite_lt_nonneg m hm_nonneg i j
  let hiso_active : (activeDigraph m z).Iso C.digraph :=
    { toEquiv := e.symm
      map_rel_iff' := by
        rintro ⟨i, hi⟩ ⟨j, hj⟩; simp only [activeDigraph_adj]
        refine ⟨fun hadj ↦ ⟨by simpa [he_val i hi, he_val j hj] using hpos_strict hadj, ?_⟩,
          fun ⟨_, hm1⟩ ↦ ?_⟩
        · rw [show m i j = canonicalM C e i j from rfl, canonicalM_eq C e hi hj]
          simp [hadj]
        · rw [show m i j = canonicalM C e i j from rfl, canonicalM_eq C e hi hj] at hm1
          by_contra hnot; simp [hnot] at hm1 }
  have harc_sum_le : (∑ i : Fin V, ∑ j : Fin V, if i < j then m i j else 0) ≤ (M : ℝ) := by
    rw [← cast_arcCount_activeDigraph_eq_sum hm_bin hnull_m, hiso_active.arcCount_eq.symm]
    exact Nat.cast_le.mpr C.arcCount_le
  have hsat : SatisfiesNasBenchMilp V M S m w z :=
    ⟨hV, ⟨hm_bin, hw_bin, hz_bin, fun _ ↦ ⟨hw0L, hz0, hzL⟩, honehot, harc_sum_le,
      hnullin, hnullout⟩, hflowin, hflowout⟩
  let cellIso : NasCellIso (toNasCell m w z hsat) C :=
    { toDigraphIso := hiso_active
      map_src := by rw [toNasCell_src]; exact he_src
      map_dst := by rw [toNasCell_dst]; exact he_dst
      map_op := fun v hs hd ↦ by
        have hwv : w v.1 ((toNasCell m w z hsat).op ⟨v, hs, hd⟩) = 1 :=
          (toNasCell_op_eq_iff m w z hsat v hs hd _).mp rfl
        dsimp only [w, canonicalW] at hwv
        split_ifs at hwv with h1 h2 h3 h4
        · exact h4
        all_goals norm_num at hwv }
  exact ⟨m, w, z, hsat, canonicalZ_symmetry (Fintype.card C.Vertex) V, ⟨cellIso⟩⟩

/-- Canonicalization across isomorphism classes: an isomorphism class `q` of `NasCell V M S` has
a representative in `SatisfiesNasBenchMilp` if and only if it has a representative in
`SatisfiesNasBenchMilp ∧ SatisfiesNasBenchSymmetry`. -/
theorem exists_milp_representative_iff_symmetry {V M S : ℕ}
    (q : Quotient (nasCellSetoid V M S)) :
    (∃ (m : Fin V → Fin V → ℝ) (w : Fin V → Fin S → ℝ) (z : Fin V → ℝ)
      (hsat : SatisfiesNasBenchMilp V M S m w z),
      Quotient.mk (nasCellSetoid V M S) (toNasCell m w z hsat) = q) ↔
    (∃ (m : Fin V → Fin V → ℝ) (w : Fin V → Fin S → ℝ) (z : Fin V → ℝ)
      (hsat : SatisfiesNasBenchMilp V M S m w z),
      SatisfiesNasBenchSymmetry V z ∧
      Quotient.mk (nasCellSetoid V M S) (toNasCell m w z hsat) = q) := by
  constructor
  · rintro ⟨m, w, z, hsat, hq⟩
    obtain ⟨C, rfl⟩ := Quotient.exists_rep q
    obtain ⟨m', w', z', hsat', hsym', hiso⟩ := exists_satisfiesNasBenchMilp_symmetry_nasCellIso C
    exact ⟨m', w', z', hsat', hsym', Quotient.sound hiso⟩
  · rintro ⟨m, w, z, hsat, _, hq⟩
    exact ⟨m, w, z, hsat, hq⟩

/-- Cell-level symmetry-breaking canonicalization: for any cell `C : NasCell V M S`, `C` is
isomorphic to `toNasCell` for some solution of `SatisfiesNasBenchMilp` if and only if it is
isomorphic to `toNasCell` for some solution satisfying both `SatisfiesNasBenchMilp` and
`SatisfiesNasBenchSymmetry`. -/
theorem exists_iso_milp_iff_symmetry {V M S : ℕ} (C : NasCell V M S) :
    (∃ (m : Fin V → Fin V → ℝ) (w : Fin V → Fin S → ℝ) (z : Fin V → ℝ)
      (hsat : SatisfiesNasBenchMilp V M S m w z),
      Nonempty (NasCellIso (toNasCell m w z hsat) C)) ↔
    (∃ (m : Fin V → Fin V → ℝ) (w : Fin V → Fin S → ℝ) (z : Fin V → ℝ)
      (hsat : SatisfiesNasBenchMilp V M S m w z),
      SatisfiesNasBenchSymmetry V z ∧ Nonempty (NasCellIso (toNasCell m w z hsat) C)) :=
  ⟨fun _ ↦ exists_satisfiesNasBenchMilp_symmetry_nasCellIso C,
   fun ⟨m, w, z, hsat, _, hiso⟩ ↦ ⟨m, w, z, hsat, hiso⟩⟩

private lemma card_filter_fin_mem_eq {V : ℕ} (T : Finset ℕ) (hT : ∀ n ∈ T, n < V) :
    (Finset.univ.filter fun x : Fin V ↦ x.1 ∈ T).card = T.card := by
  refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
  · intro x hx; exact (Finset.mem_filter.mp hx).2
  · intro _ _ _ _ heq; exact Fin.ext heq
  · intro n hn; exact ⟨⟨n, hT n hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩

/-- Threshold characterization of symmetry-broken feasible points: under `SatisfiesNasBenchMilp`
and `SatisfiesNasBenchSymmetry`, there exists `k` (`2 ≤ k ≤ V`) such that all active intermediate
vertices are precisely `1, ..., k - 2` and all null vertices are `k - 1, ..., V - 2`. -/
theorem exists_threshold_of_satisfiesNasBenchMilp_symmetry {V M S : ℕ}
    {m : Fin V → Fin V → ℝ} {w : Fin V → Fin S → ℝ} {z : Fin V → ℝ}
    (hsat : SatisfiesNasBenchMilp V M S m w z) (hsym : SatisfiesNasBenchSymmetry V z) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ V ∧
      ∀ i : Fin V, 0 < i.1 → i.1 + 1 < V → (z i = 0 ↔ i.1 + 1 < k) := by
  classical
  let s : Finset (Fin V) := Finset.univ.filter fun i : Fin V ↦ 0 < i.1 ∧ i.1 + 1 < V ∧ z i = 0
  have hV := hsat.two_le
  refine ⟨s.card + 2, by omega, ?_, ?_⟩
  · have hsub : s ⊆ Finset.univ.filter fun x : Fin V ↦ x.1 ∈ Finset.Ioo 0 (V - 1) := by
      intro i hi
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioo] at hi ⊢
      exact ⟨hi.1, by omega⟩
    have hcard := card_filter_fin_mem_eq (V := V) (Finset.Ioo 0 (V - 1)) fun n hn ↦ by
      rw [Finset.mem_Ioo] at hn; omega
    have hle := (Finset.card_le_card hsub).trans_eq hcard
    rw [Nat.card_Ioo] at hle
    omega
  · intro i hi0 hiV
    have hdown : ∀ j ∈ s, ∀ a : Fin V, 0 < a.1 → a ≤ j → a ∈ s := by
      intro j hj a ha0 haj
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      refine ⟨ha0, by omega, ?_⟩
      by_contra hne
      have hza1 : z a = 1 := (hsat.z_binary a).eq_one_of_ne_zero hne
      linarith [hsym.mono ha0 hj.2.1 haj, hj.2.2]
    have hs_eq : ∀ a : Fin V, a ∈ s ↔ 0 < a.1 ∧ a.1 + 1 < V ∧ a.1 < s.card + 1 := by
      intro a
      constructor
      · intro ha
        have ha_mem := (Finset.mem_filter.mp ha).2
        refine ⟨ha_mem.1, ha_mem.2.1, ?_⟩
        have hsub : (Finset.univ.filter fun x : Fin V ↦ x.1 ∈ Finset.Icc (1 : ℕ) a.1) ⊆ s := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hx
          exact hdown a ha x hx.1 (Fin.le_def.mpr hx.2)
        have hcard := card_filter_fin_mem_eq (V := V) (Finset.Icc (1 : ℕ) a.1) fun n hn ↦ by
          rw [Finset.mem_Icc] at hn; have := a.isLt; omega
        have hle := hcard.symm.trans_le (Finset.card_le_card hsub)
        rw [Nat.card_Icc] at hle; omega
      · rintro ⟨ha0, haV, halt⟩
        by_contra hnot
        have hsub : s ⊆ Finset.univ.filter fun x : Fin V ↦ x.1 ∈ Finset.Ico (1 : ℕ) a.1 := by
          intro x hx
          have hx_mem := (Finset.mem_filter.mp hx).2
          have hxa : x < a := by
            by_contra hnlt; exact hnot (hdown x hx a ha0 (le_of_not_gt hnlt))
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mpr ⟨hx_mem.1, hxa⟩⟩
        have hcard := card_filter_fin_mem_eq (V := V) (Finset.Ico (1 : ℕ) a.1) fun n hn ↦ by
          rw [Finset.mem_Ico] at hn; have := a.isLt; omega
        have hle := (Finset.card_le_card hsub).trans_eq hcard
        rw [Nat.card_Ico] at hle; omega
    have his : i ∈ s ↔ z i = 0 := by simp [s, hi0, hiV]
    rw [← his, hs_eq i]
    omega

end Completeness

/-! ### Concrete `V = 7, M = 9, S = 3` Witnesses -/

section Witnesses

/-- Concrete 4-node valid NAS-Bench-101 cell (`0 → 1 → 2 → 3`, `0 → 2`, `1 = conv1x1`,
`2 = conv3x3`) in the `V = 7, M = 9, S = 3` benchmark space. -/
def witnessNasCell : NasCell 7 9 3 where
  Vertex := Fin 4
  digraph := ⟨fun u v : Fin 4 ↦
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3)⟩
  src := 0
  dst := 3
  op v := if v.1 = 1 then nasOpEquivFinThree .conv1x1 else nasOpEquivFinThree .conv3x3
  src_ne_dst := by decide
  card_le := by simp
  isAcyclic := by
    refine Digraph.isAcyclic_iff_exists_equiv_fin.mpr ⟨Equiv.refl (Fin 4), fun u v huv ↦ ?_⟩
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  arcCount_le := by
    classical
    rw [Digraph.arcCount_eq_card_filter]
    decide
  on_src_dst_path v := by
    let Adj : Fin 4 → Fin 4 → Prop := fun u v ↦
      (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3)
    have e01 : Adj 0 1 := Or.inl ⟨rfl, rfl⟩
    have e02 : Adj 0 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
    have e12 : Adj 1 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have e23 : Adj 2 3 := Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    fin_cases v
    · exact ⟨.refl, (ReflTransGen.single e02).tail e23⟩
    · exact ⟨ReflTransGen.single e01, (ReflTransGen.single e12).tail e23⟩
    · exact ⟨ReflTransGen.single e02, ReflTransGen.single e23⟩
    · exact ⟨(ReflTransGen.single e02).tail e23, .refl⟩

/-- Adjacency matrix `m` for the concrete 4-node witness embedded into `V = 7` with null nodes
`3, 4, 5` and active edges `(0, 1)`, `(0, 2)`, `(1, 2)`, `(2, 6)`. -/
def witnessM (i j : Fin 7) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 6) then 1 else 0

/-- Operation one-hot matrix `w` assigning `conv1x1` (`0`) to node `1` and `conv3x3` (`1`) to
node `2`. -/
def witnessW (i : Fin 7) (k : Fin 3) : ℝ :=
  if (i = 1 ∧ k = nasOpEquivFinThree .conv1x1) ∨ (i = 2 ∧ k = nasOpEquivFinThree .conv3x3)
  then 1 else 0

/-- Null-indicator vector `z` marking intermediate nodes `3, 4, 5` as null (`1`). -/
def witnessZ (i : Fin 7) : ℝ :=
  if i = 3 ∨ i = 4 ∨ i = 5 then 1 else 0

private lemma sum_fin7_eq (f : Fin 7 → ℝ) :
    (∑ i : Fin 7, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6))))) = _
  ring

private lemma sum_fin3_eq (f : Fin 3 → ℝ) : (∑ k : Fin 3, f k) = f 0 + f 1 + f 2 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + f 2) = _
  ring

/-- The concrete witness `(witnessM, witnessW, witnessZ)` satisfies both the repaired MILP `(1)`–
`(7')` and symmetry breaking `(8)` for `V = 7, M = 9, S = 3`. -/
theorem witness_satisfiesNasBenchMilp_and_symmetry :
    SatisfiesNasBenchMilp 7 9 3 witnessM witnessW witnessZ ∧
      SatisfiesNasBenchSymmetry 7 witnessZ := by
  refine ⟨⟨by decide, ⟨?_, ?_, ?_, fun _ ↦ ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro i j _; exact isBinary_ite _
  · intro i k; exact isBinary_ite _
  · intro i; exact isBinary_ite _
  · intro k; fin_cases k <;> simp [witnessW]
  · simp [witnessZ]
  · simp [witnessZ]
  · intro i hi0 hi7
    rw [sum_fin3_eq]
    fin_cases i <;> simp_all [witnessZ, witnessW]
  · simp only [sum_fin7_eq, witnessM]
    norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [witnessM, witnessZ]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [witnessM, witnessZ]
  · intro j hj0
    rw [sum_fin7_eq]
    fin_cases j <;> simp_all [witnessM, witnessZ]
  · intro i hi7
    rw [sum_fin7_eq]
    fin_cases i <;> simp_all [witnessM, witnessZ]
  · intro i hi0 hi2
    fin_cases i <;> dsimp at hi0 hi2 <;> (try omega) <;> simp [witnessZ]

/-- The decoded cell `toNasCell witnessM witnessW witnessZ ...` is isomorphic (`NasCellIso`) to
`witnessNasCell`. -/
theorem witness_toNasCell_iso :
    Nonempty (NasCellIso
      (toNasCell witnessM witnessW witnessZ witness_satisfiesNasBenchMilp_and_symmetry.1)
      witnessNasCell) := by
  let toFin4 : {i : Fin 7 // witnessZ i = 0} → Fin 4 := fun u ↦
    if u.1 = 0 then 0 else if u.1 = 1 then 1 else if u.1 = 2 then 2 else 3
  let ofFin4 : Fin 4 → {i : Fin 7 // witnessZ i = 0} := fun
    | 0 => ⟨0, by simp [witnessZ]⟩
    | 1 => ⟨1, by simp [witnessZ]⟩
    | 2 => ⟨2, by simp [witnessZ]⟩
    | 3 => ⟨6, by simp [witnessZ]⟩
  have hmem : ∀ {x : Fin 7}, witnessZ x = 0 → x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 6 := by
    intro x hx
    fin_cases x <;> first
      | decide
      | (exfalso; dsimp only [witnessZ] at hx; split_ifs at hx with hc
         · norm_num at hx
         · exact hc (by decide))
  have hleft : ∀ u : {i : Fin 7 // witnessZ i = 0}, ofFin4 (toFin4 u) = u := by
    rintro ⟨u, hu⟩
    rcases hmem hu with rfl | rfl | rfl | rfl <;> simp [toFin4, ofFin4]
  have hright : ∀ v : Fin 4, toFin4 (ofFin4 v) = v := fun v ↦ by
    fin_cases v <;> simp [toFin4, ofFin4]
  have hmap : ∀ u v : {i : Fin 7 // witnessZ i = 0},
      witnessNasCell.digraph.Adj (toFin4 u) (toFin4 v) ↔
        (toNasCell witnessM witnessW witnessZ
          witness_satisfiesNasBenchMilp_and_symmetry.1).digraph.Adj u v := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    rw [toNasCell_digraph, activeDigraph_adj]
    rcases hmem hu with rfl | rfl | rfl | rfl <;>
      rcases hmem hv with rfl | rfl | rfl | rfl <;>
      simp [witnessNasCell, witnessM, toFin4]
  refine ⟨⟨⟨⟨toFin4, ofFin4, hleft, hright⟩, fun {u v} ↦ hmap u v⟩, ?_, ?_, ?_⟩⟩
  · rw [toNasCell_src]
    change toFin4 ⟨0, by simp [witnessZ]⟩ = witnessNasCell.src
    simp [witnessNasCell, toFin4]
  · rw [toNasCell_dst]
    change toFin4 ⟨6, by simp [witnessZ]⟩ = witnessNasCell.dst
    simp [witnessNasCell, toFin4]
  · intro ⟨u, hu⟩ hs hd
    have h0 : (⟨u, hu⟩ : {i : Fin 7 // witnessZ i = 0}) ≠
        (toNasCell witnessM witnessW witnessZ
          witness_satisfiesNasBenchMilp_and_symmetry.1).src := hs
    have h6 : (⟨u, hu⟩ : {i : Fin 7 // witnessZ i = 0}) ≠
        (toNasCell witnessM witnessW witnessZ
          witness_satisfiesNasBenchMilp_and_symmetry.1).dst := hd
    fin_cases u
    · rw [toNasCell_src] at h0; exact False.elim (h0 rfl)
    · have heq := (toNasCell_op_eq_iff witnessM witnessW witnessZ
        witness_satisfiesNasBenchMilp_and_symmetry.1 ⟨1, hu⟩ h0 h6 0).mpr (by simp [witnessW])
      exact Eq.trans rfl heq.symm
    · have heq := (toNasCell_op_eq_iff witnessM witnessW witnessZ
        witness_satisfiesNasBenchMilp_and_symmetry.1 ⟨2, hu⟩ h0 h6 1).mpr (by simp [witnessW])
      exact Eq.trans rfl heq.symm
    · simp [witnessZ] at hu
    · simp [witnessZ] at hu
    · simp [witnessZ] at hu
    · rw [toNasCell_dst] at h6; exact False.elim (h6 rfl)

/-- Negative witness adjacency matrix obtained from `witnessM` by removing edge `(0, 1)`, leaving
node `1` active (`z 1 = 0`) with an outgoing edge `(1, 2)` but no incoming edges. -/
def negWitnessM (i j : Fin 7) : ℝ :=
  if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 6) then 1 else 0

/-- `(negWitnessM, witnessW, witnessZ)` violates `(6')` at `j = 1` (disconnected non-null node
with no incoming arc) while still satisfying `(1)`–`(5)`, `(7')`, and `(8)`. -/
theorem negWitness_not_satisfiesNasBenchMilp :
    ¬ SatisfiesNasBenchMilp 7 9 3 negWitnessM witnessW witnessZ ∧
      SatisfiesNasBenchCore 7 9 3 negWitnessM witnessW witnessZ ∧
      (∀ i : Fin 7, i.1 + 1 < 7 →
        1 - witnessZ i ≤ ∑ j : Fin 7, if i < j then negWitnessM i j else 0) ∧
      SatisfiesNasBenchSymmetry 7 witnessZ := by
  refine ⟨fun h ↦ ?_, ⟨?_, ?_, ?_, fun _ ↦ ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_,
      witness_satisfiesNasBenchMilp_and_symmetry.2⟩
  · have h6 := h.flowin (j := 1) (by decide)
    rw [sum_fin7_eq] at h6
    simp [negWitnessM, witnessZ] at h6
    norm_num at h6
  · intro i j _; exact isBinary_ite _
  · intro i k; exact isBinary_ite _
  · intro i; exact isBinary_ite _
  · intro k; fin_cases k <;> simp [witnessW]
  · simp [witnessZ]
  · simp [witnessZ]
  · intro i hi0 hi7
    rw [sum_fin3_eq]
    fin_cases i <;> simp_all [witnessZ, witnessW]
  · simp only [sum_fin7_eq, negWitnessM]
    norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [negWitnessM, witnessZ]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [negWitnessM, witnessZ]
  · intro i hi7
    rw [sum_fin7_eq]
    fin_cases i <;> simp_all [negWitnessM, witnessZ]

end Witnesses

end Papers.arxiv_2110_09569
