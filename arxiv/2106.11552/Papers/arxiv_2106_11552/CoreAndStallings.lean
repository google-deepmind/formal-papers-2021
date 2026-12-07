module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Darbinyan, Rostislav Grigorchuk, Asif
   Shaikh, "Finitely generated subgroups of free groups as formal languages and their cogrowth",
   arXiv:2106.11552 (v2), https://arxiv.org/abs/2106.11552, DOI:
   https://doi.org/10.46298/jgcc.2021.13.2.7617. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Computability.NFA
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.Index
public import TauCeti.Combinatorics.Graph.Stallings.Construction
public import TauCeti.Combinatorics.Graph.Stallings.Coset.Basic
public import TauCeti.Combinatorics.Graph.Stallings.Isomorphism
import Mathlib.Logic.Equiv.Fintype
import TauCeti.Combinatorics.Graph.Stallings.Coset.Comparison
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Subgroup Languages, Stallings Foldings, and Extended Core Properties

Formalization of Section 3 of Darbinyan, Grigorchuk, and Shaikh,
*Finitely generated subgroups of free groups as formal languages and their cogrowth*
(`arXiv:2106.11552v2`):

- The reduced subgroup language `subgroupLanguage H` and coset/core graph finiteness (§3.1–§3.2).
- Stallings folding correspondence (`stallingsGraph_folds_from_flower`,
  `exists_stallingsGraph_iso_subgroupGraph_of_fg`) (§3.3).
- The core automaton `coreNFA H` / `coreDFA H` and the Kapovich–Myasnikov extended-core language
  theorem `lang_extended_core` (§3.2).
- Vertex degree bounds and Euler/essentiality properties (`lem:properties_core` (1), (2), (5),
  and (6)) (§3.3).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2106_11552

open TauCeti

section SubgroupLanguage

variable {α : Type*}

/-- The language of freely reduced words representing elements of a subgroup `H` of `FreeGroup α`.
-/
def subgroupLanguage (H : Subgroup (FreeGroup α)) : Language (α × Bool) :=
  { w | FreeGroup.IsReduced w ∧ FreeGroup.mk w ∈ H }

/-- Definitional characterization of `subgroupLanguage`. -/
theorem subgroupLanguage_def (H : Subgroup (FreeGroup α)) :
    subgroupLanguage H = { w | FreeGroup.IsReduced w ∧ FreeGroup.mk w ∈ H } := by
  rfl

/-- Membership in the subgroup language characterizes freely reduced words evaluating into `H`. -/
@[simp]
theorem mem_subgroupLanguage_iff {H : Subgroup (FreeGroup α)} {w : List (α × Bool)} :
    w ∈ subgroupLanguage H ↔ FreeGroup.IsReduced w ∧ FreeGroup.mk w ∈ H := by
  rfl

/-- The empty word lies in `subgroupLanguage H` for every subgroup `H`. -/
theorem nil_mem_subgroupLanguage (H : Subgroup (FreeGroup α)) :
    ([] : List (α × Bool)) ∈ subgroupLanguage H :=
  ⟨FreeGroup.IsReduced.nil, by simpa [FreeGroup.one_eq_mk] using H.one_mem⟩

/-- Taking the formal inverse word preserves membership in `subgroupLanguage H`. -/
theorem invRev_mem_subgroupLanguage_iff {H : Subgroup (FreeGroup α)} {w : List (α × Bool)} :
    FreeGroup.invRev w ∈ subgroupLanguage H ↔ w ∈ subgroupLanguage H := by
  simp only [mem_subgroupLanguage_iff, FreeGroup.isReduced_invRev, ← FreeGroup.inv_mk,
    Subgroup.inv_mem_iff]

/-- Conjugating a subgroup acts by coset quotient equivalence on its extended Schreier graph
vertices; in particular, `Nat.card H.cosetGraph.graph.V = H.index`. -/
theorem natCard_cosetGraph_V (H : Subgroup (FreeGroup α)) :
    Nat.card H.cosetGraph.graph.V = H.index :=
  H.index_eq_card.symm

/-- Right-coset vertices are canonically equivalent to left-coset vertices of `H.cosetGraph`. -/
def rightCosetEquivCosetGraphV (H : Subgroup (FreeGroup α)) :
    Quotient (QuotientGroup.rightRel H) ≃ H.cosetGraph.graph.V :=
  QuotientGroup.quotientRightRelEquivQuotientLeftRel (s := H)

/-- Definitional formula for `rightCosetEquivCosetGraphV`. -/
theorem rightCosetEquivCosetGraphV_def (H : Subgroup (FreeGroup α)) :
    rightCosetEquivCosetGraphV H =
      QuotientGroup.quotientRightRelEquivQuotientLeftRel (s := H) := by
  rfl

/-- Right-coset equivalence maps a represented coset `H x` to the left coset `x⁻¹ H`. -/
@[simp]
theorem rightCosetEquivCosetGraphV_mk (H : Subgroup (FreeGroup α)) (x : FreeGroup α) :
    rightCosetEquivCosetGraphV H (Quotient.mk'' x) = (x⁻¹ : FreeGroup α) := by
  rw [rightCosetEquivCosetGraphV_def]
  exact QuotientGroup.quotientRightRelEquivQuotientLeftRel_mk (H := H) x

/-- Right-coset equivalence intertwines right multiplication by a single letter with
`Subgroup.cosetStep` on `H.cosetGraph`. -/
@[simp]
theorem rightCosetEquivCosetGraphV_mul_mk (H : Subgroup (FreeGroup α)) (g : FreeGroup α)
    (l : α × Bool) :
    rightCosetEquivCosetGraphV H (Quotient.mk'' (g * FreeGroup.mk [l])) =
      Subgroup.cosetStep H (rightCosetEquivCosetGraphV H (Quotient.mk'' g))
        (FreeGroup.mk [l]) := by
  rw [rightCosetEquivCosetGraphV_mk, rightCosetEquivCosetGraphV_mk, mul_inv_rev]
  exact (Subgroup.cosetStep_mk H (g⁻¹) (FreeGroup.mk [l])).symm

/-- Right-coset equivalence intertwines right multiplication by a positive generator `a` with
`Subgroup.cosetStep H · (FreeGroup.of a)`. -/
theorem rightCosetEquivCosetGraphV_mul_of (H : Subgroup (FreeGroup α)) (g : FreeGroup α)
    (a : α) :
    rightCosetEquivCosetGraphV H (Quotient.mk'' (g * FreeGroup.of a)) =
      Subgroup.cosetStep H (rightCosetEquivCosetGraphV H (Quotient.mk'' g))
        (FreeGroup.of a) :=
  rightCosetEquivCosetGraphV_mul_mk H g (a, true)

/-- Positive edge correspondence in `H.cosetGraph`: the dart starting at the right coset `H g`
with label `(a, true)` terminates at the right coset `H (g * a)`. -/
theorem cosetGraph_tgt_rightCoset_pos (H : Subgroup (FreeGroup α)) (g : FreeGroup α) (a : α) :
    H.cosetGraph.graph.tgt (rightCosetEquivCosetGraphV H (Quotient.mk'' g), (a, true)) =
      rightCosetEquivCosetGraphV H (Quotient.mk'' (g * FreeGroup.of a)) := by
  rw [H.cosetGraph_tgt, ← rightCosetEquivCosetGraphV_mul_mk]
  rfl

/-- Right-coset equivalence intertwines right multiplication by an inverse generator `(a)⁻¹` with
`Subgroup.cosetStep H · (FreeGroup.of a)⁻¹`. -/
theorem rightCosetEquivCosetGraphV_mul_of_inv (H : Subgroup (FreeGroup α)) (g : FreeGroup α)
    (a : α) :
    rightCosetEquivCosetGraphV H (Quotient.mk'' (g * (FreeGroup.of a)⁻¹)) =
      Subgroup.cosetStep H (rightCosetEquivCosetGraphV H (Quotient.mk'' g))
        (FreeGroup.of a)⁻¹ := by
  have hinv : (FreeGroup.of a)⁻¹ = FreeGroup.mk [(a, false)] := by
    rw [FreeGroup.of, FreeGroup.inv_mk]
    rfl
  rw [hinv]
  exact rightCosetEquivCosetGraphV_mul_mk H g (a, false)

/-- Negative edge correspondence in `H.cosetGraph`: the reverse dart starting at `H g` with label
`(a, false)` terminates at `H (g * a⁻¹)` and is the Serre reverse of the positive `(a, true)`-dart
from `H (g * a⁻¹)` to `H g`. -/
theorem cosetGraph_tgt_rightCoset_neg (H : Subgroup (FreeGroup α)) (g : FreeGroup α) (a : α) :
    H.cosetGraph.graph.tgt (rightCosetEquivCosetGraphV H (Quotient.mk'' g), (a, false)) =
      rightCosetEquivCosetGraphV H (Quotient.mk'' (g * (FreeGroup.of a)⁻¹)) := by
  have hinv : (FreeGroup.of a)⁻¹ = FreeGroup.mk [(a, false)] := by
    rw [FreeGroup.of, FreeGroup.inv_mk]
    rfl
  rw [H.cosetGraph_tgt, ← rightCosetEquivCosetGraphV_mul_mk, hinv]

/-- The reverse dart `(H g, (a, false))` in `H.cosetGraph` is `H.cosetGraph.graph.rev` of the
positive dart `(H (g * a⁻¹), (a, true))`. -/
theorem cosetGraph_rev_rightCoset_pos (H : Subgroup (FreeGroup α)) (g : FreeGroup α) (a : α) :
    H.cosetGraph.graph.rev
        (rightCosetEquivCosetGraphV H (Quotient.mk'' (g * (FreeGroup.of a)⁻¹)), (a, true)) =
      (rightCosetEquivCosetGraphV H (Quotient.mk'' g), (a, false)) := by
  have htgt :
      H.cosetGraph.graph.tgt
          (rightCosetEquivCosetGraphV H (Quotient.mk'' (g * (FreeGroup.of a)⁻¹)), (a, true)) =
        rightCosetEquivCosetGraphV H (Quotient.mk'' g) := by
    rw [cosetGraph_tgt_rightCoset_pos, inv_mul_cancel_right]
  exact Prod.ext htgt rfl

/-- A finitely generated subgroup has finitely many vertices in its canonical subgroup graph. -/
theorem subgroupGraph_finite_vertex_of_fg {H : Subgroup (FreeGroup α)} (hH : H.FG) :
    Finite H.subgroupGraph.graph.V := by
  obtain ⟨ws, hws⟩ := TauCeti.StallingsGraph.exists_subgroup_stallingsGraph_eq hH
  let S := TauCeti.StallingsGraph.stallingsGraph ws
  have hS : S.subgroup S.base = H := hws
  obtain ⟨iso⟩ :=
    TauCeti.StallingsGraph.nonempty_iso_subgroupGraph
      (TauCeti.StallingsGraph.stallingsGraph_isFolded ws)
      (TauCeti.StallingsGraph.stallingsGraph_isCore ws)
  rw [hS] at iso
  exact Finite.of_equiv S.graph.V iso.vertexEquiv

/-- A finitely generated subgroup has finitely many darts in its canonical subgroup graph. -/
theorem subgroupGraph_finite_dart_of_fg {H : Subgroup (FreeGroup α)} (hH : H.FG) :
    Finite H.subgroupGraph.graph.E := by
  obtain ⟨ws, hws⟩ := TauCeti.StallingsGraph.exists_subgroup_stallingsGraph_eq hH
  let S := TauCeti.StallingsGraph.stallingsGraph ws
  have hS : S.subgroup S.base = H := hws
  obtain ⟨iso⟩ :=
    TauCeti.StallingsGraph.nonempty_iso_subgroupGraph
      (TauCeti.StallingsGraph.stallingsGraph_isFolded ws)
      (TauCeti.StallingsGraph.stallingsGraph_isCore ws)
  rw [hS] at iso
  exact Finite.of_equiv S.graph.E iso.dartEquiv

/-- Folding the flower graph of a list of words `ws` terminates at `foldedFlower ws`, whose
based core `stallingsGraph ws` is isomorphic to the canonical subgroup graph of `⟨ws⟩`. -/
theorem stallingsGraph_folds_from_flower (ws : List (List (α × Bool))) :
    TauCeti.StallingsGraph.FoldSequence (TauCeti.StallingsGraph.flower ws)
        (TauCeti.StallingsGraph.foldedFlower ws) ∧
      Nonempty (TauCeti.StallingsGraph.Iso (TauCeti.StallingsGraph.stallingsGraph ws)
        (Subgroup.closure
          {g : FreeGroup α | ∃ w ∈ ws, FreeGroup.mk w = g}).subgroupGraph) := by
  refine ⟨TauCeti.StallingsGraph.flower_foldSequence ws, ?_⟩
  have hiso := TauCeti.StallingsGraph.nonempty_iso_subgroupGraph
    (TauCeti.StallingsGraph.stallingsGraph_isFolded ws)
    (TauCeti.StallingsGraph.stallingsGraph_isCore ws)
  rwa [TauCeti.StallingsGraph.subgroup_stallingsGraph ws] at hiso

/-- For every finitely generated subgroup `H` of `FreeGroup α`, there exists a finite list of
generating words `ws` whose Stallings graph is isomorphic to `H.subgroupGraph`. -/
theorem exists_stallingsGraph_iso_subgroupGraph_of_fg
    {H : Subgroup (FreeGroup α)} (hH : H.FG) :
    ∃ ws : List (List (α × Bool)),
      Nonempty (TauCeti.StallingsGraph.Iso
        (TauCeti.StallingsGraph.stallingsGraph ws) H.subgroupGraph) := by
  obtain ⟨ws, hws⟩ := TauCeti.StallingsGraph.exists_subgroup_stallingsGraph_eq hH
  refine ⟨ws, ?_⟩
  have hiso := TauCeti.StallingsGraph.nonempty_iso_subgroupGraph
    (TauCeti.StallingsGraph.stallingsGraph_isFolded ws)
    (TauCeti.StallingsGraph.stallingsGraph_isCore ws)
  rwa [hws] at hiso

end SubgroupLanguage

section CoreAutomaton

variable {α : Type*}

/-- Local quiver instance for `H.subgroupGraph.graph`. -/
local instance instQuiverSubgroupGraph (H : Subgroup (FreeGroup α)) :
    Quiver H.subgroupGraph.graph.V :=
  H.subgroupGraph.graph.toQuiver

/-- Local quiver instance for `H.cosetGraph.graph`. -/
local instance instQuiverCosetGraph (H : Subgroup (FreeGroup α)) :
    Quiver H.cosetGraph.graph.V :=
  H.cosetGraph.graph.toQuiver

/-- The automaton $\mathcal{A}_{\widehat{\Delta}_H}$ whose underlying graph is the extended core
`H.subgroupGraph` and whose sole start and accept state is `H.subgroupGraph.base`. -/
def coreNFA (H : Subgroup (FreeGroup α)) : NFA (α × Bool) H.subgroupGraph.graph.V where
  step v a := { w | ∃ e : H.subgroupGraph.graph.E,
    H.subgroupGraph.graph.src e = v ∧
      H.subgroupGraph.graph.tgt e = w ∧ H.subgroupGraph.label e = a }
  start := { H.subgroupGraph.base }
  accept := { H.subgroupGraph.base }

/-- Definitional formula for `coreNFA`. -/
theorem coreNFA_def (H : Subgroup (FreeGroup α)) :
    coreNFA H = {
      step := fun v a => { w | ∃ e : H.subgroupGraph.graph.E,
        H.subgroupGraph.graph.src e = v ∧
          H.subgroupGraph.graph.tgt e = w ∧ H.subgroupGraph.label e = a }
      start := { H.subgroupGraph.base }
      accept := { H.subgroupGraph.base } } := by
  rfl

/-- Start states of `coreNFA H`. -/
@[simp]
theorem coreNFA_start (H : Subgroup (FreeGroup α)) :
    (coreNFA H).start = { H.subgroupGraph.base } := by
  rfl

/-- Accept states of `coreNFA H`. -/
@[simp]
theorem coreNFA_accept (H : Subgroup (FreeGroup α)) :
    (coreNFA H).accept = { H.subgroupGraph.base } := by
  rfl

/-- Transitions of `coreNFA H`. -/
@[simp]
theorem mem_coreNFA_step_iff {H : Subgroup (FreeGroup α)}
    {v w : H.subgroupGraph.graph.V} {a : α × Bool} :
    w ∈ (coreNFA H).step v a ↔
      ∃ e : H.subgroupGraph.graph.E,
        H.subgroupGraph.graph.src e = v ∧
          H.subgroupGraph.graph.tgt e = w ∧ H.subgroupGraph.label e = a := by
  rw [coreNFA_def]
  rfl

/-- `coreNFA H` is deterministic (at most one target state per source vertex and label). -/
theorem coreNFA_deterministic (H : Subgroup (FreeGroup α))
    (v : H.subgroupGraph.graph.V) (a : α × Bool) :
    ((coreNFA H).step v a).Subsingleton := by
  intro w₁ hw₁ w₂ hw₂
  obtain ⟨e₁, hs₁, ht₁, hl₁⟩ := (mem_coreNFA_step_iff).mp hw₁
  obtain ⟨e₂, hs₂, ht₂, hl₂⟩ := (mem_coreNFA_step_iff).mp hw₂
  have hfold := (TauCeti.StallingsGraph.isFolded_def H.subgroupGraph).mp
    H.subgroupGraph_isFolded
  have he : e₁ = e₂ := hfold e₁ e₂ (hs₁.trans hs₂.symm) (hl₁.trans hl₂.symm)
  exact ht₁.symm.trans ((congrArg H.subgroupGraph.graph.tgt he).trans ht₂)

/-- Partial transition function of the DFA $\mathcal{A}_{\widehat{\Delta}_H}$. -/
noncomputable def corePartialStep (H : Subgroup (FreeGroup α))
    (v : H.subgroupGraph.graph.V) (a : α × Bool) :
    Option H.subgroupGraph.graph.V := by
  classical
  exact if h : ∃ w, w ∈ (coreNFA H).step v a then some h.choose else none

/-- Definitional formula for `corePartialStep`. -/
theorem corePartialStep_def (H : Subgroup (FreeGroup α))
    (v : H.subgroupGraph.graph.V) (a : α × Bool) :
    corePartialStep H v a =
      let _ := Classical.propDecidable
      if h : ∃ w, w ∈ (coreNFA H).step v a then some h.choose else none := by
  classical
  rfl

/-- `corePartialStep` returns `some w` iff `w` is the unique transition target in `coreNFA H`. -/
@[simp]
theorem corePartialStep_eq_some_iff {H : Subgroup (FreeGroup α)}
    {v w : H.subgroupGraph.graph.V} {a : α × Bool} :
    corePartialStep H v a = some w ↔ w ∈ (coreNFA H).step v a := by
  classical
  rw [corePartialStep_def]
  split_ifs with h
  · constructor
    · intro hw
      have hvw : h.choose = w := Option.some.inj hw
      exact hvw ▸ h.choose_spec
    · intro hw
      exact congrArg some (coreNFA_deterministic H v a h.choose_spec hw)
  · constructor
    · intro hnone
      simp at hnone
    · intro hw
      exact False.elim (h ⟨w, hw⟩)

/-- Completed DFA version of $\mathcal{A}_{\widehat{\Delta}_H}$ with a sink state `none`. -/
noncomputable def coreDFA (H : Subgroup (FreeGroup α)) :
    DFA (α × Bool) (Option H.subgroupGraph.graph.V) where
  step q a :=
    match q with
    | none => none
    | some v => corePartialStep H v a
  start := some H.subgroupGraph.base
  accept := { some H.subgroupGraph.base }

/-- Definitional formula for `coreDFA`. -/
theorem coreDFA_def (H : Subgroup (FreeGroup α)) :
    coreDFA H = {
      step := fun q a =>
        match q with
        | none => none
        | some v => corePartialStep H v a
      start := some H.subgroupGraph.base
      accept := { some H.subgroupGraph.base } } := by
  rfl

/-- Start state of `coreDFA H`. -/
@[simp]
theorem coreDFA_start (H : Subgroup (FreeGroup α)) :
    (coreDFA H).start = some H.subgroupGraph.base := by
  rfl

/-- Accept states of `coreDFA H`. -/
@[simp]
theorem coreDFA_accept (H : Subgroup (FreeGroup α)) :
    (coreDFA H).accept = { some H.subgroupGraph.base } := by
  rfl

/-- Transition from the sink state `none` in `coreDFA H`. -/
@[simp]
theorem coreDFA_step_none (H : Subgroup (FreeGroup α)) (a : α × Bool) :
    (coreDFA H).step none a = none := by
  rfl

/-- Transition from a vertex state `some v` in `coreDFA H`. -/
@[simp]
theorem coreDFA_step_some (H : Subgroup (FreeGroup α))
    (v : H.subgroupGraph.graph.V) (a : α × Bool) :
    (coreDFA H).step (some v) a = corePartialStep H v a := by
  rfl

private theorem serre_path_exists_cons_left {Γ : TauCeti.SerreGraph}
    {a b : Γ.V} (p : Γ.Path a b) (hp : p.length ≠ 0) :
    ∃ (c : Γ.V) (e : @Quiver.Hom Γ.V Γ.toQuiver a c)
      (p' : @Quiver.Path Γ.V Γ.toQuiver c b),
      p = e.toPath.comp p' ∧ p.length = p'.length + 1 := by
  let _ := Γ.toQuiver
  exact (Quiver.Path.length_ne_zero_iff_eq_comp p).mp hp

private theorem coreNFA_path_iff_serre_path (H : Subgroup (FreeGroup α))
    (w : List (α × Bool)) (u v : H.subgroupGraph.graph.V) :
    Nonempty ((coreNFA H).Path u v w) ↔
      ∃ p : H.subgroupGraph.graph.Path u v, H.subgroupGraph.word p = w := by
  induction w generalizing u with
  | nil =>
    constructor
    · rintro ⟨hp⟩
      cases hp
      exact ⟨.nil, H.subgroupGraph.word_nil _⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => exact ⟨.nil _⟩
      | cons _ _ => simp at hp
  | cons a w ih =>
    constructor
    · rintro ⟨hp⟩
      cases hp with
      | cons t _ _ _ _ hstep htail =>
        obtain ⟨e, hs, ht, hl⟩ := (mem_coreNFA_step_iff).mp hstep
        obtain ⟨p, hp'⟩ := (ih t).mp ⟨htail⟩
        let eHom : Quiver.Hom u t := ⟨e, hs, ht⟩
        refine ⟨eHom.toPath.comp p, ?_⟩
        rw [H.subgroupGraph.word_comp, H.subgroupGraph.word_toPath, hp']
        simpa [eHom] using hl
    · rintro ⟨p, hp⟩
      have hp_ne : p.length ≠ 0 := by
        intro hzero
        cases p with
        | nil => simp at hp
        | cons _ _ => simp at hzero
      obtain ⟨c, eHom, p', hp_eq, _⟩ := serre_path_exists_cons_left p hp_ne
      subst hp_eq
      rw [H.subgroupGraph.word_comp, H.subgroupGraph.word_toPath] at hp
      simp only [List.singleton_append, List.cons.injEq] at hp
      have hstep : c ∈ (coreNFA H).step u a :=
        (mem_coreNFA_step_iff).mpr ⟨eHom.1, eHom.2.1, eHom.2.2, hp.1⟩
      obtain ⟨htail⟩ := (ih c).mpr ⟨p', hp.2⟩
      exact ⟨NFA.Path.cons c u v a w hstep htail⟩

/-- Paths in `coreNFA H` from `u` to `v` labeled by `w` correspond precisely to Serre paths in
`H.subgroupGraph` from `u` to `v` reading `w`. -/
theorem coreNFA_evalFrom_iff_exists_path (H : Subgroup (FreeGroup α))
    (u v : H.subgroupGraph.graph.V) (w : List (α × Bool)) :
    v ∈ (coreNFA H).evalFrom {u} w ↔
      ∃ p : H.subgroupGraph.graph.Path u v, H.subgroupGraph.word p = w :=
  (NFA.mem_evalFrom_iff_nonempty_path).trans (coreNFA_path_iff_serre_path H w u v)

/-- Acceptance in `coreNFA H` characterizes words read along based loops in `H.subgroupGraph`. -/
theorem mem_coreNFA_accepts_iff (H : Subgroup (FreeGroup α)) (w : List (α × Bool)) :
    w ∈ (coreNFA H).accepts ↔
      ∃ p : H.subgroupGraph.graph.Path H.subgroupGraph.base H.subgroupGraph.base,
        H.subgroupGraph.word p = w := by
  rw [NFA.accepts_iff_exists_path]
  constructor
  · rintro ⟨s, hs, t, ht, hp⟩
    rw [coreNFA_start, Set.mem_singleton_iff] at hs
    rw [coreNFA_accept, Set.mem_singleton_iff] at ht
    subst hs ht
    exact (coreNFA_path_iff_serre_path H w _ _).mp hp
  · rintro ⟨p, hp⟩
    refine ⟨H.subgroupGraph.base, rfl, H.subgroupGraph.base, rfl, ?_⟩
    exact (coreNFA_path_iff_serre_path H w _ _).mpr ⟨p, hp⟩

/-- Every word accepted by `coreNFA H` represents an element of `H`. -/
theorem mk_mem_of_mem_coreNFA_accepts {H : Subgroup (FreeGroup α)} {w : List (α × Bool)}
    (hw : w ∈ (coreNFA H).accepts) : FreeGroup.mk w ∈ H := by
  obtain ⟨p, hp⟩ := (mem_coreNFA_accepts_iff H w).mp hw
  have hmem : H.subgroupGraph.read p ∈ H.subgroupGraph.subgroup H.subgroupGraph.base :=
    H.subgroupGraph.read_mem_subgroup p
  rw [H.subgroupGraph_subgroup, H.subgroupGraph.read_eq_mk_word, hp] at hmem
  exact hmem

private theorem coreDFA_evalFrom_none (H : Subgroup (FreeGroup α)) (w : List (α × Bool)) :
    (coreDFA H).evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons _ w ih => simpa [DFA.evalFrom_cons] using ih

private theorem coreDFA_evalFrom_some_eq_some_iff (H : Subgroup (FreeGroup α))
    (u v : H.subgroupGraph.graph.V) (w : List (α × Bool)) :
    (coreDFA H).evalFrom (some u) w = some v ↔ v ∈ (coreNFA H).evalFrom {u} w := by
  induction w generalizing u with
  | nil =>
    simp [DFA.evalFrom_nil, NFA.evalFrom_nil, eq_comm]
  | cons a w ih =>
    rw [DFA.evalFrom_cons, NFA.evalFrom_cons, NFA.stepSet_singleton]
    cases hstep : (coreDFA H).step (some u) a with
    | none =>
      rw [coreDFA_evalFrom_none]
      constructor
      · intro h
        simp at h
      · intro h
        obtain ⟨t, ht, _⟩ := (NFA.mem_evalFrom_iff_exists).mp h
        have hsome : corePartialStep H u a = some t := corePartialStep_eq_some_iff.mpr ht
        rw [coreDFA_step_some, hsome] at hstep
        simp at hstep
    | some t =>
      have ht : t ∈ (coreNFA H).step u a := by
        rw [coreDFA_step_some] at hstep
        exact corePartialStep_eq_some_iff.mp hstep
      rw [ih t]
      constructor
      · intro h
        exact (NFA.mem_evalFrom_iff_exists).mpr ⟨t, ht, h⟩
      · intro h
        obtain ⟨t', ht', hrem⟩ := (NFA.mem_evalFrom_iff_exists).mp h
        have htt' : t = t' := coreNFA_deterministic H u a ht ht'
        exact htt' ▸ hrem

/-- The completed DFA `coreDFA H` recognizes the exact same language as `coreNFA H`. -/
theorem coreDFA_accepts_eq (H : Subgroup (FreeGroup α)) :
    (coreDFA H).accepts = (coreNFA H).accepts := by
  ext w
  rw [DFA.mem_accepts, NFA.mem_accepts]
  change (coreDFA H).evalFrom (some H.subgroupGraph.base) w ∈
      ({ some H.subgroupGraph.base } : Set _) ↔
    ∃ s ∈ ({ H.subgroupGraph.base } : Set _),
      s ∈ (coreNFA H).evalFrom { H.subgroupGraph.base } w
  simp only [Set.mem_singleton_iff, exists_eq_left]
  exact coreDFA_evalFrom_some_eq_some_iff H H.subgroupGraph.base H.subgroupGraph.base w

/-- Theorem `Theorem:lang_extended_core` (§3, K&M Theorem 5.1): `subgroupLanguage H` is contained
in `(coreNFA H).accepts`, and every word in `(coreNFA H).accepts \ subgroupLanguage H` is
unreduced. -/
theorem lang_extended_core (H : Subgroup (FreeGroup α)) :
    subgroupLanguage H ≤ (coreNFA H).accepts ∧
      ∀ w ∈ (coreNFA H).accepts \ subgroupLanguage H, ¬ FreeGroup.IsReduced w := by
  constructor
  · intro w hw
    obtain ⟨hred, hmem⟩ := (mem_subgroupLanguage_iff).mp hw
    have hmem' : FreeGroup.mk w ∈ H.subgroupGraph.subgroup H.subgroupGraph.base := by
      simpa [H.subgroupGraph_subgroup] using hmem
    obtain ⟨p, hp, hread⟩ := H.subgroupGraph.mem_subgroup_iff_exists_reduced_path.mp hmem'
    have hword_red : FreeGroup.IsReduced (H.subgroupGraph.word p) :=
      H.subgroupGraph_isFolded.isReduced_word H.subgroupGraph p hp
    have hmk : FreeGroup.mk (H.subgroupGraph.word p) = FreeGroup.mk w := by
      rw [← H.subgroupGraph.read_eq_mk_word, hread]
    have hweq : H.subgroupGraph.word p = w := hword_red.eq_of_mk_eq hred hmk
    exact (mem_coreNFA_accepts_iff H w).mpr ⟨p, hweq⟩
  · rintro w ⟨hacc, hnmem⟩ hred
    exact hnmem ⟨hred, mk_mem_of_mem_coreNFA_accepts hacc⟩

/-- Characterization of `subgroupLanguage H` as the reduced words accepted by `coreNFA H`. -/
theorem coreNFA_accepts_inter_isReduced (H : Subgroup (FreeGroup α)) :
    (coreNFA H).accepts ⊓ { w | FreeGroup.IsReduced w } = subgroupLanguage H := by
  ext w
  constructor
  · rintro ⟨hacc, hred⟩
    exact ⟨hred, mk_mem_of_mem_coreNFA_accepts hacc⟩
  · intro hw
    exact ⟨(lang_extended_core H).1 hw, hw.1⟩

/-- Characterization of `subgroupLanguage H` as the reduced words accepted by `coreDFA H`. -/
theorem coreDFA_accepts_inter_isReduced (H : Subgroup (FreeGroup α)) :
    (coreDFA H).accepts ⊓ { w | FreeGroup.IsReduced w } = subgroupLanguage H := by
  rw [coreDFA_accepts_eq]
  exact coreNFA_accepts_inter_isReduced H

end CoreAutomaton

section VertexDegreeAndCoreProperties

variable {α : Type*}

/-- Outgoing degree of a vertex in a Serre graph. -/
noncomputable def outDegree (Γ : SerreGraph) (v : Γ.V) : ℕ :=
  Nat.card { e : Γ.E // Γ.src e = v }

/-- Incoming degree of a vertex in a Serre graph. -/
noncomputable def inDegree (Γ : SerreGraph) (v : Γ.V) : ℕ :=
  Nat.card { e : Γ.E // Γ.tgt e = v }

/-- Definitional formula for `outDegree`. -/
theorem outDegree_def (Γ : SerreGraph) (v : Γ.V) :
    outDegree Γ v = Nat.card { e : Γ.E // Γ.src e = v } := by
  rfl

/-- Definitional formula for `inDegree`. -/
theorem inDegree_def (Γ : SerreGraph) (v : Γ.V) :
    inDegree Γ v = Nat.card { e : Γ.E // Γ.tgt e = v } := by
  rfl

/-- In any Serre graph, edge reversal equates outgoing and incoming degrees at every vertex. -/
theorem outDegree_eq_inDegree (Γ : SerreGraph) (v : Γ.V) :
    outDegree Γ v = inDegree Γ v := by
  rw [outDegree_def, inDegree_def]
  refine Nat.card_congr ?_
  exact {
    toFun := fun e => ⟨Γ.rev e.1, by simpa [Γ.tgt_rev] using e.2⟩
    invFun := fun e => ⟨Γ.rev e.1, by simpa [Γ.src_rev] using e.2⟩
    left_inv := fun e => Subtype.ext (Γ.rev_rev e.1)
    right_inv := fun e => Subtype.ext (Γ.rev_rev e.1) }

/-- Common vertex degree in a Serre graph (`deg(v) = deg^+(v) = deg^-(v)`). -/
noncomputable def vertexDegree (Γ : SerreGraph) (v : Γ.V) : ℕ :=
  outDegree Γ v

/-- Definitional formula for `vertexDegree`. -/
theorem vertexDegree_def (Γ : SerreGraph) (v : Γ.V) :
    vertexDegree Γ v = outDegree Γ v := by
  rfl

/-- `vertexDegree` equals `inDegree`. -/
theorem vertexDegree_eq_inDegree (Γ : SerreGraph) (v : Γ.V) :
    vertexDegree Γ v = inDegree Γ v :=
  outDegree_eq_inDegree Γ v

/-- Vertex degrees are preserved by based labelled graph isomorphisms. -/
theorem vertexDegree_eq_of_iso {S T : StallingsGraph α} (f : S.Iso T) (v : S.graph.V) :
    vertexDegree T.graph (f.vertexEquiv v) = vertexDegree S.graph v := by
  rw [vertexDegree_def, outDegree_def, vertexDegree_def, outDegree_def]
  refine Nat.card_congr ?_
  exact {
    toFun := fun e => ⟨f.dartEquiv.symm e.1, by
      apply f.vertexEquiv.injective
      rw [f.map_src, Equiv.apply_symm_apply, e.2]⟩
    invFun := fun e => ⟨f.dartEquiv e.1, by rw [← f.map_src, e.2]⟩
    left_inv := fun e => Subtype.ext (Equiv.apply_symm_apply _ _)
    right_inv := fun e => Subtype.ext (Equiv.symm_apply_apply _ _) }

/-- Local quiver instance for `H.subgroupGraph.graph`. -/
local instance instQuiverSubgroupGraphDeg (H : Subgroup (FreeGroup α)) :
    Quiver H.subgroupGraph.graph.V :=
  H.subgroupGraph.graph.toQuiver

/-- Local quiver instance for `H.cosetGraph.graph`. -/
local instance instQuiverCosetGraphDeg (H : Subgroup (FreeGroup α)) :
    Quiver H.cosetGraph.graph.V :=
  H.cosetGraph.graph.toQuiver

private theorem freeGroup_mk_singleton_inv (l : α × Bool) :
    (FreeGroup.mk [l])⁻¹ = FreeGroup.mk [(l.1, !l.2)] := by
  rw [FreeGroup.inv_mk]
  rfl

/-- At every vertex `v` of `H.cosetGraph`, outgoing darts biject via their label with
`α × Bool` (`Σ = A ∪ A⁻¹`). -/
def cosetGraphOutEquivSigma (H : Subgroup (FreeGroup α)) (v : H.cosetGraph.graph.V) :
    { e : H.cosetGraph.graph.E // H.cosetGraph.graph.src e = v } ≃ α × Bool where
  toFun e := H.cosetGraph.label e.1
  invFun l := ⟨(v, l), H.cosetGraph_src (v, l)⟩
  left_inv e := by
    apply Subtype.ext
    apply Prod.ext
    · exact (by simpa [H.cosetGraph_src] using e.2 : e.1.1 = v).symm
    · exact H.cosetGraph_label e.1
  right_inv l := H.cosetGraph_label (v, l)

/-- Definitional formula for `cosetGraphOutEquivSigma`. -/
theorem cosetGraphOutEquivSigma_def (H : Subgroup (FreeGroup α)) (v : H.cosetGraph.graph.V) :
    cosetGraphOutEquivSigma H v = {
      toFun := fun e => H.cosetGraph.label e.1
      invFun := fun l => ⟨(v, l), H.cosetGraph_src (v, l)⟩
      left_inv := fun e => by
        apply Subtype.ext
        apply Prod.ext
        · exact (by simpa [H.cosetGraph_src] using e.2 : e.1.1 = v).symm
        · exact H.cosetGraph_label e.1
      right_inv := fun l => H.cosetGraph_label (v, l) } := by
  rfl

/-- Forward map of `cosetGraphOutEquivSigma`. -/
@[simp]
theorem cosetGraphOutEquivSigma_apply (H : Subgroup (FreeGroup α)) (v : H.cosetGraph.graph.V)
    (e : { e : H.cosetGraph.graph.E // H.cosetGraph.graph.src e = v }) :
    cosetGraphOutEquivSigma H v e = H.cosetGraph.label e.1 := by
  rfl

/-- Inverse map of `cosetGraphOutEquivSigma`. -/
@[simp]
theorem cosetGraphOutEquivSigma_symm_apply (H : Subgroup (FreeGroup α))
    (v : H.cosetGraph.graph.V) (l : α × Bool) :
    (cosetGraphOutEquivSigma H v).symm l = ⟨(v, l), H.cosetGraph_src (v, l)⟩ := by
  rfl

/-- At every vertex `v` of `H.cosetGraph`, incoming darts biject via their label with
`α × Bool` (`Σ = A ∪ A⁻¹`). -/
def cosetGraphInEquivSigma (H : Subgroup (FreeGroup α)) (v : H.cosetGraph.graph.V) :
    { e : H.cosetGraph.graph.E // H.cosetGraph.graph.tgt e = v } ≃ α × Bool where
  toFun e := H.cosetGraph.label e.1
  invFun l := ⟨(Subgroup.cosetStep H v (FreeGroup.mk [(l.1, !l.2)]), l), by
    rw [H.cosetGraph_tgt, Subgroup.cosetStep_mul, ← freeGroup_mk_singleton_inv,
      inv_mul_cancel, Subgroup.cosetStep_one]⟩
  left_inv e := by
    apply Subtype.ext
    apply Prod.ext
    · dsimp only
      have ht : Subgroup.cosetStep H e.1.1 (FreeGroup.mk [e.1.2]) = v := by
        simpa [H.cosetGraph_tgt] using e.2
      calc Subgroup.cosetStep H v (FreeGroup.mk [(e.1.2.1, !e.1.2.2)])
          = Subgroup.cosetStep H (Subgroup.cosetStep H e.1.1 (FreeGroup.mk [e.1.2]))
              (FreeGroup.mk [(e.1.2.1, !e.1.2.2)]) := by rw [ht]
        _ = e.1.1 := by
            rw [Subgroup.cosetStep_mul, ← freeGroup_mk_singleton_inv,
              mul_inv_cancel, Subgroup.cosetStep_one]
    · exact H.cosetGraph_label e.1
  right_inv l := H.cosetGraph_label _

/-- Definitional formula for `cosetGraphInEquivSigma`. -/
theorem cosetGraphInEquivSigma_def (H : Subgroup (FreeGroup α)) (v : H.cosetGraph.graph.V) :
    cosetGraphInEquivSigma H v = {
      toFun := fun e => H.cosetGraph.label e.1
      invFun := fun l => ⟨(Subgroup.cosetStep H v (FreeGroup.mk [(l.1, !l.2)]), l), by
        rw [H.cosetGraph_tgt, Subgroup.cosetStep_mul, ← freeGroup_mk_singleton_inv,
          inv_mul_cancel, Subgroup.cosetStep_one]⟩
      left_inv := fun e => by
        apply Subtype.ext
        apply Prod.ext
        · dsimp only
          have ht : Subgroup.cosetStep H e.1.1 (FreeGroup.mk [e.1.2]) = v := by
            simpa [H.cosetGraph_tgt] using e.2
          calc Subgroup.cosetStep H v (FreeGroup.mk [(e.1.2.1, !e.1.2.2)])
              = Subgroup.cosetStep H (Subgroup.cosetStep H e.1.1 (FreeGroup.mk [e.1.2]))
                  (FreeGroup.mk [(e.1.2.1, !e.1.2.2)]) := by rw [ht]
            _ = e.1.1 := by
                rw [Subgroup.cosetStep_mul, ← freeGroup_mk_singleton_inv,
                  mul_inv_cancel, Subgroup.cosetStep_one]
        · exact H.cosetGraph_label e.1
      right_inv := fun l => H.cosetGraph_label _ } := by
  rfl

/-- Forward map of `cosetGraphInEquivSigma`. -/
@[simp]
theorem cosetGraphInEquivSigma_apply (H : Subgroup (FreeGroup α)) (v : H.cosetGraph.graph.V)
    (e : { e : H.cosetGraph.graph.E // H.cosetGraph.graph.tgt e = v }) :
    cosetGraphInEquivSigma H v e = H.cosetGraph.label e.1 := by
  rfl

/-- Inverse map of `cosetGraphInEquivSigma`. -/
@[simp]
theorem cosetGraphInEquivSigma_symm_apply (H : Subgroup (FreeGroup α))
    (v : H.cosetGraph.graph.V) (l : α × Bool) :
    ((cosetGraphInEquivSigma H v).symm l).1 =
      (Subgroup.cosetStep H v (FreeGroup.mk [(l.1, !l.2)]), l) := by
  rfl

/-- `2m`-out-regularity of the extended Schreier graph `H.cosetGraph` (§3.1): every vertex has
`2 * Fintype.card α` outgoing darts. -/
theorem cosetGraph_outDegree_eq [Fintype α] (H : Subgroup (FreeGroup α))
    (v : H.cosetGraph.graph.V) :
    Nat.card { e : H.cosetGraph.graph.E // H.cosetGraph.graph.src e = v } =
      2 * Fintype.card α := by
  rw [Nat.card_congr (cosetGraphOutEquivSigma H v), Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_bool, mul_comm]

/-- `2m`-in-regularity of the extended Schreier graph `H.cosetGraph` (§3.1): every vertex has
`2 * Fintype.card α` incoming darts. -/
theorem cosetGraph_inDegree_eq [Fintype α] (H : Subgroup (FreeGroup α))
    (v : H.cosetGraph.graph.V) :
    Nat.card { e : H.cosetGraph.graph.E // H.cosetGraph.graph.tgt e = v } =
      2 * Fintype.card α := by
  rw [Nat.card_congr (cosetGraphInEquivSigma H v), Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_bool, mul_comm]

/-- Every outgoing label map at a vertex of a folded Stallings graph is injective. -/
theorem injective_label_of_isFolded {S : StallingsGraph α} (hS : S.IsFolded) (v : S.graph.V) :
    Function.Injective (fun e : { e : S.graph.E // S.graph.src e = v } => S.label e.1) := by
  intro e₁ e₂ h
  have hfold := (TauCeti.StallingsGraph.isFolded_def S).mp hS
  exact Subtype.ext (hfold e₁.1 e₂.1 (e₁.2.trans e₂.2.symm) h)

/-- Lemma `lem:properties_core` (2): every vertex in `H.subgroupGraph` has degree at most `2m`. -/
theorem subgroupGraph_vertexDegree_le [Fintype α] (H : Subgroup (FreeGroup α))
    (v : H.subgroupGraph.graph.V) :
    vertexDegree H.subgroupGraph.graph v ≤ 2 * Fintype.card α := by
  rw [vertexDegree_def, outDegree_def]
  have hinj := injective_label_of_isFolded H.subgroupGraph_isFolded v
  have hle := Nat.card_le_card_of_injective _ hinj
  simpa [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool, mul_comm] using hle

/-- In `H.subgroupGraph`, every non-base vertex has finite out-degree when `α` is finite, and at
least two outgoing darts. -/
theorem two_le_subgroupGraph_vertexDegree_of_ne_base [Finite α]
    (H : Subgroup (FreeGroup α)) {v : H.subgroupGraph.graph.V}
    (hv : v ≠ H.subgroupGraph.base) :
    2 ≤ vertexDegree H.subgroupGraph.graph v := by
  classical
  rw [vertexDegree_def, outDegree_def]
  have : Finite { e : H.subgroupGraph.graph.E // H.subgroupGraph.graph.src e = v } :=
    Finite.of_injective _ (injective_label_of_isFolded H.subgroupGraph_isFolded v)
  obtain ⟨hreach, _⟩ := (H.subgroupGraph.graph.isCore_iff H.subgroupGraph.base).mp
    H.subgroupGraph_isCore
  obtain ⟨p⟩ := hreach v
  cases p with
  | nil => exact False.elim (hv rfl)
  | cons p e =>
    let e₁ : { e : H.subgroupGraph.graph.E // H.subgroupGraph.graph.src e = v } :=
      ⟨H.subgroupGraph.graph.rev e.1, by simpa [H.subgroupGraph.graph.src_rev] using e.2.2⟩
    obtain ⟨f, hfs, hfne⟩ :=
      SerreGraph.IsCore.exists_outgoing_ne H.subgroupGraph.graph H.subgroupGraph.base
        H.subgroupGraph_isCore e₁.1 (by rw [e₁.2]; exact hv)
    let e₂ : { e : H.subgroupGraph.graph.E // H.subgroupGraph.graph.src e = v } :=
      ⟨f, hfs.trans e₁.2⟩
    have hne : e₁ ≠ e₂ := fun h => hfne (congrArg Subtype.val h).symm
    have hsub :
        ({ e₁, e₂ } : Set { e : H.subgroupGraph.graph.E // H.subgroupGraph.graph.src e = v }) ⊆
          Set.univ :=
      Set.subset_univ _
    have hpair :
        Nat.card
            ({ e₁, e₂ } :
              Set { e : H.subgroupGraph.graph.E // H.subgroupGraph.graph.src e = v }) = 2 := by
      have hfin :
          ({ e₁, e₂ } :
            Set { e : H.subgroupGraph.graph.E // H.subgroupGraph.graph.src e = v }).Finite :=
        Set.toFinite _
      rw [Nat.card_eq_card_finite_toFinset hfin]
      convert Finset.card_pair hne
      ext x
      simp
    have hmono := Nat.card_mono (Set.finite_univ) hsub
    rw [Nat.card_univ, hpair] at hmono
    exact hmono

/-- Lemma `lem:properties_core` (1): `H.subgroupGraph` has no degree-one vertices except possibly
the base vertex `H.subgroupGraph.base`. -/
theorem subgroupGraph_vertexDegree_ne_one [Finite α] (H : Subgroup (FreeGroup α))
    {v : H.subgroupGraph.graph.V} (hv : v ≠ H.subgroupGraph.base) :
    vertexDegree H.subgroupGraph.graph v ≠ 1 := by
  have h2 := two_le_subgroupGraph_vertexDegree_of_ne_base H hv
  omega

/-- Lemma `lem:properties_core` (5) (`lem-euler-path`, list-decomposition form): for every dart
`e` of `H.subgroupGraph`, there exists a reduced closed path based at `H.subgroupGraph.base`
traversing `e` exactly once. -/
theorem exists_reduced_closed_path_mem_once (H : Subgroup (FreeGroup α))
    (e : H.subgroupGraph.graph.E) :
    ∃ (p : H.subgroupGraph.graph.Path H.subgroupGraph.base H.subgroupGraph.base)
      (l₁ l₂ : List H.subgroupGraph.graph.E),
      SerreGraph.Path.IsReduced H.subgroupGraph.graph p ∧
        SerreGraph.Path.darts H.subgroupGraph.graph p = l₁ ++ e :: l₂ ∧
        e ∉ l₁ ∧ e ∉ l₂ := by
  obtain ⟨_, hcover⟩ := (H.subgroupGraph.graph.isCore_iff H.subgroupGraph.base).mp
    H.subgroupGraph_isCore
  obtain ⟨q, hq_red, hq_mem⟩ := hcover e
  have hstrong :
      ∀ (n : ℕ) (q : H.subgroupGraph.graph.Path H.subgroupGraph.base H.subgroupGraph.base),
        q.length ≤ n → SerreGraph.Path.IsReduced H.subgroupGraph.graph q →
        e ∈ SerreGraph.Path.darts H.subgroupGraph.graph q →
        ∃ (p : H.subgroupGraph.graph.Path H.subgroupGraph.base H.subgroupGraph.base)
          (l₁ l₂ : List H.subgroupGraph.graph.E),
          SerreGraph.Path.IsReduced H.subgroupGraph.graph p ∧
            SerreGraph.Path.darts H.subgroupGraph.graph p = l₁ ++ e :: l₂ ∧
            e ∉ l₁ ∧ e ∉ l₂ := by
    intro n
    induction n with
    | zero =>
      intro q hlen _ hmem
      have hq0 : q.length = 0 := Nat.le_zero.mp hlen
      cases q with
      | nil => simp at hmem
      | cons _ _ => simp at hq0
    | succ n ih =>
      intro q hlen hred hmem
      obtain ⟨q₁, q₂, hq_eq⟩ :=
        SerreGraph.Path.exists_eq_cons_comp_of_mem_darts H.subgroupGraph.graph q hmem
      subst hq_eq
      by_cases he1 : e ∈ SerreGraph.Path.darts H.subgroupGraph.graph q₁
      · obtain ⟨q₀, r₀, hq₁_eq⟩ :=
          SerreGraph.Path.exists_eq_cons_comp_of_mem_darts H.subgroupGraph.graph q₁ he1
        let q' := (q₀.cons (H.subgroupGraph.graph.dart e)).comp q₂
        have hred_left :
            SerreGraph.Path.IsReduced H.subgroupGraph.graph
              (q₁.cons (H.subgroupGraph.graph.dart e)) :=
          hred.of_comp_left H.subgroupGraph.graph
        have hred_q0e :
            SerreGraph.Path.IsReduced H.subgroupGraph.graph
              (q₀.cons (H.subgroupGraph.graph.dart e)) := by
          have hq₁_red := hred_left.of_cons H.subgroupGraph.graph
          rw [hq₁_eq] at hq₁_red
          exact hq₁_red.of_comp_left H.subgroupGraph.graph
        have hred_q2 := hred.of_comp_right H.subgroupGraph.graph
        have hjoin :
            ∀ a ∈ (SerreGraph.Path.darts H.subgroupGraph.graph
                (q₀.cons (H.subgroupGraph.graph.dart e))).getLast?,
              ∀ b ∈ (SerreGraph.Path.darts H.subgroupGraph.graph q₂).head?,
              b ≠ H.subgroupGraph.graph.rev a := by
          intro a ha b hb
          have hjoin_orig := ((SerreGraph.Path.isReduced_comp_iff H.subgroupGraph.graph
            (q₁.cons (H.subgroupGraph.graph.dart e)) q₂).mp hred).2.2
          have ha' : a = e := by
            rw [SerreGraph.Path.darts_cons H.subgroupGraph.graph, SerreGraph.dart_val,
              List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha
            exact ha.symm
          rw [ha']
          exact hjoin_orig e (by
            rw [SerreGraph.Path.darts_cons H.subgroupGraph.graph, SerreGraph.dart_val,
              List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_singleton]
            simp) b hb
        have hq'_red : SerreGraph.Path.IsReduced H.subgroupGraph.graph q' :=
          (SerreGraph.Path.isReduced_comp_iff H.subgroupGraph.graph _ _).mpr
            ⟨hred_q0e, hred_q2, hjoin⟩
        have hq'_len : q'.length ≤ n := by
          have h1 : q₁.length = q₀.length + 1 + r₀.length := by
            rw [hq₁_eq, Quiver.Path.length_comp, Quiver.Path.length_cons]
          have h2 : ((q₁.cons (H.subgroupGraph.graph.dart e)).comp q₂).length =
              q₁.length + 1 + q₂.length := by
            rw [Quiver.Path.length_comp, Quiver.Path.length_cons]
          have h3 : q'.length = q₀.length + 1 + q₂.length := by
            rw [Quiver.Path.length_comp, Quiver.Path.length_cons]
          omega
        have hq'_mem : e ∈ SerreGraph.Path.darts H.subgroupGraph.graph q' := by
          simp [q', SerreGraph.Path.darts_comp, SerreGraph.Path.darts_cons, SerreGraph.dart_val]
        exact ih q' hq'_len hq'_red hq'_mem
      · by_cases he2 : e ∈ SerreGraph.Path.darts H.subgroupGraph.graph q₂
        · obtain ⟨r₁, q₃, hq₂_eq⟩ :=
            SerreGraph.Path.exists_eq_cons_comp_of_mem_darts H.subgroupGraph.graph q₂ he2
          let q' := (q₁.cons (H.subgroupGraph.graph.dart e)).comp q₃
          have hred_left := hred.of_comp_left H.subgroupGraph.graph
          have hred_q2 := hred.of_comp_right H.subgroupGraph.graph
          have hred_q3 : SerreGraph.Path.IsReduced H.subgroupGraph.graph q₃ := by
            rw [hq₂_eq] at hred_q2
            exact hred_q2.of_comp_right H.subgroupGraph.graph
          have hjoin :
              ∀ a ∈ (SerreGraph.Path.darts H.subgroupGraph.graph
                  (q₁.cons (H.subgroupGraph.graph.dart e))).getLast?,
                ∀ b ∈ (SerreGraph.Path.darts H.subgroupGraph.graph q₃).head?,
                b ≠ H.subgroupGraph.graph.rev a := by
            intro a ha b hb
            have hred_e_q3 :
                SerreGraph.Path.IsReduced H.subgroupGraph.graph
                  ((r₁.cons (H.subgroupGraph.graph.dart e)).comp q₃) := by
              rwa [← hq₂_eq]
            have hjoin_orig := ((SerreGraph.Path.isReduced_comp_iff H.subgroupGraph.graph
              (r₁.cons (H.subgroupGraph.graph.dart e)) q₃).mp hred_e_q3).2.2
            have ha' : a = e := by
              rw [SerreGraph.Path.darts_cons H.subgroupGraph.graph, SerreGraph.dart_val,
                List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha
              exact ha.symm
            rw [ha']
            exact hjoin_orig e (by
              rw [SerreGraph.Path.darts_cons H.subgroupGraph.graph, SerreGraph.dart_val,
                List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                List.getLast?_singleton]
              simp) b hb
          have hq'_red : SerreGraph.Path.IsReduced H.subgroupGraph.graph q' :=
            (SerreGraph.Path.isReduced_comp_iff H.subgroupGraph.graph _ _).mpr
              ⟨hred_left, hred_q3, hjoin⟩
          have hq'_len : q'.length ≤ n := by
            have h1 : q₂.length = r₁.length + 1 + q₃.length := by
              rw [hq₂_eq, Quiver.Path.length_comp, Quiver.Path.length_cons]
            have h2 : ((q₁.cons (H.subgroupGraph.graph.dart e)).comp q₂).length =
                q₁.length + 1 + q₂.length := by
              rw [Quiver.Path.length_comp, Quiver.Path.length_cons]
            have h3 : q'.length = q₁.length + 1 + q₃.length := by
              rw [Quiver.Path.length_comp, Quiver.Path.length_cons]
            omega
          have hq'_mem : e ∈ SerreGraph.Path.darts H.subgroupGraph.graph q' := by
            simp [q', SerreGraph.Path.darts_comp, SerreGraph.Path.darts_cons, SerreGraph.dart_val]
          exact ih q' hq'_len hq'_red hq'_mem
        · refine ⟨(q₁.cons (H.subgroupGraph.graph.dart e)).comp q₂,
            SerreGraph.Path.darts H.subgroupGraph.graph q₁,
            SerreGraph.Path.darts H.subgroupGraph.graph q₂, hred, ?_, he1, he2⟩
          rw [SerreGraph.Path.darts_comp, SerreGraph.Path.darts_cons H.subgroupGraph.graph,
            SerreGraph.dart_val, List.append_assoc, List.singleton_append]
  exact hstrong q.length q le_rfl hq_red hq_mem

/-- Lemma `lem:properties_core` (5) (`lem-euler-path`, `List.count` form): for every dart `e`
of `H.subgroupGraph`, there exists a reduced closed path based at `H.subgroupGraph.base`
traversing `e` with multiplicity `1`. -/
theorem exists_reduced_closed_path_mem_count_one
    (H : Subgroup (FreeGroup α)) [DecidableEq H.subgroupGraph.graph.E]
    (e : H.subgroupGraph.graph.E) :
    ∃ p : H.subgroupGraph.graph.Path H.subgroupGraph.base H.subgroupGraph.base,
      SerreGraph.Path.IsReduced H.subgroupGraph.graph p ∧
        (SerreGraph.Path.darts H.subgroupGraph.graph p).count e = 1 := by
  obtain ⟨p, l₁, l₂, hred, hdarts, hl₁, hl₂⟩ := exists_reduced_closed_path_mem_once H e
  refine ⟨p, hred, ?_⟩
  rw [hdarts, List.count_append, List.count_cons_self,
    List.count_eq_zero.mpr hl₁, List.count_eq_zero.mpr hl₂]

/-- Lemma `lem:properties_core` (6) (`essential_A_delta`): every vertex of `H.subgroupGraph` lies
on an admissible path in `coreNFA H` from `H.subgroupGraph.base` to itself. -/
theorem coreNFA_isEssential (H : Subgroup (FreeGroup α)) (v : H.subgroupGraph.graph.V) :
    (∃ w₁, Nonempty ((coreNFA H).Path H.subgroupGraph.base v w₁)) ∧
      (∃ w₂, Nonempty ((coreNFA H).Path v H.subgroupGraph.base w₂)) := by
  obtain ⟨hreach, _⟩ := (H.subgroupGraph.graph.isCore_iff H.subgroupGraph.base).mp
    H.subgroupGraph_isCore
  obtain ⟨p⟩ := hreach v
  exact ⟨⟨H.subgroupGraph.word p, (coreNFA_path_iff_serre_path H _ _ _).mpr ⟨p, rfl⟩⟩,
    ⟨H.subgroupGraph.word p.reverse, (coreNFA_path_iff_serre_path H _ _ _).mpr ⟨p.reverse, rfl⟩⟩⟩

/-- Casting endpoints of a path in `H.cosetGraph` preserves its read word. -/
theorem cosetGraph_word_cast {H : Subgroup (FreeGroup α)}
    {a b a' b' : H.cosetGraph.graph.V} (ha : a = a') (hb : b = b')
    (p : H.cosetGraph.graph.Path a b) :
    H.cosetGraph.word (p.cast ha hb) = H.cosetGraph.word p := by
  subst ha hb
  rfl

/-- The dart list length of a path in `H.cosetGraph` equals the length of its read word. -/
theorem cosetGraph_length_darts_eq_word {H : Subgroup (FreeGroup α)}
    {a b : H.cosetGraph.graph.V} (q : H.cosetGraph.graph.Path a b) :
    (SerreGraph.Path.darts H.cosetGraph.graph q).length = (H.cosetGraph.word q).length := by
  rw [SerreGraph.Path.length_darts]
  induction q with
  | nil => simp [H.cosetGraph.word_nil]
  | cons q e ih => simp [H.cosetGraph.word_cons, ih]

private theorem head?_darts_label_of_word_cons {H : Subgroup (FreeGroup α)}
    {a b : H.cosetGraph.graph.V} (p : H.cosetGraph.graph.Path a b)
    (l : α × Bool) (w : List (α × Bool)) (hw : H.cosetGraph.word p = l :: w)
    {d : H.cosetGraph.graph.E}
    (hd : d ∈ (SerreGraph.Path.darts H.cosetGraph.graph p).head?) :
    H.cosetGraph.label d = l := by
  induction p generalizing w with
  | nil =>
    rw [H.cosetGraph.word_nil] at hw
    cases hw
  | cons p e ih =>
    cases p with
    | nil =>
      rw [SerreGraph.Path.darts_cons H.cosetGraph.graph,
        SerreGraph.Path.darts_nil, List.nil_append,
        List.head?_cons, Option.mem_def, Option.some.injEq] at hd
      subst hd
      rw [H.cosetGraph.word_cons, H.cosetGraph.word_nil, List.nil_append] at hw
      simp only [List.cons.injEq] at hw
      exact hw.1
    | cons p' f =>
      have hne : SerreGraph.Path.darts H.cosetGraph.graph (p'.cons f) ≠ [] := by
        rw [SerreGraph.Path.darts_cons H.cosetGraph.graph]
        exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      rw [SerreGraph.Path.darts_cons H.cosetGraph.graph, List.head?_append_of_ne_nil _ hne] at hd
      rw [H.cosetGraph.word_cons] at hw
      cases hw' : H.cosetGraph.word (p'.cons f) with
      | nil =>
        rw [H.cosetGraph.word_cons] at hw'
        exact False.elim (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) hw')
      | cons x xs =>
        rw [hw', List.cons_append, List.cons.injEq] at hw
        rcases hw with ⟨rfl, _⟩
        exact ih xs hw' hd

/-- Converting a `FreeGroup.IsReduced` word into a reduced Serre path in `H.cosetGraph`. -/
theorem exists_cosetGraph_reduced_path_of_word (H : Subgroup (FreeGroup α))
    (q : H.cosetGraph.graph.V) (w : List (α × Bool)) (hw : FreeGroup.IsReduced w) :
    ∃ p : H.cosetGraph.graph.Path q (Subgroup.cosetStep H q (FreeGroup.mk w)),
      SerreGraph.Path.IsReduced H.cosetGraph.graph p ∧ H.cosetGraph.word p = w := by
  induction w generalizing q with
  | nil =>
    have h1 : q = Subgroup.cosetStep H q (FreeGroup.mk []) := by
      rw [← FreeGroup.one_eq_mk, Subgroup.cosetStep_one]
    refine ⟨(Quiver.Path.nil : H.cosetGraph.graph.Path q q).cast rfl h1, ?_, ?_⟩
    · rw [SerreGraph.Path.isReduced_cast]
      exact SerreGraph.Path.isReduced_nil _ _
    · rw [cosetGraph_word_cast]
      exact H.cosetGraph.word_nil q
  | cons l w ih =>
    have hw_tail : FreeGroup.IsReduced w := hw.infix ⟨[l], [], by simp⟩
    let q₁ : H.cosetGraph.graph.V := Subgroup.cosetStep H q (FreeGroup.mk [l])
    have he_tgt : H.cosetGraph.graph.tgt (q, l) = q₁ := H.cosetGraph_tgt (q, l)
    let eHom : Quiver.Hom q q₁ := ⟨(q, l), rfl, he_tgt⟩
    obtain ⟨p, hp_red, hp_word⟩ := ih q₁ hw_tail
    have hstep : Subgroup.cosetStep H q₁ (FreeGroup.mk w) =
        Subgroup.cosetStep H q (FreeGroup.mk (l :: w)) := by
      rw [Subgroup.cosetStep_mul, FreeGroup.mul_mk, List.singleton_append]
    refine ⟨(eHom.toPath.comp p).cast rfl hstep, ?_, ?_⟩
    · rw [SerreGraph.Path.isReduced_cast, SerreGraph.Path.isReduced_comp_iff]
      refine ⟨SerreGraph.Path.isReduced_toPath _ _, hp_red, ?_⟩
      intro a ha b hb hrev
      rw [SerreGraph.Path.darts_toPath, List.getLast?_singleton, Option.mem_def,
        Option.some.injEq] at ha
      have ha' : a = (q, l) := by simpa [eHom] using ha.symm
      have hlabel : H.cosetGraph.label b = H.cosetGraph.label (H.cosetGraph.graph.rev a) :=
        congrArg H.cosetGraph.label hrev
      rw [H.cosetGraph.label_rev, ha', H.cosetGraph_label] at hlabel
      cases w with
      | nil =>
        have hlen : (SerreGraph.Path.darts H.cosetGraph.graph p).length = 0 := by
          rw [cosetGraph_length_darts_eq_word, hp_word, List.length_nil]
        rw [List.length_eq_zero_iff.mp hlen] at hb
        simp at hb
      | cons l' w' =>
        have hbl' : H.cosetGraph.label b = l' :=
          head?_darts_label_of_word_cons p l' w' hp_word hb
        have hinv : l' = (l.1, !l.2) := hbl'.symm.trans hlabel
        exact FreeGroup.ne_inv_of_isReduced_cons_cons hw hinv
    · rw [cosetGraph_word_cast, H.cosetGraph.word_comp, H.cosetGraph.word_toPath, hp_word]
      rfl

private theorem cosetGraph_darts_getElem_eq {H : Subgroup (FreeGroup α)}
    {a b : H.cosetGraph.graph.V} (q : H.cosetGraph.graph.Path a b)
    (k : ℕ) (hk : k < (H.cosetGraph.word q).length) :
    (SerreGraph.Path.darts H.cosetGraph.graph q)[k]'(by
      rw [cosetGraph_length_darts_eq_word]
      exact hk) =
      (Subgroup.cosetStep H a (FreeGroup.mk ((H.cosetGraph.word q).take k)),
        (H.cosetGraph.word q)[k]) := by
  induction q with
  | nil =>
    rw [H.cosetGraph.word_nil] at hk
    exact False.elim (Nat.not_lt_zero k hk)
  | @cons c d' q e ih =>
    have hlen_q : (SerreGraph.Path.darts H.cosetGraph.graph q).length =
        (H.cosetGraph.word q).length :=
      cosetGraph_length_darts_eq_word q
    have hlen_cons : (H.cosetGraph.word (q.cons e)).length = (H.cosetGraph.word q).length + 1 := by
      rw [H.cosetGraph.word_cons, List.length_append, List.length_singleton]
    have hk' : k < (H.cosetGraph.word q).length + 1 := hlen_cons ▸ hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hk_lt | rfl
    · have h1 : (SerreGraph.Path.darts H.cosetGraph.graph (q.cons e))[k]'(by
          rw [cosetGraph_length_darts_eq_word]
          exact hk) =
          (SerreGraph.Path.darts H.cosetGraph.graph q)[k]'(by omega) := by
        rw [List.getElem_of_eq (SerreGraph.Path.darts_cons H.cosetGraph.graph q e)]
        exact List.getElem_append_left (by omega)
      have h2 : (H.cosetGraph.word (q.cons e))[k]'hk = (H.cosetGraph.word q)[k]'hk_lt := by
        simp only [H.cosetGraph.word_cons]
        exact List.getElem_append_left hk_lt
      have h3 : (H.cosetGraph.word (q.cons e)).take k = (H.cosetGraph.word q).take k := by
        rw [H.cosetGraph.word_cons]
        exact List.take_append_of_le_length hk_lt.le
      rw [h1, h2, h3, ih hk_lt]
    · have h1 :
          (SerreGraph.Path.darts H.cosetGraph.graph (q.cons e))[(H.cosetGraph.word q).length]'(by
            rw [cosetGraph_length_darts_eq_word]
            exact hk) = e.1 := by
        rw [List.getElem_of_eq (SerreGraph.Path.darts_cons H.cosetGraph.graph q e)]
        rw [List.getElem_append_right (by omega)]
        simp [hlen_q]
      have h2 : (H.cosetGraph.word (q.cons e))[(H.cosetGraph.word q).length]'hk =
          H.cosetGraph.label e.1 := by
        simp only [H.cosetGraph.word_cons]
        rw [List.getElem_append_right le_rfl]
        simp
      have h3 : (H.cosetGraph.word (q.cons e)).take (H.cosetGraph.word q).length =
          H.cosetGraph.word q := by
        rw [H.cosetGraph.word_cons, List.take_append_of_le_length le_rfl, List.take_length]
      rw [h1, h2, h3]
      have hsrc : e.1.1 = c := by simpa [H.cosetGraph_src] using e.2.1
      have hce : c = Subgroup.cosetStep H a (FreeGroup.mk (H.cosetGraph.word q)) := by
        rw [← H.cosetGraph.read_eq_mk_word]
        exact H.cosetGraph_path_endpoint q
      exact Prod.ext (hsrc.trans hce) rfl

/-- Any reduced word `w` with `FreeGroup.mk w ∈ H` embeds its `i`-th dart into
`H.cosetGraph.graph.coreDarts H.cosetGraph.base`. -/
theorem mem_coreDarts_of_reduced_loop_word (H : Subgroup (FreeGroup α))
    (w : List (α × Bool)) (hw_red : FreeGroup.IsReduced w) (hw_mem : FreeGroup.mk w ∈ H)
    {i : ℕ} (hi : i < w.length) :
    (Subgroup.cosetStep H H.cosetGraph.base (FreeGroup.mk (w.take i)), w[i]) ∈
      H.cosetGraph.graph.coreDarts H.cosetGraph.base := by
  have hloop : Subgroup.cosetStep H H.cosetGraph.base (FreeGroup.mk w) = H.cosetGraph.base := by
    rw [H.cosetGraph_base]
    exact (Subgroup.cosetStep_one_eq_iff H (FreeGroup.mk w)).mpr hw_mem
  obtain ⟨p, hp_red, hp_word⟩ :=
    exists_cosetGraph_reduced_path_of_word H H.cosetGraph.base w hw_red
  let p_loop : H.cosetGraph.graph.Path H.cosetGraph.base H.cosetGraph.base := p.cast rfl hloop
  have hp_loop_red : SerreGraph.Path.IsReduced H.cosetGraph.graph p_loop := by
    rwa [SerreGraph.Path.isReduced_cast]
  have hp_loop_word : H.cosetGraph.word p_loop = w := by
    rw [cosetGraph_word_cast, hp_word]
  rw [H.cosetGraph.graph.mem_coreDarts_iff]
  refine ⟨p_loop, hp_loop_red, ?_⟩
  have hlen : (SerreGraph.Path.darts H.cosetGraph.graph p_loop).length = w.length := by
    rw [cosetGraph_length_darts_eq_word, hp_loop_word]
  have hd_eq := cosetGraph_darts_getElem_eq p_loop i (hp_loop_word.symm ▸ hi)
  have hd_mem :
      (SerreGraph.Path.darts H.cosetGraph.graph p_loop)[i]'(hlen.symm ▸ hi) ∈
        SerreGraph.Path.darts H.cosetGraph.graph p_loop :=
    List.getElem_mem _
  convert hd_mem using 1
  rw [hd_eq]
  simp only [hp_loop_word]

/-- A constant word `List.replicate n l` is always freely reduced. -/
theorem isReduced_replicate_letter (n : ℕ) (l : α × Bool) :
    FreeGroup.IsReduced (List.replicate n l) := by
  rw [FreeGroup.IsReduced, List.isChain_iff_getElem]
  intro i hi
  simp only [List.getElem_replicate]
  trivial

/-- Concatenating two reduced words whose boundary letters do not cancel yields a reduced word. -/
theorem isReduced_append_of_getLast?_ne {w₁ w₂ : List (α × Bool)}
    (h₁ : FreeGroup.IsReduced w₁) (h₂ : FreeGroup.IsReduced w₂)
    (hb : ∀ a ∈ w₁.getLast?, ∀ b ∈ w₂.head?, b ≠ (a.1, !a.2)) :
    FreeGroup.IsReduced (w₁ ++ w₂) := by
  rw [FreeGroup.IsReduced, List.isChain_append]
  refine ⟨h₁, h₂, ?_⟩
  intro a ha b hb' hfst
  have hne := hb a ha b hb'
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  simp only at hfst ⊢
  subst hfst
  cases a2 <;> cases b2 <;> simp_all

end VertexDegreeAndCoreProperties

end Papers.arxiv_2106_11552
