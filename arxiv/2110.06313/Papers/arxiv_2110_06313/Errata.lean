module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elod P. Csirmaz, Laszlo Csirmaz, "Algebra
   of Data Reconciliation", arXiv:2110.06313 (v3), https://arxiv.org/abs/2110.06313. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2110_06313.NodeTree
public import «Papers».arxiv_2110_06313.Defs
public import «Papers».arxiv_2110_06313.Rewriting
public import «Papers».arxiv_2110_06313.SimpleSeqBasics
public import «Papers».arxiv_2110_06313.OrderChains
public import «Papers».arxiv_2110_06313.SimpleSets
public import «Papers».arxiv_2110_06313.ReconcilerBasics
public import «Papers».arxiv_2110_06313.Reconciliation

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic

/-!
# Compiling Counterexamples to Source Discrepancies

This module constructs concrete, non-degenerate `NodeStructure` and `Filesystem` counterexamples
to compiled literal claims in *Algebra of Data Reconciliation* (`arXiv:2110.06313v3`,
`reconciliation-v2.tex`), all over the standing value types `D := Bool`, `F := Bool`, `E := Bool`
satisfying `[Nonempty D] [Nonempty E] [Nontrivial F]` (together with
`claim_add_one_counterexample` in `Papers.arxiv_2110_06313.StructuralTheorem`):

1. **Proposition `` (d) (`reconciliation-v2.tex`, lines 512–513 — compactness
   fails for infinite node structures)**: On the infinite-degree star tree `starTree` (`N := ℕ`,
   `parent 0 = none`, `parent (k + 1) = some 0`), `errata1Delta` semantically entails `rmdir 0`
   (`Models starTree errata1Delta errata1Target`), whereas no finite subset entails it.
2. **Proposition `` (f) (`reconciliation-v2.tex`, lines 515–516 — preconditioning
   fails when `Δ = ∅`)**: On `unitTree` (`N := Unit`), `Models unitTree ∅ 1` holds trivially,
   while `Models unitTree ((fun δ ↦ γ * δ) '' ∅) (γ * 1)` fails for `γ = ⟨(), .file, .empty false⟩`.
3. **Simple-set proposition (d), (e) (`reconciliation-v2.tex`, lines 1054–1069 — transient file
   commands in `N_*`)**: Under the literal partition `N = N_D ∪ N_E ∪ N_*` (`errataNodeStar`),
   `⟨(), .file, .file true⟩` falls into `N_*` yet is neither an up command nor a down command.
4. **Proposition `` (`reconciliation-v2.tex`, lines 667–672 —
   non-exclusivity of `στ ⊑ ω` and `στ ≡ 0`)**: On `unitTree`, `errata4Cmd1` followed by
   `errata4Cmd2` breaks every filesystem (`SemEquiv ... 0`), yet `SemExtends` holds vacuously.
5. **Theorem `` (b) and Theorem ``
   (`reconciliation-v2.tex`, lines 1614–1615 and 595–599 — identical transient commands under
   semantic reconcilers)**: On `unitTree`, `errata5Seq = [⟨(), .file, .file true⟩]` is a semantic
   reconciler for `errata5Seq` over itself that neither overrides `errata5Seq` nor breaks every
   filesystem, yet lies outside `reconcilerSet unitTree errata5Seq errata5Seq`.
6. **Simple-set proposition (c) (`reconciliation-v2.tex`, lines 1057–1058 — finiteness of
   subtree components over infinite `N`)**: On the infinite ray `rayTree` (`N := ℕ`,
   `parent (k + 1) = some k`), `raySimpleSet` is an infinite `IsSimpleSet` whose subtree
   component at `0` equals `Set.univ : Set ℕ`, which is infinite and hence not an `IsSubtree`.

## Main declarations

* `starParent`, `starTree`, `errata1Delta`, `errata1Target`,
  `errata1_models_compactness_counterexample`.
* `unitTree`, `errata2Prefix`, `errata2_models_precondition_empty_counterexample`.
* `errataNodeStar`, `errata3Cmd`, `errata3Set`, `errata3_simpleSet_transient_file_counterexample`.
* `errata4Cmd1`, `errata4Cmd2`, `errata4Omega`, `errata4_command_pairs_1_counterexample`.
* `errata5Cmd`, `errata5Seq`, `errata5_reconciler_identical_transient_counterexample`.
* `rayParent`, `rayTree`, `rayCmd`, `raySimpleSet`,
  `errata6_simpleSet_infinite_subtree_counterexample`.

## Source correspondence

* Proposition `` (d) (`reconciliation-v2.tex`, lines 512–513):
  `errata1_models_compactness_counterexample`.
* Proposition `` (f) (`reconciliation-v2.tex`, lines 515–516):
  `errata2_models_precondition_empty_counterexample`.
* Simple-set structural proposition (d), (e) (`reconciliation-v2.tex`, lines 1054–1069):
  `errata3_simpleSet_transient_file_counterexample`.
* Proposition `` (`reconciliation-v2.tex`, lines 667–672):
  `errata4_command_pairs_1_counterexample`.
* Theorem `` (b) (`reconciliation-v2.tex`, lines 1614–1615) and Theorem
  `` (`reconciliation-v2.tex`, lines 595–599):
  `errata5_reconciler_identical_transient_counterexample`.
* Simple-set structural proposition (c) (`reconciliation-v2.tex`, lines 1057–1058):
  `errata6_simpleSet_infinite_subtree_counterexample`.
-/

namespace Papers.arxiv_2110_06313

public section

section Erratum1Compactness

/-- Parent function on `ℕ` defining an infinite-degree star tree rooted at `0`: `0` has no parent,
and every successor `k + 1` has immediate parent `0`. -/
def starParent : ℕ → Option ℕ
  | 0 => none
  | _ + 1 => some 0

@[simp]
theorem starParent_zero : starParent 0 = none := by
  unfold starParent; rfl

@[simp]
theorem starParent_succ (k : ℕ) : starParent (k + 1) = some 0 := by
  unfold starParent; rfl

private theorem starParent_wf : WellFounded (fun p c : ℕ ↦ starParent c = some p) := by
  refine ⟨fun c ↦ ?_⟩
  cases c with
  | zero =>
    exact Acc.intro 0 fun p hp ↦ by simp at hp
  | succ k =>
    refine Acc.intro (k + 1) fun p hp ↦ ?_
    simp only [starParent_succ, Option.some.injEq] at hp
    subst hp
    exact Acc.intro 0 fun q hq ↦ by simp at hq

/-- The infinite-degree star `NodeStructure` on `ℕ` with root `0` and leaves `k + 1`. -/
def starTree : NodeStructure ℕ where
  parent := starParent
  wf := starParent_wf

@[simp]
theorem starTree_parent (n : ℕ) : starTree.parent n = starParent n := by
  unfold starTree; rfl

/-- Single-node check command requiring the root `0` to be a directory. -/
def errata1RootCmd : Command ℕ Bool Bool Bool :=
  ⟨0, .dir, .dir false⟩

/-- Word checking that root `0` is a directory. -/
def errata1RootWord : CommandWord ℕ Bool Bool Bool :=
  ↑(FreeMonoid.of errata1RootCmd)

/-- Single-node check command requiring child `k + 1` to be empty. -/
def errata1ChildCmd (k : ℕ) : Command ℕ Bool Bool Bool :=
  ⟨k + 1, .empty, .empty false⟩

/-- Word checking that child `k + 1` is empty. -/
def errata1ChildWord (k : ℕ) : CommandWord ℕ Bool Bool Bool :=
  ↑(FreeMonoid.of (errata1ChildCmd k))

/-- Infinite premise set requiring root `0` to be a directory and every child `k + 1` to be
empty. -/
def errata1Delta : Set (CommandWord ℕ Bool Bool Bool) :=
  insert errata1RootWord (Set.range errata1ChildWord)

theorem errata1Delta_def :
    errata1Delta = insert errata1RootWord (Set.range errata1ChildWord) := by
  unfold errata1Delta; rfl

/-- Target command deleting the root directory `0`. -/
def errata1TargetCmd : Command ℕ Bool Bool Bool :=
  ⟨0, .dir, .empty false⟩

/-- Target command word `rmdir 0`. -/
def errata1Target : CommandWord ℕ Bool Bool Bool :=
  ↑(FreeMonoid.of errata1TargetCmd)

private theorem errata1RootWord_ne_none_iff (Φ : Filesystem starTree Bool Bool Bool) :
    evalWord starTree errata1RootWord Φ ≠ none ↔ (Φ 0).tp = .dir := by
  rw [errata1RootWord, evalWord_coe, evalSeq_of, Command.apply_ne_none_iff]
  constructor
  · exact fun h ↦ h.1
  · intro h0
    refine ⟨h0, ?_⟩
    let _ := Classical.decEq ℕ
    exact starTree.isTree_update_of_tp_eq (by simp [errata1RootCmd, h0])

private theorem errata1ChildWord_ne_none_iff (k : ℕ) (Φ : Filesystem starTree Bool Bool Bool) :
    evalWord starTree (errata1ChildWord k) Φ ≠ none ↔ (Φ (k + 1)).tp = .empty := by
  rw [errata1ChildWord, evalWord_coe, evalSeq_of, Command.apply_ne_none_iff]
  constructor
  · exact fun h ↦ h.1
  · intro hk
    refine ⟨hk, ?_⟩
    let _ := Classical.decEq ℕ
    exact starTree.isTree_update_of_tp_eq (by simp [errata1ChildCmd, hk])

/-- Any filesystem on `starTree` satisfying every premise in `errata1Delta` has a directory at `0`
and empty values at every `k + 1`, so `rmdir 0` succeeds. -/
theorem errata1_models_inf :
    Models starTree errata1Delta errata1Target := by
  rw [models_def]
  intro Φ hΦ
  have h0 : (Φ 0).tp = .dir :=
    (errata1RootWord_ne_none_iff Φ).mp (hΦ errata1RootWord (Set.mem_insert _ _))
  have hchild : ∀ k : ℕ, (Φ (k + 1)).tp = .empty := fun k ↦
    (errata1ChildWord_ne_none_iff k Φ).mp
      (hΦ (errata1ChildWord k) (Set.mem_insert_of_mem _ ⟨k, rfl⟩))
  rw [errata1Target, evalWord_coe, evalSeq_of, Command.apply_ne_none_iff]
  refine ⟨h0, ?_⟩
  let _ := Classical.decEq ℕ
  refine (starTree.isTree_update_iff Φ 0 errata1TargetCmd.outVal).mpr
    ⟨fun h _ _ ↦ by simp [errata1TargetCmd] at h, fun _ c hc ↦ ?_⟩
  cases c with
  | zero => simp [starTree_parent] at hc
  | succ k => exact hchild k

private noncomputable def errata1ChildIdx (δ : CommandWord ℕ Bool Bool Bool) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, δ = errata1ChildWord k then Classical.choose h + 1 else 0

private def errata1WitnessFun (K : ℕ) (n : ℕ) : FsValue Bool Bool Bool :=
  if n = 0 then .dir false else if n = K + 1 then .file true else .empty false

private theorem errata1WitnessFun_isTree (K : ℕ) :
    starTree.IsTree (errata1WitnessFun K) := by
  refine NodeStructure.IsTree.of_finite_support ?_ ({0, K + 1} : Finset ℕ) ?_
  · intro m p hmp _
    cases m with
    | zero => simp [starTree_parent] at hmp
    | succ k =>
      simp only [starTree_parent, starParent_succ, Option.some.injEq] at hmp
      subst hmp
      simp [errata1WitnessFun]
  · intro x hx
    by_cases h0 : x = 0
    · simp [h0]
    · by_cases hK : x = K + 1
      · simp [hK]
      · simp [errata1WitnessFun, h0, hK] at hx

private def errata1WitnessFs (K : ℕ) : Filesystem starTree Bool Bool Bool where
  toFun := errata1WitnessFun K
  isTree := errata1WitnessFun_isTree K

/-- No finite subset of `errata1Delta` semantically entails `errata1Target`. -/
theorem errata1_not_models_finite :
    ¬ ∃ Δ' ⊆ errata1Delta, Δ'.Finite ∧ Models starTree Δ' errata1Target := by
  rintro ⟨Δ', hsub, hfin, hmod⟩
  rw [models_def] at hmod
  let K : ℕ := hfin.toFinset.sup errata1ChildIdx
  let Φ : Filesystem starTree Bool Bool Bool := errata1WitnessFs K
  have hΦ : ∀ δ ∈ Δ', evalWord starTree δ Φ ≠ none := by
    intro δ hδ
    rcases hsub hδ with rfl | ⟨k, rfl⟩
    · rw [errata1RootWord_ne_none_iff]
      simp [Φ, errata1WitnessFs, errata1WitnessFun]
    · rw [errata1ChildWord_ne_none_iff]
      have hle : errata1ChildIdx (errata1ChildWord k) ≤ K :=
        Finset.le_sup (f := errata1ChildIdx) (hfin.mem_toFinset.mpr hδ)
      have hex : ∃ j : ℕ, errata1ChildWord k = errata1ChildWord j := ⟨k, rfl⟩
      have hidx : errata1ChildIdx (errata1ChildWord k) = Classical.choose hex + 1 := by
        simp [errata1ChildIdx, hex]
      have hchoose : errata1ChildWord k = errata1ChildWord (Classical.choose hex) :=
        Classical.choose_spec hex
      have hcmd_eq : errata1ChildCmd k = errata1ChildCmd (Classical.choose hex) := by
        have h1 : (FreeMonoid.of (errata1ChildCmd k) : CommandSeq ℕ Bool Bool Bool) =
            FreeMonoid.of (errata1ChildCmd (Classical.choose hex)) :=
          WithZero.coe_inj.mp hchoose
        exact FreeMonoid.of_injective h1
      have hkeq : k = Classical.choose hex :=
        Nat.succ.inj (congrArg Command.node hcmd_eq)
      have hne : k ≠ K := by omega
      simp [Φ, errata1WitnessFs, errata1WitnessFun, hne]
  have hw := hmod Φ hΦ
  rw [errata1Target, evalWord_coe, evalSeq_of, Command.apply_ne_none_iff] at hw
  let _ := Classical.decEq ℕ
  have hp : starTree.parent (K + 1) = some 0 := rfl
  have hm : (Function.update Φ 0 errata1TargetCmd.outVal (K + 1)).tp ≠ .empty := by
    rw [Function.update_of_ne (Nat.succ_ne_zero K)]
    simp [Φ, errata1WitnessFs, errata1WitnessFun]
  have hdir := NodeStructure.IsTree.parent_tp_eq_dir hw.2 hp hm
  simp [errata1TargetCmd] at hdir

/-- Combined counterexample refuting Proposition `` (d) (`reconciliation-v2.tex`,
lines 512–513) for infinite node structures. -/
theorem errata1_models_compactness_counterexample :
    Models starTree errata1Delta errata1Target ∧
      ¬ ∃ Δ' ⊆ errata1Delta, Δ'.Finite ∧ Models starTree Δ' errata1Target :=
  ⟨errata1_models_inf, errata1_not_models_finite⟩

end Erratum1Compactness

section Erratum2EmptyPrecondition

/-- Single-node tree on `Unit` with `parent () = none`. -/
def unitTree : NodeStructure Unit where
  parent _ := none
  wf := ⟨fun u ↦ Acc.intro u fun _ h ↦ by simp at h⟩

@[simp]
theorem unitTree_parent (u : Unit) : unitTree.parent u = none := by
  unfold unitTree; rfl

/-- Single-command prefix deleting a file at `()`, which fails on the all-empty filesystem. -/
def errata2Prefix : CommandWord Unit Bool Bool Bool :=
  ↑(FreeMonoid.of ({ node := (), inType := .file, outVal := .empty false } :
    Command Unit Bool Bool Bool))

theorem errata2Prefix_def :
    errata2Prefix =
      ↑(FreeMonoid.of ({ node := (), inType := .file, outVal := .empty false } :
        Command Unit Bool Bool Bool)) := by
  unfold errata2Prefix; rfl

/-- Counterexample refuting Proposition `` (f) (`reconciliation-v2.tex`,
lines 515–516) when `Δ = ∅`: `∅ ⊨ 1`, whereas `{γ * δ | δ ∈ ∅} ⊭ γ * 1`. -/
theorem errata2_models_precondition_empty_counterexample :
    Models unitTree (∅ : Set (CommandWord Unit Bool Bool Bool)) 1 ∧
      ¬ Models unitTree
        ((fun δ ↦ errata2Prefix * δ) '' (∅ : Set (CommandWord Unit Bool Bool Bool)))
        (errata2Prefix * 1) := by
  refine ⟨?_, ?_⟩
  · rw [models_def]
    intro Φ _
    simp
  · rw [models_def]
    intro hmod
    have h := hmod (Filesystem.allEmpty unitTree false) (by simp)
    rw [mul_one, errata2Prefix, evalWord_coe, evalSeq_of, Command.apply_ne_none_iff] at h
    simp at h

end Erratum2EmptyPrecondition

section Erratum3SimpleSetTransientFile

variable {N : Type*} {D : Type*} {F : Type*} {E : Type*}

/-- Literal complement node set `N_*` (`reconciliation-v2.tex`, lines 1050–1051) under the
source's three-way partition `N_D ∪ N_E ∪ N_*`. -/
def errataNodeStar (S : Set (Command N D F E)) : Set N :=
  { n | ∃ σ ∈ S, σ.node = n ∧ n ∉ simpleSetNodeD S ∧ n ∉ simpleSetNodeE S }

/-- Transient file command `⟨(), .file, .file true⟩` on `Unit`. -/
def errata3Cmd : Command Unit Bool Bool Bool :=
  ⟨(), .file, .file true⟩

/-- Singleton simple set containing only the transient file command `errata3Cmd`. -/
def errata3Set : Set (Command Unit Bool Bool Bool) :=
  {errata3Cmd}

/-- Counterexample refuting the literal classification in the simple-set proposition (d), (e)
(`reconciliation-v2.tex`, lines 1054–1069) on canonical `IsSimpleSet`, `simpleSetNodeD`,
`simpleSetNodeE`, `IsSubtree`, and `IsSetLeader`: `errata3Set` is a simple set whose unique node
`()` lies in `errataNodeStar`, yet `errata3Cmd` is transient (`IsTransient`) and neither an up
command nor a down command. -/
theorem errata3_simpleSet_transient_file_counterexample :
    IsSimpleSet unitTree errata3Set ∧
      () ∈ errataNodeStar errata3Set ∧
      () ∉ simpleSetNodeD errata3Set ∧
      () ∉ simpleSetNodeE errata3Set ∧
      IsSubtree unitTree (errataNodeStar errata3Set) () ∧
      IsSetLeader unitTree errata3Set errata3Cmd ∧
      errata3Cmd.IsTransient ∧
      ¬ errata3Cmd.IsUp ∧
      ¬ errata3Cmd.IsDown := by
  have hnotD : () ∉ simpleSetNodeD errata3Set := by
    rw [mem_simpleSetNodeD_iff]
    rintro ⟨σ, hσ, _, hdir, _⟩
    rw [errata3Set, Set.mem_singleton_iff] at hσ
    subst hσ
    cases hdir
  have hnotE : () ∉ simpleSetNodeE errata3Set := by
    rw [mem_simpleSetNodeE_iff]
    rintro ⟨σ, hσ, _, hemp, _⟩
    rw [errata3Set, Set.mem_singleton_iff] at hσ
    subst hσ
    cases hemp
  have hstar : () ∈ errataNodeStar errata3Set := ⟨errata3Cmd, rfl, rfl, hnotD, hnotE⟩
  refine ⟨?_, hstar, hnotD, hnotE, ?_, ?_, ?_, ?_, ?_⟩
  · refine isSimpleSet_iff.mpr ⟨fun σ τ hσ hτ _ ↦ ?_, fun σ τ hσ hτ hne ↦ ?_⟩
    · rw [errata3Set, Set.mem_singleton_iff] at hσ hτ
      exact hσ.trans hτ.symm
    · rw [errata3Set, Set.mem_singleton_iff] at hσ hτ
      exact absurd (hσ.trans hτ.symm) hne
  · refine isSubtree_iff.mpr ⟨hstar, ?_, fun _ _ ↦ unitTree.le_refl (), fun _ _ _ _ _ ↦ hstar⟩
    exact (Set.finite_singleton ()).subset fun x _ ↦ Set.mem_singleton x
  · refine isSetLeader_iff.mpr ⟨rfl, fun τ hτ hrel ↦ ?_⟩
    rw [errata3Set, Set.mem_singleton_iff] at hτ
    subst hτ
    exact OrderRel.irrefl errata3Cmd hrel
  · rw [Command.isTransient_iff]
    simp [errata3Cmd]
  · simp [Command.isUp_iff, errata3Cmd]
  · simp [Command.isDown_iff, errata3Cmd]

end Erratum3SimpleSetTransientFile

section Erratum4CommandPairs1

/-- First command `⟨(), .dir, .file true⟩` on `Unit` with `outType = .file`. -/
def errata4Cmd1 : Command Unit Bool Bool Bool :=
  ⟨(), .dir, .file true⟩

theorem errata4Cmd1_def :
    errata4Cmd1 = (⟨(), .dir, .file true⟩ : Command Unit Bool Bool Bool) := by
  rfl

/-- Second command `⟨(), .empty, .empty false⟩` on `Unit` with `inType = .empty`. -/
def errata4Cmd2 : Command Unit Bool Bool Bool :=
  ⟨(), .empty, .empty false⟩

theorem errata4Cmd2_def :
    errata4Cmd2 = (⟨(), .empty, .empty false⟩ : Command Unit Bool Bool Bool) := by
  rfl

/-- Single-node command `⟨(), .dir, .empty false⟩` on `Unit` witnessing vacuous semantic
extension alongside `στ ≡ 0`. -/
def errata4Omega : Command Unit Bool Bool Bool :=
  ⟨(), .dir, .empty false⟩

theorem errata4Omega_def :
    errata4Omega = (⟨(), .dir, .empty false⟩ : Command Unit Bool Bool Bool) := by
  rfl

private theorem evalWord_errata4_eq_none (Φ : Filesystem unitTree Bool Bool Bool) :
    evalWord unitTree
      (↑(FreeMonoid.of errata4Cmd1 * FreeMonoid.of errata4Cmd2) :
        CommandWord Unit Bool Bool Bool)
      Φ = none := by
  rw [evalWord_coe, evalSeq_of_mul]
  cases h1 : errata4Cmd1.apply unitTree Φ with
  | none => rfl
  | some ψ =>
    simp only [Option.bind_some, evalSeq_of]
    rw [Command.apply_eq_none_iff]
    rintro ⟨hψ, -⟩
    have hval := Command.apply_val_self h1
    rw [errata4Cmd1_def] at hval
    rw [errata4Cmd2_def] at hψ
    dsimp at hval hψ
    rw [hval] at hψ
    cases hψ

/-- Counterexample refuting the mutual-exclusivity wording of Proposition
`` (`reconciliation-v2.tex`, lines 667–672): `errata4Cmd1` followed by
`errata4Cmd2` is semantically equivalent to `0` (`ε`), yet simultaneously satisfies `SemExtends`
with respect to `errata4Omega` on the same node `()`. -/
theorem errata4_command_pairs_1_counterexample :
    SemExtends unitTree
        (↑(FreeMonoid.of errata4Cmd1 * FreeMonoid.of errata4Cmd2) :
          CommandWord Unit Bool Bool Bool)
        (↑(FreeMonoid.of errata4Omega) : CommandWord Unit Bool Bool Bool) ∧
      SemEquiv unitTree
        (↑(FreeMonoid.of errata4Cmd1 * FreeMonoid.of errata4Cmd2) :
          CommandWord Unit Bool Bool Bool)
        0 ∧
      errata4Cmd1.node = errata4Cmd2.node ∧
      errata4Omega.node = errata4Cmd1.node := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · rw [semExtends_def]
    intro Φ hne
    exact absurd (evalWord_errata4_eq_none Φ) hne
  · rw [semEquiv_def]
    intro Φ
    rw [evalWord_errata4_eq_none Φ, evalWord_zero]

end Erratum4CommandPairs1

section Erratum5IdenticalTransientReconciler

/-- Transient file command `⟨(), .file, .file true⟩` on `unitTree`. -/
def errata5Cmd : Command Unit Bool Bool Bool :=
  ⟨(), .file, .file true⟩

/-- Single-command sequence `[errata5Cmd]` on `unitTree`. -/
def errata5Seq : CommandSeq Unit Bool Bool Bool :=
  FreeMonoid.of errata5Cmd

private def errata5WitnessFs : Filesystem unitTree Bool Bool Bool where
  toFun _ := .file false
  isTree := NodeStructure.IsTree.of_finite fun _ _ hp _ ↦ by simp at hp

private theorem errata5_evalSeq_eq (Φ : Filesystem unitTree Bool Bool Bool)
    (h : (Φ ()).tp = .file) :
    ∃ ψ : Filesystem unitTree Bool Bool Bool,
      evalSeq unitTree errata5Seq Φ = some ψ ∧ ψ () = errata5Cmd.outVal ∧
      evalSeq unitTree (errata5Seq * errata5Seq) Φ = some ψ := by
  let _ := Classical.decEq Unit
  have ht : unitTree.IsTree (Function.update Φ () errata5Cmd.outVal) :=
    NodeStructure.IsTree.of_finite fun _ _ hp _ ↦ by simp at hp
  let ψ := Φ.update () errata5Cmd.outVal ht
  have h1 : errata5Cmd.apply unitTree Φ = some ψ := Command.apply_eq_some_iff.mpr
    ⟨h, ht, by simp [ψ], fun m hm ↦ absurd (Subsingleton.elim m ()) hm⟩
  have hψtp : (ψ ()).tp = .file := by simp [ψ, errata5Cmd]
  have h2 : errata5Cmd.apply unitTree ψ = some ψ :=
    Command.apply_eq_some_iff.mpr
      ⟨hψtp, NodeStructure.IsTree.of_finite fun _ _ hp _ ↦ by simp at hp,
        by simp [ψ], fun m hm ↦ absurd (Subsingleton.elim m ()) hm⟩
  refine ⟨ψ, ?_, by simp [ψ], ?_⟩
  · rw [errata5Seq, evalSeq_of, h1]
  · rw [evalSeq_mul, errata5Seq, evalSeq_of, h1, Option.bind_some, evalSeq_of, h2]

private theorem errata5_evalSeq_ne_none (Φ : Filesystem unitTree Bool Bool Bool)
    (h : evalSeq unitTree errata5Seq Φ ≠ none) : (Φ ()).tp = .file := by
  rw [errata5Seq, evalSeq_of, Command.apply_ne_none_iff] at h
  exact h.1

/-- Counterexample refuting the literal statements of Theorem `` (b)
(`reconciliation-v2.tex`, lines 1614–1615) and Theorem ``
(`reconciliation-v2.tex`, lines 595–599) under semantic non-override: `errata5Seq` is a semantic
reconciler (`IsReconciler`) for `errata5Seq` over itself, yet its command `errata5Cmd` lies in
`capTp errata5Seq errata5Seq` and outside `reconcilerSet unitTree errata5Seq errata5Seq`, while
`errata5Seq * errata5Seq` neither overrides `errata5Seq` nor breaks every filesystem. -/
theorem errata5_reconciler_identical_transient_counterexample :
    Simple errata5Seq ∧
      Refluent unitTree (↑errata5Seq : CommandWord Unit Bool Bool Bool) ↑errata5Seq ∧
      IsReconciler unitTree errata5Seq errata5Seq errata5Seq ∧
      errata5Cmd ∈ errata5Seq.toList ∧
      errata5Cmd ∉ reconcilerSet unitTree errata5Seq errata5Seq ∧
      ¬ (∃ Φ ψ₁ ψ' : Filesystem unitTree Bool Bool Bool,
          evalSeq unitTree errata5Seq Φ = some ψ₁ ∧
          evalSeq unitTree (errata5Seq * errata5Seq) Φ = some ψ' ∧
          ∃ σ ∈ errata5Seq.toList, ψ' σ.node ≠ ψ₁ σ.node) ∧
      ¬ SemEquiv unitTree (↑(errata5Seq * errata5Seq) : CommandWord Unit Bool Bool Bool) 0 := by
  have hsim : Simple errata5Seq := by simp [simple_iff, errata5Seq]
  obtain ⟨ψ₀, hψ₀1, _, hψ₀2⟩ := errata5_evalSeq_eq errata5WitnessFs rfl
  have href : Refluent unitTree (↑errata5Seq : CommandWord Unit Bool Bool Bool) ↑errata5Seq :=
    (refluent_iff _ _ _).mpr ⟨errata5WitnessFs, by simp [evalWord_coe, hψ₀1],
      by simp [evalWord_coe, hψ₀1]⟩
  have hrec : IsReconciler unitTree errata5Seq errata5Seq errata5Seq := by
    refine isReconciler_iff.mpr ⟨fun _ h ↦ h, (models_def _ _ _).mpr fun Φ hΦ ↦ ?_,
      fun Φ ψ₁ ψ' h1 _ h2 σ _ ↦ ?_⟩
    · have hα : evalSeq unitTree errata5Seq Φ ≠ none := by
        simpa [evalWord_coe] using hΦ ↑errata5Seq (by simp)
      obtain ⟨_, _, _, he⟩ := errata5_evalSeq_eq Φ (errata5_evalSeq_ne_none Φ hα)
      rw [evalWord_coe, he]
      simp
    · obtain ⟨ψ, hψ1, _, hψ2⟩ := errata5_evalSeq_eq Φ (errata5_evalSeq_ne_none Φ (by simp [h1]))
      have e1 : ψ₁ = ψ := Option.some.inj (h1.symm.trans hψ1)
      have e2 : ψ' = ψ := Option.some.inj (h2.symm.trans hψ2)
      rw [e1, e2]
  have hnot_rec : errata5Cmd ∉ reconcilerSet unitTree errata5Seq errata5Seq := fun h ↦
    (mem_minusTp_iff.mp (mem_reconcilerSet_iff.mp h).1).2
      (mem_capTp_iff.mpr ⟨by simp [errata5Seq], errata5Cmd, by simp [errata5Seq], rfl⟩)
  refine ⟨hsim, href, hrec, by simp [errata5Seq], hnot_rec, ?_, ?_⟩
  · rintro ⟨Φ, ψ₁, ψ', h1, h2, σ, _, hne⟩
    obtain ⟨ψ, hψ1, _, hψ2⟩ := errata5_evalSeq_eq Φ (errata5_evalSeq_ne_none Φ (by simp [h1]))
    have e1 : ψ₁ = ψ := Option.some.inj (h1.symm.trans hψ1)
    have e2 : ψ' = ψ := Option.some.inj (h2.symm.trans hψ2)
    exact hne (by rw [e1, e2])
  · intro hsem
    have h0 := (semEquiv_def _ _ _).mp hsem errata5WitnessFs
    rw [evalWord_coe, hψ₀2, evalWord_zero] at h0
    cases h0

end Erratum5IdenticalTransientReconciler

section Erratum6InfiniteSimpleSetSubtree

/-- Parent function on `ℕ` defining an infinite downward ray `0 → 1 → 2 → ⋯`. -/
def rayParent : ℕ → Option ℕ
  | 0 => none
  | k + 1 => some k

private theorem rayParent_wf : WellFounded (fun p c : ℕ ↦ rayParent c = some p) :=
  Subrelation.wf (r := (· < ·)) (fun {p c} h ↦ by
    cases c with
    | zero => simp [rayParent] at h
    | succ k =>
      simp only [rayParent, Option.some.injEq] at h
      omega) Nat.lt_wfRel.wf

/-- Infinite downward-ray `NodeStructure` on `ℕ` (`parent 0 = none`, `parent (k + 1) = some k`). -/
def rayTree : NodeStructure ℕ where
  parent := rayParent
  wf := rayParent_wf

/-- Up command at node `k` converting empty to directory. -/
def rayCmd (k : ℕ) : Command ℕ Bool Bool Bool :=
  ⟨k, .empty, .dir false⟩

/-- Infinite simple set of up commands along `rayTree`. -/
def raySimpleSet : Set (Command ℕ Bool Bool Bool) :=
  Set.range rayCmd

private theorem rayTree_le_zero (k : ℕ) : rayTree.le 0 k := by
  induction k with
  | zero => exact rayTree.le_refl 0
  | succ k ih => exact rayTree.le_trans ih (rayTree.le_of_parent rfl)

private theorem rayCmd_orderChain (d : ℕ) :
    ∀ i : ℕ, ∃ l : List (Command ℕ Bool Bool Bool),
      (∀ ω ∈ l, ω ∈ raySimpleSet) ∧ OrderChain rayTree l ∧
        l.head? = some (rayCmd i) ∧ l.getLast? = some (rayCmd (i + d)) := by
  induction d with
  | zero =>
    intro i
    refine ⟨[rayCmd i], fun ω hω ↦ ?_, OrderChain.singleton rayTree _, rfl, rfl⟩
    rw [List.mem_singleton] at hω
    exact hω ▸ ⟨i, rfl⟩
  | succ d ih =>
    intro i
    obtain ⟨l, hlS, hlc, hlh, hll⟩ := ih (i + 1)
    cases l with
    | nil => simp at hlh
    | cons a r =>
      simp only [List.head?_cons, Option.some.injEq] at hlh
      subst hlh
      have hord : OrderRel rayTree (rayCmd i) (rayCmd (i + 1)) := by
        rw [orderRel_iff]
        right
        exact ⟨rfl, .inl rfl, by simp [Command.outType_def, rayCmd], rfl,
          .inr (by simp [Command.outType_def, rayCmd])⟩
      refine ⟨rayCmd i :: rayCmd (i + 1) :: r, fun ω hω ↦ ?_, hlc.cons_cons hord, rfl, ?_⟩
      · rcases List.mem_cons.mp hω with rfl | hω'
        · exact ⟨i, rfl⟩
        · exact hlS ω hω'
      · rw [List.getLast?_cons_cons]
        simpa [Nat.add_assoc, Nat.add_comm 1 d] using hll

/-- Counterexample demonstrating why `S.Finite` is required in Simple-Set Proposition (c)
(`reconciliation-v2.tex`, lines 1057–1058) when `N` is infinite: `raySimpleSet` is an `IsSimpleSet`
whose root `0` lies in `simpleSetSubtreeRoots`, yet `simpleSetSubtreeComp rayTree raySimpleSet 0`
equals `Set.univ : Set ℕ` and therefore violates the finiteness condition of `IsSubtree`. -/
theorem errata6_simpleSet_infinite_subtree_counterexample :
    IsSimpleSet rayTree raySimpleSet ∧
      0 ∈ simpleSetSubtreeRoots rayTree raySimpleSet ∧
      simpleSetSubtreeComp rayTree raySimpleSet 0 = Set.univ ∧
      ¬ IsSubtree rayTree (simpleSetSubtreeComp rayTree raySimpleSet 0) 0 := by
  have hsim : IsSimpleSet rayTree raySimpleSet := by
    refine isSimpleSet_iff.mpr ⟨?_, ?_⟩
    · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ hnode
      have hij : i = j := hnode
      rw [hij]
    · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ hne
      have hij : i ≠ j := fun h ↦ hne (congrArg rayCmd h)
      right
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · obtain ⟨l, hlS, hlc, hlh, hll⟩ := rayCmd_orderChain (j - i) i
        rw [Nat.add_sub_cancel' hlt.le] at hll
        exact ⟨l, hlS, hlc, .inl ⟨hlh, hll⟩⟩
      · obtain ⟨l, hlS, hlc, hlh, hll⟩ := rayCmd_orderChain (i - j) j
        rw [Nat.add_sub_cancel' hlt.le] at hll
        exact ⟨l, hlS, hlc, .inr ⟨hlh, hll⟩⟩
  have h0_star : 0 ∈ simpleSetNodeStar raySimpleSet :=
    mem_simpleSetNodeStar_iff.mpr ⟨rayCmd 0, ⟨0, rfl⟩, rfl, by simp [rayCmd]⟩
  have h0_root : 0 ∈ simpleSetSubtreeRoots rayTree raySimpleSet := by
    refine mem_simpleSetSubtreeRoots_iff.mpr ⟨h0_star, fun u _ hlt ↦ ?_⟩
    have hu : u = 0 :=
      (rayTree.isRoot_iff_minimal 0).mp ((rayTree.isRoot_iff (n := 0)).mpr rfl) u
        (rayTree.le_of_lt hlt)
    exact rayTree.lt_irrefl 0 (hu ▸ hlt)
  have huniv : simpleSetSubtreeComp rayTree raySimpleSet 0 = Set.univ := by
    ext k
    rw [mem_simpleSetSubtreeComp_iff, mem_simpleSetNodeStar_iff]
    simp only [Set.mem_univ, iff_true]
    exact ⟨⟨rayCmd k, ⟨k, rfl⟩, rfl, by simp [rayCmd]⟩, rayTree_le_zero k⟩
  have hnot_sub : ¬ IsSubtree rayTree (simpleSetSubtreeComp rayTree raySimpleSet 0) 0 := by
    intro hsub
    have hfin : (simpleSetSubtreeComp rayTree raySimpleSet 0).Finite := (isSubtree_iff.mp hsub).2.1
    rw [huniv] at hfin
    exact Set.infinite_univ hfin
  exact ⟨hsim, h0_root, huniv, hnot_sub⟩

end Erratum6InfiniteSimpleSetSubtree

end

end Papers.arxiv_2110_06313
