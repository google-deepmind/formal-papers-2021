# Functional Pearl: Witness Me -- Constructive Arguments Must Be Guided with Concrete Witness

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hiromi Ishii, *"Functional Pearl: Witness Me -- Constructive Arguments
Must Be Guided with Concrete Witness"* (`arXiv:2103.11751`, 2021), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Functional Pearl: Witness Me -- Constructive Arguments Must Be Guided with Concrete Witness*
- **Author(s)**: Hiromi Ishii
- **Copyright**: Copyright © 2021 Hiromi Ishii (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.11751 (`arXiv:2103.11751v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The source paper applies the Brouwer--Heyting--Kolmogorov (BHK) interpretation of intuitionistic
logic and Curry--Howard witnesses to dependently-typed programming in Haskell: guiding closed
type-family demotion with explicit evaluation-path witnesses (Section 2), emulating disjunctive
typeclass constraints via static witnesses and implicit configuration (`Given`/`give`, Section 3),
and combining witness manipulation, unified equality witnesses (`Equality`/`SEqual`), and
`Deferrable` constraints to build a dependently-typed plugin system with runtime type-checking
(Section 4).

This formalization faithfully implements every construction, typeclass, singleton family, and
REPL example from `main.tex` inside namespace
`Papers.arxiv_2103_11751`, and proves the underlying soundness, completeness, apartness,
left-bias, fallback, and static--dynamic coherence metatheorems constructively without
`unsafeCoerce` or non-standard axioms.

## Modules and Main Results

| Module | Source sections (`main.tex`) | Key definitions and theorems |
| :--- | :--- | :--- |
| `Singletons.lean` | §1, §1.1, §2, §3.1.2, §4.2 (`179–299, 624–641, 921–925`) | `BhkDisj`, `bhkDisjEquivSum`, `nonempty_bhkDisj_iff`, `SomeSing`, `HasSing`, `Known`, `withKnown`, `withPromoted`, `demote_promote`, `promote_demote`, `SBool`, `SNat`, `SMaybe`, `SEither`, `SList`, `fromJust`, `fromJust_map`, `some_fromJust`, `EqWitness`, `TestEquality`, `CompleteTestEquality`, `Given`, `give`, `Deferrable` |
| `TypeEquality.lean` | §2, §4.2 (`364–433, 1030–1103`) | `TyExpr`, `ApartFromApp`, `ApartFromDiag`, `StructEqRed`, `ReflEqRed`, `reflEqRed_var_self`, `not_structEqRed_var_self`, `structEqRed_app_con`, `not_reflEqRed_app_vars`, `ground_three_equalities_coincide`, `sEqRefl`, `exists_incomplete_testEquality_snat`, `Equality`, `fromFalseEq`, `SEqual`, `nestNonEqual` |
| `GcdDemotion.lean` | §2 (`264–463`) | `naiveGcd`, `naiveGcd_eq_gcd`, `gcdAux`, `witnessedGcd`, `witnessedGcd_eq_gcd`, `witnessedGcd_eq_naiveGcd`, `sGcdAux`, `sGCD`, `demote_sGCD`, `sGCD_dvd_left`, `sGCD_dvd_right`, `repl_gcd_12_9`, `repl_sGCD_12_30` |
| `ExtensibleRecords.lean` | §3, §4.2 (`468–729, 927–940, 988–1001, 1104–1113`) | `HasFactor`, `Record`, `Index`, `SIndex`, `walkIndex`, `Index.nonempty_iff_mem`, `Index.subsingleton_of_nodup`, `index_not_unique_dup`, `findIndex`, `findIndexAux`, `findIndex_isSome_iff`, `findIndex_is_leftmost`, `sFindIndex`, `Member`, `getRecField`, `HasFindIndex`, `give_overrides_default`, `instDeferrableMember`, `deferEither_member_isOk_iff`, `RecUnion`, `unionedIndex`, `IndexUnion`, `nonempty_indexUnion_iff`, `recUnion_default_left_bias`, `recUnion_default_right_fallback`, Section 3 REPL theorems |
| `PluginSystem.lean` | §4 (`734–1170`) | `Plugin`, `StoreKey`, `SPlugin`, `SStoreKey`, `instSEqualPlugin`, `instSEqualStoreKey`, `All`, `GreetEnv`, `makeGreet`, `PStoreType`, `POutput`, `StoreVal`, `StoreEntry`, `Store`, `Outputs`, `IsPlugin`, `RunsOn`, `Greetable`, `processStore`, `doubler_runnable_iff`, `greeter_always_runnable`, `greeter_fallback_pStore`, `greeter_fallback_name`, `greeter_fallback_default`, `SomeRec`, `DynamicPlugin`, `PluginsOn`, `toSomeDyns`, `processStoreDynamic`, `toSomeDyns_isOk_iff`, `processStoreDynamic_isOk_iff`, `processStoreDynamic_coherent_of_nodup`, Section 4 REPL theorems, `plugin_system_nonvacuous` |

## Formalization Notes

- **Lean 4 dependent types vs. Haskell DataKinds and `unsafeCoerce`**: Because Lean 4 is a
  full-spectrum dependently-typed language without a phase separation between promoted kinds and
  value types, `HasSing.Demoted k` coincides directly with `k`, and the paper's two justified
  uses of `unsafeCoerce` — `(%===)` from a complete `TestEquality` instance (`main.tex:424-430`)
  and `nestNonEqual` for nested `StoreKey` non-equality (`main.tex:1097-1102`) — are replaced by
  fully verified proofs (`sEqRefl` and `nestNonEqual` in `TypeEquality.lean`). In addition,
  `exists_incomplete_testEquality_snat` formally verifies the paper's proviso (`main.tex:429`)
  that completeness of `TestEquality` is necessary for the negative branch to be sound.
- **Closed type-family reduction of `(==)` vs. `(===)`**: To capture the GHC-specific behavior
  analyzed in Sections 2 and 4.2 (`main.tex:374-406, 1030-1039, 1100-1102`), `TypeEquality.lean`
  formalizes the closed type-family reduction relations `StructEqRed` and `ReflEqRed` over
  syntactic type expressions `TyExpr` with explicit apartness conditions (`ApartFromApp`,
  `ApartFromDiag`), proving that `x === x` reduces on opaque variables while `x == x` is stuck,
  that `c p == c q` reduces structurally while `c x === c y` is stuck, and that all three
  equalities coincide extensionally on ground expressions.
- **Minor printed listing typos in `main.tex` (`arXiv:2103.11751`)**:
  In Listing 3 (`main.tex:860`), the `Name`-fallback branch of `Greeter` writes
  `getRecField @'IntStore store` where the surrounding prose (`main.tex:870`), `GreetEnv`'s
  `String` field type (`main.tex:846`), and the REPL output (`main.tex:886`) all specify the
  `Name` key (`StoreVal .name = String`, whereas `StoreVal .intStore = ℤ`). Similarly, Listings
  2–3 (`main.tex:820, 854, 860`) elide the `storeEntry` newtype projection on `Store = Record
  StoreEntry`; `main.tex:602` writes `UnionedIdnex` for `UnionedIndex`; `main.tex:935` omits the
  continuation parameter `act` on the left-hand side of `deferEither`; and `main.tex:964, 971-973`
  abbreviate the `Member 'IntStore keys` / `Greetable keys` dictionary wrappers. The Lean
  formalization uses the intended well-typed definitions (`StoreKey.name` in `greeterNameAux`,
  explicit `.storeEntry` projection, and explicit `Greetable` witness construction), matching
  every prose specification and REPL trace in the paper.
- **Error string formatting**: In `doublerDynamicPlugin`, the dynamic error message is formatted
  as `"Doubler requires IntStore key"` (correcting the spelling `"requries"` in `main.tex:1164`).
- **Source structure**: `main.tex` embeds each section as an
  inlined `subfiles` fragment (each bounded by `\begin{document}...\end{document}`), so all five
  sections (`main.tex:179-1212`) were read and formalized in full.
