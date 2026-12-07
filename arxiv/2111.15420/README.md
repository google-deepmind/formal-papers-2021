# Undecidability in Finite Transducers, Defense Systems and Finite Substitutions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vesa Halava, *Undecidability in Finite Transducers, Defense Systems and
Finite Substitutions* (`arXiv:2111.15420`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

All five numbered results in the source paper (`main.tex`) are formalized end-to-end
from the undecidability of the binary Post Correspondence Problem in `CslibFrontier`
(`Cslib.PostCorrespondence.not_computablePred_solvable_bool`). For Theorem 4.1, the literal
definition of substitution equivalence on `L` in `main.tex:787-790` as set-image equality
`φ(L) = ξ(L)` is proved decidable on `L = b{0, 1}^*c` and separated from defense-system
reliability by a concrete counterexample, while Theorem 4.1 is proved under the intended pointwise
equivalence `∀ w ∈ L, φ(w) = ξ(w)` established by the paper's proof (`main.tex:854-1067`); see
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Undecidability in Finite Transducers, Defense Systems and Finite Substitutions*
- **Author(s)**: Vesa Halava
- **Copyright**: Copyright © 2021 Vesa Halava (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.15420 (`arXiv:2111.15420v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

All declarations live in `namespace Papers.arxiv_2111_15420` and are re-exported by
`Papers/arxiv_2111_15420.lean`.

| Module | Paper Section | Summary |
| :--- | :--- | :--- |
| `FiniteTransducer.lean` | §2 (`main.tex:127-192`) | `FiniteTransducer α β` (instantiating `Cslib.Automata.Transducer`), `IsRationalRelation`, closure under union, concatenation, Kleene star/plus, and input morphisms, plus `Primrec` instances. |
| `RationalRelationUndecidable.lean` | §2 (`main.tex:214-403`) | Lisovik's PCP reduction to rational relations in `Σ^* × c^*`, binary morphism coding to `{0, 1}^* × c^*`, **Theorem 2.1**, and **Corollary 2.2**. |
| `ZTransducer.lean` | §2 (`main.tex:410-463`) | `ZOutput` (`c`, `cc`), `ZTransducer`, well-formedness, completeness, determinism, `toFiniteTransducer`, `complete` completion, `ofStepFun`, `DetZTransducer`, and `CompleteZTransducer`. |
| `BlockAutomaton.lean` | §2 (`main.tex:465-498`) | Prefix-free binary block coding `deltaCode` (`χ`), `BlockAutomaton` carrier, union operations, and compilation into well-formed `ZTransducer`s. |
| `BlockAutomatonPCP.lean` | §2 (`main.tex:465-498`) | Explicit `BlockAutomaton` realizations of Lisovik's relations `L₃`, `L₄`, `L₅`, and `L_u` (`baOfWords`) with exact relation correctness and `Primrec` proof. |
| `ZTransducerUndecidable.lean` | §2 (`main.tex:459-498`) | Deterministic `Z`-transducer `detZOfPCP` for `χ(L₀)`, complete nondeterministic `Z`-transducer `nondetZOfPCP` for `χ(L_u ∪ L_v)`, and **Corollary 2.3**. |
| `DefenseSystem.lean` | §3 (`main.tex:500-607`) | `Shift` (`-1, 0, +1`), `RealDefenseSystem` (real-valued distributions and `Path` characterization of critical words), rational `DefenseSystem` with `Primcodable`, and concrete witnesses `trivialReliableNDS` and `shiftFalseNDS`. |
| `DefenseSystemUndecidable.lean` | §3 (`main.tex:605-765`) | Halava–Lisovik reduction `ndsOfZTransducers` from `(C, D)` to an NDS (using disjoint state encoding `K₁ ⊔ K₂` for `D'` and exact case split at `(q_f, g_f)`), and **Theorem 3.1**. |
| `FiniteSubstitution.lean` | §4 (`main.tex:767-806`) | General `Substitution α β`, `SubAlpha = {b, 0, 1, c}`, `langB01C = b{0, 1}^*c`, `isRegular_langB01C`, `FinSubstitution`, `EpsFreeFinSubstitution`, `ImageEquivOn`, and `PointwiseEquivOn`. |
| `FiniteSubstitutionDecidable.lean` | §4 (`main.tex:787-802`) | Explicit ε-free NFA `subLangNFA`, regularity of `φ(b{0, 1}^*c)`, and bounded product-DFA decision procedure proving decidability of literal set-image equality `φ(L) = ξ(L)` on `b{0, 1}^*c`. |
| `FiniteSubstitutionUndecidable.lean` | §4 (`main.tex:807-1069`) | Block coding `encodeBlocks`, Halava–Lisovik substitutions `subPhi` and `subXi`, reliability-to-pointwise-equivalence reduction, concrete counterexample on `shiftFalseNDS`, and **Theorem 4.1 (pointwise equivalence)**. |

## Theorem Mapping

| Source Claim (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2111_15420.*`) | Notes |
| :--- | :--- | :--- |
| Theorem 2.1 (`main.tex:214-217`) | `not_computablePred_ft_subset`, `not_computablePred_ft_eq` | Inclusion and equality in `Rat(Σ^* × c^*)` are undecidable; witness `exists_ft_strict_subset_witness`. |
| Corollary 2.2 (`main.tex:400-403`) | `not_computablePred_binary_ft_subset`, `not_computablePred_binary_ft_eq` | Inclusion and equality in `Rat({0, 1}^* × c^*)` are undecidable. |
| Corollary 2.3 (`main.tex:459-463`) | `not_computablePred_zTransducer_subset` | `O(C) ⊆ O(D)` is undecidable for deterministic `C` and complete nondeterministic `D`; witness `exists_zTransducer_strict_subset_witness`. |
| Theorem 3.1 (`main.tex:605-607`) | `not_computablePred_nds_unreliable`, `not_computablePred_nds_reliable` | Unreliability (and equivalently reliability) of nondeterministic defense systems is undecidable; witnesses `trivialReliableNDS_isReliable`, `shiftFalseNDS_isUnreliable`. |
| Theorem 4.1 (`main.tex:807-810`) | `not_computablePred_epsFree_pointwiseEquivOn_langB01C` | Undecidability of pointwise equivalence `∀ w ∈ b{0, 1}^*c, φ(w) = ξ(w)` for `ε`-free finite substitutions (see Formalization Notes); witness `exists_distinct_epsFree_pointwiseEquiv_witness`. |

## Upstream Dependencies

- **`Cslib`**: `Cslib.Automata.Transducer` (`Cslib.Computability.Automata.Transducers.Transducer`), instantiated by `FiniteTransducer`.
- **`CslibFrontier`**: `Cslib.PostCorrespondence.{Domino, Solvable, solvable_iff_exists_indices, not_computablePred_solvable_bool}` (`CslibFrontier.Computability.PostCorrespondence.{Basic, Undecidable}`), plus list and unary-code lemmas from `CslibFrontier.Foundations.Data.List.{Append, UnaryCode}`.
- **`Mathlib`**: `Language`, `Language.IsRegular`, `DFA`, `NFA`, `NFA.toDFA`, `Primrec`, `Primcodable`, `ComputablePred`, and `ManyOneReducible` (`≤₀`).

## Formalization Notes

### Section 4: Set-image equality vs. pointwise equivalence (`main.tex:787-790` vs. `main.tex:854-1067`, `arXiv:2111.15420`)

In `main.tex` (lines 787–790), equivalence of two substitutions
`φ, ξ` on a language `L` is written as set-image equality `φ(L) = ξ(L)`
(`Substitution.ImageEquivOn`). Under that literal reading on the regular language
`L = b{0, 1}^*c`:

1. **Decidability of literal set-image equality**: Because regular languages are effectively closed
   under finite substitutions (`FinSubstitution.isRegular_applyLang_langB01C`), equality
   `φ(L) = ξ(L)` reduces to DFA equivalence and is primitive recursively decidable—proved under
   standard Lean axioms in `Papers.arxiv_2111_15420.primrecPred_imageEquivOn_langB01C`,
   `Papers.arxiv_2111_15420.computablePred_imageEquivOn_langB01C`, and (for `ε`-free finite
   substitutions) `Papers.arxiv_2111_15420.computablePred_epsFree_imageEquivOn_langB01C`.
2. **Counterexample to the reduction under set-image equality**: On the concrete 1-line unreliable
   defense system `shiftFalseNDS` (which shifts `+1` on input `0` and stays at `0` on input `1`),
   the substitutions `subPhi shiftFalseNDS` and `subXi shiftFalseNDS` satisfy
   `φ(b{0, 1}^*c) = ξ(b{0, 1}^*c)` even though `shiftFalseNDS` is unreliable (any word produced
   from a leading `W`-choice on `b x c` can be reproduced in `ξ(b x' c)` by replacing the leading
   `WW`-prefix of `x` with `1`s). This is proved in
   `Papers.arxiv_2111_15420.counterexample_shiftFalseNDS_imageEquivOn`.
3. **Intended statement and proof (`main.tex:854-1067`)**: The actual proof in Section 4 (as in
   Lisovik 1997 and Halava–Harju 1999) fixes a single word `x = b x' c ∈ L` and proves
   `∀ w ∈ b{0, 1}^*c, φ(w) = ξ(w)` (`Substitution.PointwiseEquivOn`) if and only if `V` is reliable
   (`Papers.arxiv_2111_15420.subPhi_pointwiseEquivOn_subXi_iff`). We therefore formalize Theorem
   4.1 for pointwise equivalence in
   `Papers.arxiv_2111_15420.not_computablePred_epsFree_pointwiseEquivOn_langB01C`, alongside the
   non-vacuity witness `Papers.arxiv_2111_15420.exists_distinct_epsFree_pointwiseEquiv_witness`.
