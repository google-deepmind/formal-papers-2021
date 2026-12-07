# Biquasigroups Linear Over a Group (`arXiv:2105.05505`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wieslaw A. Dudek and Robert A. R. Monzo, *"Biquasigroups linear over a
group"* (`arXiv:2105.05505v1`, *Quasigroups and Related Systems* 29 (2021), 17–29, `main.tex`),
proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All compiled results across Section 1 and Sections 2.1–2.10 are formalized faithfully on
canonical `Mathlib` and `PaperLib` carriers, with two local statement discrepancies in Sections
2.8 and 2.9 documented with explicit counterexamples and sharp repairs in
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Biquasigroups linear over a group*
- **Author(s)**: Wieslaw A. Dudek, Robert A. R. Monzo
- **Copyright**: Copyright © 2021 Wieslaw A. Dudek, Robert A. R. Monzo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.05505 (`arXiv:2105.05505v1`); *Quasigroups and Related Systems* 29 (2021), 17–29 (Received February 03, 2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Layout

- `Papers/arxiv_2105_05505.lean`: umbrella module re-exporting all sections under
  `namespace Papers.arxiv_2105_05505`.
- `Papers/arxiv_2105_05505/Defs.lean`: `Biquasigroup`, cancellation/division API, identities
  `(2)`–`(9)` (`IsWardDouble`, `Law3`–`Law9`), `IsLinearOver`, `LinearOver`,
  `IsLinearSecondOver`, `LinearSecondOver`, `IsMedialOver`, `IsMedial`, `IsParamedialOver`,
  `IsParamedial`, `IsUnipotent`, `IsIdempotent`, and constructors (`ofLinear`, `ofLinearSecond`,
  `ofZMod`).
- `Papers/arxiv_2105_05505/Identities1To5.lean`:
  - Section 1 (`main.tex:64-103`): Boolean group characterization (`boolean_iff_identities_1_to_9`)
    and Polonijo's Theorem 1.1 (`wardDouble_iff_exists_group_bijections`).
  - Section 2.2 (`main.tex:124-151`): Theorem 2.1 (`isWardDouble_of_linearOver_iff`) and medial,
    right-neutral, unipotent, and paramedial remarks (`wardDouble_linear_properties`).
  - Section 2.3 (`main.tex:153-168`): Theorem 2.2 (`law3_of_linear_iff`), subtractive properties
    (`subtractive_linear_properties`), general Ward group characterization
    (`isWard_iff_exists_group_sub_add`), and non-commutative witness (`not_comm_ward_witness`).
  - Section 2.4 (`main.tex:170-219`): Theorem 2.3 (`law4_unipotent_and_op`), neutral-element
    corollaries (Corollary 2.4), medial unipotent extension (Proposition 2.5,
    `biquasigroup_of_medial_unipotent_law4`), and Theorem 2.6 (`law4_of_linearOver_iff`,
    `law4_linear_properties`).
  - Section 2.5 (`main.tex:222-269`): Theorem 2.7
    (`law5_unique_idempotent_rightNeutral_starUnipotent`), group example and `ZMod 3` witness
    (Example 2.8, `law5_group_example`, `exists_law5_circ_not_unipotent`), idempotent/Ward/medial-unipotent
    results (Corollary 2.9, Propositions 2.10–2.11), and linear characterization (Proposition 2.12,
    `law5_of_linearOver_iff`, `law5_linear_properties`).
- `Papers/arxiv_2105_05505/Identities6To8.lean`:
  - Section 2.6 (`main.tex:271-308`): Theorem 2.13 (`law6_iff_exists_group_bijection`), unipotence
    (Corollary 2.14, `law6_isUnipotent`), commutative/Boolean group corollary (Corollary 2.15,
    `law6_comm_iff_and_boolean_group`), and linear characterization (Proposition 2.16 and
    Corollary 2.17, `law6_of_linearOver_iff`, `law6_isUnipotent_of_linearOver`).
  - Section 2.7 (`main.tex:311-372`): subtraction/addition example (`law7_sub_add_example`,
    `exists_law7_medial_leftNeutral_circUnipotent`), medial/idempotent characterizations
    (Propositions 2.18–2.19, Corollary 2.20, Proposition 2.23;
    `law7_of_circ_medial_star_idempotent`, `law7_of_commuting_auts`,
    `law7_of_idempotent_medial_iff`, `law7_of_medial_iff`), `ZMod n` families
    (Corollaries 2.21–2.22, Proposition 2.24; `law7_zmod_idempotent_medial_iff`,
    `law7_zmod_explicit_family`, `law7_zmod_medial_iff`), Theorem 2.25
    (`law7_of_linearOver_iff`), and non-medial `ZMod 7 × ZMod 7` witness
    (`exists_linear_law7_nonMedial`).
  - Section 2.8 (`main.tex:374-410`): Proposition 2.26 counterexample on `ℤ` and sharp repair
    (`law8_literal_circ_eq_counterexample`, `law8_idempotent_and_unipotent_repaired`), Theorem 2.27
    (`law8_of_linearOver_iff`), and medial/`ZMod n` corollaries (Corollaries 2.28–2.29;
    `law8_isMedial_of_linearOver`, `law8_zmod_iff`, `law8_zmod_coprime_iff`).
- `Papers/arxiv_2105_05505/Identity9AndSecondType.lean`:
  - Section 2.9 (`main.tex:413-463`): Theorem 2.30 (`law9_idempotent_unique_and_rightNeutral`),
    unipotent corollary (Corollary 2.31, `law9_circ_eq_star_and_ward_of_star_unipotent`),
    Theorem 2.32 `ZMod 5` counterexample (`law9_zmod5_ofZMod_counterexample`,
    `law9_not_literal_rightNeutral`) and sharp repair (`law9_of_comm_repaired`,
    `law9_of_linearOver_iff_repaired`), and `ZMod n` proposition/example (Proposition 2.33,
    Example 2.34; `law9_zmod_iff`, `law9_zmod_coprime_iff`, `law9_zmod_sq_add_one_example`).
  - Section 2.10 (`main.tex:465-508`): second-type linear reductions to commutativity and first-type
    linearity across all identities `(2)`–`(9)` (`linearSecondOver_comm_and_linearOver_of_laws`).

## Shared Foundations

- `PaperLib.Algebra.Loop.Basic`: `Quasigroup`, `Loop`, `Group.toLoop`, cancellation API.
- `PaperLib.Algebra.Loop.Medial`: `Quasigroup.Medial`, `Quasigroup.Affine`, Toyoda's theorem
  (`Quasigroup.exists_affine_of_medial`).
- `PaperLib.Algebra.TQuasigroup.Basic`: `Quasigroup.IsMedial`, `Quasigroup.IsIdempotent`,
  `Quasigroup.IsAffineOp`, and affine mediality criterion.
- `PaperLib.Algebra.Loop.WardQuasigroup`: `Quasigroup.IsUnipotent`, `Quasigroup.IsParamedial`,
  `Quasigroup.isAffineOp_isParamedial_iff`, `Quasigroup.IsLeftModular`, `Quasigroup.IsWard`,
  `Quasigroup.IsWardCardoso`, `Quasigroup.wardGroup`, `Quasigroup.WardOfGroup`, and subtractive
  Ward equivalence lemmas.

## Formalization Notes

Notes on local statement discrepancies encountered while formalizing `main.tex` (*"Biquasigroups linear over a group"*, W. A. Dudek and R. A. R. Monzo, `arXiv:2105.05505v1`).

### 1. Section 2.8, Proposition 2.26 (`main.tex:382`) — Operation Order in Unipotent `(8)` Identity

- **Source location**: `main.tex:379-387` (statement at line `382`).
- **Literal source claim**: If `(Q, ∘, *)` satisfies `(x ∘ z) * (y * z) = x ∘ y` and `x ∘ x = u` for all `x ∈ Q`, then `x ∘ y = x * (y * x)` for all `x, y ∈ Q`.
- **Discrepancy and counterexample**: On `(ℤ, +)` with `x ∘ y = x - y + 1` and `x * y = x - y`, the biquasigroup satisfies `(8)`, linearity over `(ℤ, +)`, and `x ∘ x = 1` (`u = 1`), yet `0 ∘ 0 = 1 ≠ 0 = 0 * (0 * 0)`.
- **Formalization**:
  - Concrete counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): `Papers.arxiv_2105_05505.law8_literal_circ_eq_counterexample`.
  - Sharp repair matching the paper's proof (`main.tex:386`): `x ∘ y = u * (y * x)`, proved together with `x * x = w`, `z * w = z`, and `w ∘ u = w` in `Papers.arxiv_2105_05505.law8_idempotent_and_unipotent_repaired`.

### 2. Section 2.9, Theorem 2.32 (`main.tex:433`) — Right Neutral Element Formula

- **Source location**: `main.tex:432-456` (Theorem 2.32 in Section 2.9, statement at line `433`).
- **Literal source claim**: A linear biquasigroup `(Q, ∘, *)` satisfying `(x ∘ z) * (y * z) = x * y` has representation `x ∘ y = x - β² y - β b` and `x * y = x + β y + b` (with `φ = id` from `main.tex:439`) and right neutral element `e = -φ⁻¹ b`.
- **Discrepancy and counterexample**: Because `φ = id` (as established at `main.tex:439`), the literal formula gives `e = -b`, which satisfies `x * (-b) = x + β(-b) + b = x` only when `β b = b`. On `ZMod 5` with `β x = 2x` and `b = 1` (`x ∘ y = x - 4y - 2`, `x * y = x + 2y + 1`), `(9)` holds while `0 * (-1) = 4 ≠ 0` and `0 ∘ (-1) = 2 ≠ 0`.
- **Formalization**:
  - Concrete counterexamples and negated universal refutation under standard Lean axioms: `Papers.arxiv_2105_05505.law9_zmod5_ofZMod_counterexample`, `Papers.arxiv_2105_05505.law9_literal_rightNeutral_counterexample`, and `Papers.arxiv_2105_05505.law9_not_literal_rightNeutral`.
  - Sharp repair: `e = -β⁻¹ b` is a common right neutral element for both `(Q, ∘)` and `(Q, *)`, proved alongside the full representation theorem in `Papers.arxiv_2105_05505.law9_of_comm_repaired`, `Papers.arxiv_2105_05505.law9_repaired_of_linearOver`, and `Papers.arxiv_2105_05505.law9_of_linearOver_iff_repaired`.

### Minor Proof-Prose Notes (Claims Unmodified)

- **Section 2.4 (`main.tex:218`)**: Any biquasigroup satisfying `(4)` is already unipotent unconditionally by Theorem 2.3 (`x ∘ x = a = x * x`); `a = 0` specifically makes the common diagonal `0` (`Papers.arxiv_2105_05505.law4_linear_properties`).
- **Section 2.9 (`main.tex:443`)**: The proof prose writes `α a = b = b - β b` when substituting `α a + b + β b = b`; canceling `α a + b` directly from `α a + b + β(α y) + β b = α a + b + β b + β y` gives `β(α y) = β b + β y - β b` directly without `α a = b` (`Papers.arxiv_2105_05505.law9_repaired_of_linearOver`).
- **Section 2.10 (`main.tex:476, 480`)**: In the `(5)` reduction, `a + ψ b = 0` yields `ψ b = -a` (rather than `φ b = -a`), from which `b ∈ Z(Q, +)` follows directly since `a ∈ Z(Q, +)` and `ψ ∈ Aut(Q, +)` (`Papers.arxiv_2105_05505.law5_of_linearSecondOver_iff`).
