# Formalization of `arXiv:2109.07182`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Vladimir Petrov Kostov, *The disconnectedness of certain sets defined after uni-variate polynomials* (`arXiv:2109.07182`; *Constructive Mathematical Analysis*, vol. 5, issue 3, 2022, 119–133).

All declarations are placed inside `namespace Papers.arxiv_2109_07182` and proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiom pillars.

## Source & Attribution

- **Title**: *The disconnectedness of certain sets defined after uni-variate polynomials*
- **Author(s)**: Vladimir Petrov Kostov
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2109.07182 (`arXiv:2109.07182v3`); Constructive Mathematical Analysis, vol. 5 issue 3 (2022) 119-133
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary of Results

All definitions, main theorems, lemmas, and compatibility/realizability claims proved or formulated for this paper in the compiled TeX source (`disconnect.tex`) are formalized under standard Lean axioms (while literature remarks summarizing prior works such as `[Koconnect]` and general-$\sigma_0$ `[KoSe]` Proposition 1 are cited background; for $\sigma_\bullet$, the canonical hyperbolic polynomial of Section 3 Part A is constructed directly in `Theorem1Part1A.lean`):

- **Discriminant loci, sign patterns, Descartes compatibility, and symmetry**: `polyOf`, `coeffsOf`, `complexDiscriminantSet`, `nonrealMultipleRootSet`, `discriminantSet`, `R1`, `R2`, `R3`, `SignPattern`, `HasSignPattern`, `IsCompatible`, `Realizes`, `IsRealizable`, `realizationSet`, `sigmaBullet`, `sigmaD`, and the $\mathbb{Z}_2 \times \mathbb{Z}_2$-action (`z2Action`, `z2ActionCouple`, `orbit_z2ActionCouple_card`).
- **Theorem 1**:
  - Part (1) (`theorem1_part1`, `theorem1_part1_not_isConnected`): For $d \ge 6$, $A(\sigma_\bullet, (2, d - 4))$ is non-empty, intersects more than one connected component of $R_{3,d}$, and is not connected, proved following Parts A–E via `exists_hyperbolic_sigmaBullet_canonical`, `exists_two_realizations_sigmaBullet`, `not_joinedIn_of_even`, and `not_joinedIn_of_odd`.
  - Part (2) (`theorem1_part2_deg4`, `theorem1_part2_deg5`, `theorem1_part2`): For $d = 4$ and $d = 5$, $A(\sigma_\bullet, (2, 0))$ and $A(\sigma_\bullet, (2, 1))$ are path-connected and hence connected. The algebraic discriminant-slice identities and Case (i) exclusion illustrated in `fig45glob.pdf` and `fig45loc.pdf` (Section 3, Parts F–I) are also formalized (`discriminantSlicePoly4`, `discriminantSlicePoly5`, `discriminantSlicePoly5_case_i_impossible`).
- **Theorem 2**: Complete realizability and root-modulus ratio classification for even degree $d$ and $pos + neg = 2$ (`isCase1`, `isCase2`, `theorem2_part1`, `theorem2_part2`, `theorem2_part3`, `theorem2_part4_pos`, `theorem2_part4_neg`).
- **Theorem 3**: Realizability of every $(2, 1)$-compatible sign pattern (`theorem3_part1`), realization of all five root-modulus orderings between $-\beta < 0$ and $0 < \alpha_1 < \alpha_2$ when negative even- and odd-degree coefficients exist (`theorem3_part2`), and forced extremal orderings when all odd or all even coefficients are positive (`theorem3_part3`, `theorem3_part4`).
- **Theorem 4, Lemma 1, Theorem 5, and Remark 1**: Realizability of $(3, 0)$-compatible patterns not of the form $D(a, b, c)$ (`theorem4`), positivity of derivatives $P^{(m)}(1) > 0$ (`lemma1_deriv_pos`), non-realizability of $(D(a, b, c), (2j + 1, 0))$ for $1 \le j \le b$ (`theorem5`), complete compatibility classification for $D(a, b, c)$ (`isCompatible_sigmaD_iff`), and realizability of $(D(a, b, c), (1, 0))$ and $(D(a, b, c), (2j + 1, 2r))$ for $0 \le j \le b$, $1 \le r \le a + c - 1$ (`isRealizable_sigmaD_one_zero`, `isRealizable_sigmaD_odd_even`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2109_07182.lean` | Umbrella re-exporting all modules below |
| `Papers/arxiv_2109_07182/Defs.lean` | Polynomials, discriminant sets, sign patterns, Descartes compatibility, `z2Action` |
| `Papers/arxiv_2109_07182/Perturbation.lean` | Rouché non-real root bounds, perturbation stability, sign-pattern perturbations |
| `Papers/arxiv_2109_07182/Z2Action.lean` | Equivariance under scaling, $x \mapsto -x$, and $x \mapsto 1/x$ |
| `Papers/arxiv_2109_07182/RealizabilityHelpers.lean` | Canonical witnesses, interval realizability, parity, monotone-interval bounds |
| `Papers/arxiv_2109_07182/Theorem1Part1A.lean` | Part A canonical hyperbolic polynomial in $\Pi^*_d(\sigma_\bullet)$ |
| `Papers/arxiv_2109_07182/Theorem1Part1B.lean` | Part B construction of separated realizations $Q^1, Q^2$ for $d \ge 6$ |
| `Papers/arxiv_2109_07182/Theorem1Part1.lean` | Parts C–E homotopy obstruction and `theorem1_part1` |
| `Papers/arxiv_2109_07182/Theorem1Part2.lean` | Part F ($d = 4$) discriminant slice and `theorem1_part2_deg4` |
| `Papers/arxiv_2109_07182/Theorem1Part2Deg5.lean` | Parts G–I ($d = 5$) discriminant slice, `theorem1_part2_deg5`, `theorem1_part2` |
| `Papers/arxiv_2109_07182/Theorem2.lean` | `isCase1`, `isCase2`, `theorem2_part1`–`theorem2_part4_neg` |
| `Papers/arxiv_2109_07182/Theorem3.lean` | `theorem3_part1`–`theorem3_part4` |
| `Papers/arxiv_2109_07182/Theorem4And5.lean` | `isCompatible_sigmaD_iff`, `isRealizable_sigmaD_one_zero`, `theorem4`, `lemma1_deriv_pos`, `theorem5` |
| `Papers/arxiv_2109_07182/SigmaDRemark.lean` | `isRealizable_sigmaD_odd_even` (Remark item 3 for $D(a, b, c)$) |

## Verification

Verified under Lean 4 (`v4.36.0`) and Mathlib under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via:

- `lake build`
- `lake exe runLinter --no-build` (and each submodule)
- `lake exe module-system Papers.arxiv_2109_07182`
- `lake exe axioms --module Papers.arxiv_2109_07182`
