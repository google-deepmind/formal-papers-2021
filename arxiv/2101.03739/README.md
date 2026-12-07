# Solvability of a Regular Polynomial Vector Optimization Problem without Convexity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Danyang Liu, Rong Hu, and Yaping Fang, *Solvability of a Regular Polynomial
Vector Optimization Problem without Convexity* (`arXiv:2101.03739v1`).

## Formalization Notes

All 25 numbered theorems, propositions, lemmas, and corollaries—together with all definitions,
remarks, and 10 illustrative/separating examples—from Sections 1–6 of `arXiv:2101.03739v1` are
formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Standing conventions made explicit**: Several statements clarify implicit standing assumptions
  from Sections 1, 2, and 4 of the paper, including `[NeZero s]` ($s \ge 1$), `[NeZero n]`
  ($n \ge 1$), `K.Nonempty`, `IsClosed K`, componentwise degree bounds `1 ≤ d i`, and the
  full-degree condition `∀ i, (toVecPoly f i).totalDegree = d i` where $f \in \mathbf{GR}^{\mathbf{d}}_s$.
- **Minor typographical notes on `polynomial-arxiv.tex`**:
  - In Section 4 (definition of $\mathbf{GR}^{\mathbf{d}}_w$ and $\mathbf{GR}^{\mathbf{d}}_s$),
    the parenthetical "resp." pairing swaps "strongly" and "weakly"; the Lean definitions
    `weaklyRegularFamily` ($\mathbf{GR}^{\mathbf{d}}_w$) and `stronglyRegularFamily`
    ($\mathbf{GR}^{\mathbf{d}}_s$) follow the mathematically intended pairing used throughout
    Section 4 (e.g., Proposition 4.2).
  - In Example 5.2, $K = \mathbf{R}^n$ is written for $K = \mathbf{R}^2$, matching the
    bivariate objective $f(x_1, x_2)$.

## Source & Attribution

- **Title**: Solvability of a Regular Polynomial Vector Optimization Problem without Convexity
- **Author(s)**: Danyang Liu, Rong Hu, and Yaping Fang
- **Copyright**: Copyright © 2021 Danyang Liu, Rong Hu, and Yaping Fang (retained by the authors under the source license below)
- **Source**: [https://arxiv.org/abs/2101.03739](https://arxiv.org/abs/2101.03739) (`arXiv:2101.03739v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is licensed "as is" without warranties of any kind (see Section 5 of the [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2101.03739/`, `Papers/arxiv-2101.03739.lean`, and this documentation (`README.md`) are an AI-generated formalization adapted from the source preprint, translating and formalizing its mathematical definitions, theorems, examples, and proofs into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, remarks,
and illustrative/separating examples of Sections 1–6 of `arXiv:2101.03739v1` completely in Lean
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, no
megatheorems, and no open-conjecture assumptions.

The polynomial vector optimization problem $\mathrm{PVOP}(K, f)$ is modeled on genuine Euclidean
space `EuclideanSpace ℝ (Fin n)` and multivariate polynomial rings `Fin s → MvPolynomial (Fin n) ℝ`,
with bounded-degree perturbations formalized in the finite-dimensional $\ell_2$-normed vector
polynomial space `VecPolySpace n d := PiLp 2 (fun i : Fin s ↦ MvPolynomial.BoundedDegreePoly (Fin n) (d i))`.

## Section-to-Module Mapping

| Paper section | Lean module | Main formalized results |
|:--- |:--- |:--- |
| §§1–2, §3.2, §4 setup | `Papers/arxiv-2101.03739/Defs.lean` | `evalVecPoly`, `paretoSolSet`, `weakParetoSolSet`, `polyScalarSolSet`, asymptotic cone properties, `vecRecessionPoly` (Def. 2.1, Rem. 2.1), `IsVecBoundedBelowOn` (Def. 2.2), `IsWeaklyRegular`, `IsStronglyRegular` (Def. 2.3, Rem. 2.2), positive-weight scalarization on sublevel sections (Lem. 2.1), `weakDualCone`, `gradVecPoly`, `wvcpSolSet`, `IsWVCPTypeR0`, `VecPolySpace`, `stronglyRegularFamily`, `weaklyRegularFamily` |
| §3 Regularity of $\mathrm{PVOP}(K, f)$ | `Papers/arxiv-2101.03739/Regularity.lean` | Emptiness criterion (Prop. 3.1, Ex. 3.1), positive-cone structure (Prop. 3.2, Rem. 3.1), lower-boundedness implications (Props. 3.3–3.4), componentwise scalar regularity characterization (Thm. 3.1, Rem. 3.2, Ex. 3.2, Prop. 3.5), weak vector complementarity and type-$R_0$ criteria under convexity (Thm. 3.2, Ex. 3.3, Rem. 3.3, Ex. 3.4) |
| §4 Local Properties of Regularity Conditions | `Papers/arxiv-2101.03739/LocalRegularity.lean` | Nonemptiness of `stronglyRegularFamily` and `weaklyRegularFamily` (Prop. 4.1), openness of `stronglyRegularFamily` and scalar specialization (Prop. 4.2, Rem. 4.1), local stability of `SOL^w(K_∞, f^∞) = {0}` and `SOL^w(K_∞, f^∞) = ∅` (Thm. 4.1), invariance under lower-degree perturbations (Prop. 4.3, Cor. 4.1) |
| §5 Existence Results for $\mathrm{PVOP}(K, f)$ with Regularity | `Papers/arxiv-2101.03739/Existence.lean` | Weak-regularity Pareto existence, Frank–Wolfe-type theorem, and lower-degree perturbation stability (Thm. 5.1, Ex. 5.1, Cor. 5.1, Thm. 5.2); strong-regularity emptiness criteria, compactness of `SOL^w(K, f)`, scalar-regularity corollaries, Frank–Wolfe-type existence/compactness theorem, lower-degree perturbation stability, and all separating/non-convex examples (Thms. 5.3–5.6, Rems. 5.1–5.4, Cors. 5.2–5.3, Exs. 5.2–5.6) |
| §6 Stability Analysis | `Papers/arxiv-2101.03739/Stability.lean` | Small-perturbation stability of emptiness, Pareto existence, and weak-Pareto compactness (Thm. 6.1); Euclidean closed-graph upper hemicontinuity criterion (Lem. 6.1); closed graph, local boundedness, and upper hemicontinuity of `weakParetoSolMap` at points of and on `stronglyRegularFamily` for nonempty closed convex `K` (Thm. 6.2) |
| Paper umbrella | `Papers/arxiv-2101.03739.lean` | Public re-export of all five paper modules |
