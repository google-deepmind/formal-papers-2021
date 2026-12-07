# Invertible and isometric weighted composition operators

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Alejandro Mas and Dragan Vukotić, *Invertible and isometric weighted composition operators* (`arXiv:2104.12220v2`).

## Formalization Notes

- **Fractional powers in Axiom (A4)** (`main.tex`, Section 2.1): for a non-vanishing bounded analytic function $u \in H^\infty(\Omega)$ on a general planar domain $\Omega \subset \mathbb{C}$ and a non-integer exponent $\alpha > 0$, $u^\alpha \in \mathcal{H}(\Omega)$ is formalized via the existence of a single-valued holomorphic logarithm $h$ of $u$ on $\Omega$ ($\exp \circ h = u$ on $\Omega$) such that $z \mapsto f(z) \exp(\alpha h(z))$ belongs to $X$, avoiding principal-branch discontinuities of `Complex.cpow`.
- **Binomial expansion sign in Theorem 1(a)** (`main.tex`, Section 2.3, line 361): the display formula for $F(\varphi - \omega)^n$ writes $\omega^{n-k}$ where $(-\omega)^{n-k}$ is intended; the formalization uses $(-\omega)^{n-k}$ in `binomialWcoElement`.

## Source & Attribution

- **Title**: *Invertible and isometric weighted composition operators*
- **Author(s)**: Alejandro Mas, Dragan Vukotić
- **Copyright**: Copyright © 2021 Alejandro Mas, Dragan Vukotić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.12220 (`arXiv:2104.12220v2`, manuscript dated 08 May 2021, updated 2021-07-12; v1 submitted 2021-04-25); DOI: https://doi.org/10.1007/s00009-022-02071-w; Mediterr. J. Math. (2022) 19:173
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All statements and proofs are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms:

- **Axioms (A1)–(A6) & Functional Banach Space Setting** (`Papers/arxiv_2104_12220/Defs.lean`): bounded planar domains $\Omega \subset \mathbb{C}$, complex Banach spaces $X \subset \mathcal{H}(\Omega)$ (`IsAnalyticFunctionSpace`), Axioms **(A1)**–**(A5)** (`SatisfiesAxiomA1` through `SatisfiesAxiomA5`), biholomorphic domain automorphisms (`IsDomainAutomorphism`), the pointwise multiplier algebra $\mathcal{M}(X)$ (`IsPointwiseMultiplier`), bounded weighted composition operators $W_{F,\varphi}$ (`IsWeightedCompositionOp`), and Axiom **(A6)** (`HasTranslationInvariantSeminorm`).
- **Theorem 1 — Invertibility and Surjectivity of $W_{F,\varphi}$** (`Papers/arxiv_2104_12220/Invertibility.lean`):
  - **Theorem 1(a)** (`invertible_wco_part_a`, `surjective_wco_iff_isUnit`): under **(A1)**–**(A4)** on a bounded planar domain $\Omega$, any surjective bounded weighted composition operator $W_{F,\varphi}$ is invertible on $X$, $\varphi$ is a biholomorphic automorphism of $\Omega$, $F$ is non-vanishing on $\Omega$, and $W_{F,\varphi}^{-1} = W_{G,\psi}$ where $G = 1 / (F \circ \varphi^{-1})$ and $\psi = \varphi^{-1}$ (Equation (2)).
  - **Theorem 1(b)** (`invertible_wco_iff`, `multiplier_self_of_invertible_wco`): assuming **(A1)**–**(A5)**, $W_{F,\varphi}$ is invertible on $X$ if and only if $\varphi$ is an automorphism of $\Omega$, $F$ is non-vanishing on $\Omega$, and $1/F \in \mathcal{M}(X)$, in which case $F \in \mathcal{M}(X)$ as well.
- **Theorem 2 — Surjective Isometric WCOs on Disk Spaces** (`Papers/arxiv_2104_12220/Isometries.lean`):
  - Under **(A1)**–**(A4)** and **(A6)** ($\|f\| = |f(0)| + p(f)$ for a translation-invariant seminorm $p$) on $X \subset \mathcal{H}(\mathbb{D})$, every surjective linear isometry $W_{F,\varphi}$ on $X$ has a unimodular constant weight $F(z) \equiv c$ ($|c| = 1$) and a rotational composition symbol $\varphi(z) = \omega z$ ($|\omega| = 1$) (`surjective_isometric_wco_char`).
- **Disk Bloch Space Instantiation** (`Papers/arxiv_2104_12220/DiskSpaces.lean`):
  - Verifies that the canonical Bloch space `Complex.DiskBlochSpace` satisfies `IsAnalyticFunctionSpace` and all six axioms **(A1)**–**(A6)**, specializes Theorems 1 and 2 to `Complex.DiskBlochSpace`, and exhibits rotational weighted composition operators $W_{c, \omega z}$ ($|c| = |\omega| = 1$) as explicit surjective linear isometries on $\mathscr{B}(\mathbb{D})$. (The remaining illustrative classical spaces surveyed in Section 2.2—$H^\infty$, $\mathcal{A}$, $H^p$, $A^p_\alpha$, $H(p,q,\alpha)$, $\mathcal{A}^{-\gamma}$, $\mathcal{B}_{\log^\gamma}$, $BMOA$, $B^{p,\alpha}$, and $B^1$—are discussed heuristically in the paper without formal numbered propositions and are not separately instantiated.)

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2104_12220/Defs.lean` | Planar domains, `IsAnalyticFunctionSpace`, Axioms (A1)–(A6), automorphisms, multipliers, WCOs |
| `Papers/arxiv_2104_12220/Invertibility.lean` | Closed Graph consequence of (A1), Theorem 1(a)–(b), and Equation (2) |
| `Papers/arxiv_2104_12220/Isometries.lean` | Vanishing-seminorm constancy under (A6) and Theorem 2 |
| `Papers/arxiv_2104_12220/DiskSpaces.lean` | Verification of (A1)–(A6) on `Complex.DiskBlochSpace`, specializations, and rotational witnesses |
| `README.md` | Paper metadata, license attribution, mathematical scope, formalization notes, and module map |
