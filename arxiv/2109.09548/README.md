# Hadamard Products of Hypersurfaces (`arXiv:2109.09548v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Hadamard products of hypersurfaces* by Cristiano Bocci and Enrico Carlini
(`arXiv:2109.09548v2`). Every theorem, proposition, lemma, remark, definition, and example in
Sections 1–6 of the preprint is formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero additional axioms.

## Formalization Notes

The following four statement discrepancies in Cristiano Bocci and Enrico Carlini,
*Hadamard products of hypersurfaces*, `arXiv:2109.09548v2` (`main.tex`),
were identified during formalization. Each item is accompanied by a compiling counterexample on
complex projective space `ℙ^2(ℂ)` (`ℙ ℂ (Fin 3 → ℂ)`) and the corresponding amended theorem.

---

### 1. Lemma 4.1(ii) (`\label{casibuffi}`, `main.tex` line 309): Irreducibility or `C ⊈ Δ_{n - 1}`

- **Compiled source (`arXiv:2109.09548v2`, Section 4, Lemma 4.1(ii), lines 306–320)**:
  States that `$H_i \star C = H_i$ for any hypersurface $C$ different from a coordinate hyperplane`.
  In the proof (line 318), `different from a coordinate hyperplane` is used to deduce `C` is not
  contained in any coordinate hyperplane and to choose a generic point `Q ∈ C` with `Q ⋆ H_i = H_i`.
- **Note**:
  When `C` is allowed to be a *reducible* hypersurface, `C ≠ H_j` for all `j` (and even `C ⊈ H_j`
  for all `j`) does not prevent `C` from being contained in `Δ_{n - 1} = ⋃_j H_j`. On `ℙ^2(ℂ)`, the
  reducible quadric `C = Z(x_1 x_2) = H_1 ∪ H_2` satisfies `C ≠ H_j` and `C ⊈ H_j` for every
  `j ∈ {0, 1, 2}`, yet `H_0 ⋆ C = (H_0 ∩ H_1) ∪ (H_0 ∩ H_2) = {[0 : 0 : 1], [0 : 1 : 0]} ⊊ H_0`
  because `[0 : 1 : 1] ∈ H_0 \ (H_0 ⋆ C)`.
- **Lean counterexample**:
  `Papers.arxiv_2109_09548.counterexample_casibuffi_reducible_hypersurface_complex`
  (`Papers/arxiv_2109_09548/HypersurfaceProducts.lean`).
- **Amended Lean theorems**:
  - `Papers.arxiv_2109_09548.hadamardProd_coordHyperplane_of_isIrreducibleHypersurface` (holds for every
    irreducible projective hypersurface `C` with `∀ j, C ≠ H_j`);
  - `Papers.arxiv_2109_09548.hadamardProd_coordHyperplane_of_not_subset` (holds for any projective subset
    `C` with `¬ C ⊆ coordHyperplaneUnion`).

---

### 2. Propositions 5.3, 5.4, and 5.5 (`\label{propidem1}`, `main.tex` lines 483–569): Exponent `t, r ≥ 2`

- **Compiled source (`arXiv:2109.09548v2`, Section 5, Propositions 5.3–5.5, lines 483–569)**:
  Definition 2.3 (line 160) defines `V^{⋆ r}` for any positive integer `r ≥ 1`. Propositions 5.3
  and 5.4 assert that `t` is the minimal exponent for which `C^{⋆ t} = C` holds when
  `gcd(t - 1, ε) = 1`, Proposition 5.4 states that if `C^{⋆ t} = C` for an irreducible hypersurface
  `C ⊈ Δ_{n - 1}` then `C` is binomial of type `(t, ε)`, and Proposition 5.5 characterizes
  `(C_1 ∪ ⋯ ∪ C_s)^{⋆ r} = C_1 ∪ ⋯ ∪ C_s` by binomiality of each component `C_i`.
- **Note**:
  Every Zariski-closed projective variety satisfies `V^{⋆ 1} = V` (`hadamardPow_one_of_isClosed`).
  Consequently, exponent minimality in Propositions 5.3 and 5.4 holds among nontrivial Hadamard
  powers `r ≥ 2`, and the converse implications in Propositions 5.4 (whose proof on lines 517–520
  factors `C^{⋆ t}` through `C ⋆ C`) and 5.5 require `2 ≤ t` and `2 ≤ r`, respectively. For
  `t = r = 1` in `ℙ^2(ℂ)`, the non-binomial lines `C_1 = Z(x_0 + x_1 + x_2)` and
  `C_2 = Z(x_0 + 2 x_1 + 3 x_2)` are distinct irreducible hypersurfaces outside `Δ_1` satisfying
  `C_1^{⋆ 1} = C_1` and `(C_1 ∪ C_2)^{⋆ 1} = C_1 ∪ C_2`.
- **Lean counterexample**:
  `Papers.arxiv_2109_09548.counterexample_powhyper_exponent_one_trinomial_complex`
  (`Papers/arxiv_2109_09548/HypersurfacePowers.lean`).
- **Amended Lean theorems**:
  - `Papers.arxiv_2109_09548.le_of_hadamardPow_eq_self_of_isBinomialHypersurfaceOfType` (`2 ≤ r`);
  - `Papers.arxiv_2109_09548.exists_isBinomialHypersurfaceOfType_of_hadamardPow_eq_self` (`2 ≤ t`);
  - `Papers.arxiv_2109_09548.hadamardPow_iUnion_eq_self_iff` (`2 ≤ r`, with the sufficiency direction
    `Papers.arxiv_2109_09548.hadamardPow_iUnion_eq_self_of_binomial_type` proved for all `1 ≤ r`).

---

### 3. Theorem 6.2 (`\label{thmidemv}`, eq. `\eqref{formulona}`, `main.tex` lines 639–641): Shifted Primitive-Root Order `t_j - 1`

- **Compiled source (`arXiv:2109.09548v2`, Section 6, Definition 6.1 and Theorem 6.2, lines 628–656)**:
  Definition 6.1 defines a binomial variety of type `[(t_1, ε_1), …, (t_s, ε_s)]` using primitive
  `(t_j - 1)`-th roots of unity `ξ_j` with `1 ≤ ε_j ≤ t_j - 1`. Theorem 6.2 writes equation
  `(6.1)` (`\label{formulona}`) as
  `lcm(t_1 / gcd(t_1, ε_1), …, t_s / gcd(t_s, ε_s)) = t - 1`,
  and line 655 of its proof justifies `(ξ_j^{ε_j})^{t - 1} = 1` by stating that `t - 1` is the
  least positive integer with `1 = (ξ_j^{ε_j})^{t - 1}` for all `j = 1, …, s`.
- **Note**:
  Because `ξ_j` is a primitive `(t_j - 1)`-th root of unity rather than a primitive `t_j`-th root
  of unity, the multiplicative order of `ξ_j^{ε_j}` is `(t_j - 1) / gcd(t_j - 1, ε_j)`. On
  `ℙ^2(ℂ)`, the irreducible binomial line `C = Z(x_0 + x_1) = Z(x_0 - (-1)^1 x_1)` avoids `Δ_1`
  and has type `[(3, 1)]` (`t_1 = 3`, `ε_1 = 1`, `ξ_1 = -1`); the unshifted formula gives
  `t - 1 = 3 / gcd(3, 1) = 3` (`t = 4`), whereas `C^{⋆ 4} = Z(x_0 - x_1) ≠ C` (while the shifted
  formula gives `t - 1 = 2 / gcd(2, 1) = 2`, `t = 3`, and `C^{⋆ 3} = C`).
- **Lean counterexample**:
  `Papers.arxiv_2109_09548.counterexample_formulona_unshifted_order_complex`
  (`Papers/arxiv_2109_09548/VarietyPowers.lean`).
- **Amended Lean declarations**:
  `Papers.arxiv_2109_09548.binomialTypeLcm` and
  `Papers.arxiv_2109_09548.hadamardPow_eq_self_of_isBinomialVarietyOfType`
  (`Papers/arxiv_2109_09548/VarietyPowers.lean`).

---

### 4. Theorem 6.2 (`\label{thmidemv}`, `main.tex` lines 637–643): Non-Containment `C ⊈ Δ_{n - 1}` for Exponent Minimality

- **Compiled source (`arXiv:2109.09548v2`, Section 6, Theorem 6.2, lines 637–646)**:
  States that for any binomial variety `C ⊂ ℙ^n` of type `[(t_1, ε_1), …, (t_s, ε_s)]`,
  `C^{⋆ t} = C` and `t` is the minimal exponent for which this equality holds; line 646 of the
  proof chooses points `P_i ∈ C \ Δ_{n - 1}`.
- **Note**:
  While `C^{⋆ t} = C` holds unconditionally for every binomial variety `C` of type
  `[(t_1, ε_1), …, (t_s, ε_s)]` (even when `C ⊆ Δ_{n - 1}`), minimality of `t` among exponents
  `r ≥ 2` requires `C ⊈ Δ_{n - 1}` (so that the coordinates involved in `X^{I_{j,1}} - ξ_j^{ε_j} X^{I_{j,2}}`
  are not identically zero on `C`). On `ℙ^2(ℂ)`, the point variety
  `C = Z(x_0 - x_1, x_0 + x_1) = {[0 : 0 : 1]} ⊆ Δ_1` has vanishing ideal generated by
  `x_0 - 1^1 x_1` (`t_1 = 2, ε_1 = 1`) and `x_0 - (-1)^1 x_1` (`t_2 = 3, ε_2 = 1`), giving
  `binomialTypeLcm = lcm(1, 2) = 2` (`t = 3`), yet `C^{⋆ 2} = C` with `2 < 3`.
- **Lean counterexample**:
  `Papers.arxiv_2109_09548.counterexample_thmidemv_minimality_in_coordHyperplaneUnion_complex`
  (`Papers/arxiv_2109_09548/VarietyPowers.lean`).
- **Amended Lean theorems**:
  - `Papers.arxiv_2109_09548.hadamardPow_eq_self_of_isBinomialVarietyOfType` (unconditional `C^{⋆ t} = C`);
  - `Papers.arxiv_2109_09548.le_of_hadamardPow_eq_self_of_isBinomialVarietyOfType` and
    `Papers.arxiv_2109_09548.hadamardPow_eq_self_and_minimal_of_isBinomialVarietyOfType` (minimality for
    `2 ≤ r` under `¬ C ⊆ coordHyperplaneUnion`).

## Source & Attribution

- **Title**: Hadamard products of hypersurfaces
- **Authors**: Cristiano Bocci and Enrico Carlini
- **Copyright**: Copyright © 2021 Cristiano Bocci and Enrico Carlini, retained under the Creative
  Commons Attribution 4.0 International license.
- **Source**: [https://arxiv.org/abs/2109.09548](https://arxiv.org/abs/2109.09548)
  (`arXiv:2109.09548v2`; published in *Journal of Pure and Applied Algebra* 226 (2022), no. 11,
  107078, DOI: [https://doi.org/10.1016/j.jpaa.2022.107078](https://doi.org/10.1016/j.jpaa.2022.107078))
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (full legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is provided without warranties of any kind as
  set forth in Section 5 of `CC BY 4.0`
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 files under `Papers/arxiv_2109_09548/`
  and the accompanying `README.md` constitute an
  AI-generated formalization adapted from `arXiv:2109.09548v2` by translating the mathematical
  definitions, statements, and proofs into Lean 4 (generalizing ground-field assumptions from `ℂ`
  to arbitrary fields or algebraically closed fields where mathematically valid, and recording
  minor statement repairs with counterexamples in `## Formalization Notes`). No endorsement by or affiliation
  with Cristiano Bocci, Enrico Carlini, or any publisher is implied.

## Mathematical Scope & Module Mapping

Projective varieties are modeled on `ℙ K (Fin (n + 1) → K)` equipped with the classical projective
Zariski topology `Projectivization.projZariskiTopology`, projective vanishing ideal
`Projectivization.projVanishingIdeal`, homogeneous hypersurface loci
`MvPolynomial.hypersurfaceLocus`, and projective Krull dimension `Projectivization.projDim` from
`PaperLib.AlgebraicGeometry.Variety.ProjectiveZariski`, together with minimal Gröbner bases from
`PaperLib.RingTheory.Groebner.MinimalBasis`. All declarations in this formalization live inside
`namespace Papers.arxiv_2109_09548`.

| Paper section (`arXiv:2109.09548v2`) | Lean module | Main formalized results |
|:--- |:--- |:--- |
| Section 1 (Proposition 1.1, `\label{Oneto}`) | `Papers/arxiv_2109_09548/VarietyPowers.lean` | `hadamardPow_two_zeroLocus_monomial_sub`, `hadamardPow_two_of_projVanishingIdeal_span_monomial_sub` |
| Section 2 (`\label{basic}`) | `Papers/arxiv_2109_09548/Defs.lean` | `coordHyperplane`, `coordStratum`, strict chain `Δ_0 ⊂ … ⊂ Δ_n`, `HadamardDefined`, `hadamardPt`, `hadamardProd`, `hadamardPow`, irreducibility preservation, emptiness witness, `projDim_hadamardProd_le`, `projDim_hadamardPow_le` |
| Section 3 (`\label{preliminary}`) | `Papers/arxiv_2109_09548/Preliminaries.lean` | `normCoord`, `invPt`, `divPt`, `hadamardTransform`, Lemmas 3.2–3.4 (`\label{polylem1}`–`\label{polylem3}`), Theorem 3.5 (`\label{ThmGens}`), Remark 3.6 (minimal Gröbner bases) |
| Section 4 (`\label{prodhyper}`) | `Papers/arxiv_2109_09548/HypersurfaceProducts.lean` | Lemma 4.1 (`\label{casibuffi}`), `IsBinomialHypersurface`, Remarks 4.3–4.4 (`\label{puntidelta}`), Proposition 4.5 (`\label{2bin}`), Remark 4.6, Proposition 4.7 (`\label{getbin}`) |
| Section 5 (`\label{powhyper}`) | `Papers/arxiv_2109_09548/HypersurfacePowers.lean` | Lemma 5.1 (coordinate hyperplane unions with multiplicities), `IsBinomialHypersurfaceOfType`, Propositions 5.3–5.5 (`\label{propidem1}` and converses), Example 5.6 (`binomialSixFamily`, `example_six_family_complex`) |
| Section 6 (`\label{powvar}`) | `Papers/arxiv_2109_09548/VarietyPowers.lean` | `IsBinomialVarietyOfType`, `binomialTypeLcm`, Theorem 6.2 (`\label{thmidemv}`), skew-line witness `exists_skew_line_isBinomialVarietyOfType_complex` |

See `## Formalization Notes` for four minor statement discrepancies in `arXiv:2109.09548v2` and
their corresponding counterexamples in `ℙ^2(ℂ)`.
