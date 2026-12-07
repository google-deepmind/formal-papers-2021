# $q$-ary Propelinear Perfect Codes from the Regular Subgroups of $\mathrm{GA}(r, q)$ and Their Ranks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization (under standard Lean
axioms: `propext`, `Classical.choice`, `Quot.sound`) of Ivan Mogilnykh's paper *"q-ary propelinear
perfect codes from the regular subgroups of the GA(r,q) and their ranks"* (`arXiv:2112.08659v1`).

## Formalization Notes

The notes below record a typographical statement discrepancy identified while formalizing Ivan
Mogilnykh, *"q-ary propelinear perfect codes from the regular subgroups of the GA(r,q) and their
ranks"*, `arXiv:2112.08659v1` (`main.tex`, submitted 2021-12-16).

### 1. Upper-Right Shear Entry in Equation  (Section 6, Example 1)

- **Source location (`arXiv:2112.08659v1`)**: Section 6, Example 1, equation `(14)` (`main.tex`, lines 416–426, and repeated on lines 438–448).
- **Note**: Under the standing assumptions of Example 1 ($q \ge 3$ prime),
  the generators in $\mathrm{GA}(2, q)$ are defined on lines 407–412 by
  $$g = \left(\binom{1}{0}, I_2\right), \qquad h = \left(\binom{0}{1}, \begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix}\right).$$
  Equation  (lines 416–426, and again on lines 438–442) writes the power product as
  $$g^i h^j = \left(\binom{i}{0}, I_2\right)\left(\binom{j(j-1)}{j}, \begin{pmatrix} 1 & 2i \\ 0 & 1 \end{pmatrix}\right) = \left(\binom{i + j(j-1)}{j}, \begin{pmatrix} 1 & 2i \\ 0 & 1 \end{pmatrix}\right),$$
  and lines 443–447 correspondingly write the linear matrix of $h^i g^j$ with upper-right entry
  $2j$. Because $g$ has identity linear matrix $I_2$ and $h$ has upper-triangular shear matrix
  $\binom{1\ 2}{0\ 1}$, raising $h$ to the $j$-th power produces upper-right entry $2j$ rather than
  $2i$ (and $h^i g^j$ has upper-right entry $2i$ rather than $2j$).
- **Compiling Lean counterexample on genuine carriers**:
  `Papers.arxiv_2112_08659.exampleG_pow_mul_exampleH_pow_linearMat_ne_two_mul_i`
  (`Papers/arxiv_2112_08659/InfiniteSeries.lean`) verifies over $\mathbb{Z}_q$ for every prime
  $q \ge 3$ that at $(i, j) = (0, 1)$, entry $(0, 1)$ of the linear matrix of $g^0 h^1 = h$ in
  `GeneralAffineGroup 2 (ZMod q)` equals $2 \ne 0 = 2 \cdot 0$.
- **Amended statement and downstream impact**:
  `Papers.arxiv_2112_08659.exampleG_pow_mul_exampleH_pow` and
  `Papers.arxiv_2112_08659.exampleH_pow_mul_exampleG_pow`
  (`Papers/arxiv_2112_08659/InfiniteSeries.lean`) prove the exact identities
  $$g^i h^j = \left(\binom{i + j(j-1)}{j}, \begin{pmatrix} 1 & 2j \\ 0 & 1 \end{pmatrix}\right), \qquad h^i g^j = \left(\binom{j + i(i-1)}{i}, \begin{pmatrix} 1 & 2i \\ 0 & 1 \end{pmatrix}\right)$$
  for all $i, j \in \mathbb{N}$ (and for all $i, j \in \mathbb{Z}$ in
  `Papers.arxiv_2112_08659.exampleG_zpow_mul_exampleH_zpow`). Because the translation vector
  $\binom{i + j(j-1)}{j}$ in  is unaffected, all downstream formulas in Section 6 —
  including $\tau\binom{i + j(j-1)}{j} = \binom{j + i(i-1)}{i}$, the evaluations in
  , $\mathrm{distension}(\tau) = 2$, and the main infinite-series theorem — hold
  as stated.

## Source & Attribution

- **Title**: *q-ary propelinear perfect codes from the regular subgroups of the GA(r,q) and their
  ranks*
- **Author**: Ivan Mogilnykh (Sobolev Institute of Mathematics)
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain by the author under the
  CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (acknowledging support from the Russian
  Science Foundation under grant 22-21-00135, https://rscf.ru/en/project/22-21-00135/).
- **Source**: https://arxiv.org/abs/2112.08659 — formalized version: `arXiv:2112.08659v1`
  (submitted 2021-12-16, `math.CO`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication —
  https://creativecommons.org/publicdomain/zero/1.0/ (legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 4(b) of the CC0 1.0 Universal legal code
  (https://creativecommons.org/publicdomain/zero/1.0/legalcode), the original work is provided
  "as-is", without warranties or conditions of any kind, express or implied.
- **Modifications / Adaptation & Non-Endorsement Notice**: The Lean 4 modules in
  `Papers/arxiv_2112_08659.lean` and `Papers/arxiv_2112_08659/*.lean`, together with this
  `README.md`, are an AI-generated formalization adapted from `arXiv:2112.08659v1`
  that translates the paper's definitions, statements, and proofs into Lean 4 and supplies complete
  proofs for results stated without proof in the preprint. No endorsement by, or affiliation with,
  Ivan Mogilnykh or the Russian Science Foundation is implied.

## Mathematical Scope & Foundations

All definitions, propositions, lemmas, theorems, and examples of `arXiv:2112.08659v1` are
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside the
`Papers.arxiv_2112_08659` namespace, without custom axioms, external megatheorems, or
conditional open-conjecture assumptions:

- **Canonical carriers**: Hamming automorphisms are modeled as graph automorphisms
  `SimpleGraph.hammingGraph ι α ≃g SimpleGraph.hammingGraph ι α` (`HammingAut ι α`); projective
  Hamming coordinates use `Projectivization F (Fin r → F)`; $1$-perfect codes use
  `TauCeti.IsPerfectCode C 1`; dual codes use `Submodule.euclideanDual`; and the general affine
  group $\mathrm{GA}(r, F)$ is equipped with an explicit multiplicative isomorphism
  `GeneralAffineGroup.toAffineEquivMulEquiv` to `(Fin r → F) ≃ᵃ[F] (Fin r → F)`.
- **Complete proofs of unproved statements in the preprint**:
  - **Theorem 2 (Section 3.2)**: `arXiv:2112.08659v1` states without proof that when $\tau$ is
    induced by an automorphism $T$ of a regular subgroup $G \le \mathrm{GA}(r, q)$, the Mollard
    code $S_\tau$ is propelinear. `Propelinear.lean` constructs the $\mathrm{GL}(r, F)$ monomial
    action `glProjMonomialHom` on projective coordinates, couples it with the affine coordinate
    action `gaAffinePermHom` via `mollardShiftAut`, and proves regularity inside $\mathrm{Aut}(S_\tau)$
    (`isPropelinear_mollardCode`, `isPropelinear_mollardFinCode`).
  - **Theorem 4 (Section 5)**: `arXiv:2112.08659v1` states without proof that
    $\mathrm{distension}(\tau_1 \mid \tau_2) = \mathrm{distension}(\tau_1) + \mathrm{distension}(\tau_2)$
    for zero-preserving permutations $\tau_1, \tau_2$. `Rank.lean` decomposes the Euclidean dual
    $D^\perp = F \cdot \mathbf{1} \oplus \mathrm{Hom}_F(F^r, F)$, derives the intrinsic formula
    $\mathrm{distension}(\tau) = \dim_F(L + (L \circ \tau)) - r$, and proves exact additivity
    (`distension_iterPerm`).
- **Formalization notes**: One typographical matrix-entry discrepancy in Section 6, Example 1, equation
   (upper-right entry $2i$ vs $2j$ in the linear matrix of $g^i h^j$) is documented
  in `## Formalization Notes` with a compiling counterexample and the amended identity.

## Module Structure & Source Correspondence

The root umbrella `Papers/arxiv_2112_08659.lean` re-exports four modules:

| Module | Paper Sections | Main Formalized Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2112_08659/Defs.lean` | §2, §3.1, §3.2, §4 | Geometric lengths; `wordConcat`, `codeConcat`, `HammingAut`, `codeAut`, `IsRegularAction`, `IsPropelinear` (with linear positive and `asymmetricTripleCode` negative benchmarks), `codeSpan`, `codeRank`; `GeneralAffineGroup`, `translationSubgroup`, `IsRegularSubgroup`, `elemOfVec`, `inducedPerm`; `hammingParityCheck`, `hammingComp`, `hammingCoset`, `affineParityCheck`, `affineComp`, `cosetLeader`, `affineCoset`, `blockHammingParityCheck`, `mollardCode`, `mollardFinCode`, `permAffineComp`, `distension`, and  (`distension_eq_rank_fromRows_sub'`). |
| `Papers/arxiv_2112_08659/Propelinear.lean` | §3.1, §3.2 | Theorem 1: coset and code cardinalities, pairwise Hamming distance $\ge 3$, $1$-perfection (`isPerfectCode_mollardCode`, `isPerfectCode_mollardFinCode`), minimum distance $3$, covering radius $1$. Theorem 2: `projPerm`, `projCocycle`, `glProjMonomialHom`, `gaAffinePermHom`, `mollardShiftAut`, `isPropelinear_mollardCode`, `isPropelinear_and_isPerfectCode_mollardFinCode`. |
| `Papers/arxiv_2112_08659/Rank.lean` | §4, §5 | Proposition 1 & ; zero-sum hyperplane basis, canonical complement `affineCompComplement`, basis sets $B, B', B''$, Lemma 1, Lemma 2, bundled basis `mollardCodeBasis`, Theorem 3 (: `codeRank_mollardCode`, `codeRank_mollardFinCode`); `iterPerm` and Theorem 4 (: `distension_iterPerm`). |
| `Papers/arxiv_2112_08659/InfiniteSeries.lean` | §5, §6 | Proposition 2 (: `tensorSubgroup`, `isRegularSubgroup_tensorSubgroup`, `tensorAut`, `inducedPerm_tensorAut`, `isPropelinear_mollardCode_iterPerm`); Example 1 (`exampleSubgroup` $\simeq \mathbb{Z}_q^2$, non-conjugacy to `translationSubgroup`,  repair + counterexample, , `distension_examplePerm` $= 2$); Theorem 5 (`exists_mollardCode_propelinear_perfect_of_rank`, `exists_propelinear_perfect_code_of_rank`, `exists_nonlinear_propelinear_perfect_code`) and ternary witnesses at length $13$ (ranks $10, 12$) and length $121$ (ranks $116, 118, 120$). |
