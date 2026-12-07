# Difference sets disjoint from a subgroup II: groups of order $4p^2$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Stephen P. Humphries and Nathan L. Nicholson,
*"Difference sets disjoint from a subgroup II: groups of order $4p^2$"* (`arXiv:2103.09892v1`).

## Formalization Notes

The following discrepancies were found between the compiled LaTeX source of Humphries and
Nicholson, *"Difference sets disjoint from a subgroup II: groups of order $4p^2$"*
(`arXiv:2103.09892v1`, `main.tex`), and the mathematical statements
verified in Lean 4.

### 1. Missing nontriviality hypothesis in Theorem 1.1(i) (`main.tex:108-111`)

- **Source statement (`arXiv:2103.09892v1`, `main.tex:91-98, 108-111`)**: Theorem 1.1(i) states
  that for any $(v, k, \lambda)$-DRAD difference set group $G$ with subgroup $H$ and difference set
  $D$, one has $u = h \ge 4$ is even, $v = |G| = h^2$, $\lambda = \frac{1}{4} h(h - 2)$, and
  $k = \frac{1}{2} h(h - 1)$, where the preceding definition (`main.tex:91-98`) imposes $1 \ne H \triangleleft G$, $D \cap D^{-1} = \emptyset$, and $G \setminus (D \cup D^{-1}) = H$ without a nontriviality bound $k > 1$ (or equivalently $v > 4$ or $\lambda > 0$).
- **Counterexample (`Defs.lean`)**: In `G = Multiplicative (ZMod 4)` ($\mathcal{C}_4$), taking
  $H = \{1, z^2\}$ (`Finset.dradZModFourSubgroup`, with $1 \ne H \triangleleft G$, $H \ne G$,
  $|H| = 2$) and $D = \{z\}$ (`Finset.dradZModFourDiffSet`, $D \subset G$, $|D| = 1$) satisfies all
  defining conditions of a $(4, 1, 0)$-DRAD difference set in `main.tex:91-98`, while
  $u = h = 2 < 4$. This is formalized in `Papers.arxiv_2103_09892.thm1_singleton_counterexample_card_two`
  (backed by `Finset.isDradDifferenceSet_dradZModFourDiffSet`).
- **Amended formalization**: `Papers.arxiv_2103_09892.drad_structure_params` establishes
  $u = h \ge 2$ (alongside all parameter identities) without extra hypotheses, while
  `Papers.arxiv_2103_09892.drad_four_le_card_subgroup_of_one_lt_card` recovers $u = h \ge 4$
  under the intended nontriviality hypothesis `1 < k`. Whenever $|G| = 4p^2$ for a prime $p$,
  $h = 2p \ge 4$ holds automatically (`Papers.arxiv_2103_09892.drad_four_mul_prime_sq_params`).

### 2. Normal-form inverse formulas for $G_{15}$ (`main.tex:380-381`)

- **Source formulas (`arXiv:2103.09892v1`, `main.tex:380-381`)**: Under the presentation
  $G_{15} = \langle x, y, z \mid x^p, y^p, (x, y), z^4, x^z = x^{-1}, y^z = y^f \rangle$ with
  $f^2 \equiv -1 \pmod{p}$ (`main.tex:316`), `main.tex:380-381` prints the normal-form inverse
  identities:
  - $(x^i y^j z^2)^{-1} = x^i y^{-j} z^2$,
  - $(x^i y^j z)^{-1} = x^{-i} y^{-fj} z^3$,
  - $(x^i y^j z^3)^{-1} = x^{-i} y^{fj} z$.
  Because $z^{-1} x z = x^{-1}$ gives $z^{-2} x z^2 = x$ and $z^{-3} x z^3 = x^{-1}$, and
  $z^{-1} y z = y^f$ gives $z^{-2} y z^2 = y^{-1}$ and $z^{-3} y z^3 = y^{-f}$, the sign of the
  $x$-exponent is reversed in all three displayed formulas while the sign of the $y$-exponent is
  reversed only in the first formula $(x^i y^j z^2)^{-1}$ (the $y$-exponents $-fj$ and $fj$ in the
  second and third formulas are unchanged): the exact normal-form inverses are
  $(x^i y^j z^2)^{-1} = x^{-i} y^j z^2$, $(x^i y^j z)^{-1} = x^i y^{-fj} z^3$, and
  $(x^i y^j z^3)^{-1} = x^i y^{fj} z$.
- **Counterexample (`Sec4_G15SetupAndDual.lean`)**: At $p = 5$, $f = 2$ ($2^2 + 1 \equiv 0 \pmod 5$),
  $i = 1$, $j = 1$ in `PaperLib.Combinatorics.MenonDifferenceSet.IiamsG15 5 2`, all three inverse formulas displayed at
  `main.tex:380-381` have counterexamples formalized in `Papers.arxiv_2103_09892.g15_inv_errata_counterexample_p5_f2`.
- **Amended formalization**: `g15Elem_inv_zero`, `g15Elem_inv_one`, `g15Elem_inv_two`, and
  `g15Elem_inv_three` in `Sec4_G15SetupAndDual.lean` prove the exact normal-form inverses and are
  used throughout Section 4 (`Sec4_G15SetupAndDual.lean` and `Sec4_G15CosetSums.lean`).

## Source & Attribution

- **Title**: *Difference sets disjoint from a subgroup II: groups of order $4p^2$*
- **Author(s)**: Stephen P. Humphries, Nathan L. Nicholson
- **Copyright**: Copyright © 2021 Stephen P. Humphries, Nathan L. Nicholson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.09892 (`arXiv:2103.09892v1`, submitted 2021-03-17); published version (2021-06-26): DOI https://doi.org/10.1007/s00373-021-02355-0 (*Graphs and Combinatorics*)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

- **Source version**: compiled LaTeX up to `\end{document}` (`main.tex:1-1012`) in `arXiv:2103.09892v1` (submitted 2021-03-17; lines after `\end{document}` are excluded).
- **Axiom disclosure**:
  - Every result in this formalization — including Section 1 (`Defs.lean`, including `iiams_menon_classification`), Section 2 (`Sec2_InvolutionCases.lean` for $G_4, G_{13}, G_{16}$), Section 3 (`Sec3_CharacterCases.lean` for Lemma 3.1, cyclotomic lemmas, $G_{11}$ for all odd primes, and $G_{14}$), Section 4 (`Sec4_G15SetupAndDual.lean` and `Sec4_G15CosetSums.lean` for $G_{15}$), the $p = 3$ ($|G| = 36$) theorem (`PrimeThree.lean`), and the general nonexistence theorems in `MainTheorem.lean` — is proved solely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms.
- **Formalization notes**:
  - The main nonexistence theorem (Theorem 1.2, `main.tex:122-124`) covers every odd prime $p$, including $p = 3$ ($|G| = 36$). Because Iiams' classification (Theorem 2.1, `main.tex:147`) assumes $p \ge 5$ and `main.tex:873` deduces the main theorem from that classification, `PrimeThree.lean` supplies a complete self-contained proof for $p = 3$ via Sylow 3-subgroup normality and reduction to $G_{11}(3)$ or abelian/inversion-extension obstructions.
  - Two compiled statement/formula discrepancies in `arXiv:2103.09892v1` (`main.tex:108-111` omitting $k > 1$ in Theorem 1.1(i), and `main.tex:380-381` inverse formulas in $G_{15}$) are documented with compiling counterexamples and amended statements in `## Formalization Notes`. In addition, intermediate display steps in the proof of Corollary 4.5 (`main.tex:825, 838, 861`) omit or shift exponents in intermediate lines before concluding $Z_4 + Z_5 + Z_6 = 0$; `Sec4_G15CosetSums.lean` establishes Proposition 4.4, Corollary 4.5, and Theorem 4.1 cleanly as stated.

## Module Inventory

### Paper Modules (`Papers.arxiv_2103_09892`)

- [`Defs.lean`](Papers/arxiv_2103_09892/Defs.lean): group-algebra difference-set and DRAD identities, Theorem 1.1, nontriviality bound $h \ge 4$ for $k > 1$ alongside the $\mathcal{C}_4$ singleton witness, specialization to $|G| = 4p^2$, and Iiams' classification (Theorem 2.1).
- [`Sec2_InvolutionCases.lean`](Papers/arxiv_2103_09892/Sec2_InvolutionCases.lean): Section 2 involution-subgroup eliminations for $G_4(p, f)$, $G_{13}(p)$, and $G_{16}(p, f)$.
- [`Sec3_CharacterCases.lean`](Papers/arxiv_2103_09892/Sec3_CharacterCases.lean): Section 3 linear-character obstruction (Lemma 3.1), cyclotomic rational-independence and $i \notin \mathbb{Q}(\zeta_p)$ lemmas, normal-subgroup classification of $G_{11}(p)$, and eliminations of $G_{11}(p)$ (every odd prime $p$) and $G_{14}(p, f)$.
- [`Sec4_G15SetupAndDual.lean`](Papers/arxiv_2103_09892/Sec4_G15SetupAndDual.lean): Section 4 part 1 normal form for $G_{15}(p, f)$, true normal-form inverse formulas with the $p = 5, f = 2$ counterexample, subgroup characterization $H = \langle y, z^2 \rangle$, rings $\mathbb{Z}[\varepsilon_g]/\mathcal{I}$ and $\mathbb{Z}[\varepsilon_g]/\mathcal{E}$, dual-pairing evaluation of $Z_1, Z_2, Z_3$ (Lemma 4.2), and orbit-sum identities for $\Sigma_{\mathcal{Y}}$ (Lemma 4.3).
- [`Sec4_G15CosetSums.lean`](Papers/arxiv_2103_09892/Sec4_G15CosetSums.lean): Section 4 part 2 congruence $p \equiv 1 \pmod 4$, orbit-sum formulas for $Z_4, Z_5, Z_6$ (Proposition 4.4), cancellation $Z_4 + Z_5 + Z_6 = 0$ (Corollary 4.5), total coset sum (Theorem 4.1), and DRAD nonexistence for $G_{15}(p, f)$.
- [`PrimeThree.lean`](Papers/arxiv_2103_09892/PrimeThree.lean): unconditional elimination of all groups of order $36 = 4 \cdot 3^2$ via Sylow 3-subgroup normality, involution-eigenspace decomposition, and reduction to $G_{11}(3)$ or abelian / inversion-extension obstructions.
- [`MainTheorem.lean`](Papers/arxiv_2103_09892/MainTheorem.lean): Theorem 1.2 for all odd primes $p$, canonical Menon-parameter specialization, order-16 sharpness witness ($p = 2$), and non-vacuity checks at $p = 3$ and $p = 5$.

### Canonical Upstream Modules (`PaperLib.Combinatorics.*`)

- `PaperLib.Combinatorics.DifferenceSet.Defs`: `Finset.mulDiffCount` and `Finset.IsMulDifferenceSet`.
- `PaperLib.Combinatorics.MenonDifferenceSet.Defs`: `Finset.IsMenonDifferenceSet` and `Finset.IsAddMenonDifferenceSet`.
- `PaperLib.Combinatorics.MenonDifferenceSet.Drad`: `Finset.IsDradDifferenceSet`, `Group.IsDradGroup`, general DRAD structure theory, character obstruction, abelian 2-group theorem, abelian inversion-extension obstruction, and order-4 / order-16 DRAD examples.
- `PaperLib.Combinatorics.MenonDifferenceSet.PresentedGroups`: group presentations and universal lifting APIs for `PaperLib.Combinatorics.MenonDifferenceSet.IiamsG4`, `IiamsG11`, `IiamsG13`, `IiamsG14`, `IiamsG15`, and `IiamsG16`.
- `PaperLib.Combinatorics.MenonDifferenceSet.IiamsModels`: semidirect-product models, finite cardinalities $4p^2$, and involution-closure sizes.
- `PaperLib.Combinatorics.MenonDifferenceSet.IiamsPillar`: the McFarland–Iiams classification `Finset.IsMenonDifferenceSet.iiams_classification_four_mul_prime_sq` together with sharpness examples and corollaries, proved under standard Lean axioms.
