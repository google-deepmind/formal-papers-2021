# Formalization of `arXiv:2108.05657v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Zhi Gu, Zhengchun Zhou, Avik Ranjan Adhikary,
Yanghe Feng, and Pingzhi Fan, *"New Constructions of Golay Complementary Pair/Array with Large
Zero Correlation Zone"* (`arXiv:2108.05657v2`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *New Constructions of Golay Complementary Pair/Array with Large Zero Correlation Zone*
- **Author(s)**: Zhi Gu, Zhengchun Zhou, Avik Ranjan Adhikary, Yanghe Feng, Pingzhi Fan
- **Copyright**: Copyright © 2021 Zhi Gu, Zhengchun Zhou, Avik Ranjan Adhikary, Yanghe Feng, Pingzhi Fan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.05657 (`arXiv:2108.05657v2`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, properties, lemmas, constructions, theorems, and
worked examples in `GCAP_Gu_Zhi_Avik_zhou.tex` (`arXiv:2108.05657v2`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Two-dimensional aperiodic and periodic correlations, GCAPs, mates, and ZCZs**
  (`PaperLib.InformationTheory.GolayComplementary.ArrayPair`,
  `PaperLib.InformationTheory.ComplementaryCode.Basic`, and `Papers.arxiv_2108_05657.SeqZCZ`):
  2D periodic and aperiodic cross-correlation and autocorrelation (Definitions 1–2),
  conjugate-reflection symmetry (Property 1), Golay complementary array pairs (Definition 3),
  Golay array mates and the canonical reverse-conjugate mate
  $(\overleftarrow{\mathcal{B}^*}, -\overleftarrow{\mathcal{A}^*})$ (Definition 4 and Lemma 1),
  and $(L_1 \times L_2, Z_{\min})$-GCAPs with their $L_1 = 1$ one-dimensional reductions
  (Definition 5).
- **Horizontal $s_1 \times 4s_2$ GCAP construction and Lemma 2**
  (`Papers.arxiv_2108_05657.Defs` and `Papers.arxiv_2108_05657.HorizGCAP`):
  shows via 2D discrete Fourier orthogonality that every Golay array mate $(\mathcal{C}, \mathcal{D})$
  of $(\mathcal{A}, \mathcal{B})$ satisfies $C_{\mathcal{C}} = C_{\mathcal{B}}$,
  $C_{\mathcal{D}} = C_{\mathcal{A}}$, and $C_{\mathcal{A}, \mathcal{B}} + C_{\mathcal{C}, \mathcal{D}} = 0$,
  and proves Lemma 2 (``) for
  $\mathcal{P} = [x_1\mathcal{A}, x_2\mathcal{B}, x_3\mathcal{A}, x_4\mathcal{B}]$,
  $\mathcal{Q} = [x_1\mathcal{C}, x_2\mathcal{D}, x_3\mathcal{C}, x_4\mathcal{D}]$ with
  $x_1, x_2, x_3, x_4 \in \{+1, -1\}$ and $x_1 x_2 + x_3 x_4 = 0$.
- **Length-$4N$ GCPs with $Z_{\min} = N + 1$ (Construction 1 and Theorem 1)**
  (`Papers.arxiv_2108_05657.SeqZCZ`): proves Theorem 1 and the exact zero-zone correlation
  formulas $R_{\mathbf{p}}(\tau) = 2(C_{\mathbf{a}}(\tau) + C_{\mathbf{b}}(\tau))$ and
  $R_{\mathbf{p}, \mathbf{q}}(\tau) = 2(C_{\mathbf{a}, \mathbf{c}}(\tau) + C_{\mathbf{b}, \mathbf{d}}(\tau))$
  for $0 \le \tau \le N$.
- **Two-dimensional GCAPs with large ZCZ (Constructions 2–3 and Theorems 2–3)**
  (`Papers.arxiv_2108_05657.HorizZCZ` and `Papers.arxiv_2108_05657.BlockGCAP`): proves
  Theorem 2 (``) giving rectangular ZCZ $s_1 \times (s_2 + 1)$ for size
  $s_1 \times 4s_2$, and Theorem 3 giving rectangular ZCZ $(s_1 + 1) \times (s_2 + 1)$ for the
  $4 \times 4$ block array pair of size $4s_1 \times 4s_2$.
- **Worked examples** (`Papers.arxiv_2108_05657.Examples`): verifies Examples 1–4, producing
  binary $(40, 11)$-GCP, quadriphase $(12, 4)$-GCP (with all 12 periodic correlation entries),
  quaternary $(2 \times 12, 2 \times 4)$-GCAP, and quaternary $(8 \times 12, 3 \times 4)$-GCAP
  instances.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2108_05657.lean` | Root umbrella importing all paper modules |
| `Papers/arxiv_2108_05657/Defs.lean` | Binary signs `{+1, -1}`, 1D Golay mates, and Constructions 1–3 |
| `Papers/arxiv_2108_05657/HorizGCAP.lean` | 2D DFT mate identities, Lemma 2 (``), and row-block mate preservation |
| `Papers/arxiv_2108_05657/HorizZCZ.lean` | Periodic-to-aperiodic splitting and Theorem 2 (``) |
| `Papers/arxiv_2108_05657/SeqZCZ.lean` | 1D periodic correlation reduction and Theorem 1 (`(4N, N + 1)`-GCP) |
| `Papers/arxiv_2108_05657/BlockGCAP.lean` | Theorem 3 (`(4s₁ × 4s₂)` block GCAP with ZCZ `(s₁ + 1) × (s₂ + 1)`) |
| `Papers/arxiv_2108_05657/Examples.lean` | Worked binary and quaternary Examples 1–4 |
| `PaperLib/InformationTheory/GolayComplementary/ArrayPair.lean` | General 2D aperiodic correlation, GCAPs, array mates, and ZCZ predicates |
