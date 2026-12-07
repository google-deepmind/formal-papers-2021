# A note on some properties of the $\lambda$-Polynomial (`arXiv:2110.05194v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David Bodiu, *A note on some properties of the $\lambda$-Polynomial* (`arXiv:2110.05194v2`, 2021).

## Formalization Notes

Formalization notes for David Bodiu, *A note on some properties of the $\lambda$-Polynomial* (`arXiv:2110.05194v2`).

None.

## Source & Attribution

- **Title**: *A note on some properties of the $\lambda$-Polynomial*
- **Author(s)**: David Bodiu
- **Copyright**: Copyright © 2021 David Bodiu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.05194 (`arXiv:2110.05194v2`); arXiv math.GM (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, corollary, and remark in `sample.tex` (lines 1–235, `arXiv:2110.05194v2`)—including the cited Gauss lemma on unique $m$-th roots in $\mathbb{Z}/p\mathbb{Z}$ when $\gcd(m, p - 1) = 1$—is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Source items | Summary |
|:--- |:--- |:--- |
| `Papers.arxiv_2110_05194.Preliminary` | Lemma 1.1, Lemma 1.2, Corollary 1.3 | Non-divisibility of $a + b$ when $d \mid a$ and $d \nmid b$, coprimality of $ab$ and $a + b$, and coprimality of $(ab)^{m_1}$ and $(a + b)^{m_2}$. |
| `Papers.arxiv_2110_05194.LambdaPoly` | Definition 2.1, Lemma 2.2, Remark 2.3, Lemmas 2.4–2.5, Corollaries 2.6–2.7, Lemma 2.8, Propositions 2.9–2.10 | Definition and piecewise formula for $\lambda_n(a, b) = \sum_{i=0}^{n-1} (-1)^i a^{n-1-i} b^i$, identity $(a + b)\lambda_n(a, b) = a^n + b^n$, non-negativity and strict positivity, symmetry, homogeneity, sign symmetries, coprimality with $a$ and $b$, common divisors of $a + b$ and $\lambda_n(a, b)$ dividing $n$, and $n \mid (a + b) \iff n \mid \lambda_n(a, b)$ for odd prime $n$. |
| `Papers.arxiv_2110_05194.PrimeDivisors` | Lemma 2.11, Theorem 2.12, Remark 2.13, Corollaries 2.14–2.16, Lemma 2.17 | Unique $m$-th roots in $\mathbb{Z}/p\mathbb{Z}$, $p \equiv 1 \pmod n$ and $p > n$ for prime divisors $p \neq n$ of $\lambda_n(a, b)$ when $\gcd(a, b) = 1$, non-coprime prime-power cluster decomposition, oddness of $\lambda_n(a, b)$, and $\lambda_n(a, b) \equiv 1 \pmod n$ whenever $n \nmid \lambda_n(a, b)$. |
| `Papers.arxiv_2110_05194` | All items | Root module re-exporting all three submodules. |
