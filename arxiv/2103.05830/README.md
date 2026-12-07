# Three Supercongruences for Apéry Numbers or Franel Numbers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yong Zhang, *Three supercongruences for Apéry numbers or Franel numbers* (`arXiv:2103.05830`), establishing three Dwork-type supercongruences conjectured by Z.-W. Sun for the Apéry numbers $A_n = \sum_{k=0}^n \binom{n+k}{2k}^2 \binom{2k}{k}^2$ and Franel numbers $f_n = \sum_{k=0}^n \binom{n}{k}^3$.

## Formalization Notes

None.

All compiled theorem, lemma, and identity statements in Yong Zhang, *Three supercongruences for Apéry numbers or Franel numbers* (`arXiv:2103.05830`, `main.tex`), hold as stated under their stated hypotheses.

## Source & Attribution

- **Title**: *Three supercongruences for Apéry numbers or Franel numbers*
- **Author(s)**: Yong Zhang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2103.05830 (`arXiv:2103.05830v1`); arXiv math.NT (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, auxiliary lemmas, combinatorial identities, and main supercongruences in `arXiv:2103.05830` are formalized and proved under standard Lean axioms inside `namespace Papers.arxiv_2103_05830`.

## Main Results

1. **Theorem 1.1, First Supercongruence (`apery_linear_supercongruence`)**: for any prime $p \ge 5$ and any positive integer $n \ge 1$,
   $$\frac{1}{n}\left(\sum_{k=0}^{pn-1}(2k+1)A_k - p\sum_{k=0}^{n-1}(2k+1)A_k\right) \equiv 0 \pmod{p^{4+3\nu_p(n)}}.$$
2. **Theorem 1.1, Second Supercongruence (`apery_cubic_supercongruence`)**: for any prime $p \ge 5$ and any positive integer $n \ge 1$,
   $$\frac{1}{n^3}\left(\sum_{k=0}^{pn-1}(2k+1)^3 A_k - p^3\sum_{k=0}^{n-1}(2k+1)^3 A_k\right) \equiv 0 \pmod{p^{6+3\nu_p(n)}}.$$
3. **Theorem 1.2 (`franel_supercongruence`)**: for any prime $p$ and any positive integer $n \ge 1$,
   $$\frac{1}{n^3}\left(\sum_{k=0}^{pn-1}(3k+2)(-1)^k f_k - p^2\sum_{k=0}^{n-1}(3k+2)(-1)^k f_k\right) \equiv 0 \pmod{p^3}.$$

## Module Structure

| Source Section | Lean Module | Contents |
|:--- |:--- |:--- |
| Section 1 & Section 3 identities | `Papers/arxiv-2103.05830/Sequences.lean` | Definitions of $A_n$, $A_n(x)$, $f_n$; Bernoulli recurrence; Dwork-type congruence predicate; telescoping identities of Z.-W. Sun (eq. (3.1)), Guo--Zeng (eq. (3.15)), and Guo (eq. (3.25)). |
| Section 2 & Section 3 harmonic/binomial tools | `Papers/arxiv-2103.05830/AuxiliaryLemmas.lean` | Prime-power reciprocal sums modulo $p^r$ and $p^{2r}$ (eqs. (2.5)–(2.7), (3.6), (3.20)) and truncated binomial product expansion (eq. (3.3)). |
| Section 2, Lemmas 2.1 & 2.3 | `Papers/arxiv-2103.05830/BinomialCongruences.lean` | Iverson bracket, Kronecker delta, Beukers's congruence (Lemma 2.1, eq. (2.1)), and Osburn--Sahu--Straub power-sum congruences (Lemma 2.3, eqs. (2.3)–(2.4)). |
| Section 2, Lemma 2.2 prerequisites | `Papers/arxiv-2103.05830/NewtonSymmetricCongruence.lean` | Prime-power block decomposition, Newton's identity, and higher-order elementary symmetric sum congruences. |
| Section 2, Lemma 2.2 | `Papers/arxiv-2103.05830/JacobsthalCongruence.lean` | Jacobsthal--Gessel--Granville--Straub binomial quotient congruence (Lemma 2.2, eq. (2.2)). |
| Section 1 & Section 3, Theorem 1.2 | `Papers/arxiv-2103.05830/FranelSupercongruences.lean` | Proof of Theorem 1.2 (eq. (1.5)), `ZMod` formulation, and concrete evaluations at $(p, n) \in \{(2, 1), (3, 2), (5, 1)\}$. |
| Section 3, Theorem 1.1 shared steps | `Papers/arxiv-2103.05830/AperyBinomialStep.lean` | Squared binomial step congruences and prime-power centered/endpoint index divisibility (`halfIdx`, `predIdx`). |
| Section 1 & Section 3, Theorem 1.1, eq. (1.3) | `Papers/arxiv-2103.05830/AperyLinearSupercongruence.lean` | Proof of the first Apéry supercongruence (eq. (1.3)), `ZMod` formulation, $n = 1$ corollary, and evaluations at $(p, n) \in \{(5, 1), (5, 5)\}$. |
| Section 1 & Section 3, Theorem 1.1, eq. (1.4) | `Papers/arxiv-2103.05830/AperyCubicSupercongruence.lean` | Proof of the second Apéry supercongruence (eq. (1.4)), `ZMod` formulation, $n = 1$ corollary (eq. (1.2)), and evaluations at $(p, n) \in \{(5, 1), (5, 5)\}$. |
| Top-level export | `Papers/arxiv-2103.05830.lean` | Re-exports all modules of the formalization. |
