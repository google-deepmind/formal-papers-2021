# Minimum Degree of Power Graphs of Finite Nilpotent Groups (`arXiv:2108.06088v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the minimum degree of power graphs of finite nilpotent groups* by Ramesh Prasad Panda, Kamal Lochan Patra, and Binod Kumar Sahoo (`arXiv:2108.06088v1`).

## Formalization Notes

The notes below record factual formalization notes and statement/proof observations encountered when formalizing *On the minimum degree of power graphs of finite nilpotent groups* by Ramesh Prasad Panda, Kamal Lochan Patra, and Binod Kumar Sahoo (`arXiv:2108.06088v1`; DOI: `10.1080/00927872.2022.2098968`).

### 1. Proof-Step Exponent Factorization in Proposition 3.4 (``, `lines 339–341`)

- **Source location**: `main.tex` (`arXiv:2108.06088v1`), Section 3, Proof of Proposition 3.4 (``), `lines 339–341`.
- **Observation**: In the proof of Proposition 3.4, assuming $[r] \setminus \tau_x = \{k\}$, the authors fix a generator $z$ of the unique maximal cyclic subgroup $M$ containing $x$ ($|M| = p_1^{\gamma_1}\cdots p_r^{\gamma_r}$ with $\gamma_k = \alpha_k$) and pick $1 < m < |M|$ with $z^m = x$. Because $x_k = e$, $p_k^{\alpha_k} \mid m$. The proof then writes
  $$m = a p_1^{\eta_1}\cdots p_{k-1}^{\eta_{k-1}}p_k^{\alpha_k}p_{k+1}^{\eta_{k+1}}\cdots p_r^{\eta_r}$$
  with $0 \le \eta_i < \gamma_i$ for $i \in [r] \setminus \{k\}$ and "$a$ is a positive integer relatively prime to $p_i$ for every $i \in [r]$". Whenever $p_k^{\alpha_k + 1} \mid m$, factoring out $p_k^{\alpha_k}$ leaves a factor of $p_k$ inside $a$, so $a$ is not coprime to $p_k$ (and $y := z^a$ fails to generate $M$).
- **Concrete counterexample**: Let $G = \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$ (`Multiplicative (ZMod 2 × ZMod 3 × ZMod 3)`), which is a finite noncyclic nilpotent group of order $18 = 2^1 \cdot 3^2$ ($r = 2$, $p_1 = 2$, $\alpha_1 = 1$, $p_2 = 3$, $\alpha_2 = 2$). Take $z = (1, 1, 0)$ of order $6$ and $x = (0, 1, 0)$ of order $3$, so $\tau_x = \{2\}$, $[2] \setminus \tau_x = \{1\}$ ($k = 1$), $2\phi(3) = 4 \ge 3$, and $M = \langle z \rangle$ of order $6$ is the unique maximal cyclic subgroup containing $x$. The unique integer $1 < m < 6$ satisfying $z^m = x$ is $m = 4$, for which $4 = a \cdot 2^1 \cdot 3^{\eta_2}$ ($\eta_2 < 1$) forces $\eta_2 = 0$ and $a = 2$, which is not coprime to $p_1 = 2$.
- **Resolution**: The **statement** of Proposition 3.4 (``) holds unconditionally as stated. In `Papers/arxiv_2108_06088/MainTwo.lean` (`eq_pow_prime_pow_of_sdiff_sylowSupport_eq_singleton`), the proof constructs the generator $y$ of $M$ directly via the canonical Sylow-component decomposition (`sylowDirectProductEquiv`), setting $y_k = z_k$ and adjusting each $y_i$ ($i \in \tau_x$) on the $p_i$-Sylow component alone, which bypasses factoring a global exponent $m \in (1, |M|)$. The counterexample on `Multiplicative (ZMod 2 × ZMod 3 × ZMod 3)` is formalized in `Papers/arxiv_2108_06088/AbelianCorollaries.lean`.

## Source & Attribution

- **Title**: *On the minimum degree of power graphs of finite nilpotent groups*
- **Author(s)**: Ramesh Prasad Panda, Kamal Lochan Patra, Binod Kumar Sahoo
- **Copyright**: Copyright © 2022 Ramesh Prasad Panda, Kamal Lochan Patra, Binod Kumar Sahoo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.06088 (`arXiv:2108.06088v1`); DOI: https://doi.org/10.1080/00927872.2022.2098968; *Communications in Algebra*, 2022.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, intermediate lemmas, propositions, theorems, and corollaries of `main.tex` (`arXiv:2108.06088v1`) are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- Every paper-specific declaration lives inside `namespace Papers.arxiv_2108_06088`, stated directly on the shared power-graph and maximal-cyclic-subgroup definitions `Group.powerGraph` and `Group.IsMaximalCyclicSubgroup` (`PaperLib.GroupTheory.PowerGraph.Basic` and `PaperLib.GroupTheory.PowerGraph.Degree`).
- See `## Formalization Notes` for a formalization note on the exponent factorization in the proof of Proposition 3.4 (``, `lines 339–341`).

## Module Map

- [`Papers/arxiv_2108_06088.lean`](Papers/arxiv_2108_06088/): Root export module importing all formalization components.
- [`Totient.lean`](Papers/arxiv_2108_06088/Totient.lean): Euler totient identities, prime-power factorizations, and the prime-set totient inequalities from Section 1.2 (`lines 84–86`, `line 122`) and Sections 2–4.
- [`SylowDecomp.lean`](Papers/arxiv_2108_06088/SylowDecomp.lean): Canonical Sylow-component decomposition (`sylowSubgroup`, `sylowDirectProductEquiv`, `sylowProj`, `sylowComp`, `sylowProdSubgroup`, `sylowSupport` $\tau_x$), maximal cyclic subgroup characterizations, and finite $p$-group central/root helpers.
- [`DegreeLowerBound.lean`](Papers/arxiv_2108_06088/DegreeLowerBound.lean): Vertex degree lower bound and equality characterization (``) and equal-order equal-degree corollary (``).
- [`DegreeComparison.lean`](Papers/arxiv_2108_06088/DegreeComparison.lean): Minimum degree within a Sylow subgroup (``), projection degree comparisons (`` and unlabelled corollary at `lines 223–229`), and prime-power root degree decrease (``).
- [`MainTwo.lean`](Papers/arxiv_2108_06088/MainTwo.lean): Section 3 lemmas (``, ``, ``, ``), Theorem 1.1 (``), and the exponent characterization at `line 111`.
- [`CenterDegreeStep.lean`](Papers/arxiv_2108_06088/CenterDegreeStep.lean): Section 4 degree-monotonicity step Proposition 4.1 (``) when $Z(P_k)$ is noncyclic.
- [`MainThreeFour.lean`](Papers/arxiv_2108_06088/MainThreeFour.lean): Section 4 proofs of Theorem 1.2(i)–(ii) (``), Theorem 1.3 (``), and the $p_1 \ge r + 1$ corollaries (`line 122`).
- [`TwoPrimes.lean`](Papers/arxiv_2108_06088/TwoPrimes.lean): Two-prime minimum degree theorems — Proposition 2.7 of Panda–Patra–Sahoo (`line 96`, `line 128`), Theorem 1.4 (``, Section 5), and concrete non-abelian and abelian witnesses.
- [`AbelianCorollaries.lean`](Papers/arxiv_2108_06088/AbelianCorollaries.lean): Abelian specializations Corollary 1.5(i)–(iii) (``) and Corollary 1.6 (``), intended-domain witnesses, and the compiling counterexample for the `lines 339–341` exponent factorization step in ``.
