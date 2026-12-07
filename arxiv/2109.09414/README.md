# What Does Birkhoff–James Orthogonality Know About the Norm?

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *What does Birkhoff-James orthogonality know about the norm?* (`arXiv:2109.09414v1`, 2021-09-20) by Ljiljana Arambašić, Alexander Guterman, Bojan Kuzma, Rajna Rajić, and Svetlana Zhilina.

## Source & Attribution

- **Title**: *What does Birkhoff-James orthogonality know about the norm?*
- **Authors / Creators**: Ljiljana Arambašić, Alexander Guterman, Bojan Kuzma, Rajna Rajić, and Svetlana Zhilina
- **Copyright**: Copyright © 2021 Ljiljana Arambašić, Alexander Guterman, Bojan Kuzma, Rajna Rajić, and Svetlana Zhilina (retained under the source license)
- **Source**: [arXiv:2109.09414v1](https://arxiv.org/abs/2109.09414v1) (`2021-09-20`, compiled LaTeX source `BJDOG.tex`)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided without warranties (Section 5 of CC BY 4.0).
- **Modifications / Adaptation**: These Lean 4 modules (`Papers/arxiv_2109_09414.lean` and `Papers/arxiv_2109_09414/*.lean`) and accompanying documentation (`README.md`) are an AI-generated formalization adapted from the source preprint.
- **Non-Endorsement**: No endorsement by the original authors is implied.

## Scope

- Verified in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.
- Covers all formalizable definitions, propositions, lemmas, theorems, examples, and mathematical remarks across Sections 1–4 of the compiled LaTeX source (`BJDOG.tex`; passing literature remarks in Section 1 and Shchepin's higher-dimensional sum-of-continua citation in Remark 3.2 are background prose, while the planar curve-separation difference-interior theorem and unit-interval counterexample in Remark 3.2 are formalized).
- Natural generalizations:
  - **Lemma 2.6** (`strictConvexSpace_iff_injective_outNeighborSet_diOrthograph`) and **Lemma 3.3** (`exists_pairwise_birkhoffOrthogonal_unit_of_finrank_eq`) hold in arbitrary dimension, generalizing the $\dim \ge 2$ assumption in the source.
  - **Lemma 3.1** is proved both for unital ring endomorphisms (`ringHom_continuous_and_eq_id_or_conj_of_isBounded_image_Icc`) and for arbitrary nonzero non-unital ring endomorphisms (`nonUnitalRingHom_continuous_and_eq_id_or_conj_of_isBounded_image_Icc`).
  - **Lemma 3.4** (`ringHom_eq_id_or_conj_of_preserves_birkhoffOrthogonal`) does not require smoothness or a dimension lower bound on the codomain space `Y`.
  - **Theorem 3.5** (`diOrthograph_iso_of_isSmoothNorm`) eliminates the paper's reflexivity hypothesis on `X` via completeness of `X` and `Y` and quotient Bishop–Phelps norm attainment; the reflexive dual projective line map `S` and **Remark 3.6** (`dualLineMapOfReflexive`, `dualLineMapOfReflexive_surjective_of_reflexive`) are formalized under explicit reflexivity, and **Remark 3.7** (`diOrthograph_iso_of_finiteDimensional_isSmoothNorm`) deduces smoothness of `Y` automatically in finite dimensions.
  - **Example 4.1** generalizes the di-orthograph isomorphism to all integer exponents $p, q \ge 3$ (`diOrthographPiLpFinTwoIso`) and the non-isometry theorem to all distinct real exponents $1 < p, q < \infty$ (`isEmpty_linearIsometryEquiv_piLp_fin_two_of_real`).

## Formalization Notes

- **Lemma 2.3** (`dim_ge_tfae_diOrthograph`): The source statement omits the assumption $\mathcal{X} \neq \{0\}$ (`[Nontrivial X]`). When $\mathcal{X} = \{0\}$, the projective space $\mathbb{P}_{\mathbb{F}}(\mathcal{X})$ is empty, so conditions (i) and (ii) hold vacuously while $\dim \mathcal{X} \ge n$ fails; `dim_ge_tfae_diOrthograph` adds the explicit `[Nontrivial X]` guard, and `dim_ge_tfae_vacuous_of_subsingleton` certifies vacuity for $\mathcal{X} = \{0\}$ at $n = 2$. Meanwhile, **Remark 2.4** (`rank_eq_nat_iff_diOrthograph`) and the dimension and smoothness isomorphism-invariance theorems hold without extra nontriviality assumptions.
- **Example 4.4** (`exists_mem_lineDualitySet_of_outNeighborSet_eq`, `exists_dualitySet_eq_of_outNeighborSet_eq`): The source states that unit vectors $x, y$ with $N_x = N_y$ share a supporting functional. This holds literally at the projective-line level via `lineDualitySet` (`exists_mem_lineDualitySet_of_outNeighborSet_eq`, matching Section 1's definition of a supporting functional of a line) and at the unit-vector level up to a unimodular scalar $\mu$ (`exists_dualitySet_eq_of_outNeighborSet_eq`), with `exists_outNeighborSet_eq_disjoint_dualitySet_pi_fin_two` witnessing sharpness at $x = (1, 1/2), y = (-1, 1/2)$ in $(\mathbb{R}^2, \|\cdot\|_\infty)$. The converse counterexample in **Remark 4.5** is likewise formalized at both the unit-vector and projective-line levels (`exists_shared_dualitySet_and_outNeighborSet_ne_pi_fin_two`, `exists_shared_lineDualitySet_and_outNeighborSet_ne_pi_fin_two`).

## Section-to-Module Mapping

| Paper Section | Compiled Results Covered | Lean Module |
|:--- |:--- |:--- |
| Umbrella export | Re-exports Sections 1–4 | [Papers/arxiv_2109_09414.lean](Papers/arxiv_2109_09414/) |
| Section 1 | `diOrthograph`, representative independence, looplessness, isometry functoriality, `lineDualitySet` & James' line criterion, inner-product symmetry, $(\mathbb{F}^2, \|\cdot\|_\infty)$ asymmetry | [DiOrthograph.lean](Papers/arxiv_2109_09414/DiOrthograph.lean) |
| Section 2 | Proposition 2.2 (`prop:inft-dim`), Lemma 2.3 (`lem:dim`), Remark 2.4 (`rem:dim`), Lemma 2.5 (`lem:smooth-norm`), Lemma 2.6 (`lemma:not-strictly-convex`) | [PropertyRecognition.lean](Papers/arxiv_2109_09414/PropertyRecognition.lean) |
| Section 3 | Gradient equations (`eq:f_x=grad`), Lemma 3.1 (`lem:sigma-bounded-on-curve`), Remark 3.2, Lemma 3.3 (`lemma:minimal-clique`), Lemma 3.4 (`lem:sigma-preserves-orthogonality`), Theorem 3.5 (`thm:iso`), Remark 3.6, Remark 3.7, non-vacuity witnesses | [Isomorphism.lean](Papers/arxiv_2109_09414/Isomorphism.lean) |
| Section 4 (Example 4.1) | Planar $\ell^p_2$ differential, unique out-/in-neighbors, 4-periodic iterates, symmetric edges, isomorphism for $p, q \ge 3$, non-isometry for $1 < p \neq q < \infty$ | [PlanarLp.lean](Papers/arxiv_2109_09414/PlanarLp.lean) |
| Section 4 (Example 4.2–Remark 4.5) | Example 4.2 (dual anti-isomorphism), Remark 4.3 (infinite out-/in-neighborhoods), Example 4.4 & Remark 4.5 (equal out-neighborhoods vs. shared supporting functionals) | [Examples.lean](Papers/arxiv_2109_09414/Examples.lean) |
| Formalization Notes | Local boundary guards, conventions, and generalizations | `## Formalization Notes` |
