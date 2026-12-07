# On Homogeneity of Cantor Cubes (`arXiv:2109.07214`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of E. Shchepin and V. Valov, *On homogeneity of Cantor cubes*, `arXiv:2109.07214` (`arXiv:2109.07214v2`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: E. Shchepin and V. Valov, *On homogeneity of Cantor cubes*, `arXiv:2109.07214` (`arXiv:2109.07214v2`), DOI: https://doi.org/10.4153/s0008439523000188 (`main.tex`).

### 1. Finite-Factor Condition at $\tau = \aleph_0$ in Lemma 2.2 and Corollary 2.3

#### Location in source

- **Lemma 2.2** (`main.tex`, lines 234–243): for a product $X = \prod_{\alpha \in A} X_\alpha$ of compact metric spaces, a closed subset $P \subseteq X$, and a subset $C \subseteq A$ with $|C| < \tau$ such that $(\{z\} \times X_{A \setminus C}) \cap P$ is $\tau$-negligible in $\{z\} \times X_{A \setminus C}$ for every $z \in P_C$, the statement concludes $P_{A \setminus C} \neq X_{A \setminus C}$.
- **Corollary 2.3** (`main.tex`, lines 244–265): for a closed $\tau$-negligible subset $P \subseteq X$ and $C \subseteq A$ with $|C| < \tau$, the statement concludes that there exists $B \subseteq A$ containing $C$ such that $B \setminus C$ is countable and $\pi_{B \setminus C}(P)$ is nowhere dense in $X_{B \setminus C}$ (with $B$ chosen $f$-admissible when $C$ is $f$-admissible).

#### Mathematical discussion

In the proof of Lemma 2.2 (`main.tex`, line 241), the inequality $\pi\chi(z, P_C) < \tau$ is deduced from $|C| < \tau$. Because $P_C \subseteq \prod_{\alpha \in C} X_\alpha$ is a compact metric product over $C$, its point character satisfies $\chi(z, P_C) \le \max(\aleph_0, |C|)$ in general:

- Whenever $\tau > \aleph_0$, $|C| < \tau$ together with $\aleph_0 < \tau$ gives $\chi(z, P_C) \le \max(\aleph_0, |C|) < \tau$, and the argument goes through unchanged for arbitrary nonempty compact metric factors $X_\alpha$.
- When $\tau = \aleph_0$, the condition $|C| < \aleph_0$ only forces $C$ to be finite. If $C$ is nonempty and some factor $X_\alpha$ ($\alpha \in C$) is infinite (for instance $X_\alpha = \mathfrak{C}$, the Cantor set), then $P_C$ can have character $\aleph_0 = \tau$, and both Lemma 2.2 and Corollary 2.3 fail:
  - On $X = \mathfrak{C}^{\{0, 1\}}$ with $\tau = \aleph_0$, $C = \{0\}$, and the diagonal $P = \{(x_0, x_1) \in \mathfrak{C}^2 \mid x_0 = x_1\}$, $P$ is closed, $|C| = 1 < \aleph_0$, and for every $z \in P_C = \mathfrak{C}$ the fiber projection $\{z\}$ is a singleton in $\mathfrak{C}$ (hence nowhere dense and $\aleph_0$-negligible), yet $\pi_{A \setminus C}(P) = \mathfrak{C} = X_{A \setminus C}$.
  - On $X = \mathfrak{C}^{\mathbb{N}}$ with $\tau = \aleph_0$, $C = \{0\}$, and $P = \{x \in \mathfrak{C}^{\mathbb{N}} \mid x(0) = x(1)\}$, $P$ is closed and nowhere dense (hence $\aleph_0$-negligible) and $|C| = 1 < \aleph_0$, yet for every $B \supseteq C$ one has $\pi_{B \setminus C}(P) = \mathfrak{C}^{B \setminus C}$, which is never nowhere dense.

When $\tau = \aleph_0$ and all relevant factors $X_\alpha$ are finite (as holds on the Cantor cube $D^A = \{0, 1\}^A$), $X_C$ is finite and discrete, so $\chi(z, P_C) \le 1 < \aleph_0$ and both statements hold. Moreover, in Section 4 (`main.tex`, lines 431–438), Corollary 2.3 is invoked only for uncountable $\tau > \aleph_0$ on binary factors, so Theorems 1.1, 1.2, 3.4, and 4.1 and Corollaries 1.3 and 3.5 are completely unaffected.

#### Counterexamples and amended statements in Lean

- **Counterexamples at $\tau = \aleph_0$** (`Papers/arxiv_2109_07214/CounterexamplesAleph0.lean`):
  - `Papers.arxiv_2109_07214.counterexample_lemma_2_2_aleph0` (on $\mathrm{Fin}\,2 \to \mathfrak{C}$)
  - `Papers.arxiv_2109_07214.counterexample_corollary_2_3_aleph0` (on $\mathbb{N} \to (\mathbb{N} \to \mathrm{Bool})$)
  - `Papers.arxiv_2109_07214.counterexample_corollary_2_3_aleph0_cantor` (on $\mathbb{N} \to \mathfrak{C}$)
- **Sharp amended statements** (`Papers/arxiv_2109_07214/IrreducibleReduction.lean`):
  - `Papers.arxiv_2109_07214.exists_image_domRestrict_compl_ne_univ` (Lemma 2.2 under $\aleph_0 < \tau \lor \forall a \in C,\, \mathrm{Finite}\,(F\,a)$)
  - `Papers.arxiv_2109_07214.exists_countable_diff_nowhereDense_image_domRestrict` and `Papers.arxiv_2109_07214.exists_countable_diff_nowhereDense_isHomeoAdmissible` (Corollary 2.3 under $\aleph_0 < \tau \lor \forall a,\, \mathrm{Finite}\,(F\,a)$)

## Source & Attribution

- **Title**: *On homogeneity of Cantor cubes*
- **Author(s)**: E. Shchepin, V. Valov
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2109.07214 (`arXiv:2109.07214`, staged preprint `arXiv:2109.07214v2`); DOI: https://doi.org/10.4153/s0008439523000188; *Canadian Mathematical Bulletin* (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Summary

Every theorem, proposition, lemma, corollary, claim, and cited prerequisite in `main.tex` (`arXiv:2109.07214v2`) is formalized in `namespace Papers.arxiv_2109_07214` (building on reusable `PaperLib.Topology` foundations) and proved directly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms, zero megatheorems, and zero external conjecture hypotheses:

- **Reusable `PaperLib/Topology/` foundations**:
  - `PaperLib/Topology/Dimension/MichaelSelection.lean`: ultraparacompactness of zero-dimensional paracompact Hausdorff spaces, Michael's 1956 zero-dimensional continuous selection theorem, `IsAbsoluteExtensorForCompactZeroDim`, and `IsAbsoluteExtensorForZeroDim`.
  - `PaperLib/Topology/Homeomorph/KnasterReichbach.lean`: compact metrizable zero-dimensional retractions and the Knaster–Reichbach homeomorphism extension theorem (1953).
  - `PaperLib/Topology/ContinuousMap/MibuFactorization.lean`: Mibu's countable coordinate factorization theorem (1944).
  - `PaperLib/Topology/Cardinal/EfimovSupport.lean`: Shanin $\Delta$-system lemma and Efimov's coordinate support theorem (1965).
  - `PaperLib/Topology/Cardinal/SetPiCharacter.lean`: set $\pi$-character $\pi\chi(F, X)$ and its product characterization.
  - `PaperLib/Topology/Dimension/CantorBundleTrivialization.lean`, `PaperLib/Topology/Dimension/RetractSpectrum.lean`, `PaperLib/Topology/Dimension/ShchepinCantorCube.lean`: parametric Brouwer bundle trivialization, retract-admissible filtrations, and Shchepin's 1981 spectral characterization of zero-dimensional Cantor cubes (`exists_homeomorph_cantorCube_of_isAbsoluteExtensorForCompactZeroDim`).
- **Section 1 (Introduction)**:
  - **Theorem 1.1 (``)**: `exists_homeomorph_extend_of_isAbsoluteExtensorForCompactZeroDim` and `exists_homeomorph_extend_of_isAbsoluteExtensorForZeroDim` in `Papers/arxiv_2109_07214/ShchepinCharacterization.lean`, deduced from Theorem 1.2 together with Shchepin's 1981 characterization (`PaperLib.Topology.Dimension.ShchepinCantorCube`) and the singleton-character characterization (`isNegligible_singleton_iff_pointCharacter_eq`).
  - **Theorem 1.2 (``)**: `exists_homeomorph_cantorCube_extend_of_isNegligible` in `Papers/arxiv_2109_07214/CantorCubeExtension.lean`.
  - **Corollary 1.3**: `exists_homeomorph_cantorCube_extend_of_topologicalWeight_lt` in `Papers/arxiv_2109_07214/CantorCubeExtension.lean`.
- **Section 2 (Some preliminary results)**:
  - **$G_\lambda$-sets, $\lambda$-interiors $P^{(\lambda)}$, $\tau$-negligibility, and negligibility**: `IsGCardSet`, `cardInterior`, `IsCardNegligible`, `IsNegligible`, `cardInterior_eq_interior_of_lt_aleph0`, and `isNegligible_iff_isNowhereDense_of_compactSpace_metricSpace` in `Papers/arxiv_2109_07214/Negligible.lean`.
  - **Proposition 2.1 (``) and $f$-admissible sets**: `IsHomeoAdmissible`, `isHomeoAdmissible_iUnion`, `isHomeoAdmissible_sUnion`, and `exists_countable_isHomeoAdmissible` in `Papers/arxiv_2109_07214/HomeoAdmissible.lean` (via `PaperLib.Topology.ContinuousMap.MibuFactorization`).
  - **Set $\pi$-character $\pi\chi(F, X)$ and Mednikov's Lemma 6**: `isCardNegligible_iff_le_setPiCharacter` in `Papers/arxiv_2109_07214/SetPiCharacter.lean` on canonical `TopologicalSpace.setPiCharacter`.
  - **Lemma 2.2 and Corollary 2.3**: formalized in `Papers/arxiv_2109_07214/IrreducibleReduction.lean` (`exists_image_domRestrict_compl_ne_univ`, `exists_countable_diff_nowhereDense_image_domRestrict`, `exists_countable_diff_nowhereDense_isHomeoAdmissible`) under the sharp finite-factor disjunction $\aleph_0 < \tau \lor \forall a \in C,\, \mathrm{Finite}\,(F\,a)$ (respectively $\forall a,\, \mathrm{Finite}\,(F\,a)$) required when $\tau = \aleph_0$, paired with counterexamples on $\mathrm{Fin}\,2 \to \mathfrak{C}$ and $\mathbb{N} \to \mathfrak{C}$ in `Papers/arxiv_2109_07214/CounterexamplesAleph0.lean`; see `## Formalization Notes`.
- **Section 3 (Homeomorphisms on product spaces)**:
  - **Proposition 3.1 (``), Claim 3.2 (``), and Claim 3.3 (``)**: `exists_transfinite_family_homeomorph_of_isLindelof`, `exists_countable_factor_pair_of_isLindelof`, and `exists_countable_admissible_homeomorph_of_isLindelof` in `Papers/arxiv_2109_07214/HomeomorphProductSpace.lean`.
  - **Theorem 3.4 and Corollary 3.5**: `isAbsoluteExtensorForCompactZeroDim_homeomorph_pi`, `exists_homeomorph_extend_of_prod_factor`, `exists_homeomorph_extend_of_prod_factor_cantorSet`, and `exists_homeomorph_extend_of_prod_factor_bool` in `Papers/arxiv_2109_07214/HomeomorphExtensor.lean` (built on `Papers/arxiv_2109_07214/HomeomorphTowerRec.lean` and `Papers/arxiv_2109_07214/HomeomorphTowerBundle.lean`).
- **Section 4 (Extending homeomorphisms)**:
  - **Theorem 4.1**: `exists_homeomorph_cantorCube_extend_of_isCardNegligible` in `Papers/arxiv_2109_07214/CantorCubeExtension.lean` (built on `PaperLib.Topology.Cardinal.EfimovSupport` and `Papers/arxiv_2109_07214/NowhereDenseSupport.lean`, together with the transfinite extension tower in `Papers/arxiv_2109_07214/TransfiniteAdmissibleCover.lean` and `Papers/arxiv_2109_07214/TransfiniteTower.lean`).
  - **Lemma 4.2**: `exists_fiberwise_homeomorph_extend_cantorSet` in `Papers/arxiv_2109_07214/FiberExtensionProduct.lean` and `exists_fiberwise_homeomorph_extend_cantor` in `Papers/arxiv_2109_07214/FiberExtension.lean` (using `PaperLib.Topology.Dimension.MichaelSelection` and `PaperLib.Topology.Homeomorph.KnasterReichbach`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2109_07214.lean` | Top-level umbrella re-exporting all modules of the formalization |
| `Papers/arxiv_2109_07214/HomeoAdmissible.lean` | $f$-admissible coordinate subsets, union closure, and Proposition 2.1 |
| `Papers/arxiv_2109_07214/Negligible.lean` | $G_\lambda$-sets, $\lambda$-interiors $P^{(\lambda)}$, $\tau$-negligibility, negligibility, and singleton character |
| `Papers/arxiv_2109_07214/SetPiCharacter.lean` | Mednikov's negligibility theorem via `TopologicalSpace.setPiCharacter` |
| `Papers/arxiv_2109_07214/IrreducibleReduction.lean` | Irreducible restrictions and amended Lemma 2.2 and Corollary 2.3 |
| `Papers/arxiv_2109_07214/CounterexamplesAleph0.lean` | Counterexamples at $\tau = \aleph_0$ for unguarded Lemma 2.2 and Corollary 2.3 |
| `Papers/arxiv_2109_07214/NowhereDenseSupport.lean` | Countable nowhere-dense coordinate supports on binary Cantor cubes |
| `Papers/arxiv_2109_07214/HomeomorphProductSpace.lean` | Product splitting, Claims 3.2 and 3.3, and Proposition 3.1 |
| `Papers/arxiv_2109_07214/HomeomorphTowerRec.lean` | Transfinite coordinate-tower homeomorphism recursion (`IsContinuousCoordCover`) |
| `Papers/arxiv_2109_07214/HomeomorphTowerBundle.lean` | Topological bundle decomposition of $\mathcal{H}_\xi(X)$ |
| `Papers/arxiv_2109_07214/HomeomorphExtensor.lean` | Theorem 3.4 and Corollary 3.5 |
| `Papers/arxiv_2109_07214/FiberExtension.lean` | Fiberwise homeomorphism extension over $\mathbb{N} \to \mathrm{Bool}$ |
| `Papers/arxiv_2109_07214/FiberExtensionProduct.lean` | Lemma 4.2 on $\mathfrak{C}$ (`cantorSet`) and countable Cantor products |
| `Papers/arxiv_2109_07214/TransfiniteAdmissibleCover.lean` | Continuous $f$-admissible transfinite coordinate covers |
| `Papers/arxiv_2109_07214/TransfiniteTower.lean` | Uncountable top-cardinal transfinite extension tower for Theorem 4.1 |
| `Papers/arxiv_2109_07214/CantorCubeExtension.lean` | Theorem 4.1, Theorem 1.2, Corollary 1.3, and non-vacuity witnesses |
| `Papers/arxiv_2109_07214/ShchepinCharacterization.lean` | Theorem 1.1 (``) via Shchepin's Cantor-cube characterization |
