# Revolving Sequences and Terdragon (`arXiv:2106.10549v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tobey Mathis and Kiko Kawamura, *Revolving sequences and Terdragon* (`arXiv:2106.10549v1`).

> **Note on Section 3 Theorem 3.3:** The literal set equation in Section 3 Theorem 3.3 (`6-19-Revolving_Terdragon.tex:444-460`) fails at boundary parameters such as $(\alpha, \beta, \theta) = (1/3, -1/4, \pi/2)$ due to terminating sequences (`Papers.arxiv_2106_10549.terdragon_set_equation_counterexample` and `Papers.arxiv_2106_10549.not_terdragon_set_equation`). Both the machine-checked disproofs and the sharp boundary repairs are formalized, and downstream Corollary 3.4 holds unconditionally for $q > 0$ (`Papers.arxiv_2106_10549.closure_terdragonNormalizedSet_eq_attractor`); see [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Revolving sequences and Terdragon*
- **Author(s)**: Tobey Mathis, Kiko Kawamura
- **Copyright**: Copyright © 2021 Tobey Mathis, Kiko Kawamura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.10549 (`arXiv:2106.10549v1`); arXiv math.DS (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Compiled TeX coverage**: Formalizes all sound mathematical definitions, propositions, theorems, corollaries, remarks, concrete sequence examples, and dragon specializations across the Introduction and Sections 1–3 of `6-19-Revolving_Terdragon.tex` (through line 619), together with direct Lean proofs of the cited theorems of Hutchinson (1981), Williams (1971), Davis–Knuth (1970), and Kawamura–Allen (2021) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Raster bitmap files for Figures 0–4 are not bundled in the arXiv source directory; every mathematical attractor, parameter specialization (including both $\theta = 2\pi/3$ and $\theta = \pi/3$ in Figure 4), and set separation referenced in their captions and accompanying remarks is formalized directly on $\mathbb{C}$.
- **Shared mathematical foundations**: Paper-independent theorems on finite-word fixed-point closure for hyperbolic iterated function systems (Williams 1971) and revolving base-$(1+i)$ representations of Gaussian integers (Davis–Knuth 1970) are formalized in `PaperLib.Dynamics.IteratedFunctionSystem.FixedPointClosure` and `PaperLib.NumberTheory.Zsqrtd.GaussianRevolving` and recalled into `Papers.arxiv_2106_10549` in `ClassicalFoundations.lean`.

## Module Map

All paper declarations live in `namespace Papers.arxiv_2106_10549` and are exported by `Papers/arxiv_2106_10549.lean`:

| Module | Source correspondence | Key declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2106_10549/RevolvingAlphabet.lean` | Introduction (lines 72–75), Section 1 Definition 1.1 (`GRC`, $W_\theta$) | `rotUnit`, `revolvingAlphabet`, `finite_revolvingAlphabet`, `IsAdjacentNonzero`, `IsFirstNonzeroOne`, `HasFirstNonzeroOne`, `isCompact_image_tsum_of_finite_alphabet`, `SatisfiesGRC`, `genRevolvingSet`, `satisfiesGRC_iff_findGreatest`, `exists_rotUnit_pow_mul_isFirstNonzeroOne` |
| `Papers/arxiv_2106_10549/ClassicalFoundations.lean` | Introduction (Hutchinson 1981, Williams 1971, Davis–Knuth 1970), Sections 1–3 scaling conjugacy | `existsUnique_attractor_of_isContractingSimilarity`, `ifsWordComp`, `ifsWordFixedPoint`, `closure_iUnion_ifsWordFixedPoint_eq_attractor`, `gaussianRevolvingDigits`, `IsGaussianRevolvingSeq`, `exists_gaussianRevolvingSeq_repr`, `exists_gaussianInt_revolving_repr`, `isContractingSimilarity_mul_add_complex`, `isContractingSimilarity_mul_conj_add_complex`, `attractor_eq_div_image_of_mul_conj` |
| `Papers/arxiv_2106_10549/HeighwayTwindragon.lean` | Introduction (Theorem 0.1, Equations (0.1)–(0.2)), Section 1 (Equation (1.1), Proposition 1.2, Remark 1.3) | `kawamuraAllenIFS1`, `heighwayIFS`, `kawamuraAllenSet1`, `heighwayNormalizedSet`, `kawamuraAllenAttractor1_eq`, `heighwayAttractor_eq`, `heighwayNormalizedSet_eq_div_image`, `genHeighwaySet_eq_iUnion`, `tilingDragonAttractor_eq`, `levyDragonAttractor_eq`, `heighwayDragonAttractor_eq`, `twindragonAttractor_eq` |
| `Papers/arxiv_2106_10549/SignedRevolving.lean` | Section 2 (Definition 2.1 (`SRC`), Theorem 2.2, Equations (2.1)–(2.2), Remark 2.3, Proposition 2.4, Equation (2.4), Remark 2.5, Figure 3) | `SatisfiesSRC`, `signedRevolvingSet`, `satisfiesSRC_iff_findGreatest`, `kawamuraAllenIFS2`, `signedHeighwayIFS`, `kawamuraAllenSet2`, `signedHeighwayNormalizedSet`, `kawamuraAllenAttractor2_eq`, `signedHeighwayAttractor_eq`, `signedHeighwayNormalizedSet_eq_div_image`, `genSignedHeighwaySet_eq_iUnion`, `signedHeighwayNormalizedSet_figure3_ne_div_alpha`, `signedHeighwayAttractor_figure3_ne_div_alpha`, `genSignedHeighwaySet_figure3_ne_div_alpha` |
| `Papers/arxiv_2106_10549/TernaryRevolving.lean` | Section 3 (Equation (3.1), Definitions 3.1–3.2 `TRC`/`BSS`, BSS example, $T_{\alpha,\beta,\theta}$, $T_{1,\alpha,\beta,\theta}$) | `SatisfiesTRC`, `ternaryRevolvingSet`, `binaryStaticSeq`, `binaryStaticSeq_example_segment`, `terdragonSeries`, `terdragonFullSet`, `terdragonNormalizedSet`, `terdragonNormalizedZeroSet`, `terdragonIFS` |
| `Papers/arxiv_2106_10549/TerdragonSetEquation.lean` | Section 3 Theorem 3.3 (Equation (3.2)) boundary analysis, refutations, sharp repairs, Remark 3.5 | `setHutchinsonOp_terdragonIFS_subset`, `terdragonNormalizedSet_subset_insert_setHutchinsonOp`, `setHutchinsonOp_terdragonIFS_eq_of_zero_mem`, `terdragon_set_equation_counterexample`, `not_terdragon_set_equation`, `terdragon_with_zero_set_equation_counterexample`, `not_terdragon_with_zero_set_equation`, `not_continuous_binaryStaticSeq_zero`, `not_continuous_terdragonSeries` |
| `Papers/arxiv_2106_10549/TernaryTerdragon.lean` | Section 3 Corollary 3.4, cyclic rotation decomposition, Terdragon specializations (Figure 4) | `closure_terdragonNormalizedSet_eq_attractor`, `closure_terdragonNormalizedZeroSet_eq_attractor`, `terdragonFullSet_eq_iUnion_rotUnit_pow`, `setHutchinsonOp_terdragonNormalizedZeroSet_terdragon`, `closure_terdragonNormalizedSet_terdragon_eq_attractor`, `closure_terdragonNormalizedSet_terdragon_pi_div_three_eq_attractor` |

## Formalization Notes

This section records mathematical discrepancies identified in the compiled LaTeX source
`6-19-Revolving_Terdragon.tex` (`arXiv:2106.10549v1`) during
formalization in Lean 4, together with machine-checked counterexamples, negated-universal
disproofs, and sharp repairs in `Papers/arxiv_2106_10549/TerdragonSetEquation.lean` and
`Papers/arxiv_2106_10549/TernaryTerdragon.lean`.

### 1. Theorem 3.3 (`6-19-Revolving_Terdragon.tex:444`): Boundary Case for Terminating Sequences

#### Statement in Source
In Section 3 (`6-19-Revolving_Terdragon.tex:438-460`), the authors define
$$T_{1,\alpha,\beta,\theta} := \left\{ \sum_{n=1}^{\infty} \delta_n \alpha^n (\beta/\alpha)^{b_n} : \delta_{j_0} = 1, (\delta_n) \in W^3_\theta, (b_n) \text{ is the BSS for } (\delta_n) \right\},$$
where $j_0 = \min\{j : \delta_j \neq 0\}$, and state in Theorem 3.3 (`6-19-Revolving_Terdragon.tex:444-460`)
that for all $\alpha, \beta \in \mathbb{C}$ with $|\alpha| < 1$, $|\beta| < 1$, and
$|\theta| = \frac{2\pi q}{p} \le \pi$:
$$T_{1,\alpha,\beta,\theta} = \Psi_1(T_{1,\alpha,\beta,\theta}) \cup \Psi_2(T_{1,\alpha,\beta,\theta}) \cup \Psi_3(T_{1,\alpha,\beta,\theta}),$$
where $\Psi_1(z) = \alpha z$, $\Psi_2(z) = (\alpha e^{i\theta}) z + \alpha$, and
$\Psi_3(z) = \alpha z + \beta$ (Equation (3.2)).

#### Mathematical Discrepancy
The set equation fails under both conventions for whether the identically zero sequence
$(0, 0, \dots)$ is admitted by $\delta_{j_0} = 1$:

1. **Literal nonzero-index convention (`terdragonNormalizedSet`, `HasFirstNonzeroOne`)**: Under
   the literal definition in which $j_0 = \min\{j : \delta_j \neq 0\}$ requires at least one nonzero
   entry, the terminating sequence $\delta = (1, 0, 0, \dots) \in W^3_\theta$ has BSS
   $(0, 0, \dots)$ and evaluates to $\alpha \in T_{1,\alpha,\beta,\theta}$. In the forward proof
   (`6-19-Revolving_Terdragon.tex:476`), when $(\delta_1, b_1) = (1, 0)$, the authors deduce that "the next nonzero digit of
   $\delta_n$ is $e^{i\theta}$" and set $\delta'_n := e^{-i\theta}\delta_{n+1}$. For
   $\delta = (1, 0, 0, \dots)$, no next nonzero digit exists, so $\delta' = (0, 0, \dots)$ does not
   belong to the index set of $T_{1,\alpha,\beta,\theta}$. Whenever $0 \notin T_{1,\alpha,\beta,\theta}$,
   $\alpha = \Psi_2(0)$ does not lie in
   $\Psi_1(T_{1,\alpha,\beta,\theta}) \cup \Psi_2(T_{1,\alpha,\beta,\theta}) \cup \Psi_3(T_{1,\alpha,\beta,\theta})$.
2. **Vacuous zero-included convention (`terdragonNormalizedZeroSet`, `IsFirstNonzeroOne`)**: If
   the identically zero sequence $(0, 0, \dots)$ is included vacuously so that
   $0 \in T^*_{1,\alpha,\beta,\theta}$, then $\beta = \Psi_3(0) \in \Psi_3(T^*_{1,\alpha,\beta,\theta})$,
   whereas the reverse proof step at `6-19-Revolving_Terdragon.tex:546-569` prepends $1$ to $\delta = (0, 0, \dots)$ to form
   $\delta' = (1, 0, 0, \dots)$ and asserts that "both the first and second nonzero digits of
   $(\delta'_j)$ are $1$" with $b'_1 = 1$. For $\delta' = (1, 0, 0, \dots)$, there is no second
   nonzero digit, so its BSS satisfies $b'_1 = 0 \neq 1$, and $\beta$ need not belong to
   $T^*_{1,\alpha,\beta,\theta}$.

#### Machine-Checked Counterexamples
In `Papers/arxiv_2106_10549/TerdragonSetEquation.lean`:
- `Papers.arxiv_2106_10549.terdragon_set_equation_counterexample` and
  `Papers.arxiv_2106_10549.not_terdragon_set_equation` negate the literal set equation under all
  standing and local hypotheses ($\alpha \neq 0$, $|\alpha| < 1$, $|\beta| < 1$, $p > 0$, $q > 0$,
  $|\theta| = 2\pi q / p \le \pi$), exhibiting $\alpha = 1/3$, $\beta = -1/4$, $\theta = \pi/2$
  ($p = 4, q = 1$), where every sequence in $T_{1, 1/3, -1/4, \pi/2}$ has series norm at least
  $\frac{1}{72}(1/3)^{n_0} > 0$, so $0 \notin T_{1, 1/3, -1/4, \pi/2}$,
  $\alpha \in T_{1, 1/3, -1/4, \pi/2} \setminus \mathcal{H}(T_{1, 1/3, -1/4, \pi/2})$, and
  $$\Psi_1(T_{1, 1/3, -1/4, \pi/2}) \cup \Psi_2(T_{1, 1/3, -1/4, \pi/2}) \cup \Psi_3(T_{1, 1/3, -1/4, \pi/2}) \neq T_{1, 1/3, -1/4, \pi/2}.$$
- `Papers.arxiv_2106_10549.terdragon_with_zero_set_equation_counterexample` and
  `Papers.arxiv_2106_10549.not_terdragon_with_zero_set_equation` negate the same set equation at
  $(\alpha, \beta, \theta) = (1/3, -1/4, \pi/2)$ under the vacuous zero-included convention
  $T^*_{1,\alpha,\beta,\theta}$, where $0 \in T^*_{1,1/3,-1/4,\pi/2}$ gives
  $\beta \in \Psi_3(T^*_{1,1/3,-1/4,\pi/2}) \setminus T^*_{1,1/3,-1/4,\pi/2}$.

#### Sharp Repairs and Unconditional Corollary 3.4
For all $\alpha \neq 0$, $|\alpha| < 1$, $|\beta| < 1$, and $0 < |\theta| = \frac{2\pi q}{p} \le \pi$
(proved without conditional wrappers):

1. **Exact boundary inclusions**:
   - Under `HasFirstNonzeroOne` (`Papers.arxiv_2106_10549.setHutchinsonOp_terdragonIFS_subset` and
     `Papers.arxiv_2106_10549.terdragonNormalizedSet_subset_insert_setHutchinsonOp`):
     $$\mathcal{H}(T_{1,\alpha,\beta,\theta}) \subseteq T_{1,\alpha,\beta,\theta} \subseteq \{\alpha\} \cup \mathcal{H}(T_{1,\alpha,\beta,\theta}).$$
   - Under `IsFirstNonzeroOne` (`Papers.arxiv_2106_10549.terdragonNormalizedZeroSet_subset_setHutchinsonOp` and
     `Papers.arxiv_2106_10549.setHutchinsonOp_terdragonNormalizedZeroSet_subset_insert`):
     $$T^*_{1,\alpha,\beta,\theta} \subseteq \mathcal{H}(T^*_{1,\alpha,\beta,\theta}) \subseteq \{\beta\} \cup T^*_{1,\alpha,\beta,\theta}.$$
2. **Exact set equations under sharp boundary hypotheses**:
   - Whenever $0 \in T_{1,\alpha,\beta,\theta}$ (`Papers.arxiv_2106_10549.setHutchinsonOp_terdragonIFS_eq_of_zero_mem`),
     $\mathcal{H}(T_{1,\alpha,\beta,\theta}) = T_{1,\alpha,\beta,\theta}$.
   - Whenever $\beta \in T^*_{1,\alpha,\beta,\theta}$
     (`Papers.arxiv_2106_10549.setHutchinsonOp_terdragonNormalizedZeroSet_eq_of_beta_mem`),
     $\mathcal{H}(T^*_{1,\alpha,\beta,\theta}) = T^*_{1,\alpha,\beta,\theta}$; in particular, for the
     classical Terdragon parameters $\alpha = \frac{1}{2} - \frac{\sqrt{3}}{6} i$,
     $\beta = \overline{\alpha}$, $\theta = \frac{2\pi}{3}$, the sequence
     $(1, e^{i\theta}, e^{i\theta}, \dots)$ evaluates to $\beta$, so
     $\mathcal{H}(T^*_{1,\alpha,\beta,\theta}) = T^*_{1,\alpha,\beta,\theta}$ holds unconditionally
     (`Papers.arxiv_2106_10549.setHutchinsonOp_terdragonNormalizedZeroSet_terdragon`).
3. **Unconditional Corollary 3.4** (`Papers.arxiv_2106_10549.closure_terdragonNormalizedSet_eq_attractor` and
   `Papers.arxiv_2106_10549.closure_terdragonNormalizedZeroSet_eq_attractor`):
   without assuming $0 \in T_{1,\alpha,\beta,\theta}$ or $\beta \in T^*_{1,\alpha,\beta,\theta}$, the
   closures $\overline{T_{1,\alpha,\beta,\theta}}$ and $\overline{T^*_{1,\alpha,\beta,\theta}}$ both
   coincide unconditionally with the unique nonempty compact self-similar attractor of the
   three-branch iterated function system in Equation (3.2) (specialized to the Terdragon in
   `closure_terdragonNormalizedSet_terdragon_eq_attractor` and to $\theta = \pi/3$ in
   `closure_terdragonNormalizedSet_terdragon_pi_div_three_eq_attractor`).

### 2. Corollary 3.4 (`6-19-Revolving_Terdragon.tex:574`): Degeneracy at $q = 0$ ($\theta = 0$)

#### Statement in Source
Section 1 (`6-19-Revolving_Terdragon.tex:134`) introduces the standing parameter convention
$|\theta| = \frac{2\pi q}{p}$ with $p \in \mathbb{N}$ and $q \in \mathbb{N}_0$, and Corollary 3.4
(`6-19-Revolving_Terdragon.tex:574-576`) states that the closure of $T_{1,\alpha,\beta,\theta}$ is the self-similar set
generated by Equation (3.2).

#### Mathematical Discrepancy and Counterexample
When $q = 0$ ($\theta = 0$), we have $e^{i\theta} = 1$, so the two nonzero transition branches
$\delta_m = \delta_n$ and $\delta_m = e^{i\theta}\delta_n$ in the Ternary Revolving Condition
collapse to $\delta_m = \delta_n = 1$, and $b_\Sigma(n)$ can equal $0$ at most once. At
$(\alpha, \beta, \theta) = (1/3, -1/4, 0)$ ($p = 1, q = 0$), every point in
$\overline{T_{1,\alpha,\beta,0}}$ and $\overline{T^{(0)}_{1,\alpha,\beta,0}}$ satisfies
$\operatorname{Re}(z) \le 1/3$, whereas $1/2 = \mathrm{Fix}(\Psi_2)$ belongs to the self-similar
attractor of Equation (3.2).

In `Papers/arxiv_2106_10549/TernaryTerdragon.lean`:
- `Papers.arxiv_2106_10549.terdragon_q_zero_closure_counterexample`,
  `Papers.arxiv_2106_10549.not_closure_terdragonNormalizedSet_eq_attractor_of_q_zero_allowed`, and
  `Papers.arxiv_2106_10549.not_closure_terdragonNormalizedZeroSet_eq_attractor_of_q_zero_allowed`
  negate Corollary 3.4 when $q = 0$ is permitted.
- Under the sharp non-degenerate angle condition $0 < |\theta| = \frac{2\pi q}{p} \le \pi$
  ($p > 0, q > 0$), `Papers.arxiv_2106_10549.closure_terdragonNormalizedSet_eq_attractor` and
  `Papers.arxiv_2106_10549.closure_terdragonNormalizedZeroSet_eq_attractor` establish
  Corollary 3.4 and all downstream specializations unconditionally.
