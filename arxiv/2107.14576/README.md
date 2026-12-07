# On Weight Spectrum of Linear Codes (`arXiv:2107.14576v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vladimir N. Potapov, *On weight spectrum of linear codes*
(`arXiv:2107.14576v1`). Every definition, proposition, lemma, theorem, corollary, and sharpness
construction in the compiled preprint is formalized inside `namespace Papers.arxiv_2107_14576`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external
megatheorems or unproven hypotheses.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Vladimir N.
Potapov, *On weight spectrum of linear codes* (`arXiv:2107.14576v1`,
`main.tex`). Each item cites the compiled source location, exhibits
a compiling counterexample on the canonical carriers of `Papers.arxiv_2107_14576`, and states the
exact amended theorem proved in Lean.

### 1. Exact Weight Counts for the Half-Rate Linear Code $C_n$ (Section 3, `main.tex:368–372`)

- **Source statement (`arXiv:2107.14576v1`, `main.tex:366–372`)**: For even $n = 2m$, let
  $C_n = M_{n,0} \cup (v + M_{n,0}) = \{(x, x): x \in Q_2^m\} \cup \{(x, x \oplus \bar{1}):
  x \in Q_2^m\}$ be the linear span of $M_{n,0}$. The text writes $|\mathcal{A}_{n/2}(C_n)| =
  2^{n/2}$ and $|\mathcal{A}_2(C_n)| = n/2$.
- **Note**:
  1. Every word in $M_{2m,0}$ has weight $m$, contributing $2^m$ words to $\mathcal{A}_m(C_{2m})$.
     When $m$ is odd, no diagonal word $(x, x)$ (whose weight is $2\,\mathrm{wt}(x)$) has weight
     $m$, so $|\mathcal{A}_m(C_{2m})| = 2^m$. When $m \ge 2$ is even, however, the diagonal words
     $(x, x)$ with $\mathrm{wt}(x) = m/2$ also have weight $m$ and are disjoint from $M_{2m,0}$,
     giving $|\mathcal{A}_m(C_{2m})| = 2^m + \binom{m}{m/2} > 2^m$.
  2. The diagonal subspace $\{(x, x) : x \in Q_2^m\}$ contributes $m$ words $(e_j, e_j)$ of weight
     $2$, so $|\mathcal{A}_2(C_{2m})| = m$ for every $m \neq 2$. At $m = 2$ ($n = 4$), all
     $2^2 = 4$ words of $M_{4,0}$ also have weight $m = 2$, giving $|\mathcal{A}_2(C_4)| = 6$
     rather than $4/2 = 2$ (and $6 \neq 2^2 = 4$).
- **Compiling counterexample**:
  `Papers.arxiv_2107_14576.weightDistribution_two_halfDimCounterexampleCode_two`
  (`Papers/arxiv_2107_14576/UniformWeightSpectrum.lean`) proves that at $m = 2$ ($n = 4$),
  `(halfDimCounterexampleCode 2 : Set ((Fin 2 ⊕ Fin 2) → ZMod 2)).weightDistribution 2 = 6`.
- **Amended statements**:
  - `weightDistribution_middle_halfDimCounterexampleCode_of_odd`: $|\mathcal{A}_m(C_{2m})| = 2^m$
    for odd $m$.
  - `weightDistribution_middle_halfDimCounterexampleCode_of_even`:
    $|\mathcal{A}_m(C_{2m})| = 2^m + \binom{m}{m/2}$ for even $m \ge 1$.
  - `weightDistribution_two_halfDimCounterexampleCode_of_ne_two`: $|\mathcal{A}_2(C_{2m})| = m$
    for $m \neq 2$.
  - `weightDistribution_middle_halfDimCounterexampleCode` ($|\mathcal{A}_m(C_{2m})| \ge 2^m$) and
    `weightDistribution_two_halfDimCounterexampleCode` ($|\mathcal{A}_2(C_{2m})| \ge m$), from
    which both qualitative conclusions of the paper
    (`not_hasUniformWeightSpectrum_halfDimCounterexampleCode` and
    `tendsto_weightDistribution_two_halfDimCounterexampleCode`) hold unconditionally.

### 2. Sign of the Fourier Eigenvalue of $g$ When $n \equiv 2 \pmod 4$ (Section 4, `main.tex:406–407`)

- **Source statement (`arXiv:2107.14576v1`, `main.tex:395–407`)**: For even $n = 2m$, the function
  $g : Q_2^n \to \{0, \pm 1\}$ defined by $g(x, x \oplus \bar{1}) = (-1)^{\mathrm{wt}(x)}$ and $0$
  otherwise satisfies $g = \widehat{g}$.
- **Note**: Evaluating the character sum coordinate-pair by coordinate-pair gives
  $\sum_{a \in \mathbb{Z}_2} (-1)^a (-1)^{a z_1 + (a \oplus 1) z_2} = -2 (-1)^{z_1}$ when
  $z_2 = z_1 \oplus 1$ and $0$ otherwise. Multiplying across the $m$ pairs and dividing by
  $2^{n/2} = 2^m$ yields $\widehat{g} = (-1)^m g = (-1)^{n/2} g$. Thus $\widehat{g} = g$ holds
  when $m$ is even ($n \equiv 0 \pmod 4$), whereas $\widehat{g} = -g \neq g$ when $m$ is odd
  ($n \equiv 2 \pmod 4$). In both parity cases $g$ is a $\pm 1$-eigenfunction of the binary
  Fourier transform attaining the minimum support bound $|\mathrm{supp}(g)| = 2^{n/2}$.
- **Compiling counterexample**:
  `Papers.arxiv_2107_14576.binaryFourierTransform_minimalSupportEigenfunction_one_ne`
  (`Papers/arxiv_2107_14576/FourierEigenfunctions.lean`) proves
  `binaryFourierTransform (minimalSupportEigenfunction 1) ≠ minimalSupportEigenfunction 1` for
  $m = 1$ ($n = 2$).
- **Amended statements**:
  - `binaryFourierTransform_minimalSupportEigenfunction`: $\widehat{g} = (-1)^m g$ for all
    $m \in \mathbb{N}$.
  - `binaryFourierTransform_minimalSupportEigenfunction_of_even`: $\widehat{g} = g$ for even $m$.
  - `binaryFourierTransform_minimalSupportEigenfunction_of_odd`: $\widehat{g} = -g$ for odd $m$.
  - `binaryFourierTransform_minimalSupportEigenfunction_eq_pm`: $\widehat{g} = g \lor \widehat{g} =
    -g$ for all $m \in \mathbb{N}$.

### 3. Small-Dimension Equality in Corollary 6 (``, Section 5, `main.tex:433–437`)

- **Source statement (`arXiv:2107.14576v1`, `main.tex:433–437`, ``)**: For even $n$,
  the number of $\frac{n}{2}$-dimensional faces $\Gamma \subset Q_2^n$ such that
  $\Gamma \cap M_{n,0} \neq \varnothing$ is strictly greater than $2^n$.
- **Note**: With $n = 2m$, the proof in `main.tex:438–444` constructs the $2^m \cdot 2^m =
  2^{2m} = 2^n$ intersecting $m$-dimensional faces whose free coordinates choose one coordinate
  from each matched pair $\{i, i + m\}$. Additional intersecting $m$-dimensional faces arise from
  $m$-element free-coordinate sets containing at least one full matched pair $\{i, i + m\}$, which
  exist if and only if $m \ge 2$ ($n \ge 4$). When $m = 1$ ($n = 2$) or $m = 0$ ($n = 0$), no
  $m$-element subset can contain a $2$-element matched pair, so the exact number of intersecting
  $m$-dimensional faces equals $2^n$ rather than exceeding $2^n$.
- **Compiling counterexample**:
  `Papers.arxiv_2107_14576.card_faces_inter_zeroOffsetExtremalSet_one`
  (`Papers/arxiv_2107_14576/CoveringArrays.lean`) proves that at $m = 1$ ($n = 2$), the number of
  $1$-dimensional faces intersecting $M_{2,0}$ equals $4 = 2^2$ (and
  `card_faces_inter_zeroOffsetExtremalSet_zero` proves $1 = 2^0$ at $m = 0$).
- **Amended statements**:
  - `two_pow_le_card_faces_inter_zeroOffsetExtremalSet`: the count is at least $2^{2m}$ for every
    $m \in \mathbb{N}$.
  - `two_pow_lt_card_faces_inter_zeroOffsetExtremalSet`: the count is strictly greater than
    $2^{2m}$ for every $m \ge 2$ (even $n \ge 4$).
  - `card_faces_inter_zeroOffsetExtremalSet_eq_two_pow_iff`: equality with $2^{2m}$ holds if and
    only if $m < 2$.

## Source & Attribution

- **Title**: *On weight spectrum of linear codes*
- **Author(s)**: Vladimir N. Potapov
- **Copyright**: Copyright © 2021 Vladimir N. Potapov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.14576 (`arXiv:2107.14576v1`); DOI: https://doi.org/10.1109/REDUNDANCY52534.2021.9606478; Proceedings of 2021 XVII International Symposium on Problems of Redundancy in Information and Control Systems
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2107.14576v1` (the sole posted version).
- **Carriers**: Linear codes `TauCeti.LinearCode`, Euclidean duals `Submodule.euclideanDual`,
  Hamming weight distributions `Set.weightDistribution`, weight shells `TauCeti.weightShell`,
  Hamming ball volumes `TauCeti.hammingBallVolume`, $q$-ary Krawtchouk polynomials
  `TauCeti.krawtchouk`, finite-abelian discrete Fourier transforms `AddChar.dft`, affine subspaces
  `AffineSubspace`, and combinatorial hypercube faces `Subcube`.
- **Statement discrepancies**: Three minor boundary and parity discrepancies in Sections 3, 4, and
  5 of `arXiv:2107.14576v1` are documented with compiling counterexamples and exact repaired
  statements in `## Formalization Notes`.

## Module Map

| Module | Paper section | Main formalized results |
|:--- |:--- |:--- |
| `Papers/arxiv_2107_14576/WeightSpectrumIdentity.lean` | Section 2 | Normalized discrete Fourier transform `fourierTransform` and binary specialization `binaryFourierTransform`; MacWilliams identities (`macWilliams_dual_weightDistribution`, `weightSum_fourierTransform_eq`, `generating_weightSum_fourierTransform`, `generating_krawtchouk`); Krawtchouk column sum (`sum_krawtchouk_eq`, Proposition `propKr`) and shell reciprocity (`krawtchouk_mul_card_weightShell_comm`, `eqMW3`); functional, $q$-ary subspace, and binary Leont'ev identities (`leontev_functional_identity`, Lemma `lemLeo`; `leontev_subspace_identity`, Corollary `corLeont0`; `leontev_binary_subspace_identity`, `eqLeont`). |
| `Papers/arxiv_2107_14576/UniformWeightSpectrum.lean` | Sections 1 & 3 | Maximum coset weight-shell ratio `uniformSpectrumRatio` ($\alpha(V)$) and `HasUniformWeightSpectrum`; dimension divergence (`tendsto_finrank_direction_atTop_of_hasUniformWeightSpectrum`, `tendsto_finrank_atTop_of_hasUniformWeightSpectrum`); bipartite double-counting bound and subcode monotonicity (`uniformSpectrumRatio_le_of_le`, `hasUniformWeightSpectrum_of_le`, Proposition `unispec2`); full-space bounds over $\mathbb{F}_2$ and general finite fields (`uniformSpectrumRatio_top_le`, `uniformSpectrumRatio_top_field_le`, `hasUniformWeightSpectrum_top_field`); weight-$1$ criterion (`hasUniformWeightSpectrum_of_tendsto_weightDistribution_one`, Corollary `unispec3`); extremal affine codes `extremalAffineCode` ($M_{2m+i, i}$) and half-rate linear counterexample codes `halfDimCounterexampleCode` ($C_{2m}$). |
| `Papers/arxiv_2107_14576/DelsarteKrotovBounds.lean` | Sections 1 & 3 | $t$-weight code predicate `IsFewWeight`; Delsarte's Fourier-support lower bound (`delsarte_support_bound`, `delsarte_support_bound_div`, Theorem `thDelsarte`) and few-weight linear code bound (`delsarte_linearCode_card_le_of_subset_zero_union`, Corollary `corDelsarte`); minimum Fourier-support functional `minFourierSupportCard` ($L(n, q, S)$) and affine code bound (`affineCode_card_le_div_minFourierSupportCard`, `affineCode_card_le_real_div_minFourierSupportCard`, Corollary `corAf1`); Krotov's theorem `krotov_minFourierSupportCard_eq` ($L(n, 2, \{k\}) = 2^{(n + |n - 2k|) / 2}$); single-weight binary affine code bound (`binary_affineCode_card_le_of_subset_weightShell`, Corollary `KrEigen`) and extremal codes `extremalBinaryAffineCode`. |
| `Papers/arxiv_2107_14576/FourierEigenfunctions.lean` | Section 4 | Eigenvalue characterization $\pm 1$ (`eq_one_or_eq_neg_one_of_binaryFourierTransform_eq_smul`); binary support uncertainty bound (`card_le_ncard_support_mul_ncard_support_binaryFourierTransform`, `ebent1`) and $2^{n/2}$ lower bound for nonzero $\pm 1$-eigenfunctions (`two_pow_half_le_ncard_support_of_binaryFourierTransform_eq_pm`); minimal-support construction `minimalSupportEigenfunction` ($g$) with $|\mathrm{supp}(g)| = 2^m$ and $\widehat{g} = (-1)^m g$ (`binaryFourierTransform_minimalSupportEigenfunction`). |
| `Papers/arxiv_2107_14576/CoveringArrays.lean` | Section 5 | $q$-ary covering arrays `IsCoveringArray` and binary hypercube-face characterization `isCoveringArray_zmodTwo_iff_subcube`; affine-face intersection law (`ncard_inter_vaddSubcube_eq_zero_or_two_pow_finrank`, `exists_ncard_inter_vaddSubcube_eq_zero_or_two_pow`, Proposition `pvs111`); bijection `zeroContainingFaceEquiv` for $0$-containing intersecting faces; face-intersection lower bound $\ge 2^{2m}$ for all $m$, strict bound $> 2^{2m}$ for $m \ge 2$ (`two_pow_lt_card_faces_inter_zeroOffsetExtremalSet`, Corollary `corAf5`), and exact boundary values at $m \in \{0, 1\}$. |
| `Papers/arxiv_2107_14576.lean` | Umbrella | Re-exports all modules of `Papers.arxiv_2107_14576`. |
