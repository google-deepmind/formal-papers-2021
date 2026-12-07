# Cocompact imbedding theorem for functions of bounded variation into Lorentz spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lin Zhao, *Cocompact imbedding theorem for functions of bounded variation into Lorentz spaces* (`arXiv:2112.02327v1`, `BV.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three minor statement discrepancies in Lin Zhao, *Cocompact imbedding theorem for functions of bounded variation into Lorentz spaces* (`arXiv:2112.02327v1`, `BV.tex`), together with compiling Lean counterexamples in [`Errata.lean`](Papers/arxiv_2112_02327/Errata.lean) and the sharp amended statements formalized in [`Prelims.lean`](Papers/arxiv_2112_02327/Prelims.lean), [`ProfileDecomposition.lean`](Papers/arxiv_2112_02327/ProfileDecomposition.lean), and [`Counterexample.lean`](Papers/arxiv_2112_02327/Counterexample.lean).

### 1. Chain-Rule Constant in Eq. `(1.17)` (`BV.tex`, Section 1, lines 139–142)

- **Source statement (`arXiv:2112.02327v1`, `BV.tex:139-142`)**: Property 2 states that for $\varphi \in C^1(\mathbb{R})$ and $u \in \dot{BV}(\mathbb{R}^N)$,
  $$\|D\varphi(u)\| \le \|\varphi\|_{L^\infty}\|Du\|.$$
- **Note**: The constant on the right-hand side is written as $\|\varphi\|_{L^\infty}$ instead of the Lipschitz constant $\|\varphi'\|_{L^\infty}$, and the normalization $\varphi(0) = 0$ is needed for $\varphi(u)$ to vanish at infinity when $N \ge 2$. Note that in Step 2 (`BV.tex:207`), the author applies the bound with the correct factor $\|\chi'\|_{L^\infty}$.
- **Counterexample (`Errata.lean`, `erratum_chain_rule_sup_norm_counterexample`)**: For $N \ge 2$, $\varphi(t) = \sin(2t)$ satisfies $\varphi \in C^\infty(\mathbb{R})$, $\varphi(0) = 0$, and $\|\varphi\|_{L^\infty} = 1$, while for $u(x) = \frac{\pi}{12}\theta(x)$ with a smooth radial bump $\theta$ supported in $B(0, 2)$ and equal to $1$ on $B(0, 1)$, we have $0 < \|Du\|(\mathbb{R}^N) < \infty$ and $2\cos(2u(x)) \ge \sqrt{3} > \frac{3}{2}$ everywhere, yielding
  $$|D(\varphi \circ u)|(\mathbb{R}^N) \ge \frac{3}{2}|Du|(\mathbb{R}^N) > \|\varphi\|_{L^\infty}|Du|(\mathbb{R}^N).$$
- **Amended statement (`Prelims.lean`, `lipschitz_comp_memDotBV`)**: For any globally $L$-Lipschitz function $g : \mathbb{R} \to \mathbb{R}$ with $g(0) = 0$ and any $u \in \dot{BV}(\mathbb{R}^N)$, $g \circ u \in \dot{BV}(\mathbb{R}^N)$ and $|D(g \circ u)|(\mathbb{R}^N) \le L\,|Du|(\mathbb{R}^N)$.

### 2. Group Inverse and Parameter Separation in Theorem 2.4 (`BV.tex`, Section 2, lines 232–236)

- **Source statement (`arXiv:2112.02327v1`, `BV.tex:232-236`)**: Theorem 2.4 writes the frame orthogonality condition as
  $$|j_k^{(n)} - j_k^{(m)}| + |y_k^{(n)} - y_k^{(m)}| \to \infty \quad (m \ne n)$$
  and states that along a subsequence,
  $$g[-j_k^{(n)}, -y_k^{(n)}] u_k \rightharpoonup w^{(n)} \quad \text{as } k \to \infty.$$
- **Note**: For the scaling-translation operator $(g[j, y]w)(x) = 2^{(N-1)j} w(2^j(x - y))$, the group law is $g[j_1, y_1] \circ g[j_2, y_2] = g[j_1 + j_2, y_1 + 2^{-j_1} y_2]$, so the inverse operator is
  $$g[j, y]^{-1} = g[-j, -2^j y],$$
  not $g[-j, -y]$. Likewise, asymptotic orthogonality of two frames $(j_k^{(n)}, y_k^{(n)})$ and $(j_k^{(m)}, y_k^{(m)})$ requires the scale-invariant separation
  $$|j_k^{(n)} - j_k^{(m)}| + 2^{j_k^{(n)}}|y_k^{(n)} - y_k^{(m)}| \to \infty$$
  (equivalently, $(g[j_k^{(n)}, y_k^{(n)}])^{-1} g[j_k^{(m)}, y_k^{(m)}] \rightharpoonup 0$ in the strong operator topology of $\dot{BV}(\mathbb{R}^N)$).
- **Counterexample (`Errata.lean`, `erratum_profile_unshifted_inverse_counterexample`, `erratum_profile_unrescaled_separation_diverges`)**: Fix a nonzero smooth radial bump $w_0 \in \dot{BV}(\mathbb{R}^N)$, a unit vector $e_0 \in \mathbb{R}^N$, $j_k = k$, $y_k = e_0$, and $u_k = g[k, e_0]w_0$. Then $\|u_k\|_{\dot{BV}} = \|w_0\|_{\dot{BV}} > 0$ and $\|u_k\|_{L^{1^\ast, q}} = \|w_0\|_{L^{1^\ast, q}} > 0$ for all $k$, and the true inverse $g[-k, -2^k e_0]u_k = w_0$ has weak limit $w_0 \ne 0$, whereas the unshifted operator $g[-k, -e_0]u_k = g[0, (2^k - 1)e_0]w_0$ translates the support to spatial infinity and converges weakly to $0$. Moreover, for $j_k^{(1)} = k, y_k^{(1)} = 0$ and $j_k^{(2)} = k, y_k^{(2)} = 2^{-k}e_0$, we have $|j_k^{(1)} - j_k^{(2)}| + |y_k^{(1)} - y_k^{(2)}| = 2^{-k} \to 0$ even though $(g[j_k^{(1)}, y_k^{(1)}])^{-1} g[j_k^{(2)}, y_k^{(2)}]w_0 = g[0, e_0]w_0 \ne 0$; conversely (`erratum_profile_unrescaled_separation_diverges`), for $j_k^{(1)} = j_k^{(2)} = -k$, $y_k^{(1)} = 0$, $y_k^{(2)} = 2^k e_0$, the unrescaled separation $|j_k^{(1)} - j_k^{(2)}| + |y_k^{(1)} - y_k^{(2)}| = 2^k \to \infty$ while the scale-invariant separation is identically $1$ and $(g[j_k^{(1)}, y_k^{(1)}])^{-1} g[j_k^{(2)}, y_k^{(2)}]w_0 = g[0, e_0]w_0 \ne 0$.
- **Amended statement (`ProfileDecompositionCore.lean`, `IsOrthogonalScaleShift`; `ProfileDecomposition.lean`, `dotBV_profile_decomposition`)**: Theorem 2.4 is formalized using the exact group inverse `(DotBV.scaleShift (j n k) (y n k)).symm` ($= g[-j_k^{(n)}, -2^{j_k^{(n)}} y_k^{(n)}]$) and scale-invariant separation $|j_k^{(n)} - j_k^{(m)}| + 2^{j_k^{(n)}} \|y_k^{(n)} - y_k^{(m)}\| \to \infty$.

### 3. Jump Cancellation in Eq. `(3.4)` (`BV.tex`, Section 3, line 271)

- **Source statement (`arXiv:2112.02327v1`, `BV.tex:271`)**: For $\phi = \mathbf{1}_{\{1 < |x| \le 2\}}$, $v_i = g[i, 0]\phi$, and $u_n = \frac{1}{n}\sum_{i=1}^n v_i$, eq. `(3.4)` writes
  $$\|u_n\|_{\dot{BV}} = \left\|\frac{1}{n}\sum_{i=1}^n v_i\right\|_{\dot{BV}} = \frac{1}{n}\sum_{i=1}^n \|v_i\|_{\dot{BV}} = \|\phi\|_{\dot{BV}}.$$
- **Note**: Adjacent dyadic annuli $2^{-i} < |x| \le 2^{-(i-1)}$ share the sphere $|x| = 2^{-i}$, where the positive jump of $v_i$ ($+2^{i(N-1)}$) and the negative jump of $v_{i+1}$ ($-2^{(i+1)(N-1)}$) partially cancel. Thus equality holds for $n = 1$, whereas for every $n \ge 2$ one has strictly $\|u_n\|_{\dot{BV}} < \|\phi\|_{\dot{BV}}$ (specifically, $\|u_n\|_{\dot{BV}} = \frac{n \cdot 2^{N-1} - (n - 1) + 1}{n(2^{N-1} + 1)} \|\phi\|_{\dot{BV}} < \|\phi\|_{\dot{BV}}$). Because the upper bound $\|u_n\|_{\dot{BV}} \le \|\phi\|_{\dot{BV}}$ still holds uniformly in $n$, the Section 3 counterexample to cocompactness at $q = 1$ remains completely valid.
- **Counterexample & exact formula (`Counterexample.lean`, `norm_counterexampleSeq`, `norm_counterexampleSeq_le`; `Errata.lean`, `erratum_counterexample_bv_norm_cancellation`)**: Proves the exact closed-form $\dot{BV}(\mathbb{R}^N)$ norm of the Cesàro average and verifies equality for $1$ term and strict inequality for $\ge 2$ terms.

## Source & Attribution

- **Title**: *Cocompact imbedding theorem for functions of bounded variation into Lorentz spaces*
- **Author(s)**: Lin Zhao
- **Copyright**: Copyright © 2021 Lin Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.02327 (`arXiv:2112.02327`); arXiv math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, preliminary embeddings, cocompactness theorems, profile decomposition, and endpoint counterexamples of `arXiv:2112.02327v1` (`BV.tex`) under standard Lean axioms, formulated on `EuclideanSpace ℝ (Fin N)`, `TauCeti.BV`, `BoundedVariation.DotBV`, `TauCeti.D1p0`, and `MeasureTheory.eLorentzNorm` / `MeasureTheory.MemLorentz`:

1. **Preliminaries & Scaling-Translation Group (Section 1)**:
   - Finite-measure Lorentz embeddings (`lorentz_inclusion_of_finite_measure`, Lemma 1.1), bounded Lipschitz $BV(\Omega) \hookrightarrow L^{1^\ast, q}(\Omega)$ embeddings (`bv_boundedLipschitz_lorentz_embedding`, Lemma 1.4), and global $\dot{BV}(\mathbb{R}^N) \hookrightarrow L^{1^\ast, 1}(\mathbb{R}^N)$ ($N \ge 2$) and $\dot{BV}(\mathbb{R}) \hookrightarrow L^\infty(\mathbb{R})$ ($N = 1$) embeddings (`dotBV_lorentz_embedding`, `dotBV_lInf_embedding_dim_one`, Lemma 1.7).
   - Isometric invariance of $\dot{BV}(\mathbb{R}^N)$ and $L^{1^\ast, q}(\mathbb{R}^N)$ under the dyadic scaling-translation group $\mathcal{D} = \{g[j, y] : u \mapsto 2^{(N-1)j} u(2^j(\cdot - y))\}$ (`scaleShift_isometry_dotBV_and_lorentz`, Property 1), Lipschitz chain rule (`lipschitz_comp_memDotBV`, Property 2), and $\mathcal{D}$-vanishing / cocompactness (`IsScaleShiftVanishing`, `IsScaleShiftCocompact`, Definition 1.8).
2. **Cocompact Embeddings (Section 2, Theorems 2.1 & 2.3, Remark 2.2)**:
   - Unit-cube lattice localization for sequences uniformly bounded in $L^\infty(\mathbb{R}^N)$ and $L^1(\mathbb{R}^N)$ (`cocompact_of_bdd_LInf_L1`, Step 1), smooth dyadic level-set cutoffs and the four-residue-class total variation bound (`tsum_totalVariationOn_cutoffDyadic_le`, Step 2), cocompactness of $\dot{BV}(\mathbb{R}^N) \hookrightarrow L^{1^\ast, q}(\mathbb{R}^N)$ for $N \ge 2$ and $1 < q \le 1^\ast$ (`dotBV_cocompact_of_le_oneStar`, Theorem 2.1), extension to $1^\ast < q \le \infty$ (`dotBV_cocompact`, Remark 2.2), and cocompactness of $\dot{W}^{1,1}(\mathbb{R}^N) \hookrightarrow L^{1^\ast, q}(\mathbb{R}^N)$ for $1 < q \le \infty$ (`d1p0_cocompact`, Theorem 2.3).
3. **Profile Decomposition in $\dot{BV}(\mathbb{R}^N)$ (Section 2, Theorem 2.4)**:
   - Weak sequential compactness in $\dot{BV}(\mathbb{R}^N)$ (`exists_subseq_tendstoWeak_dotBV`), asymptotic orthogonality of scaling-translation frames (`IsOrthogonalScaleShift`), energy splitting (`tsum_norm_profile_le_liminf`), uniform series convergence in $\dot{BV}(\mathbb{R}^N)$ (`tendstoUniformly_sum_scaleShift`), and greedy bubble extraction (`dotBV_profile_decomposition`, Theorem 2.4).
4. **Endpoint Counterexample at $q = 1$ (Section 3)**:
   - Explicit Cesàro averages $u_n = \frac{1}{n+1}\sum_{i=1}^{n+1} g[i, 0]\mathbf{1}_{\{1 < \|x\| \le 2\}}$ that are $\mathcal{D}$-vanishing in $\dot{BV}(\mathbb{R}^N)$ (`isScaleShiftVanishing_counterexampleSeq`), converge to $0$ in $L^{1^\ast, q}(\mathbb{R}^N)$ for all $q > 1$ (`tendsto_eLpNorm_oneStar_counterexampleSeq`), yet remain bounded away from $0$ in $L^{1^\ast, 1}(\mathbb{R}^N)$ by pairing against $\|x\|^{-1} \in L^{N, \infty}(\mathbb{R}^N)$ (`lintegral_counterexampleSeq_div_norm_ge`, `not_isScaleShiftCocompact_one`).

Three minor statement discrepancies in `arXiv:2112.02327v1` (the chain-rule constant in eq. `(1.17)`, the group-inverse translation sign/scaling and parameter separation in Theorem 2.4, and strict inequality in eq. `(3.4)`) are documented with compiling counterexamples and amended formulations in `## Formalization Notes`.

## Section-to-Module Map

| Source Section (`BV.tex`) | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Root export | [`Papers/arxiv-2112.02327.lean`](Papers/arxiv_2112_02327/) | Re-exports all paper modules under `Papers.arxiv_2112_02327` |
| Section 1 (Lemmas 1.1, 1.4, 1.7; Properties 1–2; Def. 1.8) | [`Prelims.lean`](Papers/arxiv_2112_02327/Prelims.lean) | `IsScaleShiftVanishing`, `IsScaleShiftCocompact`, `lorentz_inclusion_of_finite_measure`, `bv_boundedLipschitz_lorentz_embedding`, `dotBV_lorentz_embedding`, `dotBV_lInf_embedding_dim_one`, `scaleShift_isometry_dotBV_and_lorentz`, `lipschitz_comp_memDotBV` |
| Section 2, Theorem 2.1 (Step 1) | [`CocompactStep1.lean`](Papers/arxiv_2112_02327/CocompactStep1.lean) | `cocompact_of_bdd_LInf_L1` |
| Section 2, Theorem 2.1 (Step 2 cutoffs) | [`CocompactCutoff.lean`](Papers/arxiv_2112_02327/CocompactCutoff.lean) | `cutoffBase`, `cutoffDyadic`, `tsum_totalVariationOn_cutoffDyadic_le` |
| Section 2, Theorem 2.1, Remark 2.2, Theorem 2.3 | [`Cocompact.lean`](Papers/arxiv_2112_02327/Cocompact.lean) | `dotBV_cocompact_of_le_oneStar`, `dotBV_cocompact`, `d1p0ScaleShift`, `IsD1p0ScaleShiftVanishing`, `IsD1p0ScaleShiftCocompact`, `d1p0_cocompact` |
| Section 2, Theorem 2.4 (weak compactness & frame orthogonality) | [`ProfileDecompositionCore.lean`](Papers/arxiv_2112_02327/ProfileDecompositionCore.lean) | `exists_subseq_tendstoWeak_dotBV`, `IsOrthogonalScaleShift`, `tendstoWeak_scaleShift_symm_comp_zero`, `variationMeasure_singleton_eq_zero` |
| Section 2, Theorem 2.4 (energy splitting & uniform series) | [`ProfileDecompositionEnergy.lean`](Papers/arxiv_2112_02327/ProfileDecompositionEnergy.lean) | `tsum_norm_profile_le_liminf`, `tendstoUniformly_sum_scaleShift` |
| Section 2, Theorem 2.4 (maximal profile norm) | [`ProfileDecompositionFrames.lean`](Papers/arxiv_2112_02327/ProfileDecompositionFrames.lean) | `achievableProfileNorms`, `maxProfileNorm`, `isScaleShiftVanishing_of_maxProfileNorm_eq_zero` |
| Section 2, Theorem 2.4 (profile decomposition) | [`ProfileDecomposition.lean`](Papers/arxiv_2112_02327/ProfileDecomposition.lean) | `dotBV_profile_decomposition` |
| Section 3 (counterexample at $q = 1$) | [`Counterexample.lean`](Papers/arxiv_2112_02327/Counterexample.lean) | `annulusIndicator`, `φDotBV`, `dyadicAnnulusElement`, `counterexampleSeq`, `norm_counterexampleSeq`, `tendsto_eLpNorm_oneStar_counterexampleSeq`, `lintegral_counterexampleSeq_div_norm_ge`, `not_tendsto_eLorentzNorm_one_counterexampleSeq`, `isScaleShiftVanishing_counterexampleSeq`, `not_isScaleShiftCocompact_one` |
| Statement discrepancies (`arXiv:2112.02327v1`) | [`Errata.lean`](Papers/arxiv_2112_02327/Errata.lean) | `erratum_chain_rule_sup_norm_counterexample`, `erratum_profile_unshifted_inverse_counterexample`, `erratum_profile_unrescaled_separation_diverges`, `erratum_counterexample_bv_norm_cancellation` |
