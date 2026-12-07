# Low Differentially Uniform Permutations from Dobbertin APN Function over $\mathbb{F}_{2^n}$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the cryptographic constructions, differential-uniformity
theorems, algebraic-degree bounds, and nonlinearity bounds of Yan-Ping Wang, WeiGuo Zhang, and
Zhengbang Zha (`arXiv:2103.10687v1`), including unconditional proofs of the cited external theorems
of Dobbertin (2001), Blondeau–Canteaut–Charpin (2011), Calderini (2019), and Carlet (2018).

## Source & Attribution

- **Title**: *Low differentially uniform permutations from Dobbertin APN function over $\mathbb{F}_{2^n}$*
- **Author(s)**: Yan-Ping Wang, WeiGuo Zhang, Zhengbang Zha
- **Copyright**: Copyright © 2021 Yan-Ping Wang, WeiGuo Zhang, Zhengbang Zha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.10687v1 (`arXiv:2103.10687v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2103_10687` | Top-level umbrella exporting all submodules |
| `Papers.arxiv_2103_10687.Defs` | Sections 1–2 definitions (differential uniformity, APN, trace, Walsh transform, nonlinearity, `2`-weight, polynomial representation, algebraic degree, affine/EA/CCZ equivalence, resultant, Dobbertin construction) and core API |
| `Papers.arxiv_2103_10687.SpecialEquation` | Lemma 3.1: non-existence of solutions in $\mathbb{F}_{2^{5k}} \setminus \mathbb{F}_{2^k}$ to $(x+1)^d + x^d = b$ for $b \in \mathbb{F}_{2^k}^*$ |
| `Papers.arxiv_2103_10687.DobbertinAPN` | Unconditional proof of Dobbertin's 2001 APN theorem and bijectivity criterion for $x \mapsto x^d$ over $\mathbb{F}_{2^{5k}}$ |
| `Papers.arxiv_2103_10687.DiffUniformity` | Theorem 3.2, unnumbered Remark after Theorem 3.2, Corollary 3.3, Corollary 3.4, and Blondeau–Canteaut–Charpin APN power proofs |
| `Papers.arxiv_2103_10687.AlgebraicDegree` | Lemma 3.5, affine invariance of algebraic degree, and Proposition 3.6 |
| `Papers.arxiv_2103_10687.Nonlinearity` | Unconditional proof of Carlet's 2018 APN power nonlinearity bound (Lemma 3.7), Gold cubic Walsh sum bounds, and Proposition 3.8 |
| `Papers.arxiv_2103_10687.Witnesses` | Concrete non-vacuity witnesses on finite-field towers $\mathbb{F}_{2^k} \subset \mathbb{F}_{2^{5k}}$ (`GaloisField 2 k` and `FiniteField.Extension`) for every headline result and counterexample |

## Correspondence with Source Paper (`arXiv:2103.10687v1`)

All declarations reside in `namespace Papers.arxiv_2103_10687`.

| Paper Item (`main.tex`) | Lean Declaration(s) | Status |
| --- | --- | --- |
| Section 1: $D_a f$, $\delta_f(a,b)$, $\delta_f$, $\omega_i(f)$, APN | `derivative`, `diffCount`, `diffUniformity`, `diffSpectrumCount`, `diffSpectrum`, `IsAPN` | Formalized |
| Definition 2.1: relative and absolute trace | `relTrace`, `absTrace`, `algebraMap_relTrace_eq_sum_pow` (via `Mathlib`'s `Algebra.trace`) | Formalized |
| Definition 2.2: Walsh transform, spectrum, $\mathcal{NL}(f)$ | `walshTransformInt`, `walshTransform`, `walshSpectrum`, `nonlinearity` | Formalized |
| Definition 2.3: $2$-weight, polynomial representation, $\deg(f)$ | `twoWeight`, `polyRepr`, `algDeg`, `hasTermOfAlgDeg` | Formalized |
| Definition 2.4: affine, EA, and CCZ equivalence | `AffineEquivFn`, `EAEquiv`, `fnGraph`, `CCZEquiv`, `eaEquiv_of_affineEquivFn`, `cczEquiv_of_eaEquiv`, `cczEquiv_symm_perm` | Formalized |
| Definition 2.5: polynomial resultant | `polyResultant` (via `Mathlib`'s `Polynomial.resultant`) | Formalized |
| Dobbertin (2001) [`Hans2001`]: bijectivity and APN property of $x^d$ | `dobbertin_bijective_iff`, `dobbertin_isAPN` | Proved unconditionally |
| Lemma 3.1 | `dobbertin_special_eq_no_solution`, `dobbertin_deriv_notMem_subfield` | Proved |
| Theorem 3.2 | `dobbertinModified_bijective`, `theorem_cons_apn`, `theorem_cons_four`, `theorem_cons_six` | Proved (see Notes) |
| Remark after Theorem 3.2 (even $k$ / non-permutation $g$) | `dobbertinModified_bijective_iff`, `remark_even_not_bijective`, `remark_not_bijective_of_not_bijective` | Proved |
| Corollary 3.3 | `coprime_two_pow_sub_one_of_coprime`, `corollary_power_apn_or_four`, `corollary_power_four`, `corollary_power_six` | Proved (see Notes) |
| Blondeau–Canteaut–Charpin (2011) [`BCC2011`] | `pow_three_isAPN`, `pow_two_pow_add_one_isAPN`, `pow_two_pow_half_succ_sub_one_isAPN`, `pow_two_pow_pred_sub_one_isAPN` | Proved unconditionally |
| Corollary 3.4 | `corollary_diff4_k_sub_one`, `corollary_diff4_half_succ`, `corollary_diff4_two` | Proved (see Notes) |
| Lemma 3.5 (Calderini 2019) | `hasTermOfAlgDeg_iff`, `hasTermOfAlgDeg_zero_iff_of_algDeg_lt` | Proved (see Notes) |
| Proposition 3.6 | `algDeg_affine_equiv_eq`, `prop_deg_k_sub_one`, `prop_deg_half_succ`, `prop_deg_two`, `exists_affineEquiv_deg_add_cube_eq_two` | Proved |
| Lemma 3.7 (Carlet 2018) | `sum_walshTransformInt_pow_four_le_of_isAPN`, `apn_pow_nonlinearity_ge_odd`, `apn_pow_nonlinearity_ge_even` | Proved unconditionally |
| Proposition 3.8 | `walshTransformInt_cube_sq_le_odd`, `walshTransformInt_cube_sq_le_even`, `prop_nonlinearity_odd`, `prop_nonlinearity_even` | Proved |

*Note*: The unnumbered Remark after Proposition 3.6 and Tables 1–2 present MAGMA computational
tabulations and conjectures over $\mathbb{F}_{2^{10}}$ and $\mathbb{F}_{2^{15}}$ rather than
proved claims; all proved mathematical theorems, lemmas, propositions, corollaries, and analytical
remarks in the paper are formally verified.

## Formalization Notes

During formal verification of `arXiv:2103.10687v1`, four boundary conditions in the stated
hypotheses/conclusions required slight sharpening for full logical precision; each is accompanied
by a compiling counterexample theorem under standard Lean axioms and a proved sharp statement:

1. **Theorem 3.2(i) and Corollaries 3.3(i), 3.4 — APN case gives $\delta_f \le 4$ rather than
   strict equality $\delta_f = 4$** (`main.tex:327`, `main.tex:405`, `main.tex:414`,
   `arXiv:2103.10687v1`): In Theorem 3.2(i), when $g$ is a differentially $4$-uniform permutation,
   we indeed obtain exact equality $\delta_f = 4$ (`theorem_cons_four`, `corollary_power_four`),
   and likewise $\delta_f = 6$ when $\delta_g = 6$ (`theorem_cons_six`, `corollary_power_six`).
   However, when $g$ is an APN permutation ($\delta_g = 2$), the modification only guarantees
   $\delta_f \le 4$ (consistent with Calderini's at-most-$4$-uniformity convention in
   `[CM2019, Prop. 3.1]`), and need not attain $4$: taking the APN permutation $g(x) = x^3$
   (corresponding to $m = 2$, $\mathcal{L}_1 = \mathcal{L}_2 = \mathrm{id}$ in Corollaries 3.3 and
   3.4) leaves $f(x) = x^d$ unmodified everywhere on $\mathbb{F}_{2^{5k}}$, so $\delta_f = 2 \neq 4$.
   This is verified for every odd $k \ge 1$ in
   `Papers.arxiv_2103_10687.theorem_cons_apn_exact_four_counterexample` (and instantiated on
   $\mathbb{F}_{2^3} \subset \mathbb{F}_{2^{15}}$ in
   `Papers.arxiv_2103_10687.witness_boundary_counterexamples`).

2. **Corollary 3.3 — positivity $m \ge 1$** (`main.tex:402`,
   `arXiv:2103.10687v1`): The statement says "$m$ be an integer" with $\gcd(k, m) = 1$, without
   explicitly stating $m \ge 1$. At $k = 1$, $m = 0$, both $\mathrm{Odd}(1)$ and
   $\gcd(1, 0) = 1$ hold, and $x \mapsto x^{2^0 - 1} = x^0 \equiv 1$ is trivially APN over
   $\mathbb{F}_2$, yet $g$ (and hence $f$) fails to be a permutation. This boundary case is
   verified in `Papers.arxiv_2103_10687.corollary_power_m_zero_counterexample`, and
   `corollary_power_apn_or_four`, `corollary_power_four`, and `corollary_power_six` are proved
   under the natural hypothesis `1 ≤ m`.

3. **Corollary 3.4 — $k \ge 3$ for the case $m = k - 1$** (`main.tex:414`,
   `arXiv:2103.10687v1`): For $m = (k+1)/2$ and $m = 2$, Corollary 3.4 holds for every odd $k \ge 1$
   (`corollary_diff4_half_succ`, `corollary_diff4_two`). For $m = k - 1$, the case $k = 1$ gives
   $m = 0$ and the constant function $x^0 \equiv 1$, so $f$ is not a permutation; this is verified
   in `Papers.arxiv_2103_10687.corollary_diff4_k_one_counterexample`, and
   `corollary_diff4_k_sub_one` is proved for all odd $k \ge 3$.

4. **Lemma 3.5 — boundary $t < n$** (`main.tex:428-430`, `arXiv:2103.10687v1`):
   For $0 \le t < n$, the equivalence between having a monomial of degree $n - t$ and the existence
   of $s$ with $\omega_2(s) = t$ and $\sum_{x \in \mathbb{F}_{2^n}} f(x) x^s \neq 0$ holds
   unconditionally (`hasTermOfAlgDeg_iff`). At the boundary $t = n$ (degree $n - n = 0$),
   $\sum_{x \in \mathbb{F}_{2^n}} f(x) x^{2^n - 1} = a_0 + a_{2^n - 1}$, so the function
   $f(x) = 1 + x^{2^n - 1}$ has a nonzero constant term ($a_0 = 1$) while
   $\sum_{x \in \mathbb{F}_{2^n}} f(x) x^s = 0$ for every $s$ with $\omega_2(s) = n$. This is
   verified for every $n \ge 1$ in
   `Papers.arxiv_2103_10687.lemma_deg_boundary_counterexample`; under the additional hypothesis
   $\deg(f) < n$ (which holds for every permutation when $n \ge 2$), the $t = n$ case also holds
   (`hasTermOfAlgDeg_zero_iff_of_algDeg_lt`).

*Proof detail in Proposition 3.8 (`main.tex:515`)*: The intermediate inequality
$\bigl|\sum_{x \in \mathbb{F}_{2^k}} (-1)^{\mathrm{Tr}(ux + vx^3)}\bigr| \le 2^{(k+1)/2}$
(odd $k$) or $2^{(k+2)/2}$ (even $k$) requires $\mathrm{Tr}_{L/K}(v) \neq 0$ (when
$\mathrm{Tr}_{L/K}(v) = \mathrm{Tr}_{L/K}(u) = 0$, the sum equals $2^k$). Proposition 3.8 itself
holds unconditionally as stated: in `prop_nonlinearity_odd` and `prop_nonlinearity_even`, we split
on $\mathrm{Tr}_{L/K}(v) = 0$, in which case the two subfield sums
$\sum_{x \in K} (-1)^{\mathrm{Tr}(ux + vx^3)}$ and $\sum_{x \in K} (-1)^{\mathrm{Tr}(ux + vg(x))}$
cancel identically by transitivity of the trace (`absTrace_eq_absTrace_relTrace`).
