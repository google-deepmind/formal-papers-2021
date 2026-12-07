# Formalization of *The Density of Tuples Restricted by Relatively r-Prime Conditions* (`arXiv:2106.14061v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This folder contains a Lean 4 formalization of Brian D. Sittinger and Vickie V. Chen, *"The Density of Tuples Restricted by Relatively r-Prime Conditions"* (`arXiv:2106.14061v2`), proving every definition, lemma, proposition, theorem, and corollary under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatized theorems.

## Formalization Notes

The notes below record mathematical discrepancies observed while formalizing Brian D. Sittinger and Vickie V. Chen, *"The Density of Tuples Restricted by Relatively r-Prime Conditions"* (`arXiv:2106.14061v2`, `main.tex`), together with the corresponding compiling Lean counterexamples and amended formulations.

### 1. Extraneous $\mathfrak{N}(\mathfrak{p}^r)^k$ and $(q^{r\deg f})^k$ Factors in Residue Counts

- **Location (`arXiv:2106.14061v2`)**: `main.tex` lines 141, 171, 176, 183, 205 (Section 2, Proposition 2.3 and proof of Lemma 2.4) and lines 340, 364, 367, 373 (Section 3, Proposition 3.3).
- **Note**: For a finite quotient $Q$ (either $\mathcal{O}/\mathfrak{p}^r$ or $\mathbb{F}_q[x]/\langle f^r \rangle$), the number of $m$-tuples in $Q^m$ whose zero coordinates form a fixed strongly independent $k$-subset $S \subseteq \{1,\dots,m\}$ is $(|Q| - 1)^{m - k}$, because the $k$ coordinates in $S$ are fixed to $0$ and the remaining $m - k$ coordinates range independently over $Q \setminus \{0\}$. Summing over the $i_k(H)$ choices of $S$ yields $|A_k| = i_k(H)(|Q| - 1)^{m - k}$. The preprint writes an extra factor $\mathfrak{N}(\mathfrak{p}^r)^k$ (respectively $(q^{r\deg f})^k$), which enters Proposition 2.3 (`main.tex` line 141) and Proposition 3.3 (`main.tex` line 340) as well as the intermediate $|J|$ formulas (`main.tex` lines 176 and 367).
- **Lean counterexamples**:
  - `Papers.arxiv_2106_14061.exists_zeroIndepTupleSet_zmod2_erratum_witness` ([NumberFieldDensity.lean](Papers/arxiv_2106_14061/NumberFieldDensity.lean)): for `Q = ZMod 2`, `m = 2`, `k = 1`, and the empty $1$-uniform hypergraph on `Fin 2`, `Nat.card ↥(zeroIndepTupleSet H (ZMod 2) 1) = 2 ≠ 4`.
  - `Papers.arxiv_2106_14061.sec3_residue_count_witness_zmod_two` ([FunctionFieldDensity.lean](Papers/arxiv_2106_14061/FunctionFieldDensity.lean)): over `(ZMod 2)[X]` with `V = Fin 2`, `H = complete 2 (Fin 2)`, `r = 1`, and `S = {X}`, $|A_1^{(X)}| = 2 \neq 4$ and $|E_{\{X\}} \cap \mathcal{M}_1| = 3 \neq 5$.
- **Formalization**: Omit $\mathfrak{N}(\mathfrak{p}^r)^k$ and $(q^{r\deg f})^k$ from $|A_k|$, Proposition 2.3, and Proposition 3.3, as formalized in `UniformHypergraph.natCard_zeroIndepTupleSet`, `ncard_relRPrimeOverSet_inter_tupleBox_mul_prodPrimePow`, and `ncard_polyRelRPrimeOverSet_inter_polyTupleBox`.

### 2. Placement of $p^{rm(n - D_p)}$ in Proposition 2.3

- **Location (`arXiv:2106.14061v2`)**: `main.tex` lines 141, 176, 182, 205 (Proposition 2.3 and proof of Lemma 2.4), contradicting line 156.
- **Note**: In the proof of Proposition 2.3 (`main.tex` line 156), the CRT kernel factor $\prod_{p \in S} p^{rm(n - D_p)}$ (where $n = [K:\mathbb{Q}]$ and $D_p = \sum_{\mathfrak{p} \mid \langle p \rangle} f_{\mathfrak{p}}$) is taken once per rational prime $p \in S$. However, the proposition statement (`main.tex` line 141) and lines 176, 182, and 205 move $p^{rm(n - D_p)}$ inside $\prod_{\mathfrak{p} \mid \langle p \rangle,\, p \in S}$, repeating that factor $g_p$ times (once per prime ideal $\mathfrak{p}$ above $p$). Whenever a prime $p \in S$ has $g_p \ge 2$ primes above it and $D_p < n$ (i.e., $p$ ramifies with more than one prime factor above $p$), the two formulas differ by $p^{rm(n - D_p)(g_p - 1)}$.
- **Lean counterexample**: `Papers.arxiv_2106_14061.cyclotomic20_primesOverNat_five_erratum_witness` ([NumberFieldDensity.lean](Papers/arxiv_2106_14061/NumberFieldDensity.lean)) in $K = \mathbb{Q}(\zeta_{20})$ (`CyclotomicField 20 ℚ`) at $p = 5$ ($n = 8$, $e = 4$, $f = 1$, $g = 2$, $D_5 = 2 < 8$): for $m = 1, r = 1, H = \emptyset$ and $S = \{5\}$, the exact cardinality is $2^8 \cdot 5^8$, whereas placing $5^{8 - 2}$ inside $\prod_{\mathfrak{p} \mid \langle 5 \rangle}$ gives $2^8 \cdot 5^{14}$.
- **Formalization**: Keep $\prod_{p \in S} p^{rm(n - D_p)}$ outside the inner product over $\mathfrak{p} \mid \langle p \rangle$, matching `main.tex` line 156 and `ncard_relRPrimeOverSet_inter_tupleBox_mul_prodPrimePow`.

### 3. Overly Strong Coordinatewise Inclusion in the Proof of Theorem 1.5

- **Location (`arXiv:2106.14061v2`)**: `main.tex` lines 257–259 (proof of Theorem 1.5).
- **Note**: The proof claims $E_t \setminus E \subseteq \bigcup_{\mathfrak{p} \succ p_t} \prod_{i=1}^m \mathfrak{p}^r$, asserting that any tuple in $E_t \setminus E$ has all $m$ entries in some $\mathfrak{p}^r$ lying above a prime greater than $p_t$. For $j < m$, membership in $E_t \setminus E$ only requires the $j$ entries belonging to some hyperedge $e \in E(H)$ to lie in $\mathfrak{p}^r$; the remaining $m - j$ entries need not lie in $\mathfrak{p}^r$ (or even any prime ideal).
- **Lean counterexample**: `Papers.arxiv_2106_14061.exists_relRPrimeOverSet_sdiff_erratum_witness_rat` ([NumberFieldDensity.lean](Papers/arxiv_2106_14061/NumberFieldDensity.lean)) over $K = \mathbb{Q}$ with $H = K_3^{(2)}$, $r = 1$, and $t = 1$ ($S_1 = \{2\}$): the tuple $z = (3, 3, 1)$ lies in $E_1 \setminus E$ yet avoids $(\mathfrak{p}^1)^3$ for every height-one prime $\mathfrak{p}$ of $\mathcal{O}_{\mathbb{Q}}$ because $1 \notin \mathfrak{p}$.
- **Formalization**: Cover $(E_t \setminus E) \cap \mathcal{O}_{\mathcal{B}}[M]^m$ over hyperedges $e \in E(H)$ and height-one primes $\mathfrak{p}$ above rational primes outside $S_t$ satisfying $\forall v \in e,\, z_v \in \mathfrak{p}^r$ (bounding tuples vanishing identically on an edge separately), as formalized in `hasBoxDensity_relRPrimeSet_two_le`, and handle $j = 1, r = 1$ via prime-ideal zeta divergence.

### 4. The $j = 1$ Case in the Bernoulli Bound of Theorem 1.6

- **Location (`arXiv:2106.14061v2`)**: `main.tex` lines 430–437 (proof of Theorem 1.6; note also $r$ omitted on line 436, degree $\ge t$ vs. $j > t$ on lines 440/453, and $\overline{\mathbb{D}}(E \setminus E_t)$ on line 475).
- **Note**: Theorem 1.6 (`main.tex` lines 99 and 420) assumes $r, j, m \in \mathbb{N}$ with $j \le m$ and $rm \ge 2$, which includes $j = 1$ (e.g., $j = 1, m \ge 2$ or $j = 1, r \ge 2$). In the proof (`main.tex` line 430), the lower bound $\sum_{k=0}^m i_k(H) x^k (1-x)^{m-k} \ge (1-x)^m + mx(1-x)^{m-1}$ implicitly uses $i_1(H) = m$ and yields $\mathbb{D}(K_f) \le ((m-1)/q^{r\deg f})^2$ (`main.tex` line 437). When $j = 1$ and $H$ contains a $1$-edge, $i_1(H) < m$ and the quadratic upper bound fails.
- **Lean counterexample**: `Papers.arxiv_2106_14061.sec3_j_eq_one_bernoulli_witness` ([FunctionFieldDensity.lean](Papers/arxiv_2106_14061/FunctionFieldDensity.lean)) for $H = K_2^{(1)}$ over $\mathbb{F}_2[x]$ and $f = x$, where $i_1(H) = 0 \neq 2$ and $1 - \mathrm{localEulerFactor}\,H\,(1/2) = 3/4 > 1/4 = ((2-1)/2)^2$ (while Theorem 1.6 still holds with density $0$).
- **Formalization**: Split into $2 \le j$ (using `UniformHypergraph.bernoulli_le_localEulerFactor`), $j = 1 \wedge 2 \le r$ (using `UniformHypergraph.one_sub_localEulerFactor_le`), and $j = 1 \wedge r = 1$ (where the density is $1$ if $E(H) = \emptyset$ and $0$ if $E(H) \neq \emptyset$ by harmonic divergence of $\sum_f q^{-\deg f}$), as formalized in `hasPolyDensity_polyRelRPrimeSet` (and analogously in `hasBoxDensity_relRPrimeSet` for Theorem 1.5).

## Source & Attribution

- **Title**: *The Density of Tuples Restricted by Relatively r-Prime Conditions*
- **Author(s)**: Brian Sittinger, Vickie Chen (Brian D. Sittinger, Vickie V. Chen in the preprint)
- **Copyright**: Copyright © 2021 Brian Sittinger, Vickie Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.14061 (`arXiv:2106.14061v2`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Version formalized**: `arXiv:2106.14061v2` (`main.tex`).
- **Full parameter coverage**: Both main theorems (`Theorem 1.5` and `Theorem 1.6`) and their binomial corollaries (`Corollary 2.5` and `Corollary 3.5`) are proved for all `1 ≤ r`, `1 ≤ j ≤ m`, and `2 ≤ r * m`, including the boundary `j = 1, r = 1` case (where the density equals `1` if the hypergraph has no edges and `0` otherwise, proved using prime-ideal zeta divergence over number fields and harmonic prime-degree divergence over $\mathbb{F}_q[x]$).
- **Preprint discrepancies**: Four mathematical discrepancies in intermediate displays or proof steps of `arXiv:2106.14061v2` are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map

- [Papers/arxiv_2106_14061.lean](Papers/arxiv_2106_14061/) — Root entry module re-exporting the entire formalization.
- [Defs.lean](Papers/arxiv_2106_14061/Defs.lean) — Hypergraph-restricted relative `r`-primality, `i_k(H)`, local Euler factors, zero-component cylinder cardinalities `|A_k|`, periodic squeeze lemmas, and `[0, 1]`-valued infinite product lemmas.
- [NumberFieldBox.lean](Papers/arxiv_2106_14061/NumberFieldBox.lean) — Integral-basis boxes $\mathcal{O}_{\mathcal{B}}[M]$ and $\mathcal{O}_{\mathcal{B}}[M]^m$, restricted prime sets $E_S$ and $E$, CRT commutative diagram, Lemma 2.2, corrected Proposition 2.3, and ideal-in-box lattice bounds.
- [NumberFieldDensity.lean](Papers/arxiv_2106_14061/NumberFieldDensity.lean) — Box upper/lower/natural densities, Lemma 2.4, Theorem 1.5 (with integral-basis independence), Euler-product positivity dichotomy, Corollary 2.5, Section 2 formalization notes witnesses, and a concrete `CyclotomicField 20 ℚ` witness.
- [FunctionFieldEnum.lean](Papers/arxiv_2106_14061/FunctionFieldEnum.lean) — Base-`q` polynomial enumeration $\Phi : \Sigma \simeq \mathbb{N}$ and $\mathbb{N} \simeq \mathbb{F}_q[x]$, division-algorithm modular bijection, cylinder boxes $\mathcal{M}_N$, and natural density over $\mathbb{F}_q[x]$.
- [FunctionFieldBox.lean](Papers/arxiv_2106_14061/FunctionFieldBox.lean) — Function-field sets $E$, $E_S$, $K_f$, Lemma 3.2, corrected Proposition 3.3, and Lemma 3.4.
- [FunctionFieldDensity.lean](Papers/arxiv_2106_14061/FunctionFieldDensity.lean) — Theorem 1.6, Euler-product positivity dichotomy, Corollary 3.5, Section 3 formalization notes witnesses, and a concrete `ZMod 3` witness.

## Results Covered

| Preprint Result (`arXiv:2106.14061v2`) | Lean Declaration(s) |
|:--- |:--- |
| Definition 1.1 ($G$-wise relatively prime) | `SimpleGraph.IsGraphRelativelyPrime`, `SimpleGraph.isRelativelyRPrime_toUniformHypergraph_int_iff` |
| Definition 1.2 (relatively $r$-prime in $D$) | `Ideal.IsRelativelyRPrime`, `Ideal.isRelativelyRPrime_iff_heightOneSpectrum` |
| Definition 1.3 ($H$-wise relatively $r$-prime) | `UniformHypergraph.IsRelativelyRPrime`, `UniformHypergraph.isRelativelyRPrime_complete_iff` |
| Definition 1.4 (independent sets & $i_k(H)$) | `TauCeti.UniformHypergraph.IsStrongIndep`, `UniformHypergraph.indepSetCount` |
| Theorem 1.5 (number field density) | `hasBoxDensity_relRPrimeSet`, `tendsto_relRPrimeSet_div_card_tupleBox`, `forall_basis_hasBoxDensity_relRPrimeSet` |
| Theorem 1.6 ($\mathbb{F}_q[x]$ density) | `hasPolyDensity_polyRelRPrimeSet`, `tprod_localEulerFactor_poly_pos_iff` |
| Definition 2.1 (box densities $\overline{\mathbb{D}}_{\mathcal{B}}, \underline{\mathbb{D}}_{\mathcal{B}}, \mathbb{D}_{\mathcal{B}}$) | `upperBoxDensity`, `lowerBoxDensity`, `HasBoxDensity` |
| Lemma 2.2 ($\pi$-preimage description of $E_S$) | `relRPrimeOverSet_eq_preimage_piProj` |
| Proposition 2.3 (corrected count in $\mathcal{O}_{\mathcal{B}}[qN]^m$) | `ncard_relRPrimeOverSet_inter_tupleBox_mul_prodPrimePow`, `ncard_relRPrimeOverSet_inter_tupleBox_mul_prodPrimePow_div` |
| Lemma 2.4 (density of $E_S$ over $\mathcal{O}_K$) | `tendsto_relRPrimeOverSet_div_card_tupleBox`, `hasBoxDensity_relRPrimeOverSet` |
| Corollary 2.5 ($j$-wise relative $r$-primality over $\mathcal{O}_K$) | `hasBoxDensity_jWiseRelativelyRPrime` |
| Definition 3.1 (polynomial enumeration $\Phi$ & densities) | `polyEnumEquiv`, `polySeqPhi`, `polyTupleBox`, `polyUpperDensity`, `polyLowerDensity`, `HasPolyDensity` |
| Lemma 3.2 ($\pi$-preimage description of $E_S$ in $\mathbb{F}_q[x]$) | `polyRelRPrimeOverSet_eq_preimage_polyPiProj` |
| Proposition 3.3 (corrected count in $\mathcal{M}_N$) | `ncard_polyRelRPrimeOverSet_inter_polyTupleBox`, `polyBoxRatio_polyRelRPrimeOverSet_periodic` |
| Lemma 3.4 (density of $E_S$ in $\mathbb{F}_q[x]$) | `hasPolyDensity_polyRelRPrimeOverSet` |
| Corollary 3.5 ($j$-wise relative $r$-primality in $\mathbb{F}_q[x]$) | `hasPolyDensity_isJWiseRelativelyRPrime` |
