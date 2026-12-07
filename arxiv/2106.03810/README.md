# Lean 4 Formalization of *New applications to combinatorics and invariant matrix norms of an integral representation of natural powers of the numerical values* (`arXiv:2106.03810v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor typographical and statement discrepancies identified in the compiled LaTeX source `main.tex` (`arXiv:2106.03810v1`, submitted 2021-06-07) of H. A. Issa, B. Mourad, and H. Abbas, *"New applications to combinatorics and invariant matrix norms of an integral representation of natural powers of the numerical values"*. Each amended or refuted claim is accompanied by a compiling counterexample on genuine `Fin 2` carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); for Remark 3.1 and Eq. (4.5), all valid claims are formalized in full and the refuted side claims are explicitly scoped here with their formal counterexamples.

### 1. Example 2.1(ii) (`main.tex` line 211): Schatten Index on the Middle Term `(2, 2)`

- **Compiled source (`arXiv:2106.03810v1`, `main.tex` line 211)**:
  $$c_{n,4} N_4^4(A) = \frac{1}{4}\lVert A\rVert_{(4)}^4 + \frac{1}{3}\lVert A\rVert_{(3)}^3\lVert A\rVert_{(1)} + \frac{1}{8}\lVert A\rVert_{(4)}^4 + \frac{1}{4}\lVert A\rVert_{(2)}^2\lVert A\rVert_{(1)}^2 + \frac{1}{24}\lVert A\rVert_{(1)}^4.$$
- **Note**: By Corollary 2.1 (Eq. (2.9)), the partition $\beta = (2, 2)$ of $4$ has centralizer $z_{(2,2)} = 2^2 \cdot 2! = 8$ and product $\lVert A\rVert_{(2)}^2 \lVert A\rVert_{(2)}^2 = \lVert A\rVert_{(2)}^4$, rather than $\lVert A\rVert_{(4)}^4$. For $n = 2$ and $A = I_2$, $c_{2,4} N_4^4(I_2) = 5 \cdot 1 = 5$, whereas the unedited right-hand side evaluates to $\frac{1}{4}(2) + \frac{1}{3}(2)(2) + \frac{1}{8}(2) + \frac{1}{4}(2)(4) + \frac{1}{24}(16) = \frac{19}{4} \neq 5$.
- **Formalization repair & Lean counterexample**: Repaired $\frac{1}{8}\lVert A\rVert_{(4)}^4$ to $\frac{1}{8}\lVert A\rVert_{(2)}^4$ in `Papers.arxiv_2106_03810.UnitarilyInvariantNorms`, with the $n = 2, A = I_2$ counterexample verified in `errata_edr2_ii_counterexample`.

### 2. Corollary 3.1, Eq. (3.5) (`main.tex` line 328): Unbound Subscript `H_k`

- **Compiled source (`arXiv:2106.03810v1`, `main.tex` line 328)**:
  $$H_q^{\frac{1}{qp}}(\lvert x + y\rvert^p) \le H_k^{\frac{1}{qp}}(\lvert x\rvert^p) + H_q^{\frac{1}{qp}}(\lvert y\rvert^p).$$
- **Note**: The index $k$ is not bound in Corollary 3.1 (whose hypotheses introduce real numbers $q \ge 1$ and $p \ge 1$); as confirmed by the proof on line 332 applying Minkowski's inequality for symmetric gauge functions to $H_q^{1/q}$, the intended subscript on the first right-hand term is $q$. If $k \neq q$ is allowed (for instance $n = 2, q = 1, p = 1, k = 2$, $x = (1, 0)$, $y = (0, 0)$), then $H_1(\lvert x + y\rvert) = \frac{1}{2}$ while $H_2(\lvert x\rvert) + H_1(\lvert y\rvert) = \frac{1}{3} + 0 = \frac{1}{3} < \frac{1}{2}$.
- **Formalization repair & Lean counterexample**: Stated with $H_q$ on all three terms in `Papers.arxiv_2106_03810.CompleteSymmetricGauges`, with the $n = 2$ counterexample verified in `errata_cor3_1_n2_subscript_counterexample`.

### 3. Corollary 3.4 (`main.tex` lines 370 and 379): Integral Bracket Placement and Display Exponents

- **Compiled source (`arXiv:2106.03810v1`, `main.tex` lines 370 and 379)**:
  Line 370 writes $\mathcal{H}_{2q}(x) := \big[\int_{\mathbb{S}^n} (\langle X\xi, \xi\rangle)^2\big]^q d\sigma(\xi)$, and line 379 writes $x \prec y \Longrightarrow \mathcal{H}_{2q}^{1/(2q)}(x) \le \mathcal{H}_{2q}(y) \Longrightarrow \mathcal{H}_{2q}(x) \le \mathcal{H}_{2q}^{1/(2q)}(y)$.
- **Note**: As shown explicitly in the proof line 377, $\Phi'_{2q}(X) = \big(\int_{\mathbb{S}^n} \big[(\langle X\xi, \xi\rangle)^2\big]^q d\sigma(\xi)\big)^{1/(2q)} = \mathcal{H}_{2q}^{1/(2q)}(x)$, so the intended definition is $\mathcal{H}_{2q}(x) = \int_{\mathbb{S}^n} \big(\langle X\xi, \xi\rangle^2\big)^q d\sigma(\xi)$, and Schur-convexity holds with matching exponents ($\mathcal{H}_{2q}^{1/(2q)}(x) \le \mathcal{H}_{2q}^{1/(2q)}(y)$ and hence $\mathcal{H}_{2q}(x) \le \mathcal{H}_{2q}(y)$). With mismatched exponents, $x = y = (\frac{1}{2}, \frac{1}{2}) \in \mathbb{R}^2$ at $q = 1$ gives $\mathcal{H}_2(x)^{1/2} = \frac{1}{2} > \frac{1}{4} = \mathcal{H}_2(y)$, while $x = y = (2, 2) \in \mathbb{R}^2$ gives $\mathcal{H}_2(x) = 4 > 2 = \mathcal{H}_2(y)^{1/2}$.
- **Formalization repair & Lean counterexample**: Defined `calH2q` via the sphere integral of $\big(\langle X\xi, \xi\rangle^2\big)^q$, proved Schur-convexity of both `x ↦ calH2q n q x ^ (1 / (2 * q))` and `calH2q n q`, and verified the mismatched-exponent counterexamples in `errata_cor3_4_exponent_counterexample`.

### 4. Remark 3.1 (`main.tex` line 396): Self-Quotient Side Claim `H_{q,q'} = H_q^{1/q}` at `q = q'`

- **Compiled source (`arXiv:2106.03810v1`, `main.tex` line 396)**:
  *"In particular, if $q = q'$ then by (3.4) it follows that $H_{q,q'} = H_q^{\frac{1}{q}}$."*
- **Note**: For any symmetric gauge function $f$ on $\mathbb{R}^n$, the Bhatia–Davis quotient gauge $(f \div f)(x) = \max_{y \neq 0} f(yx)/f(y)$ satisfies $(f \div f)(e_1) = 1$ (attained at $y = e_1$), whereas $H_q^{1/q}(e_1) = c_{n,q}^{-1/q} < 1$ for all $n \ge 2$ and $q \ge 1$ (and by Eq. (3.4) in Corollary 3.1, $f(yx)/f(y)$ is bounded by $\max_i \lvert x_i\rvert = \lVert x\rVert_\infty$, not $f(x)$). For $n = 2$, $q = q' = 1$, and $x = (1, 0)$, $H_{1,1}(1, 0) = 1 \neq \frac{1}{2} = H_1(1, 0)$. The main claims of Remark 3.1—that $H_{q,q'}$ extends to a symmetric gauge function on $\mathbb{R}^n$ and therefore satisfies the symmetric-gauge inequalities (3.4)–(3.7)—hold unconditionally.
- **Formalization repair & Lean counterexample**: Formalized `homogQuotientGauge` and its symmetric-gauge properties in `Papers.arxiv_2106_03810.CompleteSymmetricGauges`, proved the general upper bound via `(phiQSeminorm n q hq (Pi.single i₀ 1))⁻¹ * phiQSeminorm n q hq x`, and verified $H_{1,1}(1, 0) = 1 \neq \frac{1}{2} = H_1(1, 0)$ in `errata_remark3_1_self_quotient_counterexample`.

### 5. Eq. (1.7) & Theorem 4.1, Eqs. (4.1)–(4.2) (`main.tex` lines 126 and 405–407): Missing Factor `2` in Denominator `2 c_{n,2} = n(n+1)`

- **Compiled source (`arXiv:2106.03810v1`, `main.tex` lines 126 and 405–407)**:
  $$\int_{\mathbb{S}^n} \langle A\xi, \xi\rangle \langle B\xi, \xi\rangle \, d\sigma(\xi) = \frac{1}{c_{n,2}}\big(\mathrm{tr}(AB) + \mathrm{tr}(A)\mathrm{tr}(B)\big), \qquad (\Phi'_2(A))^2 = \frac{\lVert A\rVert_F^2 + \lvert\mathrm{tr}(A)\rvert^2}{c_{n,2}}.$$
- **Note**: Here $c_{n,2} = \binom{n+1}{2} = \frac{n(n+1)}{2}$, whereas Bhatia and Holbrook (*Linear Algebra Appl.* **95** (1987), Theorem 2.4) and the paper's own proof of Theorem 4.2 (`main.tex` line 544) and Theorem 4.3 (`main.tex` line 593) use the denominator $n(n+1) = 2 c_{n,2}$ (matching Eq. (1.1) for $A = B$, where $\frac{1}{c_{n,2}}\big(\frac{1}{2}\mathrm{tr}(A^2) + \frac{1}{2}\mathrm{tr}(A)^2\big) = \frac{\mathrm{tr}(A^2) + \mathrm{tr}(A)^2}{2 c_{n,2}}$). For $n = 2$ and $A = B = I_2$, $\int_{\mathbb{S}^2} 1 \, d\sigma = 1$, whereas $\frac{\mathrm{tr}(I_2) + \mathrm{tr}(I_2)^2}{c_{2,2}} = \frac{2 + 4}{3} = 2 \neq 1$. Note that Eq. (4.3) in Theorem 4.1 holds verbatim without modification.
- **Formalization repair & Lean counterexample**: Repaired the denominator $c_{n,2}$ to $2 c_{n,2} = n(n+1)$ in `Papers.arxiv_2106_03810.WeaklyUnitarilyInvariant`, with the $n = 2, A = B = I_2$ counterexample verified in `errata_thm4_1_factor_two_counterexample`.

### 6. Eq. (4.5) (`main.tex` line 423): Signed Trace Power Sums vs. Schatten Norms for Indefinite Hermitian Matrices

- **Compiled source (`arXiv:2106.03810v1`, `main.tex` line 423)**:
  $$\Phi'_{2k}(A) = \big[\mathrm{Tr}(\vee^{2k} A)\big]^{\frac{1}{2k}} = N_{2k}(A) = \left[\frac{1}{c_{n,2k}} \sum_{l=1}^{2k} \sum_{\beta \in S^{2k}_l} \frac{1}{z_\beta} \prod_{t=1}^l \lVert A\rVert_{(\beta_t)}^{\beta_t}\right]^{\frac{1}{2k}}, \quad A \in \mathcal{H}_n.$$
- **Note**: For every Hermitian matrix $A \in \mathcal{H}_n$, $\langle A\xi, \xi\rangle \in \mathbb{R}$, so $\lvert\langle A\xi, \xi\rangle\rvert^{2k} = \langle A\xi, \xi\rangle^{2k}$ and the first equality $\Phi'_{2k}(A) = \big[\mathrm{Tr}(\vee^{2k} A)\big]^{1/(2k)} = \big[\frac{1}{c_{n,2k}} \sum_{l=1}^{2k} \sum_{\beta \in S^{2k}_l} \frac{1}{z_\beta} \prod_{t=1}^l \mathrm{tr}(A^{\beta_t})\big]^{1/(2k)}$ holds identically. However, $N_{2k}(A) = \big[\mathrm{Tr}(\vee^{2k}\lvert A\rvert)\big]^{1/(2k)}$ replaces odd-power signed traces $\mathrm{tr}(A^{\beta_t})$ by positive Schatten powers $\mathrm{tr}(\lvert A\rvert^{\beta_t}) = \lVert A\rVert_{(\beta_t)}^{\beta_t}$, which exceeds $\Phi'_{2k}(A)$ when $A \in \mathcal{H}_n$ is indefinite: for $n = 2$, $k = 1$, and $A = \mathrm{diag}(1, -1) \in \mathcal{H}_2$, $(\Phi'_2(A))^2 = \frac{\lVert A\rVert_F^2 + \lvert\mathrm{tr}(A)\rvert^2}{6} = \frac{2 + 0}{6} = \frac{1}{3}$, whereas $N_2(A)^2 = N_2(I_2)^2 = 1 \neq \frac{1}{3}$.
- **Formalization repair & Lean counterexample**: Proved the exact Hermitian symmetric-power trace and signed trace cycle-index formulas for $\Phi'_{2k}(A)$ ($A \in \mathcal{H}_n$), the general upper bound $\Phi'_{2k}(A) \le N_{2k}(A)$, and the $n = 2, A = \mathrm{diag}(1, -1)$ counterexample `errata_eq_aa5_hermitian_counterexample` in `Papers.arxiv_2106_03810.WeaklyUnitarilyInvariant`.

## Source & Attribution

- **Title**: *New applications to combinatorics and invariant matrix norms of an integral representation of natural powers of the numerical values*
- **Author(s)**: H. A. Issa, B. Mourad, H. Abbas
- **Copyright**: Copyright © 2021 H. A. Issa, B. Mourad, H. Abbas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.03810 (`arXiv:2106.03810v1`, submitted 2021-06-07); arXiv `math.FA` (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

This directory provides a complete, `sorry`-free Lean 4 formalization of `arXiv:2106.03810v1` inside `namespace Papers.arxiv_2106_03810`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or external megatheorems.

All definitions and theorems are stated on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`:
- Complex Euclidean space `EuclideanSpace ℂ (Fin n)`, unit spheres `Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1` equipped with normalized rotation-invariant surface probability measure `MeasureTheory.complexSphereMeasure n`, continuous sphere functions `C(Metric.sphere 0 1, ℂ)`, and Hilbert–Schmidt integral operators `MeasureTheory.hilbertSchmidtIntegralCLM` on `Lp ℂ 2 (MeasureTheory.complexSphereMeasure n)`.
- Square complex matrices `Matrix (Fin n) (Fin n) ℂ` with continuous functional calculus modulus `CFC.abs A` and real powers `(CFC.abs A) ^ p`, Schatten norms `Matrix.schattenNorm`, symmetric tensor powers `Sym[ℂ]^k (EuclideanSpace ℂ (Fin n))`, operator Schatten norms `ContinuousLinearMap.schattenNorm` bridged to `TauCeti.UnitarilyInvariantSeminorm.schatten`, and two-sided unitarily invariant seminorms `TauCeti.UnitarilyInvariantSeminorm`.
- Complete homogeneous symmetric polynomials `MvPolynomial.hsymm`, majorization `TauCeti.MajorizedBy`, weak submajorization `TauCeti.WeaklySubmajorizedBy`, Schur convexity `TauCeti.IsSchurConvex`, and symmetric gauge seminorms `Seminorm.IsSymmetricGauge`.

*(Note on inner-product convention)*: The source paper writes $\langle z, \mu\rangle = \sum_{i=1}^n z_i \overline{\mu_i}$ (linear in the first argument), which coincides with Mathlib's sesquilinear inner product `⟪μ, z⟫_ℂ`; accordingly $\langle A\xi, \xi\rangle = \langle \xi, A\xi\rangle_{\text{Mathlib}}$ and $\langle A\xi, \mu\rangle = \langle \mu, A\xi\rangle_{\text{Mathlib}}$.

## Module Architecture

- `Papers/arxiv_2106_03810.lean`: Umbrella export module.
- `Papers/arxiv_2106_03810/OrderedPartitions.lean`: Zero-padded ordered partitions $S^k_l$, centralizer weights $z_\beta$, weight-preserving bijection with integer partitions `k.Partition`, and ordered-partition cycle-index formulas for symmetric tensor power traces and spherical Rayleigh moments.
- `Papers/arxiv_2106_03810/SphereRayleigh.lean`: Normalization constants `dnConst` and `cnConst`, continuous Rayleigh functions `rayleighFn`, `L^p(S^{2n-1})` norms `lpSphereNorm`, sphere centering operator `centerOp`, and induced weakly unitarily invariant norms `phiPrime`.
- `Papers/arxiv_2106_03810/MatrixNorms.lean`: Unitarily invariant matrix norm families `normNq`, `normNqP`, `Q`-norms `normNqPrime`, and Hilbert–Schmidt integral operators `integralOpTA` with kernel $(μ, ξ) ↦ ⟨Aξ, μ⟩^k$ and almost-everywhere action `coeFn_integralOpTA`.
- `Papers/arxiv_2106_03810/SymmetricPolynomials.lean`: Normalized complete homogeneous symmetric polynomials `homogSymmPoly`, continuous `q`-homogeneous symmetric functions `homogSymmFun`, symmetric gauge maps `phiQFun`, even-order functionals `calH2q`, spherical moments (`sphereExpectation`, `sphereVariance`, `sphereFourthCentralMoment`), and modified fourth-order weakly unitarily invariant norm families (`psiFunNorm`, `psiNorm`, `psiZeroFunNorm`, `psiZeroNorm`, `psiAlphaNorm`).
- `Papers/arxiv_2106_03810/UnitarilyInvariantNorms.lean`: Section 2 formalization—Thompson's triangular inequality, unitarily invariant norm structure of `N_q` and `N_q^{(p)}`, cycle-index Schatten-norm expansions (general $k$ and explicit $k = 3, 4, 5$), symmetric-power Schatten identity $c_{n,k}^{1/(kp)} N_k^{(p)}(A) = \lVert\vee^k A\rVert_{(p)}^{1/k}$ (including explicit bridge to `TauCeti.UnitarilyInvariantSeminorm.schatten`), Folland inner-product moment lemma, and Hilbert–Schmidt norm identity for $T_{A,k}$.
- `Papers/arxiv_2106_03810/CompleteSymmetricGauges.lean`: Section 3 formalization—symmetric gauge structure of $\Phi_q(x) = H_q^{1/q}(\lvert x\rvert)$, Cauchy–Schwarz, Minkowski, sub-$1$ quasi-triangle, and weak-submajorization inequalities for $H_q$, Li–Tsing Hermitian Schur-convexity characterization, Schur-convexity of $\mathcal{H}_{2q}$, power interpolation $H_q(x^p) \le H_p(x^q)$ ($q \ge p \ge 1$), and Bhatia–Davis quotient symmetric gauges $H_{q,q'}$.
- `Papers/arxiv_2106_03810/FourthMomentAppendix.lean`: Appendix formalization—multivariate polynomial matrix $P(x, y, z) = A + xB + yC + zD \in M_n(\mathbb{C}[x, y, z])$ and exact $xyz$-coefficients of $\mathrm{tr}(P^4)$, $\mathrm{tr}(P^3)\mathrm{tr}(P)$, $\mathrm{tr}(P^2)^2$, $\mathrm{tr}(P^2)\mathrm{tr}(P)^2$, and $\mathrm{tr}(P)^4$ (Lemma A.1 and Propositions A.1–A.3).
- `Papers/arxiv_2106_03810/FourthMomentPolynomials.lean`: Section 4 formalization (Part I)—polarized fourth-order spherical Rayleigh moment formula, cubic and positive-semidefinite weighted quadratic corollaries, and exact closed form for $\Phi'_4(A)$.
- `Papers/arxiv_2106_03810/WeaklyUnitarilyInvariant.lean`: Section 4 formalization (Part II)—quadratic Bhatia–Holbrook identities and variance decomposition, positive-semidefinite and Hermitian reductions for $\Phi'_k$ and $\Phi'_{2k}$, Buzano inequality and upper bound for $\Phi'_{2p}$, and $L^p$ interpolation on $(2, 4)$.
- `Papers/arxiv_2106_03810/RayleighPolarization.lean`: Section 4 formalization (Part III)—general $k$-matrix multivariate polynomial Rayleigh polarization and alternating subset-sum symmetric-power trace formulas for $\Phi'_{2k}(A)$.
- `Papers/arxiv_2106_03810/ModifiedFourthMomentNorms.lean`: Section 4 formalization (Part IV)—weakly unitarily invariant norm axioms and explicit trace/Schatten closed forms for $N_\Psi$, $N_{\Psi_0}$, and the probabilistic interpolation family $N_{\Psi,\alpha}$, and non-commuting `Fin 2` intended-domain witnesses.
