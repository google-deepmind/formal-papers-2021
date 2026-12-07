# The Hidden Lattice Problem (`arXiv:2111.05436v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, structural lattice theorems,
heuristic growth comparisons, probabilistic counting theorems, problem variations, and
cryptographic reductions of *The Hidden Lattice Problem* (`arXiv:2111.05436v1`).

## Source & Attribution

- **Title**: *The Hidden Lattice Problem*
- **Author(s)**: Luca Notarnicola, Gabor Wiese
- **Copyright**: Copyright © 2021 Luca Notarnicola, Gabor Wiese (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.05436 (`arXiv:2111.05436v1`, submitted 2021-11-09); arXiv `math.NT` (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2111_05436.lean` and `Papers/arxiv_2111_05436/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axiomatic foundation**: Every declaration in `Papers.arxiv_2111_05436` (and in the reusable
  geometry-of-numbers prerequisites in `PaperLib/NumberTheory/GeometryOfNumbers/`) is proved
  under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
  external megatheorems and zero open-conjecture hypotheses.
- **Canonical carriers**: Integer sublattices in $\mathbb{Z}^m$ are represented as `ℤ`-submodules
  `Submodule ℤ (EuclideanSpace ℝ (Fin m))` bounded by the canonical standard Euclidean integer
  lattice `ZLattice.stdEuclideanLattice m`, reusing Euclidean dual lattices (`ZLattice.dual`),
  covolumes (`ZLattice.covolume` and `ZLattice.sublatticeCovolume`), successive minima
  (`ZLattice.successiveMin` and `ZLattice.sublatticeSuccessiveMin`), Hermite's constant
  (`ZLattice.hermiteConstant`), Banaszczyk's Euclidean transference theorem, and `δ`-Lovász
  reduction (`ZLattice.IsLovaszReduced`).
- **Empirical & heuristic prose boundaries**: Every compiled mathematical definition, algorithm
  soundness criterion, lemma, proposition, theorem, and corollary in Sections 1–7 is formalized.
  In Section 4, informal Gaussian-heuristic approximations ($\approx$, $\lesssim$) motivate exact
  threshold functions $\Delta$, $\Delta_{\mathrm{I}}$, and $\Delta_{\mathrm{II}}$, whose exact
  algebraic equivalences, knapsack-density limit (Remark 12), and asymptotic $O(\cdot)$
  growth rates (Proposition 13) are proved, together with the exact row-norm and
  modulus-divisor bounds of Section 4.4 (`BasisCompletion.lean`). Section 8
  reports empirical SageMath/Magma runtime and parameter tables containing no mathematical theorems.
- **Logarithm conventions in Section 5**: Section 4 fixes $\log = \log_2$, whereas Section 5 writes
  $\log$ without restating the base; since $\pi^2 / 6 < 2 < e$, both $\log_2(\pi^2 / 6) < 1$ and
  $\ln(\pi^2 / 6) < 1$ hold, and `Counting.lean` proves Theorems 14 and 15
  and Corollary 16 in both natural-logarithm (`Real.log`)
  and base-$2$-logarithm (`Real.logb 2`) forms.
- **Statement discrepancies**: One statement discrepancy in Proposition 6
  (arbitrary basis $\mathfrak{B}$ vs. $\mu$-bounded basis
  $\sigma(\mathfrak{B}) \le \mu$) is documented with a verified counterexample and sharp repair
  below under `## Formalization Notes`.

## Formalization Notes

- **Section 3.1, Proposition 6 (`hidden_lattice.tex:932–952`, `arXiv:2111.05436v1`)**:
  In the setting of a complete $\mu$-small hidden lattice $\mathcal{L} \subseteq \mathbb{Z}^m$ of
  rank $n$ and a public lattice $\mathcal{M} \subseteq \mathbb{Z}^m$ with
  $\mathcal{M} \subseteq \mathcal{L} \pmod{N}$, Proposition 6 states that if
  $u \in \mathcal{M}^{\perp_N} \setminus \mathcal{L}^\perp$, then
  $\lVert u \rVert \ge \lambda_1(\mathcal{M}_{\mathfrak{B}}^{\perp_N}) / (\sqrt{n} \cdot \mu)$
  *for any basis $\mathfrak{B}$ of $\mathcal{L}$*. In the final step of the proof (`hidden_lattice.tex:944–951`),
  Cauchy–Schwarz gives $\lambda_1(\mathcal{M}_{\mathfrak{B}}^{\perp_N}) \le \lVert u \rVert \sqrt{n}\,\sigma(\mathfrak{B})$,
  after which the proof appeals to $\sigma(\mathfrak{B}) \le \mu$. However, by Definition 1
  (`hidden_lattice.tex:373–381`), $\mathcal{L}$ being $\mu$-small means that
  $\mathcal{L}$ possesses *some* $\mathbb{Z}$-basis of size at most $\mu$, rather than that *every*
  basis $\mathfrak{B}$ satisfies $\sigma(\mathfrak{B}) \le \mu$, and shearing $\mathfrak{B}$ can
  increase $\lambda_1(\mathcal{M}_{\mathfrak{B}}^{\perp_N})$ while preserving $\mathcal{L}$,
  $\mathcal{M}$, and $\mu$.
  - **Verified counterexample**: `Papers.arxiv_2111_05436.counterexample_prop_size_algo1_arbitrary_basis`
    (`Papers/arxiv_2111_05436/Algorithms.lean`) constructs an explicit witness at $m = 3$, $n = 2$,
    $r = 1$, $N = 101$, $\mu = 1$ with $\mathcal{L} = \mathbb{Z}e_1 \oplus \mathbb{Z}e_2$,
    $\mathcal{M} = \mathbb{Z}(501, 10, 0)$, sheared basis $\mathfrak{B} = ((1, 0, 0), (50, 1, 0))$,
    and $u = (5, 2, 0) \in \mathcal{M}^{\perp_{101}} \setminus \mathcal{L}^\perp$ satisfying
    $\lVert u \rVert = \sqrt{29} < \sqrt{101/2} \le \lambda_1(\mathcal{M}_{\mathfrak{B}}^{\perp_{101}}) / (\sqrt{2}\cdot 1)$.
  - **Sharp repair and downstream soundness**: `Papers/arxiv_2111_05436/Algorithms.lean` proves
    both the exact arbitrary-basis bound with $\sigma(\mathfrak{B})$
    (`Papers.arxiv_2111_05436.norm_ge_of_mem_orthoLatticeModN_sdiff_orthoLattice_basis`) and the
    $\mu$-bounded-basis form whenever $\sigma(\mathfrak{B}) \le \mu$
    (`Papers.arxiv_2111_05436.norm_ge_of_mem_orthoLatticeModN_sdiff_orthoLattice` and
    `Papers.arxiv_2111_05436.IsCompleteIntLattice.norm_ge_of_mem_orthoLatticeModN_sdiff_orthoLattice`).
    All downstream counting theorems in Section 5 fix $\mathfrak{B} \in \Omega$ satisfying
    $\sigma(\mathfrak{B}) \le \mu$, so Theorems 14 and 15
    and Corollary 16 hold unconditionally as stated.
- **Section 6.2, Definition 21 (`IsDHLPYesInstance`, `Papers/arxiv_2111_05436/Variations.lean`)**:
  Definition 21 of the source preprint allows `1 ≤ n ≤ m` in the existential witness for a
  YES-instance of Decisional HLP. When `n = m`, `L = ℤ^m` (`ZLattice.stdEuclideanLattice m`) is
  `1`-small and trivially satisfies `M ⊆ L (mod N)` for every rank-`r` lattice `M ≤ ℤ^m`.
  `IsDHLPYesInstance` formalizes Definition 21 verbatim; the non-trivial regime requires `n < m`,
  and no proved theorem in `Variations.lean` depends on `IsDHLPYesInstance`.

## Module Map

| Module | Source sections & items | Summary |
| :--- | :--- | :--- |
| `Papers/arxiv_2111_05436/Defs.lean` | Sec. 1–2.1 (Def. 1, Def. 2, Eq. (1)) | Standard integer lattice bridges, automatic discreteness and freeness, root-mean-square basis size $\sigma(\mathfrak{B})$, $\mu$-small lattices, completion $\overline{\Lambda}$, modular inclusion, and HLP specifications |
| `Papers/arxiv_2111_05436/CongruenceDuality.lean` | Sec. 2.1 (Def. 3) | $N$-congruence lattice $\Lambda_N$, $N$-orthogonal lattice $\Lambda^{\perp_N}$, orthogonal lattice $\Lambda^\perp$, modular subgroup bridges over $(\mathbb{Z}/k\mathbb{Z})^m$, scaled duality $\Lambda^{\perp_N} = N(\Lambda_N)^\vee$, and covolume divisibility and Gram-unit formulas |
| `Papers/arxiv_2111_05436/OrthogonalCompletion.lean` | Sec. 2.1–2.2 (Lem. 4, Thm. 5) | Unimodular direct-summand basis extension, $(\Lambda^\perp)^\perp = \overline{\Lambda}$, Hadamard–AM–GM volume bounds, $\mathrm{Vol}(\Lambda^\perp) = \mathrm{Vol}(\overline{\Lambda}) \le \mathrm{Vol}(\Lambda)$, and general-rank $\delta$-LLL successive-minima bounds |
| `Papers/arxiv_2111_05436/Algorithms.lean` | Sec. 3.1–3.3 (Alg. 1, Prop. 6, Alg. 2, Lem. 7, Lem. 8, Prop. 9, Thm. 10, Prop. 11) | Coordinate reduction $c_{\mathfrak{B},N}$, homomorphism $\Phi_{\mathfrak{B}}$, norm lower bounds and counterexample for Algorithm I, sublattice $Q = \mathcal{M}_N \cap \mathcal{L}$ and Algorithm II soundness, and Banaszczyk $N$-ary transference bounds |
| `Papers/arxiv_2111_05436/BasisCompletion.lean` | Sec. 3.4, 4.4 (Eq. (5)) | Explicit block basis matrices $B(\mathcal{M}, N)$ and $B'(\mathcal{M}, N)$ for $\mathcal{M}^{\perp_N}$ and $\mathcal{M}_N$, Euclidean row-norm bounds, modulus divisor reduction, local $p$-completion $\Lambda^{p^\infty}$, and $\mathbb{F}_p$-kernel basis replacement |
| `Papers/arxiv_2111_05436/Heuristics.lean` | Sec. 4.1–4.3 (Rem. 12, Prop. 13) | Arithmetic gap invariant $\Delta$, heuristic thresholds $\Delta_{\mathrm{I}}$ and $\Delta_{\mathrm{II}}$, logarithmic equivalences, knapsack-density limit as $m \to \infty$, and $O(n)$ / $O(n^\ell)$ asymptotic bounds |
| `Papers/arxiv_2111_05436/ModularCounting.lean` | Sec. 5.2–5.3 (Lem. 17, Lem. 18) | Modular dot-product kernel counting $d N^{n-1}$, nonzero integer point bounds in Euclidean balls, probabilistic lower bounds on $\lambda_1((\mathbb{Z} a)^{\perp_N})$ via $\zeta(2) = \pi^2 / 6$, dual $\ell_\varepsilon$ bounds, and logarithmic threshold implications |
| `Papers/arxiv_2111_05436/Counting.lean` | Sec. 5.1–5.3 (Thm. 14, Lem. 19, Thm. 15, Cor. 16) | Sample space $\Omega(n, m, \mu)$ and $\mathcal{H}(\mathfrak{B})$, $\ge (1 - \varepsilon)$ solvability guarantees for Algorithms I and II with $\delta$-LLL, threshold modulus corollary, and joint intended-domain witnesses |
| `Papers/arxiv_2111_05436/Variations.lean` | Sec. 6–7 (Def. 20, Def. 21, Lem. 22, Cor. 23, Sec. 7) | Noisy HLP and dimension-extended linear-system recovery, Decisional HLP and successive-minima/LLL gap ratios, and HLP reductions for CRT-ACD, HSSP, CLT13 multilinear maps, and RSA fault attacks |
| `Papers/arxiv_2111_05436.lean` | Umbrella | Re-exports all modules of `Papers.arxiv_2111_05436` |

Reusable geometry-of-numbers foundations proved in `PaperLib/`:

- `PaperLib/NumberTheory/GeometryOfNumbers/HermiteMinkowski.lean`: Hermite's constant $\gamma_n$,
  Lagarias–Lenstra–Schnorr bound $\gamma_n \le \frac{2}{3}n$ ($n \ge 2$), Euclidean Minkowski's
  second theorem, and arbitrary-rank Euclidean sublattice volume and successive minima.
- `PaperLib/NumberTheory/GeometryOfNumbers/BanaszczykTransference.lean`: lattice Gaussian sums,
  Poisson summation over dual Euclidean lattices, Banaszczyk's Gaussian tail inequality, and
  Euclidean transference $1 \le \lambda_j(L)\,\lambda_{m - j + 1}(L^\vee) \le m$.
- `PaperLib/NumberTheory/GeometryOfNumbers/LLLSuccessiveMinima.lean`: Lenstra–Lenstra–Lovász
  all-successive-minima bounds $\lVert b_j \rVert \le (\delta - 1/4)^{-(d-1)/2} \lambda_i(L)$ for
  $j \le i$ and norm-sorted reduced bases.
