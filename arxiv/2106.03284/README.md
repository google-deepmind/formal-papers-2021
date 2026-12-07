# Formalization of `arXiv:2106.03284v1`: *Exactly solvable discrete time birth and death processes*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Ryu Sasaki, *Exactly solvable discrete time birth and death processes*, covering every section,
definition, operator relation, spectral theorem, orthogonal-polynomial example (11 finite/infinite
one-component families and 4 two-component families), mirror-symmetric/dual system construction,
and concrete numerical witness in `main.tex` (lines 1–1799).

## Source & Attribution

- **Title**: *Exactly solvable discrete time birth and death processes*
- **Author(s)**: Ryu Sasaki
- **Copyright**: Copyright © 2022 Ryu Sasaki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.03284 (`arXiv:2106.03284v1`); DOI: https://doi.org/10.1063/5.0079228; Journal of Mathematical Physics 63 (2022), 063301
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope Notes

* **Initial-distribution expansions on `ℕ`**: Unqualified series formulas for $c_n$ fail for
  heavy-tailed distributions (`qCharlier_theo51_geometric_counterexample`); all general-`p₀`
  semi-infinite IVP theorems state the sharp Hilbert-space condition
  `Memℓp (fun y ↦ p₀ y / φ 0 y) 2` (or `φhat_m 0 y`), while finitely supported initial laws and
  point-mass transition probabilities are proved unconditionally (`*_of_support_finite`). See
  `## Formalization Notes` below.
* **Parameter conditions & pole-free normalizations**: Nondegeneracy loci avoiding `0 / 0`
  denominators in the literal rate formulas (`a + b ≠ 1` in dual Hahn `§4.3`, `a * b ≠ q` in
  dual `q`-Hahn `§4.9`, and `a * b ≠ q⁻¹` in dual big `q`-Jacobi `§5.3`) are stated explicitly, and
  `hahnDNorm`, `racahDNorm`, `qHahnDNorm`, and `qRacahDNorm` use pole-free weight factors matching the
  source formulas off the removable singularities (`a + b = 1`, `\tilde d = 0`, `a * b = q`,
  `\tilde d = 1`, respectively). In `§4.4` (Racah), the paper's assumption `a ≥ b` is strictly
  redundant for `N ≥ 1` (`b < 1 + d ≤ N + d < a`) and unused for `N = 0`. In `§5.4` (dual big
  `q`-Laguerre), the compiled ground-state formula at `main.tex:1408–1410` is proved via the
  confluent $q$-Gauss summation `QCalculus.tsum_confluent_qGauss` (`dualBigQLaguerre_natPhi0_sq`,
  `dualBigQLaguerre_tsum_natPhi0_sq`), and the stray comma typo `(bq,cq,;q)_n` at `main.tex:1350`
  is corrected in `dualBigQJacobiDMinusNorm`.

## Module Map

* **General Markov & Birth-and-Death Theory (§§2–3, §5)**:
  * [`MarkovChain.lean`](Papers/arxiv_2106_03284/MarkovChain.lean) — §2 column-stochastic matrices and kernels on finite
    spaces and `ℕ`, eigenvalue bounds `[-1, 1]`, stationary law existence, and sign-change lemmas.
  * [`DiscreteBDMatrix.lean`](Papers/arxiv_2106_03284/DiscreteBDMatrix.lean) — §2 tri-diagonal discrete-time birth-and-death
    operators, admissibility conditions, and one-step evolution equations.
  * [`NatBirthDeath.lean`](Papers/arxiv_2106_03284/NatBirthDeath.lean) — §3 semi-infinite generator `L_{BD}`, ground state
    `\phi_0`, stationary law `\pi`, and Jacobi factorization `\mathcal H = {}^t\mathcal A \mathcal A`.
  * [`NatJacobiSpectral.lean`](Papers/arxiv_2106_03284/NatJacobiSpectral.lean) — §3 bounded symmetric operator
    `natSymHamiltonianCLM` on `ℓ²(ℕ)` and cyclic-`e₀` completeness (`natJacobiHilbertBasis`).
  * [`BirthDeathInfinite.lean`](Papers/arxiv_2106_03284/BirthDeathInfinite.lean) — §3 continuous- and discrete-time IVPs,
    transition kernels, spectral representations, and dual three-term norm-ratio theorem on `ℕ`.
  * [`BirthDeathFinite.lean`](Papers/arxiv_2106_03284/BirthDeathFinite.lean) — §3 finite-lattice `Fin (N + 1)` eigensystems,
    IVPs, transition matrices, spectral representations, and sinusoidal coordinates.
  * [`TwoComponentBD.lean`](Papers/arxiv_2106_03284/TwoComponentBD.lean) — §5 intertwined two-component spectral theory,
    `HilbertBasis (ℕ ⊕ ℕ)` completeness, primary/partner IVPs, and spectral representations.
* **Section 4 Explicit One-Component Examples (§§4.1–4.11)**:
  * [`KrawtchoukHahn.lean`](Papers/arxiv_2106_03284/KrawtchoukHahn.lean) — §4.1 Krawtchouk and §4.2 Hahn.
  * [`DualHahnRacah.lean`](Papers/arxiv_2106_03284/DualHahnRacah.lean) — §4.3 dual Hahn and §4.4 Racah.
  * [`AffineAndQKrawtchouk.lean`](Papers/arxiv_2106_03284/AffineAndQKrawtchouk.lean) — §4.5 affine `q`-Krawtchouk and
    §4.6 `q`-Krawtchouk.
  * [`QuantumQKrawtchoukHahn.lean`](Papers/arxiv_2106_03284/QuantumQKrawtchoukHahn.lean) — §4.7 quantum `q`-Krawtchouk and
    §4.8 `q`-Hahn.
  * [`DualQHahnQRacah.lean`](Papers/arxiv_2106_03284/DualQHahnQRacah.lean) — §4.9 dual `q`-Hahn and §4.10 `q`-Racah.
  * [`AlSalamCarlitz.lean`](Papers/arxiv_2106_03284/AlSalamCarlitz.lean) — §4.11 Al-Salam–Carlitz II (`ℕ`).
* **Section 5 Two-Component Semi-Infinite Examples (§§5.1–5.4)**:
  * [`QMeixnerCharlier.lean`](Papers/arxiv_2106_03284/QMeixnerCharlier.lean) — §5.1 `q`-Meixner, §5.2 `q`-Charlier, and
    the geometric-law counterexample `qCharlier_theo51_geometric_counterexample`.
  * [`DualBigQJacobi.lean`](Papers/arxiv_2106_03284/DualBigQJacobi.lean) — §5.3 dual big `q`-Jacobi.
  * [`DualBigQLaguerre.lean`](Papers/arxiv_2106_03284/DualBigQLaguerre.lean) — §5.4 dual big `q`-Laguerre and the
    involution counterexample `dualBigQLaguerre_involution_counterexample`.
* **Mirror Symmetry, Dual Systems, and Remarks (§§6, 6.1, 7)**:
  * [`MirrorSymmetric.lean`](Papers/arxiv_2106_03284/MirrorSymmetric.lean) — anti-diagonal reflection `J`, symmetric
    Krawtchouk and Hahn, mirror/symmetrized operators `L_{BD}^M`, `L^M`, `L^S`, dual rate reversal
    `§6.1`, and `§7` remarks.
* **Supporting Reusable `PaperLib/` Modules**:
  * `PaperLib.Analysis.QCalculus.ThreeTermTransform` (`phi20`/`phi43` specializations, pole-free
    Cauchy `q`-convolution, terminating `q`-Pfaff–Saalschütz `{}_3\phi_2` summation, and Heine's
    third `{}_2\phi_1` transformation)
  * `PaperLib.Analysis.QCalculus.SixPhiFive` (Jackson's terminating and Rogers's non-terminating
    very-well-poised `{}_6\phi_5` summations and confluent `{}_5\phi_5` summation)
  * `PaperLib.Analysis.QCalculus.JacksonQBeta` (confluent and three-parameter `{}_2\phi_1(q)`
    Jackson `q`-beta two-series identities)
  * `PaperLib.Analysis.OrthogonalPolynomials.HypergeometricDifference` (specializations,
    dualities, difference equations, and dual recurrences for Krawtchouk, Hahn, dual Hahn, and
    Racah)
  * `PaperLib.Analysis.OrthogonalPolynomials.HypergeometricSummation` (terminating
    Chu–Vandermonde, Pfaff–Saalschütz, pole-free Dougall `{}_5F_4(1)`, Racah/dual Hahn weight
    summations, and mirror-reflection symmetries)
  * `PaperLib.Analysis.OrthogonalPolynomials.BasicHypergeometricDifference` (lower-bidiagonal
    engines, symmetries, and difference/recurrence equations across all 11 discrete `q`-Askey
    families)

## Formalization Notes

The following mathematical adjustments relative to the compiled LaTeX source
`main.tex` (`arXiv:2106.03284v1`, Ryu Sasaki, *Exactly solvable
discrete time birth and death processes*, J. Math. Phys. 63 (2022), 063301) were verified under
the paper's standing hypotheses, together with Lean 4 counterexamples and sharp repaired theorems
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Missing `ℓ²(ℕ)` Hypothesis in Semi-Infinite Initial-Distribution Expansions

* **Affected locations in `arXiv:2106.03284v1`** (`main.tex`):
  * Section 3, Theorem 3.2 (Eq. (3.31), lines 548–575) and Theorem 3.3 (lines 578–604),
  * Section 5, Theorem 5.1 (Eq. (5.11), lines 1123–1147), Theorem 5.2 (lines 1152–1172),
    and Theorem 5.4 (Eq. (5.22), lines 1211–1243),
  * Applied to the semi-infinite examples in Sections 4.11 (`Al-Salam-Carlitz II`, lines
    1020–1038) and 5.1–5.4 (`q-Meixner`, `q-Charlier`, `dual big q-Jacobi`, `dual big q-Laguerre`,
    lines 1057–1444).
* **Stated claim**: For an arbitrary initial probability distribution $P(x; 0)$ on
  $\mathbb{Z}_{\ge 0}$, the expansion coefficients
  $$c_n = \sum_{y=0}^{\infty} \hat{\phi}_n(y) \hat{\phi}_0(y)^{-1} P(y; 0)$$
  (and likewise $c_n^{(-)}$ with $\hat{\phi}_0^{(-)}(y)^{-1}$ in Theorem 5.4) converge and yield
  the eigenbasis expansion of the continuous-time and discrete-time initial-value solutions.
* **Why the unqualified claim fails**: When the ground state $\phi_0(y)$ decays super-exponentially
  (for instance, $\phi_0(y)^2 = a^y q^{y(y-1)/2} / (q; q)_y$ in the $q$-Charlier chain), a slowly
  decaying probability distribution $p_0 \in \ell^1(\mathbb{N})$ need not satisfy
  $y \mapsto p_0(y) / \hat{\phi}_0(y) \in \ell^2(\mathbb{N})$, and the series defining $c_n$ can
  diverge.
* **Formal counterexample**:
  [`Papers.arxiv_2106_03284.qCharlier_theo51_geometric_counterexample`](Papers/arxiv_2106_03284/QMeixnerCharlier.lean#L1367-L1441)
  constructs an explicit witness for Section 5.2 ($q$-Charlier) at $q = 1/2$, $a = 1$ with the
  strictly positive geometric probability law $p_0(y) = (1/2)^{y+1}$ (`IsNatProbDist p₀`,
  `∀ y, 0 < p₀ y`, `HasSum p₀ 1`), and proves:
  1. `¬ Memℓp (fun y ↦ p₀ y / φhat 0 y) 2`, and
  2. `¬ Summable (fun y ↦ φhat 1 y * (p₀ y / φhat 0 y))` (for $y \ge 2$, every summand satisfies
     $\hat{\phi}_1(y) (p_0(y) / \hat{\phi}_0(y)) \le -(d_1 / d_0)/16 < 0$).
* **Sharp repair**:
  1. For general initial distributions, explicitly include `Memℓp (fun y ↦ p₀ y / φ 0 y) 2`
     (respectively `Memℓp (fun y ↦ p₀ y / φhat_m 0 y) 2` for the partner system), established in
     [`natContBD_ivp_of_hilbertBasis`](Papers/arxiv_2106_03284/BirthDeathInfinite.lean#L290),
     [`natDiscreteBD_ivp_of_hilbertBasis`](Papers/arxiv_2106_03284/BirthDeathInfinite.lean#L185),
     [`natTwoComponent_contBD_ivp`](Papers/arxiv_2106_03284/TwoComponentBD.lean#L649),
     [`natTwoComponent_discreteBD_ivp`](Papers/arxiv_2106_03284/TwoComponentBD.lean#L786),
     [`natTwoComponent_minus_contBD_ivp`](Papers/arxiv_2106_03284/TwoComponentBD.lean#L1185),
     [`natTwoComponent_minus_discreteBD_ivp`](Papers/arxiv_2106_03284/TwoComponentBD.lean#L1086), and every Section
     4.11 and Sections 5.1–5.4 IVP theorem.
  2. For every finitely supported initial distribution (and in particular every point-mass
     transition kernel $\delta_{x,y}$), `Memℓp (fun y ↦ p₀ y / φ 0 y) 2` holds unconditionally
     (`memℓp_two_div_of_support_finite`), formalized in the unconditional `*_of_support_finite`
     and transition-kernel theorems of [BirthDeathInfinite.lean](Papers/arxiv_2106_03284/BirthDeathInfinite.lean),
     [TwoComponentBD.lean](Papers/arxiv_2106_03284/TwoComponentBD.lean), [QMeixnerCharlier.lean](Papers/arxiv_2106_03284/QMeixnerCharlier.lean),
     [DualBigQJacobi.lean](Papers/arxiv_2106_03284/DualBigQJacobi.lean), and [DualBigQLaguerre.lean](Papers/arxiv_2106_03284/DualBigQLaguerre.lean).

### 2. Sign Reversal under Parameter Involutions in Sections 5.3 and 5.4

* **Affected locations in `arXiv:2106.03284v1`** (`main.tex`):
  * Section 5.3 (dual big $q$-Jacobi, Eq. (5.42), lines 1354–1360),
  * Section 5.4 (dual big $q$-Laguerre, lines 1428–1429).
* **Stated claim**: Both passages state without qualification that the parameter involution
  $(a, b, c) \leftrightarrow (c, a b c^{-1}, a)$ in Section 5.3 and $a \leftrightarrow b$ in Section
  5.4 interchange the basic objects and the $(-)$ objects.
* **Why the literal rate/spectrum claim fails**: Under the standing sign conditions
  ($0 < a < q^{-1}$ and $c < 0$ in Section 5.3; $0 < a < q^{-1}$ and $b < 0$ in Section 5.4), the
  involution directly interchanges $\phi_0^2$, $\check{P}_n$, and $d_n^2$ with $\phi_0^{(-)2}$,
  $\check{P}_n^{(-)}$, and $d_n^{(-)2}$, **but negates** the birth/death rates and energy spectra:
  $$(B, D, \mathcal{E}, \mathcal{E}') \longmapsto (-B^{(-)}, -D^{(-)}, -\mathcal{E}^{(-)}, -\mathcal{E}^{(+)\prime}).$$
  In particular, substituting $a \leftrightarrow b$ into the dual big $q$-Laguerre birth rate gives
  $-a q(1 - b q) < 0$ at $x = 0$, whereas $B^{(-)}(0) = a q(1 - b q) > 0$ (for example, at
  $q = 1/2$, $a = 1$, $b = -1$, the swapped birth rate at $x = 0$ is $-3/4 < 0 < 3/4 = B^{(-)}(0)$);
  likewise in Section 5.3, positivity $0 < B^{(-)}(0)$ together with the sign-flip identity
  gives $B_{\text{swapped}}(0) = -B^{(-)}(0) < 0 < B^{(-)}(0)$.
* **Formal verification and repair**:
  1. Explicit counterexample under all standing Section 5.4 conditions:
     [`Papers.arxiv_2106_03284.dualBigQLaguerre_involution_counterexample`](Papers/arxiv_2106_03284/DualBigQLaguerre.lean#L1175-L1197)
     (at $q = 1/2$, $a = 1$, $b = -1$: `IsNatContBDRates` holds for both $(B, D)$ and
     $(B^{(-)}, D^{(-)})$, `dualBigQLaguerreB (1 / 2) (-1) 1 0 = -(3 / 4) < 0`, and
     `dualBigQLaguerreBMinus (1 / 2) 1 (-1) 0 = 3 / 4 > 0`).
  2. Exact negated rate identities paired with positivity (`IsNatContBDRates.B_pos` giving
     $0 < B^{(-)}(x)$ on the full parameter domain and concrete witness):
     [`Papers.arxiv_2106_03284.dualBigQJacobi_isNatContBDRates`](Papers/arxiv_2106_03284/DualBigQJacobi.lean#L881-L898),
     [`Papers.arxiv_2106_03284.dualBigQJacobi_witness`](Papers/arxiv_2106_03284/DualBigQJacobi.lean#L1436-L1477),
     [`Papers.arxiv_2106_03284.dualBigQJacobiBMinus_eq`](Papers/arxiv_2106_03284/DualBigQJacobi.lean#L247-L253),
     [`Papers.arxiv_2106_03284.dualBigQJacobiDMinus_eq`](Papers/arxiv_2106_03284/DualBigQJacobi.lean#L255-L258),
     [`Papers.arxiv_2106_03284.dualBigQLaguerre_isNatContBDRates`](Papers/arxiv_2106_03284/DualBigQLaguerre.lean#L630-L646),
     [`Papers.arxiv_2106_03284.dualBigQLaguerreBMinus_eq`](Papers/arxiv_2106_03284/DualBigQLaguerre.lean#L208-L210), and
     [`Papers.arxiv_2106_03284.dualBigQLaguerreDMinus_eq`](Papers/arxiv_2106_03284/DualBigQLaguerre.lean#L212-L214),
     alongside the un-negated polynomial and norm symmetries `dualBigQJacobiPMinus_eq`,
     `dualBigQJacobiDMinusNorm_eq`, `dualBigQLaguerrePMinus_eq`, and
     `dualBigQLaguerreDMinusNorm_eq`.
