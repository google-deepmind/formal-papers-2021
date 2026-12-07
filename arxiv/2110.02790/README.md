# Some Approximate Solutions to the Spread of Influenza A Virus Infection (`arXiv:2110.02790v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Some approximate solutions to the spread of influenza A virus infection*
- **Author(s)**: Boldizsár Kalmár
- **Copyright**: Copyright © 2021 Boldizsár Kalmár (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.02790 (`arXiv:2110.02790v2`); arXiv math.GT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This formalization covers all definitions, algebraic identities, spectral classifications, eigenvector characterizations, and phase-space decompositions in Boldizsár Kalmár's preprint `arXiv:2110.02790v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Coupled Influenza PDE System and Rank-Two Distribution (Sections 1–2)**:
   - Compartmental within-host influenza A system Eq. (1.1) with $n_E$ eclipse-phase age classes, $n_I$ infectious-phase age classes, viral load $V$, spatial gradient $W = \partial_x V$, and constant spatial curvature $\partial_{xx} V = a$.
   - The rank-two distribution linear map $\Phi_{T, E_1, \dots, E_{n_E}, I_1, \dots, I_{n_I}, V, W} : \mathbb{R}^2 \to \mathbb{R}^{n_E + n_I + 3}$, its decomposition in terms of the constant-$T$ hyperplane endomorphism $\varphi$, and the exact equivalence between integral surfaces $S : \mathbb{R}^2 \to \mathbb{R}^{n_E + n_I + 3}$ of $\Phi$ and solutions of Eq. (1.1).
2. **Compartment Slice Matrix and Characteristic Polynomial (Section 2, Lemma 2.1 & Corollary 2.2)**:
   - Closed-form determinant formula
     $$(-1)^{n_E + n_I} \det(A - \lambda I) = (c_E + \lambda)^{n_E} (c_I + \lambda)^{n_I} (c + \lambda)\lambda + \beta T c_E^{n_E} p \left(c_I^{n_I} - (c_I + \lambda)^{n_I}\right)$$
     and its $n_E = 0$ specialization.
3. **Spectral Classification, Definite/Indefinite Regimes, and Multiplicities (Section 3.1, Definition 3.1, Propositions 3.2–3.4, Corollary 3.5, Tables 1–2, Figure 1)**:
   - Auxiliary function $F(\lambda) = (c_I + \lambda)^{n_I}(\lambda^2 + c\lambda - \beta T p)$, derivative quadratic $Q(\lambda)$, and exact regime equivalences between $-c_I$ and the quadratic roots $\frac{-c \pm \sqrt{c^2 + 4\beta T p}}{2}$.
   - Definite ($c > \tau_I p \beta T$) and indefinite ($c < \tau_I p \beta T$) classifications: all nonzero real eigenvalues are negative in the definite regime, whereas a unique positive real eigenvalue emerges in the indefinite regime, with $0$ always an eigenvalue.
   - Complete nine-cell real eigenvalue classifications for even $n_I \ge 2$ (Table 1) and odd $n_I \ge 1$ (Table 2), algebraic multiplicity bounds (Proposition 3.3, including algebraic multiplicity $2$ of $\lambda = 0$ at the threshold $c = \beta T p \tau_I$), explicit eigenvectors (Corollary 3.5), geometric multiplicity $1$ for every real eigenvalue under $v_a \neq 0$ (Proposition 3.4), the rank-two generalized $0$-eigenspace at $c = \beta T p \tau_I$ (Figure 1), and the pairwise-disjoint phase-space summands $\mathbb{V}, \mathbb{V}^-_T, \mathbb{V}^+_T, \mathbb{V}^{0'}_T$ inside $\mathbb{R}^{n_I + 3}$.

## Formalization Notes

The formalization follows the source preprint closely while making a small number of implicit conventions explicit and locally refining two statements for full algebraic precision over $\mathbb{R}$:

1. **Nondegeneracy condition $v_a \neq 0$ and notation in Proposition 3.4 & Corollary 3.5 (`Eigenvectors.lean`)**:
   - In the source proof of Proposition 3.4 and the statement of Corollary 3.5, the $\lambda = 0$ eigenvector has $W$-coordinate $\frac{\beta T p \tau_I - c}{-v_a} V$ (printed with a minor typographical slip `-v` in place of `-v_a`), which implicitly assumes nonzero upward advection $v_a \neq 0$.
   - The formalization records `v_a ≠ 0` explicitly in `finrank_eigenspace_noEclipseEndo_eq_one` (Proposition 3.4) and `eigenspace_noEclipseEndo_zero_eq_span` (Corollary 3.5), and proves the sharper condition `v_a ≠ 0 ∨ c ≠ β * T * p * τ_I` for $\lambda = 0$ in `finrank_eigenspace_noEclipseEndo_zero_eq_one`. At the bifurcation threshold $c = \beta T p \tau_I$, setting $v_a = 0$ leaves the $W$-coordinate unconstrained and yields a two-dimensional kernel; this boundary case is formally verified in `finrank_eigenspace_noEclipseEndo_zero_eq_two_of_va_eq_zero`.
2. **Real phase-space decomposition and threshold generalized $0$-eigenspace (Section 3.1 & Figure 1, `PhaseDecomposition.lean`)**:
   - Section 3.1 writes the phase space informally as $\mathbb{R} \oplus \mathbb{R}^{n_I + 2} = \mathbb{V} \oplus \mathbb{V}^-_T \oplus \mathbb{V}^+_T \oplus \mathbb{V}^0_T$. Over $\mathbb{R}$, however, the characteristic polynomial of $\varphi$ can have non-real complex conjugate roots when $n_I \ge 2$, so the real eigenspaces do not in general span all of $\mathbb{R}^{n_I + 3}$; moreover, at the threshold $c = \beta T p \tau_I$, the eigenvalue $0$ has algebraic multiplicity $2$ and geometric multiplicity $1$ (under $v_a \neq 0$).
   - Accordingly, `PhaseDecomposition.lean` models the zero-eigenvalue summand via the order-$2$ generalized eigenspace `Module.End.genEigenspace _ 0 2` (`zeroGenEigenspaceSubspace`), and proves pairwise disjointness of the four summands (`pairwise_disjoint_phaseSubspaces`), the exact dimensional transition of $\mathbb{V}^+_T$ from $0$ (`posEigenspaceSubspace_eq_bot_of_isDefinite`) to $1$ (`finrank_posEigenspaceSubspace_eq_one_of_isIndefinite`), and $\dim_{\mathbb{R}} \mathbb{V}^{0'}_T = 2$ at threshold (`finrank_zeroGenEigenspaceSubspace_eq_two_at_threshold`).
3. **Standing physical positivity conventions**:
   - The spectral classification theorems in `SpectralClassification.lean`, `Eigenvectors.lean`, and `PhaseDecomposition.lean` state the paper's standing biological parameter assumptions ($1 \le n_I$ and $0 < \beta, T, p, c, \tau_I$) explicitly as hypotheses.

## Module Structure

- [`Papers/arxiv_2110_02790/CompartmentMatrix.lean`](Papers/arxiv_2110_02790/CompartmentMatrix.lean): compartment transition rates $c_E, c_I$, hyperplane matrix $A$, endomorphism $\varphi$, $n_E = 0$ equivalence, Lemma 2.1, and Corollary 2.2.
- [`Papers/arxiv_2110_02790/IntegralSurfaces.lean`](Papers/arxiv_2110_02790/IntegralSurfaces.lean): PDE system Eq. (1.1), rank-two distribution $\Phi$, hyperplane decomposition, and integral surface equivalence.
- [`Papers/arxiv_2110_02790/SpectralClassification.lean`](Papers/arxiv_2110_02790/SpectralClassification.lean): auxiliary function $F(\lambda)$, critical-point quadratic $Q(\lambda)$, Definition 3.1, Proposition 3.2, Tables 1 and 2, and Proposition 3.3.
- [`Papers/arxiv_2110_02790/Eigenvectors.lean`](Papers/arxiv_2110_02790/Eigenvectors.lean): eigenspace coordinate system, explicit eigenvectors (Corollary 3.5), geometric multiplicity $1$ (Proposition 3.4), sharpness of $v_a \neq 0$, and threshold rank-two generalized $0$-eigenspace (Figure 1).
- [`Papers/arxiv_2110_02790/PhaseDecomposition.lean`](Papers/arxiv_2110_02790/PhaseDecomposition.lean): pairwise-disjoint phase-space summands $\mathbb{V}, \mathbb{V}^-_T, \mathbb{V}^+_T, \mathbb{V}^{0'}_T$, threshold dimensional transitions, and concrete parameter regime witnesses.
