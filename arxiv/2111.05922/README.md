# Formalization of *Exact-WKB analysis for SUSY and quantum deformed potentials: Quantum mechanics with Grassmann fields and Wess-Zumino terms* (`arXiv:2111.05922v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kamata, Misumi, Sueishi, and Ünsal (2021), *Exact-WKB analysis for SUSY and quantum deformed potentials: Quantum mechanics with Grassmann fields and Wess-Zumino terms*, `arXiv:2111.05922v4` (published in Phys. Rev. D **107**, 045019 (2023)).

## Formalization Notes

During formalization of `SUSYexactWKB.tex` (`arXiv:2111.05922v4`, Phys. Rev. D **107**, 045019 (2023)), several localized algebraic and typographical discrepancies in the source equations were identified — including omitted quadratic trigonometric Taylor terms at $O(\mathfrak{B}_0^2)$ in unaligned transseries brackets, a missing factor of $2$ in the outer aligned triple-well lateral Borel NLO term, a missing square on $\Gamma(-1-2k-q)$ in the unaligned outer triple-well median NLO term, a missing factor $1/2$ on $p$ in the leading triple-well inner perturbative energy $E_{\mathrm{in},0}$, coefficient/exponent discrepancies in the triple-well $\log \mathfrak{D}$ expansion and quasi-moduli integrals of Sec. V.E, and two typos in the Appendix A.2 double-well Mellin transforms $M_3$ and $M_5$. Each entry below identifies the source section in `arXiv:2111.05922v4`, explains the discrepancy, states the amended formula proved in Lean 4, and names the corresponding formal witness theorem (all proved under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Airy-Type Double-Well Monodromy Convention (Sec. IV)

- **Source location:** `SUSYexactWKB.tex` (`arXiv:2111.05922v4`), Sec. IV (Airy-type double-well monodromy matrices $\mathcal{M}^\pm$ vs. the double-well quantization condition $\mathfrak{D}^\pm(E,\hbar)$).
- **Discrepancy:** Evaluating the monodromy chain with $A_2^{-1}$ at the second well yields the
  $(1,2)$-entries printed in the $N = 2$ monodromy matrices $\mathcal{M}^\pm$ (carrying
  $A_1 A_2^{-1} B$ for $+$ and $B$ for $-$), whereas keeping $A_2$ yields $A_2$ times the
  quantization condition $\mathfrak{D}^\pm(E,\hbar) = 0$, namely
  $(1 + A_1)(1 + A_2^{-1}) + A_1 B = 0$ (for $+$) and
  $(1 + A_1)(1 + A_2^{-1}) + A_2^{-1} B = 0$ (for $-$), which satisfies exact DDP
  resurgence invariance.
- **Formalization:** `Papers/arxiv_2111_05922/ExactQuantization.lean` formalizes both monodromy
  chains and proves exact DDP invariance for the canonical double-well quantization condition.

---

### 2. Double-Well Quantized Bion Limit (`0 ≤ k < p`) (Sec. V.B and Sec. VI)

- **Source location:** `SUSYexactWKB.tex` (`arXiv:2111.05922v4`), Sec. V.B and Sec. VI (quantized
  $p \in \mathbb{Z}$ double-well lateral Borel and median-resummed energy-shift transseries vs.
  the bion shift $\Delta E_{p,k}$).
- **Discrepancy:** For integer $p \ge 1$ and $0 \le k < p$, the instanton $O(\sqrt{\mathfrak{B}_0})$
  term vanishes because $\Gamma(1 + k - p)^{-1} = 0$. Taking the analytic continuation $p' \to p$
  of the printed $O(\mathfrak{B}_0)$ term in the quantized double-well lateral Borel and
  median-resummed transseries yields $\frac{1}{2} \Delta E_{p,k}$ (one-half of the true nonzero
  quadratic root of $4 \sin(\pi\delta)\sin(\pi(\delta - p)) = \mathfrak{B}(\delta)$), whereas the
  true nonzero root is $\Delta E_{p,k}$ (matching the authors' own factor-of-2 remark in Sec. V.B).
- **Repair & Formalization:** Proved in `Papers/arxiv_2111_05922/DoubleWellTransseries.lean` via
  `Papers.arxiv_2111_05922.dwBionShift_eq_of_tendsto_nlo` and
  `Papers.arxiv_2111_05922.dwBionShift_quadratic_root_isBigO`.

---

### 3. Omitted Quadratic Trigonometric Term in Unquantized Double-Well NLO (Sec. V.B and Sec. VI)

- **Source location:** `SUSYexactWKB.tex` (`arXiv:2111.05922v4`), Sec. V.B and Sec. VI (unquantized
  $p \notin \mathbb{Z}$ double-well lateral Borel and median-resummed energy shifts).
- **Discrepancy:** Expanding $4 \sin(\pi\delta)\sin(\pi(\delta - p)) = B(\delta)$ (lateral Borel)
  and $2 \cos(\pi p) + (\bar{\mathfrak{A}} + \bar{\mathfrak{A}}^{-1})(1 + \bar{\mathfrak{B}})^{1/2} = 0$
  (median resummation) to order $O(\mathfrak{B}_0^2)$ for $p \notin \mathbb{Z}$, the quadratic
  Taylor term $4\pi^2 \cos(\pi p)\delta^2$ contributes $+\pi\cot(\pi p)\delta_1^2$ to the
  $O(\mathfrak{B}_0^2)$ shift $\delta_2$. Both printed unquantized double-well expansions omit this
  term (corresponding to linearizing the second trigonometric factor in $\delta$).
- **Repair & Witness:** Corrected expansions `dwShiftBorelNonInt` and `dwShiftExNonInt` are proved
  to satisfy $O(\mathfrak{B}_0^3)$ residuals in `Papers/arxiv_2111_05922/DoubleWellTransseries.lean`
  (`dwFredholmDW_shiftNonInt_isBigO`, `dwFredholmEx_shiftNonInt_isBigO`), and the discrepancy is
  formally witnessed by `Papers.arxiv_2111_05922.dwShiftNonInt_erratum_witness` (nonzero at
  $p = 1/3$).

---

### 4. Omitted Quadratic Trigonometric Terms in Unaligned Triple-Well Inner NLO (Sec. V.B and Sec. VI)

- **Source location:** `SUSYexactWKB.tex` (`arXiv:2111.05922v4`), Sec. V.B and Sec. VI (unaligned
  triple-well inner-vacuum lateral Borel and median-resummed energy shifts).
- **Discrepancy:** For the triple-well inner-vacuum unaligned regime ($k + q \notin 2\mathbb{Z} + 1$),
  the quadratic trigonometric expansion contributes $-\pi \tan(\pi(k-q)/2)$ inside the NLO bracket
  of both the lateral Borel shift ($\Psi^{(1)}_{\pm 2}$) and the median-resummed shift
  ($\Psi^{(1)}_0 - 3\pi\cot(\pi(k-q)/2)$). Both printed equations omit this term.
- **Repair & Witness:** Corrected expansions are proved to satisfy $O(\mathfrak{B}_0^3)$ residuals
  in `Papers/arxiv_2111_05922/TripleWellTransseries.lean`
  (`twFredholmDWFactor_inner_unaligned_isBigO`, `twFredholmExFactor_inner_unaligned_isBigO`), and
  witnessed by `Papers.arxiv_2111_05922.twInnerShiftUnaligned_erratum_witness`.

---

### 5. Missing Factor of `2` in Outer Aligned Triple-Well Borel NLO (Sec. V.B)

- **Source location:** `SUSYexactWKB.tex` (`arXiv:2111.05922v4`), Sec. V.B (outer aligned
  triple-well lateral Borel energy shift).
- **Discrepancy:** In the $O(\mathfrak{B}_0)$ term of the triple-well outer aligned lateral Borel
  shift, the denominator is printed as $\pi \Gamma(1+k) \Gamma(2+2k+q)$ rather than
  $2\pi \Gamma(1+k) \Gamma(2+2k+q)$ (compare the median-resummed outer aligned shift in Sec. VI
  and the inner-vacuum aligned lateral Borel shift in Sec. V.B, both of which correctly carry $2\pi$).
- **Repair & Witness:** The corrected expansion satisfies the $O(t^4)$ / $O(\mathfrak{B}_0^{3/2})$
  residual in `Papers/arxiv_2111_05922/TripleWellTransseries.lean`
  (`twFredholmDWFactor_outer_aligned_isBigO`), and the discrepancy is witnessed by
  `Papers.arxiv_2111_05922.twOuterShiftBorelAligned_erratum_witness`.

---

### 6. Omitted Trigonometric Term and Missing Gamma Square in Unaligned Outer Triple-Well NLO (Sec. V.B and Sec. VI)

- **Source location:** `SUSYexactWKB.tex` (`arXiv:2111.05922v4`), Sec. V.B and Sec. VI (unaligned
  outer triple-well lateral Borel and median-resummed energy shifts).
- **Discrepancy:**
  1. In the median-resummed unaligned outer triple-well shift (Sec. VI), the factor
     $\Gamma(-1 - 2k - q)$ in the $O(\mathfrak{B}_0^2)$ prefactor is missing its exponent $2$
     (compare the lateral Borel formula in Sec. V.B and $\Gamma(1+k)^2$ in the denominator).
  2. Both the lateral Borel (Sec. V.B) and median-resummed (Sec. VI) unaligned outer triple-well
     formulas omit the quadratic trigonometric correction
     $-\pi\varepsilon(\tan(\pi q/2))^\varepsilon$ inside the NLO bracket (in the median-resummed
     formula, combining $-3\pi\varepsilon(\cot(\pi q/2))^\varepsilon$ with
     $-\pi\varepsilon(\tan(\pi q/2))^\varepsilon$ yields
     $-2\pi(\cos(\pi q) + 2\varepsilon)/\sin(\pi q)$).
- **Repair & Witness:** Repaired expansions satisfy $O(\mathfrak{B}_0^3)$ residuals in
  `Papers/arxiv_2111_05922/TripleWellTransseries.lean`
  (`twFredholmDWFactor_outer_unaligned_isBigO`, `twFredholmExFactor_outer_unaligned_isBigO`), and
  witnessed by `Papers.arxiv_2111_05922.twOuterShiftUnaligned_erratum_witness`.

---

### 7. Missing Factor `1/2` on `p` in Leading Triple-Well Inner Perturbative Energy (Sec. V.C)

- **Source location:** `SUSYexactWKB.tex` (`arXiv:2111.05922v4`), Sec. V.C (leading term
  $E_{\mathrm{in},0}$ of the triple-well inner-vacuum perturbative energy expansion).
- **Discrepancy:** The displayed leading term prints $E_{\mathrm{in},0} = \frac{1}{2}(k + \frac{1}{2} - p)$,
  missing the factor $\frac{1}{2}$ on $p$. The genuine leading inner harmonic energy matching
  the harmonic spectrum, inner/outer alignment condition, and the higher-order terms
  $E_{\mathrm{in},1..4}$ is $E_{\mathrm{in},0} = \frac{1}{2}(k + \frac{1 - p}{2})$.
- **Repair & Formalization:** Proved from Bohr–Sommerfeld inversion of `ODE.wkbOdd` in
  `Papers/arxiv_2111_05922/PerturbativeCycles.lean`
  (`Papers.arxiv_2111_05922.pertEnergy_zero_eq_harmonic`).

---

### 8. Binomial Coefficient and Missing Quadratic Term in Triple-Well Log Expansion (Sec. V.E)

- **Source location:** `SUSYexactWKB.tex` (`arXiv:2111.05922v4`), Sec. V.E (triple-well
  $\log \mathfrak{D}$ saddle expansion and bivariate ${}_3F_2$ log expansion).
- **Discrepancy:**
  1. In the triple-well $\log \mathfrak{D}$ expansion, expanding
     $\log(1 + \frac{2\bar{\mathfrak{B}}}{D_1 D_2} + \frac{\bar{\mathfrak{B}}^2}{D_1^2 D_2})$
     via $(1 + b x^2)^{-n}$ produces the Pochhammer/factorial coefficient $(n)_{\ell_2} / \ell_2!$
     rather than $(n)_{2\ell_2} / (2\ell_2)!$, and drops the $\bar{\mathfrak{B}}^2/(D_1^2 D_2)$
     contribution beyond linear order in $\bar{\mathfrak{B}}$.
  2. In the bivariate log expansion of $-\log(1 - 2u + u^2 - v)$, the printed
     ${}_3F_2 / \Gamma(3 - n - 2m)$ expression encounters nonpositive integer poles of
     $\Gamma(3 - n - 2m)$ for $n + 2m \ge 3$ and requires analytic continuation; the exact
     unregularized Taylor coefficient of $u^n v^m$ in $-\log(1 - 2u + u^2 - v)$ is $2/n$ for
     $m = 0$ and $\frac{1}{m}\binom{2m+n-1}{n}$ for $m \ge 1$.
- **Repair & Witness:** Proved in `Papers/arxiv_2111_05922/ExactQuantization.lean`, with the
  triple-well $\log \mathfrak{D}$ discrepancy formally witnessed by
  `Papers.arxiv_2111_05922.eq139_discrepancy_witness`.

---

### 9. Quasi-Moduli Integral Prefactors and Half-Line Boundary Remainder (Sec. V.E)

- **Source location:** `SUSYexactWKB.tex` (`arXiv:2111.05922v4`), Sec. V.E (triple-well
  quasi-moduli integrals $\mathrm{QMI}_1$, $\mathrm{QMI}_2$, and $\widetilde{\mathrm{QMI}_2}$).
- **Discrepancy:** Evaluating $\int_{-\infty}^{\infty} e^{\alpha\tau - c e^{-\tau}}\,d\tau = c^\alpha \Gamma(-\alpha)$
  gives:
  - for $\mathrm{QMI}_1$ ($c = -\frac{1}{2\hbar}$, $\alpha = E - \frac{1+p}{2}$):
    $(2\hbar)^{\frac{1+p}{2} - E} e^{\pm \pi i(\frac{1+p}{2} - E)} \Gamma(\frac{1+p}{2} - E)$,
    rather than $(2/\hbar)^{E - (1+p)/2}$ (which inverts the factor of $2$);
  - for $\mathrm{QMI}_2$ and $\widetilde{\mathrm{QMI}_2}$ ($c = \mp \frac{1}{\hbar}$,
    $\alpha = 2E - \frac{1-p}{2}$): $(1/\hbar)^{2E - \frac{1-p}{2}} \Gamma(\frac{1-p}{2} - 2E)$
    (with phase $e^{\pm \pi i(\frac{1-p}{2} - 2E)}$ for $\mathrm{QMI}_2$), rather than
    $(1/(2\hbar))^{2E - (1-p)/2}$ (an extraneous factor of $2$);
  - restricting the integration domain from $(-\infty, \infty)$ to $(0, \infty)$ introduces the
    exact upper-incomplete-gamma boundary remainder $-c^\alpha \Gamma(-\alpha, c) = O(e^{-c})$.
- **Repair & Witness:** Both full-line and half-line evaluations (with exact `upperIncompleteGamma`
  remainder bounds) are proved in `Papers/arxiv_2111_05922/ExactQuantization.lean`, and the
  prefactor discrepancy is formally witnessed at $E = 0, p = 0, \hbar = 1$ by
  `Papers.arxiv_2111_05922.eq145_qmi_exponent_discrepancy`.

---

### 10. Double-Well Mellin Transforms `M_3` and `M_5` (Appendix A.2)

- **Source location:** `SUSYexactWKB.tex` (`arXiv:2111.05922v4`), Appendix A.2 (double-well Mellin
  transforms $M_3[\log \bar{B}](s)$ and $M_5[\log \bar{B}](s)$).
- **Discrepancy:**
  1. In $M_3[\log \bar{B}](s)$, the printed polynomial contains $+6 p^2$ instead of $-6 p^2$ (the
     negative sign is required to reproduce $\bar{F}_3$ and $\bar{G}_3$).
  2. In $M_5[\log \bar{B}](s)$, $\Gamma(-s)$ is misprinted as $\Gamma(-s)^s$.
- **Repair & Witnesses:** Corrected Mellin transforms and exact pole extractions matching
  $\bar{G}_3, \bar{G}_5$ are proved in `Papers/arxiv_2111_05922/MellinBernoulli.lean`, and the
  discrepancies are formally witnessed by `Papers.arxiv_2111_05922.dwMellinLogB_three_ne_printed`
  and `Papers.arxiv_2111_05922.dwMellinLogB_five_ne_printed`.

## Source & Attribution

- **Title**: *Exact-WKB analysis for SUSY and quantum deformed potentials: Quantum mechanics with Grassmann fields and Wess-Zumino terms*
- **Author(s)**: Syo Kamata, Tatsuhiro Misumi, Naohisa Sueishi, Mithat Ünsal
- **Copyright**: Copyright © 2021 Syo Kamata, Tatsuhiro Misumi, Naohisa Sueishi, Mithat Ünsal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.05922 (`arXiv:2111.05922v4`); DOI: https://doi.org/10.1103/PhysRevD.107.045019; PhysRevD.107.045019 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

All paper-specific declarations are scoped inside `namespace Papers.arxiv_2111_05922` and re-exported by `Papers/arxiv_2111_05922.lean`.

### Reusable Shared Modules (`PaperLib/`)

- `PaperLib/Analysis/ODE/WkbRiccati.lean`: Formal all-orders WKB Riccati recursion, even/odd decomposition `S = S_ev + S_od`, and formal Wronskian invariance.
- `PaperLib/Analysis/ODE/StokesMonodromy.lean`: $2 \times 2$ Stokes monodromy matrices $M_\pm$, Voros branch-cut and turning-point transition matrices $N$, $V$, determinant-one invariants, and monodromy chains.
- `PaperLib/Analysis/Asymptotics/GevreyBorel/AlienCalculus.lean`: Formal alien derivatives $\Delta_\omega$, Stokes automorphisms $\mathfrak{S} = \exp(\dot{\Delta})$, median resummation $\mathcal{S}_{\mathrm{med}} = \mathcal{S}_{\pm} \circ \mathfrak{S}^{\mp 1/2}$, and Delabaere–Dillinger–Pham (DDP) invariance.
- `PaperLib/Analysis/SpecialFunctions/MellinLogPower.lean`: Truncated Mellin transforms of power-logarithm integrands and upper-incomplete-gamma boundary estimates for exponential quasi-moduli integrals.

### Paper Modules (`Papers/arxiv_2111_05922/`)

- `Papers/arxiv_2111_05922/Defs.lean`: Shared quantum-deformed potentials $V_p(x) = \frac{1}{2}(W'(x))^2 + \frac{p\hbar}{2}W''(x)$, canonical double-well ($W'(x) = x^2 - \frac{1}{4}$, $S_B = \frac{1}{3}$) and triple-well ($W'(x) = \frac{1}{2}x(x^2 - 1)$, $S_B = \frac{1}{4}$, $p = \frac{2q+1}{3}$) superpotentials, Airy-type and degenerate-Weber quantization functions, harmonic spectra, and polygamma functions $\Phi$, $\Psi^{(1)}$, $\Psi^{(2)}$.
- `Papers/arxiv_2111_05922/GrassmannWessZumino.lean`: Section III — $N_f$-Grassmann quantum mechanics, Matsubara determinant products, topological Wess–Zumino spin-$S$ term, Poisson summation, Spin–Grassmann Clebsch–Gordan equivalence, $\mathcal{N}=1$ supersymmetry algebra, $L^2(\mathbb{R})$ normalizability, and quasi-exactly solvable (QES) polynomial subspaces.
- `Papers/arxiv_2111_05922/ExactQuantization.lean`: Sections IV, V.A, V.E — Quantum-deformed WKB Riccati parity and $E=0$ Laurent series computations, Airy-type Stokes monodromy $\mathcal{M}^{\pm}$ for double-well and triple-well Stokes graphs (`DoubleWell_bc.pdf`, `DoubleWell2_bc.pdf`, `TripleWell_bc.pdf`, `TripleWell2_bc.pdf`), degenerate-Weber factorization $\mathfrak{D}^{\pm}$, DDP resurgence invariance, saddle decomposition of $\log \mathfrak{D}$, hidden topological angle $\operatorname{Im} S_{\mathrm{cb}} = \pi p$, and quasi-moduli integrals (QMIs, `TripleWell_QMI.jpeg`).
- `Papers/arxiv_2111_05922/PerturbativeWKB.lean`: Section V.C — Formal WKB branch polynomial factorization and perturbative cycle polynomials $\bar{F}_0(E), \dots, \bar{F}_4(E)$ for double-well and triple-well potentials.
- `Papers/arxiv_2111_05922/PerturbativeWKBResidues.lean`: Section V.C — Constructive residue extraction deriving the explicit double-well and triple-well cycle polynomials $\bar{F}_0(E), \dots, \bar{F}_4(E)$ directly from `ODE.wkbOdd`.
- `Papers/arxiv_2111_05922/PerturbativeCycles.lean`: Section V.C — All-orders Bohr–Sommerfeld series inversion yielding perturbative energies $E_0, \dots, E_4$ as polynomials in $(k, p)$ and exact triple-well inner/outer harmonic alignment.
- `Papers/arxiv_2111_05922/PerturbativePNP.lean`: Section V.D — Explicit nonperturbative functions $\bar{G}(E,\hbar)$ and $\bar{G}(\bar{F},\hbar)$, formal series change of variables $\bar{G}(E(\bar{F},\hbar),\hbar) = \bar{G}(\bar{F},\hbar)$, and constructive perturbative–nonperturbative (P–NP) PDE relations.
- `Papers/arxiv_2111_05922/MellinBernoulli.lean`: Appendix A — Truncated and full Mellin transforms $M_n[\log \bar{B}](s)$ for double-well and triple-well potentials, analytic pole extraction, Bernoulli reflection and shifted Stirling–Appell asymptotics, and exact Mellin–Bernoulli derivation of $\bar{G}_{-1..4}(E)$.
- `Papers/arxiv_2111_05922/MedianSpectrum.lean`: Sections V.B and VI — Alien derivatives, Stokes automorphisms, median resummation $\mathfrak{D}_{\mathrm{ex}}$, exact trigonometric reductions of lateral Borel and median Fredholm determinants, cancellation on the $\varepsilon = (-1)^q$ branch, Gamma–digamma pole limits, instanton fading, and QES conditions.
- `Papers/arxiv_2111_05922/DoubleWellTransseries.lean`: Sections V.B and VI.A — Analytic `Asymptotics.IsBigO` Taylor residual framework and double-well nonperturbative energy-shift transseries $\delta(\hbar)$ for both quantized ($p \in \mathbb{Z}$) and unquantized ($p \notin \mathbb{Z}$) deformations, together with the double-well bion shift $\Delta E_{p,k}$ and its factor-of-2 quadratic-root structure.
- `Papers/arxiv_2111_05922/TripleWellTransseries.lean`: Sections V.B and VI — Triple-well nonperturbative energy-shift transseries across all six inner/outer regimes (cancelling, aligned, and unaligned for lateral Borel and median resummation), triple-well spectral flow (`Flow.pdf`), and the $3 \times 3$ instanton tunneling transfer matrix $\delta M$, its eigensystem, and unified eigenstate $\delta\psi_\#$.
