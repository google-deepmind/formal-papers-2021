# Power-of-Two Sampling in Redundancy Systems: The Impact of Assignment Constraints

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2111.05777` (staged version `arXiv:2111.05777v2`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2111_05777`.

## Formalization Notes

The notes below record minor algebraic statement discrepancies noted while formalizing
Ellen Cardinaels, Sem Borst, and Johan S. H. van Leeuwaarden, *"Power-of-two sampling in redundancy
systems: the impact of assignment constraints"* (`arXiv:2111.05777`, staged version
`arXiv:2111.05777v2`, `redundancy_systems_light_traffic_arxiv.tex`), together with the repaired
statements and compiling counterexamples verified under standard Lean axioms.

### 1. Resonance Poles at $\varepsilon \in \{1/3, 2/3\}$ in Lemma 2 (Equation (5))

- **Source location (`arXiv:2111.05777v2`)**: Subsection 3.1, Lemma 2 (Equation (5), lines 225–237).
- **Note**: Equation (5) states the four-term simple-pole
  partial-fraction expansion of $\mathbb{P}\{Q^{\mathrm{het}}_4(\varepsilon) = q\}$ for all
  $\varepsilon \in (0, 1)$. At $\varepsilon = 1/3$ and $\varepsilon = 2/3$ (both in $(0, 1)$),
  $(1 - \varepsilon)\rho$ or $\varepsilon\rho$ coincides with $2\rho / 3$, so the denominators
  $2 - 9\varepsilon(1 - \varepsilon)$ and $2 - 3(1 - \varepsilon)$ (respectively $2 - 3\varepsilon$)
  vanish and the true stationary law acquires a confluent $(q + 1)(2\rho / 3)^q$ term.
- **Formalization & counterexample**:
  - `Papers.arxiv_2111_05777.cocQueuePMF_hetRingPolicy_four_eq_completeHomogPoly` proves the
    nonsingular complete homogeneous polynomial closed form across all $\varepsilon \in [0, 1]$.
  - `Papers.arxiv_2111_05777.cocQueuePMF_hetRingPolicy_four_toReal` proves Equation (5)
    for all $\varepsilon \in (0, 1) \setminus \{1/3, 2/3\}$.
  - `Papers.arxiv_2111_05777.cocQueuePMF_hetRingPolicy_four_one_third_toReal` and
    `Papers.arxiv_2111_05777.cocQueuePMF_hetRingPolicy_four_two_thirds_toReal` establish the
    exact confluent closed forms at $\varepsilon = 1/3$ and $\varepsilon = 2/3$.
  - `Papers.arxiv_2111_05777.hetRing_four_partial_fraction_discrepancy_at_one_third` witnesses on
    `cocQueuePMF 4 (1 / 2) 1 (hetRingPolicy 4 (1 / 3))` at $q = 0$ that both denominators vanish
    and the literal division expression disagrees with the stationary probability.

### 2. Leading $\rho^2$ Factor in the Empty-System Derivative Display (Appendix A.1, line 595)

- **Source location (`arXiv:2111.05777v2`)**: Appendix A.1, display equation at line 595 (and minor
  intermediate $q = 1$ step in Appendix A.2, line 652).
- **Note**: Line 595 writes the derivative
  $\frac{\mathrm{d}}{\mathrm{d}\varepsilon} \mathbb{P}\{Q^{\mathrm{het}}_4(\varepsilon) = 0\}$ with
  a leading factor $\rho$ instead of $\rho^2$. Because
  $(1 - (1 - \varepsilon)\rho)(1 - \varepsilon\rho) = 1 - \rho + (1 - \varepsilon)\varepsilon\rho^2$,
  differentiating with respect to $\varepsilon$ brings out $(1 - 2\varepsilon)\rho^2$, yielding
  $$\frac{\mathrm{d}}{\mathrm{d}\varepsilon} \mathbb{P}\{Q^{\mathrm{het}}_4(\varepsilon) = 0\}
    = \rho^2 (1 - \rho)(3 - 2\rho)(2 - \rho)
      \frac{1 - 2\varepsilon}{\left(3 - 2\rho + (1 - \varepsilon)\varepsilon\rho^2\right)^2}.$$
  Since $\rho > 0$, the sign of the derivative and strict maximization at $\varepsilon = 1/2$ are
  unaffected. (Similarly, in Appendix A.2 line 652, substituting $q = 1$ into line 646 gives
  $g_\lambda(2) - g_\lambda(1) = (1 - \rho)(3 - 2\rho)(1 + \rho) > 0$ rather than
  $(1 - \rho)(3 - 2\rho)\frac{2}{3}$.)
- **Formalization & counterexample**:
  - `Papers.arxiv_2111_05777.hasDerivWithinAt_cocQueuePMF_hetRingPolicy_four_zero` and
    `Papers.arxiv_2111_05777.hasDerivAt_cocQueuePMF_hetRingPolicy_four_zero` prove the exact
    $\rho^2$ derivative formula.
  - `Papers.arxiv_2111_05777.hetRing_four_empty_deriv_discrepancy` witnesses the factor-of-$\rho$
    difference at $(\varepsilon, \lambda, \mu) = (1/4, 1/2, 1)$.

### 3. Exponent-Shift Factors in Lemma 4 (Equation (15))

- **Source location (`arXiv:2111.05777v2`)**: Subsection 4.2, Lemma 4 (Equation (15),
  lines 463–472) and Appendix D (lines 793–797).
- **Note**: In Appendix D (line 793), the stationary probabilities for $q \ge 1$ are
  correctly derived in powers of $q - 4$:
  $$\mathbb{P}\{Q^{*,\mathrm{c.o.s.}}_4 = q\}
    = C' \frac{9}{40} \rho^{q-4} \left\{ 20 - \frac{5 \cdot 2^5}{3^3} \left(\frac{2}{3}\right)^{q-4}
      + \frac{2^2}{3^3} \left(\frac{1}{3}\right)^{q-4} \right\},$$
  with $\mathbb{P}\{Q^{*,\mathrm{c.o.s.}}_4 = 0\} = C' \frac{9}{40} \rho^{-4} = C^{*,\mathrm{c.o.s.}}_4$
  (line 797 omits the $\frac{9}{40}$ factor relative to $C'$, while the unnumbered
  normalization-constant display in Lemma 4, lines 469–471, gives the exact value of
  $C^{*,\mathrm{c.o.s.}}_4$). Absorbing $\rho^{-4}$ into $C^{*,\mathrm{c.o.s.}}_4$
  multiplies $(1/3)^{q-4}$ and $(2/3)^{q-4}$ by $3^4 = 81$ and $(3/2)^4 = 81/16$, giving
  $$\mathbb{P}\{Q^{*,\mathrm{c.o.s.}}_4 = q\}
    = C^{*,\mathrm{c.o.s.}}_4 \left\{ 20 \rho^q + 12 \left(\frac{\rho}{3}\right)^q
      - 30 \left(\frac{2\rho}{3}\right)^q \right\} \quad (q \ge 1),$$
  whereas Equation (15) retains the unscaled $q - 4$ coefficients
  $\frac{4}{3^3}$ and $-\frac{5 \cdot 2^5}{3^3}$ alongside exponents $q$.
- **Formalization & counterexample**:
  - `Papers.arxiv_2111_05777.cosQueuePMF_uniformPolicy_four_zero_toReal`,
    `Papers.arxiv_2111_05777.cosQueuePMF_uniformPolicy_four_toReal`, and
    `Papers.arxiv_2111_05777.cosQueuePMF_uniformPolicy_four_toReal_ge_four` prove both the exact
    power-of-$q$ closed form for all $q \ge 1$ and the Appendix D $q - 4$ representation, with the
    exact normalization constant `cosCompleteFourConst`.
  - `Papers.arxiv_2111_05777.cos_complete_four_exponent_shift_discrepancy` witnesses on
    `cosQueuePMF 4 (1 / 2) 1 (uniformPolicy 4)` at $q = 1$ that the unshifted RHS disagrees with
    the stationary probability.

### 4. Exponent-Shift Factors in Lemma 5 (Equation (16))

- **Source location (`arXiv:2111.05777v2`)**: Subsection 4.2, Lemma 5 (Equation (16),
  lines 474–483) and Appendix D (line 816).
- **Note**: Analogously to Lemma 4, rewriting the Appendix D $q - 4$ expression
  $$C' \rho^{q-4} \left\{ 5 + \frac{1}{3} \left(\frac{1}{2}\right)^{q-4}
    - 2 \left(\frac{2}{3}\right)^{q-4} \right\}$$
  in powers of $q$ with $C^{\mathrm{hom,c.o.s.}}_4 = C' \rho^{-4}$ (the unnumbered
  normalization-constant display in Lemma 5, lines 480–482, which
  is exact and satisfies $\mathbb{P}\{Q^{\mathrm{hom,c.o.s.}}_4 = 0\} = \frac{11}{48}
  C^{\mathrm{hom,c.o.s.}}_4$) multiplies $\frac{1}{3}$ by $2^4 = 16$ and $-2$ by $(3/2)^4 = 81/16$,
  yielding
  $$\mathbb{P}\{Q^{\mathrm{hom,c.o.s.}}_4 = q\}
    = C^{\mathrm{hom,c.o.s.}}_4 \left\{ 5 \rho^q + \frac{16}{3} \left(\frac{\rho}{2}\right)^q
      - \frac{81}{8} \left(\frac{2\rho}{3}\right)^q \right\} \quad (q \ge 1),$$
  whereas Equation (16) retains the unscaled coefficients $\frac{1}{3}$ and
  $-2$ alongside exponents $q$ (and line 816 contains a display typo writing $\frac{1}{2}(2/3)^{q-4}$
  for $\frac{1}{3}(1/2)^{q-4}$).
- **Formalization & counterexample**:
  - `Papers.arxiv_2111_05777.cosQueuePMF_homRingPolicy_four_zero_toReal`,
    `Papers.arxiv_2111_05777.cosQueuePMF_homRingPolicy_four_toReal`, and
    `Papers.arxiv_2111_05777.cosQueuePMF_homRingPolicy_four_toReal_ge_four` prove both the exact
    power-of-$q$ closed form for all $q \ge 1$ and the $q - 4$ representation, with the exact
    normalization constant `cosHomRingFourConst`.
  - `Papers.arxiv_2111_05777.cos_ring_four_exponent_shift_discrepancy` witnesses on
    `cosQueuePMF 4 (1 / 2) 1 (homRingPolicy 4)` at $q = 1$ that the unshifted RHS disagrees with
    the stationary probability.

## Source & Attribution

- **Title**: *Power-of-two sampling in redundancy systems: the impact of assignment constraints*
- **Author(s)**: Ellen Cardinaels, Sem Borst, Johan S. H. van Leeuwaarden
- **Copyright**: Copyright © 2021 Ellen Cardinaels, Sem Borst, Johan S. H. van Leeuwaarden (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.05777 (`arXiv:2111.05777`, version `arXiv:2111.05777v2`); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations are verified under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero custom or external axioms:

- **Formalized and proved unconditionally**:
  - **Model, stability, product-form laws, and Markov global balance (Section 2 & Section 3)**:
    unordered server pairs (`ServerPair N`) and hyperedges (`ServerHyperedge N d`), classical
    uniform and weighted policies (`uniformPolicy`, `uniformHyperPolicy`, `edgeSupport`), subset
    stability (`IsCocStable`, necessary condition `IsCocStable.lam_lt_mu`, uniform-policy
    characterization `isCocStable_uniformPolicy_iff`, universal light-load sufficiency
    `isCocStable_of_mul_lam_lt_two_mu`), degree-$q$ occupancy polynomials (`alphaCoeff`),
    summability across the full stability region (`summable_cocUnnormWeight`), normalized `PMF`s and
    `Measure ℕ` (`cocOccupancyPMF`, `cocQueuePMF`, `cocQueueMeasure`), and exact continuous-time
    Markov global balance (`isGlobalBalanced_cocOccupancyPMF`).
  - **Four-server c.o.c. closed forms, boundary limits, and Proposition 1 (Subsection 3.1 & Appendix A)**:
    stationary queue-length closed forms for the uniform complete graph
    (`cocQueuePMF_uniformPolicy_four_toReal`, Lemma 1) and heterogeneous/homogeneous rings
    (`cocQueuePMF_hetRingPolicy_four_eq_completeHomogPoly`,
    `cocQueuePMF_hetRingPolicy_four_toReal`, `cocQueuePMF_homRingPolicy_four_toReal`, Lemma 2),
    confluent closed forms at the resonance parameters $\varepsilon \in \{1/3, 2/3\}$, empty-system
    derivative and global maximization at $\varepsilon = 1/2$
    (`hasDerivAt_cocQueuePMF_hetRingPolicy_four_zero`, `cocQueuePMF_hetRingPolicy_four_zero_lt_homRing`),
    negative-binomial limits $(q + 1)(1 - \rho)^2 \rho^q$ as $\varepsilon \downarrow 0$ and
    $\varepsilon \uparrow 1$, and strict first-order stochastic dominance
    $Q^*_4 \le_{\mathrm{st}} Q^{\mathrm{hom}}_4$ (`isStochasticallyDominated_uniform_homRing_four`,
    Proposition 1).
  - **Classical power-of-$d$ closed forms and full pooling dominance (Subsection 3.1)**:
    weighted-partition closed form in terms of elementary symmetric polynomials of binomial
    coefficients (`hyperCocQueuePMF_uniformHyperPolicy_eq_sum_weightedPart`) and global stochastic
    dominance of full pooling ($d = N$) over every stable weighted power-of-two policy
    (`isStochasticallyDominated_fullPool_cocQueueMeasure`).
  - **Light-traffic dominance, unconditional proof of Conjecture 2, and Corollary 1 (Subsection 3.2)**:
    prelimit $o(1)$ tail-ratio expansion (`exists_isLittleO_cocTailProb_ratio`, Lemma 3),
    light-traffic dominance (`light_traffic_dominance`, Theorem 1), permutation-averaged complete
    homogeneous polynomial representation and convexity of $\alpha_q(P)$ on the nonnegative orthant
    for **all** degrees $q \in \mathbb{N}$ (`alphaCoeff_eq_avg_completeHomogPoly`,
    `convexOn_alphaCoeff_nonneg`), unconditional proof of Conjecture 2 for all $N \ge 2$ and all
    $q \ge 0$ (`alphaCoeff_uniformPolicy_le`, `isLeast_alphaCoeff_uniformPolicy`,
    `alphaCoeff_uniform_min_forall`), and light-traffic optimality of uniform sampling for both
    $q \le 9$ (`light_traffic_uniform_dominance_le_nine`, Corollary 1) and all $q \in \mathbb{N}$
    (`light_traffic_uniform_dominance`).
  - **Birth-and-death ratio dominance and assignment design (Remark 4, Subsection 4.1 & Appendix B)**:
    global stochastic dominance under consecutive occupancy-ratio ordering
    (`stochastic_dominance_of_alphaCoeff_ratio_le`, Theorem 2), surrogate birth-and-death product
    form (`cocQueuePMF_eq_bdEffectiveDeathRate_prod`), binary job-type assignment design
    optimization (`IsFeasibleJobAssignment`, `exists_isMinOn_alphaCoeff_two_assignment`), concrete
    four-server feasibility (`exists_isFeasibleJobAssignment_four_two`), and the four-server
    two-job-type infeasibility counterexample (`not_exists_isFeasibleJobAssignment_four_two`,
    Remark 6).
  - **Homogeneous torus grids and general-$N$ ring stability (Appendix C)**:
    vertex double-counting stability criterion (`isCocStable_of_incident_sum_le`), general-$N$ ring
    stability (`isCocStable_hetRingPolicy_iff`, `isCocStable_homRingPolicy_iff`), and homogeneous
    torus grid policies on $N = m^2$ servers (`homGridPolicy`, `isCocStable_homGridPolicy_iff`,
    `homGridPolicy_simulation_sizes`).
  - **Redundancy cancel-on-start (c.o.s.) model, Lemmas 4–5, and dominance (Subsection 4.2 & Appendix D)**:
    ALIS cancel-on-start state space (`CosState`), product-form occupancy and queue-length laws
    (`cosOccupancyPMF`, `cosQueuePMF`, `cosQueueMeasure`), four-server closed forms for the uniform
    complete graph (`cosQueuePMF_uniformPolicy_four_toReal`, Lemma 4) and homogeneous ring
    (`cosQueuePMF_homRingPolicy_four_toReal`, Lemma 5), and strict first-order stochastic dominance
    $Q^{*,\mathrm{c.o.s.}}_4 \le_{\mathrm{st}} Q^{\mathrm{hom,c.o.s.}}_4$
    (`isStochasticallyDominated_cos_uniform_homRing_four`).
- **Open conjecture and numerical simulations**:
  - Conjecture 1 (global stochastic dominance $Q^* \le_{\mathrm{st}} Q(P)$
    for arbitrary $N$ and fixed $\lambda$) remains open in general and is formalized as the
    predicate `UniformDominatesRedundancyConjecture : Prop`.
  - Monte Carlo simulation curves (Join-the-Idle-Queue empirical plots in Figure 3b and c.o.c.
    simulation plots in Appendix C Figures 4–5) are numerical illustrations rather than mathematical
    theorems.

## Module Layout

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2111_05777/RedundancyModel.lean` | Server pairs, hyperedges, policies, stability `IsCocStable`, and `alphaCoeff` |
| `Papers/arxiv_2111_05777/ProductForm.lean` | Summability, `cocOccupancyPMF`, `cocQueuePMF`, `cocQueueMeasure`, global balance, Conjecture 1 |
| `Papers/arxiv_2111_05777/CompleteHomog.lean` | `completeHomogPoly`, `elemSymmPoly`, generating series, 2- and 3-variable partial fractions, Vieta inversion |
| `Papers/arxiv_2111_05777/SubsetChain.lean` | Order-statistics subset-chain identity, master subset-family formula, convexity of `completeHomogPoly` |
| `Papers/arxiv_2111_05777/RingPolicy.lean` | Cycle graph structure, `hetRingPolicy`, `homRingPolicy`, and symmetry around $\varepsilon = 1/2$ |
| `Papers/arxiv_2111_05777/FourServerCoc.lean` | Lemmas 1 & 2, resonance closed forms at $\varepsilon \in \{1/3, 2/3\}$, homogeneous ring law |
| `Papers/arxiv_2111_05777/FourServerDominance.lean` | Empty-system derivative & extremality, $\varepsilon \to 0, 1$ negative-binomial limits, Proposition 1 |
| `Papers/arxiv_2111_05777/LightTraffic.lean` | Lemma 3, Theorem 1, convexity of `alphaCoeff`, unconditional proof of Conjecture 2, Corollary 1 |
| `Papers/arxiv_2111_05777/AssignmentDesign.lean` | Remark 4 & Theorem 2, birth-death product form, Section 4.1 assignment design & Remark 6 |
| `Papers/arxiv_2111_05777/PowerOfD.lean` | Classical power-of-$d$ closed form and global stochastic dominance of full pooling ($d = N$) |
| `Papers/arxiv_2111_05777/TorusGrid.lean` | Vertex double-counting stability, arbitrary-$N$ rings, homogeneous torus grid `homGridPolicy` |
| `Papers/arxiv_2111_05777/CancelOnStart.lean` | Redundancy c.o.s. state space `CosState`, summability, `cosOccupancyPMF`, `cosQueuePMF`, `cosQueueMeasure` |
| `Papers/arxiv_2111_05777/FourServerCos.lean` | Amended Lemmas 4 & 5, normalization constants, and $q - 4$ representations |
| `Papers/arxiv_2111_05777/CosDominance.lean` | Four-server c.o.s. strict stochastic dominance $Q^{*,\mathrm{c.o.s.}}_4 \le_{\mathrm{st}} Q^{\mathrm{hom,c.o.s.}}_4$ |

See `## Formalization Notes` for statement discrepancies and formalization notes documented during
formalization.
