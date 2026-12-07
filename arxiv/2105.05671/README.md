# Dynamics of a Lattice 2-Group Gauge Theory Model (`arXiv:2105.05671v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `0`-`sorry` Lean 4 formalization of the mathematical definitions,
constructions, dualities, factorization theorems, renormalization-group fixed-point phase laws,
Monte Carlo simulation foundations, and CW-complex Wilson surface theory from:

> Arkadiusz Bochniak, Leszek Hadasz, Piotr Korcyl, and Błażej Ruba,
> *Dynamics of a lattice 2-group gauge theory model*,
> `arXiv:2105.05671v2` (`hep-lat`, 2021), DOI: `10.1007/JHEP09(2021)068`.

## Overview and Module Map

The paper investigates a $D$-dimensional (in particular $D = 4$) periodic hypercubic lattice
2-group gauge theory built from the crossed module $\mathbb{Z}_4 \xrightarrow{\cdot 2} \mathbb{Z}_4$
with non-trivial base action $a \rhd b = (-1)^a b$. Link variables $m_\mu(x) \in \mathbb{Z}_4$ and
face variables $n_{\mu\nu}(x) \in \mathbb{Z}_4$ satisfy the fake-flatness constraint
$2 n_{\mu\nu}(x) = f_{\mu\nu}(x)$, coupled via the Wilson-type action
$S = J_1 S_1(m) + J_2 S_2(m, n)$ built from plaquette holonomies $f_{\mu\nu}(x)$ and 2-group cube
holonomies $g_{\mu\nu\rho}(x)$. Despite the local factorization of plaquette and cube dynamics into
decoupled $\mathbb{Z}_2$ gauge / Ising sectors, non-local Polyakov surface observables exhibit four
distinct phases and spontaneous electric 2-form symmetry restoration in topologically charged
($Q_\mu = -1$) sectors.

| Module | Paper Section | Key Formalized Contents |
| :--- | :--- | :--- |
| `Defs.lean` | §2.1 (`main.tex:82-143`) | Crossed module `zmod4DoubleHom` (`IsCrossedModule`), $\pi_1(\Delta) \cong \pi_2(\Delta) \cong \mathbb{Z}_2$, periodic torus `TorusSite D L`, `plaquette`, `IsFakeFlat`, `cubeObservable`, evenness of $g_{\mu\nu\rho}(x)$ under fake flatness, `plaquetteAction`, `cubeAction`, `totalAction`, `siteGaugeTransform`, `linkGaugeTransform`, and gauge invariance |
| `OrderParameters.lean` | §2.2 (`main.tex:144-180`) | `polyakovSum`, `polyakovLoop` ($p_\mu(x) \in \{\pm 1, \pm \mathrm{i}\}$), `topologicalCharge` ($Q_\mu = p_\mu(x)^2 \in \{\pm 1\}$, spatial constancy under fake flatness), `canonicalSectorLink` realizing all $2^D$ topological sectors, `electricOneFormSym`, `polyakovLoopAvg`, and plaquette-only functional dependence of $P_\mu$ |
| `PolyakovSurface.lean` | §2.2 (`main.tex:181-228`) | Path transport `parallelTransport`, `PlanePathSystem`, `polyakovPlaneWith`, path-choice independence under vanishing plaquettes or trivial topological charge (`polyakovPlaneWith_path_indep_of_plaquette_eq_zero`, `polyakovPlaneWith_path_indep_of_trivial_charge`) and fake-flat charged-sector path-dependence counterexample (`exists_polyakovPlaneWith_path_dep`), `polyakovPlane` ($p_{\mu\nu}(x) \in \{\pm 1\}$, gauge invariance), `electricTwoFormSym`, `polyakovPlaneAvg`, and cube-holonomy constancy theorem (`polyakovPlane_const_of_cubeObservable_eq_zero`) |
| `LocalMoves.lean` | §2.3 (`main.tex:229-250`) | Constraint-preserving `linkMove` (Eq. (2.17)) and `faceMove` (Eq. (2.18)), invariance of fake flatness, cube observables, and topological charges, group laws and commutativity, `singleLinkMove` / `singleFaceMove` decompositions, discrete mod-2 torus Poincaré integration (`torusPotential`), and sector transitivity modulo `siteGaugeTransform` (`exists_gauge_and_moves_of_eq_sector`) |
| `Factorization.lean` | §2.2, §2.3 (`main.tex:166, 217, 251-315`) | Boltzmann `stateSum`, `partitionFn`, `expectation`, symmetry selection rules $\langle p_\mu(x) \rangle = 0$ and $\langle p_{\mu\nu}(x) \rangle = 0$, topological-sector invariance of $W_{O_2}(J_2; m) = W_{O_2, Q}(J_2)$ (`faceSectorWeight_eq_sectorWeight`), exact site-gauge orbit counts ($4^{N_0 - 1}$ and $2^{N_0 - 1}$), `stateSum_factorization` (repaired Eq. (2.24)), `expectation_factorization` (Eq. (2.25)) and Corollaries 1–3, and sector free-energy bounds (Eqs. (2.26)–(2.29)) |
| `Duality.lean` | §2.4, §3.2 (`main.tex:316-344, 424-428`) | Certified bounds for $J_1^{\mathrm{crit}} = \frac{1}{2}\mathrm{arsinh}(1) \approx 0.441$ and $J_2^{\mathrm{crit}} \approx 0.953294(1)$ (`abs_j1Crit_sub_approx_lt`, `abs_j2Crit_sub_reported_lt`), `IsKramersWannierDual`, `dualCoupling`, `selected_couplings_straddle_crit`, exact finite-torus $\mathbb{Z}_2$ Kramers–Wannier dualities (`wegner_kramers_wannier_duality`, `trivialSector_kramers_wannier_duality`), and $D = 4$ ground-state orbit counts ($16$ Wegner minima, $256$ $\mathbb{Z}_4$ minima, $16$ per sector) |
| `PhaseDiagram.lean` | §2.4, §3.3 (`main.tex:345-365, 465-520`) | `sectorExpectation`, exact Wegner reduction of $\langle P_\mu \rangle$, RG fixed-point scaling laws $\langle P_\mu^2 \rangle_{s, 0, J_2} = V_\perp^{-1}$, $P_\mu|_{J_1 = \infty} = 1$, $\langle P_{\mu\nu}^2 \rangle_{s, J_1, 0} = V_\perp^{-1}$, electric 2-form symmetry restoration $\langle P_{\mu\nu}^2 \rangle_{s, 0, J_2} = V_\perp^{-1}$ for all $J_2 \in \mathbb{R}$ and at $J_2 = \infty$ when $Q_\mu = -1$, and $P_{\mu\nu}|_{J_2 = \infty} = 1$ when $Q_\mu = Q_\nu = 1$ or $J_1 = \infty$ |
| `MonteCarlo.lean` | §3.1, §3.2 (`main.tex:366-464`) | 4D simulation torus `mcTorusLengths` ($V = L^3 L_3$), `metropolisAccept` (Eq. (3.2)), `metropolis_detailed_balance`, unit acceptance of over-relaxation moves, `coldChargedConfig` and `hotInitialConfig`, slice ergodicity (`exists_singleMoves_on_fixedParitySlice`) and Boltzmann equivalence (`sliceExpectation_eq_sectorExpectation`), local observables `avgPlaquetteObs` ($F$, Eq. (3.3)) and `avgCubeObs` ($G$, Eq. (3.4)), affine action laws $S_1 = 6 V (F - 1)$ and $S_2 = 4 V (G - 1)$, decoupling of $\langle F \rangle$, $\langle G \rangle$, and `cubeFluctuation`, and joint continuity in $(J_1, J_2)$ |
| `WilsonSurface.lean` | Appendix A (`main.tex:555-584`) | General crossed-module Wilson surfaces on pointed CW-complexes (`RelativeHurewiczData`), Hurewicz kernel product decomposition (`mem_ker_h2_iff_list_prod`), cycle kernel theorem (`phi_mem_ker_of_cycle`), gauge invariance (`wilsonSurface_gauge_invariant`, Eq. (A.1)), homology-class independence (`phi_indep_of_rep_of_flat`, `phi_indep_of_rep_of_trivial_piOne`, Eq. (A.2)), and concrete non-vacuous witness (`exists_nontrivial_zmod4_wilsonSurface`) |
| `Counterexamples.lean` | §2.3, §2.4, §3.1 | Shared-carrier disproofs of the three local typographical/index discrepancies documented below |

## Formalization Notes

### Site-Gauge Orbit Cardinality and Unnormalized Wegner Prefactor (`main.tex:278-281`)

In `main.tex:278-281` (including Eq. (2.24)), the text states that each
site-gauge orbit of link configurations has $4^{N_1 - 1}$ representatives ($2^{N_1 - 1}$ with all
$m_\mu(x)$ even), where $N_1 = D \prod_\mu L_\mu$ is the number of lattice links, yielding an
overall prefactor $2^{N_1 - 1}$ in Eq. (2.24). Because site gauge parameters $\xi(x) \in \mathbb{Z}_4$
are indexed by lattice sites ($N_0 = \prod_\mu L_\mu$) modulo the $4$ spatially constant shifts, the
exact counts are $4^{N_0 - 1}$ and $2^{N_0 - 1}$. In `Factorization.lean`, we prove the sharp exact
identities `card_siteGaugeOrbit`, `card_even_in_siteGaugeOrbit`, and `stateSum_factorization` with
$N_0$; in `Counterexamples.lean`, we disprove the $N_1$-indexed formulas for all $D \ge 2$
(`not_card_siteGaugeOrbit_eq_four_pow_numLinks_sub_one`,
`not_card_even_in_siteGaugeOrbit_eq_two_pow_numLinks_sub_one`, and
`not_stateSum_factorization_with_numLinks`). The prefactor cancels completely in the normalized
Factorization Theorem Eq. (2.25) (`expectation_factorization`), which holds verbatim.

### Misquoted 4D Ising Critical Coupling in Kramers–Wannier Duality (`main.tex:336-341`)

In `main.tex:339`, Lundow and Markström's 4D Ising critical coupling $J_{\mathrm{Ising}}^{\mathrm{crit}}
= 0.1496947(5)$ is quoted with an omitted digit `9` as $0.149647(5)$ before substituting into
$\sinh(2 J_2^{\mathrm{crit}})\sinh(2 J_{\mathrm{Ising}}^{\mathrm{crit}}) = 1$ (Eq. (2.31)) to obtain
$J_2^{\mathrm{crit}} = 0.953294(1)$ (Eq. (2.32)). In `Counterexamples.lean`, we prove that for all
$J_{\mathrm{Ising}} \in [0.149642, 0.149652]$ and all $J_2 \in [0.953293, 0.953295]$,
$\sinh(2 J_{\mathrm{Ising}})\sinh(2 J_2) < 1$
(`not_isKramersWannierDual_misquoted_ising_and_reported_j2`) and `dualCoupling 0.149647 > 0.9534`
(`gt_dualCoupling_misquoted_ising`). Restoring $0.1496947$ (`jIsingCritCorrected` in `Duality.lean`)
certifies $|J_2^{\mathrm{crit}} - 0.953294| < 10^{-6}$ (`abs_j2Crit_sub_reported_lt`).

### Link-Parity Conservation Under Local Moves (`main.tex:382`)

In `main.tex:382` (qualified to a fixed topological sector in `main.tex:394`), it is stated that any
two configurations can be linked by a finite chain of local moves Eqs. (2.17) and (2.18)
(`linkMove` and `faceMove`). Because both moves shift $m_\mu(x)$ by even elements $2 \psi_\mu(x) \in
\{0, 2\}$, `linkParity cfg.m` is strictly conserved (`linkParity_linkMove`, `linkParity_faceMove`),
so gauge-equivalent configurations with distinct link parities cannot be linked by Eqs. (2.17)–(2.18)
alone (`exists_same_sector_not_reachable_by_localMoves` in `Counterexamples.lean`). In
`MonteCarlo.lean`, we prove that single-cell local moves act transitively on each canonical
fixed-link-parity slice (`exists_singleMoves_on_fixedParitySlice`) and that the $2^{N_0}$ binary
site-gauge shifts map `Bool^{N_0} × Slice` uniformly 2-to-1 onto the sector ($2^{N_0 - 1}$
gauge-isomorphic slices), so the slice Boltzmann expectation equals the full-sector Boltzmann
expectation for every site-gauge-invariant observable (`sliceExpectation_eq_sectorExpectation`).

### Empirical Monte Carlo Curves and Finite-Size Fit Table (`main.tex:436-545`)

Figures 1–5 and Table 1 (`main.tex:522-545`) report empirical Markov-chain Monte Carlo sample means
and two-parameter least-squares fit coefficients at finite couplings $(J_1, J_2) \in \{0.43, 0.46\}
\times \{0.10, 1.10\}$ on lattices $L \in \{4, \dots, 8\}$, while Eqs. (3.7)–(3.12) in
`main.tex:505-517` summarize the full-phase numerical $L_3 \to \infty$ behavior across
$J_1 \gtrless J_1^{\mathrm{crit}}, J_2 \gtrless J_2^{\mathrm{crit}}$. All mathematical definitions,
exact algorithmic identities (Metropolis detailed balance, over-relaxation acceptance, cold/hot
initial states, slice ergodicity, and Boltzmann equivalence), local observable action identities and
sector decouplings, certified critical couplings straddled by $\{0.43, 0.46\} \times \{0.10, 1.10\}$,
and the exact analytical renormalization-group fixed-point scaling laws at the four corners
$(0, 0), (\infty, 0), (0, \infty), (\infty, \infty)$ are formalized in full in `Duality.lean`,
`PhaseDiagram.lean`, and `MonteCarlo.lean`.

## Source & Attribution

- **Source paper**: Arkadiusz Bochniak, Leszek Hadasz, Piotr Korcyl, and Błażej Ruba,
  *"Dynamics of a lattice 2-group gauge theory model"*, `arXiv:2105.05671v2`,
  <https://arxiv.org/abs/2105.05671>, DOI: `10.1007/JHEP09(2021)068` (2021).
  Original paper copyright (c) 2021 the author(s).
- **Source license**: Creative Commons Attribution 4.0 International (`CC-BY-4.0`,
  <https://creativecommons.org/licenses/by/4.0/>; legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation notice**: Adapted (AI-generated Lean 4 formalization) from the `CC-BY-4.0` source
  above, provided without warranties; mathematical statements and proofs have been translated and
  formalized in Lean 4 (with local typographical/index repairs documented above), and no endorsement
  by the original authors is implied.
