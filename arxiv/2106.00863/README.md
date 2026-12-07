# Bose-Einstein Condensation for Lattice Bosons (`arXiv:2106.00863v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tohru Koma, *"Bose-Einstein Condensation for Lattice Bosons"*
(`arXiv:2106.00863v1`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero external axioms or unproved hypotheses.

## Formalization Notes

The notes below record two minor constant-factor discrepancies in intermediate display formulas of
Tohru Koma, *Bose-Einstein Condensation for Lattice Bosons* (`arXiv:2106.00863v1`,
`main.tex`). Neither discrepancy affects the validity of
Theorem 2.1 (``) or its extensions in Section 3.

---

### 1. Orientation Factor of $2$ in the Ordered Nearest-Neighbor Dispersion Identity (`main.tex:114–120`)

- **Source location**: Section 2 (``), equations `(2.3)`–`(2.4)`
  (`main.tex:114–120`) relative to the Hamiltonian definition `` (`main.tex:90–94`) in
  `arXiv:2106.00863v1`.
- **Source statement**: With kinetic term defined in `` (`main.tex:92`) as the sum over
  ordered nearest-neighbor pairs
  $$H_0^{(N)} := \frac{1}{2} \sum_{x, y \in \Lambda : |x - y| = 1} (a_x^\dagger - a_y^\dagger)(a_x - a_y),$$
  equations `(2.3)`–`(2.4)` write $H_0^{(N)} = \sum_k \mathcal{E}_k \hat{a}_k^\dagger \hat{a}_k$
  with $\mathcal{E}_k := \sum_{i=1}^d (1 - \cos k^{(i)})$.
- **Mathematical note**: For periodic linear size $L \ge 3$ ($1 \ne -1$ in $\mathbb{Z}/L\mathbb{Z}$),
  each unordered lattice bond $\{x, x + e_i\}$ contributes two ordered pairs $(x, x + e_i)$ and
  $(x + e_i, x)$ to $\sum_{x, y : |x - y| = 1}$. The prefactor $\frac{1}{2}$ cancels this bond
  orientation multiplicity, leaving
  $$H_0^{(N)} = \sum_{i=1}^d \sum_{x \in \Lambda} (a_x^\dagger - a_{x+e_i}^\dagger)(a_x - a_{x+e_i})
  = \sum_k \left(\sum_{i=1}^d |1 - e^{i k^{(i)}}|^2\right) \hat{a}_k^\dagger \hat{a}_k
  = 2 \sum_k \mathcal{E}_k \hat{a}_k^\dagger \hat{a}_k,$$
  since $|1 - e^{i\theta}|^2 = 2(1 - \cos\theta)$ (for $L = 2$, $x + e_i = x - e_i$ in
  $\mathbb{Z}/2\mathbb{Z}$, so the prefactor is $1$). Because $2 > 0$, positivity and strict
  positivity for $k \ne 0$ are unchanged, and the proof of Theorem 2.1 goes through without
  modification.
- **Sharp amended statement and counterexample in Lean**:
  - Exact identity:
    `Papers.arxiv_2106_00863.kineticHamiltonianSector_eq_sum_dispersion` and
    `Papers.arxiv_2106_00863.kineticHamiltonianFock_eq_sum_dispersion` (with
    `kineticDispersionFactor L = 2` for $L \ge 3$ and `1` otherwise).
  - Genuine-carrier counterexamples to the unscaled formula:
    `Papers.arxiv_2106_00863.kineticHamiltonianSector_ne_unscaled_dispersion_sum_of_three_le`
    (for all $d \ge 1$, $L \ge 3$, $N \ge 1$) and the concrete $2$-boson specialization
    `Papers.arxiv_2106_00863.kineticHamiltonianSector_ne_unscaled_dispersion_sum` at
    $d = 1, L = 3, N = 2$.

---

### 2. Particle-Number Shift $(N - 1)/|\Lambda|$ in the Zero-Momentum Occupation Identity (`main.tex:235–239`)

- **Source location**: Section 3 (``), equation `(3.7)`
  (`main.tex:235–239`) in `arXiv:2106.00863v1`.
- **Source statement**: On the $N$-boson subspace satisfying $\sum_{x \in \Lambda} a_x^\dagger a_x = N$,
  equation `(3.7)` evaluates the zero-momentum contribution for $A_x = a_x^\dagger a_x$ as
  $$\sum_{x \in \Lambda} \frac{1}{|\Lambda|} (\hat{K}(0))^2 \hat{a}_0^\dagger a_x^\dagger a_x \hat{a}_0
  = \frac{N}{|\Lambda|} (\hat{K}(0))^2 \hat{a}_0^\dagger \hat{a}_0.$$
- **Mathematical note**: When $\Psi$ belongs to the $N$-boson sector
  ($\sum_{x \in \Lambda} n_x \Psi = N \Psi$), the annihilated vector $\hat{a}_0 \Psi$ belongs to
  the $(N - 1)$-boson sector, where the total number operator $\sum_{x \in \Lambda} a_x^\dagger a_x$
  acts as multiplication by $N - 1$ rather than $N$ (equivalently, $[\sum_x n_x, \hat{a}_0] = -\hat{a}_0$).
  Moreover, since $C_x^\dagger$ conjugates coefficients, general complex $\hat{K}(0)$ carries
  $|\hat{K}(0)|^2$, reducing to $(\hat{K}(0))^2$ when $\hat{K}(0) \in \mathbb{R}$. Note that in the
  macroscopic regime $N \gg 1$ discussed qualitatively in Section 3, $(N - 1)/|\Lambda|$ and
  $N/|\Lambda|$ have the same leading asymptotics.
- **Sharp amended statement and counterexample in Lean**:
  - Exact identities on the $N$-boson subspace:
    `Papers.arxiv_2106_00863.sum_zero_mode_siteNumber_apply_of_totalNumber` (general complex
    $\hat{K}(0)$ with $|\hat{K}(0)|^2$) and
    `Papers.arxiv_2106_00863.sum_zero_mode_siteNumber_apply_of_im_zero` (real $\hat{K}(0)$ with
    $(\hat{K}(0))^2$).
  - Genuine-carrier counterexamples to the $N/|\Lambda|$ prefactor:
    `Papers.arxiv_2106_00863.zero_mode_siteNumber_ne_N_div_card_of_pos` (for all $d, L \ge 1$,
    $N \ge 1$, and real $\hat{K}(0) \ne 0$ on $\Phi_{\mathrm{BEC}}^{(N)}$) and the concrete
    $2$-boson specialization `Papers.arxiv_2106_00863.zero_mode_siteNumber_ne_N_div_card` at
    $d = 1, L = 3, N = 2, \hat{K} \equiv 1$.

## Source & Attribution

- **Title**: *Bose-Einstein Condensation for Lattice Bosons*
- **Author(s)**: Tohru Koma
- **Copyright**: Copyright © 2021 Tohru Koma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.00863 (`arXiv:2106.00863v1`); arXiv math-ph (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, operator identity, theorem, and Section 3 model extension in
`arXiv:2106.00863v1` is formalized under standard Lean axioms on shared discrete-torus Fourier
(`ZMod.piFourierBasis`, `ZMod.piDFT`, `ZMod.piIDFT`), symmetric bosonic Fock space
(`SymmetricFock.SymFock`, `SymmetricFock.FiniteParticleSubmodule`, `SymmetricFock.SymSector`), and
Hilbert-space spectral ground-state (`LinearPMap.groundEnergy`, `LinearPMap.IsSimpleGroundState`)
carriers:

1. **Lattice and Bosonic CCR Algebra (`Defs.lean`)**: On the $d$-dimensional periodic hypercubic
   lattice $\Lambda = (\mathbb{Z}/L\mathbb{Z})^d$, we construct the wrap-around Lee metric
   $|x - y|$, nearest-neighbor site pairs, single-particle position and plane-wave orthonormal
   bases, the finite-particle bosonic Fock core and $N$-boson symmetric Hilbert sectors, and the
   creation/annihilation/number operators $a_x^\dagger, a_x, n_x$ satisfying
   $[a_x, a_y^\dagger] = \delta_{x,y}$ and $[a_x, a_y] = [a_x^\dagger, a_y^\dagger] = 0$.
2. **Fourier Modes, Dispersion, Complete BEC State, and Hamiltonians (`Model.lean`)**: Formalizes
   the momentum operators $\hat{a}_k, \hat{a}_k^\dagger$, inverse Fourier expansion, tight-binding
   dispersion $\mathcal{E}_k = \sum_{i=1}^d (1 - \cos k^{(i)})$ with strict positivity for
   $k \ne 0$, the complete Bose–Einstein condensation state
   $\Phi_{\mathrm{BEC}}^{(N)} = (N!)^{-1/2} (\hat{a}_0^\dagger)^N |0\rangle$, the equivalence
   between the total-number constraint $\sum_{x \in \Lambda} n_x \Psi = N \Psi$ and membership in
   the $N$-boson sector, and the nearest-neighbor Hamiltonian $H_g^{(N)}$.
3. **Uniqueness of the Complete BEC Ground State (`MainTheorem.lean`)**: Establishes the
   momentum-space dispersion diagonalization of $H_0^{(N)}$, the normal-ordered positive
   factorization $(a_x^\dagger - a_y^\dagger) a_x^\dagger a_x (a_x - a_y)$ of the interaction
   summand, zero-momentum cancellation in $a_x - a_y$, annihilation of $\Phi_{\mathrm{BEC}}^{(N)}$
   by both kinetic and interaction terms, bosonic zero-mode uniqueness, and uniqueness of the
   ground state $\Phi_{\mathrm{BEC}}^{(N)}$ of $H_g^{(N)}$ for all $g \ge 0$ (both via
   `LinearPMap.IsSimpleGroundState` on the $N$-boson Hilbert sector and directly on the Fock core
   under $\sum_x n_x \Psi = N \Psi$).
4. **Extended Interaction Classes and Discussion Identities (`LocalInteraction.lean`,
   `FourierKernel.lean`)**: Formalizes the general zero-sum local interaction class
   $H_{\mathrm{int}}^{(N)} = g \sum_{x \in \Lambda} C_x^\dagger A_x C_x$
   ($C_x = \sum_j \alpha_j a_{x_j}$, $\sum_j \alpha_j = 0$) and the translation-invariant
   Fourier-kernel class ($C_x = \sum_y K(x - y) a_y$, $\hat{K}(0) = 0$), proves uniqueness of the
   complete BEC ground state for both extended classes, isolates the zero-momentum contribution and
   proves the exact $(N - 1)/|\Lambda|$ occupation identity on the $N$-boson subspace, and recovers
   the standard on-site Bose–Hubbard interaction $g \sum_{x \in \Lambda} n_x(n_x - 1)$ at
   $\hat{K} \equiv 1$ and $A_x = n_x$. Qualitative heuristic remarks in Section 1 (`main.tex:78–79`,
   explicitly noted by the author as not mathematically rigorous) and Section 3
   (`main.tex:240–244, 250–254`) regarding expected suppression of condensation for peaked
   $\hat{K}(0) > 0$ are heuristic commentary rather than mathematical theorems; all algebraic
   operator identities accompanying that discussion (`(3.6)`–`(3.8)`) are formalized.

See `## Formalization Notes` for two minor constant-factor notes on intermediate displays
(`main.tex:114–120` and `main.tex:235–239`).

## Module Map

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2106_00863.lean` | Umbrella module re-exporting all formalization components |
| `Papers/arxiv_2106_00863/Defs.lean` | Periodic torus geometry, single-boson bases, Fock core, $N$-boson sectors, and CCR |
| `Papers/arxiv_2106_00863/Model.lean` | Momentum Fourier modes, dispersion $\mathcal{E}_k$, BEC state $\Phi_{\mathrm{BEC}}^{(N)}$, and $H_g^{(N)}$ |
| `Papers/arxiv_2106_00863/MainTheorem.lean` | Dispersion diagonalization, positive factorization, zero-mode uniqueness, and BEC ground-state uniqueness |
| `Papers/arxiv_2106_00863/LocalInteraction.lean` | General zero-sum local interaction class and complete BEC ground-state uniqueness |
| `Papers/arxiv_2106_00863/FourierKernel.lean` | Translation-invariant Fourier-kernel BEC models, $(N - 1)/|\Lambda|$ zero-mode identity, and Bose–Hubbard limit |
| `## Formalization Notes` | Notes and compiling counterexamples for two intermediate display prefactors |
