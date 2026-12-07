# Normalized Ground States for Kirchhoff Equations in $\mathbb{R}^3$ with a Critical Nonlinearity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2103.07174v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Paper: Penghui Zhang and Zhiqing Han, *"Normalized ground states for Kirchhoff equations in $\mathbb{R}^3$ with a critical nonlinearity"*, `arXiv:2103.07174v1` (submitted 2021-03-12; DOI: https://doi.org/10.1063/5.0067520).

### 1. Omission of the Mass Constraint $u \in S(c)$ in the Definition of $V(c)$

- **Source location**: `main.tex`, Section 2, Lemma 2.1 (lines 193–199), used in Theorem 1.1 and Eq. (1.3) (lines 130–136) and Section 3, Lemma 3.7 (lines 500–506).
- **Statement in `arXiv:2103.07174v1`**: Line 196 defines the Pohozaev set as
  $$V(c) \triangleq \{u \in H : P(u) = 0\},$$
  without intersecting with the prescribed-mass sphere $S(c) = \{u \in H^1(\mathbb{R}^3) : \|u\|_2^2 = c^2\}$. Lemma 3.7 then asserts that $m(c) \triangleq \inf_{u \in V(c)} E(u)$ satisfies $m(c) = \gamma_c > 0$, and Theorem 1.1 asserts that the normalized ground state $u_c \in S(c)$ satisfies $E(u_c) = \inf_{u \in V(c)} E(u)$.
- **Note**: For every $a > 0$, $b > 0$, $c > 0$, and $\frac{14}{3} \le p < 6$, the zero function $0 \in H^1(\mathbb{R}^3)$ satisfies $P(0) = 0$ and $E(0) = 0$, while $E(u) = E(u) - \frac{1}{4} P(u) \ge 0$ for all $u \in H^1(\mathbb{R}^3)$ with $P(u) = 0$. Consequently, the literal unconstrained set $\{u \in H^1(\mathbb{R}^3) : P(u) = 0\}$ has energy infimum $0$, whereas the mountain-pass level $\gamma_c$ on $S(c)$ is strictly positive ($\gamma_c > 0$). Step 4 of the proof of Lemma 3.7 (`main.tex`, lines 565–569) explicitly uses the Gagliardo–Nirenberg–Sobolev inequality with fixed mass $\|u\|_2 = c > 0$ to bound $\inf_{V(c)} \|\nabla u\|_2 \ge \delta > 0$, confirming that $u \in S(c)$ was intended in the definition of $V(c)$ (matching Lemma 2.2, line 208).
- **Counterexample and formalization**:
  - `Papers.arxiv_2103_07174.literalPohozaevSet` and `Papers.arxiv_2103_07174.errata_literalPohozaevSet_inf_nonpos` (`Papers/arxiv_2103_07174/Defs.lean`) prove under standard Lean axioms that for all $a > 0$ and $p \ge \frac{14}{3}$, $(0 : H^1(\mathbb{R}^3)) \in \{u \in H^1(\mathbb{R}^3) : P(u) = 0\}$, $E(0) = 0$, and $\inf \{E(u) : P(u) = 0\} = 0$, while `Papers.arxiv_2103_07174.lemma_gammac_mc` (`Papers/arxiv_2103_07174/SymmetryReduction.lean`) proves $\gamma_c > 0$ for all $a, b, c > 0$ and $\frac{14}{3} \le p < 6$.
  - `Papers.arxiv_2103_07174.pohozaevManifold` (`Papers/arxiv_2103_07174/Defs.lean`) defines the repaired Pohozaev manifold $V(c) = \{u \in S(c) : P(u) = 0\}$, on which Lemma 2.1 (`pohozaev_of_weakKirchhoffSol`), Lemma 2.2 (`fiberEnergyPhi_deriv_eq_zero_iff_mem_pohozaevManifold`), Lemma 3.7 (`lemma_gammac_mc`), and Theorem 1.1 (`exists_normalized_ground_state`) hold in full.

## Source & Attribution

- **Title**: *Normalized ground states for Kirchhoff equations in R3 with a critical nonlinearity*
- **Author(s)**: Penghui Zhang, Zhiqing Han
- **Copyright**: Copyright © 2022 Penghui Zhang, Zhiqing Han (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.07174v1 (`arXiv:2103.07174v1`); DOI: https://doi.org/10.1063/5.0067520; Journal of Mathematical Physics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. Mathematical statements and proofs were translated and formalized in Lean 4 (including the mass-constraint repair to the Pohozaev manifold $V(c)$ documented in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization establishes all results of `arXiv:2103.07174v1` in `namespace Papers.arxiv_2103_07174` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no unproved conjecture hypotheses.

Given parameters $a, b > 0$, mass $c > 0$, and $L^2$-supercritical / Sobolev-subcritical exponent $\frac{14}{3} \le p < 6$, the paper studies normalized ground-state weak solutions $(u_c, \lambda_c) \in S(c) \times \mathbb{R}$ of the nonlocal critical Kirchhoff equation on $\mathbb{R}^3$:
$$-\left(a + b \int_{\mathbb{R}^3} |\nabla u|^2 \, dx\right) \Delta u = \lambda u + |u|^{p-2} u + u^5 \quad \text{in } \mathbb{R}^3, \qquad \int_{\mathbb{R}^3} u^2 \, dx = c^2.$$

All Sobolev spaces and operators are represented on shared canonical carriers:
- Ambient space `R3 := EuclideanSpace ℝ (Fin 3)`, whole-space Sobolev space `H1R3 := TauCeti.W1p0 (volume : Measure R3) (⊤ : Opens R3) 2`, homogeneous Sobolev space `D12R3 := TauCeti.D1p0 (volume : Measure R3) (⊤ : Opens R3) 2`, radial subspace `TauCeti.IsRadialW1p`, and Hilbert product `ProductH := WithLp 2 (H1R3 × ℝ)`.
- Best Sobolev constant $S$ (`sobolevBestConstS`), Talenti instantons $U_\varepsilon$ (`talentiInstanton`), and three-dimensional Gagliardo–Nirenberg–Sobolev inequality (`gns_inequality`).

See `## Formalization Notes` for a note on the omission of $u \in S(c)$ in the display defining $V(c)$ in Lemma 2.1 (`main.tex`, line 196) and its compiling counterexample `errata_literalPohozaevSet_inf_nonpos`.

## Module Overview

- `Papers/arxiv_2103_07174/Sobolev.lean` — Canonical Sobolev carriers $H^1(\mathbb{R}^3)$, $D^{1,2}(\mathbb{R}^3)$, $\mathbb{H}$, radial subspace $H_r^1(\mathbb{R}^3)$, Sobolev constant $S$ (Eq. (2.1)), Talenti instanton $U_\varepsilon$ (Eq. (2.2)), and 3D Gagliardo–Nirenberg–Sobolev inequality (Eq. (2.3)).
- `Papers/arxiv_2103_07174/FiberMap.lean` — Mass-preserving dilation $H(u, s)(x) = e^{3s/2} u(e^s x)$, norm scaling laws, and joint continuity (Remark 2.3, Eq. (2.4)).
- `Papers/arxiv_2103_07174/Defs.lean` — Variational functionals $E, \Psi, I, P, \Phi_u$, constraint sets $S(c), S_r(c), A_c, B_c$, repaired Pohozaev manifold $V(c)$ (`pohozaevManifold`) and literal-definition disproof (`errata_literalPohozaevSet_inf_nonpos`), mountain-pass path classes and minimax levels, weak solution predicates (Eq. (1.1), Eq. (4.5)), weighted functionals $J_\lambda, P_\lambda$, and critical threshold $\gamma^*_c$.
- `Papers/arxiv_2103_07174/VariationalCalculus.lean` — Fréchet derivatives and $C^1$ regularity of $\|\nabla u\|_2^2$, $\Psi$, $\|u\|_p^p$ ($2 < p \le 6$), $E$, $J_\lambda$, and $I(u, s)$.
- `Papers/arxiv_2103_07174/DilationSymmetry.lean` — Inverse fiber dilation, horizontal and vertical chain-rule identities for $I'(u, s)$, isometric $O(3)$ equivariance, and orthogonal-projection norm transfer from radial tangent spaces to full tangent spaces.
- `Papers/arxiv_2103_07174/FiberGeometry.lean` — Algebraic Sobolev splitting system (Lemma 2.4), critical-point characterization on fibers (Lemma 2.2), unique global fiber maximizer, and fiber asymptotics (Lemma 3.1).
- `Papers/arxiv_2103_07174/MountainPassGeometry.lean` — Separating gradient barrier $K_c > 0$ (Lemma 3.2), path nonemptiness, and minimax level equivalence $\widetilde{\gamma}_c = \gamma_c$ (Proposition 3.3).
- `Papers/arxiv_2103_07174/SymmetryReduction.lean` — Bounded-ball Schwarz symmetrization approximation and whole-space identity $m(c) = \gamma_c = \gamma_{c,r} = m_r(c) > 0$ (Lemma 3.7).
- `Papers/arxiv_2103_07174/EllipticRegularity.lean` — Critical Brezis–Kato $L^6 \to L^{18}$ bootstrap, global $L^\infty(\mathbb{R}^3)$ bound, and $H^2(\mathbb{R}^3)$ coordinate weak derivatives for frozen-coefficient critical elliptic weak solutions (Eq. (4.5)).
- `Papers/arxiv_2103_07174/Pohozaev.lean` — Radial virial cutoff integration by parts, frozen-coefficient Pohozaev and action identities (Eq. (4.6)), and Kirchhoff Pohozaev manifold membership (Lemma 2.1).
- `Papers/arxiv_2103_07174/Instanton.lean` — Smooth radial cutoff Talenti instantons $u_\varepsilon = \varphi U_\varepsilon$, asymptotic norm estimates (Eq. (3.4)), and strict mountain-pass energy upper bound $\gamma_c \le \gamma_{c,r} < \gamma^*_c$ (Lemma 3.6).
- `Papers/arxiv_2103_07174/Minimax.lean` — Quantitative Ekeland variational principle on $\widetilde{\Gamma}_c$ and $\widetilde{\Gamma}_{c,r}$ (Proposition 3.4), Pohozaev–Palais–Smale sequences (Proposition 3.5), and Hilbert-space Lagrange multiplier rule (Eq. (4.1)).
- `Papers/arxiv_2103_07174/GroundState.lean` — Section 4 concentration-compactness and Brezis–Lieb splitting, existence of radial normalized ground states (Theorem 1.1 and Eq. (1.3): `exists_normalized_ground_state`, `exists_radial_normalized_ground_state`, `exists_ground_state_pair`), and concrete non-vacuity witness (`exists_normalized_ground_state_example`).
