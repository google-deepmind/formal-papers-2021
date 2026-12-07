# Semiclassical Analysis in the Limit Circle Case (`arXiv:2106.04196`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of D. R. Yafaev, *Semiclassical analysis in the limit circle case* (`arXiv:2106.04196`).

## Source & Attribution

- **Title**: *Semiclassical analysis in the limit circle case*
- **Author(s)**: D. R. Yafaev
- **Copyright**: Copyright © 2021 D. R. Yafaev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.04196 (`arXiv:2106.04196v1`); arXiv math.CA (2021-06-08)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization covers all compiled definitions, constructions, lemmas, propositions, theorems, and corollaries in Sections 1–4 of `arXiv:2106.04196` for regular Sturm–Liouville differential expressions

$$(\mathsf{H} u)(x) = -(p(x) u'(x))' - q(x) u(x), \qquad x \in \mathbb{R}_+ = (0, \infty),$$

under the semiclassical limit-circle hypotheses $a(x) = (p(x) q(x))^{-1/4} \in L^2(x_0, \infty)$, $a(p a')' \in L^1(x_0, \infty)$, and $\lim_{x \to \infty} p(x) a'(x) a(x) = 0$. All theorems are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders and no custom axioms.

## Module Map

### `Papers/arxiv_2106_04196/`

- [`Papers/arxiv_2106_04196.lean`](Papers/arxiv_2106_04196/): Top-level module exporting the full formalization in `namespace Papers.arxiv_2106_04196`.
- [`Defs.lean`](Papers/arxiv_2106_04196/Defs.lean): Half-line Hilbert space $L^2(\mathbb{R}_+)$, semiclassical Liouville–Green ansatz coefficients ($a$, $\xi$, $\Xi$, $\rho_z$), Weyl limit-circle predicates (`IsLimitCircleAtInf`, `HasL2RegularPair`), and the minimal pre-operator $H_0$ (`minPreOp`), closure $H_{\min}$ (`minOp`), and maximal operator $H_{\max}$ (`maxOp`).
- [`JostSolutions.lean`](Papers/arxiv_2106_04196/JostSolutions.lean): Semiclassical Jost solutions $f_z(x)$ (Theorem 2.1, Lemmas 2.3–2.4), $p \equiv 1$ specializations of both semiclassical hypotheses (Remark 2.2), limit-circle sufficiency criterion (Proposition 2.5), and divergence $\Xi(x) \to +\infty$.
- [`ConnectionCoefficients.lean`](Papers/arxiv_2106_04196/ConnectionCoefficients.lean): Connection coefficients $\sigma_\pm(z), \tau_\pm(z)$ (Theorem 2.6), Wronskian identity ((2.30)) and $L^2$-norm identity (Proposition 2.7), and power-law models $p(x) = x^\beta, q(x) = x^\gamma$ ((2.33)).
- [`MinimalMaximalOp.lean`](Papers/arxiv_2106_04196/MinimalMaximalOp.lean): Green's identity on compact subintervals and on $\mathcal{D}(H_{\max})$, symmetry and closability of $H_0$, and density of $\mathcal{D}(H_0)$ in $L^2(\mathbb{R}_+)$.
- [`MaximalOpOrthogonality.lean`](Papers/arxiv_2106_04196/MaximalOpOrthogonality.lean): Construction of compactly supported bi-orthogonal test functions in $\mathcal{D}(H_0)$ (`exists_biOrthogonal_bumps`) and the double-integral orthogonality lemma (`orthogonal_sub_doubleIntegral_of_vanishing_moments`).
- [`MaximalOpAdjoint.lean`](Papers/arxiv_2106_04196/MaximalOpAdjoint.lean): Adjoint characterization of regular Sturm–Liouville operators on $\mathbb{R}_+$: $H_0^* = H_{\min}^* = H_{\max}$ (`maxOp_eq_adjoint_minPreOp`, `maxOp_eq_adjoint_minOp`) and $H_{\max}^* = H_{\min}$ (`minOp_eq_adjoint_maxOp`).
- [`QuasiResolventKernel.lean`](Papers/arxiv_2106_04196/QuasiResolventKernel.lean): Construction of the integral quasiresolvent $\mathcal{R}(z)$ (`quasiResolvent`), adjoint relation $\mathcal{R}(z)^* = \mathcal{R}(\bar{z})$, and Hilbert–Schmidt and compact operator bounds.
- [`QuasiResolvent.lean`](Papers/arxiv_2106_04196/QuasiResolvent.lean): Right-inverse identity $(H_{\max} - zI)\mathcal{R}(z) = I$ (Theorem 3.1), decomposition $u = \Gamma(z; h)\varphi_z + \mathcal{R}(z)h$ (Corollary 3.2), large-$x$ asymptotics of $(\mathcal{R}(z)h)(x)$ ((3.10)), and entire analyticity $z \mapsto \mathcal{R}(z)$.
- [`AsymptoticBoundary.lean`](Papers/arxiv_2106_04196/AsymptoticBoundary.lean): Asymptotic boundary functionals $s_\pm(u)$ (Theorem 4.1), asymptotic Green's identity (Proposition 4.2, repaired; see [Formalization Notes](#formalization-notes)), characterization of $\mathcal{D}(H_{\min})$ by $v(x) = o(a(x))$ and $s_+(v) = s_-(v) = 0$ (Proposition 4.3), quotient isomorphism $\mathcal{D}(H_{\max})/\mathcal{D}(H_{\min}) \simeq \mathbb{C}^2$, self-adjointness of $H_\omega$ for $|\omega| = 1$, and completeness of the family $\{H_\omega : |\omega| = 1\}$ (Theorem 4.4).
- [`SelfAdjointExtensions.lean`](Papers/arxiv_2106_04196/SelfAdjointExtensions.lean): Deficiency index $d_\pm = \dim \ker(H_{\max} - zI) = 1$, Krein-type resolvent formula $(H_\omega - zI)^{-1}h = \gamma_\omega(z)\langle h, \varphi_{\bar{z}}\rangle\varphi_z + \mathcal{R}(z)h$ (Theorem 4.5), Hilbert–Schmidt resolvent and discrete spectrum (Corollary 4.6), Nevanlinna spectral measure formula (Theorem 4.7, repaired; see [Formalization Notes](#formalization-notes)), and eigenfunction uniqueness.
- [`VonNeumannParametrization.lean`](Papers/arxiv_2106_04196/VonNeumannParametrization.lean): Smooth tail cut-off $\tilde{\theta}_0 = \chi\theta_0$ ((4.14)) and the Cayley/fractional-linear correspondence $\omega(t) = (t\sigma_+(0) + \tau_+(0))/(t\sigma_-(0) + \tau_-(0))$ ((4.15)) identifying von Neumann extensions $H^{(t)}$ ($t \in \mathbb{R} \cup \{\infty\}$) with asymptotic extensions $H_\omega$ ($\omega \in \mathbb{T}$).
- [`WronskianParametrization.lean`](Papers/arxiv_2106_04196/WronskianParametrization.lean): Classical Wronskian boundary parametrization $\widetilde{H}_s$ (Section 4.5, repaired under nonzero asymptotic Wronskian; see [Formalization Notes](#formalization-notes)), together with a universal refutation and linearly independent genuine-carrier counterexample to the compiled vanishing-Wronskian line.

### Supporting Domain Modules (`PaperLib/`)

- `PaperLib.Analysis.SturmLiouville.HalfLine`: Regular Sturm–Liouville initial-value solutions $\varphi_z, \theta_z$ on $[0, \infty)$, boundary conditions at $x = 0$, Wronskians, and complex-conjugation symmetries.
- `PaperLib.Analysis.SturmLiouville.TailVolterra`: Contraction-mapping existence and uniqueness for oscillatory Volterra integral equations on $[x_0, \infty)$.

## Formalization Notes

### 1. Sign in Proposition 4.2, (4.5)

- **Compiled Location**: `main.tex`, Section 4.1, Proposition 4.2 ((4.5), lines 870–899).
- **Compiled Statement**: Under Yafaev's inner product $\langle u, v \rangle_{\mathrm{Yaf}} = \int_0^\infty u(x)\overline{v(x)}\,dx$ (conjugate-linear in the second argument), the compiled preprint states
  $$\langle H_{\max} u, v \rangle_{\mathrm{Yaf}} - \langle u, H_{\max} v \rangle_{\mathrm{Yaf}} = 2i\bigl(s_+(u)\overline{s_+(v)} - s_-(u)\overline{s_-(v)}\bigr)$$
  for all $u, v \in \mathcal{D}(H_{\max})$.
- **Mathematical Discrepancy**: Green's identity ((3.1), `main.tex:639`) equals $\lim_{x \to \infty} p(x)\bigl(u(x)\overline{v'(x)} - u'(x)\overline{v(x)}\bigr)$. On line 896 of the proof of Proposition 4.2, the paper computes $-i p(x)\bigl(u'(x)\overline{v(x)} - u(x)\overline{v'(x)}\bigr) = 2 s_+(u)\overline{s_+(v)} - 2 s_-(u)\overline{s_-(v)} + o(1)$, which has the opposite Wronskian sign relative to (3.1). Multiplying by $-i$ gives $+i p(x)\bigl(u(x)\overline{v'(x)} - u'(x)\overline{v(x)}\bigr) = 2\bigl(s_+(u)\overline{s_+(v)} - s_-(u)\overline{s_-(v)}\bigr) + o(1)$, so the true identity carries $-2i$ instead of $+2i$:
  $$\langle H_{\max} u, v \rangle_{\mathrm{Yaf}} - \langle u, H_{\max} v \rangle_{\mathrm{Yaf}} = -2i\bigl(s_+(u)\overline{s_+(v)} - s_-(u)\overline{s_-(v)}\bigr).$$
  In Lean's conjugate-left inner product $\langle x, y \rangle_{\mathbb{C}} = \int_0^\infty \overline{x(t)}y(t)\,dt = \langle y, x \rangle_{\mathrm{Yaf}}$, this reads $\langle v, H_{\max} u \rangle_{\mathbb{C}} - \langle H_{\max} v, u \rangle_{\mathbb{C}} = -2i\bigl(s_+(u)\overline{s_+(v)} - s_-(u)\overline{s_-(v)}\bigr)$ (equivalently $\langle H_{\max} u, v \rangle_{\mathbb{C}} - \langle u, H_{\max} v \rangle_{\mathbb{C}} = 2i\bigl(\overline{s_+(u)} s_+(v) - \overline{s_-(u)} s_-(v)\bigr)$). For $p(x) = 1$, $q(x) = x^4$, $\alpha = 0$ (Neumann at $x = 0$), $x_0 = 1$, and $u = v \in \mathcal{D}(H_{\max})$ with $s_+(u) = 1$ and $s_-(u) = 0$, the LHS equals $-2i$, whereas compiled (4.5) evaluates to $+2i$.
- **Formalization**:
  - Repaired theorems: `Papers.arxiv_2106_04196.inner_maxOp_sub_inner_repaired` and `Papers.arxiv_2106_04196.inner_maxOp_sub_inner_eq` in [`Papers/arxiv_2106_04196/AsymptoticBoundary.lean`](Papers/arxiv_2106_04196/AsymptoticBoundary.lean).
  - Genuine-carrier counterexample under all standing hypotheses: `Papers.arxiv_2106_04196.counterexample_prop_resAS_compiled_eq_ABS` in [`Papers/arxiv_2106_04196/AsymptoticBoundary.lean`](Papers/arxiv_2106_04196/AsymptoticBoundary.lean).

### 2. Inner-Product Factor in Theorem 4.7, (4.13)

- **Compiled Location**: `main.tex`, Section 4.4, Theorem 4.7 ((4.13)).
- **Compiled Statement**: With Yafaev's inner product $\langle u, v \rangle_{\mathrm{Yaf}} = \int_0^\infty u(x)\overline{v(x)}\,dx$ (conjugate-linear in the second argument), the compiled preprint writes
  $$\int_{-\infty}^\infty (\lambda - z)^{-1}\,d\langle E_\omega(\lambda)h, h\rangle_{\mathrm{Yaf}} = \gamma_\omega(z)\,\lvert\langle \varphi_z, h\rangle_{\mathrm{Yaf}}\rvert^2 + \langle \mathcal{R}(z)h, h\rangle_{\mathrm{Yaf}}$$
  for $\mathrm{Im}\, z \ne 0$ and $h \in L^2(\mathbb{R}_+)$.
- **Mathematical Discrepancy**: Taking the inner product of the resolvent formula in Theorem 4.5 ((4.10)),
  $$R_\omega(z)h = \gamma_\omega(z)\,\langle h, \varphi_{\bar{z}}\rangle_{\mathrm{Yaf}}\,\varphi_z + \mathcal{R}(z)h,$$
  with $h$ yields
  $$\langle R_\omega(z)h, h\rangle_{\mathrm{Yaf}} = \gamma_\omega(z)\,\langle h, \varphi_{\bar{z}}\rangle_{\mathrm{Yaf}}\,\langle \varphi_z, h\rangle_{\mathrm{Yaf}} + \langle \mathcal{R}(z)h, h\rangle_{\mathrm{Yaf}}.$$
  In Lean's conjugate-left inner product $\langle u, v\rangle_{\mathbb{C}} = \int_0^\infty \overline{u(x)} v(x)\,dx = \langle v, u\rangle_{\mathrm{Yaf}}$, this reads
  $$\int_{-\infty}^\infty (\lambda - z)^{-1}\,d\langle E_\omega(\lambda)h, h\rangle_{\mathbb{C}} = \gamma_\omega(z)\,\langle \varphi_{\bar{z}}, h\rangle_{\mathbb{C}}\,\langle h, \varphi_z\rangle_{\mathbb{C}} + \langle h, \mathcal{R}(z)h\rangle_{\mathbb{C}}.$$
  Because $\overline{\varphi_{\bar{z}}(x)} = \varphi_z(x)$ (as $p, q$, and the boundary parameter $\alpha$ at $x = 0$ are real), $\langle h, \varphi_{\bar{z}}\rangle_{\mathrm{Yaf}} = \int_0^\infty h(x)\varphi_z(x)\,dx$, which differs from $\overline{\langle \varphi_z, h\rangle_{\mathrm{Yaf}}} = \int_0^\infty h(x)\overline{\varphi_z(x)}\,dx$ whenever $\mathrm{Im}\, z \ne 0$ and $h / \varphi_z$ is not real-valued. In particular, for $p(x) = 1$, $q(x) = x^4$, $\alpha = 0$ (Neumann condition at $x = 0$), $x_0 = 1$, $\omega = 1$, $z = i$, and $h = \varphi_i \in L^2(\mathbb{R}_+)$, we have $\gamma_1(i) \ne 0$ and $\langle h, \varphi_{-i}\rangle_{\mathrm{Yaf}} \ne \overline{\langle \varphi_i, h\rangle_{\mathrm{Yaf}}}$.
- **Formalization**:
  - Repaired theorem: `Papers.arxiv_2106_04196.integral_resolvent_diag_realSpectralPVM_extOp` in [`Papers/arxiv_2106_04196/SelfAdjointExtensions.lean`](Papers/arxiv_2106_04196/SelfAdjointExtensions.lean).
  - Genuine-carrier counterexample under all standing hypotheses: `Papers.arxiv_2106_04196.counterexample_theorem_RESc_compiled_eq_E1` in [`Papers/arxiv_2106_04196/SelfAdjointExtensions.lean`](Papers/arxiv_2106_04196/SelfAdjointExtensions.lean).

### 3. Asymptotic Wronskian Condition in Section 4.5 (line 1047)

- **Compiled Location**: `main.tex`, Section 4.5 (*Concluding remarks*), lines 1045–1054.
- **Compiled Statement**: The preprint instructs choosing real functions $\varrho_1, \varrho_2 \in \mathcal{D}(H_{\max})$ satisfying
  $$\lim_{x \to \infty} p(x)\bigl(\varrho_1'(x)\varrho_2(x) - \varrho_1(x)\varrho_2'(x)\bigr) = 0,$$
  setting $\varkappa_s = s\varrho_1 + \varrho_2$ for $s \in \mathbb{R}$ and $\varkappa_\infty = \varrho_1$, defining $\mathcal{D}_s \subset \mathcal{D}(H_{\max})$ by $\lim_{x \to \infty} p(x)(u'(x)\varkappa_s(x) - u(x)\varkappa_s'(x)) = 0$, and restricting $H_{\max}$ to $\widetilde{H}_s = H_{\max}|_{\mathcal{D}_s}$, claiming that the operators $\widetilde{H}_s$ are self-adjoint and exhaust all self-adjoint extensions of $H_{\min}$.
- **Mathematical Discrepancy**: For real-valued $u, v \in \mathcal{D}(H_{\max})$, Green's identity ((3.1)) and Proposition 4.2 give
  $$\lim_{x \to \infty} p(x)\bigl(u'(x)v(x) - u(x)v'(x)\bigr) = 2i\bigl(s_-(v)s_+(u) - s_+(v)s_-(u)\bigr),$$
  with $s_-(w) = \overline{s_+(w)}$. Whenever $\varrho_1, \varrho_2 \in \mathcal{D}(H_{\max})$ are real-valued and their asymptotic Wronskian limit vanishes, the determinant $s_-(\varrho_2)s_+(\varrho_1) - s_+(\varrho_2)s_-(\varrho_1)$ is $0$, so the complex numbers $s_+(\varrho_1)$ and $s_+(\varrho_2)$ are $\mathbb{R}$-linearly dependent. Consequently there always exists $s \in \mathbb{R} \cup \{\infty\}$ for which $s_+(\varkappa_s) = s_-(\varkappa_s) = 0$, i.e., $\varkappa_s \in \mathcal{D}(H_{\min})$. For that parameter $s$, $\widetilde{H}_s = H_{\max}$, which is not self-adjoint. Replacing $= 0$ in line 1047 with $\ne 0$ makes $\varkappa_s \notin \mathcal{D}(H_{\min})$ for every $s \in \mathbb{R} \cup \{\infty\}$ and restores self-adjointness and completeness of $\{\widetilde{H}_s : s \in \mathbb{R} \cup \{\infty\}\}$. As a concrete instance under all standing hypotheses, for $p(x) = 1$, $q(x) = x^4$, $\alpha = 0$ (Neumann condition at $x = 0$), $x_0 = 1$, taking the linearly independent real functions $\varrho_1 = \varphi_0$ and $\varrho_2 = \varphi_0 + u_{\min} \in \mathcal{D}(H_{\max}) \setminus \mathcal{D}(H_{\min})$ (with a nonzero smooth real bump $u_{\min} \in \mathcal{D}(H_{00})$ supported on $(1, 3)$), the representatives agree for $x \ge 3$ so the limiting Wronskian vanishes identically, yet for $s = -1$ we have $\varkappa_{-1} = u_{\min} \in \mathcal{D}(H_{\min})$ and $\widetilde{H}_{-1} = H_{\max}$ fails to be self-adjoint.
- **Formalization**:
  - Universal refutation for any real $\varrho_1, \varrho_2$ satisfying line 1047: `Papers.arxiv_2106_04196.not_all_isSelfAdjoint_of_tendsto_wronskian_zero` in [`Papers/arxiv_2106_04196/WronskianParametrization.lean`](Papers/arxiv_2106_04196/WronskianParametrization.lean).
  - Genuine-carrier counterexample under all standing hypotheses: `Papers.arxiv_2106_04196.counterexample_section45_wronskian_zero` in [`Papers/arxiv_2106_04196/WronskianParametrization.lean`](Papers/arxiv_2106_04196/WronskianParametrization.lean).
  - Repaired self-adjointness and completeness under nonzero limiting Wronskian: `Papers.arxiv_2106_04196.isSelfAdjoint_wronskianExtOp_of_ne_zero` and `Papers.arxiv_2106_04196.existsUnique_eq_wronskianExtOp_of_isSelfAdjoint` in [`Papers/arxiv_2106_04196/WronskianParametrization.lean`](Papers/arxiv_2106_04196/WronskianParametrization.lean).
