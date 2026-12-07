# Uncertainty Principles for Quaternion Linear Canonical S-Transform (`arXiv:2110.02170v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Mohammad Younus Bhat and Aamir Hamid Dar,
*"Uncertainty Principles for Quaternion Linear Canonical S Transform"*, `arXiv:2110.02170v1`,
built over `Mathlib` and `PaperLib` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record discrepancies encountered while formalizing Mohammad Younus Bhat and
Aamir Hamid Dar, *"Uncertainty Principles for Quaternion Linear Canonical S Transform"*,
`arXiv:2110.02170v1` (`main.tex`), together with the repaired
theorems and compiling counterexamples proved inside `Papers/arxiv_2110_02170/`.

1. **Variable clash and literal 1D LCST inversion in eqs. (2.4)–(2.5) (`main.tex`, Section 2.2, lines 118–127)**:
   Eq. (2.4) evaluates both $\overline{\psi(u - x, w)}$ and the LCT kernel $K_M^{\mu_1}(x, u)$ at
   the same variable $u$ instead of evaluating the kernel at the frequency variable $w$, while
   eq. (2.5) integrates over $dw$ against $K_M^{-\mu_1}(x, u)$ yet retains $w$ in
   $\overline{\psi(u - x, w)}$ on the left-hand side.
   * **Formalization & counterexample**: `lcst1D` preserves the literal eq. (2.4) form, while
     `lcst1DFreq`, `lct1DInv_lcst1D_ae`, and `lct1DInv_lcst1D_of_continuous` in `LCT1D.lean`
     establish exact 1D LCST inversion for `w`-independent windows with frequency kernel
     $K_M^{\mu}(x, w)$. `lcst1D_inv_literal_ne_example` (`LCT1D.lean`) exhibits
     $M = \bigl[\begin{smallmatrix} 0 & 1 \\ -1 & 0 \end{smallmatrix}\bigr]$
     (`Matrix.SpecialLinearGroup.fourierMatrix`),
     $\mu = i$, and normalized Gaussians $f = \psi = (x \mapsto e^{-\pi x^2})$ ($\int \psi = 1$)
     at $v_0 = x_0 = 0$ for which the literal $dw$-integrand in (2.5) is constant and
     non-integrable on $\mathbb{R}$, and integrating over the transform parameter $v$ also fails to
     recover $f(0)\overline{\psi(0)}$.

2. **Transposed inverse QLCT kernel in eq. (2.7) (`main.tex`, Section 2.3, line 153)**:
   Eq. (2.7) writes
   $K_{M_1}^{-\mu_1}(u_1, x_1)\,\mathcal{L}_{M_1,M_2}^{\mathbb{H}}[f](\mathbf{u})\,K_{M_2}^{-\mu_2}(u_2, x_2)$
   with transposed arguments $(u_s, x_s)$ instead of $(x_s, u_s)$, which coincides with the inverse
   kernel only when $A_s = D_s$.
   * **Formalization & counterexample**: `Quaternion.twoSidedQLCTInv` (from
     `PaperLib.Analysis.LinearCanonicalTransform.QuaternionTwoSided`) uses $(x_s, u_s)$ as in
     `twoSidedQLCTInv_twoSidedQLCT_ae` and `twoSidedQLCTInv_twoSidedQLCT_of_continuous`, and
     `twoSidedQLCTInv_literal_ne_example` in `Defs.lean` constructs
     $M_1 = M_2 = \bigl[\begin{smallmatrix} 2 & 1 \\ 1 & 1 \end{smallmatrix}\bigr]$
     ($A = 2 \neq 1 = D$) and a non-zero Schwartz signal $f$ whose two-sided QLCT is a
     kernel-modulated Gaussian, proving that the transposed integral at $\mathbf{x} = 0$ fails to
     equal $f(0)$.

3. **Kernel phase offset in eq. (3.3) (`main.tex`, Section 3.1, line 202)**:
   Eq. (3.3) writes `-\pi / 2` inside the exponent of $K_{M_s}^{\mu_s}(x_s, w_s)$, whereas
   eq. (2.3) (which places an overall factor $1/2$ outside the parentheses), eq. (2.8), and all
   derivations in Section 3.2 (lines 338–379) use `-\pi / 4`. The formalization uses
   `-\pi / 4` via `Quaternion.lctKernel` so that the QLCT Plancherel, inversion, and covariance
   identities match Sections 2.3 and 3.2.

4. **Window signature and `w`-dependent inversion in Definition 3.1 and eqs. (3.2), (3.5) (`main.tex`, Section 3.1, lines 193–196, 231–235)**:
   Definition 3.1 introduces the window as a single-variable function
   $\Psi \in L^2(\mathbb{R}^2, \mathbb{H})$ with $\int_{\mathbb{R}^2} \Psi(\mathbf{x})\,d\mathbf{x} = 1$,
   whereas eq. (3.2) evaluates $\overline{\Psi(\mathbf{u} - \mathbf{x}, \mathbf{w})}$ with a
   second argument $\mathbf{w}$, and eq. (3.5) retains $\mathbf{w}$ inside
   $\overline{\Psi(\mathbf{u} - \mathbf{x}, \mathbf{w})}$ on the left-hand side after integrating
   out $\mathbf{w}$ on the right-hand side.
   * **Formalization & counterexample**: `qLCST` preserves the two-argument signature of eq. (3.2),
     while `twoSidedQLCTInv_qLCST_ae`, `twoSidedQLCTInv_qLCST_of_continuous` (`Defs.lean`), and
     the Section 3.3–4 theorems use `w`-independent $L^2(\mathbb{R}^2, \mathbb{H})$ windows
     $\psi(\mathbf{u} - \mathbf{x})$. `qLCST_inv_w_dep_ne_example` in `Defs.lean` exhibits
     $M_1 = M_2 = \bigl[\begin{smallmatrix} 0 & 1 \\ -1 & 0 \end{smallmatrix}\bigr]$
     (`Matrix.SpecialLinearGroup.fourierMatrix`),
     $\Psi(\mathbf{t}, \mathbf{w}) = e^{-\pi\|\mathbf{t}\|^2} + e^{-\pi\|\mathbf{w}\|^2} t_0 e^{-\pi\|\mathbf{t}\|^2} i$
     (satisfying $\int_{\mathbb{R}^2} \Psi(\mathbf{t}, \mathbf{w}_0)\,d\mathbf{t} = 1$ for every
     $\mathbf{w}_0 \in \mathbb{R}^2$), and $f(\mathbf{t}) = e^{-\pi\|\mathbf{t}\|^2}$, showing at
     $\mathbf{u} = e_0$, $\mathbf{x} = 0$ that the left-hand side of eq. (3.5) depends on
     $\mathbf{w}$ while the right-hand side is constant in $\mathbf{w}$.

5. **Property 1, eq. (3.7) (`main.tex`, Section 3.2, lines 252–265)**:
   Eq. (3.7) drops the quaternion conjugate on $\Gamma(\mathbf{w})$ and moves $\Gamma(\mathbf{w})$
   to the left of $K_{M_1}^{\mu_1}(x_1, w_1) f(\mathbf{x})$ in eq. (3.6). In $\mathbb{H}$,
   $\overline{\Gamma(\mathbf{w})}$ remains conjugated and must commute with
   $K_{M_1}^{\mu_1}(x_1, w_1) f(\mathbf{x})$ to pull out on the left.
   * **Formalization & counterexample**: `qLCST_of_indep_left` (for commuting
     $\overline{\Gamma(\mathbf{w})}$), `qLCST_of_indep_left_real` (for real-valued
     $\Gamma(\mathbf{w})$), and `qLCST_indep_left_ne_unconjugated_example` in `Properties.lean`,
     exhibiting $M_1 = M_2 = \bigl[\begin{smallmatrix} 0 & 1 \\ -1 & 0 \end{smallmatrix}\bigr]$
     (`Matrix.SpecialLinearGroup.fourierMatrix`), normalized Gaussian
     $f(\mathbf{x}) = e^{-\pi\|\mathbf{x}\|^2}$, and Schwartz window
     $\Gamma(\mathbf{w}) = e^{-\pi\|\mathbf{w}\|^2}\,j$ at $\mathbf{u} = \mathbf{w} = 0$.

6. **Example 2, eq. (3.9) (`main.tex`, Section 3.2, lines 275–282)**:
   Eq. (3.9) drops the quaternion conjugate on $\Gamma(\mathbf{x})$ inside
   $g(\mathbf{x}) = f(\mathbf{x})\overline{\Gamma(\mathbf{x})}$ (and prints $\Gamma(\mathbf{t})$ on
   line 281).
   * **Formalization & counterexample**: `qLCST_of_indep_right`, `qLCST_of_indep_right_real`, and
     `qLCST_indep_right_ne_unconjugated_example` in `Properties.lean`, exhibiting
     $M_1 = M_2 = \bigl[\begin{smallmatrix} 0 & 1 \\ -1 & 0 \end{smallmatrix}\bigr]$
     (`Matrix.SpecialLinearGroup.fourierMatrix`), Schwartz signal
     $f(\mathbf{x}) = x_0 e^{-\pi\|\mathbf{x}\|^2}$, and non-constant normalized Schwartz window
     $\psi(\mathbf{t}) = (1 + t_0 i) e^{-\pi\|\mathbf{t}\|^2}$ ($\int \psi = 1$,
     $0 < \Lambda_\psi < \infty$, $\Gamma(\mathbf{x}) = \psi(\mathbf{u} - \mathbf{x})$ at
     $\mathbf{u} = \mathbf{w} = 0$).

7. **Property 3, eq. (3.11) (`main.tex`, Section 3.2, lines 302–305)**:
   Property 3 asserts left linearity for arbitrary quaternion scalars $\alpha_n \in \mathbb{H}$.
   Because $K_{M_1}^{\mu_1}(x_1, w_1)$ stands to the left of $f(\mathbf{x})$ in eq. (3.2),
   quaternionic scalars do not commute past $K_{M_1}^{\mu_1}(x_1, w_1)$ in general.
   * **Formalization & counterexample**: `qLCST_sum` and `qLCST_tsum` establish finite and
     countable linearity for real scalars $\alpha_n \in \mathbb{R}$, and
     `qLCST_smul_quat_ne_example` in `Properties.lean` disproves left $\mathbb{H}$-linearity
     using $\alpha = j$,
     $M_1 = M_2 = \bigl[\begin{smallmatrix} 0 & 1 \\ -1 & 0 \end{smallmatrix}\bigr]$
     (`Matrix.SpecialLinearGroup.fourierMatrix`), and normalized Schwartz Gaussians
     $f = \psi = (\mathbf{x} \mapsto e^{-\pi\|\mathbf{x}\|^2})$ ($\int \psi = 1$, $0 < \Lambda_\psi < \infty$).

8. **Property 5, eq. (3.13) (`main.tex`, Section 3.2, lines 324–347)**:
   Eq. (3.13) places both shift-induced phase factors on the left of $f(\mathbf{t})$ inside
   $\tilde{f}(\mathbf{t}) = \exp(\mu_1 A_1 t_1 \alpha_1 / B_1 + \mu_2 A_2 t_2 \alpha_2 / B_2) f(\mathbf{t})$,
   and omits a commutation hypothesis on the window. In the derivation (lines 344–346), the second
   factor originates from $K_{M_2}^{\mu_2}(t_2 + \alpha_2, w_2)$ on the right of $f(\mathbf{t})$ and
   $\overline{\Psi((\mathbf{u} - \boldsymbol{\alpha}) - \mathbf{t}, \mathbf{w})}$, so it acts on the
   right as $\exp(\mu_1 (A_1 t_1 \alpha_1 / B_1))\, f(\mathbf{t})\, \exp(\mu_2 (A_2 t_2 \alpha_2 / B_2))$
   (`shiftModSignal`), provided $\overline{\Psi((\mathbf{u} - \boldsymbol{\alpha}) - \mathbf{t}, \mathbf{w})}$
   commutes with $\exp(\mu_2 A_2 t_2 \alpha_2 / B_2)$. (Line 341 also omits the factor $2$ in
   $2 t_2 \alpha_2$, and line 346 writes $\mu_1$ instead of $\mu_2$ in the second kernel.)
   * **Formalization & counterexamples (`Covariance.lean`)**: `shiftModSignal`,
     `qLCST_translate_of_commute`, and `qLCST_translate` formalize spatial shift covariance;
     `qLCST_translate_left_only_ne_example` disproves left-only modulation for
     $M_1 = \bigl[\begin{smallmatrix} 0 & 1 \\ -1 & 0 \end{smallmatrix}\bigr]$
     (`Matrix.SpecialLinearGroup.fourierMatrix`),
     $M_2 = \bigl[\begin{smallmatrix} 1 & 1 \\ 0 & 1 \end{smallmatrix}\bigr]$
     (`Matrix.SpecialLinearGroup.transvection` with parameter $1$), real normalized Gaussian
     window $\psi(\mathbf{t}) = e^{-\pi\|\mathbf{t}\|^2}$, and Schwartz signal
     $f(\mathbf{t}) = e^{-\pi\|\mathbf{t}\|^2}\sin(t_1)\, i\, \overline{K_{M_2}^j(t_1, 0)}$; and
     `qLCST_translate_quat_window_ne_example` shows that even with two-sided `shiftModSignal`,
     eq. (3.13) fails for general normalized quaternion Schwartz windows
     $\psi(\mathbf{t}) = (1 + t_1 i)e^{-\pi\|\mathbf{t}\|^2}$ ($\int \psi = 1$, $0 < \Lambda_\psi < \infty$)
     and Schwartz signal $f(\mathbf{t}) = (t_1 + 1)\sin(t_1)e^{-\pi\|\mathbf{t}\|^2}K_{M_2}^j(t_1, 0)$.

9. **Property 6, eq. (3.15) (`main.tex`, Section 3.2, lines 353–379)**:
   Eq. (3.15) transposes the kernel arguments at the final step from $K_{M_r}^{\mu_r}(x_r, w_r - s_r B_r)$
   (line 374) to $K_{M_r}^{\mu_r}(w_r - s_r B_r, x_r)$ (line 378), which is valid only when
   $A_r = D_r$, and moves $e^{\mu_2 s_2 x_2}$ past $\overline{\Psi(\mathbf{u} - \mathbf{x}, \mathbf{w})}$
   without a commutation hypothesis.
   * **Formalization & counterexamples (`Covariance.lean`)**: `quatModulate`,
     `qLCST_modulate_of_commute`, `qLCST_modulate_indep_of_commute`, and `qLCST_modulate` establish
     eq. (3.15) with exact kernel arguments $K_{M_r}^{\mu_r}(x_r, w_r - s_r B_r)$ under commutation or
     for real-valued windows; `qLCST_modulate_swapped_kernel_ne_example` exhibits
     $M_1 = M_2 = \bigl[\begin{smallmatrix} 2 & 1 \\ 1 & 1 \end{smallmatrix}\bigr]$ ($A = 2 \neq 1 = D$),
     real normalized Gaussian window $\psi(\mathbf{t}) = e^{-\pi\|\mathbf{t}\|^2}$, and Schwartz signal
     $f(\mathbf{x}) = e^{-\pi\|\mathbf{x}\|^2}\overline{K_{M_1}^i(-1, x_0)}\,\overline{K_{M_2}^j(0, x_1)}$
     refuting the transposed kernel order; and `qLCST_modulate_quat_window_ne_example` disproves
     eq. (3.15) for noncommuting quaternion Schwartz windows
     $\psi(\mathbf{t}) = (1 + t_1 i)e^{-\pi\|\mathbf{t}\|^2}$ ($\int \psi = 1$, $0 < \Lambda_\psi < \infty$)
     and $f(\mathbf{x}) = x_1\sin(x_1)e^{-\pi\|\mathbf{x}\|^2}$ with
     $M_1 = M_2 = \bigl[\begin{smallmatrix} 0 & 1 \\ -1 & 0 \end{smallmatrix}\bigr]$
     (`Matrix.SpecialLinearGroup.fourierMatrix`).

10. **Theorem 3.1, eq. (3.17) (`main.tex`, Section 3.3, lines 394–415)**:
    Theorem 3.1 claims full $\mathbb{H}$-valued equality between
    $\int_{\mathbb{R}^2}\int_{\mathbb{R}^2} \mathbb{S}_{\Psi}[f](\mathbf{u}, \mathbf{w})\,\overline{\mathbb{S}_{\Psi}[g](\mathbf{u}, \mathbf{w})}\,d\mathbf{w}\,d\mathbf{u}$
    and $\langle \Lambda_\Psi f, g\rangle_{\mathbb{H}}$. Because $K_{M_1}^{\mu_1}$ acts on the
    left of $f$ and $\overline{K_{M_1}^{\mu_1}}$ acts on the right of $\overline{g}$, the
    two-sided QLCT preserves only the real part $\mathrm{Re}\langle \cdot, \cdot \rangle$
    when $f \neq g$.
    * **Formalization & counterexample**: `re_orthogonality_qLCST` and
      `re_integral_orthogonality_qLCST` prove the real-part orthogonality relation for all
      $f, g, \psi \in L^2(\mathbb{R}^2, \mathbb{H})$, `orthogonality_qLCST_self` and
      `plancherel_qLCST` prove the full diagonal/Plancherel identity ($f = g$, eq. (3.18)), and
      `orthogonality_qLCST_quat_ne_example` in `Orthogonality.lean` constructs normalized Gaussian
      witnesses ($\int \psi = 1$, $0 < \Lambda_\psi < \infty$,
      $M_1 = M_2 = \bigl[\begin{smallmatrix} 0 & 1 \\ -1 & 0 \end{smallmatrix}\bigr]$
      (`Matrix.SpecialLinearGroup.fourierMatrix`), $g = f j$) for which the full
      $\mathbb{H}$-valued integral differs from $\langle \Lambda_\psi f, g\rangle_{\mathbb{H}}$ in
      its $j$-component.

11. **Theorem 3.2, eq. (3.19) (`main.tex`, Section 3.3, lines 425–455)**:
    Eq. (3.19) places $\Psi(\mathbf{u} - \mathbf{x}, \mathbf{w})$ inside the $\mathbf{w}$-integral
    to the left of $K_{M_2}^{-\mu_2}(x_2, w_2)$. Because $\Psi(\mathbf{u} - \mathbf{x})$ may not
    commute with $K_{M_2}^{-\mu_2}(x_2, w_2)$, general quaternionic-window reconstruction holds
    when $\psi(\mathbf{u} - \mathbf{x})$ multiplies the inverse QLCT on the right, whereas the
    literal ordering in eq. (3.19) holds when $\psi(\mathbf{u} - \mathbf{x})$ commutes with
    $K_{M_2}^{-\mu_2}$ (in particular for all real-valued windows).
    * **Formalization & counterexample**: `reconstruct_qLCST_weak`, `reconstruct_qLCST_ae`,
      `reconstruct_qLCST_of_continuous`, and `reconstruct_qLCST_schwartz` establish reconstruction
      for general quaternion windows; `reconstruct_qLCST_of_commute` and
      `reconstruct_qLCST_real_window` establish the literal ordering of eq. (3.19) under commutation
      or real windows; and `reconstruct_qLCST_swapped_window_ne_example` in `Orthogonality.lean`
      exhibits a Schwartz Gaussian signal $f$ and Schwartz window $\psi(\mathbf{t}) = (1 + t_0 i) e^{-\pi \|\mathbf{t}\|^2}$
      ($\int \psi = 1$, $0 < \Lambda_\psi < \infty$, with both slicewise $\mathbf{w}$-integrability
      and outer $\mathbf{u}$-integrability) for which the literal factor placement in eq. (3.19)
      yields a nonzero $j$-component at $\mathbf{x} = 0$.

12. **Theorem 4.2, eqs. (4.2)–(4.11) (`main.tex`, Section 4, lines 496–532)**:
    Eqs. (4.2)–(4.11) introduce the symbol $n_s$ without defining it in the paper. The exact
    directional lower-bound factor from the underlying two-sided QLCT Heisenberg inequality is
    $|B_s|$ ($|M_1[0, 1]|$ for $s = 0$, $|M_2[0, 1]|$ for $s = 1$).
    * **Formalization & counterexample**: `heisenberg_qLCST_iterated`, `heisenberg_qLCST`, and
      `heisenberg_qLCST_schwartz` prove eq. (4.2) with constant $|B_s| \sqrt{\Lambda_\psi} / 2$,
      and `heisenberg_qLCST_no_matrix_independent_const` in `Uncertainty.lean` proves that for
      every matrix-independent constant $c > 0$ there exist $M_1, M_2 \in SL(2, \mathbb{R})$ and
      normalized Schwartz witnesses ($\int \psi = 1$, $0 < \Lambda_\psi < \infty$, $\int \|f\|^2 = 1$)
      violating eq. (4.2) with $c$ in place of $|B_s|$.

13. **Theorem 4.3, eq. (4.12), and Remark 4.1 (`main.tex`, Section 4, lines 542–584)**:
    Eq. (4.12) and Remark 4.1 state the logarithmic uncertainty lower bound with constant
    $\mathcal{D} = \Gamma'(1/2)/\Gamma(1/2) - \ln 2$, omitting the $2\pi$-and-matrix scaling
    contribution in the two-sided QLCT Beckner inequality. The sharp constant for arbitrary
    non-degenerate $M_1, M_2 \in SL(2, \mathbb{R})$ is
    $$\mathcal{D}_{M_1, M_2} = \frac{\Gamma'(1/2)}{\Gamma(1/2)} + \ln 2 + \ln\bigl(\min(|B_1|, |B_2|)\bigr),$$
    which implies the paper's constant $\Gamma'(1/2)/\Gamma(1/2) - \ln 2$ whenever
    $\min(|B_1|, |B_2|) \ge 1/4$ (including the Fourier/Stockwell case $|B_1| = |B_2| = 1$), but
    exceeds the true sum when $\min(|B_1|, |B_2|)$ is sufficiently small.
    * **Formalization & counterexample**: `logarithmic_uncertainty_qLCST` and
      `logarithmic_uncertainty_qLCST_normalized` establish Theorem 4.3 and Remark 4.1 with the
      sharp constant $\mathcal{D}_{M_1, M_2}$; `logarithmic_uncertainty_qLCST_paper_const` and
      `logarithmic_uncertainty_qLCST_normalized_paper_const` recover the literal paper constant
      when $1/4 \le \min(|M_1[0, 1]|, |M_2[0, 1]|)$; and
      `logarithmic_uncertainty_qLCST_lt_paper_const_example` in `Uncertainty.lean` constructs
      explicit $M_1, M_2 \in SL(2, \mathbb{R})$ and normalized Schwartz Gaussian witnesses
      ($\int \psi = 1$, $0 < \Lambda_\psi < \infty$, $\int \|f\|^2 = 1$) for which the left-hand
      side of eq. (4.12) is strictly smaller than $(\Gamma'(1/2)/\Gamma(1/2) - \ln 2)\,\Lambda_\psi\,\|f\|^2$.

14. **Kernel square-root normalization in eqs. (2.3), (2.8), and (3.3) (`main.tex`, Sections 2.1, 2.3, 3.1)**:
    Eqs. (2.3), (2.8), and (3.3) write $\sqrt{2\pi B_s}$ without absolute values. For unimodular
    $M_s \in SL(2, \mathbb{R})$ with $B_s = M_s[0, 1] < 0$ (such as
    $\bigl[\begin{smallmatrix} 0 & -1 \\ 1 & 0 \end{smallmatrix}\bigr]$), the standard LCT
    unitary normalization uses $|B_s|$ so that $\sqrt{2\pi |B_s|} > 0$ remains real and positive.
    * **Formalization**: `Quaternion.lctKernel` (and all 1D/2D Q-LCT and Q-LCST transforms in
      `PaperLib.Analysis.LinearCanonicalTransform.QuaternionTwoSided`, `LCT1D.lean`, and
      `Defs.lean`) explicitly binds `B_s ≠ 0` and normalizes by $1/\sqrt{2\pi |B_s|}$, which
      coincides with $1/\sqrt{2\pi B_s}$ for $B_s > 0$ and keeps Plancherel and inversion valid for
      all $B_s \neq 0$.

## Source & Attribution

- **Title**: *Uncertainty Principles for Quaternion Linear Canonical S Transform*
- **Author(s)**: Mohammad Younus Bhat, Aamir Hamid Dar
- **Copyright**: Copyright © 2021 Mohammad Younus Bhat, Aamir Hamid Dar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.02170 (`arXiv:2110.02170v1`); arXiv `math.FA` (2021-09-30)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, property, example, lemma, theorem, and remark from Sections 2–4 of
`arXiv:2110.02170v1` is formalized inside `namespace Papers.arxiv_2110_02170`, built upon the
reusable two-sided quaternionic Fourier and linear canonical transform foundation in
`PaperLib.Analysis.Fourier.QuaternionFourier` and
`PaperLib.Analysis.LinearCanonicalTransform.{QuaternionTwoSided,QuaternionUncertainty}`. All declarations depend
strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external
axioms or megatheorems.

Where a literal formula in `arXiv:2110.02170v1` fails due to variable clashes, kernel argument
transposition, quaternionic noncommutativity, or omitted matrix-parameter scaling terms
(eqs. (2.4)–(2.5), (2.7), and (3.5); Properties 1, 3, 5, and 6; Example 2; Theorems 3.1, 3.2, 4.2,
and 4.3; Remark 4.1), both the amended statement (together with specialized hypotheses under which
the literal claim holds) and a compiling counterexample on smooth/Schwartz domain objects are
proved; see `## Formalization Notes`.

## Module Map

| Module | Sections / Items | Key Contents |
|:--- |:--- |:--- |
| [`Papers.arxiv_2110_02170`](Papers/arxiv_2110_02170/) | Root export | Public re-export of all six formalization modules |
| [`LCT1D.lean`](Papers/arxiv_2110_02170/LCT1D.lean) | Secs. 2.1–2.2 | `lct1D`, `lct1DInv`, `lcst1D`, `lcst1DFreq`, Fourier specializations, 1D inversion, eqs. (2.4)–(2.5) variable-clash counterexample |
| [`Defs.lean`](Papers/arxiv_2110_02170/Defs.lean) | Secs. 2.3, 3.1, eq. (3.16) | `qLCST`, `L^∞` bound, joint continuity, inversion, `SL(2, ℝ)` specializations, `windowEnergy`, eqs. (2.7) and (3.5) counterexamples |
| [`Properties.lean`](Papers/arxiv_2110_02170/Properties.lean) | Sec. 3.2 (Properties 1–4, Examples 1–2) | Window reductions, `u`-marginal integral, `ℝ`-linearity, parity, conjugation and left-linearity counterexamples |
| [`Covariance.lean`](Papers/arxiv_2110_02170/Covariance.lean) | Sec. 3.2 (Properties 5–6) | Spatial shift (`shiftModSignal`), modulation (`quatModulate`), and four Schwartz covariance counterexamples |
| [`Orthogonality.lean`](Papers/arxiv_2110_02170/Orthogonality.lean) | Sec. 3.3 (Theorems 3.1–3.2, Remark 3.1) | Joint `L²` regularity, Plancherel identity, real-part & diagonal orthogonality, weak/pointwise/Schwartz/`ℝ`-window reconstruction, Gaussian counterexamples |
| [`Uncertainty.lean`](Papers/arxiv_2110_02170/Uncertainty.lean) | Sec. 4 (Lemma 4.1, Theorems 4.2–4.3, Remark 4.1) | Weighted `L²`/Schwartz moment identity, Heisenberg inequality (`n_s = \|B_s\|`), repaired Beckner logarithmic uncertainty, Schwartz counterexamples |
