# Formalization of *An alternate circular summation formula of theta functions and its applications*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jun-Ming Zhu, *An alternate circular summation formula of theta functions
and its applications* (`arXiv:2106.14034v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record localized typographical and rescaling discrepancies observed in the compiled LaTeX
source `main.tex` of Jun-Ming Zhu, *An alternate circular summation
formula of theta functions and its applications*, `arXiv:2106.14034v1` (submitted 2021-06-26). In
each case, all standing assumptions of the paper ($q = e^{2\pi i\tau}$ with $\mathrm{Im}\,\tau > 0$,
positive integer parameters, and zero-sum conditions where stated) are respected, a formal
counterexample to the printed formula is proved in Lean, and the sharp corrected statement is
established unconditionally under standard Lean axioms.

---

### 1. Theorem 1.1 (`main.tex` lines 179–189, Equations (12)–(13))

- **Compiled source location (`arXiv:2106.14034v1`)**: Section 1, Theorem 1.1
  (Equations (12)–(13), `main.tex` lines 179–189).
- **Note**: Line 62 fixes the standing nome convention $q = e^{2\pi i\tau}$ ($\mathrm{Im}\,\tau > 0$),
  under which $\theta_3(z \mid \tau) = \sum_{n \in \mathbb{Z}} q^{n^2/2} e^{2niz}$. In Ramanujan's
  Lost Notebook (and Chan–Liu–Ng [4]), the nome is $q_{\mathrm{Ram}} = e^{\pi i\tau} = q^{1/2}$. In
  transcribing Ramanujan's circular summation into $\theta_3(z \mid \tau)$, Equations (12)–(13)
  print $q^{k^2}$ and $F_n(\tau) = 1 + 2n q^{n-1} + \cdots$ rather
  than $q^{k^2/2} = e^{\pi i k^2 \tau}$ and $F_n(\tau) = 1 + 2n q^{(n-1)/2} + \cdots$. With
  $q^{k^2} = e^{2\pi i k^2 \tau}$, the ratio of the left-hand side of (12) to $\theta_3(z \mid \tau)$
  fails to be quasi-periodic in $z$ and is not independent of $z$.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2106_14034.not_theta3_ramanujan_circular_sum_literal`
    (`Papers/arxiv-2106.14034/RamanujanSummation.lean`): at $n = 2$ and $\tau = i$ ($\mathrm{Im}\,i = 1 > 0$),
    no $z$-independent $F \in \mathbb{C}$ satisfies
    $\sum_{k=0}^{1} q^{k^2} e^{2kiz} \theta_3^2(z + k\pi i \mid 2i) = \theta_3(z \mid i)\,F$ for
    all $z \in \mathbb{C}$.
  - `Papers.arxiv_2106_14034.not_tendsto_ramanujanCircularF_sub_one_div_literal`
    (`Papers/arxiv-2106.14034/RamanujanSummation.lean`): at $n = 3$, the quotient
    $(F_3(\tau) - 1) / q^{3 - 1}$ does not converge to $2 \cdot 3 = 6$ as
    $\mathrm{Im}\,\tau \to +\infty$ (it diverges to $+\infty$ along $\tau = iy$).
- **Amended statements in Lean**:
  - `Papers.arxiv_2106_14034.theta3_ramanujan_circular_sum`: proves for all $n \ge 1$ and
    $\mathrm{Im}\,\tau > 0$ that
    $$\sum_{k=0}^{n-1} q^{k^2/2} e^{2kiz} \theta_3^n(z + k\pi\tau \mid n\tau) = \theta_3(z \mid \tau)\,F_n(\tau),$$
    where $F_n(\tau)$ (`ramanujanCircularF n τ`) is the theta series of the dual root lattice
    $A_{n-1}^*$.
  - `Papers.arxiv_2106_14034.tendsto_ramanujanCircularF_sub_one_div`: proves for all $n \ge 3$
    that $(F_n(\tau) - 1) / q^{(n-1)/2} \to 2n$ as $\mathrm{Im}\,\tau \to +\infty$.

---

### 2. Theorem 1.3 (`main.tex` lines 210–216)

- **Compiled source location (`arXiv:2106.14034v1`)**: Section 1, Theorem 1.3
  (`main.tex` lines 210–216).
- **Note**: Theorem 1.3 prints $\sum_{k=0}^{n-1} \theta_3(z + k\pi \mid \tau) = n\,\theta_3(nz \mid n^2\tau)$,
  omitting the denominator $n$ in the shift $\frac{k\pi}{n}$ of Boon, Glasser, Zak, and Zucker [3,
  Eq. (7)]. Because $\theta_3(z + \pi \mid \tau) = \theta_3(z \mid \tau)$, the printed left-hand
  side equals $n\,\theta_3(z \mid \tau)$, which differs from $n\,\theta_3(nz \mid n^2\tau)$ for
  $n \ge 2$.
- **Counterexample in Lean**:
  - `Papers.arxiv_2106_14034.not_theta3_circular_sum_boon_literal`
    (`Papers/arxiv-2106.14034/RamanujanSummation.lean`): at $n = 2$, $z = 0$, and $\tau = i$
    ($\mathrm{Im}\,i = 1 > 0$), $\sum_{k=0}^{1} \theta_3(0 + k\pi \mid i) \ne 2\,\theta_3(0 \mid 4i)$.
- **Amended statement in Lean**:
  - `Papers.arxiv_2106_14034.theta3_circular_sum_boon`: proves for all $n \ge 1$,
    $\mathrm{Im}\,\tau > 0$, and $z \in \mathbb{C}$ that
    $$\sum_{k=0}^{n-1} \theta_3\!\left(z + \frac{k\pi}{n} \;\middle|\; \tau\right) = n\,\theta_3(nz \mid n^2\tau).$$

---

### 3. Theorem 1.4 (`main.tex` lines 220–229)

- **Compiled source location (`arXiv:2106.14034v1`)**: Section 1, Theorem 1.4
  (`main.tex` lines 220–229).
- **Note**: For positive integers $m, n, a, b$ with $a + b = n$, Theorem 1.4 prints
  $\theta_3^a(z + \frac{y}{a} + \frac{k\pi}{mn} \mid \tau)\,\theta_3^b(z - \frac{y}{a} + \frac{k\pi}{mn} \mid \tau)$
  with $\frac{y}{a}$ in the second factor rather than $\frac{y}{b}$ (cf. Zeng [17]). When $a \ne b$
  and $y \ne 0$, the sum of the $n$ shifts is $a \cdot \frac{y}{a} + b \cdot (-\frac{y}{a}) = (1 - \frac{b}{a})y \ne 0$,
  so translation $z \mapsto z + \pi\tau$ introduces an extra multiplier $e^{2i(b/a - 1)y}$ not shared
  by $\theta_3(mnz \mid m^2 n\tau)$.
- **Counterexample in Lean**:
  - `Papers.arxiv_2106_14034.not_theta3_circular_sum_zeng_literal`
    (`Papers/arxiv-2106.14034/RamanujanSummation.lean`): at $m = 1, n = 3, a = 1, b = 2$
    ($a + b = 3 = n$), $y = \pi/4$, and $\tau = i$ ($\mathrm{Im}\,i = 1 > 0$), no $z$-independent
    $G \in \mathbb{C}$ satisfies the printed identity for all $z \in \mathbb{C}$.
- **Amended statement in Lean**:
  - `Papers.arxiv_2106_14034.theta3_circular_sum_zeng`: proves Zeng's identity with
    $\theta_3^b(z - \frac{y}{b} + \frac{k\pi}{mn} \mid \tau)$ for all positive integers $m, n, a, b$
    with $a + b = n$, $\mathrm{Im}\,\tau > 0$, and $y, z \in \mathbb{C}$.

---

### 4. Corollary 3.3(d) (`main.tex` line 558)

- **Compiled source location (`arXiv:2106.14034v1`)**: Section 3, Corollary 3.3(d)
  (`main.tex` line 558).
- **Note**: Part (d) prints $\varphi^2(q) - \varphi^2(-q) = 8q\,\psi^2(q^2)$ instead of
  Ramanujan's identity $\varphi^2(q) - \varphi^2(-q) = 8q\,\psi^2(q^4)$ (cf. Berndt [2, Entry 25(iv),
  p. 40]). Multiplying parts (b) $\varphi(q) - \varphi(-q) = 4q\,\psi(q^8)$ and (c)
  $\varphi(q) + \varphi(-q) = 2\,\varphi(q^4)$ and applying part (a) $\varphi(Q)\psi(Q^2) = \psi^2(Q)$
  at $Q = q^4$ yields $8q\,\varphi(q^4)\psi(q^8) = 8q\,\psi^2(q^4)$.
- **Counterexample in Lean**:
  - `Papers.arxiv_2106_14034.not_ramanujanPhi_sq_sub_neg_sq_literal`
    (`Papers/arxiv-2106.14034/ModularIdentities.lean`): at $\tau = i$ ($q = e^{-2\pi}$,
    $\mathrm{Im}\,i = 1 > 0$, $\lVert q \rVert < 1$),
    $\varphi^2(q) - \varphi^2(-q) \ne 8q\,\psi^2(q^2)$.
- **Amended statements in Lean**:
  - `Papers.arxiv_2106_14034.ramanujanPhi_sq_sub_neg_sq` and
    `Papers.arxiv_2106_14034.ramanujanPhi_sq_sub_neg_sq_nome`: prove
    $\varphi^2(q) - \varphi^2(-q) = 8q\,\psi^2(q^4)$ for all $\lVert q \rVert < 1$ and for
    $q = e^{2\pi i\tau}$ ($\mathrm{Im}\,\tau > 0$).

---

### 5. Corollary 1.11 (`main.tex` lines 330–339, Equation (20), and Section 4 lines 872–876)

- **Compiled source location (`arXiv:2106.14034v1`)**: Section 1, Corollary 1.11
  (Equation (20), `main.tex` lines 330–339) and Section 4, Proof of Corollary 1.11 (`main.tex`
  lines 872–876).
- **Note**: Evaluating $H_{m, 2n}$ at $y_j = \frac{(2j-1)\pi\tau}{4n}$, $y_{n+j} = -\frac{(2j-1)\pi\tau}{4n}$
  gives
  $$(q; q)_\infty^{2n} = q^{-\frac{m^2 n}{4}}\,(q^{\frac{1}{2n}}; q^{\frac{1}{2n}})_\infty
    \sum_{s_1 + \cdots + s_{2n} = mn} q^{\frac{1}{2}\sum_{i=1}^{2n} s_i^2 + \frac{1}{4n}\sum_{l=1}^n (s_l - s_{n+l})(2l - 1)}.$$
  Under the final rescaling $\tau \mapsto 2n\tau$ ($q \mapsto q^{2n}$), the prefactor
  $q^{-m^2 n / 4}$ becomes $(q^{2n})^{-m^2 n / 4} = q^{-m^2 n^2 / 2}$ ($q^{-n^2/2}$ at $m = 1$) and
  the linear phase exponent $\frac{1}{4n}\sum_{l=1}^n (s_l - s_{n+l})(2l - 1)$ becomes
  $\frac{2n}{4n}\sum_{l=1}^n (s_l - s_{n+l})(2l - 1) = \frac{1}{2}\sum_{l=1}^n (s_l - s_{n+l})(2l - 1)$,
  whereas Equation (20) and lines 872–876 print $q^{-n/2}$ ($q^{-m^2 n / 2}$) and
  $+\frac{1}{4}\sum_{l=1}^n (s_l - s_{n+l})(2l - 1)$.
- **Counterexample in Lean**:
  - `Papers.arxiv_2106_14034.not_qPochhammerInf_nome_pow_two_mul_second_literal`
    (`Papers/arxiv-2106.14034/PochhammerPowers.lean`): at $n = 1$ and $\tau = i$
    ($\mathrm{Im}\,i = 1 > 0$), Equation (20) with the printed $+\frac{1}{4}$ exponent does not hold.
- **Amended statements in Lean**:
  - `Papers.arxiv_2106_14034.qPochhammerInf_nome_pow_two_mul_second_general`,
    `Papers.arxiv_2106_14034.qPochhammerInf_nome_pow_two_mul_second`, and
    `Papers.arxiv_2106_14034.qPochhammerInf_pow_two_mul_second`: prove the general-$m$ identity,
    the $m = 1$ identity on $\mathrm{Im}\,\tau > 0$, and the unit-disk $q$-series identity
    $$(q^{2n}; q^{2n})_\infty^{2n} = q^{-\frac{n^2}{2}}\,(q; q)_\infty
      \sum_{\substack{s_1, \dots, s_{2n} \in \mathbb{Z} \\ s_1 + \cdots + s_{2n} = n}}
      q^{n(s_1^2 + \cdots + s_{2n}^2) + \frac{1}{2}\sum_{l=1}^n (s_l - s_{n+l})(2l - 1)}$$
    for all $n \ge 1$ and $0 < \lVert q \rVert < 1$.

## Source & Attribution

- **Title**: *An alternate circular summation formula of theta functions and its applications*
- **Author(s)**: Jun-Ming Zhu
- **Copyright**: Copyright © 2021 Jun-Ming Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.14034 (`arXiv:2106.14034` / `arXiv:2106.14034v1`); Applicable Analysis and Discrete Mathematics 2012
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled definition, theorem, proposition, corollary, and intermediate product or
quasi-periodicity identity in `arXiv:2106.14034v1` (Sections 1–4) is formalized in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or
unformalized sections. All paper-specific declarations are placed in
`namespace Papers.arxiv_2106_14034` and built directly on Mathlib's two-variable Jacobi theta
function `jacobiTheta₂` and `TauCeti.qPochhammerInf`.

Where the compiled preprint contains localized typographical or nome-rescaling discrepancies (see
`## Formalization Notes`), both formal counterexamples to the printed expressions on
$\mathrm{Im}\,\tau > 0$ and unconditional proofs of the sharp corrected statements are included.

## Section-to-Module Mapping

| Paper section | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Section 1 (Preliminaries, lines 61–175) | `Papers/arxiv-2106.14034/ThetaFunctions.lean` | Holomorphic nome $q = e^{2\pi i\tau}$ (`nome`, `nomePow`), bilateral series definitions of $\theta_1, \theta_2, \theta_3, \theta_4$ (`theta1`–`theta4`), bridges to `jacobiTheta₂`, Ramanujan's bilateral theta function $f(a,b)$ and Jacobi triple product (`ramanujanF_eq_qPochhammerInf`), infinite product representations of $\theta_1$–$\theta_4$, all 16 half-period and period shift laws, and product/theta-value formulas for $\varphi(\pm q)$ and $\psi(\pm q)$ (`ramanujanPhi`, `ramanujanPsi`). |
| Section 1 (Classical circular summations, lines 176–255) | `Papers/arxiv-2106.14034/RamanujanSummation.lean` | Chan–Liu circular summation (`theta3_circular_sum_chan_liu_explicit`, `theta3_circular_sum_chan_liu`), Chan–Liu–Ng power summation (`theta3_pow_circular_sum`), repaired Boon et al. additive decomposition (`theta3_circular_sum_boon`), repaired Zeng formula (`theta3_circular_sum_zeng`), Ramanujan's circular summation and $A_{n-1}^*$ lattice asymptotic (`theta3_ramanujan_circular_sum`, `tendsto_ramanujanCircularF_sub_one_div`), and counterexamples to the printed exponents/shifts. |
| Section 1 (Main theorem & Theorem 1.6) & Section 2 (lines 259–289, 343–483) | `Papers/arxiv-2106.14034/CircularSummation.lean` | Hyperplane theta coefficient $H_{m,n}(y_1, \dots, y_n \mid \tau)$ (`altCircularCoeff`, `altCircularCoeffZero`), the general alternate circular summation formula (`theta3_alt_circular_sum`), Section 2 rescaled quasi-periodicity (`rescaledAltSum_add_pi`, `rescaledAltSum_add_pi_mul_tau`, `rescaledAltSum_eq`), parity specializations (`theta3_alt_circular_sum_two_mul_left`, `theta3_alt_circular_sum_two_mul_right`), single-factor specialization (`theta3_alt_circular_sum_single`), and non-degenerate witness (`theta3_alt_circular_sum_witness`). |
| Section 3 (Special cases & modular identities, lines 293–314, 477–672) | `Papers/arxiv-2106.14034/ModularIdentities.lean` | Even-power summations for $\theta_3^{2n}$ (`theta3_pow_two_mul_alt_circular_sum`) and $\theta_1^{2n}$ (`theta1_pow_two_mul_circular_sum`), parity evaluation of $H_{m,2}(y, -y \mid \tau)$ (`altCircularCoeff_pair`), paired $\theta_3$ alternating summation (`theta3_pair_alt_circular_sum`), order-2 and order-4 $\theta_3/\theta_4$ product identities (`theta3_mul_sub_theta4_mul`, `theta3_theta4_order_four`), and Ramanujan $\varphi/\psi$ modular identities (parts (a)–(f), with part (d) repaired and disproved in printed form). |
| Section 4 (Formulas for $(q;q)_\infty^{2n}$, lines 316–340, 737–880) | `Papers/arxiv-2106.14034/PochhammerPowers.lean` | Shifted $\theta_3$ product factorizations (`prod_theta3_add_sub_odd_pi`, `prod_theta3_add_sub_odd_pi_mul_tau`), closed-form evaluations of $H_{2m,2n}$ and $H_{m,2n}$, the first $(q;q)_\infty^{2n}$ expansion (`qPochhammerInf_nome_pow_two_mul_first`, `qPochhammerInf_pow_two_mul_first`), the repaired second $(q^{2n};q^{2n})_\infty^{2n}$ expansion (`qPochhammerInf_nome_pow_two_mul_second`, `qPochhammerInf_pow_two_mul_second`), general-$m$ forms, and the counterexample to the printed rescaling. |
