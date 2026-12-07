# Calculating "Small" Solutions of Inhomogeneous Relative Thue Inequalities (`arXiv:2102.09942v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **István Gaál**, *"Calculating 'small' solutions of inhomogeneous relative
Thue inequalities"*, `arXiv:2102.09942v1` (2021).

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing István Gaál,
*"Calculating 'small' solutions of inhomogeneous relative Thue inequalities"*, `arXiv:2102.09942v1`
(`main.tex`), together with the corresponding counterexamples and
amended theorems proved in `namespace Papers.arxiv_2102_09942` under standard Lean axioms.

---

### 1. Exponent $k - n - 1$ vs. $k - n + 1$ in Lemma 1 (``, Section 3.1)

- **Compiled location**: Section 3.1, Lemma 1 (`main.tex`, lines 390–403, eq. `\ref{betaismall}` on
  line 399; see also eq. `\ref{betai2}` on line 415).
- **Statement in `arXiv:2102.09942v1`**: Assuming eq. `\ref{geneq}` ($|\prod_{j=1}^n \beta_j| \le
  c_0 Z^k$) and $Z \ge c_{4i}$, eq. `\ref{betaismall}` states $|\beta_i| \le c_{5i} \cdot
  Z^{k - n - 1}$ (and line 415 writes $|\beta_i| \le c_0^{1/n} Z^{1/n}$, which is amended to
  $c_0^{1/n} Z^{k/n}$ on line 421).
- **Mathematical note**: Since there are $n - 1$ indices $j \ne i$ satisfying $|\beta_j| \ge
  \frac{1}{2} c_{1ij} Z$ (eq. `\ref{betaj2}`, requiring $k < n$ so $\frac{n}{n - k} > 0$ in
  $c_{4i}$), dividing $|\prod_{j=1}^n \beta_j| \le c_0 Z^k$ by $\prod_{j \ne i} |\beta_j| \ge
  2^{-(n-1)} (\prod_{j \ne i} c_{1ij}) Z^{n-1}$ yields the exponent $k - (n - 1) = k - n + 1$ rather
  than $k - n - 1$.
- **Counterexample and formalization**:
  - `counterexample_lemma1_exponent` (`ElementaryEstimates.lean`): over $M = \mathbb{Q}$ ($n = 3$,
    $k = 0$, $\alpha = (1, -1, 2)$, $\lambda = (10^{-6}, 0, 0)$, $c_0 = 2$, $\varepsilon_0 = 1/2$,
    $X_0 = Y_0 = 1000$), all hypotheses of Lemma 1 hold ($Z = 1000 \ge c_{4,0}$), while
    $|\beta_0| = 10^{-6} > 4 \cdot 10^{-12} = c_{5,0} Z^{0 - 3 - 1}$.
  - `norm_linearFactor_le_constC5_mul_rpow` and `norm_linearFactor_le_of_houseMax_ge`
    (`ElementaryEstimates.lean`) prove $|\beta_i| \le c_{5i} Z^{k - n + 1}$.

---

### 2. House Size $Z$ vs. Embedding Modulus When $[M : \mathbb{Q}] \ge 2$ (Sections 3.1 & 5.1)

- **Compiled location**: Section 3, eq. `\ref{geneq}` (`main.tex`, line 327), Section 3.1, Lemma 1
  (`main.tex`, lines 390–435), and Section 5.1 (`main.tex`, lines 845, 849, 859–860, 889–891).
- **Statement in `arXiv:2102.09942v1`**: Inequality `\ref{geneq}` writes $|\prod_{j=1}^n (X -
  \alpha_j Y + \lambda_j)| \le c_0 Z^k$ for $X, Y \in \mathcal{O}_M$ without specifying the complex
  embedding $\sigma : M \hookrightarrow \mathbb{C}$, while $Z = \max(\overline{|X|},
  \overline{|Y|})$ is the maximum modulus across *all* complex embeddings of $M$. In the proof of
  Lemma 1 (lines 420 and 429), $|X|$ and $|Y|$ in the chosen embedding are lower-bounded by $Z$. In
  Section 5.1 over $M = \mathbb{Q}(\sqrt{2})$, lines 859–860 state that eq. `\ref{AAA}` holds for
  $A \ge 56$ at $\varepsilon_i = 0.5$, and lines 889–891 state that all solutions with $A \le 61$
  satisfy $|x_1|, |x_2|, |y_1|, |y_2| \le 4$.
- **Mathematical note**: When $M$ has at least two archimedean places (such as $M =
  \mathbb{Q}(\sqrt{2})$), $\max(|\sigma(X)|, |\sigma(Y)|) = Z$ holds at a *house-realizing*
  embedding $\sigma$ (`exists_embedding_embedMax_eq_houseMax`), hence unconditionally whenever eq.
  `\ref{geneq}` is imposed across all complex embeddings of $M$ (the house-norm formulation). At a
  single fixed real embedding $\sigma_+ : \sqrt{2} \mapsto \sqrt{2}$, fundamental-unit powers have
  tiny $\sigma_+$-modulus and arbitrarily large house $Z$, providing a counterexample to Lemma 1 and producing
  single-embedding solutions of Section 5.1 with $A > 61$ as well as solutions inside $[-61, 61]^4$
  with $A > 4$. In addition, for Voight's polynomial at $\varepsilon_0 = 0.5$, the close root pair
  $(\alpha_0, \alpha_1)$ gives $c_{8,0} = c_{4,0} > 56$.
- **Counterexample and formalization**:
  - `counterexample_lemma1_single_embedding_house` (`ElementaryEstimates.lean`): over $M =
    \mathbb{Q}(\sqrt{2})$ at $\sigma_+$, $X_0 = 99 - 70\sqrt{2}$ and $Y_0 = 0$ satisfy eq.
    `\ref{geneq}` and $Z \ge c_{4,0}$ while violating $|\beta_0| \le c_{5,0} Z^{k - n + 1}$ (and
    $Z^{k - n - 1}$).
  - `voightExample_single_embedding_large_solution`, `voightExample_single_embedding_box61_solution`,
    and `voightExample_constC8_gt_56` (`ExampleVoight.lean`): for Voight's degree-$9$ polynomial
    over $\mathbb{Q}(\sqrt{2})$, $(99, -70, 0, 0)$ satisfies the $\sigma_+$-inequality with $A = 99
    > 61$, $(17, -12, 0, 0)$ satisfies it inside $[-61, 61]^4$ with $4 < A = 17 \le 61$, and
    $c_{8,0} > 56$ at $\varepsilon_0 = 1/2$.
  - `norm_linearFactor_le_of_houseMax_ge` (`ElementaryEstimates.lean`) and
    `coordBound_le_of_forall_embedding_lllReductionChain` /
    `coordBound_le_of_house_norm_lllReductionChain` (`RelativeNorm.lean`) prove the amended bounds
    at house-realizing embeddings and under the all-embeddings formulation.

---

### 3. Threshold $c_{8i}$ and Exponent of $c_{9i}$ in Lemma 2 (``, Section 3.2)

- **Compiled location**: Section 3.2 (`main.tex`, line 482 and Lemma 2, lines 485–509, eqs.
  `\ref{A>}` and `\ref{bA}`).
- **Statement in `arXiv:2102.09942v1`**: Line 482 sets $c_{8i} = c_{4i} / c_7$ and $c_{9i} = c_{5i}
  c_7^{n + 1 - k}$, and Lemma 2 states that $A \ge c_{8i}$ implies $|\beta_i| \le c_{9i}
  A^{k - n - 1}$ via $A \le c_7 Z \implies Z \ge c_{4i}$ (line 569).
- **Mathematical note**: Since $A \le c_7 Z$ gives $Z \ge A / c_7$, ensuring $Z \ge c_{4i}$ from
  $A \ge c_{8i}$ requires $c_{8i} = c_7 c_{4i}$ rather than $c_{4i} / c_7$ whenever $c_7 > 1$.
  Substituting $Z \ge A / c_7$ into $|\beta_i| \le c_{5i} Z^{k - n + 1}$ (for $k \le n - 1$) yields
  $|\beta_i| \le c_{9i}^{\mathrm{corr}} A^{k - n + 1}$ with $c_{9i}^{\mathrm{corr}} = c_{5i}
  c_7^{n - 1 - k}$.
- **Counterexample and formalization**:
  - `counterexample_lemma2_constC8` (`ElementaryEstimates.lean`): over $M = \mathbb{Q}(i)$ ($n = 3$,
    $k = 0$) with integral basis $(1, 10 + i)$ ($c_7 = \sqrt{101}$), $X_0 = 5i$ ($x = (-50, 5)$) and
    $Y_0 = 0$ satisfy $A = 50 \ge c_{4,0} / c_7$ and `embedMax σ = houseMax`, while $|\beta_0| = 1$
    exceeds both $c_{9,0}^{\mathrm{paper}} A^{-4}$ and $c_{9,0}^{\mathrm{corr}} A^{-2}$.
  - `norm_linearFactor_le_constC9Corr` (`ElementaryEstimates.lean`) proves the amended Lemma 2 bound
    for $A \ge c_{8i}^{\mathrm{corr}} = c_7 c_{4i}$.

---

### 4. Bottom-Left Entry of $\mathcal{L}$ and Numerator Constant in Theorem 3 (``, Section 3.3)

- **Compiled location**: Section 3.3, matrix $\mathcal{L}$ (`main.tex`, line 615) and Theorem 3
  (`main.tex`, lines 625–680, eq. `\ref{rrr}` on line 642).
- **Statement in `arXiv:2102.09942v1`**:
  1. Line 615 prints $H$ in the bottom-left entry $(2m + 3, 1)$ of the approximation lattice matrix
     $\mathcal{L}$ (the imaginary-part row and first column corresponding to $\omega_1 = 1$).
  2. Theorem 3, eq. `\ref{rrr}` (line 642) states $A \le \left(\frac{2 c_{8i} H}{\sqrt{3}
     A_0}\right)^{1/(n - k - 1)}$, using $c_{8i}$ rather than $c_{9i}$ from eq. `\ref{redineq}`
     (line 589). (In the proof on line 669, the $(2m+1)$-st coordinate of $l$ contributes $1^2 = 1$
     rather than $c_\lambda^2$; under standard $(3/4)$-Lovász LLL reduction for $m \ge 1$, the
     sharper inequality $\frac{3}{2}\|b_1\|^2 \le 2^{2m}\|l\|^2$ yields $\frac{3}{4} A_0^2 \le H^2
     |\beta_i|^2$ for all $A_0 \ge 1$ without requiring $A \ge 2 c_\lambda$.)
- **Mathematical note**:
  1. Because $\omega_1 = 1$ is real ($\mathrm{Im}(\omega_1) = 0$), the $(2m + 3, 1)$ entry of
     $\mathcal{L}$ must be $H\,\mathrm{Im}(\omega_1) = 0$ so that the last component of $l$ equals
     $H\,\mathrm{Im}(\beta_i)$.
  2. Since $|\beta_i| \le c_{9i}^{\mathrm{corr}} A^{k - n + 1}$ (eq. `\ref{redineq}`), the numerator
     of eq. `\ref{rrr}` requires $c_{9i}^{\mathrm{corr}}$ rather than the threshold constant
     $c_{8i}$.
- **Counterexample and formalization**:
  - `counterexample_lattice_bottom_left_entry` (`Counterexamples.lean`): over $M = \mathbb{Q}$ ($m =
    1, n = 4, k = 0$), satisfies every hypothesis of Theorem 3 on `inhomThueLatticeMatrixPaper` while
    violating eq. `\ref{rrr}` under both $c_{8,0}$ and $c_{9,0}$.
  - `counterexample_thm3_constC8_vs_constC9` (`Counterexamples.lean`): over $M =
    \mathbb{Q}(i\sqrt{2})$ ($m = 2, n = 4, k = 0$), uses the repaired matrix
    `inhomThueLatticeMatrix` and satisfies every hypothesis of Theorem 3 while violating eq.
    `\ref{rrr}` when $c_{8,0}^{\mathrm{corr}}$ (or $c_{8,0}^{\mathrm{paper}}$) is used in place of
    $c_{9,0}^{\mathrm{corr}}$.
  - `coordBound_le_of_lll_first_norm_ge` (`LatticeReduction.lean`) proves Theorem 3 with
    `inhomThueLatticeMatrix` and $c_{9i}^{\mathrm{corr}}$, and `exists_intended_domain_thm3_witness`
    (`Counterexamples.lean`) exhibits a joint witness on $M = \mathbb{Q}(i\sqrt{2})$ ($m = 2, n =
    6$).

---

### 5. Imaginary-Part Shift for $d \equiv 1, 2 \pmod{4}$ in Theorem 4 (``, Section 4)

- **Compiled location**: Section 4, Theorem 4 (`main.tex`, lines 757–786, eq. `\ref{re12}` on line
  781).
- **Statement in `arXiv:2102.09942v1`**: For $M = \mathbb{Q}(i\sqrt{d})$ with $d > 1$ squarefree and
  $d \equiv 1, 2 \pmod{4}$, eq. `\ref{re12}` writes $|\prod_{j=1}^n (x_2 - \alpha_j y_2 +
  \frac{2}{\sqrt{d}}\lambda_{j1})| \le c_0 / \sqrt{d}^n$.
- **Mathematical note**: When $d \equiv 1, 2 \pmod{4}$, $X = x_1 + x_2 i\sqrt{d}$ and $Y = y_1 +
  y_2 i\sqrt{d}$ have imaginary part $\mathrm{Im}(X - \alpha_j Y + \lambda_j) = \sqrt{d}(x_2 -
  \alpha_j y_2) + \lambda_{j2} = \sqrt{d}(x_2 - \alpha_j y_2 + \frac{1}{\sqrt{d}}\lambda_{j2})$.
  Dividing $|\prod_{j=1}^n \mathrm{Im}(\beta_j)| \le c_0$ by $\sqrt{d}^n$ gives the shift
  $\frac{1}{\sqrt{d}}\lambda_{j2}$ (as used in Section 5.2, eq. `\ref{hom}`, where $\lambda_{j2} =
  0$) rather than $\frac{2}{\sqrt{d}}\lambda_{j1}$.
- **Counterexample and formalization**:
  - `counterexample_thm4_re12` (`ImaginaryQuadratic.lean`): over $M = \mathbb{Q}(i\sqrt{2})$ ($d =
    2 > 1$ squarefree, $n = 3$, $\alpha = (1, 2, 3)$, $\lambda_j = 1$, $c_0 = 1$, $X = Y = 0$), eq.
    `\ref{re}` holds while the printed eq. `\ref{re12}` fails ($8 / \sqrt{2}^3 > 1 / \sqrt{2}^3$).
  - `abs_prod_re_im_of_mod4_eq_one_or_two` and `exists_int_thue_of_mod4_eq_one_or_two`
    (`ImaginaryQuadratic.lean`) prove the amended inequality with shift
    $\frac{1}{\sqrt{d}}\lambda_{j2}$.

## Source & Attribution

- **Title**: *Calculating "small" solutions of inhomogeneous relative Thue inequalities*
- **Author(s)**: István Gaál
- **Copyright**: Copyright © 2021 István Gaál (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.09942 (`arXiv:2102.09942v1`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every theorem in `Papers/arxiv_2102_09942/` is proved in Lean 4 inside
`namespace Papers.arxiv_2102_09942` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture
hypotheses.

- **Sections 1–2 (Norm forms & relative resultants)**: Homogeneous relative norm-form identities
  $\mathrm{N}_{K/M}(X - \alpha Y) = F(X, Y)$, Sprindžuk's non-dominating shift condition
  $\overline{|\lambda|} \le (\max(|x|, |y|))^{1-\zeta}$, linear-factor resultant product formulas,
  and equivalence between quadratic resultant inequalities $|\mathrm{Res}_M(f, t^2 - Yt + X)| \le c$
  and inhomogeneous relative Thue norm inequalities $|\mathrm{N}_{K/M}(X - \alpha Y + \alpha^2)| \le
  c$.
- **Sections 3.1–3.2 (Elementary estimates & basis comparison, Lemmas 1–2)**: Integral-basis
  coordinates $X = \sum_j x_j \omega_j$, coordinate bound $A$, house size $Z =
  \max(\overline{|X|}, \overline{|Y|})$, embedding modulus size `embedMax`, constants
  $c_{1ij}, \dots, c_{5i}$, invertibility of the conjugate basis matrix $S$ via field discriminants,
  row-sum norms $c_6 = \|S\|_\infty$ and $c_7 = \|S^{-1}\|_\infty$, and the linear-factor bounds of
  Lemmas 1 and 2 (with amended exponents and threshold $c_{8i}^{\mathrm{corr}} = c_7 c_{4i}$; see
  `## Formalization Notes`).
- **Sections 3.3–3.4 (LLL bound reduction & multi-step iteration, Theorem 3)**: Unconditional
  existence of $(3/4)$-Lovász-reduced (and Hermite–Korkine–Zolotarev) bases for arbitrary
  $\mathbb{R}$-linearly independent families in real inner product spaces, complex and totally real
  approximation lattices $\mathcal{L}(H)$, Siegel and $(3/4)$-Lovász coordinate bound reduction
  (`coordBound_le_of_lll_first_norm_ge`), certified multi-step `LLLReductionChain` bound reduction,
  all-embeddings house-norm reduction, and the heuristic scaling criterion $n > 2m + k + 1$.
- **Section 4 (Imaginary quadratic reduction, Theorem 4)**: Integral bases and house
  characterization for $M = \mathbb{Q}(i\sqrt{d})$ ($d$ squarefree) across both congruence classes
  $d \equiv 3 \pmod{4}$ and $d \equiv 1, 2 \pmod{4}$, and reduction of totally real inhomogeneous
  relative Thue inequalities over $\mathcal{O}_{\mathbb{Q}(i\sqrt{d})}$ to pairs of absolute
  inhomogeneous Thue inequalities over $\mathbb{Z}$.
- **Sections 5.1–5.3 (Worked examples & computational aspects)**:
  - *Section 5.1*: Irreducibility of Voight's degree-$9$ polynomial over $\mathbb{Z}$, $\mathbb{Q}$,
    and $\mathbb{Q}(\sqrt{2})$, localization of its nine real roots, basis constants $c_6 = 1 +
    \sqrt{2}$ and $c_7 = 1$ for $\mathbb{Z}[\sqrt{2}]$, initial coordinate bound $A \le 10^{100}$,
    equivalence with $|\sigma(\mathrm{N}_{K/M}(X - \alpha Y + (\alpha^2 + 2\alpha)))| \le 10$,
    threshold analysis $c_{8,0} > 56$, and Pell-unit witnesses distinguishing single-embedding vs.
    all-embeddings formulations.
  - *Section 5.2*: Irreducibility of Diaz y Diaz's quintic over $\mathbb{Z}$, $\mathbb{Q}$, and
    $\mathbb{Q}(i\sqrt{2})$, localization of its five real roots, basis constants $c_6 = 1 +
    \sqrt{2}$ and $c_7 = 1$ for $\mathbb{Z}[i\sqrt{2}]$, resultant-to-norm equivalence, reduction to
    inhomogeneous and homogeneous integer quintic inequalities, universal polynomial resultant
    formula, and exact small-box enumerations ($27$ inhomogeneous pairs in $[-4, 4]^2$, $11$
    homogeneous pairs in $[-2, 2]^2$, and $39$ combined solutions).
  - *Maple numerical logs*: The multi-hundred-digit Maple floating-point LLL step tables in Sections
    5.1 and 5.2 (described in Section 5.3) are execution traces of the numerical reduction loop; the
    general multi-step verification interface is formalized via `LLLReductionStep` and
    `LLLReductionChain` in `RelativeNorm.lean` and instantiated on $M = \mathbb{Q}(i\sqrt{2})$ in
    `exists_intended_domain_thm3_witness` (`Counterexamples.lean`).

## Module Guide

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2102_09942.lean` | Top-level umbrella re-exporting all formalization modules |
| `Papers/arxiv_2102_09942/ElementaryEstimates.lean` | Sections 1, 2.2, 3.1 (Lemma 1), 3.2 (Lemma 2), and Lemma 1–2 counterexamples |
| `Papers/arxiv_2102_09942/ImaginaryQuadratic.lean` | Section 4 (Theorem 4) over $\mathbb{Q}(i\sqrt{d})$ and eq. `\ref{re12}` counterexample |
| `Papers/arxiv_2102_09942/LatticeReduction.lean` | Real-lattice LLL existence, approximation lattices $\mathcal{L}(H)$, and Section 3.3 (Theorem 3) |
| `Papers/arxiv_2102_09942/RelativeNorm.lean` | Relative norm factorizations, Section 3.4 `LLLReductionChain`s, and Section 5.1 norm equivalence |
| `Papers/arxiv_2102_09942/ExampleVoight.lean` | Section 5.1 degree-$9$ worked example over $\mathbb{Q}(\sqrt{2})$ |
| `Papers/arxiv_2102_09942/ExampleDiaz.lean` | Section 5.2 quintic resultant worked example over $\mathbb{Q}(i\sqrt{2})$ and 27/11/39 solution counts |
| `Papers/arxiv_2102_09942/Counterexamples.lean` | Section 3.3 counterexamples and joint intended-domain non-vacuity witness on $\mathbb{Q}(i\sqrt{2})$ |
