# On the Sector Counting Lemma (`arXiv:2109.02135v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhituo Wang, *"On the sector counting lemma"* (`arXiv:2109.02135v3`,
*Letters in Mathematical Physics* 111, 128, 2021), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

This document records statement discrepancies identified while formalizing Zhituo Wang, *"On the
sector counting lemma"* (`LMPrevised1.tex`, `arXiv:2109.02135v3`,
*Letters in Mathematical Physics* 111, 128, 2021). Every counterexample and disproof theorem cited
below compiles under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`namespace Papers.arxiv_2109_02135` and is paired with a public standing-hypothesis non-vacuity
theorem.

---

### 1. Amended Statements

### 1.1 Lemma 4.1 (`LMPrevised1.tex:425`, lines 425–435)

- **Compiled statement**: For a $d$-dimensional Riemannian manifold $(\mathcal{M}, \mathbf{d})$, a
  differentiable map $\Phi : \mathcal{M} \to \mathbb{R}^d$, an $\varepsilon$-weakly separated
  subset $\Gamma \subset \mathcal{M}$ ($0 < \varepsilon < \varepsilon_0$), and a measurable subset
  $A \subset \mathbb{R}^d$, `LMPrevised1.tex` (lines 425–435, citing Feldman–Knörrer–Trubowitz,
  *Rev. Math. Phys.* 15, 2003, Lemma XX.4) prints three literal misprints:
  1. Line 428 defines $V_{\mathcal{M}, \varepsilon} = \inf_{x \in \mathcal{M},\, 0 < r \le
     \varepsilon} \mu(B_{r/2}(x)) / r^2$ with exponent $r^2$ instead of $r^d$ for a $d$-dimensional
     manifold.
  2. Line 433 writes $\varepsilon^n$ (with unbound $n$) instead of $\varepsilon^d$ in the denominator
     of $\frac{1}{\varepsilon^n V_{\mathcal{M}, \varepsilon_0}} \mu(\Phi^{-1}(A'(\varepsilon)))$.
  3. Line 430 refers to an "$\varepsilon$-neighborhood $A'(\varepsilon)$" without defining it in
     the compiled text (the directional-derivative-scaled box neighborhood definition from
     Feldman–Knörrer–Trubowitz Lemma XX.4 is commented out in lines 413–424 of `LMPrevised1.tex`),
     whereas downstream Lemma 4.3 (line 502) relies on the anisotropic box bound $m(A'(\varepsilon))
     \le (L_1 + \varepsilon \omega_2)(L_2 + \varepsilon)$.
- **Counterexamples to literal printings**:
  - `Papers.arxiv_2109_02135.not_unscaled_packing_preimage_bound`: in dimension $d = 2$ on
    $\mathcal{M} = \mathbb{R}^2$ with smooth dilation $\Phi(x) = 100 x$, $A = \{0\}$, $\Gamma =
    \{0\}$, $\varepsilon_0 = 2$, and $\varepsilon = 1$, replacing the directional-derivative-scaled
    box neighborhood by the unscaled Euclidean $\varepsilon$-ball neighborhood $\{y \mid \exists a
    \in A,\, \mathrm{dist}(y, a) < \varepsilon\}$ yields $\#(\Phi^{-1}(A) \cap \Gamma) = 1 > 1 /
    2500$.
  - `Papers.arxiv_2109_02135.not_wrong_exponent_packing_preimage_bound`: in dimension $d = 1$ on
    $\mathcal{M} = \mathbb{R}^1$ with $\Phi = \mathrm{id}$, canonical orthonormal basis $b$, unit
    scale $C \equiv 1$, $A = \{0\}$, $\Gamma = \{0\}$, $\varepsilon_0 = 1 / 10$, and $\varepsilon =
    1 / 20$, using the literal $r^2$-exponent ratio `manifoldBallVolInfSq` forces the right-hand
    side to be at most $1 / 5$ while $\#(\Phi^{-1}(A) \cap \Gamma) = 1$.
- **Amended statements proved**:
  - `Papers.arxiv_2109_02135.encard_preimage_inter_weaklySeparated_le` and
    `Papers.arxiv_2109_02135.ncard_preimage_inter_weaklySeparated_le` establish the sharp
    general-$d$ Feldman–Knörrer–Trubowitz Lemma XX.4 bound using the dimension-matched ratio
    `manifoldBallVolInf μ M d ε₀` ($r^d$), $\varepsilon^d$ in the denominator, and the
    coordinate-scaled box neighborhood `scaledBoxNeighborhood b C ε A`.

### 1.2 Shells and Sectorizations (`LMPrevised1.tex:321`, lines 321–334)

- In `LMPrevised1.tex` (lines 321–334), the strict momentum shell
  $S^j = \{k \in \mathbb{R}^2 \mid M^{-j} \le |\Omega(k) - \mu| \le M^{-j+1}\}$ is disjoint from
  the zero locus $\Omega(k) - \mu = 0$ (`Papers.arxiv_2109_02135.disjoint_momentumShell_zeroSet`),
  whereas the sectorization definition (lines 329–334) requires sectors to cover $\mathcal{F}$ and
  satisfy $l / 16 \le |s \cap s' \cap \mathcal{F}| \le l / 8$. `FermiCurveDefs.lean` formalizes both
  the strict `momentumShell` / `FermiCurve.shellSector` and the closed `collarShell` /
  `FermiCurve.collarSector` (containing $\mathcal{F}$) alongside `FermiCurve.IsSectorization`.

---

### 2. Counterexamples to Compiled Statements

### 2.1 Lemma 3.1 (`LMPrevised1.tex:372`, lines 372–382)

- **Compiled statement**: Let $\mathcal{F} \subset \mathbb{R}^2$ be a strictly convex $C^2$ Fermi
  curve that is $C^2$ quasi-asymmetric or quasi-symmetric, and let $\Phi(k_1, k_2) = k_1 + k_2$ on
  $\mathcal{F} \times \mathcal{F}$. Then there exist a full-measure subset $X_1 \subset \mathcal{F}
  \times \mathcal{F}$ and a finite constant $C$ such that for every Borel subset $E \subset X_1$,
  the fiber multiplicity $N(\Phi, E, y) = \#(E \cap \Phi^{-1}(y))$ satisfies $N(\Phi, E, y) \le C$
  for Lebesgue-a.e. $y \in \mathbb{R}^2$.
- **Mechanism**: Unlike Feldman–Knörrer–Trubowitz Lemma XX.7 (*Rev. Math. Phys.* 15, 2003), which
  assumes $C^{2+r}$ ($r \ge 3$) **strong asymmetry** at every point of the curve (so that
  Taylor-expanding the antipodal local graphs rules out arbitrarily high-order tangency), $C^2$ or
  even $C^\infty$ strict convexity together with $D_3$ quasi-symmetry or $C^2$ quasi-asymmetry
  permits a sequence of disjoint angular wave packets on $(1/20, 3/20)$ with support perturbation
  $\eta_n(\theta) = A_n \cos(\omega_n (\theta - a_n))$ satisfying $A_n \omega_n^2 \le 2^{-(n+10)}$
  (preserving strict convexity $h + h'' \ge 1/2 > 0$) while the opposite arc near $\pi$ stays
  circular. For every $q \in B(0, A_n / 4)$, $q - \gamma(\psi_1)$ crosses the unit circle at least
  $2(n + 1)$ times across packet $n$, forcing $N(\Phi, E, q) \ge 2(n + 1)$ on a positive-measure
  ball for every $n$.
- **Disproof and non-vacuity theorems**:
  - `Papers.arxiv_2109_02135.not_main1_quasiSymmetric`,
    `Papers.arxiv_2109_02135.not_main1_quasiAsymmetric`, and
    `Papers.arxiv_2109_02135.not_main1`.
  - Standing-hypothesis non-vacuity:
    `Papers.arxiv_2109_02135.oscillatorySymmetric_standing_hypotheses` and
    `Papers.arxiv_2109_02135.oscillatoryAsymmetric_standing_hypotheses`.
  - Downstream results not formalized: Remark 3.2's narrative concave analogue
    (`LMPrevised1.tex:390`), while Lemma 4.2, Lemma 4.3, and Theorem 4.1 are independently
    negated below.

### 2.2 Lemma 4.2 (`LMPrevised1.tex:439`, lines 439–487)

- **Compiled statement**: For a $C^2$ strictly convex Fermi curve $\mathcal{F}$, $0 < \omega_1 <
  \omega_2 / 2$, $p \in \mathcal{F}$, and measurable $A \subset \mathbb{R}^2$, there exists a
  curve-dependent constant $K > 0$ such that $\mu(\Phi^{-1}(A) \cap \tilde{\mathcal{M}}) \le
  \frac{K}{\omega_1} m(A)$.
- **Mechanism**: In the proof (`LMPrevised1.tex`, lines 453–487), the 2D Jacobian formula
  $J(k_1, k_2) = |\sin \theta(k_1, k_2)|$ and uniform lower bound $J \ge c \omega_1$ on
  $\tilde{\mathcal{M}}$ are valid (and formalized in
  `Papers.arxiv_2109_02135.normDet_fderiv_paramSumMap` and
  `Papers.arxiv_2109_02135.exists_jacobian_lower_bound_separatedProdSet`), which yields
  $\int_{\Phi^{-1}(A) \cap \tilde{\mathcal{M}}} J \, d\mu = \int_A N(\Phi, \tilde{\mathcal{M}}, q)
  \, dq$. However, lines 481–485 upper-bound $N(\Phi, \tilde{\mathcal{M}}, q)$ by a uniform
  constant via Lemma 3.1 (or via at most two local monotone branches). On
  `oscillatorySymmetricCurve` and `oscillatoryAsymmetricCurve` with $\omega_1 = A_n \omega_n / 2$
  and $A = B(0, A_n / 4)$, every $q \in A$ has at least $2(n + 1)$ preimages in
  $\tilde{\mathcal{M}}$ at which $J \le 4 \omega_1$, so the area formula gives
  $4 \omega_1 \, \mu(\Phi^{-1}(A) \cap \tilde{\mathcal{M}}) \ge 2(n + 1) \, m(A)$, exceeding
  $(K / \omega_1) m(A)$ once $2(n + 1) > 4 K$.
- **Disproof and non-vacuity theorems**:
  - `Papers.arxiv_2109_02135.not_sec2b_quasiSymmetric`,
    `Papers.arxiv_2109_02135.not_sec2b_quasiAsymmetric`, and
    `Papers.arxiv_2109_02135.not_sec2b`.
  - Standing-hypothesis non-vacuity:
    `Papers.arxiv_2109_02135.oscillatorySymmetric_standing_hypotheses` and
    `Papers.arxiv_2109_02135.oscillatoryAsymmetric_standing_hypotheses`.
  - Downstream results not formalized: none (its downstream consequences Lemma 4.3, Proposition 4.1,
    and Theorem 4.1 are also directly negated below).

### 2.3 Lemma 4.3 (`LMPrevised1.tex:490`, lines 490–503)

- **Compiled statement**: For $0 < \varepsilon < \omega_1 / 4$, an $\varepsilon$-separated subset
  $\Gamma \subset \mathcal{F}$, and a rectangle $A \subset \mathbb{R}^2$ of side lengths $L_1, L_2$,
  $\#(\Phi^{-1}(A) \cap (\mathcal{F} \times \mathcal{F}) \cap (\Gamma \times \Gamma)) \le
  \frac{K}{\omega_1 \varepsilon^2} (L_1 + \varepsilon \omega_2)(L_2 + \varepsilon)$ (and similarly
  when $\mathcal{F} \times \mathcal{F}$ is replaced by $\tilde{\mathcal{M}}$ as in line 499).
- **Mechanism**: First, the unseparated statement on $\mathcal{F} \times \mathcal{F}$ omits
  $\tilde{\mathcal{M}}$, so $p$ does not appear and antipodal pairs on a centrally symmetric curve
  already accumulate $O(1/\varepsilon)$ points over $A = \{0\}$. Second, even after intersecting
  with $\tilde{\mathcal{M}} = \text{separatedProdSet}(\mathcal{F}, \omega_1, \omega_2, p)$ and
  imposing $C^\infty$ $D_3$ quasi-symmetry (`IsQuasiSymmetric 2`), placing $\varepsilon$-separated
  grid points across all $2(n + 1)$ cosine-zero bands of wave packet $n$ on
  `oscillatorySymmetricCurve` and pairing them with an $\varepsilon$-grid on the opposite circular
  arc yields $\ge \frac{(n + 1) r}{2048 \, \mathrm{freq}_n \, \varepsilon^2}$ pairs in
  $\Phi^{-1}(A) \cap \tilde{\mathcal{M}} \cap (\Gamma \times \Gamma)$ over a square $A$ of side
  $2 r = A_n / 4$ with $\omega_1 = A_n \mathrm{freq}_n / 4$, whereas the claimed upper bound is at
  most $\frac{8 K r}{\mathrm{freq}_n \, \varepsilon^2}$.
- **Disproof and non-vacuity theorems**:
  - `Papers.arxiv_2109_02135.not_main3_separatedProdSet` and
    `Papers.arxiv_2109_02135.not_main3`.
  - Standing-hypothesis non-vacuity:
    `Papers.arxiv_2109_02135.oscillatorySymmetric_standing_hypotheses`.
  - Downstream results not formalized: none (Proposition 4.1 and Theorem 4.1 are directly negated
    below).

### 2.4 Proposition 4.1 (`LMPrevised1.tex:524`, lines 524–533)

- **Compiled statement**: Let $\mathcal{F}$ be a $C^2$ strictly convex planar Fermi curve, $n \ge
  2$, $0 < \Lambda \le l$, $l^2 \le \Lambda$, $l \le \delta$, arcs $I_1, \dots, I_{2n - 1} \subset
  \mathcal{F}$ of length $\delta$ with $\omega / 3 = \max_{i \ne j} \min(\mathrm{dist}(I_i, I_j),
  \mathrm{dist}(I_i, a(I_j))) > \max(\delta, 4 l)$, an $l$-weakly separated subset $\Gamma \subset
  \mathcal{F}$, and $p \in \mathcal{F}$. Proposition 4.1 asserts
  $\#(\mathrm{Mom}_{2n - 1}(\Gamma, p) \cap (I_1 \times \dots \times I_{2n - 1})) \le K n^2
  (\delta / l + 1)^{2n - 3} (1 + \Lambda / (l \omega))$.
- **Mechanism**: Because $\omega / 3$ is defined as a **maximum** over $i \ne j$ rather than a
  minimum over a separated pair in a reduced configuration, for $n = 2$ ($2n - 1 = 3$ arcs) one may
  choose $I_1 = I_2$ near angle $-\theta / 2$ and $I_3$ near angle $+\theta$ on the shifted unit
  circle $\mathcal{F} = S^1((-3/2, 1/2), 1)$ with $\delta = \theta / 2$, $l = 16 \theta^2$,
  $\Lambda = \theta^3$, and $p = \mathcal{F}(\pi / 2)$, so $\omega = 6 \sin(\theta / 2) \ge
  \frac{9}{2}\theta \gg \max(\delta, 4 l)$ is achieved by $(I_1, I_3)$ while $I_1$ and $I_2$
  coincide. At $p = \mathcal{F}(\pi / 2) = c_0 + (0, 1)$, the rectangular sector `rectSector F Λ l p`
  has horizontal unit tangent $(-1, 0)$ (length $l = 16 \theta^2$) and vertical inward normal
  $(0, -1)$ (width $\Lambda = \theta^3$), which absorbs the $O(\theta^2)$ horizontal cosine error
  and $O(\theta^3)$ vertical sine-cancellation error of $x_1 + x_2 + x_3 - p$. Varying
  $(k_1, k_2) \in (\Gamma \cap I_1)^2$ independently over $\asymp (\delta / l)^2 \asymp
  \theta^{-2}$ grid points and solving for $k_3 \in \Gamma \cap I_3$ gives
  $\#(\mathrm{Mom}_3(\Gamma, p) \cap (I_1 \times I_2 \times I_3)) \ge 1 / (65536 \theta^2)$,
  whereas the right-hand side is at most $8 K / \theta$.
- **Disproof and non-vacuity theorems**:
  - `Papers.arxiv_2109_02135.not_pro2a`.
  - Standing-hypothesis non-vacuity:
    `Papers.arxiv_2109_02135.circleFermiCurve_standing_hypotheses`.
  - Downstream results not formalized: none (Theorem 4.1 is directly negated below, while the
    single-box $n = 4$ case of Example 4.1 is proved in
    `Papers.arxiv_2109_02135.example4_1_box_bound`).

### 2.5 Theorem 4.1 (`LMPrevised1.tex:544`, lines 544–556)

- **Compiled statement**: Let $\mathcal{F}$ be a $C^2$ strictly convex planar Fermi curve that is
  quasi-asymmetric or quasi-symmetric, $n \ge 2$, $j \ge 2$, $l = M^{-j/2}$, $0 < \delta \le l$,
  $\Sigma_{\mathcal{F}}$ a sectorization of length $l$ at scale $j$, $I_1, \dots, I_{2n} \subset
  \mathcal{F}$ intervals of length $\delta$, and $s_1 \in \Sigma_{\mathcal{F}}$. Then the count of
  momentum-conserving tuples $(s_2, \dots, s_{2n})$ is bounded by
  $K^{2n} (\delta / M^{-j/2})^{2n - 3}$.
- **Mechanism**: Unlike Proposition 4.1, the additive $+ 1$ floor term is omitted on the right-hand
  side. On `tripodFermiCurve` ($C^\infty$, strictly convex, $D_3$ quasi-symmetric with support
  function $h(\psi) = 1 + \frac{1}{16} \cos(3\psi)$), reflection symmetry across the $x$-axis
  guarantees symmetric vertical $y$-axis intersections $p_+ = (0, y_0)$ and $p_- = (0, -y_0)$ with
  $y_0 > 0$ (`exists_pos_mem_tripodFermiCurve_yAxis`). Taking $2n = 4$ ($n = 2$), $j = 2 m'$ (with
  $M^{m'} \ge m' > \max(15 / \ell(\mathcal{F}), K^4)$), $l = M^{-m'} = M^{-j/2}$, and
  $\delta = M^{-j} = M^{-2 m'} \le l$ around $p_+$ and $p_-$ gives $p_+ + p_- + p_+ + p_- = 0$, so
  the configuration count is at least $1$, whereas $K^4 (\delta / M^{-j/2})^{4 - 3} = K^4 M^{-m'}
  < 1$.
- **Disproof and non-vacuity theorems**:
  - `Papers.arxiv_2109_02135.not_pro2`.
  - Standing-hypothesis non-vacuity:
    `Papers.arxiv_2109_02135.tripodFermiCurve_standing_hypotheses`.
  - Downstream results not formalized: none.

### 2.6 Theorem 4.2 (`LMPrevised1.tex:565`, lines 565–576) and Example 4.2 (`LMPrevised1.tex:577`, lines 577–583)

- **Compiled statements**: For scaling indices $j > i \ge 2$, sectorizations $\Sigma_{\mathcal{F}}$
  of length $l \in [M^{-(j - 3/2)}, M^{-(j - 1)/2}]$ at scale $j$ and $\Sigma'_{\mathcal{F}}$ of
  length $l' \in [M^{-(i - 3/2)}, M^{-(i - 1)/2}]$ at scale $i$ with $l < l' / 4$, $n \ge 3$,
  $s_1 \in \Sigma_{\mathcal{F}}$, and $s'_2, \dots, s'_n \in \Sigma'_{\mathcal{F}}$ such that at
  least one pair $(s'_k, s'_r)$ satisfies $\mathrm{dist}(s'_k, s'_r) \ge \omega'$ and
  $\mathrm{dist}(s'_k, a(s'_r)) \ge \omega'$ with $\omega' \ge 4 l'$, Theorem 4.2 bounds
  $\#\mathrm{Cons}(s_1; s'_2, \dots, s'_n)$ by
  $K (l' / l)^{n - 3} \bigl(1 + \frac{1}{M^{j - 1} l \omega'}\bigr)$, and Example 4.2 specializes
  this to $l = M^{-j/2}$, $l' = M^{-i/2}$ to obtain $O(1)' M^{(j - i) / 2}$.
- **Mechanism**: In Feldman–Knörrer–Trubowitz Lemma XXI.4, two coarse sectors are summed against
  each other only after fixing the remaining $n - 3$ fine sectors (producing $(l'/l)^{n - 3}$
  choices of those free fine sectors times a two-sector parallelogram factor). Here, however, the
  pairwise separation hypothesis is assumed only for **one** coarse pair $(s'_k, s'_r)$, while the
  remaining coarse sector $s'_4$ (for $n = 4$) can lie antipodally opposite the sum of $s_1 \in
  \Sigma_{\mathcal{F}}$ and $s'_2, s'_3 \in \Sigma'_{\mathcal{F}}$. Concretely, on the shifted unit
  circle $\mathcal{F} = S^1(c_0, 1)$ with $c_0 = (-1/4, 1/4)$, $i = 4m$, $j = 6m$,
  $l = M^{-3m} = M^{-j/2}$, $l' = M^{-2m} = M^{-i/2}$, and $\omega' = 4 l'$, placing $s_1$ near
  angle $0$, $s'_2, s'_3$ near $-\pi / 2 \mp 10 l'$ (so $\mathrm{dist}(s'_2, s'_3) \ge 11 l' \ge
  \omega'$ and $\mathrm{dist}(s'_2, a(s'_3)) \ge 1 \ge \omega'$), and $s'_4$ near $+\pi / 2$ lets
  $s_2 \subset s'_2$ and $s_3 \subset s'_3$ vary independently over $\sim (l' / l)^2 = M^{2m}$ fine
  sub-sectors while $s_4 \subset s'_4$ and $k_1 \in s_1$ absorb $k_1 + k_2 + k_3 + k_4 = 0$ via the
  intermediate value theorem. Thus $\#\mathrm{Cons}(s_1; s'_2, s'_3, s'_4) \ge M^{2m} / 1048576$,
  whereas for $n = 4$ both Theorem 4.2 ($2 K M^m$) and Example 4.2 ($C' M^m$) grow only as
  $O(M^m)$.
- **Disproof and non-vacuity theorems**:
  - `Papers.arxiv_2109_02135.not_pro3_collarShell`, `Papers.arxiv_2109_02135.not_pro3`, and
    `Papers.arxiv_2109_02135.not_example4_2`.
  - Standing-hypothesis non-vacuity:
    `Papers.arxiv_2109_02135.twoScale_standing_hypotheses`.
  - Downstream results not formalized: none.

## Source & Attribution

- **Title**: *On the sector counting lemma*
- **Author(s)**: Zhituo Wang
- **Copyright**: Copyright © 2021 Zhituo Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.02135 (`arXiv:2109.02135v3`); DOI: https://doi.org/10.1007/s11005-021-01463-5; Letters in Mathematical Physics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2109_02135` and depend only on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Definitions, positive theorems, and concrete models**:
  - Section 2.1 definitions of planar Fermi curves (`FermiCurve`), antipodal points and maps
    (`FermiCurve.IsAntipodal`, `FermiCurve.antipodal`), strong asymmetry
    (`FermiCurve.IsStronglyAsymmetric`), $C^r$ quasi-asymmetry (`FermiCurve.IsQuasiAsymmetric`),
    $C^r$ quasi-symmetry (`FermiCurve.IsQuasiSymmetric`), central symmetry
    (`FermiCurve.IsCentrallySymmetric`), momentum and collar shells/sectors (`momentumShell`,
    `collarShell`, `FermiCurve.shellSector`, `FermiCurve.collarSector`), curve arcs
    (`FermiCurve.IsCurveArc`), sectorizations (`FermiCurve.IsSectorization`), and the $O(1/l)$
    sector-count bound (`FermiCurve.sectorization_ncard_le`), instantiated on circles
    (`circleFermiCurve`), the $D_3$-symmetric analytic tripod curve (`tripodFermiCurve`, Figure 1),
    a $C^\infty$ strictly convex $D_3$ quasi-symmetric oscillatory curve
    (`oscillatorySymmetricCurve`), and a $C^2$ strictly convex quasi-asymmetric oscillatory curve
    (`oscillatoryAsymmetricCurve`).
  - Section 2.1 submanifold fiber multiplicity (`fiberMultiplicity`) and the $C^1$ submanifold
    area/coarea formula (Definition 2.6, Theorem 2.1).
  - Section 2.1 classical strongly asymmetric parallelogram lemma (Lemma 2.1, Lemma XX.7 of
    Feldman–Knörrer–Trubowitz), its central-symmetry counterpart, Remarks 3.1–3.2, the sound 2D
    parameter-Jacobian identity `J(k₁, k₂) = |sin θ(k₁, k₂)|` and uniform lower bound
    `|J(k₁, k₂)| ≥ c ω₁` on `\tilde{\mathcal{M}}` (`separatedProdSet`), and the single-box $n = 4$
    estimate of Example 4.1 (`example4_1_box_bound`).
- **Statement repairs**:
  - In Lemma 4.1 (`LMPrevised1.tex:425-435`), the literal unscaled box dilation, $r^2$-exponent
    in place of $r^d$, and unbound $\varepsilon^n$ in place of $\varepsilon^d$ are shown not to hold
    as stated via counterexample and paired with sharp `ε`-scaled Euclidean box preimage packing
    theorems (`encard_preimage_inter_weaklySeparated_le`,
    `ncard_preimage_inter_weaklySeparated_le`); see `## Formalization Notes`.
- **Counterexamples to compiled statements**:
  - Seven compiled claims in Sections 3 and 4 (Lemma 3.1, Lemma 4.2, Lemma 4.3, Proposition 4.1,
    Theorem 4.1, Theorem 4.2, and Example 4.2) do not hold under all standing and local hypotheses
    of `LMPrevised1.tex` (`arXiv:2109.02135v3`). Each is formally negated under standard Lean axioms
    alongside a public standing-hypothesis non-vacuity theorem; see `## Formalization Notes`.
    Section 5 (`LMPrevised1.tex:584-592`) is narrative perspective prose with no separate
    mathematical theorem statements.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2109_02135.lean` | Umbrella module re-exporting all 11 leaf modules |
| `Papers/arxiv_2109_02135/FermiCurveDefs.lean` | Section 2.1 Fermi curve definitions, antipodal map, symmetry classes, shells, sectors, sectorizations, `sectorization_ncard_le`, `circleFermiCurve` |
| `Papers/arxiv_2109_02135/FermiCurveExamples.lean` | Support-function construction `supportCurveToFermiCurve` and the $D_3$-symmetric analytic `tripodFermiCurve` (Figure 1) |
| `Papers/arxiv_2109_02135/SubmanifoldArea.lean` | Definition 2.6 (`fiberMultiplicity`) and Theorem 2.1 (submanifold area/coarea formula) |
| `Papers/arxiv_2109_02135/PreimagePacking.lean` | Weak separation (`IsWeaklySeparated`) and Lemma 4.1 (counterexamples to literal misprints + sharp `ε`-scaled packing bounds) |
| `Papers/arxiv_2109_02135/ParallelogramLemma.lean` | Product curve submanifold `prodCurve`, Lemma 2.1, central-symmetry bound, and Remarks 3.1–3.2 |
| `Papers/arxiv_2109_02135/OscillatoryCurves.lean` | Dyadic cosine wave packets, $C^\infty$ and Hermite cutoff bumps, `symEta`, and `asymEta` |
| `Papers/arxiv_2109_02135/OscillatorySupportCurves.lean` | Strictly convex oscillatory Fermi curves `oscillatorySymmetricCurve` ($C^\infty$, $D_3$ quasi-symmetric) and `oscillatoryAsymmetricCurve` ($C^2$, quasi-asymmetric) |
| `Papers/arxiv_2109_02135/ParallelogramDisproofs.lean` | `separatedProdSet`, `orientedRect`, sound 2D Jacobian formula/lower bound (`normDet_fderiv_paramSumMap`, `exists_jacobian_lower_bound_separatedProdSet`), and disproofs `not_main1*`, `not_sec2b*` |
| `Papers/arxiv_2109_02135/DiscreteParallelogramDisproofs.lean` | Discrete preimage counting disproofs `not_main3_separatedProdSet` and `not_main3` (Lemma 4.3) |
| `Papers/arxiv_2109_02135/SectorCounting.lean` | Vector sums of sectors, `rectSector`, `momSet`, `consSectors`, Example 4.1 (`example4_1_box_bound`), and disproofs `not_pro2a`, `not_pro2` |
| `Papers/arxiv_2109_02135/TwoScaleSectorCounting.lean` | Metric-trimmed collar-shell sectorizations, `twoScale_standing_hypotheses`, and disproofs `not_pro3_collarShell`, `not_pro3`, `not_example4_2` |

## Source-to-Lean Correspondence

| Compiled Source Item (`LMPrevised1.tex`) | Lean Declaration(s) | Status |
|:--- |:--- |:--- |
| Definition 2.1 (L281–283) | `FermiCurve`, `circleFermiCurve`, `supportCurveToFermiCurve` | Proved / constructed |
| Definition 2.2 (L286–288) | `FermiCurve.IsAntipodal`, `FermiCurve.antipodal`, `FermiCurve.existsUnique_antipodal` | Proved |
| Definition 2.3 (L291–302) | `FermiCurve.IsStronglyAsymmetric`, `FermiCurve.IsQuasiAsymmetric`, `oscillatoryAsymmetricCurve` | Proved / constructed |
| Definition 2.4 & Fig. 1 (L304–314) | `FermiCurve.IsQuasiSymmetric`, `FermiCurve.IsCentrallySymmetric`, `tripodFermiCurve`, `oscillatorySymmetricCurve` | Proved / constructed |
| Definition: Shells & sectors (L319–327) | `momentumShell`, `collarShell`, `FermiCurve.shellSector`, `FermiCurve.collarSector`, `FermiCurve.IsCurveArc` | Proved |
| Definition: Sectorization (L328–335) | `AreSectorNeighbors`, `FermiCurve.IsSectorization`, `FermiCurve.sectorization_ncard_le` | Proved |
| Definition 2.6 (L340–344) | `fiberMultiplicity`, `IsSubmanifoldSliceNull` | Proved |
| Theorem 2.1 (L348–353) | `aemeasurable_fiberMultiplicity_submanifold`, `lintegral_approxTangentialJacobian_submanifold_eq_lintegral_fiberMultiplicity`, `integral_approxTangentialJacobian_submanifold_eq_integral_fiberMultiplicity` | Proved |
| Lemma 2.1 (L358–366) | `parallelogram_stronglyAsymmetric`, `parallelogram_centrallySymmetric` | Proved |
| Lemma 3.1 (L372–382) | `not_main1`, `not_main1_quasiSymmetric`, `not_main1_quasiAsymmetric` | Refuted (`## Formalization Notes`) |
| Remark 3.1 (L386–388) | `remark3_1_sector_prod_pos_measure` | Proved |
| Remark 3.2 (L390–392) | `remark3_2_antipodalRel_null` (concave Lemma 3.1 note inherits `not_main1`) | Proved / noted |
| Definition: Vector sum of sectors (L401–404) | `sectorVectorSum`, `sectorTupleSum` | Proved |
| Definition: Weak separation (L408–410) | `IsWeaklySeparated` | Proved |
| Lemma 4.1 (L425–435) | `encard_preimage_inter_weaklySeparated_le`, `ncard_preimage_inter_weaklySeparated_le`, `not_unscaled_packing_preimage_bound`, `not_wrong_exponent_packing_preimage_bound` | Repaired (`## Formalization Notes`) |
| Lemma 4.2 (L439–487) | `separatedProdSet`, `normDet_fderiv_paramSumMap`, `exists_jacobian_lower_bound_separatedProdSet`, `not_sec2b`, `not_sec2b_quasiSymmetric`, `not_sec2b_quasiAsymmetric` | Sound Jacobian proved; measure bound refuted (`## Formalization Notes`) |
| Lemma 4.3 (L490–503) | `orientedRect`, `not_main3`, `not_main3_separatedProdSet` | Refuted (`## Formalization Notes`) |
| Definition: `rectSector` & `Cons` (L513–522, L558–562) | `rectSector`, `momSet`, `IsMomentumConserving`, `consSectors`, `consSectorsMulti`, `setDist` | Proved |
| Proposition 4.1 (L524–533) | `not_pro2a`, `circleFermiCurve_standing_hypotheses` | Refuted (`## Formalization Notes`) |
| Example 4.1 (L536–542) | `example4_1_box_bound` | Proved |
| Theorem 4.1 (L544–556) | `not_pro2`, `tripodFermiCurve_standing_hypotheses` | Refuted (`## Formalization Notes`) |
| Theorem 4.2 (L565–576) | `not_pro3`, `not_pro3_collarShell`, `twoScale_standing_hypotheses` | Refuted (`## Formalization Notes`) |
| Example 4.2 (L577–583) | `not_example4_2`, `twoScale_standing_hypotheses` | Refuted (`## Formalization Notes`) |
