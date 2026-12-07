# Signed Area Enumeration for Lattice Walks (`arXiv:2110.09394v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Signed area enumeration for lattice walks*
- **Author(s)**: Stephane Ouvry, Alexios P. Polychronakos
- **Copyright**: Copyright © 2021 Stephane Ouvry, Alexios P. Polychronakos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.09394 (`arXiv:2110.09394v3`); DOI: https://doi.org/10.48550/arXiv.2110.09394; Seminaire Lotharingien de Combinatoire 87B (2023) No. 4
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers every compiled mathematical construction, proposition, theorem, and figure witness in `OuvryPolychronakos.tex` (`arXiv:2110.09394v3`, *Séminaire Lotharingien de Combinatoire* 87B (2023) No. 4), proved inside `namespace Papers.arxiv_2110_09394`:

- **Square-lattice walks, winding sectors, and quantum torus (`OuvryPolychronakos.tex:51-153`)**:
  Closed walk enumeration $\binom{2n}{n}^2$, ray-crossing winding numbers `cellWinding`, sector areas `sectorArea`, discrete Stokes identity, compatibility with canonical `Polygon.signedArea`, the $36$-step Figure 1 witness (`fig1Walk`, `fig2bis.pdf`, signed area $16$), quantum torus hopping identity `` with sharp area bound $\lfloor N^2 / 16 \rfloor$, noncommutative relations `` / ``, and explicit $4$-step counts ($C_4(0) = 28$, $C_4(\pm 1) = 4$).
- **Hofstadter matrix, quantum trace, modular deformation, and Chambers--Avron--Kreft (`OuvryPolychronakos.tex:154-308, 467-568`)**:
  The $q \times q$ rational-flux matrix `hofstadterMatrix` ($H_q$ at `OuvryPolychronakos.tex:251-260`, cf. ``, $k_x, k_y$ conventions ``), Brillouin-zone trace `hofstadterQuantumTrace` (``) and Fourier inversion `` ($q > N^2 / 8$), modular shear transformation ``, cyclic secular determinant `` and ``, Chambers--Avron--Kreft determinant identity (``, ``, ``) with non-coprime sharpness witness, and sharp boundary conditions eliminating umklapp terms (``, ``; see [Formalization Notes](#formalization-notes)).
- **`g`-exclusion statistics and bijective cluster proof (`OuvryPolychronakos.tex:308-334, 428-465, 555-568`)**:
  `g`-compositions (`gCompositions`, cardinality $g^{n-1}$), cluster coefficients `clusterCoeffC` and `clusterCoeffB` (``), `kreftZ` and nested `kreftZNested`, Jacobi trace identity `logOf_charpolyRev`, bijective proof of `` and ``, and the algebraic $[u^0]$ trace bridge `` for $H = F(u) v + v^{1-g} G(u)$.
- **Exact square-lattice area enumeration and complexity (`OuvryPolychronakos.tex:310-420`)**:
  Trace-to-cluster proportionality (``–``, requiring $2n < q$ pointwise vs. $1 \le n < q$ after Brillouin-zone integration; see [Formalization Notes](#formalization-notes)), the exact binomial area formula `` for all $n \ge 1$ and $A \in \mathbb{Z}$, explicit area counts at lengths $2$, $4$, and $6$ ($C_6(0) = 232$, $C_6(\pm 1) = 72$, $C_6(\pm 2) = 12$), and the complexity proposition for ``: exact summand count $r(n)$, colored-composition sequence OEIS A060801, rational generating functions $S(z)$ and $R(z)$, linear recurrence $r(n+2) = 5 r(n+1) - 2 r(n) - 2$, Binet closed form, exponential growth rate $\varphi = 4 / (5 - \sqrt{17}) \in (4.56, 4.57)$, strict bound $r(n) < \binom{2n}{n}^2$, exponential decay $r(n) / \binom{2n}{n}^2 \to 0$, and the sharp Wallis upper bound $\binom{2n}{n}^2 < 16^n / (\pi n)$.
- **Lévy signed-area distribution conjecture (`OuvryPolychronakos.tex:406-419`)**:
  Formalized purely as the `Prop` definition `levyAreaDistributionConjecture` (`LevyAreaConjecture.lean`) without introducing any axiom.
- **Chiral triangular walks and palindromic mirror folding (`OuvryPolychronakos.tex:570-638`)**:
  Hopping operators `U, V, W` ($V U = Q^2 U V$, $W = Q U^{-1} V^{-1}$), trinomial walk count $(3m)!/(m!)^3$, equilateral polygon area compatibility, explicit witnesses for Figure 2 (`fig1bis.pdf`) and Figure 3 (`fig3bis.pdf`), spectral function ``, $g = 3$ secular matrix, exact `3`-composition enumeration for $3n = 3, 6$, and general palindromic mirror-pair folding (`PalindromicSymmetry.lean`).

## Module Map

- [Papers/arxiv_2110_09394.lean](Papers/arxiv_2110_09394/): Umbrella re-exporting all modules below.
- [LatticeWalks.lean](Papers/arxiv_2110_09394/LatticeWalks.lean): Square walks, winding sectors, Stokes/polygon area, Figure 1 (`fig2bis.pdf`), ``, ``, `` ($\lfloor N^2/16 \rfloor$), `n = 4` counts.
- [ExclusionClusterDefs.lean](Papers/arxiv_2110_09394/ExclusionClusterDefs.lean): `gCompositions`, `clusterCoeffC`, `clusterCoeffB` (``), `kreftZ`, `kreftZNested`, banded matrices, `quantumExclusionHamiltonian`.
- [ExclusionClusterDet.lean](Papers/arxiv_2110_09394/ExclusionClusterDet.lean): Open banded determinants, `logOf_charpolyRev`, matrix power traces, telescoping combinatorics.
- [ExclusionClusterWalks.lean](Papers/arxiv_2110_09394/ExclusionClusterWalks.lean): Closed `g`-exclusion walks, jump profiles, flow conservation, cyclic shift invariance.
- [ExclusionCluster.lean](Papers/arxiv_2110_09394/ExclusionCluster.lean): Bijective proof of `` and ``.
- [ExclusionTraceBridge.lean](Papers/arxiv_2110_09394/ExclusionTraceBridge.lean): Algebraic `[u^0]` trace bridge (`laurentScaleQ`, `torusOfLaurent`, ``).
- [HofstadterMatrix.lean](Papers/arxiv_2110_09394/HofstadterMatrix.lean): Rational flux `Q`, clock-and-shift matrices, `hofstadterMatrix` ($H_q$, `OuvryPolychronakos.tex:251-260`, cf. ``), ``, `` ($q > N^2/8$).
- [ChambersAvronKreft.lean](Papers/arxiv_2110_09394/ChambersAvronKreft.lean): Cyclic tridiagonal determinant ``, `q = 3` umklapp sharpness witness, ``, ``, ``, coprimality sharpness.
- [ModularDeformation.lean](Papers/arxiv_2110_09394/ModularDeformation.lean): Modular shear ``, $g = 3$ secular matrix ``, $g$-exclusion umklapp repair & `q = 6` counterexample.
- [PalindromicSymmetry.lean](Papers/arxiv_2110_09394/PalindromicSymmetry.lean): General involution/mirror folding for `clusterCoeffB` and `gCompositions`.
- [SquareEnumeration.lean](Papers/arxiv_2110_09394/SquareEnumeration.lean): Quantum trace proportionality (`2n < q` pointwise vs. `n < q` integrated, with `n = 1, q = 2` witness), `` for all $n \ge 1$, lengths $2, 4, 6$, square palindromic folding.
- [CocoCounts.lean](Papers/arxiv_2110_09394/CocoCounts.lean): Exact `` summand count `cocoSummandCount`, OEIS A060801 `coloredCompCount`, and generating functions $S(z), R(z)$.
- [CocoRecurrence.lean](Papers/arxiv_2110_09394/CocoRecurrence.lean): Linear recurrence $r(n+2) = 5 r(n+1) - 2 r(n) - 2$ (`n ≥ 1`) and initial values $r(1), \dots, r(9)$.
- [CocoAsymptotics.lean](Papers/arxiv_2110_09394/CocoAsymptotics.lean): Binet formula, growth rate $\varphi = 4 / (5 - \sqrt{17})$, exponential asymptotics, $r(n) < \binom{2n}{n}^2$, and exponential decay $r(n) / \binom{2n}{n}^2 \to 0$.
- [CocoWallis.lean](Papers/arxiv_2110_09394/CocoWallis.lean): Sharp Wallis upper bound $\binom{2n}{n}^2 < 16^n / (\pi n)$ for all $n \ge 1$.
- [LevyAreaConjecture.lean](Papers/arxiv_2110_09394/LevyAreaConjecture.lean): Pure `Prop` formalization `levyAreaDistributionConjecture` of the continuum Lévy area scaling conjecture.
- [TriangularWalks.lean](Papers/arxiv_2110_09394/TriangularWalks.lean): Chiral operators `U, V, W`, closed triangular walks, equilateral polygon area, Figures 2--3 witnesses (`fig1bis.pdf`, `fig3bis.pdf`).
- [TriangularEnumeration.lean](Papers/arxiv_2110_09394/TriangularEnumeration.lean): Spectral function ``, $g = 3$ secular matrix, `3`-composition enumeration (`3n = 3, 6`), triangular palindromic folding.
- [Formalization Notes](#formalization-notes): Statement discrepancies and formalization notes relative to `arXiv:2110.09394v3`.

## Formalization Notes

All notes below refer to the compiled source `OuvryPolychronakos.tex` of Stéphane Ouvry and Alexios P. Polychronakos, *"Signed area enumeration for lattice walks"* (`arXiv:2110.09394v3`).

### 1. Statement Discrepancies

1. **Pointwise trace proportionality threshold (`OuvryPolychronakos.tex:312`)**
   - **Source statement**: Prior to integrating over Brillouin-zone momenta $(k_x, k_y)$, the paper states $\mathrm{Tr}\, H_q^{2n} = \frac{1}{q} \operatorname{tr} H_q^{2n}$ for $n < q$.
   - **Discrepancy**: While the Brillouin-zone integrated identity $\mathrm{Tr}\, H_q^{2n} = \frac{2n}{q} b(n)$ (`OuvryPolychronakos.tex:320`, `hofstadterQuantumTrace_eq_clusterCoeffB`) holds for all $1 \le n < q$, the unintegrated matrix trace $\operatorname{tr} H_q(k_x, k_y)^{2n}$ receives momentum-dependent umklapp contributions $2(\cos(q k_x) + \cos(q k_y))$ as soon as $2n \ge q$. Hence the pointwise identity $\mathrm{Tr}\, H_q^{2n} = q^{-1} \operatorname{tr} H_q(k_x, k_y)^{2n}$ requires $2n < q$.
   - **Lean counterexample and sharp repair (`SquareEnumeration.lean`)**:
     - `Papers.arxiv_2110_09394.hofstadterQuantumTrace_ne_inv_q_mul_trace_witness`: at $p = 1, q = 2, n = 1, k_x = k_y = 0$, the source condition $n < q$ ($1 < 2$) holds, yet `hofstadterQuantumTrace 1 2 2 = 4 ≠ 8 = 2⁻¹ * (hofstadterMatrix 1 2 0 0 ^ 2).trace`.
     - `Papers.arxiv_2110_09394.hofstadterMatrix_pow_trace_eq_of_two_mul_lt` and `Papers.arxiv_2110_09394.hofstadterQuantumTrace_eq_inv_q_mul_trace_of_two_mul_lt`: establish the pointwise equality cleanly under the sharp hypothesis $2n < q$.
2. **Umklapp vanishing conditions for $g = 3$ and general-$g$ cyclic secular matrices (`OuvryPolychronakos.tex:554, 617-626`)**
   - **Source statement**: While `OuvryPolychronakos.tex:527` clarifies for $g = 2$ that spurious umklapp terms disappear when *"f(q) and g(q) both vanish"*, `OuvryPolychronakos.tex:554` states that $\det(I_q - z H_q)$ for the $g = 3$ cyclic matrix (``) assumes the open Kreft form ``, and the triangular secular matrix (`OuvryPolychronakos.tex:617-626`) drops only $f(q)$ while keeping $g(k) = 1$ in the upper-right cyclic wrap entries $-z$.
   - **Discrepancy**: Setting only $f(q) = 0$ removes only the bottom-left wrap entry while leaving the upper-right wrap entries $-g(q-1)z$ and $-g(q)z$ intact, creating closed $3$-cycles and $6$-cycles absent from the open banded matrix.
   - **Lean counterexample and sharp repair (`ModularDeformation.lean`, `TriangularEnumeration.lean`)**:
     - `Papers.arxiv_2110_09394.umklapp_counterexample_three_six`: at $g = 3, q = 6$, $f(k) = \mathbf{1}_{k \ne 6}$, $g(k) = 1$, $z = 1$, we have $f(6) = 0$ yet $\det(I_6 - H_6^{\mathrm{per}}) = -5 \ne -2 = \det(I_6 - H_6^{\mathrm{open}})$.
     - `Papers.arxiv_2110_09394.periodicBandedSecularMatrix_eq_openBandedSecularMatrix_of_vanish` and `Papers.arxiv_2110_09394.det_periodicBandedSecularMatrix_eq_kreftZ_of_vanish_gen`: requiring $f(q) = 0$ and $g(q - r) = 0$ for all $r < g - 1$ suppresses all cyclic umklapp terms (and `det_openBandedSecularMatrix_tri` formalizes the open triangular secular determinant directly).
3. **Central-binomial upper vs. lower bound direction (`OuvryPolychronakos.tex:384`)**
   - **Source statement**: In comparing the `` summand count $r(n)$ to naive walk generation, the text describes the cost $\binom{2n}{n}^2$ as *"of cost $> 16^n / (\pi n)$"*.
   - **Discrepancy**: By Wallis's inequality, for every $n \ge 1$, the exact bound satisfies $\binom{2n}{n}^2 < 16^n / (\pi n)$ (rather than $>$; the complementary lower bound is $\binom{2n}{n}^2 > 16^n / (\pi(n + 1/2))$). The intended complexity dominance $r(n) < \binom{2n}{n}^2$ and $r(n) / \binom{2n}{n}^2 \to 0$ holds unconditionally.
   - **Lean formalization (`CocoAsymptotics.lean`, `CocoWallis.lean`)**: `centralBinom_sq_lt_sixteen_pow_div_pi_mul` proves $\binom{2n}{n}^2 < 16^n / (\pi n)$ for all $n \ge 1$, while `cocoSummandCount_lt_centralBinom_sq` and `tendsto_cocoSummandCount_div_centralBinom_sq` prove the strict exponential improvement over $\binom{2n}{n}^2$.

### 2. Formalization Notes (Minor Notational / Discretization Clarifications)

1. **Floor discretization in the Lévy signed-area conjecture (`OuvryPolychronakos.tex:408`)**: The source writes $C_{2n}(\alpha n)$ for arbitrary $\alpha > 0$. Since signed areas of closed lattice walks are integers, `levyAreaDistributionConjecture` (`LevyAreaConjecture.lean`) discretizes the argument as `⌊α * (n : ℝ)⌋`.
2. **Length-$1$ composition boundary in `c(l_1, ..., l_j)` and `` (`OuvryPolychronakos.tex:330, 350-354`)**: For a length-$1$ composition $l = [n]$, the general $g = 2$ formula $c([n]) = (n-1)! / n! = 1/n$ (`clusterCoeffC_two_single`) provides the single-part value rather than taking an empty product equal to $1$, and in `` the absent second part $l_2$ corresponds to `l.getD 1 0 = 0`, producing `intChoose 0 (-A)` ($= \delta_{A,0}$) as formalized in `squareEnumSum` and `squareAreaCount_even_eq_coco_product`.
3. **Open problems in the source**: The authors also remark on the open problem of computing the $0$-winding interior area $\langle S_0 \rangle$ (`OuvryPolychronakos.tex:91`) and empirically test the continuum Lévy law for $n \le 70$ (`cosh_Levy.jpg`, `OuvryPolychronakos.tex:412-419`).
4. **Outer length sum in `` (`OuvryPolychronakos.tex:451, 459-465`)**: While `` writes $\sum_{j=1}^n$ by analogy with the $g = 2$ formula ``, the accompanying specification (`OuvryPolychronakos.tex:459-465`) clarifies that the sum runs over all $g^{n-1}$ $g$-compositions of $n$ (for example $1+0+1+0+1$ of length $j = 5 > 3$ at $g = 3, n = 3$), up to length $(g - 1)(n - 1) + 1$; `clusterCoeffB_eq` (`ExclusionCluster.lean`) sums directly over `gCompositions g n`.
