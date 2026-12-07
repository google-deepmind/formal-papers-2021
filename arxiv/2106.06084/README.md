# A Determinant of the Artin–Hasse Exponential Coefficients

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Matthew Schmidt, *A determinant of the Artin-Hasse exponential coefficients*
(`arXiv:2106.06084v1`).

## Source & Attribution

- **Title**: *A determinant of the Artin-Hasse exponential coefficients*
- **Author(s)**: Matthew Schmidt
- **Copyright**: Copyright © 2021 Matthew Schmidt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.06084 (`arXiv:2106.06084v1` / `arXiv:2106.06084`);
  *Integers* 22 (2022), #A11
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from
  the source preprint. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Mathematical Scope

All definitions, intermediate propositions, external prerequisites cited by the paper, and main
results of `arXiv:2106.06084v1` are formalized and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no custom axioms or unproved assumptions (noting the
statement-level adjustments in the intermediate Lemma 2.5 and Lemma 4.1 documented in
`## Formalization Notes` below; all subsequent propositions, corollaries, and main theorems hold
unconditionally and are proved without conditional wrappers):

- **Formal Artin–Hasse exponential and Cartier motivation** (Section 1): For a prime $p$, the formal
  power series
  $$E(X) = \exp\left(\sum_{k=0}^{\infty} \frac{X^{p^k}}{p^k}\right) = \sum_{n=0}^{\infty} u_n X^n$$
  is constructed via formal power series substitution in $\mathbb{Q}\llbracket X \rrbracket$, shown
  to have $p$-adically integral coefficients $u_n \in \mathbb{Z}_{(p)} = \mathbb{Z}_p \cap \mathbb{Q}$
  and lifted to $\mathbb{Z}_p\llbracket X \rrbracket$, proved to satisfy the recurrence
  $u_n = \frac{1}{n}\sum_{i=0}^{\infty} u_{n - p^i}$ and the symmetric-group $p$-element identity
  $u_n = h_n / n!$, and connected to the leading principal minors of the transpose of the
  Cartier-twisted operator $\phi(f) = U_p(E(X) \cdot f(X))$ on $\mathbb{Z}_p\llbracket X \rrbracket$.
- **Staircase Young tableaux and Tonne's binomial determinant** (Section 2): Integer fillings $T_n$
  of the canonical staircase diagram `YoungDiagram.staircase n` $(n, n - 1, \dots, 1)$ bounded by
  $1 \le (T)_{i, j} \le p + \sum_{k=1}^{i-1} ((T)_{k, j+1} - (T)_{k, j})$, the gluing bijection $G$
  with compatible $n$-admissible triples satisfying $F(S) = L(T)$, Tonne's binomial determinant
  formula $\det\bigl(\binom{p i}{j}\bigr)_{1 \le i, j \le \ell} = |T_\ell| = p^\ell |T_{\ell - 1}|$
  (established generally in `PaperLib.LinearAlgebra.Determinant.TonneBinomial`), and the
  closed-form and recursive cardinalities $|T_n| = p^{\sum_{k=1}^n k}$ and
  $|T_n| = \frac{|T_{n-1}|^2}{|T_{n-2}|} \cdot p$. A statement discrepancy in the intermediate total
  count of unconstrained $n$-admissible triples (Section 2, Lemma 2.5) is documented with
  counterexamples and sharp repaired theorems under `## Formalization Notes` below.
- **Symmetric-group $p$-element cycle-type expansion** (Section 3): Cycle-type sets $I_n$ and $I^k$
  in `Equiv.Perm (Fin n)`, the conjugation-based element-replacement map $r_n$, the recursion
  $C_t^n = \frac{n}{n - |t|} C_t^{n-1}$ and binomial formula $C_t^n = \binom{n}{|t|} C_t^{|t|}$, and
  the expansion $h_n = \sum_{k=0}^{\lfloor n/p \rfloor} \binom{n}{k p} C_k$.
- **Closed-form Artin–Hasse determinant and $p$-adic unit property** (Section 4 & Main Theorem): The
  lower-triangular convolution determinant identity, the scaled reduction
  $\det(\alpha_j \beta_i u_{p i - j}) = \det(\alpha_j \beta_k / (p k - j)!)$, the binomial identity
  $\det\bigl(\binom{p i}{j} h_{p i - j}\bigr) = \det\bigl(\binom{p i}{j}\bigr)
  = p^{\sum_{k=1}^{\ell} k}$, and the main theorem
  $$\det(u_{p i - j})_{1 \le i, j \le \ell}
    = \prod_{k=1}^{\ell} \frac{k!\, p^k}{(p k)!} \in \mathbb{Z}_p^{\times}$$
  proved both over $\mathbb{Q}$ (as a unit of $\mathbb{Z}_{(p)}$) and directly over $\mathbb{Z}_p$
  (`ℤ_[p]`) via Legendre's valuation identity $\mathrm{ord}_p((p k)!) = k + \mathrm{ord}_p(k!)$.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Contents |
| :--- | :--- | :--- |
| Top-level umbrella | `Papers/arxiv_2106_06084.lean` | Re-exports all modules and summarizes source correspondence |
| Shared definitions | `Papers/arxiv_2106_06084/Defs.lean` | Core definitions (`artinHasseLog`, `artinHasseExp`, `artinHasseU`, `artinHasseMinorMatrix`, `IsPElement`, `pElementCount`, `pCycleTypesIn`, `IntTableau`, `StaircaseTableau`, `AdmissibleTriple`) and `@[simp]` APIs |
| Section 1 (power series & $\phi$) | `Papers/arxiv_2106_06084/ArtinHasseSeries.lean` | $E(X)$, $u_n \in \mathbb{Z}_p \cap \mathbb{Q}$, Kanesaka–Sekiguchi recurrence, and Cartier operator $\phi$ |
| Section 1 ($u_n = h_n / n!$) | `Papers/arxiv_2106_06084/SymmetricPElements.lean` | Symmetric-group $p$-element counts $h_n$ and orbit decomposition proof of $u_n = h_n / n!$ |
| Section 2 (tableaux & bijection) | `Papers/arxiv_2106_06084/StaircaseTableaux.lean` | Staircase tableaux $T_n$, gluing $G$, row truncations $F, L$, and Proposition 2.7 bijection |
| Section 2 (Lemma 2.5 analysis) | `Papers/arxiv_2106_06084/AdmissibleTriples.lean` | Admissible-triple enumeration, sharp repairs, and universal prime counterexamples |
| Section 2 (Tonne & $|T_n|$) | `Papers/arxiv_2106_06084/TonneTableaux.lean` | Combinatorial expansion of Tonne's determinant (`PaperLib.LinearAlgebra.Determinant.TonneBinomial`), $|T_n| = p^{\sum_{k=1}^n k}$, and recursion |
| Section 3 | `Papers/arxiv_2106_06084/CycleTypeExpansion.lean` | Cycle types $I_n, I^k$, $r_n$, $C_t^n$, and $h_n$ expansion |
| Section 4 (reductions) | `Papers/arxiv_2106_06084/ConvolutionDeterminant.lean` | Convolution determinant lemma, scaled reduction, and $\det\bigl(\binom{p i}{j} h_{p i - j}\bigr) = p^{\sum_{k=1}^{\ell} k}$ |
| Section 4 & Main Theorem | `Papers/arxiv_2106_06084/ArtinHasseDeterminant.lean` | Closed-form $\det(u_{p i - j}) = \prod_{k=1}^{\ell} \frac{k!\, p^k}{(p k)!} \in \mathbb{Z}_p^{\times}$ and Legendre cancellation |

## Formalization Notes

- **Section 2, Lemma 2.5 (`arXiv:2106.06084v1`)**:
  - **Source statement**: For any $n \ge 1$, the number of $n$-admissible triples
    $(S, T, u) \in T_{n-1} \times T_{n-1} \times \mathbb{Z}_{\ge 1}$ satisfying
    $$1 \le u \le p + \sum_{k=1}^{n-1} \bigl((T)_{k,1} - (S)_{k,1}\bigr)$$
    equals $|T_{n-1}|^2 \cdot p$.
  - **Divergence & analysis**: In Equation (2.1), for each pair $(S, T) \in T_{n-1} \times T_{n-1}$,
    the count of integers $u \ge 1$ satisfying $1 \le u \le M(S, T)$ is written as $M(S, T)$ rather
    than $\max(0, M(S, T))$. When $M(S, T) < 0$, there are $0$ admissible choices of
    $u \in \mathbb{Z}_{\ge 1}$, whereas the signed sum in Equation (2.1) subtracts $|M(S, T)|$.
    - At $p = 3, n = 3$, taking $S \in T_2$ with rows $(1, 3)$ and $(5)$ and $T \in T_2$ with
      rows $(1, 1)$ and $(1)$ gives $M(S, T) = 3 + (1 + 1) - (1 + 5) = -1 < 0$
      (`Papers.arxiv_2106_06084.admissibleUpperBound_counterexample32`). Nine pairs in
      $T_2 \times T_2$ have $M(S, T) = -1$, so the count of $3$-admissible triples is $2196$
      (`Papers.arxiv_2106_06084.card_admissibleTriple_three_three`) while $|T_2|^2 \cdot 3 = 2187$
      (`Papers.arxiv_2106_06084.card_staircaseTableau_three_two_sq_mul`), formalized in
      `Papers.arxiv_2106_06084.card_admissibleTriple_three_three_ne`.
    - At $p = 2, n = 4$, taking $S \in T_3$ with rows $(1, 2, 2)$, $(1, 2)$, $(4)$ and $T \in T_3$
      all ones likewise gives $M(S, T) = -1 < 0$
      (`Papers.arxiv_2106_06084.card_admissibleTriple_two_four_ne`); more generally, for every
      integer $p \ge 2$ (and hence every prime $p$), choosing $S \in T_3$ with rows $(1, 1, p)$,
      $(1, 2p - 1)$, $(3p - 2)$ and $T \in T_3$ all ones gives $M(S, T) = 3 - 2p < 0$
      (`Papers.arxiv_2106_06084.admissibleUpperBound_counterexample3OfGeTwo`), giving the
      universal prime disproof `Papers.arxiv_2106_06084.forall_prime_exists_card_admissibleTriple_ne`
      (alongside `Papers.arxiv_2106_06084.exists_prime_card_admissibleTriple_ne`,
      `Papers.arxiv_2106_06084.forall_ge_two_card_admissibleTriple_four_ne`, and the standing
      non-vacuity witness `Papers.arxiv_2106_06084.lemma_num_admiss_hyps_nonempty`).
    - In addition, the paper's proof of Corollary 2.8 cites Lemma 2.5 and treats $F(S) = L(T)$ as
      holding on a uniform $1 / |T_{n-2}|$ fraction of all $n$-admissible triples, whereas fiber
      sizes of $F, L : T_3 \to T_2$ vary (for example between $4$ and $14$ at $p = 2$). Nonetheless,
      every compatible pair $(S, T)$ with $F(S) = L(T)$ coming from $P \in T_n$ satisfies
      $M(S, T) \ge 1$ (`Papers.arxiv_2106_06084.isAdmissibleTriple_truncLast_truncFirst` and
      `Papers.arxiv_2106_06084.glueEquiv`), so Proposition 2.7 holds verbatim, and Corollaries 2.8
      and 2.9 hold unconditionally via Tonne's binomial determinant.
  - **Downstream results not formalized (depend on Lemma 2.5)**: None — all downstream statements
    (Proposition 2.7, Corollaries 2.8 & 2.9, Section 3, Section 4, and Theorem 1.1) hold
    unconditionally and are proved directly under standard Lean axioms.
  - **Sharp repaired statements** (`Papers/arxiv_2106_06084/AdmissibleTriples.lean`):
    - Exact signed-weight sum for all $p, n$: `Papers.arxiv_2106_06084.sum_admissibleUpperBound_eq`.
    - Exact clamped cardinality and equality characterization:
      `Papers.arxiv_2106_06084.card_admissibleTriple_eq_sum_toNat`,
      `Papers.arxiv_2106_06084.sq_mul_le_card_admissibleTriple`,
      `Papers.arxiv_2106_06084.card_admissibleTriple_eq_iff`.
    - Exact equality in the nonnegativity regimes $n \le 2$ and $(p, n) = (2, 3)$:
      `Papers.arxiv_2106_06084.card_admissibleTriple_eq_of_le_two`,
      `Papers.arxiv_2106_06084.card_admissibleTriple_two_three`.

- **Section 4, Lemma 4.1 (`arXiv:2106.06084v1`)**:
  - **Source statement**: For formal variables $E_{j, k}$ and $X_{i, k}$,
    $$\det\left(\sum_{k=1}^{\ell} E_{j, i - k + 1} X_{i, k}\right)_{1 \le i, j \le \ell}
      = \det(E_{j, k})_{1 \le j, k \le \ell} \cdot \prod_{i=1}^{\ell} X_{i, 1},$$
    with the proof declaring $X_{i, k} = 0$ for $k < 1$ and factoring the matrix as a product
    whose $(i, j)$-entry is the lower-triangular sum $\sum_{v=1}^{i} X_{i, i - v + 1} E_{j, v}$.
  - **Boundary-vanishing adjustment**: Passing between the triangular sum
    $\sum_{k=1}^{i} E_{j, i - k + 1} X_{i, k}$ produced by the matrix factorization and the full
    sum $\sum_{k=1}^{\ell} E_{j, i - k + 1} X_{i, k}$ requires the additional boundary-vanishing
    hypothesis $E_{j, m} = 0$ for $m < 1$ so that terms with $k > i$ vanish; without this guard,
    the full-range identity fails already on $2 \times 2$ matrices (where the $i = 1, k = 2$ term
    introduces $E_{j, 0} X_{1, 2}$).
  - **Formalized statements** (`Papers/arxiv_2106_06084/ConvolutionDeterminant.lean`): We formalize
    both the full-range identity with the explicit guard `hE : ∀ j m, m < 1 → E j m = 0`
    (`Papers.arxiv_2106_06084.det_sum_Icc_eq_det_mul_prod`) and the equivalent lower-triangular
    convolution form summing up to $i$ directly
    (`Papers.arxiv_2106_06084.det_lowerConv_eq_det_mul_prod`). In the paper's application to
    Proposition 4.2, the entries $E_{j, m}$ vanish for $m < 1$ automatically, so Proposition 4.2
    and all downstream results hold unconditionally.
