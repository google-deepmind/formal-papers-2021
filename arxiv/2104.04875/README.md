# A New Characterization of Prime Fermat's Numbers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ahmed Bouzalmat and Ahmed Sani, *A new characterization of prime Fermat's
numbers* (`arXiv:2104.04875v1`, https://arxiv.org/abs/2104.04875).

## Source & Attribution

- **Title**: *A new characterization of prime Fermat's numbers*
- **Author(s)**: Ahmed Bouzalmat, Ahmed Sani
- **Copyright**: Copyright © 2021 Ahmed Bouzalmat, Ahmed Sani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.04875 (`arXiv:2104.04875v1`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  `PaperLib.LucasSequence.FermatLucasDivisibilityConjecture`
  (`PaperLib.NumberTheory.LucasLehmer.TwoPowIterates`, proved equivalent to the `seqA`
  converse in `Papers.arxiv_2104_04875.fermatLucasDivisibilityHypothesis_iff_seqA`) — open
  converse conjecture explicitly flagged on `main.tex:218`, used by
  `Papers.arxiv_2104_04875.fermat_prime_iff_exists_dvd_seqA_of_conjecture`,
  `Papers.arxiv_2104_04875.fermat_prime_iff_contracted_of_conjecture`, and
  `Papers.arxiv_2104_04875.fermat_prime_iff_modEq_zero_of_conjecture`.

## Scope

- **Unconditional results**: Every result proved in the preprint is formalized under standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `megatheorem` axioms.
- **Open converse conjecture (`main.tex:209–218`)**: Theorem 2.3 (`main.tex:209–213`) states a
  biconditional characterization of prime Fermat numbers, and `main.tex:218` explicitly notes that
  only the forward implication is proved in the preprint while the converse remains an open
  conjecture. Accordingly, the forward implication (`fermat_prime_imp_exists_dvd_seqA`), its
  contrapositive compositeness test (`fermat_not_prime_of_forall_not_dvd_seqA`), and the
  equivalences with the contracted range $\{1, \dots, 2^n\}$ (`exists_dvd_seqA_iff_contracted`,
  `exists_dvd_seqA_iff_modEq_zero`) are proved unconditionally under standard Lean axioms, and the
  full biconditionals (`fermat_prime_iff_exists_dvd_seqA_of_conjecture`,
  `fermat_prime_iff_contracted_of_conjecture`, `fermat_prime_iff_modEq_zero_of_conjecture`) are
  stated conditionally on `PaperLib.LucasSequence.FermatLucasDivisibilityConjecture`.
- **Small-index boundary condition ($n \ge 2$)**: As documented with compiling counterexamples
  below under `## Formalization Notes` and in `Examples.lean`, the quadratic-residue congruence
  $2^{(F_n - 1)/2} \equiv 1 \pmod{F_n}$ underlying Lemma 1.2 (`main.tex:189–192`), Theorem 2.3
  (`main.tex:209–213`), and Lemma 3.5 (`main.tex:266–271`) requires $n \ge 2$ ($F_n \equiv 1 \pmod 8$),
  failing for $n = 0$ ($F_0 = 3$) and $n = 1$ ($F_1 = 5$).
- **Positive-integer indexing ($n \ge 1$)**: Throughout the preprint, $(A_n)_{n \ge 1}$
  (`main.tex:160`), $(S_n)_{n \ge 1}$ (`main.tex:280`), and Proposition 3.4 (`main.tex:240–246`,
  base case $F_1 = 5 < A_1 = 6 < F_2 = 17$) are indexed over $\mathbb{Z}_{\ge 1}$; Lean theorems on
  `seqA` and `seqS` carry explicit `1 ≤ n` hypotheses matching this convention.
- **Prospect remarks (`main.tex:273–282`)**: Section 4 enumerates qualitative research prospects;
  the two concrete mathematical assertions there — deriving infinitely many primes from infinitely
  many Fermat primes via $(A_n)$ (item 1) and pairwise coprimality of the halved sequence
  $S_n = A_n / 2$ for distinct indices $m \ne n$ (item 4) — are formalized and proved under
  standard Lean axioms.

## Formalization Notes

1. **Quantifier domain in the congruence definition on $\mathbb{Z}[\sqrt{2}]$ (`main.tex:180`,
   `arXiv:2104.04875v1`)**:
   Line 180 writes $x \equiv y [p] \iff \exists k \in \mathbb{Z},\; x - y = k p$ for
   $(x, y) \in \mathbb{Z}[\sqrt{2}]^2$, whereas lines 183–187 immediately clarify the intended
   meaning $a + b\sqrt{2} \equiv a' + b'\sqrt{2} [p] \iff a \equiv a' [p] \text{ and } b \equiv b' [p]$
   (requiring $k \in \mathbb{Z}[\sqrt{2}]$ rather than $k \in \mathbb{Z}$). For instance, at $p = 3$,
   $x = 3 + 5\sqrt{2}$ and $y = 3 + 2\sqrt{2}$ satisfy coordinatewise congruence modulo $3$, but
   $x - y = 3\sqrt{2}$ is not of the form $3 k$ for any $k \in \mathbb{Z}$.
   - Counterexamples: `Papers.arxiv_2104_04875.not_exists_int_mul_of_zsqrtdModEq` and
     `Papers.arxiv_2104_04875.not_forall_zsqrtdModEq_iff_exists_int_mul` in
     `Papers/arxiv_2104_04875/Examples.lean`.
   - Formalized statement: `Papers.arxiv_2104_04875.ZsqrtdModEq` and
     `Papers.arxiv_2104_04875.zsqrtdModEq_iff_re_im` in
     `Papers/arxiv_2104_04875/Preliminaries.lean` use ring divisibility
     $(m : \mathbb{Z}[\sqrt{2}]) \mid (x - y)$.

2. **Lower bound $n \ge 2$ in Lemma 1.2 (`main.tex:189–204`, `arXiv:2104.04875v1`)**:
   Lemma 1.2 states that for any prime Fermat number $p = F_n$, $u^p \equiv u \pmod p$ in
   $\mathbb{Z}[\sqrt{2}]$, where $u = 3 + 2\sqrt{2}$. In the proof (`main.tex:196–203`), passing
   from $2^{2^{n+1}} \equiv 1 \pmod p$ to $2^{(p-1)/2} = 2^{2^{2^n - 1}} \equiv 1 \pmod p$ requires
   $n + 1 \le 2^n - 1$, i.e. $n \ge 2$ (equivalently $F_n \equiv 1 \pmod 8$ so that $2$ is a
   quadratic residue modulo $F_n$). For $n = 0$ ($F_0 = 3$, prime), $u^3 = 99 + 70\sqrt{2} \equiv
   \sqrt{2} \not\equiv 2\sqrt{2} \equiv u \pmod 3$; for $n = 1$ ($F_1 = 5$, prime),
   $u^5 = 3363 + 2378\sqrt{2} \equiv 3 - 2\sqrt{2} \not\equiv u \pmod 5$.
   - Counterexamples: `Papers.arxiv_2104_04875.not_unitU_pow_fermat_zero_modEq`,
     `Papers.arxiv_2104_04875.not_unitU_pow_fermat_one_modEq`, and
     `Papers.arxiv_2104_04875.not_forall_fermat_prime_unitU_pow_modEq` in
     `Papers/arxiv_2104_04875/Examples.lean`.
   - Formalized statements: `Papers.arxiv_2104_04875.two_pow_half_pred_fermat_modEq_one`,
     `Papers.arxiv_2104_04875.zsqrtd_pow_fermat_modEq`,
     `Papers.arxiv_2104_04875.unitU_pow_fermat_modEq`, and
     `Papers.arxiv_2104_04875.unitV_pow_fermat_modEq` in
     `Papers/arxiv_2104_04875/Preliminaries.lean` include the hypothesis `2 ≤ n`.

3. **Lower bound $n \ge 2$ in Theorem 2.3 (`main.tex:209–218`) and Lemma 3.5
   (`main.tex:266–271`, `arXiv:2104.04875v1`)**:
   Theorem 2.3 asserts that $F_n$ is prime only if there exists $1 < q < 2^n$ (or $1 \le q \le 2^n$
   in the contracted display on `main.tex:216`, and $n \le q < 2^n$ with $q \ge 1$ in Lemma 3.5 on
   `main.tex:266–271`) such that $F_n \mid A_q$. For $n = 0$ ($F_0 = 3$, prime),
   $F_0 \mid A_1 = 6$ satisfies the closed range $1 \le q \le 2^0$ (`main.tex:216`,
   `fermatNumber_zero_dvd_seqA_one`), whereas both the open range $1 < q < 2^0 = 1$ (`main.tex:211`)
   and the half-open range $1 \le q < 2^0$ (`main.tex:269`) are empty. For $n = 1$ ($F_1 = 5$,
   prime), $A_1 = 6 \equiv 1 \pmod 5$ and $A_q \equiv 4 \pmod 5$ for all $q \ge 2$, so
   $5 \nmid A_q$ for every $q \ge 1$ under all three range conventions.
   In addition, on `main.tex:233` the proof excludes $m = \min H \in \{1, 2\}$ (giving $m \ge 3$,
   $q = m - 2 \ge 1$); excluding $m = 3$ as well via $A_3 - 2 = 1152 = 2^7 \cdot 3^2$ and
   $\gcd(F_n, 6) = 1$ yields $m \ge 4$ and the strict lower bound $q = m - 2 > 1$.
   - Counterexamples and boundary witnesses: `Papers.arxiv_2104_04875.fermatNumber_zero_dvd_seqA_one`,
     `Papers.arxiv_2104_04875.not_exists_dvd_seqA_fermat_zero`,
     `Papers.arxiv_2104_04875.not_exists_dvd_seqA_bounds_fermat_zero`,
     `Papers.arxiv_2104_04875.forall_not_fermatNumber_one_dvd_seqA`,
     `Papers.arxiv_2104_04875.not_exists_dvd_seqA_fermat_one`,
     `Papers.arxiv_2104_04875.not_exists_dvd_seqA_bounds_fermat_one`,
     `Papers.arxiv_2104_04875.not_forall_fermat_prime_exists_dvd_seqA`, and
     `Papers.arxiv_2104_04875.not_forall_fermat_prime_exists_dvd_seqA_bounds` in
     `Papers/arxiv_2104_04875/Examples.lean`.
   - Formalized statements: `Papers.arxiv_2104_04875.four_le_sInf_congruenceSet`,
     `Papers.arxiv_2104_04875.fermat_prime_imp_exists_dvd_seqA`,
     `Papers.arxiv_2104_04875.fermat_prime_iff_exists_dvd_seqA_of_conjecture`,
     `Papers.arxiv_2104_04875.exists_dvd_seqA_iff_contracted`,
     `Papers.arxiv_2104_04875.exists_dvd_seqA_iff_modEq_zero`,
     `Papers.arxiv_2104_04875.fermat_prime_iff_contracted_of_conjecture`,
     `Papers.arxiv_2104_04875.fermat_prime_iff_modEq_zero_of_conjecture`,
     `Papers.arxiv_2104_04875.lt_two_pow_of_fermatNumber_dvd_seqA`,
     `Papers.arxiv_2104_04875.bounds_of_fermatNumber_dvd_seqA`,
     `Papers.arxiv_2104_04875.fermat_prime_exists_dvd_seqA_bounds`, and
     `Papers.arxiv_2104_04875.fermat_prime_existsUnique_dvd_seqA_bounds` in
     `Papers/arxiv_2104_04875/MainTheorem.lean` include the hypothesis `2 ≤ n`.

## Canonical Carriers

- `Nat.fermatNumber` (`Mathlib.NumberTheory.Fermat`) for Fermat numbers $F_n = 2^{2^n} + 1$.
- `Zsqrtd 2` (`ℤ√2`, `Mathlib.NumberTheory.Zsqrtd.Basic`) for the quadratic ring $\mathbb{Z}[\sqrt{2}]$.
- `LinearRecurrence.lucasV` and `LucasSequence.halfLucasVTwoPow`
  (`PaperLib.Algebra.LinearRecurrence.Lucas`,
  `PaperLib.NumberTheory.LucasLehmer.TwoPowIterates`) for the companion Lucas realization
  $A_{n+1} = V_{2^n}(6, 1)$ and $S_{n+1} = S_n^{(3)}$ (`seqA_succ_eq_lucasV`,
  `seqS_succ_eq_halfLucasVTwoPow`).

## Module Map

- `Papers/arxiv_2104_04875/Preliminaries.lean`: Section 1 — the sequence $(A_n)_{n \ge 1}$
  (`seqA`), strict monotonicity (`seqA_strictMonoOn`), parity (`even_seqA`), companion Lucas bridge
  (`seqA_succ_eq_lucasV`, `seqA_eq_lucasV`), conjugate units $u = 3 + 2\sqrt{2}$ and
  $v = 3 - 2\sqrt{2}$ (`unitU`, `unitV`, `unitU_norm`, `unitV_norm`), Proposition 1.1
  (`seqA_succ_eq_pow_add_pow`, `seqA_eq_pow_add_pow`), congruence modulo $m$ in `ℤ√2`
  (`ZsqrtdModEq`, `zsqrtdModEq_iff_re_im`), and Lemma 1.2 (`unitU_pow_fermat_modEq`,
  `unitV_pow_fermat_modEq`).
- `Papers/arxiv_2104_04875/MainTheorem.lean`: Sections 2–4 — minimal-index set `congruenceSet`,
  $A_{2^n + 1} \equiv 2 \pmod{F_n}$ (`seqA_two_pow_succ_modEq_two`), $\min H \ge 4$
  (`four_le_sInf_congruenceSet`), Theorem 2.3 (`fermat_prime_imp_exists_dvd_seqA`,
  `fermat_prime_imp_contracted`, `fermat_prime_imp_modEq_zero`,
  `fermatLucasDivisibilityHypothesis_iff_seqA`, `fermat_prime_iff_exists_dvd_seqA_of_conjecture`,
  `exists_dvd_seqA_iff_contracted`, `exists_dvd_seqA_iff_modEq_zero`,
  `fermat_prime_iff_contracted_of_conjecture`, `fermat_prime_iff_modEq_zero_of_conjecture`,
  `fermat_not_prime_of_forall_not_dvd_seqA`), Proposition 3.4
  (`fermatNumber_lt_seqA_lt_fermatNumber_succ`, `fermatNumber_seqA_interleave`), unconditional
  necessary bounds $n \le q < 2^n$ (`fermatNumber_le_seqA_iff`, `sInf_fermatNumber_le_seqA`,
  `le_of_fermatNumber_dvd_seqA`, `lt_two_pow_of_fermatNumber_dvd_seqA`,
  `bounds_of_fermatNumber_dvd_seqA`), Lemma 3.5 and index uniqueness
  (`fermat_prime_exists_dvd_seqA_bounds`, `fermat_prime_exists_seqA_modEq_zero_bounds`,
  `fermat_prime_existsUnique_dvd_seqA_bounds`), and Section 4 item 4 (`seqS`,
  `pairwise_coprime_seqS`, `pairwise_coprime_seqS_of_ne`, `natCoprime_seqS_of_ne`,
  `not_dvd_seqS_of_prime_dvd`).
- `Papers/arxiv_2104_04875/Examples.lean`: explicit primality of $F_0, \dots, F_4$, Euler's
  factorization $F_5 = 641 \times 6700417$, unique dividing-index witnesses for $n = 2, 3, 4$,
  compositeness witness for $n = 5$, Section 4 item 1
  (`infinitely_many_primes_of_infinite_fermat_primes`, `infinite_prime_of_infinite_fermat_primes`),
  and compiling boundary witnesses and counterexamples for all items in `## Formalization Notes`.
