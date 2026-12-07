# A Note on Carmichael Numbers in Residue Classes (`arXiv:2101.09906v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Carl Pomerance, *"A note on Carmichael numbers in residue classes"*,
`arXiv:2101.09906v1` (`math.NT`, 2021). All definitions, intermediate constructions, sieve and
group-subproduct lemmas, background sharpness results, and Matomäki's Theorem M are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`);
Pomerance's main theorem (Theorem 1) and Wright's Theorem W additionally rely on one peer-reviewed
published external literature megatheorem in `PaperLib` (`Nat.alfordGranvillePomerance_primesMod`).

## Axioms

This formalization uses standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together
with one registered external literature megatheorem in `PaperLib`:

- **`Nat.alfordGranvillePomerance_primesMod`**
  (`PaperLib/NumberTheory/CarmichaelNumber/ExceptionalModuliPillar.lean`) — W. R. Alford,
  A. Granville, and C. Pomerance, *"There are infinitely many Carmichael numbers"*, *Ann. of
  Math.* (2) **139** (1994), no. 3, 703–722, Theorem 2.1 and equation (0.3): exceptional-modulus
  prime lower bound $\pi(z; n, b) > \pi(\lfloor z \rfloor_+) / (2\varphi(n))$ for $0 < B < 5 / 12$,
  $n \le x^B$ avoiding at most $D$ exceptional divisors exceeding $\log x$, and $z \ge n x^{1 - B}$.
  Used to prove Pomerance's main theorem (Theorem 1) and Wright's Theorem W.

Matomäki's background Theorem M (`Nat.matomaki_carmichaelCountMod_quadraticResidue` in
`PaperLib/NumberTheory/CarmichaelNumber/QuadraticResiduePillar.lean`) is proved unconditionally
under standard Lean axioms in `PaperLib` and introduces no extra axioms.

## Formalization Notes

Pomerance's main result (Theorem 1, `main.tex:94-99`) is mathematically sound and proved in full in
`Papers.arxiv_2101_09906.exists_carmichaelCountMod_ge_rpow_one_div_six_log_log_log`. Below we
record two local formalization notes encountered when translating `main.tex` (`arXiv:2101.09906v1`)
into Lean 4, each verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Prime-Cutoff Threshold in Section 2 (`main.tex:188-206`, `arXiv:2101.09906v1`)

- **Source passage**: With $0 < B < 5 / 12$ and $x = M^{1 / B} \prod_{q \in \mathcal{Q}_0} q^{1 / B}$
  (`main.tex:160-165`, Equation (3)), the Alford–Granville–Pomerance lower bound (`main.tex:166-174`)
  applies to a modulus $n \le x^B$ and prime cutoff $z$ satisfying $z \ge n x^{1 - B}$. After gluing
  congruences to modulus $n = ML \le x^B$ (`main.tex:201-202`), `main.tex:188-206` counts primes
  with cutoff $p \le d x^{1 - B}$ for each divisor $d \mid L$.
- **Comparison under standard Lean axioms**: Because $M \ge 2$ and $d \mid L$ imply $d \le L < ML$,
  the cutoff $z = d x^{1 - B}$ satisfies $d x^{1 - B} < ML x^{1 - B}$ for every $d \mid L$; at
  $d = 1$ with $B \in (5 / 17, 5 / 12)$, $1 \cdot x^{1 - B}$ also lies below $ML (x')^{1 - B'}$ for
  every rescaled pair $(x', B')$ with $B' \in (0, 5 / 12)$ and $ML \le (x')^{B'}$. This comparison is
  formalized under standard Lean axioms in
  `Papers.arxiv_2101_09906.pomeranceScaleX_cutoff_obstruction` (`CutoffAndSieve.lean`), with joint
  hypothesis non-vacuity verified in
  `Papers.arxiv_2101_09906.pomeranceScaleX_cutoff_standing_hypotheses_inhabited`
  (`MainTheorem.lean`).
- **Resolution preserving Theorem 1**: Restricting to the divisor layer $\omega(d) = m$
  maximizing $\binom{\omega(L)}{m} 2^m \ge 3^{\omega(L)} / (\omega(L) + 1)$ ensures every such
  divisor $d \mid L$ satisfies $y^m \le d \le y^m (\log y)^{2 m}$. Setting
  $Y := ML x^{1 - B} / y^m$ and $Z := (\log y)^{2 m} ML x^{1 - B}$ gives both
  $d Y \ge ML x^{1 - B}$ (meeting the Alford–Granville–Pomerance cutoff hypothesis uniformly) and
  $p \le d Y \le Z \le x^{1 + \varepsilon}$ while keeping $(p - 1) / d \le Y$ so the factor $Y$
  cancels in pigeonholing over $k \in \{1, \dots, \lfloor Y \rfloor_+\}$. This is formalized in
  `Papers.arxiv_2101_09906.exists_pomerance_primePool` (`PrimePoolConstruction.lean`) and yields
  the unmodified main theorem $C_{a, M}(X) \ge X^{1 / (6 \log\log\log X)}$ in
  `Papers.arxiv_2101_09906.exists_carmichaelCountMod_ge_rpow_one_div_six_log_log_log`.

### 2. Introductory Summary of Non-Coprime Progressions (`main.tex:111-113`, `arXiv:2101.09906v1`)

- **Source passage**: In the introductory discussion of non-coprime progressions, `main.tex:111-113`
  remarks that Banks and Pomerance (2010) conjectured infinitely many Carmichael numbers
  $n \equiv a \pmod M$ whenever $\gcd(g, 2\varphi(g)) = 1$ for $g = \gcd(a, M)$.
- **Formalization note**: While $\gcd(g, 2\varphi(g)) = 1$ is necessary
  (`PaperLib.Nat.coprime_gcd_two_mul_totient_of_isCarmichael_of_modEq`), when $M$ is not odd cyclic one also
  needs local Korselt compatibility with $M$: for $(a, M) = (15, 20)$, $g = 5$ satisfies
  $\gcd(5, 2\varphi(5)) = \gcd(5, 8) = 1$, yet $5 \mid n$ forces $4 = (5 - 1) \mid (n - 1)$,
  incompatible with $n \equiv 15 \equiv 3 \pmod 4$. This observation is proved under standard Lean
  axioms in `Papers.arxiv_2101_09906.banksPomerance_common_divisor_obstruction_15_20`
  (`MainTheorem.lean`), and the odd-cyclic progression conjecture ($\gcd(M, 2\varphi(M)) = 1$) is
  recorded as `PaperLib.Nat.BanksPomeranceConjecture` in
  `PaperLib/NumberTheory/CarmichaelNumber/Progression.lean`.

## Source & Attribution

- **Title**: *A note on Carmichael numbers in residue classes*
- **Author(s)**: Carl Pomerance
- **Copyright**: Copyright © 2021 Carl Pomerance (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.09906 (`arXiv:2101.09906v1`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Main Declarations

For integers $a, M \in \mathbb{N}$ and real cutoff $X \in \mathbb{R}$, let
$$C_{a, M}(X) = \#\{1 \le n \le \lfloor X \rfloor_+ : n \text{ is Carmichael},\; n \equiv a \pmod M\},$$
formalized as `PaperLib.Nat.carmichaelCountMod a M X` on `Mathlib`'s canonical predicate `Nat.IsCarmichael`.

| Source item (`main.tex`, `arXiv:2101.09906v1`) | Lean 4 declaration(s) | Axiom footprint |
|:--- |:--- |:--- |
| Fermat congruence & least Carmichael $561$ (`main.tex:58-60, 119-121`) | `Papers.arxiv_2101_09906.isCarmichael_iff_composite_and_forall_int_pow_modEq`, `Papers.arxiv_2101_09906.least_carmichael_561` | Standard Lean axioms |
| **Theorem M** (`main.tex:76-80`, Matomäki) | `Papers.arxiv_2101_09906.matomaki_exists_carmichaelCountMod_ge_rpow_one_fifth` | Standard Lean axioms |
| **Theorem W** (`main.tex:82-87`, Wright) | `Papers.arxiv_2101_09906.wright_exists_carmichaelCountMod_ge_rpow_div_log_log_log_sq` | Standard Lean axioms + `Nat.alfordGranvillePomerance_primesMod` |
| **Theorem 1** (`main.tex:94-99`, main theorem) | `Papers.arxiv_2101_09906.exists_carmichaelCountMod_ge_rpow_one_div_six_log_log_log`, `Papers.arxiv_2101_09906.carmichaelCountMod_ge_rpow_one_div_six_log_log_log`, `Papers.arxiv_2101_09906.infinite_isCarmichael_and_modEq`, `Papers.arxiv_2101_09906.main_theorem_quadratic_nonresidue_witness` | Standard Lean axioms + `Nat.alfordGranvillePomerance_primesMod` |
| Equations `(1)`–`(4)`: $\mathcal{Q}_0$, Brun sieve, scale $x$, pruned $L$ (`main.tex:130-186, 266, 298`) | `Papers.arxiv_2101_09906.auxModulus`, `Papers.arxiv_2101_09906.shiftedPrimesQ0`, `Papers.arxiv_2101_09906.pomeranceScaleX`, `Papers.arxiv_2101_09906.card_primes_maxPrimeFac_gt_le`, `Papers.arxiv_2101_09906.exists_shiftedPrimesQ0_and_pruned_bounds`, `Papers.arxiv_2101_09906.carmichael_prod_le_rpow_primeCounting`, `Papers.arxiv_2101_09906.even_carmichael_and_coprime_half_totient` | Standard Lean axioms |
| Brun–Titchmarsh bad-primes bound & Equation `(5)` prime pool $\mathcal{P}$ (`main.tex:188-250`) | `Papers.arxiv_2101_09906.card_gluedQRPrimes_filter_dvd_sub_one_div_le` (standard Lean axioms), `Papers.arxiv_2101_09906.exists_pomerance_primePool` | Standard Lean axioms (+ AGP for `exists_pomerance_primePool`) |
| Equation `(6)`: subgroup $G \le (\mathbb{Z}/(kML)\mathbb{Z})^\times$, Baker–Schmidt & subproduct count (`main.tex:251-328`) | `Papers.arxiv_2101_09906.modUnitSubgroup`, `Papers.arxiv_2101_09906.bakerSchmidtBound_modUnitSubgroup_le_real`, `Papers.arxiv_2101_09906.davenportConstant_modUnitSubgroup_le_real`, `Papers.arxiv_2101_09906.carmichaelCountMod_ge_of_primePool` | Standard Lean axioms |

## Module Structure

- **`Papers/arxiv_2101_09906/ShiftedPrimes.lean`**: Auxiliary modulus $\mu = \varphi(4M)$, smooth shifted-prime set $\mathcal{Q}_0(M, y)$, scale $x = (M \prod_{q \in \mathcal{Q}_0} q)^{1 / B}$, unconditional Brun–Selberg two-step sieve bound on rough shifted primes, Siegel–Walfisz asymptotics, and $\lambda(L) \le (y (\log y)^2)^{\pi(y)}$.
- **`Papers/arxiv_2101_09906/GroupSubproduct.lean`**: Modular unit subgroup $G \le (\mathbb{Z}/(kML)\mathbb{Z})^\times$ of residues congruent to $1 \pmod k$, exponent and Davenport/Baker–Schmidt bounds, and the subgroup-subproduct reduction from a prime pool $\mathcal{P}$ to $C_{a, M}(Z^t)$.
- **`Papers/arxiv_2101_09906/CutoffAndSieve.lean`**: Prime-cutoff threshold comparison on `pomeranceScaleX` and unconditional Brun–Titchmarsh bound for primes $p$ with $q \mid (p - 1) / d$.
- **`Papers/arxiv_2101_09906/PrimePoolConstruction.lean`**: Fixed-$\omega(d)$ prime pool construction yielding $k \ge 1$ coprime to $L$ and $\mathcal{P}$ with $|\mathcal{P}| \ge (3 / 2)^{\omega(L)} / (12 (\omega(L) + 1) \varphi(M) \log x)$ and $Z \le x^{1 + \varepsilon}$.
- **`Papers/arxiv_2101_09906/MainTheorem.lean`**: Introductory Fermat-congruence equivalence and least Carmichael number $561$, quantitative evaluation at $y = (\log\log X) / 3$ and $t = \lfloor \log X / \log Z \rfloor_+$ proving Pomerance's Theorem 1 for all $X \ge X_0(M)$, non-vacuity witness at $(a, M) = (3, 4)$, Wright's Theorem W, and Matomäki's Theorem M.
- **Companion `PaperLib` modules**:
  - `PaperLib/NumberTheory/CarmichaelNumber/Progression.lean`: Carmichael progression counting API, Korselt subset-product criterion, binary-entropy bounds, Banks–Pomerance progression conjecture, and `PaperLib.Nat.HasExceptionalModulusPrimes`.
  - `PaperLib/NumberTheory/CarmichaelNumber/SubgroupSubproduct.lean`: Full proof under standard Lean axioms of the Baker–Schmidt subgroup representation theorem via finite Fourier analysis on Pontryagin duals, Davenport bound, and binomial subproduct counting theorem.
  - `PaperLib/NumberTheory/CarmichaelNumber/ExceptionalModuliPillar.lean`: Coprime prime-puncture avoidance, glued quadratic-residue CRT counting, and `Nat.alfordGranvillePomerance_primesMod`.
  - `PaperLib/NumberTheory/CarmichaelNumber/QuadraticResiduePillar.lean`: Coprime square lifting, progression sharpness counterexamples, and unconditional proof of `Nat.matomaki_carmichaelCountMod_quadraticResidue` under standard Lean axioms.

See `## Formalization Notes` for formalization notes on two local statement details in `main.tex`.
