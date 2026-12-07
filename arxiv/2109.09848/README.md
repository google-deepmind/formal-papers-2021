# Counting Extensions of Imaginary Quadratic Fields (`arXiv:2109.09848`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexandr Beneš, *"Counting extensions of imaginary quadratic fields"*
(`arXiv:2109.09848v1`).

## Formalization Notes

- **Paper**: Alexandr Beneš, *"Counting extensions of imaginary quadratic fields"*,
  `arXiv:2109.09848v1` (`thesis.tex`), licensed under CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/).

All headline results of `arXiv:2109.09848v1` (Theorems 1 and 44, Theorem 45 in Section 9 for all
imaginary quadratic fields with odd class number, and Theorem 48 in Section 10) hold as stated.
While formalizing the paper in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), seven minor typographical or notational discrepancies were identified in
intermediate statements of `thesis.tex`. In each case, `namespace Papers.arxiv_2109_09848` records
both a concrete counterexample to the literal text and the amended statement used by the downstream
proofs.

---

### 1. Theorem 2 (`thesis.tex:92`, `arXiv:2109.09848v1`) — Residue-unit quotient typo

- **Source text (`thesis.tex:92`)**: writes $\mathcal{U}^{(n)}/\mathcal{U}^{(n+1)} \cong
  \mathcal{U}/\mathfrak{m}$ (alongside $\mathcal{U}/\mathcal{U}^{(n)} \cong
  (\mathcal{O}/\mathfrak{m}^n)^\times$).
- **Mathematical note**: $\mathfrak{m}_A$ is the maximal ideal of the valuation ring $\mathcal{O}_A$
  and is disjoint from the unit group $\mathcal{U}_A = \mathcal{O}_A^\times$ ($0 \in \mathfrak{m}_A
  \setminus \mathcal{U}_A$), so the intended quotient ring is the residue field
  $\mathcal{O}_A / \mathfrak{m}_A$ rather than $\mathcal{U}/\mathfrak{m}$.
- **Lean witness & adjusted formulation**:
  - Disjointness witness: `Papers.arxiv_2109_09848.residueQuotientErratumWitness`
  - Repaired isomorphisms: `Papers.arxiv_2109_09848.unitsEquivZPowersProdGradedZeroProdUnitOne`
    and `Papers.arxiv_2109_09848.unitFiltrationZeroQuotientEquivQuotientUnits`
    ($\mathcal{U}_A / \mathcal{U}_A^{(1)} \cong (\mathcal{O}_A / \mathfrak{m}_A)^\times$, and
    $\mathcal{U}_A^{(n)} / \mathcal{U}_A^{(n+1)} \cong \mathfrak{m}_A^n / \mathfrak{m}_A^{n+1}$ in
    `Papers.arxiv_2109_09848.unitFiltrationGradedSuccEquivQuotient`).

---

### 2. Theorem 3 (`thesis.tex:103, 107`, `arXiv:2109.09848v1`) — Swapped $\exp$ domain/codomain and $\log(1+x)$ series indexing/sign

- **Source text (`thesis.tex:103, 107`)**: writes $\exp : \mathcal{U}^{(n)} \to \mathfrak{m}^n$ for
  $n > \frac{e}{p-1}$, and defines the inverse power series as
  $\log(1 + x) = \sum_{k=0}^{\infty} \frac{(-1)^k x^k}{k}$.
- **Mathematical note**: The $p$-adic exponential maps the additive filtration ideal
  $\mathfrak{m}_A^n$ onto the multiplicative higher unit group $\mathcal{U}_A^{(n)} = 1 +
  \mathfrak{m}_A^n$ (not $\mathcal{U}_A^{(n)} \to \mathfrak{m}_A^n$; for instance $1 \in
  \mathcal{U}_{\mathbb{Q}_3}^{(1)}$ satisfies $\exp(1) \notin 3\mathbb{Z}_3$, indeed the $3$-adic
  series $\sum 1/k!$ does not converge in $\mathbb{Q}_3$). Likewise, the $p$-adic logarithm of
  $1 + x$ starts at $k = 1$ with alternating signs $\sum_{k=1}^{\infty} (-1)^{k-1} \frac{x^k}{k}$
  (starting at $k = 0$ divides by $0$, while the $k \ge 1$ sum
  $\sum_{k=1}^{\infty} (-1)^k \frac{x^k}{k}$ equals $-\log(1 + x)$).
- **Counterexample and formalization**:
  - Counterexamples on $\mathbb{Q}_3$:
    `Papers.arxiv_2109_09848.triadicExpDomainErratumCounterexample` and
    `Papers.arxiv_2109_09848.triadicLogSeriesErratumCounterexample`
  - Repaired isomorphism and power-series identities:
    `Papers.arxiv_2109_09848.deepUnitExpEquiv`,
    `Papers.arxiv_2109_09848.deepUnitExpEquiv_hasSum_exp`,
    `Papers.arxiv_2109_09848.deepUnitExpEquiv_symm_hasSum_log`, and
    `Papers.arxiv_2109_09848.exists_deepUnitExpEquiv_of_charZero`.

---

### 3. Theorem 15 (`thesis.tex:253–255`, `arXiv:2109.09848v1`) — Omitted nontriviality condition $\chi \neq 0$

- **Source text (`thesis.tex:253–255`)**: states that quadratic extensions of an imaginary
  quadratic number field $K$ with odd class number are in bijection with finite sums of local
  characters $\chi = \sum_{\mathfrak{p}} \chi_{\mathfrak{p}}$ such that $\chi_{\mathfrak{p}}(-1) =
  0$ for all primes $\mathfrak{p}$ (if $K \neq \mathbb{Q}(i)$), without stating $\chi \neq 0$.
- **Mathematical note**: Lemma 13 (`thesis.tex:236–238`) requires surjectivity onto
  $\mathbb{Z}/2\mathbb{Z}$, i.e. $\chi \neq 0$; the empty/trivial family $\chi_{\mathfrak{p}} = 1$
  for all $\mathfrak{p}$ fixes all of $C_K$ and corresponds to the degree-$1$ extension $K/K$
  (subtracted as $-\mathfrak{d}_K^{-2s}$ in Theorem 39, `thesis.tex:513, 521`).
- **Counterexample and formalization**:
  - Counterexample on $\mathbb{Q}(\sqrt{-7})$:
    `Papers.arxiv_2109_09848.counterexample_zero_family_no_quadratic_extension`
  - Repaired bijections (imposing $\exists \mathfrak{p},\, \chi_{\mathfrak{p}} \neq 1$, and
    similarly $u_i$-vanishing when $K = \mathbb{Q}(i)$):
    `Papers.arxiv_2109_09848.quadraticExtensionsEquivEvenLocalCharFamilies`,
    `Papers.arxiv_2109_09848.quadraticExtensionsEquivLocalCharFamilies`, and
    `Papers.arxiv_2109_09848.quadraticExtensionsEquivUnitVanishingDual`.

---

### 4. Lemma 28 (`thesis.tex:361`, `arXiv:2109.09848v1`) — Repeated conductor `3` typo in the inert-$2$ case

- **Source text (`thesis.tex:360–362`)**: *"If 2 is inert, there are 7 nontrivial characters, 3 of
  them with local conductor 3 and 4 with local conductor 3."*
- **Mathematical note**: As shown in the paper's own proof (`thesis.tex:366–368`) and used in
  Theorem 32 (`thesis.tex:401`, $g_2(s) = 1 + 3 N(2)^{-2s} + 4 N(2)^{-3s}$), the first group of
  $3$ nontrivial characters has local conductor $2$ and the remaining $4$ have local conductor $3$.
- **Counterexample and formalization**:
  - Counterexample on the unramified quadratic extension of $\mathbb{Q}_2$ (realized via
    $K = \mathbb{Q}(\sqrt{-11})$):
    `Papers.arxiv_2109_09848.inertTwo_conductor_erratum_counterexample`
  - Repaired conductor distribution: `Papers.arxiv_2109_09848.inertTwo_conductor_counts`.

---

### 5. Theorem 38 (`thesis.tex:477, 497–503`, `arXiv:2109.09848v1`) — Swapped definition of the prime set $C$

- **Source text (`thesis.tex:465–477, 497–503`)**: Theorem 36 gives
  $g_-(s)_{\mathfrak{p}} = 1 + N(\mathfrak{p})^{-s}$ when $\mathfrak{p}$ is inert or
  $p \equiv 1 \pmod 4$ (first condition) and $1 - N(\mathfrak{p})^{-s}$ when $\mathfrak{p}$ is not
  inert and $p \equiv 3 \pmod 4$ (second condition). Line 477 writes *"Denote $C$ the set of primes
  satisfying the first condition"*, whereas line 500 writes
  $$f_-(s) = \prod_{\mathfrak{p} \mid 2} g_-(s)_{\mathfrak{p}}
  \prod_{\mathfrak{p} \notin C, \mathfrak{p} \nmid 2} (1 + N(\mathfrak{p})^{-s})
  \prod_{\mathfrak{p} \in C} (1 - N(\mathfrak{p})^{-s}),$$
  matching Section 8 (`thesis.tex:577–579`), where $C$ is explicitly used for the *second*
  condition ($\mathfrak{p} \nmid 2$ not inert with $p \equiv 3 \pmod 4$).
- **Counterexample and formalization**:
  - Counterexample on $K = \mathbb{Q}(\sqrt{-7})$ at $s = 2$ (using the first-condition set in line
    500's product):
    `Papers.arxiv_2109_09848.signedCountingFunction_firstConditionSet_counterexample`
  - Repaired Euler-product split (with `oddSignPrimeSet` equal to the odd primes of $K$ that are
    not inert and lie over $p \equiv 3 \pmod 4$):
    `Papers.arxiv_2109_09848.signedCountingFunction_eq_split_oddSignPrimeSet` and
    `Papers.arxiv_2109_09848.signedCountingFunction_eq_eulerProduct`.

---

### 6. Theorem 40 (`thesis.tex:525–537`, `arXiv:2109.09848v1`) — Omitted non-negativity hypothesis $a_n \ge 0$

- **Source text (`thesis.tex:525–537`)**: states the Delange Tauberian theorem for a Dirichlet
  series $f(s) = \sum_{n \ge 1} a_n n^{-s}$ convergent for $\mathrm{Re}(s) > a > 0$ without
  assuming $a_n \ge 0$.
- **Mathematical note**: Delange's Tauberian theorem requires $a_n \ge 0$ (which holds in every
  application in `thesis.tex`, where $a_n = a_K^{\mathrm{exact}}(n) \ge 0$ counts field
  extensions). Without $a_n \ge 0$, alternating series such as $\sum_{n \ge 1} (-1)^{n-1}
  n^{a-1} n^{-s} = (1 - 2^{a-s})\zeta(s + 1 - a)$ extend holomorphically to all of $\mathbb{C}$
  ($c(s) = 0$) yet have partial sums oscillating by $\Theta(N^{a-1})$, violating
  $o(N^a (\log N)^{b-1})$ whenever $b < 1$ (and for $b = 1$, $a = 1$, Dirichlet polynomial /
  sign-changing examples likewise violate $o(N)$).
- **Counterexample and formalization**:
  - Sign-changing counterexample: `Papers.arxiv_2109_09848.tauberian_sign_changing_counterexample`
    (from `LSeries.exists_not_ikehara_delange_of_sign_changing`)
  - Repaired Tauberian theorems with `0 ≤ a n`:
    `Papers.arxiv_2109_09848.tauberian_ikehara_delange`,
    `Papers.arxiv_2109_09848.tauberian_ikehara_delange_real`, and
    `Papers.arxiv_2109_09848.tauberian_simple_pole_nat`.

---

### 7. Theorem 46 (`thesis.tex:674–684`, `arXiv:2109.09848v1`) — Reuse of symbol $f_0(s)$ for unit-vanishing characters

- **Source text (`thesis.tex:674–684`)**: writes $f_0(s) = \prod_{\mathfrak{p}} g_{\mathfrak{p}}(s)
  = \frac{\zeta_K(s)}{\zeta_K(2s)} \prod_{\mathfrak{p} \mid 2}
  \frac{g_{\mathfrak{p}}(s)}{1 + N(\mathfrak{p})^{-s}}$ for a real quadratic field $K$ with odd
  class number, a unit of norm $-1$, and $2$ unramified, reusing the symbol $f_0(s)$ introduced in
  Theorem 33 (`thesis.tex:412`) for the counting series of *all* continuous characters
  $\mathbb{I}_K^\infty \to \mathbb{Z}/2\mathbb{Z}$.
- **Mathematical note**: As explained in the proof (`thesis.tex:685–688`) and used in the proof of
  Theorem 48 (`thesis.tex:709`, $f_K(s) = \mathfrak{d}_K^{-2s} f_0(s) - \mathfrak{d}_K^{-2s}$),
  Section 10's series counts continuous characters of $\mathbb{I}_K^\infty$ *that vanish on global
  units $\mathcal{O}_K^\times$*. For a real quadratic field, the two real infinite places contribute
  $2^2 = 4$ sign combinations per finite local character family, so Section 7's unconditioned
  series satisfies $f_0^{\text{§7}}(s) = 4 \prod_{\mathfrak{p}} g_{\mathfrak{p}}(s)$, whereas
  imposing $\chi|_{\mathcal{O}_K^\times} = 0$ uniquely pins the two archimedean signs via $-1$
  and the norm-`(-1)` fundamental unit, giving $f_0^{\mathrm{unit}}(s) = \prod_{\mathfrak{p}}
  g_{\mathfrak{p}}(s)$.
- **Counterexample and formalization**:
  - Counterexample on $K = \mathbb{Q}(\sqrt{5})$ at $s = 2$:
    `Papers.arxiv_2109_09848.real_quadratic_unconditioned_f0_counterexample`
  - Repaired unit-vanishing counting series and quadratic-extension series:
    `Papers.arxiv_2109_09848.unitVanishingCountingFunction_eq_eulerProduct`,
    `Papers.arxiv_2109_09848.unitVanishingCountingFunction_eq_dedekindZeta_div`, and
    `Papers.arxiv_2109_09848.countingFunction_real_quadratic_eq`.

## Source & Attribution

- **Title**: *Counting extensions of imaginary quadratic fields*
- **Author(s)**: Alexandr Beneš
- **Copyright**: Copyright © 2021 Alexandr Beneš (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.09848 (`arXiv:2109.09848v1`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Verification Scope

Let $K$ be a quadratic number field and let $a_K(n)$ denote the number of quadratic extensions
$L/K$ (up to $K$-isomorphism) whose absolute discriminant over $\mathbb{Q}$ satisfies
$|\mathrm{disc}(L)| \le n$. Using global class field theory on the idèle class group $C_K$,
higher-ramification unit filtrations of $p$-adic and dyadic completions, explicit local Artin
conductor counts above odd primes and above $2$ (split, inert, and ramified), Euler-product
factorizations via Dedekind zeta and quadratic/octic Dirichlet $L$-functions, and the
Wiener–Ikehara / Delange Tauberian theorem at a simple pole, Beneš proves:

1. **Main Imaginary Quadratic Theorem (Theorems 1 and 44, `thesis.tex:57–67, 621–631`)**: for
   $K = \mathbb{Q}(\sqrt{-p})$ with $p > 3$ prime and $p \equiv 3 \pmod 4$,
   $$a_K(n) = C n + o(n), \qquad
   C = \frac{\mathfrak{d}_K^{-5/2} \pi h_K}{2 \zeta_K(2)}
   \prod_{\mathfrak{p} \mid 2} \frac{g_{\mathfrak{p}}(1)}{1 + N(\mathfrak{p})^{-1}}.$$
2. **All Odd-Class-Number Imaginary Quadratic Fields (Theorem 45, `thesis.tex:638–657`)**: for
   every imaginary quadratic field $K$ with odd class number (including $\mathbb{Q}(i)$,
   $\mathbb{Q}(\sqrt{-2})$, and $\mathbb{Q}(\sqrt{-3})$),
   $$a_K(n) = C n + o(n), \qquad
   C = \frac{\mathfrak{d}_K^{-5/2} \pi h_K}{w_K \zeta_K(2)}
   \prod_{\mathfrak{p} \mid 2} \frac{g_{\mathfrak{p}}(1)}{1 + N(\mathfrak{p})^{-1}},$$
   with explicit dyadic local factors $g_{\mathfrak{p}}(s)$ in the split, inert, and ramified
   cases.
3. **Real Quadratic Analogue (Theorem 48, `thesis.tex:697–707`)**: for
   $K = \mathbb{Q}(\sqrt{p})$ with $p \equiv 1 \pmod 4$ prime and fundamental unit
   $\varepsilon > 1$,
   $$a_K(n) = C n + o(n), \qquad
   C = \frac{2 \mathfrak{d}_K^{-5/2} \log \varepsilon \cdot h_K}{\zeta_K(2)}
   \prod_{\mathfrak{p} \mid 2} \frac{g_{\mathfrak{p}}(1)}{1 + N(\mathfrak{p})^{-1}}.$$

All definitions, lemmas, and theorems in `Papers/arxiv_2109_09848/` and the companion Tauberian
module `PaperLib.NumberTheory.LSeries.IkeharaDelange` are proved in Lean 4 under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). Several minor repairable typographical and
notational discrepancies in intermediate statements of `thesis.tex` are documented together with
formal counterexamples and adjusted formulations in `## Formalization Notes`; all main theorems of
`arXiv:2109.09848v1` hold as stated.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2109_09848.lean` | Umbrella re-exporting all 14 modules in `namespace Papers.arxiv_2109_09848` |
| `Papers/arxiv_2109_09848/Defs.lean` | Canonical idèle, Artin-conductor, quadratic-extension, counting-series, local-factor, and Dirichlet-character definitions |
| `Papers/arxiv_2109_09848/LocalUnits.lean` | Sections 2–3 (`thesis.tex:86–148`): unit filtrations, $p$-adic $\exp$/$\log$, structure of $A^\times$ and $\mathcal{O}_A^\times$, local completion invariants, unramified local extensions |
| `Papers/arxiv_2109_09848/IdelesExtensions.lean` | Sections 4–5 (`thesis.tex:149–255`): integral idèles, exact sequence with $\mathrm{Cl}_K$, global Artin map, odd-class-number character dualities, quadratic-extension bijections |
| `Papers/arxiv_2109_09848/ConductorsDiscriminant.lean` | Section 6 (`thesis.tex:256–300`): finiteness and additivity of local Artin conductors, conductor–discriminant formula (Theorem 19), relative discriminant in towers (Theorem 20) |
| `Papers/arxiv_2109_09848/OddPrimeCharacters.lean` | Sections 6–7 (`thesis.tex:302–331, 391–396, 462–476`): odd-prime unit structure (Lemma 21), quadratic characters and conductors (Lemma 23), non-ramification of $2$ (Theorem 24), odd-prime local factors (Theorem 31) |
| `Papers/arxiv_2109_09848/UnramifiedTwoFields.lean` | Section 6 (`thesis.tex:332–356`): split and inert dyadic completions (Lemma 25) and explicit quotient unit groups modulo $4$ and $8$ (Lemmas 26–27) |
| `Papers/arxiv_2109_09848/UnramifiedTwoCharacters.lean` | Sections 6–7 (`thesis.tex:359–368, 398–407, 479–495`): character conductor distributions above unramified $2$ (Lemma 28) and dyadic local factors $g_2(s)$ (Theorem 32) and $g_-(s)_2$ (Theorem 37) |
| `Papers/arxiv_2109_09848/RamifiedTwoLocalFactor.lean` | Section 9 (`thesis.tex:654–664`): 2-torsion quotient of $\mathcal{O}_A^\times / \mathcal{U}_A^{(5)}$ for ramified quadratic extensions of $\mathbb{Q}_2$ and the ramified local factor $g_{\mathfrak{p}}(s) = 1 + 2^{-2s} + 2 \cdot 2^{-4s} + 4 \cdot 2^{-5s}$ |
| `Papers/arxiv_2109_09848/LocalCharEuler.lean` | Section 7 (`thesis.tex:411–451`): general weighted local-character Euler product engine, Theorem 33, and Theorem 34 (Dedekind-zeta factorization and meromorphic continuation of $f_0(s)$) |
| `Papers/arxiv_2109_09848/CountingFunctions.lean` | Section 7 (`thesis.tex:497–522`): Euler product for $f_-(s)$ (Theorem 38) and unit-twisted $f_{u_0}(s)$, identity $f_K(s) = \frac{1}{2} \mathfrak{d}_K^{-2s}(f_0(s) + f_-(s)) - \mathfrak{d}_K^{-2s}$ (Theorem 39) |
| `Papers/arxiv_2109_09848/TauberianResidue.lean` | Sections 8 & 10 (`thesis.tex:525–552, 613–618, 690–695`): Wiener–Ikehara / Delange Tauberian theorems (Theorem 40), Dedekind zeta residue formula (Theorem 41), genus-theoretic classifications of odd-class-number quadratic fields (Theorems 43 and 47) |
| `Papers/arxiv_2109_09848/ImaginaryAsymptotics.lean` | Section 8 (`thesis.tex:555–611`): positivity of $\zeta_K(2)$, Tauberian assembly, Dirichlet character $\chi_4 \chi_K$, and Theorem 42 ($L$-function factorization and analytic continuation of $f_-(s)$) |
| `Papers/arxiv_2109_09848/SpecialCases.lean` | Introduction, Section 8, and Section 9 (`thesis.tex:57–67, 621–670`): Gaussian field $L(\chi_{-8}, s) L(\chi_8, s)$ continuation, Section 9 Special Cases theorem (Theorem 45) for all odd-class-number imaginary quadratic fields, and Theorems 1 & 44 |
| `Papers/arxiv_2109_09848/RealQuadratic.lean` | Section 10 (`thesis.tex:671–710`): real infinite-place sign characters, unit-vanishing character bijection under a norm-`(-1)` unit, Section 10 counting-function theorem (Theorem 46), and Theorem 48 |
| `PaperLib/NumberTheory/LSeries/IkeharaDelange.lean` | Paper-independent Wiener–Ikehara and Delange real-exponent Tauberian theorem (`LSeries.ikehara_delange`, `LSeries.ikehara_delange_isLittleO`, `LSeries.ikehara_delange_simple_pole_nat`) |

## Source-to-Lean Correspondence (`thesis.tex`)

All Lean declarations below live in `namespace Papers.arxiv_2109_09848`.

| Section | Source Item (`thesis.tex`) | Lean Declaration(s) |
|:--- |:--- |:--- |
| Intro | Theorem 1 (L57–67) | `quadExtCountLE_asymptotic_main`, `quadExtCountLE_asymptotic_main_quadraticAlgebra` |
| §2 | Theorem 2 (L88–95) | `unitsEquivProdUnitZero`, `unitsEquivZPowersProdGradedZeroProdUnitOne`, `unitFiltrationZeroQuotientEquivQuotientUnits`, `unitFiltrationGradedSuccEquivQuotient` (see `## Formalization Notes` for `residueQuotientErratumWitness`) |
| §2 | Theorem 3 (L100–110) | `deepUnitExpEquiv`, `deepUnitExpEquiv_hasSum_exp`, `deepUnitExpEquiv_symm_hasSum_log`, `exists_deepUnitExpEquiv_of_charZero` (see `## Formalization Notes` for `triadicExpDomainErratumCounterexample`, `triadicLogSeriesErratumCounterexample`) |
| §2 | Theorem 4 (L115–123) | `unitFiltrationOneStructure`, `integerUnitsStructure`, `unitsStructure` |
| §3 | Definition 5 (ramified / unramified / totally ramified, L133–135) | `localExtensionInvariants` (using `Valued.ramificationIdx`, `Valued.inertiaDeg`, `Algebra.IsUnramifiedAt`) |
| §3 | Theorem 6 (L136–138) | `tensorProductEquivPiAdicCompletion`, `localCompletion_inertiaDegree_eq`, `localCompletion_ramificationIndex_eq`, `localCompletion_extension_properties` |
| §3 | Theorem 7 (L142–145) | `unramifiedResidueCorrespondence`, `unramifiedExtension_equiv_adjoinRoot_of_monic_lift`, `unramifiedExtension_equiv_adjoinRoot_lift` |
| §4 | Definition 8 (group of idèles $\mathbb{I}_K$, $\mathbb{I}_K^\infty$, $C_K$, L152–157) | `integralIdeles`, `integralIdeleClassSubgroup`, `principalIntegralIdeles` (on `NumberField.IdeleGroup` and `NumberField.IdeleClassGroup`) |
| §4 | Theorem 9 (idèle exact sequence with $\mathrm{Cl}_K$, L167–175) | `ideleClassToClassGroup_surjective`, `ker_ideleClassToClassGroup`, `ideleClassQuotEquivClassGroup` |
| §4 | Theorem 10 (Artin reciprocity, L183–190) | `globalAbsoluteArtinHom`, `continuous_globalAbsoluteArtinHom`, `surjective_globalAbsoluteArtinHom`, `ker_globalAbsoluteArtinHom`, `ideleClassQuotConnectedEquivAbelianization` |
| §5 | Theorem 11 ($\mathrm{Hom}_c(C_K, \mathbb{Z}/2\mathbb{Z}) \cong \mathrm{Hom}_c(\mathbb{I}_K^\infty K^\times / K^\times, \mathbb{Z}/2\mathbb{Z})$, L203–205) | `ideleClassDualEquivIntegralClassDual` |
| §5 | Theorem 12 ($\mathrm{Hom}_c(C_K, \mathbb{Z}/2\mathbb{Z}) \cong \{\chi : \mathbb{I}_K^\infty \to \mathbb{Z}/2\mathbb{Z} \mid \chi|_{\mathcal{O}_K^\times} = 0\}$, L227–229) | `ideleClassDualEquivIntegralIdelesQuotDual`, `integralIdelesQuotDualEquivVanishing`, `quadraticExtensionsEquivUnitVanishingDual` |
| §5 | Lemma 13 (L236–238) | `quadraticExtensionsEquivDual`, `continuousZModDualNeZeroEquivSurjective` |
| §5 | Lemma 14 (L244–246) | `integralIdeleDualEquivLocalChars`, `finite_support_localComponent`, `integralIdeleChar_eq_finprod_localComponent` |
| §5 | Theorem 15 (L253–255) | `quadraticExtensionsEquivEvenLocalCharFamilies`, `quadraticExtensionsEquivLocalCharFamilies` (see `## Formalization Notes` for `counterexample_zero_family_no_quadratic_extension`) |
| §6 | Definition 16 (local Artin conductor, L258–260) | `localArtinConductor`, `galoisCharConductor`, `integralIdeleConductor` |
| §6 | Lemma 17 (L263–265) | `localArtinConductor_le_iff_zmod`, `continuous_unitFiltration_monoidHom_zmod`, `finite_unitFiltration_monoidHom_zmod` |
| §6 | Theorem 18 (L270–272) | `integralIdeleConductor_eq_finprod`, `absIntegralIdeleConductor_eq_finprod`, `integralIdeleConductor_sum_localUnitToDual`, `absIntegralIdeleConductor_sum_localUnitToDual` |
| §6 | Theorem 19 (L280–286) | `relDiscr_eq_finprod_galoisCharConductor`, `relDiscr_eq_galoisCharConductor_of_finrank_eq_two`, `relDiscr_eq_integralIdeleConductor_quadExt` |
| §6 | Theorem 20 (L291–297) | `relDiscr_tower_formula`, `natAbs_discr_eq_absNorm_relDiscr_mul`, `quadExtAbsDiscr_eq_absIntegralIdeleConductor_mul` |
| §6 | Lemma 21 (L302–304) | `unitFiltrationZero_structure_of_liesOver`, `unitFiltrationZero_structure_quadratic_odd` |
| §6 | Lemma 22 (characters at primes not above $2$, L309–311) | `natCard_unitFiltrationZero_hom_zmodTwo_of_notMem_two`, `existsUnique_nontrivial_char_of_notMem_two`, `isEvenLocalChar_nontrivial_iff_of_finrank_eq_two` |
| §6 | Lemma 23 (L316–318) | `localArtinConductor_one`, `localArtinConductor_eq_one_of_notMem_two` |
| §6 | Theorem 24 ($2$ unramified outside $\mathbb{Q}(i), \mathbb{Q}(\sqrt{-2})$, L324–326) | `two_notMem_ramifiedPrimes_of_isTotallyComplex_of_odd_classNumber`, `isUnramifiedIn_two_of_isTotallyComplex_of_odd_classNumber`, `two_notMem_ramifiedPrimes_of_not_algEquiv` |
| §6 | Lemma 25 (L332–335) | `localfield_split_two`, `localfield_inert_two` |
| §6 | Lemma 26 (L344–346) | `multiFourEquiv` |
| §6 | Lemma 27 (L351–353) | `multiEightEquiv` |
| §6 | Lemma 28 (L359–362) | `splitTwo_conductor_counts`, `inertTwo_conductor_counts` (see `## Formalization Notes` for `inertTwo_conductor_erratum_counterexample`) |
| §7 | Definition 29 (counting function $f_K(s)$, L372–378) | `QuadraticExtensions`, `quadExtAbsDiscr`, `quadExtCountExact`, `quadExtCountLE`, `countingFunction` |
| §7 | Definition 30 (local factor $g_{\mathfrak{p}}(s)$, L383–389) | `localFactor` |
| §7 | Theorem 31 (L391–396) | `localFactor_of_notMem_two` |
| §7 | Theorem 32 (L398–407) | `localFactor_inert_two`, `localFactor_split_two` |
| §7 | Theorem 33 (L411–417) | `simplifiedCountingFunction`, `simplifiedCountingFunction_summable`, `simplifiedCountingFunction_hasProd`, `simplifiedCountingFunction_eq_eulerProduct`, `simplifiedCountingFunction_eq_two_mul_odd` |
| §7 | Theorem 34 (L435–441) | `simplifiedCountingFunction_eq_dedekindZeta_div`, `simplifiedCountingCont`, `analyticOnNhd_simplifiedCountingCont`, `simplifiedCountingCont_eq_pole_add_analytic` |
| §7 | Definition 35 (odd local factor $g_-(s)_{\mathfrak{p}}$, L454–460) | `oddLocalFactor`, `localCharParitySign` |
| §7 | Theorem 36 (odd local factor for $\mathfrak{p} \nmid 2$, L462–472) | `oddLocalFactor_of_liesOver_odd` |
| §7 | Theorem 37 (odd local factor above $2$, L479–488) | `oddLocalFactor_inert_two`, `oddLocalFactor_split_two` |
| §7 | Theorem 38 (Euler product for $f_-(s)$, L497–503) | `signedCountingFunction`, `signedCountingFunction_summable`, `signedCountingFunction_hasProd`, `signedCountingFunction_eq_eulerProduct`, `signedCountingFunction_eq_split_oddSignPrimeSet` (see `## Formalization Notes` for `signedCountingFunction_firstConditionSet_counterexample`) |
| §7 | Theorem 39 (formula for $f_K(s)$, L510–516) | `countingFunction_eq_of_isTotallyComplex_of_odd_classNumber`, `countingFunction_eq_of_unitSignGenerator` |
| §8 | Theorem 40 (L525–537) | `tauberian_ikehara_delange`, `tauberian_ikehara_delange_real`, `tauberian_simple_pole_nat` (see `## Formalization Notes` for `tauberian_sign_changing_counterexample`) |
| §8 | Theorem 41 (L542–549) | `dedekindZeta_residue_formula`, `tendsto_sub_one_mul_dedekindZetaC`, `dedekindZeta_residue_imaginary_quadratic`, `dedekindZeta_residue_real_quadratic` |
| §8 | Theorem 42 (L600–608) | `signedCountingFunction_eq_LFunction_mul`, `signedCountingCont`, `signedCountingCont_eq_signedCountingFunction`, `analyticOnNhd_signedCountingCont` |
| §8 | Theorem 43 (odd-class-number imaginary quadratic classification, L613–615) | `imaginary_quadratic_odd_classNumber_classification`, `imaginary_quadratic_odd_classNumber_of_prime_discr` |
| §8 | Theorem 44 (L621–631) | `quadExtCountLE_asymptotic_main`, `quadExtCountLE_asymptotic_main_quadraticAlgebra` |
| §9 | Theorem 45 (all odd-class-number imaginary quadratic fields, L638–657) | `quadExtCountLE_asymptotic_imaginary_odd_classNumber`, `localFactor_dyadic_cases`, `localFactor_of_ramified_two`, `gaussian_unitSignedCountingFunction_eq_LFunction_mul` |
| §10 | Theorem 46 (real quadratic counting function, L674–684) | `unitVanishingToLocalChars`, `bijective_unitVanishingToLocalChars`, `unitVanishingCountingFunction_eq_eulerProduct`, `unitVanishingCountingFunction_eq_dedekindZeta_div`, `countingFunction_real_quadratic_eq` (see `## Formalization Notes` for `real_quadratic_unconditioned_f0_counterexample`) |
| §10 | Theorem 47 (real quadratic odd-class-number classification, L690–692) | `real_quadratic_odd_classNumber_norm_neg_one_two_unramified_iff`, `real_quadratic_algEquiv_of_odd_classNumber_norm_neg_one_two_unramified` |
| §10 | Theorem 48 (L697–707) | `quadExtCountLE_asymptotic_mainreal`, `quadExtCountLE_asymptotic_mainreal_quadraticAlgebra`, `exists_fundamental_unit_gt_one_of_isTotallyReal` |
