# Parity Alternating Permutations Starting with an Odd Integer

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Frether Getachew Kebede** and **Fanja Rakotondrajao**, *"Parity alternating permutations starting with an odd integer"*, `arXiv:2101.09125v1` (`arXiv:2101.09125`).

## Formalization Notes

The notes below record minor typographical and domain discrepancies observed in the compiled source of Frether Getachew Kebede and Fanja Rakotondrajao, *"Parity alternating permutations starting with an odd integer"*, `arXiv:2101.09125v1` (`main.tex`), together with the corresponding Lean 4 counterexamples and amended statements proved under standard Lean axioms inside `namespace Papers.arxiv_2101_09125`.

### 1. Initial Value $d_0$ Alongside Equation (2) (``, `main.tex` lines 118–120)

- **Source text**: Equation (2) (``, `main.tex` line 119) states
  $$d_n = n\, d_{n-1} + (-1)^n, \quad d_0 = 0$$
  for $n \ge 1$.
- **Mathematical note**: By convention and definition of derangements on the empty set, $d_0 = |D_0| = 1$ (as used in Equation (1) `` on line 107, Table 2 on line 135, and Theorem 3.2 on line 393). With $d_0 = 0$, the $n = 1$ instance of $d_n = n\,d_{n-1} + (-1)^n$ would give $d_1 = -1 \ne 0$, whereas $d_0 = 1$ gives $d_1 = 1 \cdot 1 - 1 = 0$.
- **Lean declarations** ([`DerangementBijections.lean`](Papers/arxiv_2101_09125/DerangementBijections.lean)):
  - Counterexample to $d_0 = 0$: `numDerangements_zero_ne_zero` (`numDerangements 0 ≠ 0`).
  - Repaired recurrence for all $n \ge 1$: `numDerangements_rec_one`.

### 2. Sign of $\cos^{-1}(1 - x^2/2)$ on $(-2, 0)$ in Theorem 2.2 (``, `main.tex` lines 196–201), Corollary 2.5 (``, lines 301–307), and Table 1 (``, lines 95, 98–99)

- **Source text**: Theorem 2.2 states that the exponential generating function $P(x) = \sum_{n \ge 0} p_n \frac{x^n}{n!}$ has the closed form
  $$P(x) = \frac{2}{2 - x} + \frac{\cos^{-1}(1 - x^2/2)}{(2 - x)\sqrt{1 - x^2/4}},$$
  and Corollary 2.5 and Table 1 express $P^e(x)$ and $P^o(x)$ in terms of $P(x)$.
- **Mathematical note**: In the proof of Theorem 2.2 (`main.tex` line 213), the even and odd subseries $P_0(x)$ and $P_1(x)$ are derived in terms of $\sin^{-1}(x/2)$, whose sum is
  $$P(x) = \frac{2}{2 - x} + \frac{2\sin^{-1}(x/2)}{(2 - x)\sqrt{1 - x^2/4}}$$
  across the entire interval of convergence $(-2, 2)$. Because the principal branch satisfies $\cos^{-1}(1 - x^2/2) = 2\sin^{-1}(|x|/2)$ for $|x| \le 2$, the $\cos^{-1}(1 - x^2/2)$ expression agrees with $P(x)$ for $0 \le x < 2$ but differs on $(-2, 0)$: at $x = -1$, $P(-1) = \frac{2}{3} - \frac{2\pi}{9\sqrt{3}}$ while the $\cos^{-1}(1 - x^2/2)$ expression evaluates to $\frac{2}{3} + \frac{2\pi}{9\sqrt{3}}$.
- **Lean declarations** ([`ParityAlternatingPerm.lean`](Papers/arxiv_2101_09125/ParityAlternatingPerm.lean)):
  - Counterexample at $x = -1 \in (-2, 2)$: `papEGF_arccos_ne_arcsin_neg_one`.
  - Full-interval closed forms on $|x| < 2$ using $2\arcsin(x/2)$: `hasSum_papCount`, `tsum_papCount`, `hasSum_evenPapCount`, `tsum_evenPapCount`, `hasSum_oddPapCount`, `tsum_oddPapCount`.
  - Nonnegative-half closed forms on $0 \le x < 2$ using $\arccos(1 - x^2/2)$: `hasSum_papCount_arccos`, `tsum_papCount_arccos`, `hasSum_evenPapCount_arccos`, `hasSum_oddPapCount_arccos`.

### 3. Case Split of the Involution $F$ in the Proof of Proposition 3.10 (``, `main.tex` lines 500–506)

- **Source text**: In the proof of Proposition 3.10 (`main.tex` lines 501–505), for $\delta \in \mathfrak{D}_n \setminus \mathcal{X}_n$ with $\Phi_n(\delta) = (\delta_1, \delta_2)$, the sign-reversing involution $F$ on $\mathfrak{D}_n \setminus \mathcal{X}_n$ is written as $\Phi_n^{-1}(f_{\lceil n/2 \rceil}(\delta_1), \delta_2)$ if $n$ is odd and $\Phi_n^{-1}(\delta_1, f_{\lfloor n/2 \rfloor}(\delta_2))$ if $n$ is even, where $f_m$ is the Benjamin–Bennett–Newberger involution on $D_m \setminus X_m$.
- **Mathematical note**: Since $\mathcal{X}_n = \Phi_n^{-1}(X_{\lceil n/2 \rceil} \times X_{\lfloor n/2 \rfloor})$, an element $\delta \in \mathfrak{D}_n \setminus \mathcal{X}_n$ satisfies $(\delta_1, \delta_2) \notin X_{\lceil n/2 \rceil} \times X_{\lfloor n/2 \rfloor}$, which guarantees that at least one of $\delta_1, \delta_2$ is non-exceptional, rather than specifically $\delta_2 \notin X_{n/2}$ for even $n$ or $\delta_1 \notin X_{(n+1)/2}$ for odd $n$. For $n = 8$, $\Phi_8^{-1}(\Delta_4, \delta_{4,2}) \in \mathfrak{D}_8 \setminus \mathcal{X}_8$ has $\delta_2 = \delta_{4,2} \in X_4$ outside the domain of $f_4$; similarly, for $n = 9$, $\Phi_9^{-1}(\delta_{5,2}, \Delta_4) \in \mathfrak{D}_9 \setminus \mathcal{X}_9$ has $\delta_1 = \delta_{5,2} \in X_5$ outside the domain of $f_5$. Branching instead on whether $\delta_1 \notin X_{\lceil n/2 \rceil}$ (apply $f_{\lceil n/2 \rceil}$ to $\delta_1$) or $\delta_1 \in X_{\lceil n/2 \rceil}$ (in which case $\delta_2 \notin X_{\lfloor n/2 \rfloor}$, so apply $f_{\lfloor n/2 \rfloor}$ to $\delta_2$) defines a genuine sign-reversing involution on all of $\mathfrak{D}_n \setminus \mathcal{X}_n$, leaving the statement of Proposition 3.10 unchanged.
- **Lean declarations** ([`PadSignedDifference.lean`](Papers/arxiv_2101_09125/PadSignedDifference.lean)):
  - Counterexamples on $\mathfrak{D}_8 \setminus \mathcal{X}_8$ and $\mathfrak{D}_9 \setminus \mathcal{X}_9$: `exists_mem_padFinset_sdiff_snd_mem_exceptional_eight`, `exists_mem_padFinset_sdiff_fst_mem_exceptional_nine`.
  - Repaired involution and Proposition 3.10 proof: `padBbnInvolutionEquiv`, `padBbnEvenOddEquiv`, `evenPadCount_sub_oddPadCount_eq_sign_mul_card`, `evenPadCount_sub_oddPadCount_eq_ceil_mul_floor`.

### 4. Upper-Branch Subscript $n - k + i$ vs. $n - k - i$ in Section 4 (`main.tex` lines 640–647 and Corollary 4.5 ``, lines 653–664)

- **Source text**: In the unlabelled Proposition on `main.tex` lines 640–647 and in Corollary 4.5 (``, lines 653–664), the upper branch $\lfloor n/2 \rfloor < k \le n - 2$ writes $n - k + i$ in the second derangement subscript, e.g.
  $$\sum_{i=1}^{n-k-1} d_{\lceil n/2 \rceil, i}\, d_{\lfloor n/2 \rfloor, n - k + i}.$$
- **Mathematical note**: Applying Proposition 4.3 (``, $\mathfrak{d}_{n,k} = \mathfrak{d}_{n, n-k}$) to the lower branch replaces $k$ by $n - k$, giving second subscript $(n - k) - i = n - k - i$. With $n - k + i$, at $n = 7, k = 4$ ($\lfloor 7/2 \rfloor = 3 < 4 \le 5$), every index $i \in \{1, 2\}$ gives $7 - 4 + i \in \{4, 5\} > 3 = \lfloor 7/2 \rfloor$, so all three printed upper-branch sums evaluate to $0$, whereas Tables 8 and 9 correctly record $\mathfrak{d}_{7,4} = 8$, $\mathfrak{d}_{7,4}^e = 3$, and $\mathfrak{d}_{7,4}^o = 5$.
- **Lean declarations** ([`Excedance.lean`](Papers/arxiv_2101_09125/Excedance.lean)):
  - Counterexamples at $n = 7, k = 4$: `padExcedanceCount_seven_four`, `evenPadExcedanceCount_seven_four`, `oddPadExcedanceCount_seven_four`.
  - Repaired upper-branch and piecewise convolution formulas: `padExcedanceCount_eq_sum_upper`, `padExcedanceCount_eq_piecewise`, `evenPadExcedanceCount_eq_sum_upper`, `evenPadExcedanceCount_eq_piecewise`, `oddPadExcedanceCount_eq_sum_upper`, `oddPadExcedanceCount_eq_piecewise`.

### 5. $\max$ vs. $\min$ in Proposition 4.6 (``, `main.tex` lines 666–675)

- **Source text**: Proposition 4.6 (``, `main.tex` lines 668–674) writes
  $$\mathfrak{f}_{n,k} = \mathfrak{d}_{n,k}^e - \mathfrak{d}_{n,k}^o = (-1)^n \max\{k - 1, n - (k + 1)\}$$
  for $n \ge 4$ and $2 \le k \le n - 2$.
- **Mathematical note**: In Corollary 4.5 (with repaired upper-branch subscript $n - k - i$), the lower branch $2 \le k \le \lfloor n/2 \rfloor$ sums $k - 1$ terms equal to $(-1)^n$ (where $k - 1 \le n - k - 1$), and the upper branch $\lfloor n/2 \rfloor < k \le n - 2$ sums $n - k - 1$ terms equal to $(-1)^n$ (where $n - k - 1 < k - 1$), yielding $(-1)^n \min\{k - 1, n - (k + 1)\}$. Both Table 10 (``, `main.tex` lines 680–698) and the proof of Theorem 4.7 (`main.tex` lines 710–718) use the $\min$ values: at $n = 8, k = 3$, $\mathfrak{f}_{8,3} = 2$ (matching Table 10), whereas $(-1)^8 \max\{3 - 1, 8 - 4\} = 4$.
- **Lean declarations** ([`Excedance.lean`](Papers/arxiv_2101_09125/Excedance.lean)):
  - Counterexample at $n = 8, k = 3$: `padExcedanceDiff_eight_three_ne_max`.
  - Repaired closed formula: `evenPadExcedanceCount_sub_oddPadExcedanceCount`.

## Source & Attribution

- **Title**: *Parity alternating permutations starting with an odd integer*
- **Author(s)**: Frether Getachew Kebede, Fanja Rakotondrajao
- **Copyright**: Copyright © 2021 Frether Getachew Kebede, Fanja Rakotondrajao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.09125 (`arXiv:2101.09125v1`, `arXiv:2101.09125`); DOI: https://doi.org/10.54550/ECA2021V1S2R16 (*Enumerative Combinatorics and Applications* 1:2 (2021), Article S2R16)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, bijection, recurrence relation, proposition, theorem, corollary, remark, concrete example, numerical table, and concluding methodological remark in `arXiv:2101.09125v1` (`main.tex`) is formalized inside `namespace Papers.arxiv_2101_09125` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external literature axioms and no unproved hypotheses.

Permutations of $[n] = \{1, \dots, n\}$ are represented canonically on `Equiv.Perm (Fin n)` (where `i : Fin n` corresponds to the $1$-based integer `i.val + 1`), derangements via Mathlib's `derangements (Fin n)` and `numDerangements n`, signs via `Equiv.Perm.sign`, strict excedances via `Equiv.Perm.excedanceSet` and `Equiv.Perm.excedanceCount`, and classical $1\,2$-pattern avoidance via `Equiv.Perm.AvoidsPattern`, `Equiv.Perm.ContainsPattern`, `PatternPerm.perm12`, and `Fin.revPerm`. Five minor statement and proof discrepancies in `arXiv:2101.09125v1` — together with compiling counterexamples and amended theorems — are recorded in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2101_09125.lean`](Papers/arxiv_2101_09125/): Top-level umbrella re-exporting all eight modules of the formalization.
- [`Preliminaries.lean`](Papers/arxiv_2101_09125/Preliminaries.lean) (**Section 1, first half**):
  - Parity alternating permutations (`IsParityAlternating`, subgroup `parityAltSubgroup` = $\mathcal{P}_n$) and PAPs starting with an odd integer (`IsPap`, subgroup `papSubgroup` = $P_n$), including $\mathcal{P}_n = P_n$ for odd $n$ (`parityAltSubgroup_eq_papSubgroup_of_odd`, `not_exists_isParityAlternating_even_first_of_odd`).
  - Counting sequences `papCount` ($p_n$), `evenPapCount` ($p_n^e$), `oddPapCount` ($p_n^o$), `padCount` ($\mathfrak{d}_n$), `evenPadCount` ($\mathfrak{d}_n^e$), and `oddPadCount` ($\mathfrak{d}_n^o$).
  - Multiplicative group isomorphism $\phi_n : P_n \simeq^* \mathfrak{S}_{\lceil n/2 \rceil} \times \mathfrak{S}_{\lfloor n/2 \rfloor}$ (`papSplitMulEquiv`, `papSplitEquiv`), $1$-based entry formulas (`val_papSplitMulEquiv_fst_oneBased`, `val_papSplitMulEquiv_snd_oneBased`), sign multiplicativity (`sign_papSplitMulEquiv_symm`, `sign_of_isPap`), excedance additivity (`excedanceCount_papSplitMulEquiv_symm`, `excedanceCount_of_isPap`), and the restricted PAD bijection $\Phi_n : \mathfrak{D}_n \simeq D_{\lceil n/2 \rceil} \times D_{\lfloor n/2 \rfloor}$ (`padSplitEquiv`).
- [`DerangementBijections.lean`](Papers/arxiv_2101_09125/DerangementBijections.lean) (**Section 1, second half**):
  - Cycle-type partition $D_n = D_n^{(1)} \cup D_n^{(2)}$ (`derangementLongFinset`, `derangementSwapFinset`) and the Mantaci–Rakotondrajao bijection $\psi_{n+2} : D_{n+2} \simeq \mathrm{Fin}(n+1) \times (D_{n+1} \oplus D_n)$ (`mantaciBranchOneEquiv`, `mantaciBranchTwoEquiv`, `mantaciSplitEquiv`) with sign negation and excedance behavior, yielding $d_n = (n-1)(d_{n-1} + d_{n-2})$ (`numDerangements_rec_two`), signed recurrences (`evenDerangementCount_rec`, `oddDerangementCount_rec`), and $d_n^e - d_n^o = (-1)^{n+1}(n-1)$ (`evenDerangementCount_sub_oddDerangementCount`).
  - Adjacent-pair involution $\Delta_n$ (`adjacentSwapPerm`), exceptional sets $E_n$ and $F_n$, and Rakotondrajao's recursive bijection $\tau_{n+1}$ (`rakotondrajaoTauEquiv`) establishing $d_n = n d_{n-1} + (-1)^n$ for $n \ge 1$ (`numDerangements_rec_one`).
- [`ParityAlternatingPerm.lean`](Papers/arxiv_2101_09125/ParityAlternatingPerm.lean) (**Section 2 & Table 1/3/4**):
  - Factorial product formula $p_n = \lceil n/2 \rceil! \lfloor n/2 \rfloor!$ (`papCount_eq_factorial_mul_factorial`), length-$7$ examples (`papExampleSevenA`, `papExampleSevenB`), and Tables 1, 3, and 4.
  - Bijections $\omega_n, \Omega_n$ (`permRemoveMaxEquiv`, `papRemoveMaxEquiv`) and Proposition 2.1 (`papCount_rec`: $p_n = \lceil n/2 \rceil p_{n-1}$).
  - Parity-sensitive bijections $\omega_n^{e/o}, \Omega_n^{e/o}$ (`permRemoveMaxParityEquiv`, `papRemoveMaxEvenEquiv`, `papRemoveMaxOddEquiv`) and Theorem 2.3 (`evenPapCount_rec`, `oddPapCount_rec`).
  - Transposition bijection (`papParitySwapEquiv`) proving Proposition 2.4 ($p_n^e = p_n^o$ for $n \ge 3$, `evenPapCount_eq_oddPapCount`).
  - Exponential generating functions for $p_n$, $p_n^e$, and $p_n^o$ (Theorem 2.2 and Corollary 2.5): both the $2\arcsin(x/2)$ closed forms valid on $(-2, 2)$ (`hasSum_papCount`, `tsum_papCount`, `hasSum_evenPapCount`, `hasSum_oddPapCount`) and the $\arccos(1 - x^2/2)$ forms valid on $[0, 2)$ (`hasSum_papCount_arccos`, `hasSum_evenPapCount_arccos`, `hasSum_oddPapCount_arccos`).
- [`ParityAlternatingDerangement.lean`](Papers/arxiv_2101_09125/ParityAlternatingDerangement.lean) (**Section 3, Theorems 3.1–3.2, Proposition 3.3, Corollary 3.4, Tables 5–6**):
  - Product and double alternating-sum formulas (`padCount_eq_numDerangements_mul`, `padCount_eq_double_sum_real`).
  - Bijection $\Psi_n$ (`padPsiEquiv`) proving Theorem 3.1 (`padCount_rec`: $\mathfrak{d}_n = s(\mathfrak{d}_{n-1} + (n - 2 - s)(\mathfrak{d}_{n-3} + \mathfrak{d}_{n-4}))$).
  - Bijections $Z_0, Z_1$ (`padZetaZeroEquiv`, `padZetaOneEquiv`, `padZetaZeroPadEquiv`, `padZetaOnePadEquiv`) proving Theorem 3.2 (`padCount_rec_one`: $\mathfrak{d}_n = s\mathfrak{d}_{n-1} + (-1)^s d_{n-s}$).
  - Parity decompositions and recurrences (`evenPadCount_eq`, `oddPadCount_eq`, `evenPadCount_rec`, `oddPadCount_rec`) and Tables 5–6.
- [`ExceptionalDerangement.lean`](Papers/arxiv_2101_09125/ExceptionalDerangement.lean) (**Section 3, Definition 3.5 & Remark 3.9**):
  - Extraction points (`IsExtractionCand`, `HasExtractionPoint`, `extractionPoint`), equivalence with decreasing cycle-tail chains of the first cycle (`isExtractionCand_iff_not_isChain_bbnDescTail`, `extractionPoint_not_isChain_bbnDescTail`, `extractionPoint_sameCycle_zero_of_lt`), and exceptional derangements $X_n$ (`exceptionalDerangementFinset`, `not_hasExtractionPoint_iff_mem_exceptionalDerangementFinset`).
  - Benjamin–Bennett–Newberger sign-reversing involution $f_n : (D_n \setminus X_n) \simeq (D_n \setminus X_n)$ (`bbnInvolutionEquiv`, `sign_bbnInvolutionEquiv`) and bijective proof of $d_n^e - d_n^o = (-1)^{n-1}(n-1)$ (`evenDerangementCount_sub_oddDerangementCount_via_bbn`).
- [`PadSignedDifference.lean`](Papers/arxiv_2101_09125/PadSignedDifference.lean) (**Section 3, Definition 3.6, Example 3.7, Remark 3.8, Proposition 3.10, Table 7, Theorem 3.11**):
  - Exceptional PADs $\mathcal{X}_n$ (`exceptionalPadFinset`), common sign $(-1)^n$ (`mem_padFinset_and_sign_of_mem_exceptionalPadFinset`), and explicit $9$-element disjoint $4$-cycle decomposition of $\mathcal{X}_8$ (`exceptionalPadFinset_eight_eq`).
  - Sign-reversing involution $F_n : (\mathfrak{D}_n \setminus \mathcal{X}_n) \simeq (\mathfrak{D}_n \setminus \mathcal{X}_n)$ (`padBbnInvolutionEquiv`, `padBbnEvenOddEquiv`) proving Proposition 3.10 ($\mathfrak{f}_n = (-1)^{n-2}\lceil (n-2)/2 \rceil \lfloor (n-2)/2 \rfloor$, `evenPadCount_sub_oddPadCount_eq_sign_mul_card`, `evenPadCount_sub_oddPadCount_eq_ceil_mul_floor`), Table 7, and Theorem 3.11 (`hasSum_padDiff`, `tsum_padDiff`: $\sum_{n \ge 0} \mathfrak{f}_n \frac{x^n}{n!} = \frac{e^x}{8} + \frac{e^{-x}}{8}(2x^2 + 6x + 7)$).
- [`Excedance.lean`](Papers/arxiv_2101_09125/Excedance.lean) (**Section 4, Definition 4.1–Proposition 4.6 & Tables 8–10**):
  - Excedance fiber counts $d_{n,k}, d_{n,k}^{e/o}, \mathfrak{d}_{n,k}, \mathfrak{d}_{n,k}^{e/o}$, Remark 4.2 support bounds $2 \le \mathrm{exc}(\delta) \le n - 2$ (`two_le_excedanceCount_of_mem_padFinset`), and Proposition 4.3 inversion symmetry (`padExcedanceCount_symm`, `evenPadExcedanceCount_symm`, `oddPadExcedanceCount_symm`).
  - Piecewise convolution formulas for $\mathfrak{d}_{n,k}$, $\mathfrak{d}_{n,k}^e$, and $\mathfrak{d}_{n,k}^o$ (`padExcedanceCount_eq_piecewise`, `evenPadExcedanceCount_eq_piecewise`, `oddPadExcedanceCount_eq_piecewise`).
  - Mantaci–Rakotondrajao's identity $d_{n,k}^o - d_{n,k}^e = (-1)^n$ (`oddDerangExcedanceCount_sub_evenDerangExcedanceCount`) and Proposition 4.6 (`evenPadExcedanceCount_sub_oddPadExcedanceCount`: $\mathfrak{f}_{n,k} = (-1)^n \min\{k - 1, n - (k + 1)\}$).
- [`ExcedanceGenerating.lean`](Papers/arxiv_2101_09125/ExcedanceGenerating.lean) (**Section 4, Theorem 4.7 & Methodological Remarks**):
  - Row polynomials $\mathfrak{f}_n(u)$ (`padExcedanceDiffPoly`), rational closed forms (`padExcedanceDiffPoly_even`, `padExcedanceDiffPoly_odd`), and Theorem 4.7 bivariate exponential generating function (`hasSum_padExcedanceDiff`, `hasSum_padExcedanceDiff_from_four`, `tsum_padExcedanceDiff`, `tsum_padExcedanceDiff_from_four`).
  - Concluding methodological remarks on $1\,2$-pattern avoidance (`containsPattern_perm12_iff`, `avoidsPattern_perm12_iff`, `avoidsPattern_perm12_iff_eq_revPerm`, `filter_avoidsPattern_perm12_derangementFinset_of_even`, `not_exists_derangement_avoidsPattern_perm12_of_odd`, `not_exists_pad_avoidsPattern_perm12_of_one_le`, `pad_reverse_has_oneTwo_occurrence`).
