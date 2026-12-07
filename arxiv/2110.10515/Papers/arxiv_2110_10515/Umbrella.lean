module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debarun Ghosh, Ervin Győri, Addisu Paulos,
   Chuanqi Xiao, "Planar Tur\'an Number of Double Stars", arXiv:2110.10515,
   https://arxiv.org/abs/2110.10515. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_10515.Defs
public import Papers.arxiv_2110_10515.S22
public import Papers.arxiv_2110_10515.S23
public import Papers.arxiv_2110_10515.S24
public import Papers.arxiv_2110_10515.S25
public import Papers.arxiv_2110_10515.S33Lower
public import Papers.arxiv_2110_10515.S33EdgeClaims
public import Papers.arxiv_2110_10515.S33Minor
public import Papers.arxiv_2110_10515.S33CaseA0
public import Papers.arxiv_2110_10515.S33
public import Papers.arxiv_2110_10515.S34
public import Papers.arxiv_2110_10515.Conclusions
public import Papers.arxiv_2110_10515.ErrataN11Helpers
public import Papers.arxiv_2110_10515.ErrataN11L0
public import Papers.arxiv_2110_10515.ErrataWitnesses

/-!
# Planar Turán Number of Double Stars (`arXiv:2110.10515v3`)

Formalization of Debarun Ghosh, Ervin Győri, Addisu Paulos, and Chuanqi Xiao,
*Planar Turán Number of Double Stars* (`arXiv:2110.10515v3`, 2021), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `SimpleGraph`,
`SimpleGraph.doubleStar`, `SimpleGraph.IsTopologicallyPlanar`, `SimpleGraph.IsOuterplanar`,
`SimpleGraph.IsMinor`, `SimpleGraph.planarExtremalNumber`, and `SimpleGraph.icosahedronGraph`
carriers.

## Main declarations

* `Papers.«arxiv-2110.10515».theorem_doublestarsmain`: combined main theorem assembling parts
  `(i)`–`(vi)` (`theorem_doublestarsmain_i`, `theorem_doublestarsmain_ii`,
  `theorem_doublestarsmain_iii`, `theorem_doublestarsmain_iv`,
  `theorem_doublestarsmain_v_repaired` / `theorem_doublestarsmain_v_even`, and
  `theorem_doublestarsmain_vi`).
* Section 2 ($S_{2,2}$, `Papers/arxiv-2110.10515/S22.lean`): `lemma_mm3`, `lemma_mm12`,
  `claim_mms2`, `claim_three_4_4_matchings`, `theorem_doublestarsmain_i`.
* Section 3 ($S_{2,3}$, `Papers/arxiv-2110.10515/S23.lean`): `theorem_2_3_upper_graph`,
  `theorem_doublestarsmain_ii`.
* Section 4 ($S_{2,4}$, `Papers/arxiv-2110.10515/S24.lean`): `lemma_two_cut_s24`,
  `claim_deg7_s24`, `claim_deg6_s24`, `claim_5_5_s24`, `theorem_2_4_upper_all`,
  `theorem_doublestarsmain_iii`.
* Section 5 ($S_{2,5}$, `Papers/arxiv-2110.10515/S25.lean`): `claim_deg8_s25`,
  `claim_deg7_s25`, `claim_6_6_s25`, `theorem_doublestarsmain_iv`.
* Section 6 ($S_{3,3}$, `Papers/arxiv-2110.10515/{S33Lower,S33EdgeClaims,S33Minor,S33CaseA0,
  S33}.lean`): `s33LowerGraph`, `claim_clm1`, `claim_clm6_6`, `claim_clm5_6`, `claim_clm4_6`,
  `lemma_cm5`, `theorem_doublestarsmain_v_even`, `theorem_doublestarsmain_v_repaired`.
* Section 7 ($S_{3,4}$, `Papers/arxiv-2110.10515/S34.lean`): `claim_S34_8`, `claim_S34_7_7`,
  `claim_S34_6_7`, `claim_S34_5_7`, `claim_S34_6_6`, `theorem_doublestarsmain_vi`.
* Section 8 (Conclusions, `Papers/arxiv-2110.10515/Conclusions.lean`): `conjecture1S24`,
  `conjecture2S33`, `conjecture3S34`, `conjecture4S35`, `conjecture1_lower_bound`,
  `conjecture3_lower_bound`, `qnGraph`, `gnGraph`, `card_edgeFinset_gnGraph`,
  `claim_cm1_repaired`.
* Statement-discrepancy witnesses (`Papers/arxiv-2110.10515/{ErrataN11Helpers,ErrataN11L0,
  ErrataWitnesses}.lean`): `planarExtremalNumber_11_doubleStar_3_3_eq_22`,
  `doublestarsmain_v_erratum_n11`, `claim_cm1_erratum_n9`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.10515v3`, lines 1–2447).

## Formalization notes

Two minor statement discrepancies in `arXiv:2110.10515v3` are documented in
`README.md#formalization-notes` with compiling witness disproofs and sharp repaired bounds:
1. In the main theorem part (v) (`main.tex`, line 164), the unfloored lower bound
   $\frac{5}{2}n - 5 \le \mathrm{ex}_{\mathcal{P}}(n, S_{3,3})$ holds for all even $n \ge 4$
   (`theorem_doublestarsmain_v_even`) and odd $n \in \{3, 5, 7, 9\}$, whereas at $n = 11$ one has
   $\mathrm{ex}_{\mathcal{P}}(11, S_{3,3}) = 22 < 22.5$ (`doublestarsmain_v_erratum_n11`); the
   floored bound $\lfloor \frac{5}{2}n \rfloor - 5 \le \mathrm{ex}_{\mathcal{P}}(n, S_{3,3}) \le
   \frac{5}{2}n - 2$ holds for all $n \ge 3$ (`theorem_doublestarsmain_v_repaired`).
2. In Section 8 (`Claim \ref{cm1}`, `main.tex`, lines 2421–2423), the constructed $n$-vertex
   $S_{3,5}$-free planar graph $G_n$ ($3 \mid n$, $n \ge 3$) has exact edge count
   $2n - 3 + 6\lfloor n / 9 \rfloor$ (`claim_cm1_repaired`, asymptotically $\frac{8}{3}n - O(1)$ as
   noted in the proof's $e(G_n) \approx \frac{8}{3}n$ calculation on line 2427) rather than
   literally $\frac{8}{3}n$ (`claim_cm1_erratum_n9`, $e(G_9) = 21 < 24$).
-/

public section

namespace Papers.arxiv_2110_10515

open SimpleGraph

/-- Combined main result of Ghosh–Győri–Paulos–Xiao (`arXiv:2110.10515v3`), bundling parts
`(i)`–`(vi)` for the planar Turán numbers of double stars $S_{2,2}$, $S_{2,3}$, $S_{2,4}$,
$S_{2,5}$, $S_{3,3}$ (with the sharp floored lower bound $\lfloor \frac{5}{2}n \rfloor - 5$ for all
$n \ge 3$), and $S_{3,4}$. -/
theorem theorem_doublestarsmain :
    (∀ ⦃n : ℕ⦄, 16 ≤ n →
      (planarExtremalNumber n (doubleStar 2 2) : ℝ) = 2 * (n : ℝ) - 4) ∧
    (∀ ⦃n : ℕ⦄, 1 ≤ n →
      2 * (n : ℝ) - 4 ≤ (planarExtremalNumber n (doubleStar 2 3) : ℝ) ∧
        (planarExtremalNumber n (doubleStar 2 3) : ℝ) ≤ 2 * (n : ℝ)) ∧
    (∀ ⦃n : ℕ⦄, 12 ≤ n →
      (planarExtremalNumber n (doubleStar 2 4) : ℝ) ≤ 17 / 7 * (n : ℝ) - 2) ∧
    (∀ ⦃n : ℕ⦄, 1 ≤ n →
      (planarExtremalNumber n (doubleStar 2 5) : ℝ) ≤ 20 / 7 * (n : ℝ)) ∧
    (∀ ⦃n : ℕ⦄, 3 ≤ n →
      ((5 * n / 2 : ℕ) : ℝ) - 5 ≤ (planarExtremalNumber n (doubleStar 3 3) : ℝ) ∧
        (planarExtremalNumber n (doubleStar 3 3) : ℝ) ≤ 5 / 2 * (n : ℝ) - 2) ∧
    (∀ ⦃n : ℕ⦄, 1 ≤ n →
      (planarExtremalNumber n (doubleStar 3 4) : ℝ) ≤ 20 / 7 * (n : ℝ)) :=
  ⟨fun _ hn ↦ theorem_doublestarsmain_i hn,
   fun _ hn ↦ theorem_doublestarsmain_ii hn,
   fun _ hn ↦ theorem_doublestarsmain_iii hn,
   fun _ hn ↦ theorem_doublestarsmain_iv hn,
   fun _ hn ↦ theorem_doublestarsmain_v_repaired hn,
   fun _ hn ↦ theorem_doublestarsmain_vi hn⟩

end Papers.arxiv_2110_10515
