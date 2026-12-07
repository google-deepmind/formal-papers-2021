module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren Engelthaler, Isaac Hellerman, Tori
   Hudgins, "A combinatorial approach to counting primitive periodic and primitive pseudo orbits
   on circulant graphs", arXiv:2107.13051, https://arxiv.org/abs/2107.13051. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_13051.QuantumGraph
public import Papers.arxiv_2107_13051.PseudoOrbitsFirstFamily
public import Papers.arxiv_2107_13051.PseudoOrbitsNoSelfInt
public import Papers.arxiv_2107_13051.PseudoOrbitsTwoEncounters

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Closed-Form Coefficient Variances for Quantum Circulant Graphs `C_n^+(1, 2)` and `C_n^+(1, 3)`

Formalizes the closed-form quantum characteristic-polynomial coefficient variances, Riemann–Siegel
variance symmetry, and exact verification of Tables 1 and 2 from Section 5 (`Quantum Circulant
Graphs`) of Engelthaler, Hellerman, and Hudgins (`arXiv:2107.13051v2`):

1. **First family `C_n^+(1, 2)` (`2 < n`)**: proves that no primitive pseudo orbit of length
   `0 < l ≤ n` has `N > 0` 2-encounters of length zero, evaluates `<|a_l|^2>` in closed form for
   all `0 ≤ l ≤ n`, and deduces `<|a_{2n - l}|^2> = <|a_l|^2>` via Riemann–Siegel symmetry.
2. **Second family `C_n^+(1, 3)` (`3 < n`)**: proves vanishing of `|P̂_N^l|` beyond the Corollary
   4.6 bound `4 * N ≤ 3 * l - 2 * n`, evaluates `<|a_l|^2>` in closed form for all `0 ≤ l ≤ n`,
   and deduces `<|a_{2n - l}|^2> = <|a_l|^2>`.
3. **Tables 1 and 2**: verifies every pseudo-orbit
   count, every nonzero variance for `5 ≤ n ≤ 10`, `1 ≤ l ≤ n`, and vanishing of all omitted
   entries in `1 ≤ l ≤ n`.

All proofs hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_13051.firstFamily_onlyTwoEncounters_eq_zero_of_pos`,
  `Papers.arxiv_2107_13051.tendsto_timeAvg_norm_quantumCharCoeff_sq_firstFamily_zero`,
  `Papers.arxiv_2107_13051.tendsto_timeAvg_norm_quantumCharCoeff_sq_firstFamily`,
  `Papers.arxiv_2107_13051.tendsto_timeAvg_norm_quantumCharCoeff_sq_firstFamily_symm`
- `Papers.arxiv_2107_13051.card_primTwoEnc_secondFamily_eq_zero_of_gt`,
  `Papers.arxiv_2107_13051.tendsto_timeAvg_norm_quantumCharCoeff_sq_secondFamily_zero`,
  `Papers.arxiv_2107_13051.tendsto_timeAvg_norm_quantumCharCoeff_sq_secondFamily`,
  `Papers.arxiv_2107_13051.tendsto_timeAvg_norm_quantumCharCoeff_sq_secondFamily_symm`
- `Papers.arxiv_2107_13051.table1_firstFamily_variances`,
  `Papers.arxiv_2107_13051.table1_firstFamily_zero_variances`,
  `Papers.arxiv_2107_13051.table2_secondFamily_variances`,
  `Papers.arxiv_2107_13051.table2_secondFamily_zero_variances`
- `Papers.arxiv_2107_13051.appendixB_n6_l6_noSelfInt_repeat_witness`

## Source correspondence

- `arXiv:2107.13051` (`arXiv:2107.13051v2`, Section 5, lines 991–1144):
  - `\label{eq:varianceeq}` specialized to `C_n^+(1, 2)` and `C_n^+(1, 3)` (lines 1139–1143):
    `tendsto_timeAvg_norm_quantumCharCoeff_sq_firstFamily`,
    `tendsto_timeAvg_norm_quantumCharCoeff_sq_secondFamily`,
    `tendsto_timeAvg_norm_quantumCharCoeff_sq_firstFamily_zero`,
    `tendsto_timeAvg_norm_quantumCharCoeff_sq_secondFamily_zero`,
    `tendsto_timeAvg_norm_quantumCharCoeff_sq_firstFamily_symm`,
    `tendsto_timeAvg_norm_quantumCharCoeff_sq_secondFamily_symm`.
  - `\label{tab:family1}` (lines 991–1057): `table1_firstFamily_variances`,
    `table1_firstFamily_zero_variances`.
  - `\label{tab:family2}` (lines 1059–1137): `table2_secondFamily_variances`,
    `table2_secondFamily_zero_variances`.
- `arXiv:2107.13051` (`arXiv:2107.13051v2`, Appendix B, `n = 6, l = 6`,
  lines 1532–1559): `appendixB_n6_l6_noSelfInt_repeat_witness`.

## Formalization Notes

- Appendix B (`n = 6, l = 6`, lines 1532–1559 of `arXiv:2107.13051v2`): the heading states
  `\textit{One 2-encounter of length 0} (24 orbits):` (matching Proposition 4.5), but 27 items
  are printed because the three self-intersection-free orbits `(012345)`, `(014523)`, and
  `(034125)` from lines 1527–1529 are erroneously repeated; witnessed by
  `appendixB_n6_l6_noSelfInt_repeat_witness`.
-/

public section

namespace Papers.arxiv_2107_13051

open Complex Filter MeasureTheory

/-! ### 1. Closed-Form Variance and Symmetry on `C_n^+(1, 2)` -/

section FirstFamilyVariance

private lemma card_bond_twoArcCirculant (n a₁ a₂ : ℕ) [NeZero n] (ha₁₂ : a₁ < a₂)
    (ha₂ : a₂ < n) :
    Fintype.card (Bond (Digraph.twoArcCirculant n a₁ a₂)) = 2 * n := by
  rw [(twoArcPortLabeling ha₁₂ ha₂).card_bond, ZMod.card]

/-- On `C_n^+(1, 2)` (`2 < n`), there are no primitive pseudo orbits of length `0 < l ≤ n` with
`N > 0` 2-encounters of length zero. -/
theorem firstFamily_onlyTwoEncounters_eq_zero_of_pos {n l N : ℕ} [NeZero n]
    (hn : 2 < n) (hl0 : 0 < l) (hln : l ≤ n) (hN : 0 < N) :
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 2) //
      p.length = l ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero N } = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨p, hlen, hprim, h2enc⟩ ↦ ?_⟩
  have hns : p.NoSelfIntersection :=
    firstFamily_primPseudoOrbit_noSelfIntersection hn (hlen ▸ hl0) (hlen ▸ hln) hprim
  have h0 : p.OnlyTwoEncountersOfLengthZero 0 :=
    (PseudoOrbit.noSelfIntersection_iff_onlyTwoEncounters_zero p).mp hns
  have hcard0 := h0.2.2
  have hcardN := h2enc.2.2
  omega

/-- At index `l = 0`, the time-averaged squared modulus `<|a_0|^2>` on `C_n^+(1, 2)` (`2 < n`)
equals `1`, matching the null pseudo orbit contribution. -/
theorem tendsto_timeAvg_norm_quantumCharCoeff_sq_firstFamily_zero {n : ℕ} [NeZero n] (hn : 2 < n)
    {L : Bond (Digraph.twoArcCirculant n 1 2) → ℝ} (hL : LinearIndependent ℚ L) :
    Filter.Tendsto
      (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
        ‖quantumCharCoeff (twoArcPortLabeling (n := n) (a₁ := 1) (a₂ := 2) (by decide) hn)
          L 0 k‖ ^ 2)
      Filter.atTop (nhds 1) := by
  let P := twoArcPortLabeling (n := n) (a₁ := 1) (a₂ := 2) (by decide) hn
  have hvar := tendsto_timeAvg_norm_quantumCharCoeff_sq P hL (Nat.zero_le _)
  rw [card_primNoSelfInt_length_zero, show Finset.Icc 1 0 = ∅ from by decide] at hvar
  simpa using hvar

/-- Closed-form variance of `quantumCharCoeff` for `0 < l ≤ n` on the first quantum circulant
family `C_n^+(1, 2)` (`2 < n`) with `ℚ`-linearly independent bond lengths. -/
theorem tendsto_timeAvg_norm_quantumCharCoeff_sq_firstFamily {n l : ℕ} [NeZero n] (hn : 2 < n)
    (hl0 : 0 < l) (hln : l ≤ n) {L : Bond (Digraph.twoArcCirculant n 1 2) → ℝ}
    (hL : LinearIndependent ℚ L) :
    Filter.Tendsto
      (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
        ‖quantumCharCoeff (twoArcPortLabeling (n := n) (a₁ := 1) (a₂ := 2) (by decide) hn)
          L l k‖ ^ 2)
      Filter.atTop
      (nhds ((1 / (2 : ℝ) ^ l) *
        (if l < n then ((n : ℝ) / (l : ℝ)) * (Nat.choose l (n - l) : ℝ) else 2))) := by
  let P := twoArcPortLabeling (n := n) (a₁ := 1) (a₂ := 2) (by decide) hn
  have hle : l ≤ Fintype.card (Bond (Digraph.twoArcCirculant n 1 2)) := by
    rw [card_bond_twoArcCirculant n 1 2 (by decide) hn]; omega
  have hvar := tendsto_timeAvg_norm_quantumCharCoeff_sq P hL hle
  have hsum0 : (∑ N ∈ Finset.Icc 1 l, (2 : ℝ) ^ N *
      (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 2) //
        p.length = l ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero N } : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun N hN ↦ ?_
    have hN0 : 0 < N := (Finset.mem_Icc.mp hN).1
    rw [firstFamily_onlyTwoEncounters_eq_zero_of_pos hn hl0 hln hN0, Nat.cast_zero, mul_zero]
  have hp0_q := card_primitivePseudoOrbits_noSelfIntersection_firstFamily hn hl0 hln
  have hp0_r : (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 2) //
      p.length = l ∧ p.IsPrimitive ∧ p.NoSelfIntersection } : ℝ) =
      if l < n then ((n : ℝ) / (l : ℝ)) * (Nat.choose l (n - l) : ℝ) else 2 := by
    split_ifs at hp0_q ⊢ with hlt
    · have hcast := congrArg ((↑) : ℚ → ℝ) hp0_q
      push_cast at hcast; exact hcast
    · have hcast := congrArg ((↑) : ℚ → ℝ) hp0_q
      push_cast at hcast; exact hcast
  rw [hsum0, add_zero, hp0_r] at hvar
  exact hvar

/-- Riemann–Siegel symmetry of the coefficient variance about `l = n` on `C_n^+(1, 2)`
(`2 < n`). -/
theorem tendsto_timeAvg_norm_quantumCharCoeff_sq_firstFamily_symm {n l : ℕ} [NeZero n]
    (hn : 2 < n) (hl : l ≤ 2 * n) (L : Bond (Digraph.twoArcCirculant n 1 2) → ℝ)
    {v : ℝ}
    (hv : Filter.Tendsto
      (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
        ‖quantumCharCoeff (twoArcPortLabeling (n := n) (a₁ := 1) (a₂ := 2) (by decide) hn)
          L l k‖ ^ 2)
      Filter.atTop (nhds v)) :
    Filter.Tendsto
      (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
        ‖quantumCharCoeff (twoArcPortLabeling (n := n) (a₁ := 1) (a₂ := 2) (by decide) hn)
          L (2 * n - l) k‖ ^ 2)
      Filter.atTop (nhds v) := by
  let P := twoArcPortLabeling (n := n) (a₁ := 1) (a₂ := 2) (by decide) hn
  have hB : Fintype.card (Bond (Digraph.twoArcCirculant n 1 2)) = 2 * n :=
    card_bond_twoArcCirculant n 1 2 (by decide) hn
  have hl' : 2 * n - l ≤ Fintype.card (Bond (Digraph.twoArcCirculant n 1 2)) := by
    rw [hB]; omega
  have hfun : ∀ k : ℝ, ‖quantumCharCoeff P L (2 * n - l) k‖ ^ 2 =
      ‖quantumCharCoeff P L l k‖ ^ 2 := fun k ↦ by
    have hsym := norm_quantumCharCoeff_sq_symm P L hl' k
    rw [hB, Nat.sub_sub_self hl] at hsym
    exact hsym
  simp only [P] at hfun
  simp_rw [hfun]
  exact hv

end FirstFamilyVariance

/-! ### 2. Closed-Form Variance and Symmetry on `C_n^+(1, 3)` -/

section SecondFamilyVariance

/-- Vanishing of `|P̂_N^l|` on `C_n^+(1, 3)` (`3 < n`) beyond the Corollary 4.6 bound
`4 * N ≤ 3 * l - 2 * n`. -/
theorem card_primTwoEnc_secondFamily_eq_zero_of_gt {n l N : ℕ} [NeZero n] (hn : 3 < n)
    (hl0 : 0 < l) (hln : l ≤ n) (hN : 0 < N) (hgt : 3 * l < 2 * n + 4 * N) :
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
      p.length = l ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero N } = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨p, hlen, _, h2enc⟩ ↦ ?_⟩
  have hle := (max_twoEncounters_secondFamily_nat hn hl0 hln hN ⟨p, hlen, h2enc⟩).1
  omega

/-- At index `l = 0`, the time-averaged squared modulus `<|a_0|^2>` on `C_n^+(1, 3)` (`3 < n`)
equals `1`. -/
theorem tendsto_timeAvg_norm_quantumCharCoeff_sq_secondFamily_zero {n : ℕ} [NeZero n] (hn : 3 < n)
    {L : Bond (Digraph.twoArcCirculant n 1 3) → ℝ} (hL : LinearIndependent ℚ L) :
    Filter.Tendsto
      (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
        ‖quantumCharCoeff (twoArcPortLabeling (n := n) (a₁ := 1) (a₂ := 3) (by decide) hn)
          L 0 k‖ ^ 2)
      Filter.atTop (nhds 1) := by
  let P := twoArcPortLabeling (n := n) (a₁ := 1) (a₂ := 3) (by decide) hn
  have hvar := tendsto_timeAvg_norm_quantumCharCoeff_sq P hL (Nat.zero_le _)
  rw [card_primNoSelfInt_length_zero, show Finset.Icc 1 0 = ∅ from by decide] at hvar
  simpa using hvar

private noncomputable def secondFamilyPsO0Real (n l : ℕ) : ℝ :=
  if l < n then
    ((n : ℝ) / (l : ℝ)) * (fracChoose (l : ℤ) 1 ((n : ℤ) - (l : ℤ)) 2 : ℝ) +
      ((2 * (n : ℝ)) / (l : ℝ)) * (fracChoose (l : ℤ) 2 ((n : ℤ) - (l : ℤ)) 1 : ℝ)
  else if Odd n then 2 else 4

private noncomputable def secondFamilyPsONReal (n l N : ℕ) : ℝ :=
  (2 : ℝ) ^ N * ((n : ℝ) / (N : ℝ)) *
    (fracChoose ((l : ℤ) - 2 * (N : ℤ)) 2 ((n : ℤ) - (l : ℤ) + (N : ℤ)) 1 : ℝ) *
    (fracChoose ((l : ℤ) - 2 * (N : ℤ) - 2) 2 ((N : ℤ) - 1) 1 : ℝ)

private lemma card_primNoSelfInt_secondFamily_real {n l : ℕ} [NeZero n] (hn : 3 < n)
    (hl0 : 0 < l) (hln : l ≤ n) :
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
        p.length = l ∧ p.IsPrimitive ∧ p.NoSelfIntersection } : ℝ) =
      secondFamilyPsO0Real n l := by
  have hq := card_primitivePseudoOrbits_noSelfIntersection_secondFamily hn hl0 hln
  have hcast := congrArg ((↑) : ℚ → ℝ) hq
  rw [secondFamilyPsO0Real]
  split_ifs at hcast ⊢ <;> push_cast at hcast <;> exact hcast

private lemma card_primTwoEnc_secondFamily_real {n l N : ℕ} [NeZero n] (hn : 3 < n)
    (hl0 : 0 < l) (hln : l ≤ n) (hN : 0 < N) :
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
        p.length = l ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero N } : ℝ) =
      secondFamilyPsONReal n l N := by
  have hq := card_primitivePseudoOrbits_twoEncounters_secondFamily hn hl0 hln hN
  have hcast := congrArg ((↑) : ℚ → ℝ) hq
  push_cast at hcast
  exact hcast

/-- Closed-form variance of `quantumCharCoeff` for `0 < l ≤ n` on the second quantum circulant
family `C_n^+(1, 3)` (`3 < n`) with `ℚ`-linearly independent bond lengths, truncated at the
Corollary 4.6 upper bound `N ≤ (3 * l - 2 * n) / 4`. -/
theorem tendsto_timeAvg_norm_quantumCharCoeff_sq_secondFamily {n l : ℕ} [NeZero n] (hn : 3 < n)
    (hl0 : 0 < l) (hln : l ≤ n) {L : Bond (Digraph.twoArcCirculant n 1 3) → ℝ}
    (hL : LinearIndependent ℚ L) :
    Filter.Tendsto
      (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
        ‖quantumCharCoeff (twoArcPortLabeling (n := n) (a₁ := 1) (a₂ := 3) (by decide) hn)
          L l k‖ ^ 2)
      Filter.atTop
      (nhds ((1 / (2 : ℝ) ^ l) *
        ((if l < n then
            ((n : ℝ) / (l : ℝ)) * (fracChoose (l : ℤ) 1 ((n : ℤ) - (l : ℤ)) 2 : ℝ) +
              ((2 * (n : ℝ)) / (l : ℝ)) * (fracChoose (l : ℤ) 2 ((n : ℤ) - (l : ℤ)) 1 : ℝ)
          else if Odd n then 2 else 4) +
          ∑ N ∈ Finset.Icc 1 ((3 * l - 2 * n) / 4),
            (2 : ℝ) ^ N *
              ((2 : ℝ) ^ N * ((n : ℝ) / (N : ℝ)) *
                (fracChoose ((l : ℤ) - 2 * (N : ℤ)) 2 ((n : ℤ) - (l : ℤ) + (N : ℤ)) 1 : ℝ) *
                (fracChoose ((l : ℤ) - 2 * (N : ℤ) - 2) 2 ((N : ℤ) - 1) 1 : ℝ))))) := by
  let P := twoArcPortLabeling (n := n) (a₁ := 1) (a₂ := 3) (by decide) hn
  have hle : l ≤ Fintype.card (Bond (Digraph.twoArcCirculant n 1 3)) := by
    rw [card_bond_twoArcCirculant n 1 3 (by decide) hn]; omega
  have hvar := tendsto_timeAvg_norm_quantumCharCoeff_sq P hL hle
  have hsub : Finset.Icc 1 ((3 * l - 2 * n) / 4) ⊆ Finset.Icc 1 l := fun N hN ↦ by
    rw [Finset.mem_Icc] at hN ⊢; omega
  have hsum_eq :
      (∑ N ∈ Finset.Icc 1 l, (2 : ℝ) ^ N *
        (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
          p.length = l ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero N } : ℝ)) =
      ∑ N ∈ Finset.Icc 1 ((3 * l - 2 * n) / 4), (2 : ℝ) ^ N * secondFamilyPsONReal n l N := by
    rw [← Finset.sum_subset hsub (fun N hNl hNnot ↦ by
      have hN1 : 1 ≤ N := (Finset.mem_Icc.mp hNl).1
      have hgt : 3 * l < 2 * n + 4 * N := by rw [Finset.mem_Icc] at hNnot; omega
      rw [card_primTwoEnc_secondFamily_eq_zero_of_gt hn hl0 hln hN1 hgt, Nat.cast_zero, mul_zero])]
    refine Finset.sum_congr rfl fun N hN ↦ ?_
    have hN0 : 0 < N := (Finset.mem_Icc.mp hN).1
    rw [card_primTwoEnc_secondFamily_real hn hl0 hln hN0]
  rw [card_primNoSelfInt_secondFamily_real hn hl0 hln, hsum_eq] at hvar
  exact hvar

/-- Riemann–Siegel symmetry of the coefficient variance about `l = n` on `C_n^+(1, 3)`
(`3 < n`). -/
theorem tendsto_timeAvg_norm_quantumCharCoeff_sq_secondFamily_symm {n l : ℕ} [NeZero n]
    (hn : 3 < n) (hl : l ≤ 2 * n) (L : Bond (Digraph.twoArcCirculant n 1 3) → ℝ)
    {v : ℝ}
    (hv : Filter.Tendsto
      (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
        ‖quantumCharCoeff (twoArcPortLabeling (n := n) (a₁ := 1) (a₂ := 3) (by decide) hn)
          L l k‖ ^ 2)
      Filter.atTop (nhds v)) :
    Filter.Tendsto
      (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
        ‖quantumCharCoeff (twoArcPortLabeling (n := n) (a₁ := 1) (a₂ := 3) (by decide) hn)
          L (2 * n - l) k‖ ^ 2)
      Filter.atTop (nhds v) := by
  let P := twoArcPortLabeling (n := n) (a₁ := 1) (a₂ := 3) (by decide) hn
  have hB : Fintype.card (Bond (Digraph.twoArcCirculant n 1 3)) = 2 * n :=
    card_bond_twoArcCirculant n 1 3 (by decide) hn
  have hl' : 2 * n - l ≤ Fintype.card (Bond (Digraph.twoArcCirculant n 1 3)) := by
    rw [hB]; omega
  have hfun : ∀ k : ℝ, ‖quantumCharCoeff P L (2 * n - l) k‖ ^ 2 =
      ‖quantumCharCoeff P L l k‖ ^ 2 := fun k ↦ by
    have hsym := norm_quantumCharCoeff_sq_symm P L hl' k
    rw [hB, Nat.sub_sub_self hl] at hsym
    exact hsym
  simp only [P] at hfun
  simp_rw [hfun]
  exact hv

end SecondFamilyVariance

/-! ### 3. Table 1 Verification (`C_n^+(1, 2)`, `5 ≤ n ≤ 10`) -/

section Table1

private lemma mk_firstFamilyTableRow {n l p0 : ℕ} {v : ℝ} [NeZero n] (hn5 : 5 ≤ n)
    (hl0 : 0 < l) (hln : l ≤ n)
    (hp0 : (if l < n then ((n : ℚ) / (l : ℚ)) * (Nat.choose l (n - l) : ℚ) else 2) = (p0 : ℚ))
    (hv : (1 / (2 : ℝ) ^ l) * (p0 : ℝ) = v) :
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 2) //
      p.length = l ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = p0 ∧
    ∀ L : Bond (Digraph.twoArcCirculant n 1 2) → ℝ, LinearIndependent ℚ L →
      Filter.Tendsto
        (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff
            (twoArcPortLabeling (n := n) (a₁ := 1) (a₂ := 2) (by decide) (by omega))
            L l k‖ ^ 2)
        Filter.atTop (nhds v) := by
  have hn : 2 < n := by omega
  have hp0_nat : Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 2) //
      p.length = l ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = p0 :=
    Nat.cast_inj.mp
      ((card_primitivePseudoOrbits_noSelfIntersection_firstFamily hn hl0 hln).trans hp0)
  refine ⟨hp0_nat, fun L hL ↦ ?_⟩
  have hvar := tendsto_timeAvg_norm_quantumCharCoeff_sq_firstFamily hn hl0 hln hL
  have hp0_r : (if l < n then ((n : ℝ) / (l : ℝ)) * (Nat.choose l (n - l) : ℝ) else 2) =
      (p0 : ℝ) := by
    have hcast := congrArg ((↑) : ℚ → ℝ) hp0
    split_ifs at hcast ⊢ <;> push_cast at hcast <;> exact hcast
  rw [hp0_r, hv] at hvar
  exact hvar

private lemma mk_firstFamilyZero {n l : ℕ} [NeZero n] (hn5 : 5 ≤ n) (hl0 : 0 < l)
    (hlt : 2 * l < n) :
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 2) //
      p.length = l ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 0 ∧
    ∀ L : Bond (Digraph.twoArcCirculant n 1 2) → ℝ, LinearIndependent ℚ L →
      Filter.Tendsto
        (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff
            (twoArcPortLabeling (n := n) (a₁ := 1) (a₂ := 2) (by decide) (by omega))
            L l k‖ ^ 2)
        Filter.atTop (nhds 0) := by
  have hln : l ≤ n := by omega
  have hlt_n : l < n := by omega
  have hc : Nat.choose l (n - l) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  exact mk_firstFamilyTableRow hn5 hl0 hln (by simp [hlt_n, hc]) (by simp)

/-- Exact verification of every nonzero row in Table 1 for `C_n^+(1, 2)`
with `5 ≤ n ≤ 10`: primitive self-intersection-free pseudo-orbit counts `|P_0^l|` and exact
characteristic-polynomial coefficient variances `<|a_l|^2>`. -/
theorem table1_firstFamily_variances :
    -- n = 5
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 5 1 2) //
        p.length = 3 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 5 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 5 1 2) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 5) (a₁ := 1) (a₂ := 2) (by decide)
            (by decide)) L 3 k‖ ^ 2) Filter.atTop (nhds (5 / 8 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 5 1 2) //
        p.length = 4 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 5 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 5 1 2) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 5) (a₁ := 1) (a₂ := 2) (by decide)
            (by decide)) L 4 k‖ ^ 2) Filter.atTop (nhds (5 / 16 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 5 1 2) //
        p.length = 5 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 2 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 5 1 2) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 5) (a₁ := 1) (a₂ := 2) (by decide)
            (by decide)) L 5 k‖ ^ 2) Filter.atTop (nhds (1 / 16 : ℝ))) ∧
    -- n = 6
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 6 1 2) //
        p.length = 3 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 2 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 6 1 2) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 6) (a₁ := 1) (a₂ := 2) (by decide)
            (by decide)) L 3 k‖ ^ 2) Filter.atTop (nhds (1 / 4 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 6 1 2) //
        p.length = 4 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 9 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 6 1 2) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 6) (a₁ := 1) (a₂ := 2) (by decide)
            (by decide)) L 4 k‖ ^ 2) Filter.atTop (nhds (9 / 16 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 6 1 2) //
        p.length = 5 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 6 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 6 1 2) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 6) (a₁ := 1) (a₂ := 2) (by decide)
            (by decide)) L 5 k‖ ^ 2) Filter.atTop (nhds (3 / 16 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 6 1 2) //
        p.length = 6 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 2 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 6 1 2) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 6) (a₁ := 1) (a₂ := 2) (by decide)
            (by decide)) L 6 k‖ ^ 2) Filter.atTop (nhds (1 / 32 : ℝ))) ∧
    -- n = 7
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 7 1 2) //
        p.length = 4 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 7 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 7 1 2) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 7) (a₁ := 1) (a₂ := 2) (by decide)
            (by decide)) L 4 k‖ ^ 2) Filter.atTop (nhds (7 / 16 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 7 1 2) //
        p.length = 5 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 14 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 7 1 2) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 7) (a₁ := 1) (a₂ := 2) (by decide)
            (by decide)) L 5 k‖ ^ 2) Filter.atTop (nhds (7 / 16 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 7 1 2) //
        p.length = 6 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 7 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 7 1 2) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 7) (a₁ := 1) (a₂ := 2) (by decide)
            (by decide)) L 6 k‖ ^ 2) Filter.atTop (nhds (7 / 64 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 7 1 2) //
        p.length = 7 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 2 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 7 1 2) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 7) (a₁ := 1) (a₂ := 2) (by decide)
            (by decide)) L 7 k‖ ^ 2) Filter.atTop (nhds (1 / 64 : ℝ))) ∧
    -- n = 8
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 8 1 2) //
        p.length = 4 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 2 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 8 1 2) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 8) (a₁ := 1) (a₂ := 2) (by decide)
            (by decide)) L 4 k‖ ^ 2) Filter.atTop (nhds (1 / 8 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 8 1 2) //
        p.length = 5 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 16 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 8 1 2) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 8) (a₁ := 1) (a₂ := 2) (by decide)
            (by decide)) L 5 k‖ ^ 2) Filter.atTop (nhds (1 / 2 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 8 1 2) //
        p.length = 6 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 20 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 8 1 2) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 8) (a₁ := 1) (a₂ := 2) (by decide)
            (by decide)) L 6 k‖ ^ 2) Filter.atTop (nhds (5 / 16 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 8 1 2) //
        p.length = 7 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 8 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 8 1 2) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 8) (a₁ := 1) (a₂ := 2) (by decide)
            (by decide)) L 7 k‖ ^ 2) Filter.atTop (nhds (1 / 16 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 8 1 2) //
        p.length = 8 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 2 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 8 1 2) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 8) (a₁ := 1) (a₂ := 2) (by decide)
            (by decide)) L 8 k‖ ^ 2) Filter.atTop (nhds (1 / 128 : ℝ))) ∧
    -- n = 9
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 9 1 2) //
        p.length = 5 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 9 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 9 1 2) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 9) (a₁ := 1) (a₂ := 2) (by decide)
            (by decide)) L 5 k‖ ^ 2) Filter.atTop (nhds (9 / 32 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 9 1 2) //
        p.length = 6 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 30 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 9 1 2) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 9) (a₁ := 1) (a₂ := 2) (by decide)
            (by decide)) L 6 k‖ ^ 2) Filter.atTop (nhds (15 / 32 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 9 1 2) //
        p.length = 7 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 27 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 9 1 2) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 9) (a₁ := 1) (a₂ := 2) (by decide)
            (by decide)) L 7 k‖ ^ 2) Filter.atTop (nhds (27 / 128 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 9 1 2) //
        p.length = 8 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 9 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 9 1 2) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 9) (a₁ := 1) (a₂ := 2) (by decide)
            (by decide)) L 8 k‖ ^ 2) Filter.atTop (nhds (9 / 256 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 9 1 2) //
        p.length = 9 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 2 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 9 1 2) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 9) (a₁ := 1) (a₂ := 2) (by decide)
            (by decide)) L 9 k‖ ^ 2) Filter.atTop (nhds (1 / 256 : ℝ))) ∧
    -- n = 10
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 10 1 2) //
        p.length = 5 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 2 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 10 1 2) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 10) (a₁ := 1) (a₂ := 2) (by decide)
            (by decide)) L 5 k‖ ^ 2) Filter.atTop (nhds (1 / 16 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 10 1 2) //
        p.length = 6 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 25 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 10 1 2) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 10) (a₁ := 1) (a₂ := 2) (by decide)
            (by decide)) L 6 k‖ ^ 2) Filter.atTop (nhds (25 / 64 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 10 1 2) //
        p.length = 7 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 50 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 10 1 2) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 10) (a₁ := 1) (a₂ := 2) (by decide)
            (by decide)) L 7 k‖ ^ 2) Filter.atTop (nhds (25 / 64 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 10 1 2) //
        p.length = 8 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 35 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 10 1 2) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 10) (a₁ := 1) (a₂ := 2) (by decide)
            (by decide)) L 8 k‖ ^ 2) Filter.atTop (nhds (35 / 256 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 10 1 2) //
        p.length = 9 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 10 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 10 1 2) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 10) (a₁ := 1) (a₂ := 2) (by decide)
            (by decide)) L 9 k‖ ^ 2) Filter.atTop (nhds (5 / 256 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 10 1 2) //
        p.length = 10 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 2 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 10 1 2) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 10) (a₁ := 1) (a₂ := 2) (by decide)
            (by decide)) L 10 k‖ ^ 2) Filter.atTop (nhds (1 / 512 : ℝ))) := by
  refine ⟨
    mk_firstFamilyTableRow (n := 5) (l := 3) (by decide) (by decide) (by decide)
      (by norm_num [Nat.choose]) (by norm_num),
    mk_firstFamilyTableRow (n := 5) (l := 4) (by decide) (by decide) (by decide)
      (by norm_num [Nat.choose]) (by norm_num),
    mk_firstFamilyTableRow (n := 5) (l := 5) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num),
    mk_firstFamilyTableRow (n := 6) (l := 3) (by decide) (by decide) (by decide)
      (by norm_num [Nat.choose]) (by norm_num),
    mk_firstFamilyTableRow (n := 6) (l := 4) (by decide) (by decide) (by decide)
      (by norm_num [Nat.choose]) (by norm_num),
    mk_firstFamilyTableRow (n := 6) (l := 5) (by decide) (by decide) (by decide)
      (by norm_num [Nat.choose]) (by norm_num),
    mk_firstFamilyTableRow (n := 6) (l := 6) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num),
    mk_firstFamilyTableRow (n := 7) (l := 4) (by decide) (by decide) (by decide)
      (by norm_num [Nat.choose]) (by norm_num),
    mk_firstFamilyTableRow (n := 7) (l := 5) (by decide) (by decide) (by decide)
      (by norm_num [Nat.choose]) (by norm_num),
    mk_firstFamilyTableRow (n := 7) (l := 6) (by decide) (by decide) (by decide)
      (by norm_num [Nat.choose]) (by norm_num),
    mk_firstFamilyTableRow (n := 7) (l := 7) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num),
    mk_firstFamilyTableRow (n := 8) (l := 4) (by decide) (by decide) (by decide)
      (by norm_num [Nat.choose]) (by norm_num),
    mk_firstFamilyTableRow (n := 8) (l := 5) (by decide) (by decide) (by decide)
      (by norm_num [Nat.choose]) (by norm_num),
    mk_firstFamilyTableRow (n := 8) (l := 6) (by decide) (by decide) (by decide)
      (by norm_num [Nat.choose]) (by norm_num),
    mk_firstFamilyTableRow (n := 8) (l := 7) (by decide) (by decide) (by decide)
      (by norm_num [Nat.choose]) (by norm_num),
    mk_firstFamilyTableRow (n := 8) (l := 8) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num),
    mk_firstFamilyTableRow (n := 9) (l := 5) (by decide) (by decide) (by decide)
      (by norm_num [Nat.choose]) (by norm_num),
    mk_firstFamilyTableRow (n := 9) (l := 6) (by decide) (by decide) (by decide)
      (by norm_num [Nat.choose]) (by norm_num),
    mk_firstFamilyTableRow (n := 9) (l := 7) (by decide) (by decide) (by decide)
      (by norm_num [Nat.choose]) (by norm_num),
    mk_firstFamilyTableRow (n := 9) (l := 8) (by decide) (by decide) (by decide)
      (by norm_num [Nat.choose]) (by norm_num),
    mk_firstFamilyTableRow (n := 9) (l := 9) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num),
    mk_firstFamilyTableRow (n := 10) (l := 5) (by decide) (by decide) (by decide)
      (by norm_num [Nat.choose]) (by norm_num),
    mk_firstFamilyTableRow (n := 10) (l := 6) (by decide) (by decide) (by decide)
      (by norm_num [Nat.choose]) (by norm_num),
    mk_firstFamilyTableRow (n := 10) (l := 7) (by decide) (by decide) (by decide)
      (by norm_num [Nat.choose]) (by norm_num),
    mk_firstFamilyTableRow (n := 10) (l := 8) (by decide) (by decide) (by decide)
      (by norm_num [Nat.choose]) (by norm_num),
    mk_firstFamilyTableRow (n := 10) (l := 9) (by decide) (by decide) (by decide)
      (by norm_num [Nat.choose]) (by norm_num),
    mk_firstFamilyTableRow (n := 10) (l := 10) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num)⟩

/-- All entries omitted from Table 1 for `5 ≤ n ≤ 10`, `1 ≤ l ≤ n` have
zero primitive pseudo orbits and zero coefficient variance. -/
theorem table1_firstFamily_zero_variances :
    ∀ n ∈ ({5, 6, 7, 8, 9, 10} : Finset ℕ), [NeZero n] → ∀ l ∈ Finset.Icc 1 n, 2 * l < n →
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 2) //
        p.length = l ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 0 ∧
      ∀ (hn : 2 < n) (L : Bond (Digraph.twoArcCirculant n 1 2) → ℝ), LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := n) (a₁ := 1) (a₂ := 2) (by decide) hn)
            L l k‖ ^ 2) Filter.atTop (nhds 0) := by
  intro n hn _ l hl h2l
  have hn5 : 5 ≤ n := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hl0 : 0 < l := (Finset.mem_Icc.mp hl).1
  have hmk := mk_firstFamilyZero hn5 hl0 h2l
  exact ⟨hmk.1, fun _ L hL ↦ hmk.2 L hL⟩

end Table1

/-! ### 4. Table 2 Verification (`C_n^+(1, 3)`, `5 ≤ n ≤ 10`) -/

section Table2

private lemma mk_secondFamilyTableRow {n l p0 p1 p2 : ℕ} {v : ℝ} [NeZero n] (hn5 : 5 ≤ n)
    (hn10 : n ≤ 10) (hl0 : 0 < l) (hln : l ≤ n)
    (hp0 : (if l < n then
        ((n : ℚ) / (l : ℚ)) * (fracChoose (l : ℤ) 1 ((n : ℤ) - (l : ℤ)) 2 : ℚ) +
          ((2 * (n : ℚ)) / (l : ℚ)) * (fracChoose (l : ℤ) 2 ((n : ℤ) - (l : ℤ)) 1 : ℚ)
      else if Odd n then 2 else 4) = (p0 : ℚ))
    (hp1 : (2 : ℚ) ^ 1 * ((n : ℚ) / (1 : ℚ)) *
        (fracChoose ((l : ℤ) - 2) 2 ((n : ℤ) - (l : ℤ) + 1) 1 : ℚ) *
        (fracChoose ((l : ℤ) - 4) 2 0 1 : ℚ) = (p1 : ℚ))
    (hp2 : (2 : ℚ) ^ 2 * ((n : ℚ) / (2 : ℚ)) *
        (fracChoose ((l : ℤ) - 4) 2 ((n : ℤ) - (l : ℤ) + 2) 1 : ℚ) *
        (fracChoose ((l : ℤ) - 6) 2 1 1 : ℚ) = (p2 : ℚ))
    (hv : ((p0 : ℝ) + 2 * (p1 : ℝ) + 4 * (p2 : ℝ)) / (2 : ℝ) ^ l = v) :
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
      p.length = l ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = p0 ∧
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
      p.length = l ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 1 } = p1 ∧
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
      p.length = l ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 2 } = p2 ∧
    ∀ L : Bond (Digraph.twoArcCirculant n 1 3) → ℝ, LinearIndependent ℚ L →
      Filter.Tendsto
        (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff
            (twoArcPortLabeling (n := n) (a₁ := 1) (a₂ := 3) (by decide) (by omega))
            L l k‖ ^ 2)
        Filter.atTop (nhds v) := by
  have hn : 3 < n := by omega
  have hp0_nat : Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
      p.length = l ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = p0 :=
    Nat.cast_inj.mp ((card_primitivePseudoOrbits_noSelfIntersection_secondFamily hn hl0 hln).trans
      hp0)
  have hp1_nat : Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
      p.length = l ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 1 } = p1 :=
    Nat.cast_inj.mp ((card_primitivePseudoOrbits_twoEncounters_secondFamily hn hl0 hln
      (by decide)).trans (by
        push_cast; rw [show (l : ℤ) - 2 - 2 = (l : ℤ) - 4 by ring]; exact hp1))
  have hp2_nat : Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
      p.length = l ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 2 } = p2 :=
    Nat.cast_inj.mp ((card_primitivePseudoOrbits_twoEncounters_secondFamily hn hl0 hln
      (by decide)).trans (by
        push_cast; rw [show (l : ℤ) - 4 - 2 = (l : ℤ) - 6 by ring]; exact hp2))
  refine ⟨hp0_nat, hp1_nat, hp2_nat, fun L hL ↦ ?_⟩
  have hle : l ≤ Fintype.card (Bond (Digraph.twoArcCirculant n 1 3)) := by
    rw [card_bond_twoArcCirculant n 1 3 (by decide) hn]; omega
  have hvar := tendsto_timeAvg_norm_quantumCharCoeff_sq
    (twoArcPortLabeling (n := n) (a₁ := 1) (a₂ := 3) (by decide) hn) hL hle
  have hsub12 : Finset.Icc 1 2 ⊆ Finset.Icc 1 (max l 2) := fun N hN ↦ by
    rw [Finset.mem_Icc] at hN ⊢; omega
  have hsum :
      (∑ N ∈ Finset.Icc 1 l, (2 : ℝ) ^ N *
        (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
          p.length = l ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero N } : ℝ)) =
      2 * (p1 : ℝ) + 4 * (p2 : ℝ) := by
    have h12 : ∀ N ∈ Finset.Icc 1 (max l 2), N ∉ Finset.Icc 1 l →
        (2 : ℝ) ^ N *
          (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
            p.length = l ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero N } : ℝ) = 0 := by
      intro N hN hnot
      rw [Finset.mem_Icc] at hN hnot
      have hgt : 3 * l < 2 * n + 4 * N := by omega
      rw [card_primTwoEnc_secondFamily_eq_zero_of_gt hn hl0 hln (by omega) hgt, Nat.cast_zero,
        mul_zero]
    have h12' : ∀ N ∈ Finset.Icc 1 (max l 2), N ∉ Finset.Icc 1 2 →
        (2 : ℝ) ^ N *
          (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
            p.length = l ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero N } : ℝ) = 0 := by
      intro N hN hnot
      rw [Finset.mem_Icc] at hN hnot
      have hgt : 3 * l < 2 * n + 4 * N := by omega
      rw [card_primTwoEnc_secondFamily_eq_zero_of_gt hn hl0 hln (by omega) hgt, Nat.cast_zero,
        mul_zero]
    have hsub_l : Finset.Icc 1 l ⊆ Finset.Icc 1 (max l 2) := fun N hN ↦ by
      rw [Finset.mem_Icc] at hN ⊢; omega
    rw [Finset.sum_subset hsub_l h12, ← Finset.sum_subset hsub12 h12',
      show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) from by decide,
      Finset.sum_pair (by decide), hp1_nat, hp2_nat]
    norm_num
  have hv' : (1 / (2 : ℝ) ^ l) * ((p0 : ℝ) + (2 * (p1 : ℝ) + 4 * (p2 : ℝ))) = v := by
    rw [← hv]; ring
  rw [hp0_nat, hsum, hv'] at hvar
  exact hvar

/-- Exact verification of every nonzero row in Table 2 for `C_n^+(1, 3)`
with `5 ≤ n ≤ 10`: counts `|P_0^l|`, `|P̂_1^l|`, `|P̂_2^l|`, and exact characteristic-polynomial
coefficient variances `<|a_l|^2>`. -/
theorem table2_secondFamily_variances :
    -- n = 5
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 5 1 3) //
        p.length = 3 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 5 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 5 1 3) //
        p.length = 3 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 1 } = 0 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 5 1 3) //
        p.length = 3 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 2 } = 0 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 5 1 3) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 5) (a₁ := 1) (a₂ := 3) (by decide)
            (by decide)) L 3 k‖ ^ 2) Filter.atTop (nhds (5 / 8 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 5 1 3) //
        p.length = 4 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 5 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 5 1 3) //
        p.length = 4 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 1 } = 0 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 5 1 3) //
        p.length = 4 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 2 } = 0 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 5 1 3) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 5) (a₁ := 1) (a₂ := 3) (by decide)
            (by decide)) L 4 k‖ ^ 2) Filter.atTop (nhds (5 / 16 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 5 1 3) //
        p.length = 5 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 2 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 5 1 3) //
        p.length = 5 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 1 } = 0 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 5 1 3) //
        p.length = 5 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 2 } = 0 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 5 1 3) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 5) (a₁ := 1) (a₂ := 3) (by decide)
            (by decide)) L 5 k‖ ^ 2) Filter.atTop (nhds (1 / 16 : ℝ))) ∧
    -- n = 6
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 6 1 3) //
        p.length = 2 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 3 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 6 1 3) //
        p.length = 2 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 1 } = 0 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 6 1 3) //
        p.length = 2 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 2 } = 0 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 6 1 3) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 6) (a₁ := 1) (a₂ := 3) (by decide)
            (by decide)) L 2 k‖ ^ 2) Filter.atTop (nhds (3 / 4 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 6 1 3) //
        p.length = 4 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 9 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 6 1 3) //
        p.length = 4 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 1 } = 0 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 6 1 3) //
        p.length = 4 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 2 } = 0 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 6 1 3) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 6) (a₁ := 1) (a₂ := 3) (by decide)
            (by decide)) L 4 k‖ ^ 2) Filter.atTop (nhds (9 / 16 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 6 1 3) //
        p.length = 6 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 4 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 6 1 3) //
        p.length = 6 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 1 } = 24 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 6 1 3) //
        p.length = 6 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 2 } = 0 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 6 1 3) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 6) (a₁ := 1) (a₂ := 3) (by decide)
            (by decide)) L 6 k‖ ^ 2) Filter.atTop (nhds (13 / 16 : ℝ))) ∧
    -- n = 7
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 7 1 3) //
        p.length = 3 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 7 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 7 1 3) //
        p.length = 3 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 1 } = 0 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 7 1 3) //
        p.length = 3 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 2 } = 0 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 7 1 3) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 7) (a₁ := 1) (a₂ := 3) (by decide)
            (by decide)) L 3 k‖ ^ 2) Filter.atTop (nhds (7 / 8 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 7 1 3) //
        p.length = 5 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 7 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 7 1 3) //
        p.length = 5 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 1 } = 0 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 7 1 3) //
        p.length = 5 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 2 } = 0 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 7 1 3) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 7) (a₁ := 1) (a₂ := 3) (by decide)
            (by decide)) L 5 k‖ ^ 2) Filter.atTop (nhds (7 / 32 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 7 1 3) //
        p.length = 6 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 7 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 7 1 3) //
        p.length = 6 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 1 } = 14 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 7 1 3) //
        p.length = 6 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 2 } = 0 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 7 1 3) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 7) (a₁ := 1) (a₂ := 3) (by decide)
            (by decide)) L 6 k‖ ^ 2) Filter.atTop (nhds (35 / 64 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 7 1 3) //
        p.length = 7 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 2 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 7 1 3) //
        p.length = 7 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 1 } = 0 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 7 1 3) //
        p.length = 7 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 2 } = 0 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 7 1 3) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 7) (a₁ := 1) (a₂ := 3) (by decide)
            (by decide)) L 7 k‖ ^ 2) Filter.atTop (nhds (1 / 64 : ℝ))) ∧
    -- n = 8
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 8 1 3) //
        p.length = 4 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 12 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 8 1 3) //
        p.length = 4 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 1 } = 0 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 8 1 3) //
        p.length = 4 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 2 } = 0 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 8 1 3) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 8) (a₁ := 1) (a₂ := 3) (by decide)
            (by decide)) L 4 k‖ ^ 2) Filter.atTop (nhds (3 / 4 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 8 1 3) //
        p.length = 6 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 16 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 8 1 3) //
        p.length = 6 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 1 } = 0 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 8 1 3) //
        p.length = 6 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 2 } = 0 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 8 1 3) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 8) (a₁ := 1) (a₂ := 3) (by decide)
            (by decide)) L 6 k‖ ^ 2) Filter.atTop (nhds (1 / 4 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 8 1 3) //
        p.length = 8 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 4 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 8 1 3) //
        p.length = 8 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 1 } = 48 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 8 1 3) //
        p.length = 8 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 2 } = 16 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 8 1 3) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 8) (a₁ := 1) (a₂ := 3) (by decide)
            (by decide)) L 8 k‖ ^ 2) Filter.atTop (nhds (41 / 64 : ℝ))) ∧
    -- n = 9
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 9 1 3) //
        p.length = 3 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 3 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 9 1 3) //
        p.length = 3 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 1 } = 0 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 9 1 3) //
        p.length = 3 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 2 } = 0 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 9 1 3) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 9) (a₁ := 1) (a₂ := 3) (by decide)
            (by decide)) L 3 k‖ ^ 2) Filter.atTop (nhds (3 / 8 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 9 1 3) //
        p.length = 5 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 18 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 9 1 3) //
        p.length = 5 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 1 } = 0 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 9 1 3) //
        p.length = 5 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 2 } = 0 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 9 1 3) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 9) (a₁ := 1) (a₂ := 3) (by decide)
            (by decide)) L 5 k‖ ^ 2) Filter.atTop (nhds (9 / 16 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 9 1 3) //
        p.length = 6 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 3 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 9 1 3) //
        p.length = 6 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 1 } = 0 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 9 1 3) //
        p.length = 6 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 2 } = 0 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 9 1 3) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 9) (a₁ := 1) (a₂ := 3) (by decide)
            (by decide)) L 6 k‖ ^ 2) Filter.atTop (nhds (3 / 64 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 9 1 3) //
        p.length = 7 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 9 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 9 1 3) //
        p.length = 7 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 1 } = 0 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 9 1 3) //
        p.length = 7 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 2 } = 0 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 9 1 3) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 9) (a₁ := 1) (a₂ := 3) (by decide)
            (by decide)) L 7 k‖ ^ 2) Filter.atTop (nhds (9 / 128 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 9 1 3) //
        p.length = 8 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 9 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 9 1 3) //
        p.length = 8 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 1 } = 54 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 9 1 3) //
        p.length = 8 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 2 } = 0 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 9 1 3) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 9) (a₁ := 1) (a₂ := 3) (by decide)
            (by decide)) L 8 k‖ ^ 2) Filter.atTop (nhds (117 / 256 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 9 1 3) //
        p.length = 9 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 2 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 9 1 3) //
        p.length = 9 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 1 } = 0 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 9 1 3) //
        p.length = 9 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 2 } = 0 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 9 1 3) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 9) (a₁ := 1) (a₂ := 3) (by decide)
            (by decide)) L 9 k‖ ^ 2) Filter.atTop (nhds (1 / 256 : ℝ))) ∧
    -- n = 10
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 10 1 3) //
        p.length = 4 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 10 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 10 1 3) //
        p.length = 4 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 1 } = 0 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 10 1 3) //
        p.length = 4 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 2 } = 0 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 10 1 3) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 10) (a₁ := 1) (a₂ := 3) (by decide)
            (by decide)) L 4 k‖ ^ 2) Filter.atTop (nhds (5 / 8 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 10 1 3) //
        p.length = 6 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 25 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 10 1 3) //
        p.length = 6 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 1 } = 0 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 10 1 3) //
        p.length = 6 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 2 } = 0 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 10 1 3) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 10) (a₁ := 1) (a₂ := 3) (by decide)
            (by decide)) L 6 k‖ ^ 2) Filter.atTop (nhds (25 / 64 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 10 1 3) //
        p.length = 8 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 25 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 10 1 3) //
        p.length = 8 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 1 } = 20 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 10 1 3) //
        p.length = 8 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 2 } = 0 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 10 1 3) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 10) (a₁ := 1) (a₂ := 3) (by decide)
            (by decide)) L 8 k‖ ^ 2) Filter.atTop (nhds (65 / 256 : ℝ))) ∧
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 10 1 3) //
        p.length = 10 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 4 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 10 1 3) //
        p.length = 10 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 1 } = 80 ∧
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 10 1 3) //
        p.length = 10 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 2 } = 120 ∧
      ∀ L : Bond (Digraph.twoArcCirculant 10 1 3) → ℝ, LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := 10) (a₁ := 1) (a₂ := 3) (by decide)
            (by decide)) L 10 k‖ ^ 2) Filter.atTop (nhds (161 / 256 : ℝ))) := by
  refine ⟨
    mk_secondFamilyTableRow (n := 5) (l := 3) (by decide) (by decide) (by decide) (by decide)
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by norm_num),
    mk_secondFamilyTableRow (n := 5) (l := 4) (by decide) (by decide) (by decide) (by decide)
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by norm_num),
    mk_secondFamilyTableRow (n := 5) (l := 5) (by decide) (by decide) (by decide) (by decide)
      (by simp [show Odd 5 from ⟨2, rfl⟩])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by norm_num),
    mk_secondFamilyTableRow (n := 6) (l := 2) (by decide) (by decide) (by decide) (by decide)
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by norm_num),
    mk_secondFamilyTableRow (n := 6) (l := 4) (by decide) (by decide) (by decide) (by decide)
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by norm_num),
    mk_secondFamilyTableRow (n := 6) (l := 6) (by decide) (by decide) (by decide) (by decide)
      (by simp [show ¬ Odd 6 by decide])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by norm_num),
    mk_secondFamilyTableRow (n := 7) (l := 3) (by decide) (by decide) (by decide) (by decide)
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by norm_num),
    mk_secondFamilyTableRow (n := 7) (l := 5) (by decide) (by decide) (by decide) (by decide)
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by norm_num),
    mk_secondFamilyTableRow (n := 7) (l := 6) (by decide) (by decide) (by decide) (by decide)
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by norm_num),
    mk_secondFamilyTableRow (n := 7) (l := 7) (by decide) (by decide) (by decide) (by decide)
      (by simp [show Odd 7 from ⟨3, rfl⟩])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by norm_num),
    mk_secondFamilyTableRow (n := 8) (l := 4) (by decide) (by decide) (by decide) (by decide)
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by norm_num),
    mk_secondFamilyTableRow (n := 8) (l := 6) (by decide) (by decide) (by decide) (by decide)
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by norm_num),
    mk_secondFamilyTableRow (n := 8) (l := 8) (by decide) (by decide) (by decide) (by decide)
      (by simp [show ¬ Odd 8 by decide])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by norm_num),
    mk_secondFamilyTableRow (n := 9) (l := 3) (by decide) (by decide) (by decide) (by decide)
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by norm_num),
    mk_secondFamilyTableRow (n := 9) (l := 5) (by decide) (by decide) (by decide) (by decide)
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by norm_num),
    mk_secondFamilyTableRow (n := 9) (l := 6) (by decide) (by decide) (by decide) (by decide)
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by norm_num),
    mk_secondFamilyTableRow (n := 9) (l := 7) (by decide) (by decide) (by decide) (by decide)
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by norm_num),
    mk_secondFamilyTableRow (n := 9) (l := 8) (by decide) (by decide) (by decide) (by decide)
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by norm_num),
    mk_secondFamilyTableRow (n := 9) (l := 9) (by decide) (by decide) (by decide) (by decide)
      (by simp [show Odd 9 from ⟨4, rfl⟩])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by norm_num),
    mk_secondFamilyTableRow (n := 10) (l := 4) (by decide) (by decide) (by decide) (by decide)
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by norm_num),
    mk_secondFamilyTableRow (n := 10) (l := 6) (by decide) (by decide) (by decide) (by decide)
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by norm_num),
    mk_secondFamilyTableRow (n := 10) (l := 8) (by decide) (by decide) (by decide) (by decide)
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by norm_num),
    mk_secondFamilyTableRow (n := 10) (l := 10) (by decide) (by decide) (by decide) (by decide)
      (by simp [show ¬ Odd 10 by decide])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose])
      (by norm_num)⟩

private lemma mk_secondFamilyZero {n l : ℕ} [NeZero n] (hn5 : 5 ≤ n) (hn10 : n ≤ 10)
    (hl0 : 0 < l) (hln : l ≤ n)
    (h0 : fracChoose (l : ℤ) 1 ((n : ℤ) - (l : ℤ)) 2 = 0 ∧
          fracChoose (l : ℤ) 2 ((n : ℤ) - (l : ℤ)) 1 = 0 ∧
          fracChoose ((l : ℤ) - 2) 2 ((n : ℤ) - (l : ℤ) + 1) 1 = 0)
    (hlt : l < n) :
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
      p.length = l ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 0 ∧
    (∀ N : ℕ, 0 < N →
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
        p.length = l ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero N } = 0) ∧
    ∀ (hn : 3 < n) (L : Bond (Digraph.twoArcCirculant n 1 3) → ℝ), LinearIndependent ℚ L →
      Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
        ‖quantumCharCoeff
          (twoArcPortLabeling (n := n) (a₁ := 1) (a₂ := 3) (by decide) hn)
          L l k‖ ^ 2) Filter.atTop (nhds 0) := by
  have hrow := mk_secondFamilyTableRow (n := n) (l := l) (p0 := 0) (p1 := 0) (p2 := 0) (v := 0)
    hn5 hn10 hl0 hln (by simp [hlt, h0.1, h0.2.1]) (by simp [h0.2.2]) (by
      have hc : fracChoose ((l : ℤ) - 4) 2 ((n : ℤ) - (l : ℤ) + 2) 1 = 0 := by
        by_contra hne
        have hpos : 0 < fracChoose ((l : ℤ) - 4) 2 ((n : ℤ) - (l : ℤ) + 2) 1 :=
          Nat.pos_of_ne_zero hne
        have hle := le_of_fracChoose_pos hpos
        have hp := fracChoose_pos_iff.mp hpos
        have hpos1 : 0 < fracChoose ((l : ℤ) - 2) 2 ((n : ℤ) - (l : ℤ) + 1) 1 := by
          rw [fracChoose_pos_iff]
          refine ⟨by decide, by decide, ?_, one_dvd _, by omega, by omega, by omega⟩
          obtain ⟨q, hq⟩ := hp.2.2.1
          exact ⟨q + 1, by omega⟩
        omega
      simp [hc]) (by norm_num)
  refine ⟨hrow.1, fun N hN ↦ ?_, fun _ L hL ↦ hrow.2.2.2 L hL⟩
  rcases eq_or_ne N 1 with rfl | h1
  · exact hrow.2.1
  · rcases eq_or_ne N 2 with rfl | h2
    · exact hrow.2.2.1
    · exact card_primTwoEnc_secondFamily_eq_zero_of_gt (by omega) hl0 hln hN (by omega)

/-- All entries omitted from Table 2 for `5 ≤ n ≤ 10`, `1 ≤ l ≤ n` have
zero primitive pseudo orbits of all relevant classes and zero coefficient variance. -/
theorem table2_secondFamily_zero_variances :
    ∀ n ∈ ({5, 6, 7, 8, 9, 10} : Finset ℕ), [NeZero n] → ∀ l ∈ Finset.Icc 1 n,
      ((n = 5 ∧ l ∈ ({1, 2} : Finset ℕ)) ∨
       (n = 6 ∧ l ∈ ({1, 3, 5} : Finset ℕ)) ∨
       (n = 7 ∧ l ∈ ({1, 2, 4} : Finset ℕ)) ∨
       (n = 8 ∧ l ∈ ({1, 2, 3, 5, 7} : Finset ℕ)) ∨
       (n = 9 ∧ l ∈ ({1, 2, 4} : Finset ℕ)) ∨
       (n = 10 ∧ l ∈ ({1, 2, 3, 5, 7, 9} : Finset ℕ))) →
      Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
        p.length = l ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 0 ∧
      (∀ N : ℕ, 0 < N →
        Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
          p.length = l ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero N } = 0) ∧
      ∀ (hn : 3 < n) (L : Bond (Digraph.twoArcCirculant n 1 3) → ℝ), LinearIndependent ℚ L →
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ k in (0 : ℝ)..T,
          ‖quantumCharCoeff (twoArcPortLabeling (n := n) (a₁ := 1) (a₂ := 3) (by decide) hn)
            L l k‖ ^ 2) Filter.atTop (nhds 0) := by
  intro n _ _ l _ hcase
  rcases hcase with ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl <;>
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact mk_secondFamilyZero (by decide) (by decide) (by decide) (by decide)
      (by simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; decide) (by decide)

end Table2

/-! ### 5. Appendix B Erratum Witness (`n = 6, l = 6`) -/

section AppendixBErratum

private lemma simpleCircuit6_props (c : Circuit (Digraph.twoArcCirculant 6 1 3))
    (hlen : c.vertices.length = 6) (hnodup : c.vertices.Nodup) :
    let p : PseudoOrbit (Digraph.twoArcCirculant 6 1 3) := ⟨{PeriodicOrbit.mk c}⟩
    p.length = 6 ∧ p.IsPrimitive ∧ p.NoSelfIntersection ∧
      ∀ N : ℕ, 0 < N → ¬ p.OnlyTwoEncountersOfLengthZero N := by
  intro p
  have hns : p.NoSelfIntersection := by
    rw [PseudoOrbit.noSelfIntersection_def, PseudoOrbit.vertices_def, Multiset.map_singleton,
      Multiset.sum_singleton, PeriodicOrbit.vertices_mk]
    exact Multiset.coe_nodup.mpr hnodup
  have hprim : p.IsPrimitive :=
    PseudoOrbit.isPrimitive_of_nodup_bonds
      (Multiset.Nodup.of_map Bond.origin (p.map_origin_bonds ▸ hns))
  refine ⟨by simp [p, PseudoOrbit.length_def, Circuit.length_def, hlen], hprim, hns,
    fun N hN h2 ↦ ?_⟩
  have h0 := (PseudoOrbit.noSelfIntersection_iff_onlyTwoEncounters_zero p).mp hns
  have hc0 := h0.2.2; have hcN := h2.2.2; omega

/-- Explicit Appendix B erratum witness on `C_6^+(1, 3)` (`n = 6, l = 6`): the three orbits
`(012345)`, `(014523)`, and `(034125)` are pairwise distinct self-intersection-free primitive
pseudo orbits of length `6`, so none of them has `N > 0` 2-encounters of length zero despite
being repeated under `\textit{One 2-encounter of length 0} (24 orbits)` at lines 1532–1559. -/
theorem appendixB_n6_l6_noSelfInt_repeat_witness :
    ∃ p₁ p₂ p₃ : PseudoOrbit (Digraph.twoArcCirculant 6 1 3),
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
      (p₁.length = 6 ∧ p₁.IsPrimitive ∧ p₁.NoSelfIntersection ∧
        ∀ N : ℕ, 0 < N → ¬ p₁.OnlyTwoEncountersOfLengthZero N) ∧
      (p₂.length = 6 ∧ p₂.IsPrimitive ∧ p₂.NoSelfIntersection ∧
        ∀ N : ℕ, 0 < N → ¬ p₂.OnlyTwoEncountersOfLengthZero N) ∧
      (p₃.length = 6 ∧ p₃.IsPrimitive ∧ p₃.NoSelfIntersection ∧
        ∀ N : ℕ, 0 < N → ¬ p₃.OnlyTwoEncountersOfLengthZero N) := by
  let c₁ : Circuit (Digraph.twoArcCirculant 6 1 3) :=
    ⟨[(0 : ZMod 6), 1, 2, 3, 4, 5], by simp, by decide, by decide⟩
  let c₂ : Circuit (Digraph.twoArcCirculant 6 1 3) :=
    ⟨[(0 : ZMod 6), 1, 4, 5, 2, 3], by simp, by decide, by decide⟩
  let c₃ : Circuit (Digraph.twoArcCirculant 6 1 3) :=
    ⟨[(0 : ZMod 6), 3, 4, 1, 2, 5], by simp, by decide, by decide⟩
  let p₁ : PseudoOrbit (Digraph.twoArcCirculant 6 1 3) := ⟨{PeriodicOrbit.mk c₁}⟩
  let p₂ : PseudoOrbit (Digraph.twoArcCirculant 6 1 3) := ⟨{PeriodicOrbit.mk c₂}⟩
  let p₃ : PseudoOrbit (Digraph.twoArcCirculant 6 1 3) := ⟨{PeriodicOrbit.mk c₃}⟩
  have hmem_bonds : ∀ {c : Circuit (Digraph.twoArcCirculant 6 1 3)} {b : Bond _},
      b ∈ (⟨{PeriodicOrbit.mk c}⟩ : PseudoOrbit _).bonds ↔
        ∃ i : Fin c.length, c.bondAt i = b := fun {c b} ↦ by
    simp [PseudoOrbit.bonds_def, c.bonds_def]
  have h12_1 : (⟨(1 : ZMod 6), 2, by decide⟩ : Bond _) ∈ p₁.bonds :=
    hmem_bonds.mpr ⟨⟨1, by decide⟩, by ext <;> decide⟩
  have hc2 : ∀ k : Fin 6, ([(0 : ZMod 6), 1, 4, 5, 2, 3][k.1],
      [(0 : ZMod 6), 1, 4, 5, 2, 3][(k.1 + 1) % 6]'(Nat.mod_lt _ (by decide))) ≠ (1, 2) :=
    by decide
  have hc3 : ∀ k : Fin 6, ([(0 : ZMod 6), 3, 4, 1, 2, 5][k.1],
      [(0 : ZMod 6), 3, 4, 1, 2, 5][(k.1 + 1) % 6]'(Nat.mod_lt _ (by decide))) ≠ (0, 1) :=
    by decide
  have h12_2 : (⟨(1 : ZMod 6), 2, by decide⟩ : Bond _) ∉ p₂.bonds := fun h ↦ by
    obtain ⟨⟨i, hi⟩, hEq⟩ := hmem_bonds.mp h
    have ho := congrArg Bond.origin hEq
    have ht := congrArg Bond.term hEq
    rw [Circuit.bondAt_origin] at ho
    rw [Circuit.bondAt_term] at ht
    exact hc2 ⟨i, hi⟩ (Prod.ext ho ht)
  have h01_1 : (⟨(0 : ZMod 6), 1, by decide⟩ : Bond _) ∈ p₁.bonds :=
    hmem_bonds.mpr ⟨⟨0, by decide⟩, by ext <;> decide⟩
  have h01_2 : (⟨(0 : ZMod 6), 1, by decide⟩ : Bond _) ∈ p₂.bonds :=
    hmem_bonds.mpr ⟨⟨0, by decide⟩, by ext <;> decide⟩
  have h01_3 : (⟨(0 : ZMod 6), 1, by decide⟩ : Bond _) ∉ p₃.bonds := fun h ↦ by
    obtain ⟨⟨i, hi⟩, hEq⟩ := hmem_bonds.mp h
    have ho := congrArg Bond.origin hEq
    have ht := congrArg Bond.term hEq
    rw [Circuit.bondAt_origin] at ho
    rw [Circuit.bondAt_term] at ht
    exact hc3 ⟨i, hi⟩ (Prod.ext ho ht)
  refine ⟨p₁, p₂, p₃, fun h ↦ h12_2 (h ▸ h12_1), fun h ↦ h01_3 (h ▸ h01_1),
    fun h ↦ h01_3 (h ▸ h01_2),
    simpleCircuit6_props c₁ rfl (by decide),
    simpleCircuit6_props c₂ rfl (by decide),
    simpleCircuit6_props c₃ rfl (by decide)⟩

end AppendixBErratum

end Papers.arxiv_2107_13051
