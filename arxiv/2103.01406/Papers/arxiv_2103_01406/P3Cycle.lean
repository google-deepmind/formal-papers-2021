module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Haythorpe, Alex Newcombe, "The
   Secure Domination Number of Cartesian Products of Small Graphs with Paths and Cycles",
   arXiv:2103.01406, https://arxiv.org/abs/2103.01406. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01406.P3CycleMid

/-!
# The Secure Domination Number of $P_3 \mathbin{\square} C_n$

Exact determination of $\gamma_s(P_3 \mathbin{\square} C_n)$ for all $n \ge 3$ (`\label{thm-P3Cn}`)
together with the repaired four-column `1111` distinctness corollary for $k \ne 7$ with
$k \equiv 1 \pmod{3}$ (`\label{cor-P3Cnthreedifferent}`), formalized in Lean with standard Lean
axioms.

## Main declarations

- `secureDominationNumber_pathGraph_three_boxProd_cycleGraph` (`\label{thm-P3Cn}`):
  $\gamma_s(P_3 \mathbin{\square} C_n) = n + 1$ if $n \in \{4, 7\}$, and $3\lceil n / 3 \rceil$
  otherwise (`3 ≤ n`).
- `pairwise_colFinset_ne_of_four_type_one_of_card_eq_succ` (`\label{cor-P3Cnthreedifferent}`):
  sharp repaired `1111` distinctness corollary under `k ≠ 7`, $k \equiv 1 \pmod{3}$, and
  `|S| = k + 1`.

## Source correspondence

- Section 7 (`P_3 \Box C_n`): `\label{thm-P3Cn}` (`sdresultsels.tex`, lines 615–626) and the sharp
  $k \ne 7$ form of `\label{cor-P3Cnthreedifferent}` (`sdresultsels.tex`, line 532).

## Formalization notes

- **`\label{thm-P3Cn}` (`k = 28` gap in `\label{lem-P3Cnm02}`)**: In `arXiv:2103.01406v2`, the
  proof of `\label{thm-P3Cn}` starts at $k \ge 27$ (line 620) and invokes `\label{lem-P3Cnm02}`,
  which only states $k \ge 29$ (line 607), leaving $k = 28$ uncovered by its hypothesis.
  Using `two_le_typeCount_zero_of_thirteen_le` (`k ≥ 13`, `k % 3 = 1`) and `gap_len_le_twelve`
  (`d ≤ 12`), the induction holds uniformly for all $k \ge 27$, while `gamma_p3_cycle_le_twenty_six`
  resolves all $3 \le n \le 26$ directly.
- **`\label{cor-P3Cnthreedifferent}` (`k = 7` counterexample)**: See `P3CyclePatterns.lean` for the
  counterexample `exists_pattern_1111_colFinset_eq_fin7` at $k = 7$; here
  `pairwise_colFinset_ne_of_four_type_one_of_card_eq_succ` establishes the `1111` statement for
  all $k \ne 7$ with $k \equiv 1 \pmod{3}$.
-/

public section

namespace Papers.arxiv_2103_01406

open SimpleGraph

section MainCycleTheorem

/-- Main theorem `\label{thm-P3Cn}`: exact secure domination number of
$P_3 \mathbin{\square} C_n$ for all `3 ≤ n`: $n + 1$ when $n \in \{4, 7\}$, and
$3 \lceil n / 3 \rceil$ otherwise. -/
theorem secureDominationNumber_pathGraph_three_boxProd_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    secureDominationNumber (pathGraph 3 □ cycleGraph n) =
      if n = 4 ∨ n = 7 then n + 1 else 3 * ⌈(n : ℚ) / 3⌉₊ := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk26 : k ≤ 26
    · rw [ceil_div_three]
      exact gamma_p3_cycle_le_twenty_six hn hk26
    · have hk27 : 27 ≤ k := by omega
      rw [ite_eq_right (by omega : ¬ (k = 4 ∨ k = 7))]
      rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with h0 | h1 | h2
      · rw [ceil_div_three, show 3 * ((k + 2) / 3) = k by omega]
        exact gamma_p3_cycle_mod_zero (by omega) h0
      · rw [ceil_div_three, show 3 * ((k + 2) / 3) = k + 2 by omega]
        refine le_antisymm ?_ ?_
        · have hle :=
            secureDominationNumber_pathGraph_three_boxProd_cycleGraph_le (n := k) (by omega)
          rw [ceil_div_three] at hle
          omega
        · by_contra hlt
          obtain ⟨S, hS, hcard⟩ :=
            exists_isSecureDominatingSet_card_eq_of_le (G := pathGraph 3 □ cycleGraph k)
              (m := k + 1) (by omega)
              (by simp only [Fintype.card_prod, Fintype.card_fin]; omega)
          have hprev :
              secureDominationNumber (pathGraph 3 □ cycleGraph (k - 3)) = k - 1 := by
            have h := ih (k - 3) (by omega) (by omega)
            rw [ite_eq_right (by omega : ¬ (k - 3 = 4 ∨ k - 3 = 7)), ceil_div_three] at h
            omega
          have hm0_ge2 := two_le_typeCount_zero_of_thirteen_le (by omega) h1 hS hcard hprev
          have hm3 := typeCount_three_eq_zero_of_card_eq_succ (by omega) h1 hS hcard hprev
          have hno00 := not_pattern_zero_zero_of_typeCount_three_eq_zero (by omega) hS hm3
          obtain ⟨s, d, hd1, hdk, h0', hd0', hnz', hex'⟩ :=
            exists_excess_two_gap (by omega) hS hcard hm0_ge2 hno00
          let S' := S.map (cylColRot k s).toEquiv.toEmbedding
          have hS' := isSecure_map_cylColRot (s := s) hS
          have hcard' : S'.card = k + 1 := (Finset.card_map _).trans hcard
          have hd12 :=
            gap_len_le_twelve (by omega) h1 hd1 hdk hS' hcard' hprev h0' hd0' hnz' hex'
          let l := d + 2
          let m := k - l
          have hm13 : 13 ≤ m := by omega
          obtain ⟨T, hTsec, hTcard, _⟩ :=
            cycle_trim_to_path (by omega) (l := l) (by omega) (by omega) hS' h0' hd0'
          have hsum_l : (∑ j : Fin l, colType S' ⟨j.val, by omega⟩) = d + 2 := by
            change (∑ j : Fin (d + 2), colType S' ⟨j.val, by omega⟩) = d + 2
            rw [Fin.sum_univ_succ]
            have h0_eq : colType S' ⟨(0 : Fin (d + 2)).val, by omega⟩ = 0 := h0'
            rw [h0_eq, zero_add, Fin.sum_univ_castSucc]
            have hlast_eq : colType S' ⟨(Fin.last d).succ.val, by omega⟩ = 0 := by
              simpa [S', Fin.val_last] using hd0'
            rw [hlast_eq, add_zero]
            have hpos_sum : (∑ j : Fin d, colType S' ⟨j.val + 1, by omega⟩) = d + 2 := by
              have h1' : ∀ j : Fin d, (colType S' ⟨j.val + 1, by omega⟩ - 1) + 1 =
                  colType S' ⟨j.val + 1, by omega⟩ := fun j ↦ by
                have := hnz' j; dsimp only [S']; omega
              calc (∑ j : Fin d, colType S' ⟨j.val + 1, by omega⟩)
                  = ∑ j : Fin d, ((colType S' ⟨j.val + 1, by omega⟩ - 1) + 1) :=
                    Finset.sum_congr rfl fun j _ ↦ (h1' j).symm
                _ = (∑ j : Fin d, (colType S' ⟨j.val + 1, by omega⟩ - 1)) + ∑ _j : Fin d, 1 :=
                    Finset.sum_add_distrib
                _ = d + 2 := by rw [hex']; simp [add_comm]
            simpa using hpos_sum
          dsimp only [S', l] at hTcard hsum_l hcard'
          have hTcard' : T.card = (k - l) + 1 := by dsimp only [l]; omega
          have hTle := secureDominationNumber_le_of_isSecureDominatingSet hTsec
          have hpath :=
            secureDominationNumber_pathGraph_three_boxProd_pathGraph (n := k - l) (by omega)
          rw [ite_eq_right (by omega : ¬ (k - l ≤ 7 ∨ k - l = 9))] at hpath
          omega
      · rw [ceil_div_three, show 3 * ((k + 2) / 3) = k + 1 by omega]
        exact gamma_p3_cycle_mod_two (by omega) h2

/-- Repaired four-column form of Corollary `\label{cor-P3Cnthreedifferent}`: for all $k \ne 7$
with $k \equiv 1 \pmod{3}$, if `S` is a secure dominating set of $P_3 \mathbin{\square} C_k$ of
size `k + 1` containing four consecutive type-`1` copies, the first three copies in that window
contain pairwise distinct vertices in `S`. (Fails at $k = 7$, as witnessed by
`exists_pattern_1111_colFinset_eq_fin7`.) -/
theorem pairwise_colFinset_ne_of_four_type_one_of_card_eq_succ {k : ℕ}
    (hk : k ≠ 7) (hmod : k % 3 = 1) (s : ℕ) {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (hcard : S.card = k + 1)
    (ht : ∀ j : Fin 4, colType S ⟨(s + j.val) % k, Nat.mod_lt _ (by omega)⟩ = 1) :
    colFinset S ⟨s % k, Nat.mod_lt _ (by omega)⟩ ≠
        colFinset S ⟨(s + 1) % k, Nat.mod_lt _ (by omega)⟩ ∧
      colFinset S ⟨(s + 1) % k, Nat.mod_lt _ (by omega)⟩ ≠
        colFinset S ⟨(s + 2) % k, Nat.mod_lt _ (by omega)⟩ ∧
      colFinset S ⟨s % k, Nat.mod_lt _ (by omega)⟩ ≠
        colFinset S ⟨(s + 2) % k, Nat.mod_lt _ (by omega)⟩ := by
  by_cases hk1 : k = 1
  · subst hk1
    have h0 : colType S 0 = 1 :=
      (congrArg (colType S) (Fin.ext (by simp [Nat.mod_one]))).trans (ht 0)
    have hsum := sum_colType_eq_card S
    rw [Fin.sum_univ_one] at hsum
    omega
  · by_cases hk4 : k = 4
    · subst hk4
      have hall : ∀ i : Fin 4, colType S i = 1 := fun i ↦ by
        have hi := i.isLt
        let r := (i.val + (4 - s % 4)) % 4
        have hr4 : r < 4 := Nat.mod_lt _ (by omega)
        have hidx : (⟨(s + r) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = i := by
          ext; dsimp only [r]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show s + (i.val + (4 - s % 4)) = i.val + (s / 4 + 1) * 4 by
              have := (Nat.div_add_mod' s 4).symm
              have := Nat.mod_lt s (by omega : 0 < 4)
              omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
        exact hidx ▸ ht ⟨r, hr4⟩
      have hsum := sum_colType_eq_card S
      rw [Finset.sum_congr rfl fun i _ ↦ hall i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one] at hsum
      omega
    · have hk10 : 10 ≤ k := by omega
      have hgamma :=
        secureDominationNumber_pathGraph_three_boxProd_cycleGraph (n := k) (by omega)
      rw [ite_eq_right (by omega : ¬ (k = 4 ∨ k = 7)), ceil_div_three] at hgamma
      have hle := secureDominationNumber_le_of_isSecureDominatingSet hS
      omega

end MainCycleTheorem

end Papers.arxiv_2103_01406
