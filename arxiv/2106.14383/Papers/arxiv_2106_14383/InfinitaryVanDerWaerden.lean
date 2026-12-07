module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahram Mohsenipour, "On the infinitary van
   der Waerden Theorem", arXiv:2106.14383 (v1), https://arxiv.org/abs/2106.14383. Original paper
   copyright (c) 2021 Shahram Mohsenipour, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2106_14383.IteratedIntervals

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole

/-!
# The Infinitary Van der Waerden Theorem

This module formalizes the combinatorial proof of the infinitary van der Waerden theorem and its
variable-length generalization from Section 1 and Section 2 of Shahram Mohsenipour, *On the
infinitary van der Waerden Theorem* (`arXiv:2106.14383v3`), under standard Lean axioms:

1. **Disjoint iterated intervals `J_m, J_m^*` and standing-assumption order witness**:
   We construct the inductive sequence of pairwise disjoint positive integer intervals
   `disjointIterInterval` (`J_1 = [1, W_1]` and `J_{m+1} = 𝓘(J_m^*, m + 1, k, c)`) together with
   the shifted base intervals `nextBaseInterval` (`J_m^* = [1 + max J_m, W_1 + max J_m]`), prove
   their cardinality, strict order separation, pairwise disjointness, and monochromatic `m`-cube
   extraction (`exists_mono_cube_in_disjointIterInterval`), and establish a standing-assumption
   counterexample (`not_exists_mono_two_cube_in_order_one_nextBaseInterval`) to the literal
   order-`m` formula `𝓘(J_m^*, m)` at `(m, k, c) = (2, 2, 2)`.
2. **Coherent nested infinite pigeonhole chain and uniform infinitary van der Waerden theorem**:
   Using deterministic `Nat.find` fiber selection inside a single `Nat.rec` recursion with
   `Finite.exists_infinite_fiber`, we construct an antitone chain `S_0 ⊇ S_1 ⊇ S_2 ⊇ ⋯` of
   infinite subsets of `ℕ` whose minima `s_n = sInf (S_n)` form a strictly increasing sequence
   stabilizing bounded step arrays (`exists_antitone_infinite_pigeonhole_chain`,
   `sInf_stabilized_steps_of_antitone_chain`, `exists_stabilized_pigeonhole_diagonal`). Combining
   this diagonal stabilization with `exists_mono_cube_in_disjointIterInterval` yields the uniform
   infinitary van der Waerden theorem (`infinitary_van_der_waerden`) and its strengthened companion
   with explicit `W_r` step bounds and strictly increasing base points
   (`infinitary_van_der_waerden_with_bounds`).
3. **Variable-length iterated intervals and variable-length infinitary van der Waerden theorem**:
   We generalize the iterated van der Waerden parameters and intervals to arbitrary length
   sequences `k : ℕ → ℕ` (`varVdwProd`, `varVdwSeq`, `varColorCountSeq`, `varIterInterval`), prove
   compatibility with constant `k`, establish monochromatic variable-length cube extraction
   (`exists_mono_cube_in_varIterInterval`), and prove the unrestricted and monotone variable-length
   infinitary van der Waerden theorems (`infinitary_van_der_waerden_seq_with_bounds`,
   `infinitary_van_der_waerden_seq_general`, `two_le_one_and_monotone_iff`,
   `infinitary_van_der_waerden_seq`).
4. **Arbitrary finite palettes, `0`-indexed `ℕ` formulations, non-vacuity, and sharpness**:
   We deduce the arbitrary finite-coloring formulations (`infinitary_van_der_waerden_of_finite`,
   `infinitary_van_der_waerden_seq_of_finite`), `0`-indexed `ℕ` / `Fin n` formulations
   (`infinitary_van_der_waerden_nat`, `infinitary_van_der_waerden_seq_nat`), explicit surjective
   `[2]`-coloring witnesses (`exists_surjective_infinitary_van_der_waerden_three_two`,
   `exists_surjective_infinitary_van_der_waerden_seq_strictMono`), and sharpness of palette
   finiteness (`not_forall_infinitary_van_der_waerden_infinite_palette`).

## Main declarations

- `Papers.arxiv_2106_14383.disjointIterInterval`, `Papers.arxiv_2106_14383.nextBaseInterval`,
  `Papers.arxiv_2106_14383.nextBaseInterval_eq_posInterval_max'`,
  `Papers.arxiv_2106_14383.isPosInterval_disjointIterInterval`,
  `Papers.arxiv_2106_14383.isPosInterval_nextBaseInterval`,
  `Papers.arxiv_2106_14383.card_nextBaseInterval`,
  `Papers.arxiv_2106_14383.card_disjointIterInterval`,
  `Papers.arxiv_2106_14383.lt_of_mem_disjointIterInterval_lt`,
  `Papers.arxiv_2106_14383.pairwise_disjoint_disjointIterInterval`,
  `Papers.arxiv_2106_14383.not_exists_mono_two_cube_in_order_one_nextBaseInterval`,
  `Papers.arxiv_2106_14383.exists_mono_cube_in_disjointIterInterval`.
- `Papers.arxiv_2106_14383.exists_antitone_infinite_pigeonhole_chain`,
  `Papers.arxiv_2106_14383.sInf_stabilized_steps_of_antitone_chain`,
  `Papers.arxiv_2106_14383.exists_stabilized_pigeonhole_diagonal`,
  `Papers.arxiv_2106_14383.infinitary_van_der_waerden_with_bounds`,
  `Papers.arxiv_2106_14383.infinitary_van_der_waerden`.
- `Papers.arxiv_2106_14383.varVdwProd`, `Papers.arxiv_2106_14383.varVdwSeq`,
  `Papers.arxiv_2106_14383.varColorCountSeq`, `Papers.arxiv_2106_14383.varIterInterval`,
  `Papers.arxiv_2106_14383.varIterInterval_eq_posInterval`,
  `Papers.arxiv_2106_14383.card_varIterInterval`,
  `Papers.arxiv_2106_14383.shiftFinset_varIterInterval`,
  `Papers.arxiv_2106_14383.shiftFinset_varIterInterval_subset_succ`,
  `Papers.arxiv_2106_14383.exists_mono_cube_in_varIterInterval`,
  `Papers.arxiv_2106_14383.infinitary_van_der_waerden_seq_with_bounds`,
  `Papers.arxiv_2106_14383.infinitary_van_der_waerden_seq_general`,
  `Papers.arxiv_2106_14383.two_le_one_and_monotone_iff`,
  `Papers.arxiv_2106_14383.infinitary_van_der_waerden_seq`.
- `Papers.arxiv_2106_14383.infinitary_van_der_waerden_of_finite`,
  `Papers.arxiv_2106_14383.infinitary_van_der_waerden_seq_of_finite`,
  `Papers.arxiv_2106_14383.infinitary_van_der_waerden_nat`,
  `Papers.arxiv_2106_14383.infinitary_van_der_waerden_seq_nat`,
  `Papers.arxiv_2106_14383.exists_surjective_infinitary_van_der_waerden_three_two`,
  `Papers.arxiv_2106_14383.exists_surjective_infinitary_van_der_waerden_seq_strictMono`,
  `Papers.arxiv_2106_14383.not_forall_infinitary_van_der_waerden_infinite_palette`.

## Source correspondence

Corresponds to `Infinitary_van_der_Waerden.tex`
(`arXiv:2106.14383v3`):
- Section 1 finite-coloring theorem: `infinitary_van_der_waerden_of_finite`,
  `infinitary_van_der_waerden_seq_of_finite`, `infinitary_van_der_waerden_nat`,
  `infinitary_van_der_waerden_seq_nat`, `not_forall_infinitary_van_der_waerden_infinite_palette`.
- Section 2 Theorem 2.2 and disjoint iterated-interval / nested pigeonhole proof:
  `disjointIterInterval`, `disjointIterInterval_zero`, `disjointIterInterval_one`,
  `disjointIterInterval_add_two`, `disjointIterInterval_succ`, `nextBaseInterval`,
  `nextBaseInterval_def`, `nextBaseInterval_eq_posInterval_max'`, `isPosInterval_nextBaseInterval`,
  `isPosInterval_disjointIterInterval`, `card_nextBaseInterval`, `card_disjointIterInterval`,
  `lt_of_mem_disjointIterInterval_succ`, `lt_of_mem_disjointIterInterval_lt`,
  `pairwise_disjoint_disjointIterInterval`, `disjoint_disjointIterInterval`,
  `not_exists_mono_two_cube_in_order_one_nextBaseInterval`,
  `exists_mono_cube_in_disjointIterInterval`, `exists_antitone_infinite_pigeonhole_chain`,
  `sInf_stabilized_steps_of_antitone_chain`, `exists_stabilized_pigeonhole_diagonal`,
  `infinitary_van_der_waerden_with_bounds`, `infinitary_van_der_waerden`,
  `exists_surjective_infinitary_van_der_waerden_three_two`.
- Section 2 Theorem 2.3 (variable-length generalization): `varVdwProd`, `varVdwSeq`,
  `varColorCountSeq`, `varVdwProd_zero`, `varVdwSeq_zero`, `varVdwProd_succ`, `varVdwSeq_succ`,
  `varColorCountSeq_def`, `varVdwSeq_one`, `varVdwProd_one`, `varVdwProd_eq_prod`,
  `varColorCountSeq_eq_pow_prod`, `varVdwProd_const`, `varVdwSeq_const`,
  `varColorCountSeq_const`, `one_le_varColorCountSeq`, `le_varVdwSeq`, `two_le_varVdwSeq`,
  `one_le_varVdwProd`, `two_le_varVdwProd`, `varIterInterval`, `varIterInterval_zero`,
  `varIterInterval_one`, `varIterInterval_succ`, `varIterInterval_const`,
  `varIterInterval_eq_posInterval`, `isPosInterval_varIterInterval`, `card_varIterInterval`,
  `shiftFinset_varIterInterval`, `shiftFinset_varIterInterval_subset_succ`,
  `exists_mono_cube_in_varIterInterval`, `infinitary_van_der_waerden_seq_with_bounds`,
  `infinitary_van_der_waerden_seq_general`, `two_le_one_and_monotone_iff`,
  `infinitary_van_der_waerden_seq`, `exists_surjective_infinitary_van_der_waerden_seq_strictMono`.

## Formalization Notes

In the proof of Theorem 2.2 in `arXiv:2106.14383v3`, the inductive interval sequence is written
`J_{m+1} = 𝓘(J_m^*, m)` rather than `J_{m+1} = 𝓘(J_m^*, m + 1)`, while the next sentence applies
Proposition 2.1 to extract a monochromatic `m`-cube `A_m ⊆ J_m` for every
`m ≥ 1`. At `m = 1` with `k = 2, c = 2`, `𝓘(J_1^*, 1) = J_1^* = [4, 6]` has length `3 = W(2, 2)`,
and the surjective `[2]`-coloring `4 ↦ 1, 5 ↦ 2, 6 ↦ 1` admits no monochromatic `2`-dimensional
progression cube of side length `2` with positive steps
(`not_exists_mono_two_cube_in_order_one_nextBaseInterval`). Defining `J_{m+1} = 𝓘(J_m^*, m + 1)`
(`disjointIterInterval`) gives `J_m` order `m` for every `m ≥ 1`, so Proposition 2.1 applies
directly (`exists_mono_cube_in_disjointIterInterval`) and Theorem 2.2 holds as stated.

In Theorem 2.3 in `arXiv:2106.14383v3`, the target lengths are assumed monotone
(`2 ≤ k_1 ≤ k_2 ≤ ⋯`); monotonicity is used only to infer `2 ≤ k_n` from `2 ≤ k_1`
(`two_le_one_and_monotone_iff`), and the proof goes through unchanged for any sequence satisfying
`∀ n, 2 ≤ k_n` (`infinitary_van_der_waerden_seq_general`).
-/

public section

namespace Papers.arxiv_2106_14383

/-! ### 1. Disjoint iterated intervals `J_m`, `J_m^*` and monochromatic cube extraction -/

private lemma pnat_one_le (q : ℕ+) : (1 : ℕ+) ≤ q := (PNat.coe_le_coe 1 q).mp q.pos

private lemma lt_of_mem_step_chain {J : ℕ → Finset ℕ} (hne : ∀ m, 1 ≤ m → (J m).Nonempty)
    (hstep : ∀ m, 1 ≤ m → ∀ x ∈ J m, ∀ y ∈ J (m + 1), x < y) {m₁ m₂ x y : ℕ}
    (hm₁ : 1 ≤ m₁) (hlt : m₁ < m₂) (hx : x ∈ J m₁) (hy : y ∈ J m₂) : x < y := by
  suffices hall : ∀ m, m₁ + 1 ≤ m → ∀ z ∈ J m, x < z from
    hall m₂ (Nat.succ_le_of_lt hlt) y hy
  intro m hm
  refine Nat.le_induction (fun z hz ↦ hstep m₁ hm₁ x hx z hz) ?_ m hm
  intro r hr ihr z hz
  obtain ⟨w, hw⟩ := hne r (by omega)
  exact lt_trans (ihr w hw) (hstep r (by omega) w hw z hz)

/-- Sequence of pairwise disjoint iterated van der Waerden intervals `J_m` (`∅` at `m = 0`,
`[1, W_1]` at `m = 1`, and `𝓘(J_m^*, m + 1, k, c)` for `m ≥ 1`, where
`J_m^* = [1 + max J_m, W_1 + max J_m]`). -/
noncomputable def disjointIterInterval (k c : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => posInterval 1 (vdwSeq k c 1)
  | m + 2 =>
    let prevMax := (disjointIterInterval k c (m + 1)).max.unbotD 0
    iterInterval (posInterval (1 + prevMax) (vdwSeq k c 1 + prevMax)) (m + 2) k c

/-- Shifted base interval `J_m^* = [1 + max J_m, W_1 + max J_m]` of cardinality `W_1` placed
immediately to the right of `disjointIterInterval k c m`. -/
noncomputable def nextBaseInterval (k c m : ℕ) : Finset ℕ :=
  posInterval (1 + (disjointIterInterval k c m).max.unbotD 0)
    (vdwSeq k c 1 + (disjointIterInterval k c m).max.unbotD 0)

@[simp]
theorem disjointIterInterval_zero (k c : ℕ) : disjointIterInterval k c 0 = ∅ := by rfl

@[simp]
theorem disjointIterInterval_one (k c : ℕ) :
    disjointIterInterval k c 1 = posInterval 1 (vdwSeq k c 1) := by rfl

/-- Definitional equality for `nextBaseInterval`. -/
theorem nextBaseInterval_def (k c m : ℕ) :
    nextBaseInterval k c m =
      posInterval (1 + (disjointIterInterval k c m).max.unbotD 0)
        (vdwSeq k c 1 + (disjointIterInterval k c m).max.unbotD 0) := by rfl

/-- Definitional step equation `disjointIterInterval k c (m + 2) =
iterInterval (nextBaseInterval k c (m + 1)) (m + 2) k c`. -/
theorem disjointIterInterval_add_two (k c m : ℕ) :
    disjointIterInterval k c (m + 2) =
      iterInterval (nextBaseInterval k c (m + 1)) (m + 2) k c := by rfl

/-- Step equation `J_{m+1} = 𝓘(J_m^*, m + 1, k, c)` for `1 ≤ m`. -/
theorem disjointIterInterval_succ {m : ℕ} (hm : 1 ≤ m) (k c : ℕ) :
    disjointIterInterval k c (m + 1) = iterInterval (nextBaseInterval k c m) (m + 1) k c := by
  cases m with
  | zero => omega
  | succ _ => rfl

/-- Every `nextBaseInterval k c m` is a positive integer interval when `2 ≤ k` and `1 ≤ c`. -/
theorem isPosInterval_nextBaseInterval {k c : ℕ} (hk : 2 ≤ k) (hc : 1 ≤ c) (m : ℕ) :
    IsPosInterval (nextBaseInterval k c m) := by
  rw [nextBaseInterval_def]
  have hW₁ : 2 ≤ vdwSeq k c 1 := two_le_vdwSeq hk hc le_rfl
  exact isPosInterval_posInterval (by omega) (by omega)

private lemma card_nextBaseInterval_aux {k c : ℕ} (hk : 2 ≤ k) (hc : 1 ≤ c) (m : ℕ) :
    (nextBaseInterval k c m).card = vdwSeq k c 1 := by
  rw [nextBaseInterval_def]
  have hW₁ : 2 ≤ vdwSeq k c 1 := two_le_vdwSeq hk hc le_rfl
  rw [card_posInterval (by omega)]
  omega

/-- Every `disjointIterInterval k c m` with `1 ≤ m` is a positive integer interval when `2 ≤ k`
and `1 ≤ c`. -/
theorem isPosInterval_disjointIterInterval {k c m : ℕ} (hk : 2 ≤ k) (hc : 1 ≤ c) (hm : 1 ≤ m) :
    IsPosInterval (disjointIterInterval k c m) := by
  rcases m with _ | _ | r
  · omega
  · rw [disjointIterInterval_one]
    have hW₁ : 2 ≤ vdwSeq k c 1 := two_le_vdwSeq hk hc le_rfl
    exact isPosInterval_posInterval le_rfl (by omega)
  · rw [disjointIterInterval_add_two]
    exact isPosInterval_iterInterval hk hc (by omega)
      (isPosInterval_nextBaseInterval hk hc (r + 1)) (card_nextBaseInterval_aux hk hc (r + 1))

/-- Expresses `nextBaseInterval k c m` (`J_m^*`) directly in terms of `Finset.max'` of
`disjointIterInterval k c m` when `2 ≤ k`, `1 ≤ c`, and `1 ≤ m`. -/
theorem nextBaseInterval_eq_posInterval_max' {k c m : ℕ} (hk : 2 ≤ k) (hc : 1 ≤ c) (hm : 1 ≤ m) :
    nextBaseInterval k c m =
      posInterval
        (1 + (disjointIterInterval k c m).max'
          (isPosInterval_disjointIterInterval hk hc hm).nonempty)
        (vdwSeq k c 1 + (disjointIterInterval k c m).max'
          (isPosInterval_disjointIterInterval hk hc hm).nonempty) := by
  have hne := (isPosInterval_disjointIterInterval hk hc hm).nonempty
  rw [nextBaseInterval_def, ← Finset.coe_max' hne, WithBot.unbotD_coe]

/-- Exact cardinality `(nextBaseInterval k c m).card = W_1` when `2 ≤ k`, `1 ≤ c`, and `1 ≤ m`. -/
theorem card_nextBaseInterval {k c m : ℕ} (hk : 2 ≤ k) (hc : 1 ≤ c) (hm : 1 ≤ m) :
    (nextBaseInterval k c m).card = vdwSeq k c 1 := by
  rw [nextBaseInterval_eq_posInterval_max' hk hc hm]
  have hW₁ : 2 ≤ vdwSeq k c 1 := two_le_vdwSeq hk hc le_rfl
  rw [card_posInterval (by omega)]
  omega

/-- Exact cardinality `(disjointIterInterval k c m).card = W_m ⋯ W_1` when `2 ≤ k`, `1 ≤ c`, and
`1 ≤ m`. -/
theorem card_disjointIterInterval {k c m : ℕ} (hk : 2 ≤ k) (hc : 1 ≤ c) (hm : 1 ≤ m) :
    (disjointIterInterval k c m).card = vdwProd k c m := by
  rcases m with _ | _ | r
  · omega
  · rw [disjointIterInterval_one, vdwProd_one]
    have hW₁ : 2 ≤ vdwSeq k c 1 := two_le_vdwSeq hk hc le_rfl
    rw [card_posInterval (by omega)]
    omega
  · rw [disjointIterInterval_add_two]
    exact card_iterInterval hk hc (by omega)
      (isPosInterval_nextBaseInterval hk hc (r + 1)) (card_nextBaseInterval_aux hk hc (r + 1))

/-- Every element of `disjointIterInterval k c m` (`1 ≤ m`) is strictly smaller than every element
of `disjointIterInterval k c (m + 1)`. -/
theorem lt_of_mem_disjointIterInterval_succ {k c m x y : ℕ} (hk : 2 ≤ k) (hc : 1 ≤ c)
    (hm : 1 ≤ m) (hx : x ∈ disjointIterInterval k c m)
    (hy : y ∈ disjointIterInterval k c (m + 1)) : x < y := by
  have hJm := isPosInterval_disjointIterInterval hk hc hm
  have hx_le : x ≤ (disjointIterInterval k c m).max' hJm.nonempty := Finset.le_max' _ x hx
  have hbase := isPosInterval_nextBaseInterval hk hc m
  let m₀ := (nextBaseInterval k c m).min' hbase.nonempty
  have hmin_mem : m₀ ∈ nextBaseInterval k c m := Finset.min'_mem _ hbase.nonempty
  rw [nextBaseInterval_eq_posInterval_max' hk hc hm, mem_posInterval] at hmin_mem
  rw [disjointIterInterval_succ hm,
    iterInterval_eq_posInterval hk hc (by omega) hbase (card_nextBaseInterval hk hc hm),
    mem_posInterval] at hy
  change m₀ ≤ y ∧ _ at hy
  omega

/-- Strict order separation across the interval hierarchy: whenever `1 ≤ m₁ < m₂`, every element of
`disjointIterInterval k c m₁` is strictly less than every element of
`disjointIterInterval k c m₂`. -/
theorem lt_of_mem_disjointIterInterval_lt {k c m₁ m₂ x y : ℕ} (hk : 2 ≤ k) (hc : 1 ≤ c)
    (hm₁ : 1 ≤ m₁) (hlt : m₁ < m₂) (hx : x ∈ disjointIterInterval k c m₁)
    (hy : y ∈ disjointIterInterval k c m₂) : x < y :=
  lt_of_mem_step_chain
    (fun _ hm ↦ (isPosInterval_disjointIterInterval hk hc hm).nonempty)
    (fun _ hm _ hx' _ hy' ↦ lt_of_mem_disjointIterInterval_succ hk hc hm hx' hy')
    hm₁ hlt hx hy

/-- Pairwise disjointness of `m ↦ disjointIterInterval k c m` for `2 ≤ k` and `1 ≤ c`. -/
theorem pairwise_disjoint_disjointIterInterval {k c : ℕ} (hk : 2 ≤ k) (hc : 1 ≤ c) :
    Pairwise fun m₁ m₂ ↦ Disjoint (disjointIterInterval k c m₁) (disjointIterInterval k c m₂) := by
  intro m₁ m₂ hne
  rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁
  · simp
  · rcases Nat.eq_zero_or_pos m₂ with rfl | hm₂
    · simp
    · rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact Nat.lt_irrefl x (lt_of_mem_disjointIterInterval_lt hk hc hm₁ hlt hx₁ hx₂)
      · exact Nat.lt_irrefl x (lt_of_mem_disjointIterInterval_lt hk hc hm₂ hgt hx₂ hx₁)

/-- Distinct indices `m₁ ≠ m₂` have disjoint intervals `disjointIterInterval k c m₁` and
`disjointIterInterval k c m₂`. -/
theorem disjoint_disjointIterInterval {k c m₁ m₂ : ℕ} (hk : 2 ≤ k) (hc : 1 ≤ c) (hne : m₁ ≠ m₂) :
    Disjoint (disjointIterInterval k c m₁) (disjointIterInterval k c m₂) :=
  pairwise_disjoint_disjointIterInterval hk hc hne

/-- Standing-assumption witness at `(k, c, m) = (2, 2, 1)` showing that the order-`1` interval
`iterInterval (nextBaseInterval 2 2 1) 1 2 2` equals `[4, 6]` and admits a surjective `[2]`-coloring
(`4 ↦ 1, 5 ↦ 2, 6 ↦ 1`) with no monochromatic `2`-dimensional progression cube of side length `2`
and positive steps. -/
theorem not_exists_mono_two_cube_in_order_one_nextBaseInterval :
    IsPosInterval (nextBaseInterval 2 2 1) ∧
    (nextBaseInterval 2 2 1).card = vdwSeq 2 2 1 ∧
    iterInterval (nextBaseInterval 2 2 1) 1 2 2 = posInterval 4 6 ∧
    ∃ χ : ↥(iterInterval (nextBaseInterval 2 2 1) 1 2 2) → ↥(colorPalette 2),
      Function.Surjective χ ∧
      ¬ ∃ (e : ℕ) (d : ℕ → ℕ) (γ : ↥(colorPalette 2)),
        1 ≤ e ∧ 1 ≤ d 1 ∧ 1 ≤ d 2 ∧
        ∃ hsub : uniformProgCube 2 e 2 d ⊆ iterInterval (nextBaseInterval 2 2 1) 1 2 2,
          ∀ (x : ℕ) (hx : x ∈ uniformProgCube 2 e 2 d), χ ⟨x, hsub hx⟩ = γ := by
  have hk : 2 ≤ 2 := le_rfl
  have hc : 1 ≤ 2 := by omega
  have hW₁ : vdwSeq 2 2 1 = 3 := by rw [vdwSeq_one, Nat.vanDerWaerden_two_two]
  have hJ₁_max :
      (disjointIterInterval 2 2 1).max' (isPosInterval_disjointIterInterval hk hc le_rfl).nonempty =
        3 := by
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun x hx ↦ ?_
      rw [disjointIterInterval_one, hW₁, mem_posInterval] at hx
      exact hx.2
    · refine Finset.le_max' _ 3 ?_
      rw [disjointIterInterval_one, hW₁, mem_posInterval]; omega
  have hiter_eq : iterInterval (nextBaseInterval 2 2 1) 1 2 2 = posInterval 4 6 := by
    rw [iterInterval_one, nextBaseInterval_eq_posInterval_max' hk hc le_rfl, hJ₁_max, hW₁]
  refine ⟨isPosInterval_nextBaseInterval hk hc 1, card_nextBaseInterval hk hc le_rfl,
    hiter_eq, ?_⟩
  let χ : ↥(iterInterval (nextBaseInterval 2 2 1) 1 2 2) → ↥(colorPalette 2) :=
    fun x ↦ if (x : ℕ) = 5 then ⟨2, mem_colorPalette.mpr ⟨by omega, le_rfl⟩⟩
      else ⟨1, mem_colorPalette.mpr ⟨le_rfl, by omega⟩⟩
  have hmem4 : 4 ∈ iterInterval (nextBaseInterval 2 2 1) 1 2 2 := by
    rw [hiter_eq, mem_posInterval]; omega
  have hmem5 : 5 ∈ iterInterval (nextBaseInterval 2 2 1) 1 2 2 := by
    rw [hiter_eq, mem_posInterval]; omega
  have hsurj : Function.Surjective χ := by
    rintro ⟨y, hy⟩
    obtain ⟨hy1, hy2⟩ := mem_colorPalette.mp hy
    rcases (by omega : y = 1 ∨ y = 2) with rfl | rfl
    · exact ⟨⟨4, hmem4⟩, by ext; simp [χ]⟩
    · exact ⟨⟨5, hmem5⟩, by ext; simp [χ]⟩
  refine ⟨χ, hsurj, ?_⟩
  rintro ⟨e, d, γ, he, hd1, hd2, hsub, hmono⟩
  have hIcc12 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  have he_cube : e ∈ uniformProgCube 2 e 2 d := self_mem_uniformProgCube (by omega) d
  have htop_cube : e + d 1 + d 2 ∈ uniformProgCube 2 e 2 d := by
    rw [mem_uniformProgCube_iff]
    refine ⟨fun _ ↦ 1, fun _ _ _ ↦ Nat.one_lt_two, ?_⟩
    rw [hIcc12]; simp; omega
  obtain ⟨he_lo, _⟩ := mem_posInterval.mp (hiter_eq ▸ hsub he_cube)
  obtain ⟨_, htop_hi⟩ := mem_posInterval.mp (hiter_eq ▸ hsub htop_cube)
  have he4 : e = 4 := by omega
  have hd1_eq : d 1 = 1 := by omega
  subst he4
  have h5_cube : 5 ∈ uniformProgCube 2 4 2 d := by
    rw [mem_uniformProgCube_iff]
    refine ⟨fun r ↦ if r = 1 then 1 else 0, fun r _ _ ↦ ?_, ?_⟩
    · dsimp only; split_ifs <;> omega
    · rw [hIcc12]; simp [hd1_eq]
  have hcol4 := congrArg Subtype.val (hmono 4 he_cube)
  have hcol5 := congrArg Subtype.val (hmono 5 h5_cube)
  simp [χ] at hcol4 hcol5
  omega

/-- Every `[c]`-coloring of `disjointIterInterval k c m` (`2 ≤ k`, `1 ≤ c`, `1 ≤ m`) admits a
monochromatic `m`-dimensional progression cube `A_m ⊆ disjointIterInterval k c m` of side length `k`
with steps `1 ≤ l_r ≤ W_r`. -/
theorem exists_mono_cube_in_disjointIterInterval {k c m : ℕ} (hk : 2 ≤ k) (hc : 1 ≤ c)
    (hm : 1 ≤ m) (χ : ↥(disjointIterInterval k c m) → ↥(colorPalette c)) :
    ∃ (e : ℕ) (l : ℕ → ℕ) (γ : ↥(colorPalette c)),
      1 ≤ e ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ m → 1 ≤ l r ∧ l r ≤ vdwSeq k c r) ∧
      ∃ hsub : uniformProgCube m e k l ⊆ disjointIterInterval k c m,
        ∀ (x : ℕ) (hx : x ∈ uniformProgCube m e k l), χ ⟨x, hsub hx⟩ = γ := by
  rcases m with _ | _ | r
  · omega
  · have hW₁ : 2 ≤ vdwSeq k c 1 := two_le_vdwSeq hk hc le_rfl
    have hI : IsPosInterval (posInterval 1 (vdwSeq k c 1)) :=
      isPosInterval_posInterval le_rfl (by omega)
    have hcard : (posInterval 1 (vdwSeq k c 1)).card = vdwSeq k c 1 := by
      rw [card_posInterval (by omega)]; omega
    revert χ
    rw [disjointIterInterval_one, ← iterInterval_one (posInterval 1 (vdwSeq k c 1)) k c]
    intro χ
    exact exists_mono_cube_in_iterInterval hk hc le_rfl hI hcard χ
  · exact exists_mono_cube_in_iterInterval hk hc (by omega)
      (isPosInterval_nextBaseInterval hk hc (r + 1))
      (card_nextBaseInterval hk hc (Nat.succ_pos r)) χ

/-! ### 2. Coherent nested infinite pigeonhole stabilization and uniform infinitary theorem -/

private lemma exists_infinite_sub_fiber {β : Type*} [Finite β] {S : Set ℕ} (hS : S.Infinite)
    (g : ↥S → β) :
    ∃ y : β, ({m : ℕ | ∃ hm : m ∈ S, g ⟨m, hm⟩ = y}).Infinite := by
  have : Infinite ↥S := hS.to_subtype
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber g
  refine ⟨y, ?_⟩
  have himg : (Subtype.val : ↥S → ℕ) '' (g ⁻¹' {y}) = {m : ℕ | ∃ hm : m ∈ S, g ⟨m, hm⟩ = y} := by
    ext m; simp
  rw [← himg]
  exact (Set.infinite_coe_iff.mp hy).image Subtype.val_injective.injOn

private lemma infinite_inter_ge {S : Set ℕ} (hS : S.Infinite) (K : ℕ) :
    (S ∩ {m : ℕ | K ≤ m}).Infinite := by
  have heq : S ∩ {m : ℕ | K ≤ m} = S \ {m : ℕ | m < K} := by
    ext m; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
  rw [heq]
  exact hS.sdiff (Set.finite_lt_nat K)

private lemma exists_nat_infinite_bounded_fiber (l : ℕ → ℕ → ℕ) (B : ℕ → ℕ) (r : ℕ)
    {T : Set ℕ} (hT : T.Infinite) :
    ∃ v : ℕ, ({m : ℕ | m ∈ T ∧ min (l m r) (B r) = v}).Infinite := by
  let g : ↥T → Fin (B r + 1) :=
    fun x ↦ ⟨min (l x.1 r) (B r), Nat.lt_succ_of_le (min_le_right _ _)⟩
  obtain ⟨y, hy⟩ := exists_infinite_sub_fiber hT g
  refine ⟨y.1, ?_⟩
  have heq : {m : ℕ | m ∈ T ∧ min (l m r) (B r) = y.1} =
      {m : ℕ | ∃ hm : m ∈ T, g ⟨m, hm⟩ = y} := by
    ext m
    simp only [Set.mem_ofPred_eq, g, Fin.ext_iff]
    exact ⟨fun ⟨hm, hv⟩ ↦ ⟨hm, hv⟩, fun ⟨hm, hv⟩ ↦ ⟨hm, hv⟩⟩
  rwa [heq]

private noncomputable def pigeonholeNextStep (l : ℕ → ℕ → ℕ) (B : ℕ → ℕ) (n : ℕ)
    (cur : {T : Set ℕ // T.Infinite}) : {T : Set ℕ // T.Infinite} := by
  classical
  let K := max (n + 1) (sInf cur.1 + 1)
  let T' : Set ℕ := cur.1 ∩ {m : ℕ | K ≤ m}
  have hex : ∃ v : ℕ, ({m : ℕ | m ∈ T' ∧ min (l m (n + 1)) (B (n + 1)) = v}).Infinite :=
    exists_nat_infinite_bounded_fiber l B (n + 1) (infinite_inter_ge cur.2 K)
  exact ⟨{m : ℕ | m ∈ T' ∧ min (l m (n + 1)) (B (n + 1)) = Nat.find hex}, Nat.find_spec hex⟩

private lemma pigeonholeNextStep_subset (l : ℕ → ℕ → ℕ) (B : ℕ → ℕ) (n : ℕ)
    (cur : {T : Set ℕ // T.Infinite}) : (pigeonholeNextStep l B n cur).1 ⊆ cur.1 :=
  fun _ hm ↦ hm.1.1

private lemma le_of_mem_pigeonholeNextStep (l : ℕ → ℕ → ℕ) (B : ℕ → ℕ) (n : ℕ)
    (cur : {T : Set ℕ // T.Infinite}) {m : ℕ} (hm : m ∈ (pigeonholeNextStep l B n cur).1) :
    max (n + 1) (sInf cur.1 + 1) ≤ m :=
  hm.1.2

private lemma min_eq_of_mem_pigeonholeNextStep (l : ℕ → ℕ → ℕ) (B : ℕ → ℕ) (n : ℕ)
    (cur : {T : Set ℕ // T.Infinite}) {t₁ t₂ : ℕ}
    (ht₁ : t₁ ∈ (pigeonholeNextStep l B n cur).1) (ht₂ : t₂ ∈ (pigeonholeNextStep l B n cur).1) :
    min (l t₁ (n + 1)) (B (n + 1)) = min (l t₂ (n + 1)) (B (n + 1)) :=
  ht₁.2.trans ht₂.2.symm

/-- Coherent nested infinite pigeonhole stabilization: given a finite palette `κ`, a sequence
coloring `col : ℕ → κ`, step upper bounds `B : ℕ → ℕ`, and a triangular step array
`l : ℕ → ℕ → ℕ` satisfying `1 ≤ l m r ≤ B r` for `1 ≤ r ≤ m`, a single recursive construction
produces a color `γ : κ` and an antitone chain `S : ℕ → Set ℕ` (`S 0 ⊇ S 1 ⊇ ⋯`) of infinite sets
with strictly increasing minima `sInf (S n)` such that `col m = γ` on `S 0` and `l · n` is constant
on `S n` for every `n ≥ 1`. -/
theorem exists_antitone_infinite_pigeonhole_chain {κ : Type*} [Finite κ]
    (col : ℕ → κ) (B : ℕ → ℕ) (l : ℕ → ℕ → ℕ)
    (hl : ∀ m, 1 ≤ m → ∀ r, 1 ≤ r → r ≤ m → 1 ≤ l m r ∧ l m r ≤ B r) :
    ∃ (γ : κ) (S : ℕ → Set ℕ),
      Antitone S ∧
      (∀ n : ℕ, (S n).Infinite) ∧
      (∀ m ∈ S 0, 1 ≤ m ∧ col m = γ) ∧
      (∀ n m : ℕ, m ∈ S n → n ≤ m) ∧
      StrictMono (fun n : ℕ ↦ sInf (S n)) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ t₁ ∈ S n, ∀ t₂ ∈ S n, l t₁ n = l t₂ n) := by
  have hpos_inf : ({m : ℕ | 1 ≤ m}).Infinite := by
    simpa using infinite_inter_ge Set.infinite_univ 1
  obtain ⟨γ, hS₀_raw⟩ := exists_infinite_sub_fiber hpos_inf (fun x ↦ col x.1)
  let S₀ : Set ℕ := {m : ℕ | 1 ≤ m ∧ col m = γ}
  have hS₀_inf : S₀.Infinite := by
    have heq : S₀ = {m : ℕ | ∃ hm : m ∈ {k : ℕ | 1 ≤ k}, col m = γ} := by ext m; simp [S₀]
    rwa [heq]
  let chain : ℕ → {T : Set ℕ // T.Infinite} :=
    Nat.rec ⟨S₀, hS₀_inf⟩ (fun n cur ↦ pigeonholeNextStep l B n cur)
  let S : ℕ → Set ℕ := fun n ↦ (chain n).1
  have hAnti : Antitone S :=
    antitone_nat_of_succ_le fun n ↦ pigeonholeNextStep_subset l B n (chain n)
  have hInf : ∀ n : ℕ, (S n).Infinite := fun n ↦ (chain n).2
  have hBase : ∀ m ∈ S 0, 1 ≤ m ∧ col m = γ := fun _ hm ↦ hm
  have hGe : ∀ n m : ℕ, m ∈ S n → n ≤ m := by
    intro n m hm
    cases n with
    | zero => exact Nat.zero_le m
    | succ r => exact le_trans (le_max_left _ _) (le_of_mem_pigeonholeNextStep l B r (chain r) hm)
  have hStrict : StrictMono (fun n : ℕ ↦ sInf (S n)) := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    have hmem : sInf (S (n + 1)) ∈ S (n + 1) := Nat.sInf_mem (hInf (n + 1)).nonempty
    have hle : sInf (S n) + 1 ≤ sInf (S (n + 1)) :=
      le_trans (le_max_right _ _) (le_of_mem_pigeonholeNextStep l B n (chain n) hmem)
    omega
  have hConst : ∀ n : ℕ, 1 ≤ n → ∀ t₁ ∈ S n, ∀ t₂ ∈ S n, l t₁ n = l t₂ n := by
    intro n hn t₁ ht₁ t₂ ht₂
    cases n with
    | zero => omega
    | succ r =>
      have hmin_eq := min_eq_of_mem_pigeonholeNextStep l B r (chain r) ht₁ ht₂
      have ht₁_pos : 1 ≤ t₁ := (hBase t₁ (hAnti (Nat.zero_le (r + 1)) ht₁)).1
      have ht₂_pos : 1 ≤ t₂ := (hBase t₂ (hAnti (Nat.zero_le (r + 1)) ht₂)).1
      have hb₁ : l t₁ (r + 1) ≤ B (r + 1) :=
        (hl t₁ ht₁_pos (r + 1) (by omega) (hGe (r + 1) t₁ ht₁)).2
      have hb₂ : l t₂ (r + 1) ≤ B (r + 1) :=
        (hl t₂ ht₂_pos (r + 1) (by omega) (hGe (r + 1) t₂ ht₂)).2
      rwa [min_eq_left hb₁, min_eq_left hb₂] at hmin_eq
  exact ⟨γ, S, hAnti, hInf, hBase, hGe, hStrict, hConst⟩

/-- Explicit properties of the canonical minimum indices `s_n = sInf (S_n)` and diagonal steps
`d_r = l (sInf (S_r)) r` extracted from an antitone infinite pigeonhole chain `S`. -/
theorem sInf_stabilized_steps_of_antitone_chain {κ : Type*} {col : ℕ → κ} {B : ℕ → ℕ}
    {l : ℕ → ℕ → ℕ} {γ : κ} {S : ℕ → Set ℕ}
    (hl : ∀ m, 1 ≤ m → ∀ r, 1 ≤ r → r ≤ m → 1 ≤ l m r ∧ l m r ≤ B r)
    (hAnti : Antitone S) (hInf : ∀ n : ℕ, (S n).Infinite)
    (hBase : ∀ m ∈ S 0, 1 ≤ m ∧ col m = γ) (hGe : ∀ n m : ℕ, m ∈ S n → n ≤ m)
    (hStrict : StrictMono (fun n : ℕ ↦ sInf (S n)))
    (hConst : ∀ n : ℕ, 1 ≤ n → ∀ t₁ ∈ S n, ∀ t₂ ∈ S n, l t₁ n = l t₂ n) :
    (∀ n : ℕ, sInf (S n) ∈ S n ∧ sInf (S n) ∈ S 0) ∧
    (∀ n : ℕ, 1 ≤ sInf (S n) ∧ n ≤ sInf (S n) ∧ col (sInf (S n)) = γ) ∧
    StrictMono (fun n : ℕ ↦ sInf (S (n + 1))) ∧
    (∀ n r : ℕ, 1 ≤ r → r ≤ n → l (sInf (S n)) r = l (sInf (S r)) r) ∧
    (∀ r : ℕ, 1 ≤ r → 1 ≤ l (sInf (S r)) r ∧ l (sInf (S r)) r ≤ B r) := by
  have hmem : ∀ n : ℕ, sInf (S n) ∈ S n := fun n ↦ Nat.sInf_mem (hInf n).nonempty
  have hmem0 : ∀ n : ℕ, sInf (S n) ∈ S 0 := fun n ↦ hAnti (Nat.zero_le n) (hmem n)
  refine ⟨fun n ↦ ⟨hmem n, hmem0 n⟩, ?_, fun a b hab ↦ hStrict (Nat.add_lt_add_right hab 1),
    fun n r hr1 hrn ↦ hConst r hr1 _ (hAnti hrn (hmem n)) _ (hmem r),
    fun r hr1 ↦ hl _ (hBase _ (hmem0 r)).1 r hr1 (hGe r _ (hmem r))⟩
  intro n
  obtain ⟨h1, hcol⟩ := hBase (sInf (S n)) (hmem0 n)
  exact ⟨h1, hGe n (sInf (S n)) (hmem n), hcol⟩

/-- Combined diagonal stabilization principle packaging `exists_antitone_infinite_pigeonhole_chain`
and `sInf_stabilized_steps_of_antitone_chain` into the strictly increasing index sequence `s` and
stabilized step sequence `d`. -/
theorem exists_stabilized_pigeonhole_diagonal {κ : Type*} [Finite κ]
    (col : ℕ → κ) (B : ℕ → ℕ) (l : ℕ → ℕ → ℕ)
    (hl : ∀ m, 1 ≤ m → ∀ r, 1 ≤ r → r ≤ m → 1 ≤ l m r ∧ l m r ≤ B r) :
    ∃ (γ : κ) (s d : ℕ → ℕ),
      StrictMono s ∧
      (∀ n : ℕ, 1 ≤ s n ∧ n ≤ s n ∧ col (s n) = γ) ∧
      (∀ r : ℕ, 1 ≤ r → 1 ≤ d r ∧ d r ≤ B r) ∧
      (∀ n r : ℕ, 1 ≤ r → r ≤ n → l (s n) r = d r) := by
  obtain ⟨γ, S, hAnti, hInf, hBase, hGe, hStrict, hConst⟩ :=
    exists_antitone_infinite_pigeonhole_chain col B l hl
  obtain ⟨_, hs_props, _, hstab, hd_bounds⟩ :=
    sInf_stabilized_steps_of_antitone_chain hl hAnti hInf hBase hGe hStrict hConst
  exact ⟨γ, fun n ↦ sInf (S n), fun r ↦ l (sInf (S r)) r, hStrict, hs_props, hd_bounds, hstab⟩

private lemma exists_mono_pnatProgCube_of_disjoint_family {c : ℕ} (hc : 1 ≤ c)
    (B : ℕ → ℕ) (J : ℕ → Finset ℕ) (k : ℕ+ → ℕ) (kNat : ℕ → ℕ)
    (hkNat_eq : ∀ r : ℕ+, kNat r = k r) (hk_one : ∀ r, 1 ≤ r → 1 ≤ kNat r)
    (hJ_sep : ∀ m₁ m₂ x y, 1 ≤ m₁ → m₁ < m₂ → x ∈ J m₁ → y ∈ J m₂ → x < y)
    (χ : ℕ+ → ↥(colorPalette c))
    (hex : ∀ m, 1 ≤ m →
      ∃ (e : ℕ) (l : ℕ → ℕ) (γ : ↥(colorPalette c)),
        1 ≤ e ∧
        (∀ r, 1 ≤ r → r ≤ m → 1 ≤ l r ∧ l r ≤ B r) ∧
        progCube m e l kNat ⊆ J m ∧
        ∀ (x : ℕ) (hx : 1 ≤ x), x ∈ progCube m e l kNat → χ ⟨x, hx⟩ = γ) :
    ∃ (d : ℕ+ → ℕ+) (γ : ↥(colorPalette c)),
      (∀ r : ℕ+, (d r : ℕ) ≤ B r) ∧
      ∃ aSeq : ℕ+ → ℕ+, StrictMono aSeq ∧
        ∀ n : ℕ+, ∀ x ∈ pnatProgCube n (aSeq n) d k, χ x = γ := by
  classical
  let defaultColor : ↥(colorPalette c) := ⟨1, mem_colorPalette.mpr ⟨le_rfl, hc⟩⟩
  let eOf : ℕ → ℕ := fun m ↦ if hm : 1 ≤ m then (hex m hm).choose else 1
  let lOf : ℕ → ℕ → ℕ :=
    fun m ↦ if hm : 1 ≤ m then (hex m hm).choose_spec.choose else fun _ ↦ 1
  let colOf : ℕ → ↥(colorPalette c) :=
    fun m ↦ if hm : 1 ≤ m then (hex m hm).choose_spec.choose_spec.choose else defaultColor
  have hspec : ∀ {m : ℕ} (hm : 1 ≤ m),
      1 ≤ eOf m ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ m → 1 ≤ lOf m r ∧ lOf m r ≤ B r) ∧
      progCube m (eOf m) (lOf m) kNat ⊆ J m ∧
      ∀ (x : ℕ) (hx : 1 ≤ x), x ∈ progCube m (eOf m) (lOf m) kNat → χ ⟨x, hx⟩ = colOf m := by
    intro m hm
    dsimp only [eOf, lOf, colOf]
    split_ifs
    exact (hex m hm).choose_spec.choose_spec.choose_spec
  obtain ⟨γ, s, dNat, hs_mono, hs_props, hd_bounds, hstab⟩ :=
    exists_stabilized_pigeonhole_diagonal colOf B lOf (fun m hm ↦ (hspec hm).2.1)
  let d : ℕ+ → ℕ+ := fun r ↦ ⟨dNat r.1, (hd_bounds r.1 r.pos).1⟩
  let aSeq : ℕ+ → ℕ+ := fun n ↦ ⟨eOf (s n.1), (hspec (hs_props n.1).1).1⟩
  have ha_mono : StrictMono aSeq := by
    intro n₁ n₂ hn
    have hs₁ : 1 ≤ s n₁.1 := (hs_props n₁.1).1
    have hs₂ : 1 ≤ s n₂.1 := (hs_props n₂.1).1
    have he₁_mem : eOf (s n₁.1) ∈ J (s n₁.1) :=
      (hspec hs₁).2.2.1 (self_mem_progCube (fun r hr1 _ ↦ hk_one r hr1))
    have he₂_mem : eOf (s n₂.1) ∈ J (s n₂.1) :=
      (hspec hs₂).2.2.1 (self_mem_progCube (fun r hr1 _ ↦ hk_one r hr1))
    exact hJ_sep (s n₁.1) (s n₂.1) _ _ hs₁ (hs_mono hn) he₁_mem he₂_mem
  refine ⟨d, γ, fun r ↦ (hd_bounds r.1 r.pos).2, aSeq, ha_mono, fun n x hx ↦ ?_⟩
  have hs_pos : 1 ≤ s n.1 := (hs_props n.1).1
  have hs_ge : n.1 ≤ s n.1 := (hs_props n.1).2.1
  have hcol_s : colOf (s n.1) = γ := (hs_props n.1).2.2
  have hx_nat : (x : ℕ) ∈ progCube n.1 (eOf (s n.1)) dNat kNat :=
    (mem_pnatProgCube_iff_coe_mem_progCube_of_eq (dNat := dNat) (kNat := kNat)
      (fun _ _ ↦ rfl) (fun r _ ↦ hkNat_eq r)).mp hx
  have hcongr : progCube n.1 (eOf (s n.1)) dNat kNat =
      progCube n.1 (eOf (s n.1)) (lOf (s n.1)) kNat :=
    progCube_congr (fun r hr1 hrn ↦ (hstab n.1 r hr1 hrn).symm) (fun _ _ _ ↦ rfl)
  rw [hcongr] at hx_nat
  have hx_big : (x : ℕ) ∈ progCube (s n.1) (eOf (s n.1)) (lOf (s n.1)) kNat :=
    progCube_subset_of_le hs_ge (fun r hr _ ↦ hk_one r (by omega)) hx_nat
  have hval := (hspec hs_pos).2.2.2 x.1 x.pos hx_big
  rwa [hcol_s] at hval

/-- Strengthened uniform infinitary van der Waerden theorem on `ℕ+`: for `2 ≤ k`, `1 ≤ c`, and any
`[c]`-coloring `χ` of `ℕ+`, there exist positive steps `d : ℕ+ → ℕ+` bounded coordinatewise by
`vdwSeq k c r`, a color `γ ∈ [c]`, and a strictly increasing base-point sequence `aSeq : ℕ+ → ℕ+`
such that every `n`-dimensional progression cube `pnatUniformProgCube n (aSeq n) k d` is
monochromatic with color `γ`. -/
theorem infinitary_van_der_waerden_with_bounds {k c : ℕ} (hk : 2 ≤ k) (hc : 1 ≤ c)
    (χ : ℕ+ → ↥(colorPalette c)) :
    ∃ (d : ℕ+ → ℕ+) (γ : ↥(colorPalette c)),
      (∀ r : ℕ+, (d r : ℕ) ≤ vdwSeq k c r) ∧
      ∃ aSeq : ℕ+ → ℕ+, StrictMono aSeq ∧
        ∀ n : ℕ+, ∀ x ∈ pnatUniformProgCube n (aSeq n) k d, χ x = γ := by
  simp_rw [pnatUniformProgCube_def]
  refine exists_mono_pnatProgCube_of_disjoint_family hc (vdwSeq k c)
    (disjointIterInterval k c) (fun _ ↦ k) (fun _ ↦ k) (fun _ ↦ rfl)
    (fun _ _ ↦ by omega)
    (fun _ _ _ _ hm₁ hlt hx hy ↦ lt_of_mem_disjointIterInterval_lt hk hc hm₁ hlt hx hy)
    χ (fun m hm ↦ ?_)
  let hJm := isPosInterval_disjointIterInterval hk hc hm
  obtain ⟨e, l, γ, he, hl, hsub, hmono⟩ :=
    exists_mono_cube_in_disjointIterInterval hk hc hm
      (fun x ↦ χ ⟨x.1, hJm.one_le_of_mem x.2⟩)
  rw [uniformProgCube_def] at hsub
  refine ⟨e, l, γ, he, hl, hsub, fun x _ hx_mem ↦ ?_⟩
  rw [← uniformProgCube_def] at hx_mem
  exact hmono x hx_mem

/-- Uniform infinitary van der Waerden theorem: for `2 ≤ k`, `1 ≤ c`, and any `[c]`-coloring `χ` of
`ℕ+`, there exist positive steps `d : ℕ+ → ℕ+` and a color `γ ∈ [c]` such that for every dimension
`n : ℕ+` there exists `a : ℕ+` on whose `n`-dimensional progression cube
`pnatUniformProgCube n a k d` the coloring `χ` is identically `γ`. -/
theorem infinitary_van_der_waerden {k c : ℕ} (hk : 2 ≤ k) (hc : 1 ≤ c)
    (χ : ℕ+ → ↥(colorPalette c)) :
    ∃ (d : ℕ+ → ℕ+) (γ : ↥(colorPalette c)),
      ∀ n : ℕ+, ∃ a : ℕ+,
        ∀ x ∈ pnatUniformProgCube n a k d, χ x = γ := by
  obtain ⟨d, γ, _, aSeq, _, hmono⟩ := infinitary_van_der_waerden_with_bounds hk hc χ
  exact ⟨d, γ, fun n ↦ ⟨aSeq n, hmono n⟩⟩

/-! ### 3. Variable-length iterated intervals and variable-length infinitary theorem -/

/-- Variable-length cumulative van der Waerden product `W_n ⋯ W_1` (`1` at `n = 0`) associated with
a length sequence `k : ℕ → ℕ` and palette size `c`. -/
noncomputable def varVdwProd (k : ℕ → ℕ) (c : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => Nat.vanDerWaerden (c ^ varVdwProd k c m) (k (m + 1)) * varVdwProd k c m

/-- Variable-length van der Waerden sequence `W_n` (`W_1 = W(k_1, c)`, `W_{n+1} = W(k_{n+1}, c_n)`,
and `1` at `n = 0`). -/
noncomputable def varVdwSeq (k : ℕ → ℕ) (c : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => Nat.vanDerWaerden (c ^ varVdwProd k c m) (k (m + 1))

/-- Variable-length iterated palette-size sequence `c_n = c^{W_n ⋯ W_1}`. -/
noncomputable def varColorCountSeq (k : ℕ → ℕ) (c n : ℕ) : ℕ := c ^ varVdwProd k c n

@[simp] theorem varVdwProd_zero (k : ℕ → ℕ) (c : ℕ) : varVdwProd k c 0 = 1 := by rfl

@[simp] theorem varVdwSeq_zero (k : ℕ → ℕ) (c : ℕ) : varVdwSeq k c 0 = 1 := by rfl

/-- Step recurrence `varVdwSeq k c (m + 1) = Nat.vanDerWaerden (c ^ varVdwProd k c m) (k (m + 1))`.
-/
theorem varVdwSeq_succ (k : ℕ → ℕ) (c m : ℕ) :
    varVdwSeq k c (m + 1) = Nat.vanDerWaerden (c ^ varVdwProd k c m) (k (m + 1)) := by rfl

/-- Step recurrence `varVdwProd k c (m + 1) = varVdwSeq k c (m + 1) * varVdwProd k c m`. -/
theorem varVdwProd_succ (k : ℕ → ℕ) (c m : ℕ) :
    varVdwProd k c (m + 1) = varVdwSeq k c (m + 1) * varVdwProd k c m := by rfl

/-- Definitional equality for `varColorCountSeq`. -/
theorem varColorCountSeq_def (k : ℕ → ℕ) (c n : ℕ) :
    varColorCountSeq k c n = c ^ varVdwProd k c n := by rfl

/-- Initial value `varVdwSeq k c 1 = Nat.vanDerWaerden c (k 1)`. -/
@[simp]
theorem varVdwSeq_one (k : ℕ → ℕ) (c : ℕ) :
    varVdwSeq k c 1 = Nat.vanDerWaerden c (k 1) := by
  change Nat.vanDerWaerden (c ^ 1) (k 1) = Nat.vanDerWaerden c (k 1)
  rw [pow_one]

@[simp]
theorem varVdwProd_one (k : ℕ → ℕ) (c : ℕ) : varVdwProd k c 1 = varVdwSeq k c 1 := by
  rw [varVdwProd_succ, varVdwProd_zero, mul_one]

/-- Product formula `varVdwProd k c n = ∏ i ∈ Finset.Icc 1 n, varVdwSeq k c i`. -/
theorem varVdwProd_eq_prod (k : ℕ → ℕ) (c n : ℕ) :
    varVdwProd k c n = ∏ i ∈ Finset.Icc 1 n, varVdwSeq k c i := by
  induction n with
  | zero => simp
  | succ m ihm =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotMem : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.prod_insert hnotMem, varVdwProd_succ, ihm]

/-- Explicit power-of-product formula `varColorCountSeq k c n = c^{∏_{i=1}^n varVdwSeq k c i}`. -/
theorem varColorCountSeq_eq_pow_prod (k : ℕ → ℕ) (c n : ℕ) :
    varColorCountSeq k c n = c ^ (∏ i ∈ Finset.Icc 1 n, varVdwSeq k c i) := by
  rw [varColorCountSeq_def, varVdwProd_eq_prod]

/-- Compatibility of `varVdwProd` with `vdwProd` for constant length sequences. -/
@[simp]
theorem varVdwProd_const (k₀ c n : ℕ) : varVdwProd (fun _ ↦ k₀) c n = vdwProd k₀ c n := by
  induction n with
  | zero => simp
  | succ m ihm =>
    rw [varVdwProd_succ, varVdwSeq_succ, ihm, vdwProd_succ, vdwSeq_succ, colorCountSeq_def]

/-- Compatibility of `varVdwSeq` with `vdwSeq` for constant length sequences. -/
@[simp]
theorem varVdwSeq_const (k₀ c n : ℕ) : varVdwSeq (fun _ ↦ k₀) c n = vdwSeq k₀ c n := by
  cases n with
  | zero => simp
  | succ m => rw [varVdwSeq_succ, varVdwProd_const, vdwSeq_succ, colorCountSeq_def]

/-- Compatibility of `varColorCountSeq` with `colorCountSeq` for constant length sequences. -/
@[simp]
theorem varColorCountSeq_const (k₀ c n : ℕ) :
    varColorCountSeq (fun _ ↦ k₀) c n = colorCountSeq k₀ c n := by
  rw [varColorCountSeq_def, varVdwProd_const, colorCountSeq_def]

/-- Lower bound `1 ≤ varColorCountSeq k c n` whenever `1 ≤ c`. -/
theorem one_le_varColorCountSeq {c : ℕ} (hc : 1 ≤ c) (k : ℕ → ℕ) (n : ℕ) :
    1 ≤ varColorCountSeq k c n := by
  rw [varColorCountSeq_def]; exact Nat.one_le_pow _ _ hc

/-- Lower bound `k n ≤ varVdwSeq k c n` whenever `1 ≤ c` and `1 ≤ n`. -/
theorem le_varVdwSeq {c n : ℕ} (hc : 1 ≤ c) (hn : 1 ≤ n) (k : ℕ → ℕ) :
    k n ≤ varVdwSeq k c n := by
  cases n with
  | zero => omega
  | succ m =>
    rw [varVdwSeq_succ, ← varColorCountSeq_def]
    exact Nat.le_vanDerWaerden (one_le_varColorCountSeq hc k m) (k (m + 1))

/-- Lower bound `2 ≤ varVdwSeq k c n` when `2 ≤ k n`, `1 ≤ c`, and `1 ≤ n`. -/
theorem two_le_varVdwSeq {c n : ℕ} {k : ℕ → ℕ} (hk : 2 ≤ k n) (hc : 1 ≤ c) (hn : 1 ≤ n) :
    2 ≤ varVdwSeq k c n :=
  le_trans hk (le_varVdwSeq hc hn k)

/-- Lower bound `1 ≤ varVdwProd k c n` when `1 ≤ c` and `2 ≤ k r` for `1 ≤ r ≤ n`. -/
theorem one_le_varVdwProd {c n : ℕ} {k : ℕ → ℕ}
    (hk : ∀ r, 1 ≤ r → r ≤ n → 2 ≤ k r) (hc : 1 ≤ c) :
    1 ≤ varVdwProd k c n := by
  induction n with
  | zero => exact le_rfl
  | succ m ihm =>
    rw [varVdwProd_succ]
    have hseq := two_le_varVdwSeq (hk (m + 1) (by omega) le_rfl) hc (by omega)
    exact Nat.mul_pos (by omega) (ihm fun r hr1 hrm ↦ hk r hr1 (by omega))

/-- Lower bound `2 ≤ varVdwProd k c n` when `1 ≤ c`, `1 ≤ n`, and `2 ≤ k r` for `1 ≤ r ≤ n`. -/
theorem two_le_varVdwProd {c n : ℕ} {k : ℕ → ℕ}
    (hk : ∀ r, 1 ≤ r → r ≤ n → 2 ≤ k r) (hc : 1 ≤ c) (hn : 1 ≤ n) :
    2 ≤ varVdwProd k c n := by
  cases n with
  | zero => omega
  | succ m =>
    rw [varVdwProd_succ]
    have hseq := two_le_varVdwSeq (hk (m + 1) (by omega) le_rfl) hc (by omega)
    have hprod : 1 ≤ varVdwProd k c m :=
      one_le_varVdwProd (fun r hr1 hrm ↦ hk r hr1 (by omega)) hc
    simpa using Nat.mul_le_mul hseq hprod

/-- Variable-length iterated interval `𝓘(I, n, k, c)` built recursively from a base interval `I`
(`∅` at `n = 0`, `I` at `n = 1`, and the union of `varVdwSeq k c (m + 2)` translates of
`varIterInterval I (m + 1) k c` by multiples of `varVdwProd k c (m + 1)`). -/
noncomputable def varIterInterval (I : Finset ℕ) (n : ℕ) (k : ℕ → ℕ) (c : ℕ) : Finset ℕ :=
  match n with
  | 0 => ∅
  | 1 => I
  | m + 2 =>
    (Finset.range (varVdwSeq k c (m + 2))).biUnion fun i ↦
      shiftFinset (i * varVdwProd k c (m + 1)) (varIterInterval I (m + 1) k c)

@[simp]
theorem varIterInterval_zero (I : Finset ℕ) (k : ℕ → ℕ) (c : ℕ) :
    varIterInterval I 0 k c = ∅ := by rfl

@[simp]
theorem varIterInterval_one (I : Finset ℕ) (k : ℕ → ℕ) (c : ℕ) :
    varIterInterval I 1 k c = I := by rfl

/-- Recursive union formula for `varIterInterval I (n + 1) k c` when `1 ≤ n`. -/
theorem varIterInterval_succ {n : ℕ} (hn : 1 ≤ n) (I : Finset ℕ) (k : ℕ → ℕ) (c : ℕ) :
    varIterInterval I (n + 1) k c =
      (Finset.range (varVdwSeq k c (n + 1))).biUnion fun i ↦
        shiftFinset (i * varVdwProd k c n) (varIterInterval I n k c) := by
  cases n with
  | zero => omega
  | succ _ => rfl

/-- Compatibility of `varIterInterval` with `iterInterval` for constant length sequences. -/
@[simp]
theorem varIterInterval_const (I : Finset ℕ) (n k₀ c : ℕ) :
    varIterInterval I n (fun _ ↦ k₀) c = iterInterval I n k₀ c := by
  induction n with
  | zero => simp
  | succ m ihm =>
    cases m with
    | zero => simp
    | succ r =>
      rw [varIterInterval_succ (Nat.succ_pos r), iterInterval_succ (Nat.succ_pos r),
        varVdwSeq_const, varVdwProd_const, ihm]

private lemma shiftFinset_biUnion_var {α : Type*} (b : ℕ) (s : Finset α) (f : α → Finset ℕ) :
    shiftFinset b (s.biUnion f) = s.biUnion fun x ↦ shiftFinset b (f x) := by
  ext y
  simp only [mem_shiftFinset, Finset.mem_biUnion]
  exact ⟨fun ⟨a, ⟨x, hx, ha⟩, hy⟩ ↦ ⟨x, hx, a, ha, hy⟩,
    fun ⟨x, hx, a, ha, hy⟩ ↦ ⟨a, ⟨x, hx, ha⟩, hy⟩⟩

private lemma biUnion_range_posInterval_mul_var {W L : ℕ} (hW : 1 ≤ W) (hL : 1 ≤ L) (a₀ : ℕ) :
    ((Finset.range W).biUnion fun i ↦ posInterval (a₀ + i * L) (a₀ + L - 1 + i * L)) =
      posInterval a₀ (a₀ + W * L - 1) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_posInterval]
  constructor
  · rintro ⟨i, hi, hlo, hhi⟩
    have hmul : (i + 1) * L ≤ W * L := Nat.mul_le_mul_right L (by omega)
    rw [Nat.add_mul, one_mul] at hmul
    exact ⟨by omega, by omega⟩
  · rintro ⟨hlo, hhi⟩
    let q := (x - a₀) / L
    let r := (x - a₀) % L
    have hdiv : L * q + r = x - a₀ := Nat.div_add_mod (x - a₀) L
    have hr : r < L := Nat.mod_lt (x - a₀) hL
    have hqL : q * L + r = x - a₀ := by rwa [Nat.mul_comm] at hdiv
    have hWL : 1 ≤ W * L := Nat.mul_pos hW hL
    have hq_lt : q < W := by
      by_contra! hWq
      have hle : W * L ≤ q * L := Nat.mul_le_mul_right L hWq
      omega
    exact ⟨q, hq_lt, by omega, by omega⟩

/-- Closed-interval formula for `varIterInterval I n k c` when `1 ≤ c`, `1 ≤ n`, `2 ≤ k r` on
`[1, n]`, `IsPosInterval I`, and `I.card = varVdwSeq k c 1`. -/
theorem varIterInterval_eq_posInterval {c n : ℕ} {k : ℕ → ℕ}
    (hk : ∀ r, 1 ≤ r → r ≤ n → 2 ≤ k r) (hc : 1 ≤ c) (hn : 1 ≤ n)
    {I : Finset ℕ} (hI : IsPosInterval I) (hcard : I.card = varVdwSeq k c 1) :
    varIterInterval I n k c =
      posInterval (I.min' hI.nonempty) (I.min' hI.nonempty + varVdwProd k c n - 1) := by
  revert hk
  refine Nat.le_induction ?_ ?_ n hn
  · intro _
    rw [varIterInterval_one, varVdwProd_one, ← hcard, ← hI.max'_eq]
    exact hI.eq_posInterval_min'_max'
  · intro m hm ihm hk
    have hk_m : ∀ r, 1 ≤ r → r ≤ m → 2 ≤ k r := fun r hr1 hrm ↦ hk r hr1 (by omega)
    rw [varIterInterval_succ hm, ihm hk_m]
    have hW : 1 ≤ varVdwSeq k c (m + 1) := by
      have := two_le_varVdwSeq (hk (m + 1) (by omega) le_rfl) hc (by omega); omega
    have hL : 1 ≤ varVdwProd k c m := one_le_varVdwProd hk_m hc
    simp only [shiftFinset_posInterval]
    rw [varVdwProd_succ]
    exact biUnion_range_posInterval_mul_var hW hL (I.min' hI.nonempty)

/-- `varIterInterval I n k c` is a positive integer interval under the variable-length interval
hypotheses. -/
theorem isPosInterval_varIterInterval {c n : ℕ} {k : ℕ → ℕ}
    (hk : ∀ r, 1 ≤ r → r ≤ n → 2 ≤ k r) (hc : 1 ≤ c) (hn : 1 ≤ n)
    {I : Finset ℕ} (hI : IsPosInterval I) (hcard : I.card = varVdwSeq k c 1) :
    IsPosInterval (varIterInterval I n k c) := by
  rw [varIterInterval_eq_posInterval hk hc hn hI hcard]
  have ha := hI.one_le_min'
  have hL := two_le_varVdwProd hk hc hn
  exact isPosInterval_posInterval ha (by omega)

/-- Exact cardinality `(varIterInterval I n k c).card = varVdwProd k c n` under the variable-length
interval hypotheses. -/
theorem card_varIterInterval {c n : ℕ} {k : ℕ → ℕ}
    (hk : ∀ r, 1 ≤ r → r ≤ n → 2 ≤ k r) (hc : 1 ≤ c) (hn : 1 ≤ n)
    {I : Finset ℕ} (hI : IsPosInterval I) (hcard : I.card = varVdwSeq k c 1) :
    (varIterInterval I n k c).card = varVdwProd k c n := by
  rw [varIterInterval_eq_posInterval hk hc hn hI hcard]
  have hL := two_le_varVdwProd hk hc hn
  rw [card_posInterval (by omega)]; omega

/-- Translation equivariance `𝕋^b (varIterInterval I n k c) = varIterInterval (𝕋^b I) n k c`. -/
theorem shiftFinset_varIterInterval (b : ℕ) (I : Finset ℕ) (n : ℕ) (k : ℕ → ℕ) (c : ℕ) :
    shiftFinset b (varIterInterval I n k c) = varIterInterval (shiftFinset b I) n k c := by
  induction n with
  | zero => simp
  | succ m ihm =>
    cases m with
    | zero => simp
    | succ r =>
      simp only [varIterInterval_succ (Nat.succ_pos r), shiftFinset_biUnion_var]
      refine Finset.biUnion_congr rfl fun i _ ↦ ?_
      rw [← ihm, shiftFinset_add, shiftFinset_add, Nat.add_comm]

/-- Containment of every unit-shifted sliding window `𝕋^i (varIterInterval I n k c)` inside
`varIterInterval I (n + 1) k c` when `i < varVdwSeq k c (n + 1)`. -/
theorem shiftFinset_varIterInterval_subset_succ {c n : ℕ} {k : ℕ → ℕ}
    (hk : ∀ r, 1 ≤ r → r ≤ n + 1 → 2 ≤ k r) (hc : 1 ≤ c) (hn : 1 ≤ n)
    {I : Finset ℕ} (hI : IsPosInterval I) (hcard : I.card = varVdwSeq k c 1)
    {i : ℕ} (hi : i < varVdwSeq k c (n + 1)) :
    shiftFinset i (varIterInterval I n k c) ⊆ varIterInterval I (n + 1) k c := by
  have hk_n : ∀ r, 1 ≤ r → r ≤ n → 2 ≤ k r := fun r hr1 hrn ↦ hk r hr1 (by omega)
  rw [varIterInterval_eq_posInterval hk_n hc hn hI hcard,
    varIterInterval_eq_posInterval hk hc (by omega) hI hcard,
    shiftFinset_posInterval, varVdwProd_succ]
  intro x hx
  rw [mem_posInterval] at hx ⊢
  have hL : 1 ≤ varVdwProd k c n := one_le_varVdwProd hk_n hc
  have himul : i ≤ (varVdwSeq k c (n + 1) - 1) * varVdwProd k c n := by
    calc
      i = i * 1 := (mul_one i).symm
      _ ≤ (varVdwSeq k c (n + 1) - 1) * varVdwProd k c n := Nat.mul_le_mul (by omega) hL
  have hsum : (varVdwSeq k c (n + 1) - 1) * varVdwProd k c n + varVdwProd k c n =
      varVdwSeq k c (n + 1) * varVdwProd k c n := by
    have h1 : (varVdwSeq k c (n + 1) - 1 + 1) * varVdwProd k c n =
        (varVdwSeq k c (n + 1) - 1) * varVdwProd k c n + varVdwProd k c n := by
      rw [Nat.add_mul, one_mul]
    rw [← h1, Nat.sub_add_cancel (by omega)]
  omega

private lemma exists_mono_cube_in_varIterInterval_one {c : ℕ} {k : ℕ → ℕ}
    (hk1 : 2 ≤ k 1) {I : Finset ℕ} (hI : IsPosInterval I)
    (hcard : I.card = varVdwSeq k c 1) (hc : 1 ≤ c)
    (χ : ↥(varIterInterval I 1 k c) → ↥(colorPalette c)) :
    ∃ (a : ℕ) (d : ℕ → ℕ) (γ : ↥(colorPalette c)),
      1 ≤ a ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ 1 → 1 ≤ d r ∧ d r ≤ varVdwSeq k c r) ∧
      ∃ hsub : progCube 1 a d k ⊆ varIterInterval I 1 k c,
        ∀ (x : ℕ) (hx : x ∈ progCube 1 a d k), χ ⟨x, hsub hx⟩ = γ := by
  let a₀ := I.min' hI.nonempty
  let W₁ := Nat.vanDerWaerden c (k 1)
  have ha₀ : 1 ≤ a₀ := hI.one_le_min'
  have hI_eq : varIterInterval I 1 k c = posInterval a₀ (a₀ + W₁ - 1) := by
    have hk_one : ∀ r, 1 ≤ r → r ≤ 1 → 2 ≤ k r := by
      intro r hr1 hrn; obtain rfl : r = 1 := by omega
      exact hk1
    simpa [a₀, W₁] using varIterInterval_eq_posInterval hk_one hc le_rfl hI hcard
  have hmem₁ : ∀ t : Fin W₁, a₀ + t.1 ∈ varIterInterval I 1 k c := fun t ↦ by
    rw [hI_eq, mem_posInterval]; have ht := t.2; omega
  let cFin : Fin W₁ → Fin c := fun t ↦ colorPaletteEquivFin c (χ ⟨a₀ + t.1, hmem₁ t⟩)
  obtain ⟨i₀, r₀, d₁, hd₁, hprog⟩ := Nat.isArithProgRamsey_vanDerWaerden c (k 1) cFin
  obtain ⟨h1_lt, _⟩ := hprog 1 (by dsimp; omega)
  have hd₁_le : d₁ ≤ varVdwSeq k c 1 := by
    rw [varVdwSeq_one]; change d₁ ≤ W₁; omega
  let d : ℕ → ℕ := fun _ ↦ d₁
  have hsub : progCube 1 (a₀ + r₀) d k ⊆ varIterInterval I 1 k c := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_progCube_iff.mp hx
    have hsum : ∑ r ∈ Finset.Icc 1 1, j r * d r = j 1 * d₁ := by simp [d]
    rw [hsum]
    obtain ⟨hlt, _⟩ := hprog (j 1) (hj 1 le_rfl le_rfl)
    have heq : a₀ + r₀ + j 1 * d₁ = a₀ + (r₀ + j 1 * d₁) := by omega
    rw [heq]; exact hmem₁ ⟨r₀ + j 1 * d₁, hlt⟩
  refine ⟨a₀ + r₀, d, (colorPaletteEquivFin c).symm i₀, by omega,
    fun r hr1 hrn ↦ ?_, hsub, fun x hx ↦ ?_⟩
  · obtain rfl : r = 1 := by omega
    exact ⟨hd₁, hd₁_le⟩
  · obtain ⟨j, hj, rfl⟩ := mem_progCube_iff.mp hx
    have hsum : ∑ r ∈ Finset.Icc 1 1, j r * d r = j 1 * d₁ := by simp [d]
    obtain ⟨hlt, hcol⟩ := hprog (j 1) (hj 1 le_rfl le_rfl)
    have hpt : (⟨a₀ + r₀ + ∑ r ∈ Finset.Icc 1 1, j r * d r, hsub hx⟩ :
        ↥(varIterInterval I 1 k c)) =
        ⟨a₀ + (r₀ + j 1 * d₁), hmem₁ ⟨r₀ + j 1 * d₁, hlt⟩⟩ := by
      ext; rw [Subtype.coe_mk, Subtype.coe_mk, hsum]; omega
    apply (colorPaletteEquivFin c).injective
    rw [Equiv.apply_symm_apply, hpt]
    exact hcol

/-- Monochromatic variable-length progression-cube theorem on `varIterInterval I n k c`: for
`1 ≤ c`, `1 ≤ n`, `2 ≤ k r` on `[1, n]`, any positive integer interval `I` of cardinality
`varVdwSeq k c 1`, and any `[c]`-coloring `χ` of `varIterInterval I n k c`, there exist `a ≥ 1`,
steps `1 ≤ d_r ≤ varVdwSeq k c r`, and a color `γ ∈ [c]` such that
`progCube n a d k ⊆ varIterInterval I n k c` is monochromatic with color `γ`. -/
theorem exists_mono_cube_in_varIterInterval {c n : ℕ} {k : ℕ → ℕ}
    (hk : ∀ r, 1 ≤ r → r ≤ n → 2 ≤ k r) (hc : 1 ≤ c) (hn : 1 ≤ n)
    {I : Finset ℕ} (hI : IsPosInterval I) (hcard : I.card = varVdwSeq k c 1)
    (χ : ↥(varIterInterval I n k c) → ↥(colorPalette c)) :
    ∃ (a : ℕ) (d : ℕ → ℕ) (γ : ↥(colorPalette c)),
      1 ≤ a ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ n → 1 ≤ d r ∧ d r ≤ varVdwSeq k c r) ∧
      ∃ hsub : progCube n a d k ⊆ varIterInterval I n k c,
        ∀ (x : ℕ) (hx : x ∈ progCube n a d k), χ ⟨x, hsub hx⟩ = γ := by
  suffices hgen : ∀ (n₀ : ℕ), 1 ≤ n₀ → (∀ r, 1 ≤ r → r ≤ n₀ → 2 ≤ k r) →
      ∀ (I : Finset ℕ) (hI : IsPosInterval I), I.card = varVdwSeq k c 1 →
        ∀ (χ : ↥(varIterInterval I n₀ k c) → ↥(colorPalette c)),
          ∃ (a : ℕ) (d : ℕ → ℕ) (γ : ↥(colorPalette c)),
            1 ≤ a ∧
            (∀ r : ℕ, 1 ≤ r → r ≤ n₀ → 1 ≤ d r ∧ d r ≤ varVdwSeq k c r) ∧
            ∃ hsub : progCube n₀ a d k ⊆ varIterInterval I n₀ k c,
              ∀ (x : ℕ) (hx : x ∈ progCube n₀ a d k), χ ⟨x, hsub hx⟩ = γ from
    hgen n hn hk I hI hcard χ
  intro n₀ hn₀
  refine Nat.le_induction ?_ ?_ n₀ hn₀
  · intro hk₁ I hI hcard χ
    exact exists_mono_cube_in_varIterInterval_one (hk₁ 1 le_rfl le_rfl) hI hcard hc χ
  · intro m hm ihm hk_succ I hI hcard χ
    have hk_m : ∀ r, 1 ≤ r → r ≤ m → 2 ≤ k r := fun r hr1 hrm ↦ hk_succ r hr1 (by omega)
    have hkm1 : 2 ≤ k (m + 1) := hk_succ (m + 1) (by omega) le_rfl
    let a₀ := I.min' hI.nonempty
    let L := varVdwProd k c m
    let W' := varVdwSeq k c (m + 1)
    have hL : 1 ≤ L := one_le_varVdwProd hk_m hc
    have hIm_eq : varIterInterval I m k c = posInterval a₀ (a₀ + L - 1) :=
      varIterInterval_eq_posInterval hk_m hc hm hI hcard
    have hmem_win : ∀ {i t : ℕ}, t < L → a₀ + i + t ∈ shiftFinset i (varIterInterval I m k c) := by
      intro i t ht; rw [hIm_eq, shiftFinset_posInterval, mem_posInterval]; omega
    have hmem_succ : ∀ {i t : ℕ}, i < W' → t < L → a₀ + i + t ∈ varIterInterval I (m + 1) k c :=
      fun hi ht ↦ shiftFinset_varIterInterval_subset_succ hk_succ hc hm hI hcard hi (hmem_win ht)
    let wordOf : Fin W' → (Fin L → Fin c) :=
      fun i t ↦ colorPaletteEquivFin c (χ ⟨a₀ + i.1 + t.1, hmem_succ i.2 t.2⟩)
    have hcard_word : Fintype.card (Fin L → Fin c) = varColorCountSeq k c m := by
      simp [varColorCountSeq_def, L]
    let ePal : (Fin L → Fin c) ≃ Fin (varColorCountSeq k c m) :=
      Fintype.equivFinOfCardEq hcard_word
    have hram : Nat.IsArithProgRamsey W' (fun _ : Fin (varColorCountSeq k c m) ↦ k (m + 1)) := by
      change Nat.IsArithProgRamsey (varVdwSeq k c (m + 1)) _
      rw [varVdwSeq_succ, ← varColorCountSeq_def]
      exact Nat.isArithProgRamsey_vanDerWaerden (varColorCountSeq k c m) (k (m + 1))
    obtain ⟨iStar, b₀, dStar, hdStar_pos, hprog⟩ := hram (ePal ∘ wordOf)
    obtain ⟨hb₀_lt, hb₀_col⟩ := hprog 0 (by dsimp; omega)
    obtain ⟨hb₁_lt, _⟩ := hprog 1 (by dsimp; omega)
    have hb₀ : b₀ < W' := by simpa using hb₀_lt
    have hb₁ : b₀ + dStar < W' := by simpa using hb₁_lt
    have hdStar_le : dStar ≤ W' := by omega
    let I' := shiftFinset b₀ I
    have hI' : IsPosInterval I' := hI.shiftFinset b₀
    have hcard' : I'.card = varVdwSeq k c 1 := by rw [card_shiftFinset, hcard]
    have hI'_iter : varIterInterval I' m k c = shiftFinset b₀ (varIterInterval I m k c) :=
      (shiftFinset_varIterInterval b₀ I m k c).symm
    have hsub_b₀ : varIterInterval I' m k c ⊆ varIterInterval I (m + 1) k c := by
      rw [hI'_iter]
      exact shiftFinset_varIterInterval_subset_succ hk_succ hc hm hI hcard hb₀
    obtain ⟨a, d, γ, ha, hd, hsub₀, hmono₀⟩ :=
      ihm hk_m I' hI' hcard' (fun y ↦ χ ⟨y.1, hsub_b₀ y.2⟩)
    classical
    let d' : ℕ → ℕ := Function.update d (m + 1) dStar
    have hcube_congr : progCube m a d' k = progCube m a d k :=
      progCube_congr (fun r _ hr ↦ by have hne : r ≠ m + 1 := by omega
                                      simp [d', hne])
        (fun _ _ _ ↦ rfl)
    have hdecomp : progCube (m + 1) a d' k =
        (Finset.range (k (m + 1))).biUnion fun j ↦ shiftFinset (j * dStar) (progCube m a d k) := by
      rw [progCube_succ_eq_biUnion, hcube_congr]; simp [d']
    have hstep_cell : ∀ {j y : ℕ}, j < k (m + 1) → y ∈ progCube m a d k →
        ∃ hmem : y + j * dStar ∈ varIterInterval I (m + 1) k c,
          χ ⟨y + j * dStar, hmem⟩ = γ := by
      intro j y hj hy
      have hy_win : y ∈ posInterval (a₀ + b₀) (a₀ + L - 1 + b₀) := by
        have hy' := hsub₀ hy; rwa [hI'_iter, hIm_eq, shiftFinset_posInterval] at hy'
      obtain ⟨hylo, hyhi⟩ := mem_posInterval.mp hy_win
      let t := y - (a₀ + b₀)
      have ht : t < L := by omega
      have hy_eq : y = a₀ + b₀ + t := by omega
      obtain ⟨hbj, hcol_j⟩ := hprog j hj
      have hmem_x : y + j * dStar ∈ varIterInterval I (m + 1) k c := by
        have hx_eq : y + j * dStar = a₀ + (b₀ + j * dStar) + t := by omega
        rw [hx_eq]; exact hmem_succ hbj ht
      refine ⟨hmem_x, ?_⟩
      have hword_eq : wordOf ⟨b₀ + j * dStar, hbj⟩ = wordOf ⟨b₀, hb₀⟩ := by
        apply ePal.injective
        have h0 : ePal (wordOf ⟨b₀, hb₀⟩) = iStar := by simpa using hb₀_col
        exact hcol_j.trans h0.symm
      have hχ_eq : χ ⟨a₀ + (b₀ + j * dStar) + t, hmem_succ hbj ht⟩ =
          χ ⟨a₀ + b₀ + t, hmem_succ hb₀ ht⟩ :=
        (colorPaletteEquivFin c).injective (congrFun hword_eq ⟨t, ht⟩)
      have hpt₁ : (⟨y + j * dStar, hmem_x⟩ : ↥(varIterInterval I (m + 1) k c)) =
          ⟨a₀ + (b₀ + j * dStar) + t, hmem_succ hbj ht⟩ := by
        ext; change y + j * dStar = a₀ + (b₀ + j * dStar) + t; omega
      have hpt₂ : (⟨a₀ + b₀ + t, hmem_succ hb₀ ht⟩ : ↥(varIterInterval I (m + 1) k c)) =
          ⟨y, hsub_b₀ (hsub₀ hy)⟩ := by ext; exact hy_eq.symm
      rw [hpt₁, hχ_eq, hpt₂]; exact hmono₀ y hy
    have hsub : progCube (m + 1) a d' k ⊆ varIterInterval I (m + 1) k c := by
      intro x hx
      rw [hdecomp, Finset.mem_biUnion] at hx
      obtain ⟨j, hj, hshift⟩ := hx
      obtain ⟨y, hy, rfl⟩ := mem_shiftFinset.mp hshift
      exact (hstep_cell (Finset.mem_range.mp hj) hy).1
    refine ⟨a, d', γ, ha, fun r hr1 hrn ↦ ?_, hsub, fun x hx ↦ ?_⟩
    · by_cases hr : r = m + 1
      · subst hr
        have hdStar_one : 1 ≤ dStar := hdStar_pos
        have hdStar_seq : dStar ≤ varVdwSeq k c (m + 1) := hdStar_le
        simpa [d'] using And.intro hdStar_one hdStar_seq
      · simpa [d', hr] using hd r hr1 (by omega)
    · rw [hdecomp, Finset.mem_biUnion] at hx
      obtain ⟨j, hj, hshift⟩ := hx
      obtain ⟨y, hy, rfl⟩ := mem_shiftFinset.mp hshift
      exact (hstep_cell (Finset.mem_range.mp hj) hy).2

/-- Variable-length sequence of pairwise disjoint iterated intervals `J_m` associated with
`k : ℕ → ℕ` and `c : ℕ`. -/
private noncomputable def varDisjointIterInterval (k : ℕ → ℕ) (c : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => posInterval 1 (varVdwSeq k c 1)
  | m + 2 =>
    let prevMax := (varDisjointIterInterval k c (m + 1)).max.unbotD 0
    varIterInterval (posInterval (1 + prevMax) (varVdwSeq k c 1 + prevMax)) (m + 2) k c

/-- Variable-length shifted base interval `J_m^* = [1 + max J_m, varVdwSeq k c 1 + max J_m]`. -/
private noncomputable def varNextBaseInterval (k : ℕ → ℕ) (c m : ℕ) : Finset ℕ :=
  posInterval (1 + (varDisjointIterInterval k c m).max.unbotD 0)
    (varVdwSeq k c 1 + (varDisjointIterInterval k c m).max.unbotD 0)

private lemma isPosInterval_varNextBaseInterval {c : ℕ} {k : ℕ → ℕ}
    (hk1 : 2 ≤ k 1) (hc : 1 ≤ c) (m : ℕ) :
    IsPosInterval (varNextBaseInterval k c m) := by
  have hW₁ : 2 ≤ varVdwSeq k c 1 := two_le_varVdwSeq hk1 hc le_rfl
  exact isPosInterval_posInterval (by omega) (by omega)

private lemma card_varNextBaseInterval {c : ℕ} {k : ℕ → ℕ}
    (hk1 : 2 ≤ k 1) (hc : 1 ≤ c) (m : ℕ) :
    (varNextBaseInterval k c m).card = varVdwSeq k c 1 := by
  change (posInterval _ _).card = varVdwSeq k c 1
  have hW₁ : 2 ≤ varVdwSeq k c 1 := two_le_varVdwSeq hk1 hc le_rfl
  rw [card_posInterval (by omega)]; omega

private lemma isPosInterval_varDisjointIterInterval {c m : ℕ} {k : ℕ → ℕ}
    (hk : ∀ r, 1 ≤ r → 2 ≤ k r) (hc : 1 ≤ c) (hm : 1 ≤ m) :
    IsPosInterval (varDisjointIterInterval k c m) := by
  rcases m with _ | _ | r
  · omega
  · have hW₁ : 2 ≤ varVdwSeq k c 1 := two_le_varVdwSeq (hk 1 le_rfl) hc le_rfl
    exact isPosInterval_posInterval le_rfl (by omega)
  · exact isPosInterval_varIterInterval (fun s hs1 _ ↦ hk s hs1) hc (by omega)
      (isPosInterval_varNextBaseInterval (hk 1 le_rfl) hc (r + 1))
      (card_varNextBaseInterval (hk 1 le_rfl) hc (r + 1))

private lemma lt_of_mem_varDisjointIterInterval_lt {c m₁ m₂ x y : ℕ} {k : ℕ → ℕ}
    (hk : ∀ r, 1 ≤ r → 2 ≤ k r) (hc : 1 ≤ c) (hm₁ : 1 ≤ m₁) (hlt : m₁ < m₂)
    (hx : x ∈ varDisjointIterInterval k c m₁)
    (hy : y ∈ varDisjointIterInterval k c m₂) : x < y := by
  refine lt_of_mem_step_chain
    (fun m hm ↦ (isPosInterval_varDisjointIterInterval hk hc hm).nonempty)
    (fun m hm u hu v hv ↦ ?_) hm₁ hlt hx hy
  cases m with
  | zero => omega
  | succ r =>
    have hJm := isPosInterval_varDisjointIterInterval hk hc (by omega : 1 ≤ r + 1)
    have hu_le : u ≤ (varDisjointIterInterval k c (r + 1)).max' hJm.nonempty :=
      Finset.le_max' _ u hu
    have hbase := isPosInterval_varNextBaseInterval (hk 1 le_rfl) hc (r + 1)
    let m₀ := (varNextBaseInterval k c (r + 1)).min' hbase.nonempty
    have hmin_mem : m₀ ∈ varNextBaseInterval k c (r + 1) := Finset.min'_mem _ hbase.nonempty
    change m₀ ∈ posInterval (1 + (varDisjointIterInterval k c (r + 1)).max.unbotD 0)
      (varVdwSeq k c 1 + (varDisjointIterInterval k c (r + 1)).max.unbotD 0) at hmin_mem
    rw [← Finset.coe_max' hJm.nonempty, WithBot.unbotD_coe, mem_posInterval] at hmin_mem
    change v ∈ varIterInterval (varNextBaseInterval k c (r + 1)) (r + 2) k c at hv
    rw [varIterInterval_eq_posInterval (fun s hs1 _ ↦ hk s hs1) hc (by omega) hbase
        (card_varNextBaseInterval (hk 1 le_rfl) hc (r + 1)), mem_posInterval] at hv
    change m₀ ≤ v ∧ _ at hv
    omega

private lemma exists_mono_cube_in_varDisjointIterInterval {c m : ℕ} {k : ℕ → ℕ}
    (hk : ∀ r, 1 ≤ r → 2 ≤ k r) (hc : 1 ≤ c) (hm : 1 ≤ m)
    (χ : ↥(varDisjointIterInterval k c m) → ↥(colorPalette c)) :
    ∃ (e : ℕ) (l : ℕ → ℕ) (γ : ↥(colorPalette c)),
      1 ≤ e ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ m → 1 ≤ l r ∧ l r ≤ varVdwSeq k c r) ∧
      ∃ hsub : progCube m e l k ⊆ varDisjointIterInterval k c m,
        ∀ (x : ℕ) (hx : x ∈ progCube m e l k), χ ⟨x, hsub hx⟩ = γ := by
  rcases m with _ | _ | r
  · omega
  · have hW₁ : 2 ≤ varVdwSeq k c 1 := two_le_varVdwSeq (hk 1 le_rfl) hc le_rfl
    have hI : IsPosInterval (posInterval 1 (varVdwSeq k c 1)) :=
      isPosInterval_posInterval le_rfl (by omega)
    have hcard : (posInterval 1 (varVdwSeq k c 1)).card = varVdwSeq k c 1 := by
      rw [card_posInterval (by omega)]; omega
    exact exists_mono_cube_in_varIterInterval (fun s hs1 _ ↦ hk s hs1) hc le_rfl hI hcard χ
  · exact exists_mono_cube_in_varIterInterval (fun s hs1 _ ↦ hk s hs1) hc (by omega)
      (isPosInterval_varNextBaseInterval (hk 1 le_rfl) hc (r + 1))
      (card_varNextBaseInterval (hk 1 le_rfl) hc (r + 1)) χ

/-- Strengthened variable-length infinitary van der Waerden theorem on `ℕ+` recording explicit step
bounds `(d r : ℕ) ≤ varVdwSeq (fun m ↦ k m.toPNat') c r` and a strictly increasing base-point
sequence `aSeq : ℕ+ → ℕ+`. -/
theorem infinitary_van_der_waerden_seq_with_bounds {c : ℕ} (hc : 1 ≤ c) {k : ℕ+ → ℕ}
    (hk : ∀ n : ℕ+, 2 ≤ k n) (χ : ℕ+ → ↥(colorPalette c)) :
    ∃ (d : ℕ+ → ℕ+) (γ : ↥(colorPalette c)),
      (∀ r : ℕ+, (d r : ℕ) ≤ varVdwSeq (fun m ↦ k m.toPNat') c r) ∧
      ∃ aSeq : ℕ+ → ℕ+, StrictMono aSeq ∧
        ∀ n : ℕ+, ∀ x ∈ pnatProgCube n (aSeq n) d k, χ x = γ := by
  let kNat : ℕ → ℕ := fun m ↦ k m.toPNat'
  have hkNat : ∀ r, 1 ≤ r → 2 ≤ kNat r := fun r _ ↦ hk r.toPNat'
  refine exists_mono_pnatProgCube_of_disjoint_family hc (varVdwSeq kNat c)
    (varDisjointIterInterval kNat c) k kNat
    (fun r ↦ by have htop : (r : ℕ).toPNat' = r := PNat.succPNat_natPred r; simp [kNat, htop])
    (fun r hr1 ↦ le_trans (by omega) (hkNat r hr1))
    (fun _ _ _ _ hm₁ hlt hx hy ↦ lt_of_mem_varDisjointIterInterval_lt hkNat hc hm₁ hlt hx hy)
    χ (fun m hm ↦ ?_)
  let hJm := isPosInterval_varDisjointIterInterval hkNat hc hm
  obtain ⟨e, l, γ, he, hl, hsub, hmono⟩ :=
    exists_mono_cube_in_varDisjointIterInterval hkNat hc hm
      (fun x ↦ χ ⟨x.1, hJm.one_le_of_mem x.2⟩)
  exact ⟨e, l, γ, he, hl, hsub, fun x _ hx_mem ↦ hmono x hx_mem⟩

/-- Unrestricted variable-length infinitary van der Waerden theorem (without monotonicity on `k`):
for `1 ≤ c`, any sequence `k : ℕ+ → ℕ` with `∀ n, 2 ≤ k n`, and any `[c]`-coloring `χ` of `ℕ+`,
there exist `d : ℕ+ → ℕ+` and `γ ∈ [c]` such that every `n : ℕ+` admits a monochromatic progression
cube `pnatProgCube n a d k` of color `γ`. -/
theorem infinitary_van_der_waerden_seq_general {c : ℕ} (hc : 1 ≤ c) {k : ℕ+ → ℕ}
    (hk : ∀ n : ℕ+, 2 ≤ k n) (χ : ℕ+ → ↥(colorPalette c)) :
    ∃ (d : ℕ+ → ℕ+) (γ : ↥(colorPalette c)),
      ∀ n : ℕ+, ∃ a : ℕ+,
        ∀ x ∈ pnatProgCube n a d k, χ x = γ := by
  obtain ⟨d, γ, _, aSeq, _, hmono⟩ := infinitary_van_der_waerden_seq_with_bounds hc hk χ
  exact ⟨d, γ, fun n ↦ ⟨aSeq n, hmono n⟩⟩

/-- Logical equivalence showing that `2 ≤ k 1` together with `Monotone k` on `ℕ+` is equivalent to
`∀ n : ℕ+, 2 ≤ k n` together with `Monotone k`. -/
theorem two_le_one_and_monotone_iff {k : ℕ+ → ℕ} :
    (2 ≤ k 1 ∧ Monotone k) ↔ ((∀ n : ℕ+, 2 ≤ k n) ∧ Monotone k) :=
  ⟨fun ⟨hk₁, hmono⟩ ↦ ⟨fun n ↦ hk₁.trans (hmono (pnat_one_le n)), hmono⟩,
    fun ⟨hk, hmono⟩ ↦ ⟨hk 1, hmono⟩⟩

/-- Monotone variable-length infinitary van der Waerden theorem: for `1 ≤ c`, any monotone sequence
`k : ℕ+ → ℕ` with `2 ≤ k 1`, and any `[c]`-coloring `χ` of `ℕ+`, there exist `d : ℕ+ → ℕ+` and
`γ ∈ [c]` such that every `n : ℕ+` admits a monochromatic progression cube `pnatProgCube n a d k`
of color `γ`. -/
theorem infinitary_van_der_waerden_seq {c : ℕ} (hc : 1 ≤ c) {k : ℕ+ → ℕ}
    (hk₁ : 2 ≤ k 1) (hmono : Monotone k) (χ : ℕ+ → ↥(colorPalette c)) :
    ∃ (d : ℕ+ → ℕ+) (γ : ↥(colorPalette c)),
      ∀ n : ℕ+, ∃ a : ℕ+,
        ∀ x ∈ pnatProgCube n a d k, χ x = γ :=
  infinitary_van_der_waerden_seq_general hc (fun n ↦ hk₁.trans (hmono (pnat_one_le n))) χ

/-! ### 4. Arbitrary finite palettes, `0`-indexed `ℕ` formulations, non-vacuity, and sharpness -/

/-- Variable-length infinitary van der Waerden theorem for colorings of `ℕ+` into an arbitrary
finite palette `κ`. -/
theorem infinitary_van_der_waerden_seq_of_finite {κ : Type*} [Finite κ] {k : ℕ+ → ℕ}
    (hk : ∀ n : ℕ+, 2 ≤ k n) (χ : ℕ+ → κ) :
    ∃ (d : ℕ+ → ℕ+) (γ : κ),
      ∀ n : ℕ+, ∃ a : ℕ+,
        ∀ x ∈ pnatProgCube n a d k, χ x = γ := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  have hc : 1 ≤ Fintype.card κ := Fintype.card_pos_iff.mpr ⟨χ 1⟩
  let e : κ ≃ ↥(colorPalette (Fintype.card κ)) :=
    (Fintype.equivFin κ).trans (colorPaletteEquivFin (Fintype.card κ)).symm
  obtain ⟨d, γ₀, hcube⟩ := infinitary_van_der_waerden_seq_general hc hk (e ∘ χ)
  refine ⟨d, e.symm γ₀, fun n ↦ ?_⟩
  obtain ⟨a, ha⟩ := hcube n
  refine ⟨a, fun x hx ↦ e.injective ?_⟩
  rw [Equiv.apply_symm_apply]
  exact ha x hx

/-- Uniform infinitary van der Waerden theorem for colorings of `ℕ+` into an arbitrary finite
palette `κ`. -/
theorem infinitary_van_der_waerden_of_finite {κ : Type*} [Finite κ] {k : ℕ} (hk : 2 ≤ k)
    (χ : ℕ+ → κ) :
    ∃ (d : ℕ+ → ℕ+) (γ : κ),
      ∀ n : ℕ+, ∃ a : ℕ+,
        ∀ x ∈ pnatUniformProgCube n a k d, χ x = γ := by
  simp_rw [pnatUniformProgCube_def]
  exact infinitary_van_der_waerden_seq_of_finite (fun _ ↦ hk) χ

/-- `0`-indexed `ℕ` / `Fin n` formulation of the variable-length infinitary van der Waerden theorem
for arbitrary finite colorings `χ : ℕ → κ`. -/
theorem infinitary_van_der_waerden_seq_nat {κ : Type*} [Finite κ] {k : ℕ → ℕ}
    (hk : ∀ i : ℕ, 2 ≤ k i) (χ : ℕ → κ) :
    ∃ (d : ℕ → ℕ) (γ : κ),
      (∀ i : ℕ, 0 < d i) ∧
      ∀ n : ℕ, ∃ a : ℕ, 0 < a ∧
        ∀ j : Fin n → ℕ, (∀ i : Fin n, j i ≤ k i.1 - 1) →
          χ (a + ∑ i : Fin n, j i * d i.1) = γ := by
  let k' : ℕ+ → ℕ := fun r ↦ k (r.1 - 1)
  have hk' : ∀ r : ℕ+, 2 ≤ k' r := fun r ↦ hk (r.1 - 1)
  obtain ⟨d', γ, hcube⟩ := infinitary_van_der_waerden_seq_of_finite hk' (fun x : ℕ+ ↦ χ x.1)
  let d : ℕ → ℕ := fun i ↦ (d' ⟨i + 1, Nat.succ_pos i⟩ : ℕ)
  refine ⟨d, γ, fun i ↦ (d' ⟨i + 1, Nat.succ_pos i⟩).pos, fun n ↦ ?_⟩
  cases n with
  | zero =>
    obtain ⟨a₁, ha₁⟩ := hcube 1
    have ha₁_mem : a₁ ∈ pnatProgCube 1 a₁ d' k' := by
      rw [mem_pnatProgCube_iff]
      refine ⟨fun _ ↦ 0, fun r _ ↦ ?_, by simp⟩
      dsimp only; have := hk' r; omega
    exact ⟨a₁.1, a₁.pos, fun _ _ ↦ by simpa using ha₁ a₁ ha₁_mem⟩
  | succ m =>
    let n' : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
    obtain ⟨a', ha'⟩ := hcube n'
    refine ⟨a'.1, a'.pos, fun j hj ↦ ?_⟩
    let xVal : ℕ := a'.1 + ∑ i : Fin (m + 1), j i * d i.1
    let x : ℕ+ := ⟨xVal, Nat.add_pos_left a'.pos _⟩
    have hx_mem : x ∈ pnatProgCube n' a' d' k' := by
      rw [mem_pnatProgCube_iff]
      let j' : ℕ+ → ℕ := fun r ↦ if hr : r.1 - 1 < m + 1 then j ⟨r.1 - 1, hr⟩ else 0
      refine ⟨j', fun r hrn ↦ ?_, ?_⟩
      · have hr_lt : r.1 - 1 < m + 1 := by
          have hr_le : r.1 ≤ m + 1 := hrn; have := r.pos; omega
        have hj_le := hj ⟨r.1 - 1, hr_lt⟩
        dsimp only at hj_le
        have hk_ge := hk (r.1 - 1)
        simp only [j', hr_lt, ↓reduceDIte, k']
        omega
      · change a'.1 + ∑ i : Fin (m + 1), j i * d i.1 =
            a'.1 + ∑ r ∈ Finset.Icc (1 : ℕ+) n', j' r * (d' r : ℕ)
        congr 1
        refine Finset.sum_bij
          (fun (i : Fin (m + 1)) _ ↦ (⟨i.1 + 1, Nat.succ_pos i.1⟩ : ℕ+)) ?_ ?_ ?_ ?_
        · intro i _
          exact Finset.mem_Icc.mpr ⟨pnat_one_le _, Nat.succ_le_of_lt i.2⟩
        · intro i₁ _ i₂ _ heq
          have hval : i₁.1 + 1 = i₂.1 + 1 := congrArg PNat.val heq
          exact Fin.ext (by omega)
        · intro r hr
          have hr_le : (r : ℕ) ≤ m + 1 := (Finset.mem_Icc.mp hr).2
          have hr_pos : 0 < (r : ℕ) := r.pos
          refine ⟨⟨(r : ℕ) - 1, by omega⟩, Finset.mem_univ _, ?_⟩
          apply PNat.eq
          change (r : ℕ) - 1 + 1 = (r : ℕ)
          omega
        · intro i _
          simp [j', d]
    exact ha' x hx_mem

/-- `0`-indexed `ℕ` / `Fin n` formulation of the uniform infinitary van der Waerden theorem for
arbitrary finite colorings `χ : ℕ → κ`. -/
theorem infinitary_van_der_waerden_nat {κ : Type*} [Finite κ] {k : ℕ} (hk : 2 ≤ k) (χ : ℕ → κ) :
    ∃ (d : ℕ → ℕ) (γ : κ),
      (∀ i : ℕ, 0 < d i) ∧
      ∀ n : ℕ, ∃ a : ℕ, 0 < a ∧
        ∀ j : Fin n → ℕ, (∀ i : Fin n, j i ≤ k - 1) →
          χ (a + ∑ i : Fin n, j i * d i.1) = γ :=
  infinitary_van_der_waerden_seq_nat (fun _ ↦ hk) χ

private def parityColoring : ℕ+ → ↥(colorPalette 2) :=
  fun x ↦ ⟨(x : ℕ) % 2 + 1, mem_colorPalette.mpr ⟨by omega, by omega⟩⟩

private lemma surjective_parityColoring : Function.Surjective parityColoring := by
  rintro ⟨y, hy⟩
  obtain ⟨hy1, hy2⟩ := mem_colorPalette.mp hy
  rcases (by omega : y = 1 ∨ y = 2) with rfl | rfl
  · exact ⟨2, Subtype.ext (by change (parityColoring 2 : ℕ) = 1; decide)⟩
  · exact ⟨1, Subtype.ext (by change (parityColoring 1 : ℕ) = 2; decide)⟩

/-- Non-vacuous intended-domain witness at `k = 3, c = 2`: the explicit surjective parity coloring
`x ↦ (x % 2) + 1` on `ℕ+` jointly satisfies the uniform infinitary van der Waerden theorem with
bounded steps `d_r ≤ vdwSeq 3 2 r` and strictly increasing base points `aSeq`. -/
theorem exists_surjective_infinitary_van_der_waerden_three_two :
    ∃ χ : ℕ+ → ↥(colorPalette 2),
      Function.Surjective χ ∧
      ∃ (d : ℕ+ → ℕ+) (γ : ↥(colorPalette 2)) (aSeq : ℕ+ → ℕ+),
        StrictMono aSeq ∧
        (∀ r : ℕ+, (d r : ℕ) ≤ vdwSeq 3 2 r) ∧
        ∀ n : ℕ+, ∀ x ∈ pnatUniformProgCube n (aSeq n) 3 d, χ x = γ := by
  obtain ⟨d, γ, hd, aSeq, ha_mono, hmono⟩ :=
    infinitary_van_der_waerden_with_bounds (k := 3) (c := 2) (by omega) (by omega) parityColoring
  exact ⟨parityColoring, surjective_parityColoring, d, γ, aSeq, ha_mono, hd, hmono⟩

/-- Non-vacuous intended-domain witness for the strictly increasing length sequence
`k n = (n : ℕ) + 1` (`2 ≤ k 1`, `StrictMono k`, `Monotone k`) and an explicit surjective
`[2]`-coloring of `ℕ+`. -/
theorem exists_surjective_infinitary_van_der_waerden_seq_strictMono :
    2 ≤ ((1 : ℕ+) : ℕ) + 1 ∧
    StrictMono (fun n : ℕ+ ↦ (n : ℕ) + 1) ∧
    Monotone (fun n : ℕ+ ↦ (n : ℕ) + 1) ∧
    ∃ χ : ℕ+ → ↥(colorPalette 2),
      Function.Surjective χ ∧
      ∃ (d : ℕ+ → ℕ+) (γ : ↥(colorPalette 2)) (aSeq : ℕ+ → ℕ+),
        StrictMono aSeq ∧
        ∀ n : ℕ+, ∀ x ∈ pnatProgCube n (aSeq n) d (fun m : ℕ+ ↦ (m : ℕ) + 1), χ x = γ := by
  have hk₁ : 2 ≤ ((1 : ℕ+) : ℕ) + 1 := by decide
  have hstrict : StrictMono (fun n : ℕ+ ↦ (n : ℕ) + 1) := by
    intro a b hab
    change (a : ℕ) + 1 < (b : ℕ) + 1
    have hlt : (a : ℕ) < (b : ℕ) := hab
    omega
  obtain ⟨d, γ, _, aSeq, ha_mono, hmono⟩ :=
    infinitary_van_der_waerden_seq_with_bounds (c := 2) (by omega)
      (k := fun m : ℕ+ ↦ (m : ℕ) + 1) (fun n ↦ by have := n.pos; omega) parityColoring
  exact ⟨hk₁, hstrict, hstrict.monotone, parityColoring, surjective_parityColoring,
    d, γ, aSeq, ha_mono, hmono⟩

/-- Sharpness of palette finiteness: for the infinite identity coloring `id : ℕ+ → ℕ+` and `k = 2`,
no step sequence `d : ℕ+ → ℕ+` and color `γ : ℕ+` admit even a `1`-dimensional monochromatic
progression cube `pnatUniformProgCube 1 a 2 d`. -/
theorem not_forall_infinitary_van_der_waerden_infinite_palette :
    ¬ ∃ (d : ℕ+ → ℕ+) (γ : ℕ+),
      ∃ a : ℕ+, ∀ x ∈ pnatUniformProgCube 1 a 2 d, (id : ℕ+ → ℕ+) x = γ := by
  rintro ⟨d, γ, a, hmono⟩
  have ha₀ : a ∈ pnatUniformProgCube 1 a 2 d := by
    rw [mem_pnatUniformProgCube_iff]
    exact ⟨fun _ ↦ 0, fun _ _ ↦ Nat.zero_lt_two, by simp⟩
  let b : ℕ+ := ⟨(a : ℕ) + (d 1 : ℕ), Nat.add_pos_left a.pos _⟩
  have hb₁ : b ∈ pnatUniformProgCube 1 a 2 d := by
    rw [mem_pnatUniformProgCube_iff]
    exact ⟨fun _ ↦ 1, fun _ _ ↦ Nat.one_lt_two, by simp [b]⟩
  have h0 : a = γ := hmono a ha₀
  have h1 : b = γ := hmono b hb₁
  have heq : (a : ℕ) = (a : ℕ) + (d 1 : ℕ) := congrArg PNat.val (h0.trans h1.symm)
  have hd_pos := (d 1).pos
  omega

end Papers.arxiv_2106_14383
