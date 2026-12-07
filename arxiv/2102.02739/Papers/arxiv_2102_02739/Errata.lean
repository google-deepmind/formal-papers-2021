module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niccolò Castronuovo, "On the number of
   fixed points of the map $\gamma$", arXiv:2102.02739, https://arxiv.org/abs/2102.02739.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2102_02739.TracksAndBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Source Discrepancy Counterexamples for `arXiv:2102.02739`

Compiling Lean 4 counterexamples on genuine mathematical carriers for the statement discrepancies
identified in Niccolò Castronuovo, *On the number of fixed points of the map $\gamma$*
(`arXiv:2102.02739v4`).

## Main declarations

* `erratum1_literalStepF_non_stabilizing`: under the literal Section 1 Step `i` rule applied to
  `(0, 0)`, `literalStepF i 0 0 = i + 1` rather than stabilizing at `1`.
* `erratum2_pingPong_empty_counterexample`: without nonemptiness of `X₁, X₂`, the empty sets on
  `ZMod 2` satisfy the hypotheses of Lemma 2.2 while the generated semigroup is trivial.
* `erratum3_action_not_free_on_z_axis`, `erratum3_action_not_free_at_zero_one`: `matG` fixes
  `(x, 0)` for every `x : ℤ`, and `(matG * matS) • (0, 1) = matS • (0, 1)`, so the action of
  `H` on `ℤ × ℤ` is not free outside the positive/negative wedges.
* `erratum4_cRec_four_ne_typo`: at `n = 4`, `cRec 4 = 76` whereas
  `5 * cRec 3 - 5 * bRec 2 + cRec 1 = 81`.
* `erratum_mod_remainder_order_counterexample`: at `(n, k) = (2, 1)`,
  `(2 * n - 2 * k + 1) % k = 0` yields `F 1 0 = 0 ≠ 1 = F 2 1`, whereas the repaired modulus
  `k % (2 * n - 2 * k + 1) = 1` gives `F 1 1 = 1 = F 2 1`.
* `erratum_phi_iterate_typo_counterexample`: for `(3, 1) = S^0 G S^0 G (1, 1)` (`l = 2`,
  `i₂ = 0`), `(phiMap^[0]) (3, 1) = (3, 1) ≠ (1, 1)` whereas `(phiMap^[2]) (3, 1) = (1, 1)`.
* `erratum_sdiv_restatement_typo_counterexample`: at `n = 8, x = 2, h = 1`, `h ∣ x` and
  `(2 * x + 1) ∣ (2 * n - 2 * h + 1)` give `F 8 6 = 1`, whereas
  `¬ ((2 * x + 1) ∣ 2 * n - 2 * x + 1)`.
* `erratum6_track_vector_p_zero_counterexample`: at `n = 2`, `aSeq 2 - 1 = 1` whereas no element in
  row `2` has track vector `(a, (1)^p, b)` with `a, b, p ≥ 1` (`p = 0` is required).
* `erratum7_upperBound_sign_counterexample`: at `n = 2`, `(F_rowSum 2 : ℚ) = 2 > 7 / 12 =
  5 * 2 / 6 - 13 / 12`, whereas the repaired bound `5 * n / 6 + 11 / 12` holds for all `n > 1`.

## Source correspondence

* Companion disproofs to the formalization notes in `Papers/arxiv-2102.02739/README.md`.

## Formalization notes

* Formalized counterexamples for all seven source discrepancies documented in
  `Papers/arxiv-2102.02739/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2102_02739

/-- Discrepancy 1 (Section 1, Step `i`): literal application of the `(n + k, k)` rule to `(0, 0)`
gives `literalStepF i 0 0 = i + 1` for all `i : ℕ`, whereas `F 0 0 = 1`. -/
theorem erratum1_literalStepF_non_stabilizing (i : ℕ) :
    literalStepF i 0 0 = i + 1 ∧ F 0 0 = 1 :=
  ⟨literalStepF_zero_zero i, F_zero_zero⟩

/-- Discrepancy 2 (Section 2, Lemma 2.2): taking `Γ = ZMod 2` (multiplicative), `γ₁ = γ₂ = 1`,
and `X₁ = X₂ = ∅` satisfies disjointness and `γ_r • (X₁ ∪ X₂) ⊆ X_r`, yet `FreeSemigroup.lift`
is not injective. -/
theorem erratum2_pingPong_empty_counterexample :
    ∃ (Γ X : Type) (_ : Group Γ) (_ : MulAction Γ X) (γ₁ γ₂ : Γ) (X₁ X₂ : Set X),
      Disjoint X₁ X₂ ∧
      (∀ x ∈ X₁ ∪ X₂, γ₁ • x ∈ X₁) ∧
      (∀ x ∈ X₁ ∪ X₂, γ₂ • x ∈ X₂) ∧
      ¬ Function.Injective (FreeSemigroup.lift (Bool.rec γ₁ γ₂)) := by
  refine ⟨Multiplicative (ZMod 2), Unit, inferInstance,
    MulAction.compHom Unit (1 : Multiplicative (ZMod 2) →* (Unit →* Unit)),
    1, 1, ∅, ∅, disjoint_bot_left, by simp, by simp, fun hinj ↦ ?_⟩
  have h1 : FreeSemigroup.lift (Bool.rec (1 : Multiplicative (ZMod 2)) 1)
      (FreeSemigroup.of false) =
      FreeSemigroup.lift (Bool.rec (1 : Multiplicative (ZMod 2)) 1)
      (FreeSemigroup.of true) := rfl
  exact absurd (hinj h1) (by decide)

/-- Discrepancy 3a (Section 2, Theorem `\label{free}`): `matG` fixes `(x, 0)` for every `x : ℤ`,
so the action of `H` on `ℤ × ℤ` is not free at `(x, 0)`. -/
theorem erratum3_action_not_free_on_z_axis (x : ℤ) :
    (⟨matG, matG_mem_H⟩ : H) • ((x, 0) : ℤ × ℤ) = (1 : H) • ((x, 0) : ℤ × ℤ) ∧
      (⟨matG, matG_mem_H⟩ : H) ≠ (1 : H) := by
  refine ⟨?_, ?_⟩
  · rw [matG_H_smul, one_smul, affG_mk, add_zero]
  · intro heq
    have hmat := congrArg (fun g : H ↦ (g.1 : Matrix (Fin 3) (Fin 3) ℤ) 0 1) heq
    simp at hmat

/-- Discrepancy 3b (Section 2, Theorem `\label{free}`): even in `{y > 0}`, `(matG * matS) • (0, 1) =
(-1, 0) = matS • (0, 1)` while `matG * matS ≠ matS`. -/
theorem erratum3_action_not_free_at_zero_one :
    ((⟨matG, matG_mem_H⟩ : H) * (⟨matS, matS_mem_H⟩ : H)) • ((0, 1) : ℤ × ℤ) =
      (⟨matS, matS_mem_H⟩ : H) • ((0, 1) : ℤ × ℤ) ∧
      ((⟨matG, matG_mem_H⟩ : H) * (⟨matS, matS_mem_H⟩ : H)) ≠ (⟨matS, matS_mem_H⟩ : H) := by
  refine ⟨?_, ?_⟩
  · rw [mul_smul, matS_H_smul, matG_H_smul, affS_mk, affG_mk]
    norm_num
  · intro heq
    have hmat := congrArg (fun g : H ↦ (g.1 : Matrix (Fin 3) (Fin 3) ℤ) 0 0) heq
    simp at hmat

/-- Discrepancy 4 (Section 2, Lemma `\label{matrices}`): at `n = 4`, the `(0, 2)` entry of `(S G)^4`
is `cRec 4 = 76`, whereas the printed recurrence `5 * c(3) - 5 * b(2) + c(1)` evaluates to `81`. -/
theorem erratum4_cRec_four_ne_typo :
    cRec 4 = 76 ∧ 5 * cRec 3 - 5 * bRec 2 + cRec 1 = 81 := by
  decide

/-- Discrepancy 5 (Section 3, Lemma `\label{lemma}`): at `(n, k) = (2, 1)`, the prose remainder
`(2 * n - 2 * k + 1) % k = 3 % 1 = 0` yields `F 1 0 = 0 ≠ 1 = F 2 1`, whereas the repaired
remainder `k % (2 * n - 2 * k + 1) = 1 % 3 = 1` gives `F 1 1 = 1 = F 2 1`. -/
theorem erratum_mod_remainder_order_counterexample :
    F 2 1 = 1 ∧
      F (2 - 1) ((2 * 2 - 2 * 1 + 1) % 1) = 0 ∧
      F (2 - 1) (1 % (2 * 2 - 2 * 1 + 1)) = 1 := by
  have h21 : F 2 1 = 1 := F_eq_one_of_dvd (by decide) (one_dvd 2)
  have h10 : F 1 0 = 0 := F_pos_zero (by decide)
  have h11 : F 1 1 = 1 := F_one_one
  refine ⟨h21, ?_, ?_⟩
  · simpa using h10
  · simp [h11]

/-- Discrepancy 6a (Section 6, line 638): for `(3, 1) = S^0 G S^0 G (1, 1)` (`l = 2`, `i₂ = 0`),
iterating `phiMap` `i₂ = 0` times gives `(3, 1) ≠ (1, 1)`, whereas iterating `l = 2` times gives
`(1, 1)`. -/
theorem erratum_phi_iterate_typo_counterexample :
    evalWord (FreeMonoid.of true ^ 0 * FreeMonoid.of false *
      (FreeMonoid.of true ^ 0 * FreeMonoid.of false)) (1, 1) = ((3 : ℤ), (1 : ℤ)) ∧
      (phiMap^[0]) (3, 1) ≠ (1, 1) ∧
      (phiMap^[2]) (3, 1) = (1, 1) := by
  refine ⟨by decide, by decide, ?_⟩
  simp [Function.iterate_succ_apply', phiMap_mk]

/-- Discrepancy 6b (Section 6, lines 663 & 670): at `n = 8, x = 2, h = 1`, `h ∣ x` and
`(2 * x + 1) ∣ (2 * n - 2 * h + 1)` give `F 8 6 =
  1`, whereas `¬ ((2 * x + 1) ∣ 2 * n - 2 * x + 1)`. -/
theorem erratum_sdiv_restatement_typo_counterexample :
    (1 ∣ 2 ∧ (2 * 2 + 1) ∣ (2 * 8 - 2 * 1 + 1) ∧ F 8 6 = 1) ∧
      ¬ ((2 * 2 + 1) ∣ (2 * 8 - 2 * 2 + 1)) := by
  refine ⟨⟨⟨2, rfl⟩, ⟨3, rfl⟩, F_sub_eq_one_witness.2.2.2⟩, by decide⟩

/-- Discrepancy 6c (Section 6, Theorem 6.1 & Corollary 6.2): at `n = 2`, `aSeq 2 - 1 = 1`, whereas
no track vector `(a, (1)^p, b)` with `a, b, p ≥ 1` lands in row `2` (`p = 0` is required). -/
theorem erratum6_track_vector_p_zero_counterexample :
    aSeq 2 - 1 = 1 ∧
      ∀ a b p : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ p →
        (trackPoint ([a] ++ List.replicate p 1 ++ [b])).1 ≠ 2 := by
  refine ⟨by decide, fun a b p ha hb hp hpt ↦ ?_⟩
  have hev := evalWord_track_a_ones_b (p := p) ha hb
  rw [trackPoint_def, hev] at hpt
  dsimp only at hpt
  have hnn : (0 : ℤ) ≤ 2 * (a : ℤ) * ((b : ℤ) - 1) * ((p : ℤ) + 1) +
      (a : ℤ) * ((p : ℤ) + 2) + ((b : ℤ) - 1) := by
    have hb0 : (0 : ℤ) ≤ (b : ℤ) - 1 := by
      have : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
      linarith
    have ha0 : (0 : ℤ) ≤ (a : ℤ) := Nat.cast_nonneg a
    have hp0 : (0 : ℤ) ≤ (p : ℤ) := Nat.cast_nonneg p
    have hprod : (0 : ℤ) ≤ 2 * (a : ℤ) * ((b : ℤ) - 1) * ((p : ℤ) + 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha0) hb0) (by linarith)
    nlinarith
  have h1 : 2 * (a : ℤ) * ((b : ℤ) - 1) * ((p : ℤ) + 1) +
      (a : ℤ) * ((p : ℤ) + 2) + ((b : ℤ) - 1) = 2 := by
    have : (((2 * (a : ℤ) * ((b : ℤ) - 1) * ((p : ℤ) + 1) +
        (a : ℤ) * ((p : ℤ) + 2) + ((b : ℤ) - 1)).toNat : ℤ)) = 2 := by exact_mod_cast hpt
    rw [Int.toNat_of_nonneg hnn] at this; exact this
  have haZ : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
  have hbZ' : (0 : ℤ) ≤ (b : ℤ) - 1 := by
    have : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
    linarith
  have hpZ : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hprod2 : (0 : ℤ) ≤ 2 * (a : ℤ) * ((b : ℤ) - 1) * ((p : ℤ) + 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hbZ') (by linarith)
  have hap : (3 : ℤ) ≤ (a : ℤ) * ((p : ℤ) + 2) := by nlinarith
  linarith

/-- Discrepancy 7 (Section 7, line 733): at `n = 2`, `(F_rowSum 2 : ℚ) = 2 > 7 / 12 =
5 * 2 / 6 - 13 / 12`, whereas the repaired bound `5 * 2 / 6 + 11 / 12 = 31 / 12` holds. -/
theorem erratum7_upperBound_sign_counterexample :
    (F_rowSum 2 : ℚ) = 2 ∧
      5 * (2 : ℚ) / 6 - 13 / 12 < (F_rowSum 2 : ℚ) ∧
      (F_rowSum 2 : ℚ) ≤ 5 * (2 : ℚ) / 6 + 11 / 12 := by
  have hF2 : F_rowSum 2 = 2 := by decide
  rw [hF2]; norm_num

end Papers.arxiv_2102_02739
