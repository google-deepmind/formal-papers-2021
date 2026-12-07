module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sven Puchinger, Johan Rosenkilde, Grigory
   Solomatov, "Improved Power Decoding of Algebraic Geometry Codes", arXiv:2105.00178 (v2),
   https://arxiv.org/abs/2105.00178. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2105_00178.LinearSystem

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Int.ConditionallyCompleteOrder
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

/-!
# Decoding Radius and Asymptotic Johnson-Radius Convergence

This module formalizes Section 5 of Sven Puchinger, Johan Rosenkilde, and Grigory Solomatov,
*Improved Power Decoding of Algebraic Geometry Codes* (`arXiv:2105.00178v2`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2105_00178.PointedGoppaCode.decodingRadiusSet`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.decodingRadius`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.decodingRadius_mem`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.two_le_finrank_of_decodingRadius_lt`:
  the power-decoding radius `τ_max`, its attainment, and failure above `τ_max`.
- `Papers.arxiv_2105_00178.PointedGoppaCode.dim_vDivisor_ge`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.dim_wDivisor_ge`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.dim_qDivisor_sub_ge`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.dim_qDivisor_eq`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.systemCols_ge`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.systemRows_le`:
  Riemann–Roch dimension bounds for `V_t`, `W_j`, `Q_t`, and the system matrix `U`.
- `Papers.arxiv_2105_00178.PointedGoppaCode.lin_sys_fail_of_lam_gt`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.two_le_finrank_ker_of_lam_gt`:
  linear-system failure threshold and kernel-dimension lower bound `2 ≤ dim ker U`.
- `Papers.arxiv_2105_00178.PointedGoppaCode.tauMaxReal`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.tauMaxBound`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.decodingRadius_le_tauMaxBound`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.decodingRadius_eq_tauMaxBound`:
  closed-form upper bound on `τ_max` and exact equality in the generic interpolator regime.
- `Papers.arxiv_2105_00178.PointedGoppaCode.tauMaxReal_asymptotics`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.tauMaxBound_asymptotics`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.decodingRadius_asymptotics`:
  asymptotic `O(1/i)` convergence to the Johnson radius `n (1 - √(γ / n))`.

## Source correspondence

- `power-decoding-ag.tex` (`arXiv:2105.00178v2`, Section 5):
  - `Definition 5.1` (`power-decoding-ag.tex:462-465`): `decodingRadiusSet`, `decodingRadius`,
    `two_le_finrank_of_decodingRadius_lt`.
  - `Lemma 5.2` (`power-decoding-ag.tex:472-483`): `dim_vDivisor_ge`, `dim_wDivisor_ge`,
    `dim_qDivisor_sub_ge`, `dim_qDivisor_eq`.
  - `Lemma 5.3` (`power-decoding-ag.tex:490-497`): `systemCols_ge`, `systemRows_le`.
  - `Lemma 5.4` (`power-decoding-ag.tex:528-534`, `Eq. (4)`): `lin_sys_fail_of_lam_gt`,
    `two_le_finrank_ker_of_lam_gt`.
  - `Corollary 5.5` (`power-decoding-ag.tex:543-548`): `tauMaxReal`, `tauMaxBound`,
    `decodingRadius_le_tauMaxBound`, `decodingRadius_eq_tauMaxBound`.
  - `Theorem 5.8` (Section 5.1, `power-decoding-ag.tex:566-571`): `tauMaxReal_asymptotics`,
    `tauMaxBound_asymptotics`, `decodingRadius_asymptotics`.

## Formalization Notes

- `Definition 5.1` (`power-decoding-ag.tex:462-465`) reverses the inequality to `ν > ε + 1`
  (unbounded above); `decodingRadiusSet` uses `ν ≤ ε + 1`.
- `Lemma 5.2` (`power-decoding-ag.tex:472-483`) omits `γ` in `t γ` and states `γ ≥ 2g - 2` where
  `2g - 1 ≤ deg(Q_t)` is needed for non-specialty; `Lemma 5.3` (`power-decoding-ag.tex:490-497`,
  `systemRows_le`) correspondingly requires `2g - 1 ≤ λ_s + (γ + ρ)` (alongside `0 ≤ γ + ρ`, which
  holds automatically for any interpolator via `gamma_add_rho_nonneg_of_isInterpolator`).
- `Lemma 5.4` (`power-decoding-ag.tex:528-534`) prints `-(ℓ / s) γ + ℓ / (ℓ + 1)` instead of
  `-(ℓ / 2) γ - ℓ / (ℓ + 1)`, and `Corollary 5.5` (`power-decoding-ag.tex:543-548`) prints
  `+ ℓ / (s(ℓ + 1))` instead of `- ℓ / (s(ℓ + 1))`.
- `Theorem 5.8` (`power-decoding-ag.tex:566-571`) requires `0 < γ` (and `γ < n` for `s_i ≤ ℓ_i` on
  `decodingRadius`), with the `O(1 / i)` error inside the floor for integer `tauMaxBound`
  (see `README.md#formalization-notes`).
-/

public section

open Filter Asymptotics
open TauCeti.AlgebraicGeometry

namespace Papers.arxiv_2105_00178

namespace PointedGoppaCode

section Helpers

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {n : ℕ}
variable (C : PointedGoppaCode k F n)

private lemma degree_vDivisor_eq (lam : ℤ) (t : ℕ) :
    TauCeti.Divisor.degree (C.vDivisor lam t) = lam + (t : ℤ) * C.gamma := by
  rw [vDivisor_def, TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_zsmul,
    TauCeti.Divisor.degree_ofPoint, C.inftyPlace_degree_eq_one, TauCeti.Divisor.degree_zsmul,
    ← C.gamma_def]
  ring

private lemma degree_wDivisor_eq (lam ρ : ℤ) (j : ℕ) :
    TauCeti.Divisor.degree (C.wDivisor lam ρ j) = lam + (j : ℤ) * (C.gamma + ρ - (n : ℤ)) := by
  rw [wDivisor_def, TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_zsmul,
    TauCeti.Divisor.degree_ofPoint, C.inftyPlace_degree_eq_one, TauCeti.Divisor.degree_zsmul,
    TauCeti.Divisor.degree_sub, TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_zsmul,
    TauCeti.Divisor.degree_ofPoint, C.inftyPlace_degree_eq_one, C.degree_evalDivisor,
    ← C.gamma_def]
  ring

private lemma degree_qDivisor_eq (lam ρ : ℤ) (t : ℕ) :
    TauCeti.Divisor.degree (C.qDivisor lam ρ t) = lam + (t : ℤ) * (C.gamma + ρ) := by
  rw [qDivisor_def, TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_zsmul,
    TauCeti.Divisor.degree_ofPoint, C.inftyPlace_degree_eq_one, TauCeti.Divisor.degree_zsmul,
    TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint,
    C.inftyPlace_degree_eq_one, ← C.gamma_def]
  ring

end Helpers

/-! ### Definition of the decoding radius `τ_max` (`Definition 5.1`) -/

section DecodingRadiusDef

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {n : ℕ}
variable (C : PointedGoppaCode k F n)

/-- Set of integer error counts `τ : ℤ` for which `λ_s = s τ + g` satisfies `ν ≤ ε + 1`, so the
linear system `mat U *ᵥ u = 0` is not guaranteed by dimension count alone to have a solution space
of dimension `≥ 2`. -/
def decodingRadiusSet (s l : ℕ) (ρ : ℤ) : Set ℤ :=
  {tau : ℤ |
    C.systemCols s l ((s : ℤ) * tau + (C.genus : ℤ)) ρ ≤
      C.systemRows s l ((s : ℤ) * tau + (C.genus : ℤ)) ρ + 1}

/-- Definitional membership characterization of `PointedGoppaCode.decodingRadiusSet`. -/
theorem mem_decodingRadiusSet_iff (s l : ℕ) (ρ tau : ℤ) :
    tau ∈ C.decodingRadiusSet s l ρ ↔
      C.systemCols s l ((s : ℤ) * tau + (C.genus : ℤ)) ρ ≤
        C.systemRows s l ((s : ℤ) * tau + (C.genus : ℤ)) ρ + 1 := (Iff.rfl)

/-- For `1 ≤ s` and `1 ≤ l`, `decodingRadiusSet` is nonempty (any sufficiently negative `τ` makes
all divisors `V_r`, `W_j`, `Q_t` have negative degree, hence `ν = 0 ≤ ε + 1`). -/
theorem nonempty_decodingRadiusSet {s l : ℕ} (hs : 1 ≤ s) (hl : 1 ≤ l) (ρ : ℤ) :
    (C.decodingRadiusSet s l ρ).Nonempty := by
  let M : ℤ := max (max C.gamma 0) (max (C.gamma + ρ - (n : ℤ)) (C.gamma + ρ))
  let tau : ℤ := -((C.genus : ℤ) + ((l + s : ℕ) : ℤ) * M + 1)
  refine ⟨tau, ?_⟩
  rw [mem_decodingRadiusSet_iff]
  set lam : ℤ := (s : ℤ) * tau + (C.genus : ℤ)
  have hM_nonneg : 0 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have htau_neg : tau ≤ -1 := by
    have : 0 ≤ (C.genus : ℤ) + ((l + s : ℕ) : ℤ) * M :=
      add_nonneg (Int.natCast_nonneg _) (mul_nonneg (Int.natCast_nonneg _) hM_nonneg)
    dsimp only [tau]
    omega
  have hlam_bound : lam ≤ -(((l + s : ℕ) : ℤ) * M + 1) := by
    have hst : (s : ℤ) * tau ≤ 1 * tau :=
      mul_le_mul_of_nonpos_right (by exact_mod_cast hs) (by omega)
    dsimp only [lam, tau] at hst ⊢
    omega
  have hV_zero : ∀ r : Fin l, (C.vDivisor lam (r.1 + 1)).dim = 0 := by
    intro r
    refine TauCeti.Divisor.dim_eq_zero_of_degree_neg C.isFunctionField ?_
    rw [C.degree_vDivisor_eq]
    have h1 : ((r.1 + 1 : ℕ) : ℤ) * C.gamma ≤ ((l + s : ℕ) : ℤ) * M :=
      calc
        ((r.1 + 1 : ℕ) : ℤ) * C.gamma
          ≤ ((r.1 + 1 : ℕ) : ℤ) * M :=
            mul_le_mul_of_nonneg_left
              (le_trans (le_max_left _ _) (le_max_left _ _)) (Int.natCast_nonneg _)
        _ ≤ ((l + s : ℕ) : ℤ) * M :=
            mul_le_mul_of_nonneg_right
              (by exact_mod_cast (by omega : r.1 + 1 ≤ l + s)) hM_nonneg
    omega
  have hW_zero : ∀ j : Fin s, (C.wDivisor lam ρ j.1).dim = 0 := by
    intro j
    refine TauCeti.Divisor.dim_eq_zero_of_degree_neg C.isFunctionField ?_
    rw [C.degree_wDivisor_eq]
    have h1 : (j.1 : ℤ) * (C.gamma + ρ - (n : ℤ)) ≤ ((l + s : ℕ) : ℤ) * M :=
      calc
        (j.1 : ℤ) * (C.gamma + ρ - (n : ℤ))
          ≤ (j.1 : ℤ) * M :=
            mul_le_mul_of_nonneg_left
              (le_trans (le_max_left _ _) (le_max_right _ _)) (Int.natCast_nonneg _)
        _ ≤ ((l + s : ℕ) : ℤ) * M :=
            mul_le_mul_of_nonneg_right
              (by exact_mod_cast (by omega : j.1 ≤ l + s)) hM_nonneg
    omega
  have hcols0 : C.systemCols s l lam ρ = 0 := by
    simp [systemCols_def, hV_zero, hW_zero]
  omega

/-- For `1 ≤ s` and `1 ≤ l`, `decodingRadiusSet` is bounded above in `ℤ`. -/
theorem bddAbove_decodingRadiusSet {s l : ℕ} (hs : 1 ≤ s) (hl : 1 ≤ l) (ρ : ℤ) :
    BddAbove (C.decodingRadiusSet s l ρ) := by
  let B : ℤ := |C.gamma| + |C.gamma + ρ - (n : ℤ)| + |C.gamma + ρ| + (C.genus : ℤ) + (n : ℤ) + 2
  let M : ℕ := (l + s + 1) * (l + s + 1)
  let Q : ℤ := (M : ℤ) * B
  refine ⟨4 * Q + 4, fun tau htau ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  rw [mem_decodingRadiusSet_iff] at htau
  set lam : ℤ := (s : ℤ) * tau + (C.genus : ℤ)
  have hB_pos : 1 ≤ B := by
    dsimp only [B]
    have := abs_nonneg C.gamma
    have := abs_nonneg (C.gamma + ρ - (n : ℤ))
    have := abs_nonneg (C.gamma + ρ)
    omega
  have hQ_nonneg : 0 ≤ Q := mul_nonneg (Int.natCast_nonneg _) (by omega)
  have hB_le_Q : B ≤ Q := by
    dsimp only [Q]
    exact le_mul_of_one_le_left (by omega)
      (by exact_mod_cast (by dsimp only [M]; nlinarith : 1 ≤ M))
  have htau_ge : 4 * Q + 5 ≤ tau := by omega
  have hlam_ge : 4 * Q + 5 + (C.genus : ℤ) ≤ lam := by
    have hst : 1 * tau ≤ (s : ℤ) * tau :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by omega)
    dsimp only [lam]
    omega
  have hquad : ∀ (m : ℕ) (c : ℤ), m ≤ M → 0 ≤ c → c ≤ B → (m : ℤ) * c ≤ Q :=
    fun m c hm hc0 hcB ↦ mul_le_mul (by exact_mod_cast hm) hcB hc0 (Int.natCast_nonneg _)
  have hg_nonneg : (0 : ℤ) ≤ (C.genus : ℤ) := Int.natCast_nonneg _
  have hg_le_B : (C.genus : ℤ) + 1 ≤ B := by
    dsimp only [B]; have := abs_nonneg C.gamma; have := abs_nonneg (C.gamma + ρ);
    have := abs_nonneg (C.gamma + ρ - n); omega
  have hγ_le_B : |C.gamma| ≤ B := by
    dsimp only [B]; have := abs_nonneg (C.gamma + ρ); have := abs_nonneg (C.gamma + ρ - n); omega
  have hγρ_le_B : |C.gamma + ρ| ≤ B := by
    dsimp only [B]; have := abs_nonneg C.gamma; have := abs_nonneg (C.gamma + ρ - n); omega
  have hn_le_B : (n : ℤ) ≤ B := by
    dsimp only [B]; have := abs_nonneg C.gamma; have := abs_nonneg (C.gamma + ρ);
    have := abs_nonneg (C.gamma + ρ - n); omega
  have hcol0 : lam + C.gamma - (C.genus : ℤ) + 1 ≤ ((C.vDivisor lam 1).dim : ℤ) := by
    have hrr := TauCeti.Divisor.degree_add_one_sub_genus_le_dim C.isFunctionField
      (C.vDivisor lam 1)
    rw [C.degree_vDivisor_eq, ← C.genus_def] at hrr
    push_cast at hrr
    omega
  have hcol_le : ((C.vDivisor lam 1).dim : ℤ) ≤ (C.systemCols s l lam ρ : ℤ) := by
    have hle : (C.vDivisor lam 1).dim ≤ C.systemCols s l lam ρ := by
      rw [systemCols_def]
      exact le_add_of_le_of_nonneg
        (Finset.single_le_sum (f := fun t : Fin l ↦ (C.vDivisor lam (t.1 + 1)).dim)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨0, hl⟩))
        (Nat.zero_le _)
    exact_mod_cast hle
  have hrow_each : ∀ t : Fin l, (C.leftKernelRows s lam ρ t.1 : ℤ) ≤
      lam + ((t.1 + 1 : ℕ) : ℤ) * (C.gamma + ρ) + 1 := by
    intro t
    have h1 : -(((t.1 + 1 : ℕ) : ℤ) * |C.gamma + ρ|) ≤
        ((t.1 + 1 : ℕ) : ℤ) * (C.gamma + ρ) := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_abs_le _) (Int.natCast_nonneg _)
    have h2 := hquad (t.1 + 1) |C.gamma + ρ|
      (by dsimp only [M]; nlinarith [t.2]) (abs_nonneg _) hγρ_le_B
    have hdeg_ge : 2 * (TauCeti.genus k F : ℤ) - 1 ≤
        TauCeti.Divisor.degree (C.qDivisor lam ρ (t.1 + 1)) := by
      rw [C.degree_qDivisor_eq, ← C.genus_def]
      linarith
    have hdim_q :=
      TauCeti.Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
        C.isFunctionField C.isIntegrallyClosedIn hdeg_ge
    rw [C.degree_qDivisor_eq, ← C.genus_def] at hdim_q
    have hkr_le : C.leftKernelRows s lam ρ t.1 ≤ (C.qDivisor lam ρ (t.1 + 1)).dim := by
      rw [leftKernelRows_def]
      split_ifs <;> omega
    have hkr_le' : (C.leftKernelRows s lam ρ t.1 : ℤ) ≤
        ((C.qDivisor lam ρ (t.1 + 1)).dim : ℤ) := by exact_mod_cast hkr_le
    linarith
  by_cases hl1 : l = 1
  · subst hl1
    have htau_int : (C.systemCols s 1 lam ρ : ℤ) ≤ (C.systemRows s 1 lam ρ : ℤ) + 1 := by
      exact_mod_cast htau
    have hq1 := hquad 1 |C.gamma| (by dsimp only [M]; nlinarith) (abs_nonneg _) hγ_le_B
    have hneg_g : -|C.gamma| ≤ C.gamma := neg_abs_le _
    push_cast at hq1
    by_cases hs1 : s = 1
    · subst hs1
      have hrow_1 : (C.systemRows 1 1 lam ρ : ℤ) ≤ (n : ℤ) + (C.genus : ℤ) := by
        rw [systemRows_def, Fin.sum_univ_one, leftKernelRows_def]
        simp only [Fin.val_zero, zero_add, lt_self_iff_false, ↓reduceIte, Nat.cast_one, one_smul]
        have hsub_le : (C.qDivisor lam ρ 1 - C.evalDivisor).dim ≤ (C.qDivisor lam ρ 1).dim :=
          TauCeti.Divisor.dim_mono C.isFunctionField (sub_le_self _ C.evalDivisor_nonneg)
        rw [Nat.cast_sub hsub_le]
        have h1 : -|C.gamma + ρ| ≤ C.gamma + ρ := neg_abs_le _
        have h2 := hquad 1 |C.gamma + ρ| (by dsimp only [M]; nlinarith) (abs_nonneg _) hγρ_le_B
        push_cast at h2
        have hdeg_ge : 2 * (TauCeti.genus k F : ℤ) - 1 ≤
            TauCeti.Divisor.degree (C.qDivisor lam ρ 1) := by
          rw [C.degree_qDivisor_eq, ← C.genus_def]
          push_cast
          linarith
        have hdim_q :=
          TauCeti.Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
            C.isFunctionField C.isIntegrallyClosedIn hdeg_ge
        rw [C.degree_qDivisor_eq, ← C.genus_def] at hdim_q
        push_cast at hdim_q
        have hlo := TauCeti.Divisor.degree_add_one_sub_genus_le_dim C.isFunctionField
          (C.qDivisor lam ρ 1 - C.evalDivisor)
        rw [TauCeti.Divisor.degree_sub, C.degree_qDivisor_eq, C.degree_evalDivisor,
          ← C.genus_def] at hlo
        push_cast at hlo
        linarith
      linarith
    · have hrow_1 : (C.systemRows s 1 lam ρ : ℤ) ≤ lam + (C.gamma + ρ) + 1 := by
        rw [systemRows_def, Fin.sum_univ_one]
        have h0 := hrow_each ⟨0, Nat.zero_lt_one⟩
        simp only [zero_add, Nat.cast_one, one_mul] at h0
        exact h0
      have hγρn_le_B : |C.gamma + ρ - (n : ℤ)| ≤ B := by
        dsimp only [B]; have := abs_nonneg C.gamma; have := abs_nonneg (C.gamma + ρ); omega
      have hw_each : ∀ j : Fin s, lam - Q - (C.genus : ℤ) + 1 ≤
          ((C.wDivisor lam ρ j.1).dim : ℤ) := by
        intro j
        have hwj := TauCeti.Divisor.degree_add_one_sub_genus_le_dim C.isFunctionField
          (C.wDivisor lam ρ j.1)
        rw [C.degree_wDivisor_eq, ← C.genus_def] at hwj
        have h1 : -((j.1 : ℤ) * |C.gamma + ρ - (n : ℤ)|) ≤
            (j.1 : ℤ) * (C.gamma + ρ - (n : ℤ)) := by
          rw [← mul_neg]
          exact mul_le_mul_of_nonneg_left (neg_abs_le _) (Int.natCast_nonneg _)
        have hj_le_M : j.1 ≤ M := by
          dsimp only [M]
          have hj1 : j.1 ≤ 1 + s + 1 := by omega
          exact le_trans hj1 (Nat.le_mul_self _)
        have h2 := hquad j.1 |C.gamma + ρ - (n : ℤ)| hj_le_M (abs_nonneg _) hγρn_le_B
        linarith
      have hsum_w : 2 * (lam - Q - (C.genus : ℤ) + 1) ≤
          ∑ j : Fin s, ((C.wDivisor lam ρ j.1).dim : ℤ) := by
        have hsum_ge : (s : ℤ) * (lam - Q - (C.genus : ℤ) + 1) ≤
            ∑ j : Fin s, ((C.wDivisor lam ρ j.1).dim : ℤ) := by
          calc
            (s : ℤ) * (lam - Q - (C.genus : ℤ) + 1)
              = ∑ _j : Fin s, (lam - Q - (C.genus : ℤ) + 1) := by simp
            _ ≤ ∑ j : Fin s, ((C.wDivisor lam ρ j.1).dim : ℤ) :=
                Finset.sum_le_sum fun j _ ↦ hw_each j
        have hnonneg_w : 0 ≤ lam - Q - (C.genus : ℤ) + 1 := by omega
        exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2 ≤ s)) hnonneg_w)
          hsum_ge
      have hcol_1 : ((C.vDivisor lam 1).dim : ℤ) +
          ∑ j : Fin s, ((C.wDivisor lam ρ j.1).dim : ℤ) ≤ (C.systemCols s 1 lam ρ : ℤ) := by
        rw [systemCols_def, Fin.sum_univ_one, Fin.val_zero, zero_add, Nat.cast_add, Nat.cast_sum]
      have h1 : C.gamma + ρ ≤ |C.gamma + ρ| := le_abs_self _
      have h2 := hquad 1 |C.gamma + ρ| (by dsimp only [M]; nlinarith) (abs_nonneg _) hγρ_le_B
      push_cast at h2
      linarith
  · have hrow_sum : (C.systemRows s l lam ρ : ℤ) ≤
        (l : ℤ) * (lam + (l : ℤ) * |C.gamma + ρ| + 1) := by
      rw [systemRows_def, Nat.cast_sum]
      calc
        ∑ t : Fin l, (C.leftKernelRows s lam ρ t.1 : ℤ)
          ≤ ∑ _t : Fin l, (lam + (l : ℤ) * |C.gamma + ρ| + 1) := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            have h1 := hrow_each t
            have h2 : ((t.1 + 1 : ℕ) : ℤ) * (C.gamma + ρ) ≤ (l : ℤ) * |C.gamma + ρ| :=
              calc
                ((t.1 + 1 : ℕ) : ℤ) * (C.gamma + ρ)
                  ≤ ((t.1 + 1 : ℕ) : ℤ) * |C.gamma + ρ| :=
                    mul_le_mul_of_nonneg_left (le_abs_self _) (Int.natCast_nonneg _)
                _ ≤ (l : ℤ) * |C.gamma + ρ| :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast t.2) (abs_nonneg _)
            linarith
        _ = (l : ℤ) * (lam + (l : ℤ) * |C.gamma + ρ| + 1) := by simp
    have hl2 : (2 : ℤ) ≤ (l : ℤ) := by exact_mod_cast (by omega : 2 ≤ l)
    have hw0_ge : lam - (C.genus : ℤ) + 1 ≤ ((C.wDivisor lam ρ 0).dim : ℤ) := by
      have hw0 := TauCeti.Divisor.degree_add_one_sub_genus_le_dim C.isFunctionField
        (C.wDivisor lam ρ 0)
      rw [C.degree_wDivisor_eq, ← C.genus_def] at hw0
      simp only [Nat.cast_zero, zero_mul, add_zero] at hw0
      omega
    have hcol_all : (l : ℤ) * (lam - (C.genus : ℤ) + 1) -
        (l : ℤ) * ((l : ℤ) * |C.gamma|) + (lam - (C.genus : ℤ) + 1) ≤
          (C.systemCols s l lam ρ : ℤ) := by
      have hle_sum : ∑ r : Fin l, ((C.vDivisor lam (r.1 + 1)).dim : ℤ) +
          ((C.wDivisor lam ρ 0).dim : ℤ) ≤ (C.systemCols s l lam ρ : ℤ) := by
        have hw0_le : (C.wDivisor lam ρ 0).dim ≤ ∑ j : Fin s, (C.wDivisor lam ρ j.1).dim :=
          Finset.single_le_sum (f := fun j : Fin s ↦ (C.wDivisor lam ρ j.1).dim)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨0, hs⟩)
        rw [systemCols_def, Nat.cast_add, Nat.cast_sum]
        exact add_le_add le_rfl (by exact_mod_cast hw0_le)
      have hterm : ∀ r : Fin l, lam - (C.genus : ℤ) + 1 - (l : ℤ) * |C.gamma| ≤
          ((C.vDivisor lam (r.1 + 1)).dim : ℤ) := by
        intro r
        have hrr := TauCeti.Divisor.degree_add_one_sub_genus_le_dim C.isFunctionField
          (C.vDivisor lam (r.1 + 1))
        rw [C.degree_vDivisor_eq, ← C.genus_def] at hrr
        have h1 : -((l : ℤ) * |C.gamma|) ≤ ((r.1 + 1 : ℕ) : ℤ) * C.gamma := by
          calc
            -((l : ℤ) * |C.gamma|) = (l : ℤ) * (-|C.gamma|) := by ring
            _ ≤ ((r.1 + 1 : ℕ) : ℤ) * (-|C.gamma|) :=
              mul_le_mul_of_nonpos_right (by exact_mod_cast r.2) (by linarith [abs_nonneg C.gamma])
            _ ≤ ((r.1 + 1 : ℕ) : ℤ) * C.gamma :=
              mul_le_mul_of_nonneg_left (neg_abs_le _) (Int.natCast_nonneg _)
        linarith
      have hsum_v : (l : ℤ) * (lam - (C.genus : ℤ) + 1) - (l : ℤ) * ((l : ℤ) * |C.gamma|) ≤
          ∑ r : Fin l, ((C.vDivisor lam (r.1 + 1)).dim : ℤ) := by
        calc
          (l : ℤ) * (lam - (C.genus : ℤ) + 1) - (l : ℤ) * ((l : ℤ) * |C.gamma|)
            = ∑ _r : Fin l, (lam - (C.genus : ℤ) + 1 - (l : ℤ) * |C.gamma|) := by simp
          _ ≤ ∑ r : Fin l, ((C.vDivisor lam (r.1 + 1)).dim : ℤ) :=
              Finset.sum_le_sum fun r _ ↦ hterm r
      linarith
    have htau_int : (C.systemCols s l lam ρ : ℤ) ≤ (C.systemRows s l lam ρ : ℤ) + 1 := by
      exact_mod_cast htau
    have hcol_id : (l : ℤ) * (lam - (C.genus : ℤ) + 1) =
        (l : ℤ) * lam - (l : ℤ) * ((C.genus : ℤ) - 1) := by ring
    have hrow_id : (l : ℤ) * (lam + (l : ℤ) * |C.gamma + ρ| + 1) =
        (l : ℤ) * lam + (l : ℤ) * ((l : ℤ) * |C.gamma + ρ| + 1) := by ring
    rw [hcol_id] at hcol_all
    rw [hrow_id] at hrow_sum
    have hdiff : lam ≤
        (l : ℤ) * ((l : ℤ) * |C.gamma + ρ| + 1) +
          (l : ℤ) * ((C.genus : ℤ) - 1) + (l : ℤ) * ((l : ℤ) * |C.gamma|) + (C.genus : ℤ) := by
      linarith
    have hl_le : l ≤ l + s + 1 := by omega
    have hll_le_M : l * l ≤ M := by
      dsimp only [M]
      exact Nat.mul_le_mul hl_le hl_le
    have hl_le_M : l ≤ M := by
      dsimp only [M]
      exact le_trans hl_le (Nat.le_mul_self _)
    have hq3 : (l : ℤ) * ((l : ℤ) * |C.gamma + ρ|) ≤ Q := by
      have : (l : ℤ) * ((l : ℤ) * |C.gamma + ρ|) = ((l * l : ℕ) : ℤ) * |C.gamma + ρ| := by
        push_cast; ring
      rw [this]
      exact hquad (l * l) |C.gamma + ρ| hll_le_M (abs_nonneg _) hγρ_le_B
    have hq4 : (l : ℤ) * ((l : ℤ) * |C.gamma|) ≤ Q := by
      have : (l : ℤ) * ((l : ℤ) * |C.gamma|) = ((l * l : ℕ) : ℤ) * |C.gamma| := by
        push_cast; ring
      rw [this]
      exact hquad (l * l) |C.gamma| hll_le_M (abs_nonneg _) hγ_le_B
    have hq5 : (l : ℤ) * ((C.genus : ℤ) + 1) ≤ Q :=
      hquad l ((C.genus : ℤ) + 1) hl_le_M (by omega) hg_le_B
    have hlin_id : (l : ℤ) * ((l : ℤ) * |C.gamma + ρ| + 1) + (l : ℤ) * ((C.genus : ℤ) - 1) =
        (l : ℤ) * ((l : ℤ) * |C.gamma + ρ|) + (l : ℤ) * ((C.genus : ℤ) + 1) - (l : ℤ) := by
      ring
    rw [hlin_id] at hdiff
    linarith

/-- The decoding radius `τ_max` of power decoding with parameters `(s, l, ρ)`, defined as the
greatest integer `τ` for which `ν ≤ ε + 1` at `λ_s = s τ + g`. -/
noncomputable def decodingRadius (s l : ℕ) (ρ : ℤ) : ℤ :=
  sSup (C.decodingRadiusSet s l ρ)

/-- `decodingRadius` attains the maximum in `decodingRadiusSet`. -/
theorem decodingRadius_mem {s l : ℕ} (hs : 1 ≤ s) (hl : 1 ≤ l) (ρ : ℤ) :
    C.decodingRadius s l ρ ∈ C.decodingRadiusSet s l ρ :=
  Int.csSup_mem (C.nonempty_decodingRadiusSet hs hl ρ) (C.bddAbove_decodingRadiusSet hs hl ρ)

/-- Any `τ ∈ decodingRadiusSet` satisfies `τ ≤ C.decodingRadius s l ρ`. -/
theorem le_decodingRadius_of_mem {s l : ℕ} (hs : 1 ≤ s) (hl : 1 ≤ l) {ρ tau : ℤ}
    (htau : tau ∈ C.decodingRadiusSet s l ρ) :
    tau ≤ C.decodingRadius s l ρ :=
  le_csSup (C.bddAbove_decodingRadiusSet hs hl ρ) htau

/-- Above `decodingRadius`, `ν > ε + 1` and the linearized key-equation system always has at
least two linearly independent solutions. -/
theorem two_le_finrank_of_decodingRadius_lt {s l : ℕ} (hs : 1 ≤ s) (hl : 1 ≤ l) {ρ tau : ℤ}
    (hρ : 0 ≤ ρ) (R : F)
    (hR : R ∈ TauCeti.riemannRochSpace (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace))
    (hlt : C.decodingRadius s l ρ < tau) :
    2 ≤ Module.finrank k
      (C.LinearizedKeyEqSpace s l ((s : ℤ) * tau + (C.genus : ℤ)) ρ R) := by
  have hnotmem : tau ∉ C.decodingRadiusSet s l ρ := fun hmem ↦
    not_lt_of_ge (C.le_decodingRadius_of_mem hs hl hmem) hlt
  rw [mem_decodingRadiusSet_iff, not_le] at hnotmem
  exact C.two_le_finrank_linearizedKeyEqSpace_of_rows_lt s l
    ((s : ℤ) * tau + (C.genus : ℤ)) ρ R hρ hR hnotmem

end DecodingRadiusDef

/-! ### Dimension bounds on `V_t`, `W_j`, `Q_t`, and `mat U` (`Lemma 5.2`, `Lemma 5.3`) -/

section DimensionBounds

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {n : ℕ}
variable (C : PointedGoppaCode k F n)

/-- Riemann–Roch lower bound `ℓ(V_t) ≥ λ_s + t γ - g + 1`. -/
theorem dim_vDivisor_ge (lam : ℤ) (t : ℕ) :
    lam + (t : ℤ) * C.gamma - (C.genus : ℤ) + 1 ≤ ((C.vDivisor lam t).dim : ℤ) := by
  have hrr := TauCeti.Divisor.degree_add_one_sub_genus_le_dim C.isFunctionField (C.vDivisor lam t)
  rw [C.degree_vDivisor_eq, ← C.genus_def] at hrr
  omega

/-- Riemann–Roch lower bound `ℓ(W_j) ≥ λ_s + j(γ + ρ - n) - g + 1`. -/
theorem dim_wDivisor_ge (lam ρ : ℤ) (j : ℕ) :
    lam + (j : ℤ) * (C.gamma + ρ - (n : ℤ)) - (C.genus : ℤ) + 1 ≤
      ((C.wDivisor lam ρ j).dim : ℤ) := by
  have hrr := TauCeti.Divisor.degree_add_one_sub_genus_le_dim C.isFunctionField (C.wDivisor lam ρ j)
  rw [C.degree_wDivisor_eq, ← C.genus_def] at hrr
  omega

/-- Riemann–Roch lower bound `ℓ(Q_t - s D) ≥ λ_s + t(γ + ρ) - s n - g + 1`. -/
theorem dim_qDivisor_sub_ge (s : ℕ) (lam ρ : ℤ) (t : ℕ) :
    lam + (t : ℤ) * (C.gamma + ρ) - (s : ℤ) * (n : ℤ) - (C.genus : ℤ) + 1 ≤
      ((C.qDivisor lam ρ t - (s : ℤ) • C.evalDivisor).dim : ℤ) := by
  have hrr := TauCeti.Divisor.degree_add_one_sub_genus_le_dim C.isFunctionField
    (C.qDivisor lam ρ t - (s : ℤ) • C.evalDivisor)
  rw [TauCeti.Divisor.degree_sub, C.degree_qDivisor_eq, TauCeti.Divisor.degree_zsmul,
    C.degree_evalDivisor, ← C.genus_def] at hrr
  omega

/-- When `2g - 1 ≤ deg(Q_t) = λ_s + t(γ + ρ)`, Riemann–Roch gives exact equality
`ℓ(Q_t) = λ_s + t(γ + ρ) - g + 1`. -/
theorem dim_qDivisor_eq (lam ρ : ℤ) (t : ℕ)
    (hdeg : 2 * (C.genus : ℤ) - 1 ≤ lam + (t : ℤ) * (C.gamma + ρ)) :
    ((C.qDivisor lam ρ t).dim : ℤ) = lam + (t : ℤ) * (C.gamma + ρ) - (C.genus : ℤ) + 1 := by
  have hdeg' : 2 * (TauCeti.genus k F : ℤ) - 1 ≤ TauCeti.Divisor.degree (C.qDivisor lam ρ t) := by
    rw [C.degree_qDivisor_eq, ← C.genus_def]
    exact hdeg
  have hrr :=
    TauCeti.Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
      C.isFunctionField C.isIntegrallyClosedIn hdeg'
  rw [C.degree_qDivisor_eq, ← C.genus_def] at hrr
  omega

private lemma sum_fin_range_one_add (m : ℕ) :
    2 * ∑ i : Fin m, ((i.1 + 1 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    have ih' : 2 * ∑ i : Fin m, ((i.castSucc.1 + 1 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := ih
    rw [ih']
    push_cast
    ring

private lemma sum_fin_range (m : ℕ) :
    2 * ∑ i : Fin m, (i.1 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    have ih' : 2 * ∑ i : Fin m, (i.castSucc.1 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := ih
    rw [ih']
    push_cast
    ring

/-- Column lower bound on the system matrix `U`:
`ν ≥ (ℓ + s)(λ_s - g + 1) + (ℓ(ℓ + 1)/2) γ + (s(s - 1)/2)(γ + ρ - n)`. -/
theorem systemCols_ge (s l : ℕ) (lam ρ : ℤ) :
    ((l : ℤ) + (s : ℤ)) * (lam - (C.genus : ℤ) + 1) +
      (((l : ℤ) * ((l : ℤ) + 1)) / 2) * C.gamma +
      (((s : ℤ) * ((s : ℤ) - 1)) / 2) * (C.gamma + ρ - (n : ℤ)) ≤
      (C.systemCols s l lam ρ : ℤ) := by
  rw [systemCols_def, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  have hV : (l : ℤ) * (lam - (C.genus : ℤ) + 1) +
      (((l : ℤ) * ((l : ℤ) + 1)) / 2) * C.gamma ≤
      ∑ r : Fin l, ((C.vDivisor lam (r.1 + 1)).dim : ℤ) := by
    have hsum : ∑ r : Fin l, (lam + ((r.1 + 1 : ℕ) : ℤ) * C.gamma - (C.genus : ℤ) + 1) =
        (l : ℤ) * (lam - (C.genus : ℤ) + 1) +
          (∑ r : Fin l, ((r.1 + 1 : ℕ) : ℤ)) * C.gamma := by
      simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
      ring
    have hdiv2 : 2 * (((l : ℤ) * ((l : ℤ) + 1)) / 2) = (l : ℤ) * ((l : ℤ) + 1) :=
      Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_succ_self (l : ℤ)))
    have hidx : ∑ r : Fin l, ((r.1 + 1 : ℕ) : ℤ) = ((l : ℤ) * ((l : ℤ) + 1)) / 2 := by
      have := sum_fin_range_one_add l
      omega
    rw [← hidx, ← hsum]
    exact Finset.sum_le_sum fun r _ ↦ C.dim_vDivisor_ge lam (r.1 + 1)
  have hW : (s : ℤ) * (lam - (C.genus : ℤ) + 1) +
      (((s : ℤ) * ((s : ℤ) - 1)) / 2) * (C.gamma + ρ - (n : ℤ)) ≤
      ∑ j : Fin s, ((C.wDivisor lam ρ j.1).dim : ℤ) := by
    have hsum : ∑ j : Fin s, (lam + (j.1 : ℤ) * (C.gamma + ρ - (n : ℤ)) - (C.genus : ℤ) + 1) =
        (s : ℤ) * (lam - (C.genus : ℤ) + 1) +
          (∑ j : Fin s, (j.1 : ℤ)) * (C.gamma + ρ - (n : ℤ)) := by
      simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
      ring
    have hdiv2 : 2 * (((s : ℤ) * ((s : ℤ) - 1)) / 2) = (s : ℤ) * ((s : ℤ) - 1) :=
      Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_pred_self (s : ℤ)))
    have hidx : ∑ j : Fin s, (j.1 : ℤ) = ((s : ℤ) * ((s : ℤ) - 1)) / 2 := by
      have := sum_fin_range s
      omega
    rw [← hidx, ← hsum]
    exact Finset.sum_le_sum fun j _ ↦ C.dim_wDivisor_ge lam ρ j.1
  linarith

/-- Row upper bound on the system matrix `U`: when `1 ≤ s ≤ l`, `0 ≤ γ + ρ`, and
`2g - 1 ≤ λ_s + (γ + ρ)`,
`ε ≤ (s - 1)(λ_s - g + 1) + (s(s - 1)/2)(γ + ρ) + (ℓ - s + 1) s n`. -/
theorem systemRows_le {s l : ℕ} (hs : 1 ≤ s) (hsl : s ≤ l) {lam ρ : ℤ}
    (hγρ : 0 ≤ C.gamma + ρ) (hdeg1 : 2 * (C.genus : ℤ) - 1 ≤ lam + (C.gamma + ρ)) :
    (C.systemRows s l lam ρ : ℤ) ≤
      ((s : ℤ) - 1) * (lam - (C.genus : ℤ) + 1) +
        (((s : ℤ) * ((s : ℤ) - 1)) / 2) * (C.gamma + ρ) +
        ((l : ℤ) - (s : ℤ) + 1) * (s : ℤ) * (n : ℤ) := by
  have hdeg_all : ∀ t : Fin l,
      2 * (C.genus : ℤ) - 1 ≤ lam + ((t.1 + 1 : ℕ) : ℤ) * (C.gamma + ρ) := by
    intro t
    have h1 : 1 * (C.gamma + ρ) ≤ ((t.1 + 1 : ℕ) : ℤ) * (C.gamma + ρ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ t.1 + 1)) hγρ
    linarith
  have hterm : ∀ t : Fin l, (C.leftKernelRows s lam ρ t.1 : ℤ) ≤
      if t.1 + 1 < s then lam + ((t.1 + 1 : ℕ) : ℤ) * (C.gamma + ρ) - (C.genus : ℤ) + 1
      else (s : ℤ) * (n : ℤ) := by
    intro t
    rw [leftKernelRows_def]
    split_ifs with hlt
    · rw [C.dim_qDivisor_eq lam ρ (t.1 + 1) (hdeg_all t)]
    · have hsub_le : (C.qDivisor lam ρ (t.1 + 1) - (s : ℤ) • C.evalDivisor).dim ≤
          (C.qDivisor lam ρ (t.1 + 1)).dim :=
        TauCeti.Divisor.dim_mono C.isFunctionField (sub_le_self _ (WeilDivisor.le_iff.mpr fun P ↦ by
          rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_zsmul]
          exact mul_nonneg (Int.natCast_nonneg s)
            (WeilDivisor.coeff_le_coeff C.evalDivisor_nonneg P)))
      have hcast : (((C.qDivisor lam ρ (t.1 + 1)).dim -
          (C.qDivisor lam ρ (t.1 + 1) - (s : ℤ) • C.evalDivisor).dim : ℕ) : ℤ) =
          ((C.qDivisor lam ρ (t.1 + 1)).dim : ℤ) -
            ((C.qDivisor lam ρ (t.1 + 1) - (s : ℤ) • C.evalDivisor).dim : ℤ) :=
        Nat.cast_sub hsub_le
      rw [hcast, C.dim_qDivisor_eq lam ρ (t.1 + 1) (hdeg_all t)]
      have hlo := C.dim_qDivisor_sub_ge s lam ρ (t.1 + 1)
      omega
  rw [systemRows_def, Nat.cast_sum]
  calc
    ∑ t : Fin l, (C.leftKernelRows s lam ρ t.1 : ℤ)
      ≤ ∑ t : Fin l,
          (if t.1 + 1 < s then lam + ((t.1 + 1 : ℕ) : ℤ) * (C.gamma + ρ) - (C.genus : ℤ) + 1
           else (s : ℤ) * (n : ℤ)) := Finset.sum_le_sum fun t _ ↦ hterm t
    _ = ((s : ℤ) - 1) * (lam - (C.genus : ℤ) + 1) +
          (((s : ℤ) * ((s : ℤ) - 1)) / 2) * (C.gamma + ρ) +
          ((l : ℤ) - (s : ℤ) + 1) * (s : ℤ) * (n : ℤ) := by
        let e : Fin (s - 1) ⊕ Fin (l - (s - 1)) ≃ Fin l :=
          (finSumFinEquiv).trans (finCongr (by omega))
        rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
        have hleft : ∑ a : Fin (s - 1),
            (if (e (Sum.inl a)).1 + 1 < s then
              lam + (((e (Sum.inl a)).1 + 1 : ℕ) : ℤ) * (C.gamma + ρ) - (C.genus : ℤ) + 1
             else (s : ℤ) * (n : ℤ)) =
            ((s : ℤ) - 1) * (lam - (C.genus : ℤ) + 1) +
              (((s : ℤ) * ((s : ℤ) - 1)) / 2) * (C.gamma + ρ) := by
          have hsimp : ∀ a : Fin (s - 1),
              (if (e (Sum.inl a)).1 + 1 < s then
                lam + (((e (Sum.inl a)).1 + 1 : ℕ) : ℤ) * (C.gamma + ρ) - (C.genus : ℤ) + 1
               else (s : ℤ) * (n : ℤ)) =
              lam + ((a.1 + 1 : ℕ) : ℤ) * (C.gamma + ρ) - (C.genus : ℤ) + 1 := by
            intro a
            have ha_eq : (e (Sum.inl a)).1 = a.1 := by simp [e]
            rw [ha_eq]
            split_ifs
            · rfl
            · omega
          simp_rw [hsimp]
          have hsum : ∑ a : Fin (s - 1),
              (lam + ((a.1 + 1 : ℕ) : ℤ) * (C.gamma + ρ) - (C.genus : ℤ) + 1) =
              ((s - 1 : ℕ) : ℤ) * (lam - (C.genus : ℤ) + 1) +
                (∑ a : Fin (s - 1), ((a.1 + 1 : ℕ) : ℤ)) * (C.gamma + ρ) := by
            simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
            ring
          have hs1 : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := Nat.cast_sub hs
          have hdiv2 : 2 * (((s : ℤ) * ((s : ℤ) - 1)) / 2) = (s : ℤ) * ((s : ℤ) - 1) :=
            Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_pred_self (s : ℤ)))
          have hidx : ∑ a : Fin (s - 1), ((a.1 + 1 : ℕ) : ℤ) =
              ((s : ℤ) * ((s : ℤ) - 1)) / 2 := by
            have h1 := sum_fin_range_one_add (s - 1)
            rw [hs1] at h1
            have halg : ((s : ℤ) - 1) * (((s : ℤ) - 1) + 1) = (s : ℤ) * ((s : ℤ) - 1) := by ring
            rw [halg] at h1
            omega
          rw [hsum, hidx, hs1]
        have hright : ∑ b : Fin (l - (s - 1)),
            (if (e (Sum.inr b)).1 + 1 < s then
              lam + (((e (Sum.inr b)).1 + 1 : ℕ) : ℤ) * (C.gamma + ρ) - (C.genus : ℤ) + 1
             else (s : ℤ) * (n : ℤ)) =
            ((l : ℤ) - (s : ℤ) + 1) * (s : ℤ) * (n : ℤ) := by
          have hsimp : ∀ b : Fin (l - (s - 1)),
              (if (e (Sum.inr b)).1 + 1 < s then
                lam + (((e (Sum.inr b)).1 + 1 : ℕ) : ℤ) * (C.gamma + ρ) - (C.genus : ℤ) + 1
               else (s : ℤ) * (n : ℤ)) =
              (s : ℤ) * (n : ℤ) := by
            intro b
            have hb_eq : (e (Sum.inr b)).1 = s - 1 + b.1 := by simp [e]
            rw [hb_eq]
            split_ifs
            · omega
            · rfl
          simp_rw [hsimp]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hcast : ((l - (s - 1) : ℕ) : ℤ) = (l : ℤ) - (s : ℤ) + 1 := by
            have h1 : s - 1 ≤ l := by omega
            have h2 : 1 ≤ s := hs
            omega
          rw [hcast]
          ring
        rw [hleft, hright]

private lemma systemCols_sub_systemRows_ge {s l : ℕ} (hs : 1 ≤ s) (hsl : s ≤ l) {lam ρ : ℤ}
    (hρ : 0 ≤ ρ) :
    2 * ((l : ℤ) + 1) * lam - (s : ℤ) * (2 * (l : ℤ) - (s : ℤ) + 1) * (n : ℤ) +
        (l : ℤ) * ((l : ℤ) + 1) * C.gamma - 2 * ((l : ℤ) + 1) * (C.genus : ℤ) +
        2 * (l : ℤ) + 2 ≤
      2 * ((C.systemCols s l lam ρ : ℤ) - (C.systemRows s l lam ρ : ℤ)) := by
  have hQ_sub_V : ∀ t : ℕ, ((C.qDivisor lam ρ t).dim : ℤ) - ((C.vDivisor lam t).dim : ℤ) ≤
      (t : ℤ) * ρ := by
    intro t
    have hle : C.vDivisor lam t ≤ C.qDivisor lam ρ t := by
      rw [C.vDivisor_def, C.qDivisor_def]
      refine add_le_add_right (WeilDivisor.le_iff.mpr fun P ↦ ?_) _
      rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_add,
        WeilDivisor.coeff_zsmul]
      have h0 : 0 ≤ ρ * (WeilDivisor.ofPoint C.inftyPlace).coeff P :=
        mul_nonneg hρ (WeilDivisor.coeff_le_coeff (WeilDivisor.ofPoint_nonneg C.inftyPlace) P)
      nlinarith [Int.natCast_nonneg t]
    have hdim := TauCeti.Divisor.dim_le_dim_add_degree_sub C.isFunctionField hle
    rw [C.degree_qDivisor_eq, C.degree_vDivisor_eq] at hdim
    linarith
  have hQ_sub_Qsub : ∀ t : ℕ,
      (((C.qDivisor lam ρ t).dim -
        (C.qDivisor lam ρ t - (s : ℤ) • C.evalDivisor).dim : ℕ) : ℤ) ≤
        (s : ℤ) * (n : ℤ) := by
    intro t
    have hle : C.qDivisor lam ρ t - (s : ℤ) • C.evalDivisor ≤ C.qDivisor lam ρ t :=
      sub_le_self _ (WeilDivisor.le_iff.mpr fun P ↦ by
        rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_zsmul]
        exact mul_nonneg (Int.natCast_nonneg s) (WeilDivisor.coeff_le_coeff C.evalDivisor_nonneg P))
    have hsub_le := TauCeti.Divisor.dim_mono C.isFunctionField hle
    have hdim := TauCeti.Divisor.dim_le_dim_add_degree_sub C.isFunctionField hle
    rw [Nat.cast_sub hsub_le]
    rw [TauCeti.Divisor.degree_sub, TauCeti.Divisor.degree_zsmul, C.degree_evalDivisor] at hdim
    omega
  have hterm_diff : ∀ t : Fin l,
      (if t.1 + 1 < s then -(((t.1 + 1 : ℕ) : ℤ) * ρ)
       else lam + ((t.1 + 1 : ℕ) : ℤ) * C.gamma - (C.genus : ℤ) + 1 - (s : ℤ) * (n : ℤ)) ≤
      ((C.vDivisor lam (t.1 + 1)).dim : ℤ) - (C.leftKernelRows s lam ρ t.1 : ℤ) := by
    intro t
    rw [leftKernelRows_def]
    split_ifs with hlt
    · have := hQ_sub_V (t.1 + 1)
      linarith
    · have h1 := C.dim_vDivisor_ge lam (t.1 + 1)
      have h2 := hQ_sub_Qsub (t.1 + 1)
      linarith
  have hVW_diff :
      ∑ t : Fin l,
        (if t.1 + 1 < s then -(((t.1 + 1 : ℕ) : ℤ) * ρ)
         else lam + ((t.1 + 1 : ℕ) : ℤ) * C.gamma - (C.genus : ℤ) + 1 - (s : ℤ) * (n : ℤ)) +
      ∑ j : Fin s, (lam + (j.1 : ℤ) * (C.gamma + ρ - (n : ℤ)) - (C.genus : ℤ) + 1) ≤
      (C.systemCols s l lam ρ : ℤ) - (C.systemRows s l lam ρ : ℤ) := by
    rw [systemCols_def, systemRows_def, Nat.cast_add, Nat.cast_sum, Nat.cast_sum, Nat.cast_sum]
    have h1 : ∑ t : Fin l,
        (if t.1 + 1 < s then -(((t.1 + 1 : ℕ) : ℤ) * ρ)
         else lam + ((t.1 + 1 : ℕ) : ℤ) * C.gamma - (C.genus : ℤ) + 1 - (s : ℤ) * (n : ℤ)) ≤
        ∑ t : Fin l, (((C.vDivisor lam (t.1 + 1)).dim : ℤ) - (C.leftKernelRows s lam ρ t.1 : ℤ)) :=
      Finset.sum_le_sum fun t _ ↦ hterm_diff t
    rw [Finset.sum_sub_distrib] at h1
    have h2 : ∑ j : Fin s, (lam + (j.1 : ℤ) * (C.gamma + ρ - (n : ℤ)) - (C.genus : ℤ) + 1) ≤
        ∑ j : Fin s, ((C.wDivisor lam ρ j.1).dim : ℤ) :=
      Finset.sum_le_sum fun j _ ↦ C.dim_wDivisor_ge lam ρ j.1
    linarith
  let e : Fin (s - 1) ⊕ Fin (l - (s - 1)) ≃ Fin l :=
    (finSumFinEquiv).trans (finCongr (by omega))
  have hsum_split :
      ∑ t : Fin l,
        (if t.1 + 1 < s then -(((t.1 + 1 : ℕ) : ℤ) * ρ)
         else lam + ((t.1 + 1 : ℕ) : ℤ) * C.gamma - (C.genus : ℤ) + 1 - (s : ℤ) * (n : ℤ)) =
      -(∑ a : Fin (s - 1), ((a.1 + 1 : ℕ) : ℤ)) * ρ +
      ((l : ℤ) - (s : ℤ) + 1) * (lam - (C.genus : ℤ) + 1 - (s : ℤ) * (n : ℤ)) +
      (∑ b : Fin (l - (s - 1)), (((s - 1 + b.1 + 1 : ℕ) : ℤ))) * C.gamma := by
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    have hL : ∑ a : Fin (s - 1),
        (if (e (Sum.inl a)).1 + 1 < s then -((((e (Sum.inl a)).1 + 1 : ℕ) : ℤ) * ρ)
         else lam + (((e (Sum.inl a)).1 + 1 : ℕ) : ℤ) * C.gamma - (C.genus : ℤ) + 1 -
           (s : ℤ) * (n : ℤ)) =
        -(∑ a : Fin (s - 1), ((a.1 + 1 : ℕ) : ℤ)) * ρ := by
      have hs1 : ∀ a : Fin (s - 1),
          (if (e (Sum.inl a)).1 + 1 < s then -((((e (Sum.inl a)).1 + 1 : ℕ) : ℤ) * ρ)
           else lam + (((e (Sum.inl a)).1 + 1 : ℕ) : ℤ) * C.gamma - (C.genus : ℤ) + 1 -
             (s : ℤ) * (n : ℤ)) = -(((a.1 + 1 : ℕ) : ℤ) * ρ) := fun a ↦ by
        have ha : (e (Sum.inl a)).1 = a.1 := by simp [e]
        rw [ha]
        split_ifs
        · rfl
        · omega
      simp_rw [hs1, Finset.sum_neg_distrib, ← Finset.sum_mul, neg_mul]
    have hR : ∑ b : Fin (l - (s - 1)),
        (if (e (Sum.inr b)).1 + 1 < s then -((((e (Sum.inr b)).1 + 1 : ℕ) : ℤ) * ρ)
         else lam + (((e (Sum.inr b)).1 + 1 : ℕ) : ℤ) * C.gamma - (C.genus : ℤ) + 1 -
           (s : ℤ) * (n : ℤ)) =
        ((l : ℤ) - (s : ℤ) + 1) * (lam - (C.genus : ℤ) + 1 - (s : ℤ) * (n : ℤ)) +
        (∑ b : Fin (l - (s - 1)), (((s - 1 + b.1 + 1 : ℕ) : ℤ))) * C.gamma := by
      have hs2 : ∀ b : Fin (l - (s - 1)),
          (if (e (Sum.inr b)).1 + 1 < s then -((((e (Sum.inr b)).1 + 1 : ℕ) : ℤ) * ρ)
           else lam + (((e (Sum.inr b)).1 + 1 : ℕ) : ℤ) * C.gamma - (C.genus : ℤ) + 1 -
             (s : ℤ) * (n : ℤ)) =
          (lam - (C.genus : ℤ) + 1 - (s : ℤ) * (n : ℤ)) +
            (((s - 1 + b.1 + 1 : ℕ) : ℤ)) * C.gamma := fun b ↦ by
        have hb : (e (Sum.inr b)).1 = s - 1 + b.1 := by simp [e]
        rw [hb]
        split_ifs
        · omega
        · ring
      simp_rw [hs2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_mul]
      have hcast : ((l - (s - 1) : ℕ) : ℤ) = (l : ℤ) - (s : ℤ) + 1 := by omega
      rw [hcast]
    rw [hL, hR, add_assoc]
  have hW_sum :
      ∑ j : Fin s, (lam + (j.1 : ℤ) * (C.gamma + ρ - (n : ℤ)) - (C.genus : ℤ) + 1) =
      (s : ℤ) * (lam - (C.genus : ℤ) + 1) +
        (∑ j : Fin s, (j.1 : ℤ)) * (C.gamma + ρ - (n : ℤ)) := by
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
    ring
  have hsum_a : 2 * ∑ a : Fin (s - 1), ((a.1 + 1 : ℕ) : ℤ) = (s : ℤ) * ((s : ℤ) - 1) := by
    have h1 := sum_fin_range_one_add (s - 1)
    have hs1 : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := Nat.cast_sub hs
    rw [hs1] at h1
    linarith
  have hsum_j : 2 * ∑ j : Fin s, (j.1 : ℤ) = (s : ℤ) * ((s : ℤ) - 1) := sum_fin_range s
  have hsum_b : 2 * ∑ b : Fin (l - (s - 1)), (((s - 1 + b.1 + 1 : ℕ) : ℤ)) =
      (l : ℤ) * ((l : ℤ) + 1) - (s : ℤ) * ((s : ℤ) - 1) := by
    have hsplit : ∑ t : Fin l, ((t.1 + 1 : ℕ) : ℤ) =
        ∑ a : Fin (s - 1), ((a.1 + 1 : ℕ) : ℤ) +
        ∑ b : Fin (l - (s - 1)), (((s - 1 + b.1 + 1 : ℕ) : ℤ)) := by
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      simp [e]
    have htot := sum_fin_range_one_add l
    linarith
  have h2VW : 2 * (-(∑ a : Fin (s - 1), ((a.1 + 1 : ℕ) : ℤ)) * ρ +
      ((l : ℤ) - (s : ℤ) + 1) * (lam - (C.genus : ℤ) + 1 - (s : ℤ) * (n : ℤ)) +
      (∑ b : Fin (l - (s - 1)), (((s - 1 + b.1 + 1 : ℕ) : ℤ))) * C.gamma +
      ((s : ℤ) * (lam - (C.genus : ℤ) + 1) +
        (∑ j : Fin s, (j.1 : ℤ)) * (C.gamma + ρ - (n : ℤ)))) =
      2 * ((l : ℤ) + 1) * lam - (s : ℤ) * (2 * (l : ℤ) - (s : ℤ) + 1) * (n : ℤ) +
        (l : ℤ) * ((l : ℤ) + 1) * C.gamma - 2 * ((l : ℤ) + 1) * (C.genus : ℤ) +
        2 * (l : ℤ) + 2 := by
    linear_combination -ρ * hsum_a + C.gamma * hsum_b + (C.gamma + ρ - (n : ℤ)) * hsum_j
  rw [hsum_split, hW_sum] at hVW_diff
  linarith

/-! ### Failure threshold (`Lemma 5.4`) and explicit decoding radius bound -/

/-- When `1 ≤ s ≤ l`, `0 ≤ ρ`, and
`λ_s > s (2ℓ - s + 1)/(2(ℓ + 1)) n - (ℓ/2) γ - ℓ/(ℓ + 1) + g`, we have `ν > ε + 1`
(`systemRows + 1 < systemCols`). -/
theorem lin_sys_fail_of_lam_gt {s l : ℕ} (hs : 1 ≤ s) (hsl : s ≤ l) {lam ρ : ℤ}
    (hρ : 0 ≤ ρ)
    (hlam : (s : ℝ) * (2 * (l : ℝ) - (s : ℝ) + 1) / (2 * ((l : ℝ) + 1)) * (n : ℝ) -
      ((l : ℝ) / 2) * (C.gamma : ℝ) - (l : ℝ) / ((l : ℝ) + 1) + (C.genus : ℝ) < (lam : ℝ)) :
    C.systemRows s l lam ρ + 1 < C.systemCols s l lam ρ := by
  have hl_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hmul : (s : ℝ) * (2 * (l : ℝ) - (s : ℝ) + 1) * (n : ℝ) -
      (l : ℝ) * ((l : ℝ) + 1) * (C.gamma : ℝ) - 2 * (l : ℝ) +
      2 * ((l : ℝ) + 1) * (C.genus : ℝ) < 2 * ((l : ℝ) + 1) * (lam : ℝ) := by
    have h1 := mul_lt_mul_of_pos_left hlam (show (0 : ℝ) < 2 * ((l : ℝ) + 1) by positivity)
    have hl_ne : (l : ℝ) + 1 ≠ 0 := ne_of_gt hl_pos
    field_simp [hl_ne] at h1
    linarith
  have hmul_int : (s : ℤ) * (2 * (l : ℤ) - (s : ℤ) + 1) * (n : ℤ) -
      (l : ℤ) * ((l : ℤ) + 1) * C.gamma - 2 * (l : ℤ) +
      2 * ((l : ℤ) + 1) * (C.genus : ℤ) < 2 * ((l : ℤ) + 1) * lam := by
    exact_mod_cast hmul
  have hdiff := C.systemCols_sub_systemRows_ge hs hsl hρ (lam := lam)
  omega

/-- Above the failure threshold (`1 ≤ s ≤ l`, `0 ≤ ρ`), the right kernel of the system matrix `U`
has dimension at least `2` (so decoding fails). -/
theorem two_le_finrank_ker_of_lam_gt {s l : ℕ} (hs : 1 ≤ s) (hsl : s ≤ l) {lam ρ : ℤ}
    (hρ : 0 ≤ ρ) (R : F)
    (hR : R ∈ TauCeti.riemannRochSpace (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace))
    (hlam : (s : ℝ) * (2 * (l : ℝ) - (s : ℝ) + 1) / (2 * ((l : ℝ) + 1)) * (n : ℝ) -
      ((l : ℝ) / 2) * (C.gamma : ℝ) - (l : ℝ) / ((l : ℝ) + 1) + (C.genus : ℝ) < (lam : ℝ)) :
    2 ≤ Module.finrank k (LinearMap.ker (C.systemMatrix s l lam ρ R hρ hR).mulVecLin) := by
  rw [← C.finrank_linearizedKeyEqSpace_eq_finrank_ker s l lam ρ R hρ hR]
  exact C.two_le_finrank_linearizedKeyEqSpace_of_rows_lt s l lam ρ R hρ hR
    (C.lin_sys_fail_of_lam_gt hs hsl hρ hlam)

/-- Unfloored real expression `(2ℓ - s + 1)/(2(ℓ + 1)) n - (ℓ / (2s)) γ - ℓ / (s(ℓ + 1))` for the
closed-form decoding radius bound. -/
noncomputable def tauMaxReal (s l : ℕ) : ℝ :=
  ((2 * (l : ℝ) - (s : ℝ) + 1) / (2 * ((l : ℝ) + 1))) * (n : ℝ) -
    ((l : ℝ) / (2 * (s : ℝ))) * (C.gamma : ℝ) -
    (l : ℝ) / ((s : ℝ) * ((l : ℝ) + 1))

/-- Definitional formula for `PointedGoppaCode.tauMaxReal`. -/
theorem tauMaxReal_def (s l : ℕ) :
    C.tauMaxReal s l =
      ((2 * (l : ℝ) - (s : ℝ) + 1) / (2 * ((l : ℝ) + 1))) * (n : ℝ) -
        ((l : ℝ) / (2 * (s : ℝ))) * (C.gamma : ℝ) -
        (l : ℝ) / ((s : ℝ) * ((l : ℝ) + 1)) := (rfl)

/-- Closed-form upper bound `⌊(2ℓ - s + 1)/(2(ℓ + 1)) n - (ℓ / (2s)) γ - ℓ / (s(ℓ + 1))⌋` on the
decoding radius `τ_max`. -/
noncomputable def tauMaxBound (s l : ℕ) : ℤ :=
  ⌊C.tauMaxReal s l⌋

/-- Definitional formula for `PointedGoppaCode.tauMaxBound`. -/
theorem tauMaxBound_def (s l : ℕ) :
    C.tauMaxBound s l = ⌊C.tauMaxReal s l⌋ := (rfl)

/-- Whenever `1 ≤ s ≤ l` and `0 ≤ ρ`, every `τ ∈ C.decodingRadiusSet s l ρ` satisfies
`τ ≤ C.tauMaxBound s l`, hence `C.decodingRadius s l ρ ≤ C.tauMaxBound s l`. -/
theorem decodingRadius_le_tauMaxBound {s l : ℕ} (hs : 1 ≤ s) (hsl : s ≤ l) {ρ : ℤ}
    (hρ : 0 ≤ ρ) :
    C.decodingRadius s l ρ ≤ C.tauMaxBound s l := by
  by_contra hgt
  push Not at hgt
  set tau := C.decodingRadius s l ρ
  have htau_real : C.tauMaxReal s l < (tau : ℝ) := Int.floor_lt.mp hgt
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hl_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
  have hl_ne : (l : ℝ) + 1 ≠ 0 := ne_of_gt hl_pos
  have hlam_real : (s : ℝ) * (2 * (l : ℝ) - (s : ℝ) + 1) / (2 * ((l : ℝ) + 1)) * (n : ℝ) -
      ((l : ℝ) / 2) * (C.gamma : ℝ) - (l : ℝ) / ((l : ℝ) + 1) + (C.genus : ℝ) <
      (((s : ℤ) * tau + (C.genus : ℤ) : ℤ) : ℝ) := by
    have h1 := mul_lt_mul_of_pos_left htau_real hs_pos
    dsimp only [tauMaxReal] at h1
    push_cast
    field_simp [hs_ne, hl_ne] at h1 ⊢
    linarith
  have hfail := C.lin_sys_fail_of_lam_gt hs hsl hρ hlam_real
  have hmem := C.decodingRadius_mem hs (by omega : 1 ≤ l) ρ
  rw [mem_decodingRadiusSet_iff] at hmem
  dsimp only [tau] at hfail hmem
  omega

/-- Exact equality `C.decodingRadius s l ρ = C.tauMaxBound s l` in the non-special regime where
`1 ≤ s ≤ l`, `0 ≤ ρ`, `0 ≤ γ`, `n ≤ γ + ρ`, and `2g - 1 ≤ s * tauMaxBound + g` (so every divisor
`V_r`, `W_j`, `Q_t`, and `Q_t - s D` at `τ_0 = tauMaxBound` has degree `≥ 2g - 1`). -/
theorem decodingRadius_eq_tauMaxBound {s l : ℕ} (hs : 1 ≤ s) (hsl : s ≤ l) {ρ : ℤ}
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ C.gamma) (hn : (n : ℤ) ≤ C.gamma + ρ)
    (hdeg : 2 * (C.genus : ℤ) - 1 ≤ (s : ℤ) * C.tauMaxBound s l + (C.genus : ℤ)) :
    C.decodingRadius s l ρ = C.tauMaxBound s l := by
  refine le_antisymm (C.decodingRadius_le_tauMaxBound hs hsl hρ)
    (C.le_decodingRadius_of_mem hs (by omega) ?_)
  rw [mem_decodingRadiusSet_iff]
  set tau : ℤ := C.tauMaxBound s l
  set lam : ℤ := (s : ℤ) * tau + (C.genus : ℤ)
  have hV_eq : ∀ r : Fin l, ((C.vDivisor lam (r.1 + 1)).dim : ℤ) =
      lam + ((r.1 + 1 : ℕ) : ℤ) * C.gamma - (C.genus : ℤ) + 1 := fun r ↦ by
    have hdegV : 2 * (TauCeti.genus k F : ℤ) - 1 ≤
        TauCeti.Divisor.degree (C.vDivisor lam (r.1 + 1)) := by
      rw [C.degree_vDivisor_eq, ← C.genus_def]
      have h0 : 0 ≤ ((r.1 + 1 : ℕ) : ℤ) * C.gamma := mul_nonneg (Int.natCast_nonneg _) hγ
      linarith
    have hrr := TauCeti.Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
      C.isFunctionField C.isIntegrallyClosedIn hdegV
    rw [C.degree_vDivisor_eq, ← C.genus_def] at hrr
    omega
  have hW_eq : ∀ j : Fin s, ((C.wDivisor lam ρ j.1).dim : ℤ) =
      lam + (j.1 : ℤ) * (C.gamma + ρ - (n : ℤ)) - (C.genus : ℤ) + 1 := fun j ↦ by
    have hdegW : 2 * (TauCeti.genus k F : ℤ) - 1 ≤
        TauCeti.Divisor.degree (C.wDivisor lam ρ j.1) := by
      rw [C.degree_wDivisor_eq, ← C.genus_def]
      have h0 : 0 ≤ (j.1 : ℤ) * (C.gamma + ρ - (n : ℤ)) :=
        mul_nonneg (Int.natCast_nonneg _) (by omega)
      linarith
    have hrr := TauCeti.Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
      C.isFunctionField C.isIntegrallyClosedIn hdegW
    rw [C.degree_wDivisor_eq, ← C.genus_def] at hrr
    omega
  have hQ_eq : ∀ t : Fin l, ((C.qDivisor lam ρ (t.1 + 1)).dim : ℤ) =
      lam + ((t.1 + 1 : ℕ) : ℤ) * (C.gamma + ρ) - (C.genus : ℤ) + 1 := fun t ↦ by
    refine C.dim_qDivisor_eq lam ρ (t.1 + 1) ?_
    have h0 : 0 ≤ ((t.1 + 1 : ℕ) : ℤ) * (C.gamma + ρ) :=
      mul_nonneg (Int.natCast_nonneg _) (by omega)
    linarith
  have hQsub_eq : ∀ t : Fin l, s ≤ t.1 + 1 →
      ((C.qDivisor lam ρ (t.1 + 1) - (s : ℤ) • C.evalDivisor).dim : ℤ) =
        lam + ((t.1 + 1 : ℕ) : ℤ) * (C.gamma + ρ) - (s : ℤ) * (n : ℤ) - (C.genus : ℤ) + 1 :=
    fun t ht ↦ by
      have hdegQs : 2 * (TauCeti.genus k F : ℤ) - 1 ≤
          TauCeti.Divisor.degree (C.qDivisor lam ρ (t.1 + 1) - (s : ℤ) • C.evalDivisor) := by
        rw [TauCeti.Divisor.degree_sub, C.degree_qDivisor_eq, TauCeti.Divisor.degree_zsmul,
          C.degree_evalDivisor, ← C.genus_def]
        have h1 : (s : ℤ) * (n : ℤ) ≤ ((t.1 + 1 : ℕ) : ℤ) * (C.gamma + ρ) := by
          have hs_le_t : (s : ℤ) ≤ ((t.1 + 1 : ℕ) : ℤ) := by exact_mod_cast ht
          nlinarith [Int.natCast_nonneg n, Int.natCast_nonneg s]
        linarith
      have hrr := TauCeti.Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
        C.isFunctionField C.isIntegrallyClosedIn hdegQs
      rw [TauCeti.Divisor.degree_sub, C.degree_qDivisor_eq, TauCeti.Divisor.degree_zsmul,
        C.degree_evalDivisor, ← C.genus_def] at hrr
      omega
  have hcols_eq : 2 * (C.systemCols s l lam ρ : ℤ) =
      2 * (((l : ℤ) + (s : ℤ)) * (lam - (C.genus : ℤ) + 1)) +
        (l : ℤ) * ((l : ℤ) + 1) * C.gamma +
        (s : ℤ) * ((s : ℤ) - 1) * (C.gamma + ρ - (n : ℤ)) := by
    rw [systemCols_def, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
    simp_rw [hV_eq, hW_eq]
    have hVsum : ∑ r : Fin l, (lam + ((r.1 + 1 : ℕ) : ℤ) * C.gamma - (C.genus : ℤ) + 1) =
        (l : ℤ) * (lam - (C.genus : ℤ) + 1) +
          (∑ r : Fin l, ((r.1 + 1 : ℕ) : ℤ)) * C.gamma := by
      simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
      ring
    have hWsum : ∑ j : Fin s, (lam + (j.1 : ℤ) * (C.gamma + ρ - (n : ℤ)) - (C.genus : ℤ) + 1) =
        (s : ℤ) * (lam - (C.genus : ℤ) + 1) +
          (∑ j : Fin s, (j.1 : ℤ)) * (C.gamma + ρ - (n : ℤ)) := by
      simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
      ring
    rw [hVsum, hWsum]
    linear_combination C.gamma * sum_fin_range_one_add l +
      (C.gamma + ρ - (n : ℤ)) * sum_fin_range s
  have hrows_eq : 2 * (C.systemRows s l lam ρ : ℤ) =
      2 * (((s : ℤ) - 1) * (lam - (C.genus : ℤ) + 1)) +
        (s : ℤ) * ((s : ℤ) - 1) * (C.gamma + ρ) +
        2 * (((l : ℤ) - (s : ℤ) + 1) * (s : ℤ) * (n : ℤ)) := by
    have hterm : ∀ t : Fin l, (C.leftKernelRows s lam ρ t.1 : ℤ) =
        if t.1 + 1 < s then lam + ((t.1 + 1 : ℕ) : ℤ) * (C.gamma + ρ) - (C.genus : ℤ) + 1
        else (s : ℤ) * (n : ℤ) := fun t ↦ by
      rw [leftKernelRows_def]
      split_ifs with hlt
      · exact hQ_eq t
      · have hsub_le : (C.qDivisor lam ρ (t.1 + 1) - (s : ℤ) • C.evalDivisor).dim ≤
            (C.qDivisor lam ρ (t.1 + 1)).dim :=
          TauCeti.Divisor.dim_mono C.isFunctionField
            (sub_le_self _ (WeilDivisor.le_iff.mpr fun P ↦ by
              rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_zsmul]
              exact mul_nonneg (Int.natCast_nonneg s)
                (WeilDivisor.coeff_le_coeff C.evalDivisor_nonneg P)))
        rw [Nat.cast_sub hsub_le, hQ_eq t, hQsub_eq t (by omega)]
        ring
    rw [systemRows_def, Nat.cast_sum]
    simp_rw [hterm]
    let e : Fin (s - 1) ⊕ Fin (l - (s - 1)) ≃ Fin l :=
      (finSumFinEquiv).trans (finCongr (by omega))
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    have hL : ∑ a : Fin (s - 1),
        (if (e (Sum.inl a)).1 + 1 < s then
          lam + (((e (Sum.inl a)).1 + 1 : ℕ) : ℤ) * (C.gamma + ρ) - (C.genus : ℤ) + 1
         else (s : ℤ) * (n : ℤ)) =
        ((s : ℤ) - 1) * (lam - (C.genus : ℤ) + 1) +
          (∑ a : Fin (s - 1), ((a.1 + 1 : ℕ) : ℤ)) * (C.gamma + ρ) := by
      have h1 : ∀ a : Fin (s - 1),
          (if (e (Sum.inl a)).1 + 1 < s then
            lam + (((e (Sum.inl a)).1 + 1 : ℕ) : ℤ) * (C.gamma + ρ) - (C.genus : ℤ) + 1
           else (s : ℤ) * (n : ℤ)) =
          lam + ((a.1 + 1 : ℕ) : ℤ) * (C.gamma + ρ) - (C.genus : ℤ) + 1 := fun a ↦ by
        have ha : (e (Sum.inl a)).1 = a.1 := by simp [e]
        rw [ha]
        split_ifs
        · rfl
        · omega
      simp_rw [h1]
      simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
      have hs1 : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := Nat.cast_sub hs
      rw [hs1]; ring
    have hR : ∑ b : Fin (l - (s - 1)),
        (if (e (Sum.inr b)).1 + 1 < s then
          lam + (((e (Sum.inr b)).1 + 1 : ℕ) : ℤ) * (C.gamma + ρ) - (C.genus : ℤ) + 1
         else (s : ℤ) * (n : ℤ)) =
        ((l : ℤ) - (s : ℤ) + 1) * (s : ℤ) * (n : ℤ) := by
      have h2 : ∀ b : Fin (l - (s - 1)),
          (if (e (Sum.inr b)).1 + 1 < s then
            lam + (((e (Sum.inr b)).1 + 1 : ℕ) : ℤ) * (C.gamma + ρ) - (C.genus : ℤ) + 1
           else (s : ℤ) * (n : ℤ)) = (s : ℤ) * (n : ℤ) := fun b ↦ by
        have hb : (e (Sum.inr b)).1 = s - 1 + b.1 := by simp [e]
        rw [hb]
        split_ifs
        · omega
        · rfl
      simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcast : ((l - (s - 1) : ℕ) : ℤ) = (l : ℤ) - (s : ℤ) + 1 := by omega
      rw [hcast]; ring
    have hsum_a : 2 * ∑ a : Fin (s - 1), ((a.1 + 1 : ℕ) : ℤ) = (s : ℤ) * ((s : ℤ) - 1) := by
      have h1 := sum_fin_range_one_add (s - 1)
      have hs1 : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := Nat.cast_sub hs
      rw [hs1] at h1
      linarith
    rw [hL, hR]
    linear_combination (C.gamma + ρ) * hsum_a
  have htau_le : (tau : ℝ) ≤ C.tauMaxReal s l := Int.floor_le (C.tauMaxReal s l)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hl_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
  have hl_ne : (l : ℝ) + 1 ≠ 0 := ne_of_gt hl_pos
  have hineq_real : 2 * ((l : ℝ) + 1) * ((s : ℝ) * (tau : ℝ)) ≤
      (s : ℝ) * (2 * (l : ℝ) - (s : ℝ) + 1) * (n : ℝ) -
        (l : ℝ) * ((l : ℝ) + 1) * (C.gamma : ℝ) - 2 * (l : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left htau_le
      (show (0 : ℝ) ≤ 2 * (s : ℝ) * ((l : ℝ) + 1) by positivity)
    dsimp only [tauMaxReal] at h1
    field_simp [hs_ne, hl_ne] at h1 ⊢
    linarith
  have hineq_int : 2 * ((l : ℤ) + 1) * ((s : ℤ) * tau) ≤
      (s : ℤ) * (2 * (l : ℤ) - (s : ℤ) + 1) * (n : ℤ) -
        (l : ℤ) * ((l : ℤ) + 1) * C.gamma - 2 * (l : ℤ) := by
    exact_mod_cast hineq_real
  have hdiff : 2 * ((C.systemCols s l lam ρ : ℤ) - (C.systemRows s l lam ρ : ℤ)) =
      2 * ((l : ℤ) + 1) * ((s : ℤ) * tau) -
        (s : ℤ) * (2 * (l : ℤ) - (s : ℤ) + 1) * (n : ℤ) +
        (l : ℤ) * ((l : ℤ) + 1) * C.gamma + 2 * (l : ℤ) + 2 := by
    rw [mul_sub, hcols_eq, hrows_eq]
    dsimp only [lam]
    ring
  omega

end DimensionBounds

/-! ### Parameter choice and asymptotic Johnson-radius convergence (§5.1) -/

section Asymptotics

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {n : ℕ}
variable (C : PointedGoppaCode k F n)

/-- Real-bound asymptotics: for `ℓ_i = i` and `s_i = ⌊√(γ / n) i⌋ + 1` with `0 < γ` and `0 < n`,
`n (1 - √(γ / n)) - τ_max_real(s_i, ℓ_i) = O(1 / i)` as `i → ∞`. -/
theorem tauMaxReal_asymptotics (hγ_pos : (0 : ℝ) < (C.gamma : ℝ)) (hn_pos : 0 < n) :
    (fun i : ℕ ↦
      (n : ℝ) * (1 - Real.sqrt ((C.gamma : ℝ) / (n : ℝ))) -
        C.tauMaxReal (Nat.floor (Real.sqrt ((C.gamma : ℝ) / (n : ℝ)) * (i : ℝ)) + 1) i)
      =O[atTop] (fun i : ℕ ↦ (1 : ℝ) / (i : ℝ)) := by
  have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  set α : ℝ := Real.sqrt ((C.gamma : ℝ) / (n : ℝ))
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hγ_pos hn_real)
  have hα_sq : α ^ 2 = (C.gamma : ℝ) / (n : ℝ) :=
    Real.sq_sqrt (div_nonneg (le_of_lt hγ_pos) (le_of_lt hn_real))
  have hγ_eq : (C.gamma : ℝ) = α ^ 2 * (n : ℝ) := by
    rw [hα_sq, div_mul_cancel₀ _ (ne_of_gt hn_real)]
  let K : ℝ := α ^ 2 + (2 * α + 2) * (α + 1) + α
  let c : ℝ := ((n : ℝ) * K + 2) / (2 * α)
  refine IsBigO.of_bound c ?_
  filter_upwards [eventually_ge_atTop 1] with i hi1
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
  have hi_ne : (i : ℝ) ≠ 0 := ne_of_gt hi_pos
  have hi1_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hi1_ne : (i : ℝ) + 1 ≠ 0 := ne_of_gt hi1_pos
  have hi_ge_one : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
  set m : ℕ := Nat.floor (α * (i : ℝ))
  let s : ℕ := m + 1
  have hm_nonneg : 0 ≤ α * (i : ℝ) := mul_nonneg (le_of_lt hα_pos) (le_of_lt hi_pos)
  have hm_le : (m : ℝ) ≤ α * (i : ℝ) := Nat.floor_le hm_nonneg
  have hlt_s : α * (i : ℝ) < (s : ℝ) := by
    dsimp only [s]
    push_cast
    exact Nat.lt_floor_add_one (α * (i : ℝ))
  have hs_pos : (0 : ℝ) < (s : ℝ) := lt_trans (mul_pos hα_pos hi_pos) hlt_s
  have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
  have hs_le : (s : ℝ) ≤ (α + 1) * (i : ℝ) := by
    have h1 : (s : ℝ) ≤ α * (i : ℝ) + 1 := by
      dsimp only [s]
      push_cast
      linarith
    nlinarith
  have h_ident : (n : ℝ) * (1 - α) - C.tauMaxReal s i =
      ((n : ℝ) * (α ^ 2 * (i : ℝ) +
        (1 - 2 * α + ((s : ℝ) - α * (i : ℝ))) * (s : ℝ) -
        α * (i : ℝ) * ((s : ℝ) - α * (i : ℝ))) + 2 * (i : ℝ)) /
        (2 * ((i : ℝ) + 1) * (s : ℝ)) := by
    dsimp only [tauMaxReal]
    rw [hγ_eq]
    field_simp [hi1_ne, hs_ne]
    ring
  have hφ_nonneg : 0 ≤ (s : ℝ) - α * (i : ℝ) := by linarith
  have hφ_le : (s : ℝ) - α * (i : ℝ) ≤ 1 := by
    dsimp only [s]
    push_cast
    linarith
  have hterm2_abs : |(1 - 2 * α + ((s : ℝ) - α * (i : ℝ))) * (s : ℝ)| ≤
      (2 * α + 2) * (α + 1) * (i : ℝ) := by
    rw [abs_mul, abs_of_pos hs_pos]
    have hfac : |1 - 2 * α + ((s : ℝ) - α * (i : ℝ))| ≤ 2 * α + 2 := by
      rw [abs_le]
      constructor <;> linarith
    have hmul1 : |1 - 2 * α + ((s : ℝ) - α * (i : ℝ))| * (s : ℝ) ≤
        (2 * α + 2) * ((α + 1) * (i : ℝ)) :=
      mul_le_mul hfac hs_le (le_of_lt hs_pos) (by positivity)
    linarith
  have hterm3_abs : |α * (i : ℝ) * ((s : ℝ) - α * (i : ℝ))| ≤ α * (i : ℝ) := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (le_of_lt hα_pos) (le_of_lt hi_pos)) hφ_nonneg)]
    exact mul_le_of_le_one_right (mul_nonneg (le_of_lt hα_pos) (le_of_lt hi_pos)) hφ_le
  have hinner_abs : |α ^ 2 * (i : ℝ) + (1 - 2 * α + ((s : ℝ) - α * (i : ℝ))) * (s : ℝ) -
      α * (i : ℝ) * ((s : ℝ) - α * (i : ℝ))| ≤ K * (i : ℝ) := by
    have htri1 := abs_sub (α ^ 2 * (i : ℝ) + (1 - 2 * α + ((s : ℝ) - α * (i : ℝ))) * (s : ℝ))
      (α * (i : ℝ) * ((s : ℝ) - α * (i : ℝ)))
    have htri2 := abs_add_le (α ^ 2 * (i : ℝ))
      ((1 - 2 * α + ((s : ℝ) - α * (i : ℝ))) * (s : ℝ))
    have hterm1 : |α ^ 2 * (i : ℝ)| = α ^ 2 * (i : ℝ) := abs_of_nonneg (by positivity)
    dsimp only [K]
    linarith
  have habs_num : |(n : ℝ) * (α ^ 2 * (i : ℝ) +
      (1 - 2 * α + ((s : ℝ) - α * (i : ℝ))) * (s : ℝ) -
      α * (i : ℝ) * ((s : ℝ) - α * (i : ℝ))) + 2 * (i : ℝ)| ≤
      ((n : ℝ) * K + 2) * (i : ℝ) := by
    have htri := abs_add_le
      ((n : ℝ) * (α ^ 2 * (i : ℝ) + (1 - 2 * α + ((s : ℝ) - α * (i : ℝ))) * (s : ℝ) -
        α * (i : ℝ) * ((s : ℝ) - α * (i : ℝ)))) (2 * (i : ℝ))
    rw [abs_mul, abs_of_pos hn_real, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (i : ℝ))] at htri
    have hmul := mul_le_mul_of_nonneg_left hinner_abs (le_of_lt hn_real)
    linarith
  have hden_lower : 2 * α * (i : ℝ) * (i : ℝ) ≤ 2 * ((i : ℝ) + 1) * (s : ℝ) := by
    have h1 : α * (i : ℝ) ≤ (s : ℝ) := le_of_lt hlt_s
    have h2 : (i : ℝ) ≤ (i : ℝ) + 1 := by linarith
    nlinarith
  rw [Real.norm_eq_abs, h_ident, abs_div,
    abs_of_pos (show 0 < 2 * ((i : ℝ) + 1) * (s : ℝ) by positivity),
    Real.norm_of_nonneg (div_nonneg zero_le_one (le_of_lt hi_pos))]
  have hq1 : |(n : ℝ) * (α ^ 2 * (i : ℝ) +
      (1 - 2 * α + ((s : ℝ) - α * (i : ℝ))) * (s : ℝ) -
      α * (i : ℝ) * ((s : ℝ) - α * (i : ℝ))) + 2 * (i : ℝ)| /
      (2 * ((i : ℝ) + 1) * (s : ℝ)) ≤
      (((n : ℝ) * K + 2) * (i : ℝ)) / (2 * α * (i : ℝ) * (i : ℝ)) :=
    div_le_div₀ (by positivity) habs_num (by positivity) hden_lower
  have hq2 : (((n : ℝ) * K + 2) * (i : ℝ)) / (2 * α * (i : ℝ) * (i : ℝ)) =
      c * ((1 : ℝ) / (i : ℝ)) := by
    dsimp only [c]
    field_simp [ne_of_gt hα_pos, hi_ne]
  exact le_trans hq1 (le_of_eq hq2)

/-- Floored integer-bound asymptotics: for `ℓ_i = i` and `s_i = ⌊√(γ / n) i⌋ + 1` with `0 < γ`
and `0 < n`, there exists `f(i) = O(1 / i)` such that
`τ_max_bound(s_i, ℓ_i) = ⌊n (1 - √(γ / n)) - f(i)⌋` eventually. -/
theorem tauMaxBound_asymptotics (hγ_pos : (0 : ℝ) < (C.gamma : ℝ)) (hn_pos : 0 < n) :
    ∃ f : ℕ → ℝ,
      f =O[atTop] (fun i : ℕ ↦ (1 : ℝ) / (i : ℝ)) ∧
      ∀ᶠ i : ℕ in atTop,
        C.tauMaxBound (Nat.floor (Real.sqrt ((C.gamma : ℝ) / (n : ℝ)) * (i : ℝ)) + 1) i =
          ⌊(n : ℝ) * (1 - Real.sqrt ((C.gamma : ℝ) / (n : ℝ))) - f i⌋ := by
  refine ⟨fun i : ℕ ↦ (n : ℝ) * (1 - Real.sqrt ((C.gamma : ℝ) / (n : ℝ))) -
      C.tauMaxReal (Nat.floor (Real.sqrt ((C.gamma : ℝ) / (n : ℝ)) * (i : ℝ)) + 1) i,
    C.tauMaxReal_asymptotics hγ_pos hn_pos, ?_⟩
  filter_upwards with i
  dsimp only [tauMaxBound]
  ring_nf

/-- Decoding-radius asymptotics: for `0 < γ < n` and `0 ≤ ρ`, with `ℓ_i = i` and
`s_i = ⌊√(γ / n) i⌋ + 1`, there exists `f = O(1 / i)` such that eventually `s_i ≤ ℓ_i` and
`C.decodingRadius s_i ℓ_i ρ ≤ ⌊n (1 - √(γ / n)) - f i⌋`. Moreover, if `n ≤ γ + ρ` and the
asymptotic Johnson radius is strictly greater than `1` (or `C.genus ≤ 1`), equality holds
eventually. -/
theorem decodingRadius_asymptotics (hγ_pos : (0 : ℝ) < (C.gamma : ℝ))
    (hγ_lt : (C.gamma : ℝ) < (n : ℝ)) {ρ : ℤ} (hρ : 0 ≤ ρ) :
    ∃ f : ℕ → ℝ,
      f =O[atTop] (fun i : ℕ ↦ (1 : ℝ) / (i : ℝ)) ∧
      (∀ᶠ i : ℕ in atTop,
        C.decodingRadius (Nat.floor (Real.sqrt ((C.gamma : ℝ) / (n : ℝ)) * (i : ℝ)) + 1) i ρ ≤
          ⌊(n : ℝ) * (1 - Real.sqrt ((C.gamma : ℝ) / (n : ℝ))) - f i⌋) ∧
      ((n : ℤ) ≤ C.gamma + ρ →
        ((1 : ℝ) < (n : ℝ) * (1 - Real.sqrt ((C.gamma : ℝ) / (n : ℝ))) ∨ C.genus ≤ 1) →
        ∀ᶠ i : ℕ in atTop,
          C.decodingRadius (Nat.floor (Real.sqrt ((C.gamma : ℝ) / (n : ℝ)) * (i : ℝ)) + 1) i ρ =
            ⌊(n : ℝ) * (1 - Real.sqrt ((C.gamma : ℝ) / (n : ℝ))) - f i⌋) := by
  have hn_pos : 0 < n := by
    have hreal : (0 : ℝ) < (n : ℝ) := lt_trans hγ_pos hγ_lt
    exact_mod_cast hreal
  have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  set α : ℝ := Real.sqrt ((C.gamma : ℝ) / (n : ℝ))
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hγ_pos hn_real)
  have hα_lt_one : α < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (div_nonneg (le_of_lt hγ_pos) (le_of_lt hn_real))
      ((div_lt_one hn_real).mpr hγ_lt)
  obtain ⟨f, hfO, hf_eq⟩ := C.tauMaxBound_asymptotics hγ_pos hn_pos
  have hs_le_i : ∀ᶠ i : ℕ in atTop, Nat.floor (α * (i : ℝ)) + 1 ≤ i := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - α))
    filter_upwards [eventually_ge_atTop N] with i hi
    have h1mα : 0 < 1 - α := sub_pos.mpr hα_lt_one
    have hi_gt : 1 / (1 - α) < (i : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hi)
    have h1 : 1 < (1 - α) * (i : ℝ) := by
      have := (div_lt_iff₀ h1mα).mp hi_gt
      linarith
    have hm : (Nat.floor (α * (i : ℝ)) : ℝ) ≤ α * (i : ℝ) :=
      Nat.floor_le (mul_nonneg (le_of_lt hα_pos) (Nat.cast_nonneg i))
    have hle_real : ((Nat.floor (α * (i : ℝ)) + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hle_real
  refine ⟨f, hfO, ?_, ?_⟩
  · filter_upwards [hf_eq, hs_le_i] with i hfeq hsle
    rw [← hfeq]
    exact C.decodingRadius_le_tauMaxBound (Nat.succ_le_succ (Nat.zero_le _)) hsle hρ
  · intro hnγρ hpos_or_g
    have hlimit_pos : 0 < (n : ℝ) * (1 - α) := mul_pos hn_real (sub_pos.mpr hα_lt_one)
    obtain ⟨c, hc⟩ := hfO.bound
    have hbound_deg : ∀ᶠ i : ℕ in atTop,
        (2 * (C.genus : ℤ) - 1 : ℤ) ≤
          ((Nat.floor (α * (i : ℝ)) + 1 : ℕ) : ℤ) *
            C.tauMaxBound (Nat.floor (α * (i : ℝ)) + 1) i + (C.genus : ℤ) := by
      rcases hpos_or_g with hgt1 | hg1
      · have hδ : 0 < (n : ℝ) * (1 - α) - 1 := sub_pos.mpr hgt1
        obtain ⟨N₁, hN₁⟩ := exists_nat_gt (c / ((n : ℝ) * (1 - α) - 1))
        obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((C.genus : ℝ) / α)
        filter_upwards [hc, hf_eq, eventually_ge_atTop (max (max N₁ N₂) 1)] with i hci hfeqi hi
        have hi1 : 1 ≤ i := le_trans (le_max_right _ _) hi
        have hiN₁ : N₁ ≤ i := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hi)
        have hiN₂ : N₂ ≤ i := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hi)
        have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
        have hfi : f i ≤ c / (i : ℝ) := by
          rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hci
          have hci' : |f i| ≤ c / (i : ℝ) := by
            linarith [show c * (1 / (i : ℝ)) = c / (i : ℝ) by ring]
          exact le_trans (le_abs_self (f i)) hci'
        have hci_lt : c / (i : ℝ) < (n : ℝ) * (1 - α) - 1 := by
          have h1 : c / ((n : ℝ) * (1 - α) - 1) < (i : ℝ) :=
            lt_of_lt_of_le hN₁ (by exact_mod_cast hiN₁)
          rw [div_lt_iff₀ hi_pos]
          have := (div_lt_iff₀ hδ).mp h1
          linarith
        have htau_ge1 : (1 : ℤ) ≤ C.tauMaxBound (Nat.floor (α * (i : ℝ)) + 1) i := by
          rw [hfeqi]
          exact Int.le_floor.mpr (by push_cast; linarith)
        have hs_ge_g : (C.genus : ℤ) ≤ ((Nat.floor (α * (i : ℝ)) + 1 : ℕ) : ℤ) := by
          have h1 : (C.genus : ℝ) / α < (i : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast hiN₂)
          have h2 : (C.genus : ℝ) < α * (i : ℝ) := by
            have := (div_lt_iff₀ hα_pos).mp h1
            linarith
          have h3 : (C.genus : ℝ) < ((Nat.floor (α * (i : ℝ)) + 1 : ℕ) : ℝ) := by
            push_cast
            exact lt_trans h2 (Nat.lt_floor_add_one (α * (i : ℝ)))
          exact_mod_cast le_of_lt h3
        have hprod : (C.genus : ℤ) * 1 ≤
            ((Nat.floor (α * (i : ℝ)) + 1 : ℕ) : ℤ) *
              C.tauMaxBound (Nat.floor (α * (i : ℝ)) + 1) i :=
          mul_le_mul hs_ge_g htau_ge1 zero_le_one (Int.natCast_nonneg _)
        omega
      · obtain ⟨N₁, hN₁⟩ := exists_nat_gt (c / ((n : ℝ) * (1 - α)))
        filter_upwards [hc, hf_eq, eventually_ge_atTop (max N₁ 1)] with i hci hfeqi hi
        have hi1 : 1 ≤ i := le_trans (le_max_right _ _) hi
        have hiN₁ : N₁ ≤ i := le_trans (le_max_left _ _) hi
        have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
        have hfi : f i ≤ c / (i : ℝ) := by
          rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hci
          have hci' : |f i| ≤ c / (i : ℝ) := by
            linarith [show c * (1 / (i : ℝ)) = c / (i : ℝ) by ring]
          exact le_trans (le_abs_self (f i)) hci'
        have hci_lt : c / (i : ℝ) < (n : ℝ) * (1 - α) := by
          have h1 : c / ((n : ℝ) * (1 - α)) < (i : ℝ) := lt_of_lt_of_le hN₁ (by exact_mod_cast hiN₁)
          rw [div_lt_iff₀ hi_pos]
          have := (div_lt_iff₀ hlimit_pos).mp h1
          linarith
        have htau_ge0 : (0 : ℤ) ≤ C.tauMaxBound (Nat.floor (α * (i : ℝ)) + 1) i := by
          rw [hfeqi]
          exact Int.le_floor.mpr (by push_cast; linarith)
        have hprod : 0 ≤ ((Nat.floor (α * (i : ℝ)) + 1 : ℕ) : ℤ) *
            C.tauMaxBound (Nat.floor (α * (i : ℝ)) + 1) i :=
          mul_nonneg (Int.natCast_nonneg _) htau_ge0
        omega
    filter_upwards [hf_eq, hs_le_i, hbound_deg] with i hfeq hsle hdeg
    rw [← hfeq]
    exact C.decodingRadius_eq_tauMaxBound (Nat.succ_le_succ (Nat.zero_le _)) hsle hρ
      (by exact_mod_cast le_of_lt hγ_pos) hnγρ hdeg

end Asymptotics

end PointedGoppaCode

end Papers.arxiv_2105_00178
