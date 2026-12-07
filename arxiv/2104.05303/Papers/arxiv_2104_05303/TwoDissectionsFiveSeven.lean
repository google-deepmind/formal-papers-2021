module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rinchin Drema, Nipen Saikia, "Arithmetic
   Properties For $(r,s)$-Regular Partition Functions With Distinct Parts", arXiv:2104.05303 (v2),
   https://arxiv.org/abs/2104.05303. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_05303.TwoDissections

import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Two-Dissections of Euler Infinite Products ($f_1 f_7$, $f_5 / f_1$, $f_1 f_5^3$)

Characteristic-free formalization in Lean with standard axioms of the $2$-dissection identities
for $f_1 f_7$, $f_5 / f_1$, and $f_1 f_5^3$ over every commutative ring $R$, together with
cleared-denominator forms, `PowerSeries.dissect 2 0` / `PowerSeries.dissect 2 1` projections, and
the supporting five-coset theta-series identities.

## Main declarations

* `Papers.arxiv_2104_05303.two_dissection_eulerProd_one_mul_seven` (and `_mul`,
  `dissect_two_{zero,one}_eulerProd_one_mul_seven`): $2$-dissection of $f_1 f_7$.
* `Papers.arxiv_2104_05303.ramanujanTheta_one_nine_mul_three_seven`,
  `Papers.arxiv_2104_05303.ramanujanPhi_sq_sub_expand_five`,
  `Papers.arxiv_2104_05303.ramanujanTheta_one_four_mul_two_three`,
  `Papers.arxiv_2104_05303.ramanujanPsi_sq_sub_X_mul_expand_five`: infinite-product and
  five-coset theta-series identities for modulus $5$.
* `Papers.arxiv_2104_05303.two_dissection_eulerProd_five_div_one` (and `_mul`,
  `dissect_two_{zero,one}_eulerProd_five_div_one`): $2$-dissection of $f_5 / f_1$.
* `Papers.arxiv_2104_05303.two_dissection_eulerProd_one_mul_five_cube` (and `_mul`,
  `dissect_two_{zero,one}_eulerProd_one_mul_five_cube`): $2$-dissection of $f_1 f_5^3$.

## Source correspondence

Source file: `main.tex` (`arXiv:2104.05303v2`, Section 2, Lemma 2.4):

* `\eqref{t6}` (lines 278–280): `two_dissection_eulerProd_one_mul_seven`.
* `\eqref{t4}` (lines 272–274): `two_dissection_eulerProd_five_div_one`.
* `\eqref{t3}` (lines 269–271): `two_dissection_eulerProd_one_mul_five_cube`.

## Formalization Notes

None.
-/

public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2104_05303

/-! ### 1. Local Summation and Dilation Helpers -/

section LocalHelpers

private theorem cutoff_theta_X_pow {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∀ n : ℕ, ∃ A : Finset ℤ, ∀ k ∉ A,
      n < (((u : ℤ) * (k * (k + 1)) + (v : ℤ) * (k * (k - 1))) / 2).toNat := by
  intro n
  refine ⟨Finset.Icc (-(n : ℤ) - 1) (n + 1), fun k hk ↦ ?_⟩
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  have hu1 : (1 : ℤ) ≤ u := by omega
  have hv1 : (1 : ℤ) ≤ v := by omega
  have hge : 2 * (n : ℤ) + 2 ≤ (u : ℤ) * (k * (k + 1)) + (v : ℤ) * (k * (k - 1)) := by
    rcases hk with hlt | hgt
    · have h1 : 2 * (n : ℤ) + 2 ≤ k * (k + 1) := by nlinarith
      have h2 : 0 ≤ k * (k - 1) := by nlinarith
      nlinarith
    · have h1 : 0 ≤ k * (k + 1) := by nlinarith
      have h2 : 2 * (n : ℤ) + 2 ≤ k * (k - 1) := by nlinarith
      nlinarith
  omega

private theorem hasSum_fin5_equiv (e : Fin 5 × (ℤ × ℤ) ≃ ℤ × ℤ) {F : ℤ × ℤ → ℤ⟦X⟧}
    {S0 S1 S2 S3 S4 : ℤ⟦X⟧} (h0 : HasSum (fun q ↦ F (e (0, q))) S0)
    (h1 : HasSum (fun q ↦ F (e (1, q))) S1) (h2 : HasSum (fun q ↦ F (e (2, q))) S2)
    (h3 : HasSum (fun q ↦ F (e (3, q))) S3) (h4 : HasSum (fun q ↦ F (e (4, q))) S4) :
    HasSum F (S0 + (S1 + (S2 + (S3 + S4)))) := by
  let e5 : (ℤ × ℤ) ⊕ ((ℤ × ℤ) ⊕ ((ℤ × ℤ) ⊕ ((ℤ × ℤ) ⊕ (ℤ × ℤ)))) ≃ Fin 5 × (ℤ × ℤ) :=
    { toFun := Sum.elim (fun q ↦ (0, q))
        (Sum.elim (fun q ↦ (1, q))
          (Sum.elim (fun q ↦ (2, q)) (Sum.elim (fun q ↦ (3, q)) (fun q ↦ (4, q)))))
      invFun := fun p ↦
        if p.1 = 0 then Sum.inl p.2
        else if p.1 = 1 then Sum.inr (Sum.inl p.2)
        else if p.1 = 2 then Sum.inr (Sum.inr (Sum.inl p.2))
        else if p.1 = 3 then Sum.inr (Sum.inr (Sum.inr (Sum.inl p.2)))
        else Sum.inr (Sum.inr (Sum.inr (Sum.inr p.2)))
      left_inv := fun q ↦ by rcases q with q | q | q | q | q <;> rfl
      right_inv := fun ⟨r, q⟩ ↦ by fin_cases r <;> rfl }
  have h34 : HasSum (fun q ↦ F (e (e5 (Sum.inr (Sum.inr (Sum.inr q)))))) (S3 + S4) :=
    HasSum.sum h3 h4
  have h234 : HasSum (fun q ↦ F (e (e5 (Sum.inr (Sum.inr q))))) (S2 + (S3 + S4)) :=
    HasSum.sum h2 h34
  have h1234 : HasSum (fun q ↦ F (e (e5 (Sum.inr q)))) (S1 + (S2 + (S3 + S4))) :=
    HasSum.sum h1 h234
  exact hasSum_equiv_sum (e5.trans e) h0 h1234

private theorem eq_zero_of_eq_neg_X_mul_expand_two (Δ : ℤ⟦X⟧)
    (hΔ : Δ = -(PowerSeries.X * PowerSeries.expand 2 (NeZero.ne 2) Δ)) : Δ = 0 := by
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · rw [hΔ, map_neg, PowerSeries.coeff_zero_X_mul, neg_zero]
    · rw [hΔ, map_neg, PowerSeries.coeff_succ_X_mul]
      by_cases hm : 2 ∣ m
      · obtain ⟨j, rfl⟩ := hm
        rw [PowerSeries.coeff_expand_mul, ih j (by omega), neg_zero]
      · rw [PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hm, neg_zero]

private theorem expand_expand (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) (f : ℤ⟦X⟧) :
    PowerSeries.expand m hm (PowerSeries.expand n hn f) =
      PowerSeries.expand (m * n) (mul_ne_zero hm hn) f :=
  (PowerSeries.expand_mul m hm n hn f).symm

private theorem ramanujanTheta_X_pow_eq_tprod (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ramanujanTheta ((PowerSeries.X : R⟦X⟧) ^ u) (PowerSeries.X ^ v) =
      (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ ((u + v) * n + u))) *
        (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ ((u + v) * n + v))) *
        eulerProd R (u + v) := by
  have hθ := ramanujanTheta_eq_tprod
    (by rw [map_pow, PowerSeries.constantCoeff_X, zero_pow hu] :
      PowerSeries.constantCoeff ((PowerSeries.X : R⟦X⟧) ^ u) = 0)
    (by rw [map_pow, PowerSeries.constantCoeff_X, zero_pow hv] :
      PowerSeries.constantCoeff ((PowerSeries.X : R⟦X⟧) ^ v) = 0)
  have ha : (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ u *
        ((PowerSeries.X : R⟦X⟧) ^ u * PowerSeries.X ^ v) ^ n)) =
      ∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ ((u + v) * n + u)) := tprod_congr fun n ↦ by
    rw [← pow_add, ← pow_mul, ← pow_add, add_comm u ((u + v) * n)]
  have hb : (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ v *
        ((PowerSeries.X : R⟦X⟧) ^ u * PowerSeries.X ^ v) ^ n)) =
      ∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ ((u + v) * n + v)) := tprod_congr fun n ↦ by
    rw [← pow_add, ← pow_mul, ← pow_add, add_comm v ((u + v) * n)]
  have hc : (∏' n : ℕ, (1 - ((PowerSeries.X : R⟦X⟧) ^ u * PowerSeries.X ^ v) ^ (n + 1))) =
      eulerProd R (u + v) := by
    rw [eulerProd_eq_tprod R (by omega : u + v ≠ 0)]
    exact tprod_congr fun n ↦ by rw [← pow_add, ← pow_mul]
  rw [hθ, ha, hb, hc]

private theorem tprod_one_add_X_pow_split_five (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] {c : ℕ} (hc : c ≠ 0) (d : ℕ) :
    (∏' i : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (c * i + d))) =
      (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (5 * c * n + d))) *
        (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (5 * c * n + (c + d)))) *
        (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (5 * c * n + (2 * c + d)))) *
        (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (5 * c * n + (3 * c + d)))) *
        (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (5 * c * n + (4 * c + d)))) := by
  have hp := PowerSeries.tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 5)
    (g := fun i : ℕ ↦ 1 + (PowerSeries.X : R⟦X⟧) ^ (c * i + d)) fun m ↦
      ⟨m + 1, fun i hi ↦ by
        rw [add_sub_cancel_left]
        exact pow_dvd_pow _ (by nlinarith [Nat.pos_of_ne_zero hc])⟩
  iterate 4 rw [Finset.prod_range_succ] at hp
  rw [Finset.prod_range_one] at hp
  have h0 : (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (c * (5 * n + 0) + d))) =
      ∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (5 * c * n + d)) :=
    tprod_congr fun n ↦ by congr 2; ring
  have h1 : (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (c * (5 * n + 1) + d))) =
      ∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (5 * c * n + (c + d))) :=
    tprod_congr fun n ↦ by congr 2; ring
  have h2 : (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (c * (5 * n + 2) + d))) =
      ∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (5 * c * n + (2 * c + d))) :=
    tprod_congr fun n ↦ by congr 2; ring
  have h3 : (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (c * (5 * n + 3) + d))) =
      ∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (5 * c * n + (3 * c + d))) :=
    tprod_congr fun n ↦ by congr 2; ring
  have h4 : (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (c * (5 * n + 4) + d))) =
      ∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (5 * c * n + (4 * c + d))) :=
    tprod_congr fun n ↦ by congr 2; ring
  rw [hp, h0, h1, h2, h3, h4]

end LocalHelpers

/-! ### 2. Two-Dissection of $f_1 f_7$ (`\eqref{t6}`) -/

section EqT6

private theorem ramanujanPsi_one_mul_seven_int :
    PowerSeries.ramanujanPsi ℤ * PowerSeries.expand 7 (NeZero.ne 7) (PowerSeries.ramanujanPsi ℤ) =
      PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPsi ℤ) *
        PowerSeries.expand 28 (NeZero.ne 28) (PowerSeries.ramanujanPhi ℤ) +
      PowerSeries.X * PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.ramanujanPsi ℤ) *
        PowerSeries.expand 14 (NeZero.ne 14) (PowerSeries.ramanujanPsi ℤ) +
      PowerSeries.X ^ 6 * PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPhi ℤ) *
        PowerSeries.expand 56 (NeZero.ne 56) (PowerSeries.ramanujanPsi ℤ) := by
  let ea : ℤ → ℕ := fun x ↦ (x * (x + 1) / 2).toNat
  let eb : ℤ → ℕ := fun y ↦ 7 * (y * (y + 1) / 2).toNat
  let F : ℤ × ℤ → ℤ⟦X⟧ := fun p ↦ (PowerSeries.X : ℤ⟦X⟧) ^ (ea p.1 + eb p.2)
  let T1 : ℤ⟦X⟧ := PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPsi ℤ) *
    PowerSeries.expand 28 (NeZero.ne 28) (PowerSeries.ramanujanPhi ℤ)
  let T2 : ℤ⟦X⟧ := PowerSeries.X * PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.ramanujanPsi ℤ) *
    PowerSeries.expand 14 (NeZero.ne 14) (PowerSeries.ramanujanPsi ℤ)
  let T3 : ℤ⟦X⟧ := PowerSeries.X ^ 6 * PowerSeries.expand 4 (NeZero.ne 4)
      (PowerSeries.ramanujanPhi ℤ) *
    PowerSeries.expand 56 (NeZero.ne 56) (PowerSeries.ramanujanPsi ℤ)
  have hLHS : HasSum F
      (4 * (PowerSeries.ramanujanPsi ℤ *
        PowerSeries.expand 7 (NeZero.ne 7) (PowerSeries.ramanujanPsi ℤ))) := by
    have hs := hasSum_mul_X_pow_of_cutoff (c := fun _ : ℤ ↦ (1 : ℤ))
      (d := fun _ : ℤ ↦ (1 : ℤ)) (ea := ea) (eb := eb)
      (by simpa using hasSum_two_mul_ramanujanPsi)
      (by simpa using hasSum_two_mul_expand_ramanujanPsi (NeZero.ne 7))
      (by simpa only [one_mul] using cutoff_tri_int one_ne_zero)
      (cutoff_tri_int (NeZero.ne 7))
    rw [show 4 * (PowerSeries.ramanujanPsi ℤ *
        PowerSeries.expand 7 (NeZero.ne 7) (PowerSeries.ramanujanPsi ℤ)) =
      (2 * PowerSeries.ramanujanPsi ℤ) *
        (2 * PowerSeries.expand 7 (NeZero.ne 7) (PowerSeries.ramanujanPsi ℤ)) by ring]
    refine hs.congr_fun fun p ↦ ?_
    dsimp only [F]; rw [one_mul, one_smul]
  let s : Set (ℤ × ℤ) := {p : ℤ × ℤ | Even (p.1 - p.2)}
  let eSwap : s ≃ ↑sᶜ :=
    { toFun := fun p ↦ ⟨(p.1.1, -1 - p.1.2), by
        rcases p.2 with ⟨k, hk⟩; rintro ⟨m, hm⟩; dsimp only at hm; omega⟩
      invFun := fun p ↦ ⟨(p.1.1, -1 - p.1.2), by
        have hp : ¬ Even (p.1.1 - p.1.2) := p.2
        rcases Int.even_or_odd (p.1.1 - p.1.2) with h | ⟨k, hk⟩
        · exact absurd h hp
        · refine ⟨k + p.1.2 + 1, ?_⟩; dsimp only at hk ⊢; omega⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext rfl (by dsimp only; omega))
      right_inv := fun p ↦ Subtype.ext (Prod.ext rfl (by dsimp only; omega)) }
  let sOdd : Set (ℤ × ℤ) := {q : ℤ × ℤ | Odd (q.1 + q.2)}
  let eSwapOdd : sOdd ≃ ↑sOddᶜ :=
    { toFun := fun q ↦ ⟨(-1 - q.1.1, q.1.2), by
        rcases q.2 with ⟨k, hk⟩; rintro ⟨m, hm⟩; dsimp only at hm; omega⟩
      invFun := fun q ↦ ⟨(-1 - q.1.1, q.1.2), by
        have hq : ¬ Odd (q.1.1 + q.1.2) := q.2
        rcases Int.even_or_odd (q.1.1 + q.1.2) with ⟨k, hk⟩ | h
        · refine ⟨q.1.2 - k - 1, ?_⟩; dsimp only at hk ⊢; omega
        · exact absurd h hq⟩
      left_inv := fun q ↦ Subtype.ext (Prod.ext (by dsimp only; omega) rfl)
      right_inv := fun q ↦ Subtype.ext (Prod.ext (by dsimp only; omega) rfl) }
  let eS : (ℤ × ℤ) ⊕ ((ℤ × ℤ) ⊕ sOdd) ≃ s :=
    { toFun := Sum.elim
        (fun q ↦ ⟨(q.1 + 7 * q.2, q.1 - q.2), ⟨4 * q.2, by ring⟩⟩)
        (Sum.elim
          (fun q ↦ ⟨(q.1 - 7 * q.2 - 4, q.1 + q.2), ⟨-4 * q.2 - 2, by ring⟩⟩)
          (fun q ↦ ⟨((q.1.1 + 7 * q.1.2 + 3) / 2, (q.1.1 - q.1.2 - 1) / 2), by
            rcases q.2 with ⟨k, hk⟩; refine ⟨2 * q.1.2 + 1, ?_⟩; dsimp only at hk ⊢; omega⟩))
      invFun := fun p ↦
        if h0 : (p.1.1 - p.1.2) % 8 = 0 then
          Sum.inl (p.1.2 + (p.1.1 - p.1.2) / 8, (p.1.1 - p.1.2) / 8)
        else if h4 : (p.1.1 - p.1.2) % 8 = 4 then
          Sum.inr (Sum.inl (p.1.2 + (p.1.1 - p.1.2 + 4) / 8, -(p.1.1 - p.1.2 + 4) / 8))
        else
          Sum.inr (Sum.inr ⟨(p.1.1 + p.1.2 - 1 - 3 * ((p.1.1 - p.1.2 - 2) / 4),
              (p.1.1 - p.1.2 - 2) / 4), by
            rcases p.2 with ⟨k, hk⟩; refine ⟨p.1.2 + (p.1.1 - p.1.2 - 2) / 4, ?_⟩
            dsimp only at hk ⊢; omega⟩)
      left_inv := fun q ↦ by
        rcases q with ⟨a, b⟩ | ⟨a, b⟩ | ⟨⟨a, b⟩, hodd⟩
        · rw [Sum.elim_inl]; dsimp only; split_ifs with h0 h4
          · congr 1; ext <;> dsimp only <;> omega
          all_goals omega
        · rw [Sum.elim_inr, Sum.elim_inl]; dsimp only; split_ifs with h0 h4
          · omega
          · congr 2; ext <;> dsimp only <;> omega
          · omega
        · rcases hodd with ⟨k, hk⟩; dsimp only at hk
          rw [Sum.elim_inr, Sum.elim_inr]; dsimp only; split_ifs with h0 h4
          · omega
          · omega
          · congr 2; ext <;> dsimp only <;> omega
      right_inv := fun p ↦ by
        rcases p with ⟨⟨x, y⟩, ⟨k, hk⟩⟩; dsimp only at hk ⊢; split_ifs with h0 h4
        · rw [Sum.elim_inl]; ext <;> dsimp only <;> omega
        · rw [Sum.elim_inr, Sum.elim_inl]; ext <;> dsimp only <;> omega
        · rw [Sum.elim_inr, Sum.elim_inr]; ext <;> dsimp only <;> omega }
  have hexp1 : ∀ a b : ℤ,
      ea (a + 7 * b) + eb (a - b) = 8 * (a * (a + 1) / 2).toNat + 28 * b.natAbs ^ 2 := by
    intro a b
    have h1 := two_mul_tri_int (a + 7 * b)
    have h2 := two_mul_tri_int (a - b)
    have h3 := two_mul_tri_int a
    zify [ea, eb]
    rw [Int.toNat_of_nonneg (tri_int_nonneg _), Int.toNat_of_nonneg (tri_int_nonneg _),
      Int.toNat_of_nonneg (tri_int_nonneg _), sq_abs]
    nlinarith
  have hexp3 : ∀ a b : ℤ,
      ea (a - 7 * b - 4) + eb (a + b) = 6 + 4 * a.natAbs ^ 2 + 56 * (b * (b + 1) / 2).toNat := by
    intro a b
    have h1 := two_mul_tri_int (a - 7 * b - 4)
    have h2 := two_mul_tri_int (a + b)
    have h3 := two_mul_tri_int b
    zify [ea, eb]
    rw [Int.toNat_of_nonneg (tri_int_nonneg _), Int.toNat_of_nonneg (tri_int_nonneg _),
      Int.toNat_of_nonneg (tri_int_nonneg _), sq_abs]
    nlinarith
  have hexp2 : ∀ a b : ℤ, Odd (a + b) →
      ea ((a + 7 * b + 3) / 2) + eb ((a - b - 1) / 2) =
        1 + 2 * (a * (a + 1) / 2).toNat + 14 * (b * (b + 1) / 2).toNat := by
    intro a b ⟨k, hk⟩
    have h1 := two_mul_tri_int ((a + 7 * b + 3) / 2)
    have h2 := two_mul_tri_int ((a - b - 1) / 2)
    have h3 := two_mul_tri_int a
    have h4 := two_mul_tri_int b
    have hx : (a + 7 * b + 3) / 2 = k + 3 * b + 2 := by omega
    have hy : (a - b - 1) / 2 = k - b := by omega
    have hring : (k + 3 * b + 2) * (k + 3 * b + 2 + 1) + 7 * ((k - b) * (k - b + 1)) =
        2 + 2 * ((2 * k + 1 - b) * (2 * k + 1 - b + 1)) + 14 * (b * (b + 1)) := by ring
    zify [ea, eb]
    rw [Int.toNat_of_nonneg (tri_int_nonneg _), Int.toNat_of_nonneg (tri_int_nonneg _),
      Int.toNat_of_nonneg (tri_int_nonneg _), Int.toNat_of_nonneg (tri_int_nonneg _)]
    rw [hx] at h1 ⊢; rw [hy] at h2 ⊢
    rw [show a = 2 * k + 1 - b by omega] at h3 ⊢; linarith
  have hS1 : HasSum (fun q : ℤ × ℤ ↦ F (eS (Sum.inl q)).1) (2 * T1) := by
    have hs := hasSum_mul_X_pow_of_cutoff (c := fun _ : ℤ ↦ (1 : ℤ))
      (d := fun _ : ℤ ↦ (1 : ℤ))
      (ea := fun a : ℤ ↦ 8 * (a * (a + 1) / 2).toNat) (eb := fun b : ℤ ↦ 28 * b.natAbs ^ 2)
      (by simpa using hasSum_two_mul_expand_ramanujanPsi (NeZero.ne 8))
      (by simpa using hasSum_expand_ramanujanPhi (NeZero.ne 28))
      (cutoff_tri_int (NeZero.ne 8)) (cutoff_natAbs_sq (NeZero.ne 28))
    rw [show 2 * T1 = (2 * PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPsi ℤ)) *
      PowerSeries.expand 28 (NeZero.ne 28) (PowerSeries.ramanujanPhi ℤ) by dsimp only [T1]; ring]
    refine hs.congr_fun fun q ↦ ?_
    dsimp only [eS, Equiv.coe_fn_mk, Sum.elim_inl, F]; rw [hexp1 q.1 q.2, one_mul, one_smul]
  have hS3 : HasSum (fun q : ℤ × ℤ ↦ F (eS (Sum.inr (Sum.inl q))).1) (2 * T3) := by
    have hs := (hasSum_mul_X_pow_of_cutoff (c := fun _ : ℤ ↦ (1 : ℤ))
      (d := fun _ : ℤ ↦ (1 : ℤ))
      (ea := fun a : ℤ ↦ 4 * a.natAbs ^ 2) (eb := fun b : ℤ ↦ 56 * (b * (b + 1) / 2).toNat)
      (by simpa using hasSum_expand_ramanujanPhi (NeZero.ne 4))
      (by simpa using hasSum_two_mul_expand_ramanujanPsi (NeZero.ne 56))
      (cutoff_natAbs_sq (NeZero.ne 4)) (cutoff_tri_int (NeZero.ne 56))).mul_left
      ((PowerSeries.X : ℤ⟦X⟧) ^ 6)
    rw [show 2 * T3 = (PowerSeries.X : ℤ⟦X⟧) ^ 6 *
      (PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPhi ℤ) *
        (2 * PowerSeries.expand 56 (NeZero.ne 56) (PowerSeries.ramanujanPsi ℤ))) by
      dsimp only [T3]; ring]
    refine hs.congr_fun fun q ↦ ?_
    dsimp only [eS, Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl, F]
    rw [hexp3 q.1 q.2, one_mul, one_smul, add_assoc, ← pow_add]
  let g2 : ℤ × ℤ → ℤ⟦X⟧ := fun q ↦
    (PowerSeries.X : ℤ⟦X⟧) ^
      (1 + 2 * (q.1 * (q.1 + 1) / 2).toNat + 14 * (q.2 * (q.2 + 1) / 2).toNat)
  have hg2tot : HasSum g2 (4 * T2) := by
    have hs := (hasSum_mul_X_pow_of_cutoff (c := fun _ : ℤ ↦ (1 : ℤ))
      (d := fun _ : ℤ ↦ (1 : ℤ))
      (ea := fun a : ℤ ↦ 2 * (a * (a + 1) / 2).toNat)
      (eb := fun b : ℤ ↦ 14 * (b * (b + 1) / 2).toNat)
      (by simpa using hasSum_two_mul_expand_ramanujanPsi (NeZero.ne 2))
      (by simpa using hasSum_two_mul_expand_ramanujanPsi (NeZero.ne 14))
      (cutoff_tri_int (NeZero.ne 2)) (cutoff_tri_int (NeZero.ne 14))).mul_left PowerSeries.X
    rw [show 4 * T2 = PowerSeries.X *
      ((2 * PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.ramanujanPsi ℤ)) *
        (2 * PowerSeries.expand 14 (NeZero.ne 14) (PowerSeries.ramanujanPsi ℤ))) by
      dsimp only [T2]; ring]
    refine hs.congr_fun fun q ↦ ?_
    dsimp only [g2]; rw [one_mul, one_smul, add_assoc, pow_add, pow_add, pow_one]
  have hsOdd : HasSum (fun q : sOdd ↦ g2 q.1) (∑' q : sOdd, g2 q.1) :=
    (hg2tot.summable.subtype (fun q ↦ q ∈ sOdd)).hasSum
  have hsOddC : HasSum (fun q : sOdd ↦ g2 (eSwapOdd q).1) (∑' q : sOdd, g2 q.1) := by
    refine hsOdd.congr_fun fun q ↦ ?_
    dsimp only [eSwapOdd, Equiv.coe_fn_mk, g2]
    rw [show (-1 - q.1.1) * (-1 - q.1.1 + 1) = q.1.1 * (q.1.1 + 1) by ring]
  have hS2val : ∑' q : sOdd, g2 q.1 = 2 * T2 := by
    have heq : (2 : ℤ⟦X⟧) * (∑' q : sOdd, g2 q.1) = (2 : ℤ⟦X⟧) * (2 * T2) := by
      rw [two_mul, (hasSum_compl_equiv sOdd eSwapOdd hsOdd hsOddC).unique hg2tot]; ring
    exact mul_left_cancel₀ (int_cast_powerSeries_ne_zero (by decide : (2 : ℤ) ≠ 0)) heq
  have hS2 : HasSum (fun q : sOdd ↦ F (eS (Sum.inr (Sum.inr q))).1) (2 * T2) := by
    rw [← hS2val]
    refine hsOdd.congr_fun fun q ↦ ?_
    dsimp only [eS, Equiv.coe_fn_mk, Sum.elim_inr, F, g2]; rw [hexp2 q.1.1 q.1.2 q.2, add_assoc]
  have hEven : HasSum (fun p : s ↦ F p.1) (2 * (T1 + T2 + T3)) := by
    have h32 : HasSum (fun q : (ℤ × ℤ) ⊕ sOdd ↦ F (eS (Sum.inr q)).1) (2 * T3 + 2 * T2) :=
      HasSum.sum hS3 hS2
    rw [show 2 * (T1 + T2 + T3) = 2 * T1 + (2 * T3 + 2 * T2) by ring]
    exact hasSum_equiv_sum eS (F := fun p : s ↦ F p.1) hS1 h32
  have hOdd : HasSum (fun p : s ↦ F (eSwap p).1) (2 * (T1 + T2 + T3)) := by
    refine hEven.congr_fun fun p ↦ ?_
    dsimp only [eSwap, Equiv.coe_fn_mk, F, eb]
    rw [show (-1 - p.1.2) * (-1 - p.1.2 + 1) = p.1.2 * (p.1.2 + 1) by ring]
  have hRHS := hasSum_compl_equiv s eSwap hEven hOdd
  have heq : (4 : ℤ⟦X⟧) * (PowerSeries.ramanujanPsi ℤ *
        PowerSeries.expand 7 (NeZero.ne 7) (PowerSeries.ramanujanPsi ℤ)) =
      (4 : ℤ⟦X⟧) * (T1 + T2 + T3) := by rw [hLHS.unique hRHS]; ring
  exact mul_left_cancel₀ (int_cast_powerSeries_ne_zero (by decide : (4 : ℤ) ≠ 0)) heq

/-- Cleared-denominator $2$-dissection identity for $f_1 f_7$:
`f_1 f_7 * (f_4^3 f_8 f_{16}^2 f_{28}^3 f_{56} f_{112}^2) =
  f_2 f_4^2 f_{14} f_{16}^4 f_{56}^6 - X f_4^4 f_8 f_{16}^2 f_{28}^4 f_{56} f_{112}^2 +
  X^6 f_2 f_8^6 f_{14} f_{28}^2 f_{112}^4`. -/
theorem two_dissection_eulerProd_one_mul_seven_mul (R : Type*) [CommRing R] :
    eulerProd R 1 * eulerProd R 7 *
        (eulerProd R 4 ^ 3 * eulerProd R 8 * eulerProd R 16 ^ 2 *
          eulerProd R 28 ^ 3 * eulerProd R 56 * eulerProd R 112 ^ 2) =
      eulerProd R 2 * eulerProd R 4 ^ 2 * eulerProd R 14 * eulerProd R 16 ^ 4 *
          eulerProd R 56 ^ 6 -
        PowerSeries.X * (eulerProd R 4 ^ 4 * eulerProd R 8 * eulerProd R 16 ^ 2 *
          eulerProd R 28 ^ 4 * eulerProd R 56 * eulerProd R 112 ^ 2) +
        PowerSeries.X ^ 6 * (eulerProd R 2 * eulerProd R 8 ^ 6 * eulerProd R 14 *
          eulerProd R 28 ^ 2 * eulerProd R 112 ^ 4) := by
  have hres := congrArg (PowerSeries.rescale (-1 : ℤ)) ramanujanPsi_one_mul_seven_int
  simp only [map_mul, map_add, map_pow, PowerSeries.rescale_X, rescale_neg_one_ramanujanPsi] at hres
  rw [rescale_neg_one_expand ℤ (NeZero.ne 7), show ((-1 : ℤ) ^ 7) = -1 by decide,
    rescale_neg_one_ramanujanPsi, rescale_neg_one_expand_even ℤ (NeZero.ne 8) (by decide),
    rescale_neg_one_expand_even ℤ (NeZero.ne 28) (by decide),
    rescale_neg_one_expand_even ℤ (NeZero.ne 2) (by decide),
    rescale_neg_one_expand_even ℤ (NeZero.ne 14) (by decide),
    rescale_neg_one_expand_even ℤ (NeZero.ne 4) (by decide),
    rescale_neg_one_expand_even ℤ (NeZero.ne 56) (by decide)] at hres
  have hs1 := signedTriangularSeries_mul_eulerProd ℤ
  have hs7 := expand_signedTriangularSeries_mul_eulerProd ℤ (NeZero.ne 7)
  have hp8 := expand_ramanujanPsi_mul_eulerProd ℤ (NeZero.ne 8)
  have hph28 := expand_ramanujanPhi_mul_eulerProd ℤ (NeZero.ne 28)
  have hp2 := expand_ramanujanPsi_mul_eulerProd ℤ (NeZero.ne 2)
  have hp14 := expand_ramanujanPsi_mul_eulerProd ℤ (NeZero.ne 14)
  have hph4 := expand_ramanujanPhi_mul_eulerProd ℤ (NeZero.ne 4)
  have hp56 := expand_ramanujanPsi_mul_eulerProd ℤ (NeZero.ne 56)
  norm_num only at hs7 hp8 hph28 hp2 hp14 hph4 hp56
  let K : ℤ⟦X⟧ := eulerProd ℤ 2 * eulerProd ℤ 4 ^ 2 * eulerProd ℤ 8 * eulerProd ℤ 14 *
    eulerProd ℤ 16 ^ 2 * eulerProd ℤ 28 ^ 2 * eulerProd ℤ 56 * eulerProd ℤ 112 ^ 2
  have hmul := congrArg (· * K) hres
  have hL : eulerProd ℤ 1 * eulerProd ℤ 7 *
      (eulerProd ℤ 4 ^ 3 * eulerProd ℤ 8 * eulerProd ℤ 16 ^ 2 *
        eulerProd ℤ 28 ^ 3 * eulerProd ℤ 56 * eulerProd ℤ 112 ^ 2) =
      (PowerSeries.signedTriangularSeries ℤ *
        PowerSeries.expand 7 (NeZero.ne 7) (PowerSeries.signedTriangularSeries ℤ)) * K := by
    rw [show eulerProd ℤ 1 * eulerProd ℤ 7 *
        (eulerProd ℤ 4 ^ 3 * eulerProd ℤ 8 * eulerProd ℤ 16 ^ 2 *
          eulerProd ℤ 28 ^ 3 * eulerProd ℤ 56 * eulerProd ℤ 112 ^ 2) =
        (eulerProd ℤ 1 * eulerProd ℤ 4) * (eulerProd ℤ 7 * eulerProd ℤ 28) *
        (eulerProd ℤ 4 ^ 2 * eulerProd ℤ 8 * eulerProd ℤ 16 ^ 2 * eulerProd ℤ 28 ^ 2 *
          eulerProd ℤ 56 * eulerProd ℤ 112 ^ 2) by ring, ← hs1, ← hs7]
    dsimp only [K]; ring
  have hR : (PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPsi ℤ) *
        PowerSeries.expand 28 (NeZero.ne 28) (PowerSeries.ramanujanPhi ℤ) +
      PowerSeries.C (-1 : ℤ) * PowerSeries.X *
        PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.ramanujanPsi ℤ) *
        PowerSeries.expand 14 (NeZero.ne 14) (PowerSeries.ramanujanPsi ℤ) +
      (PowerSeries.C (-1 : ℤ) * PowerSeries.X) ^ 6 *
        PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPhi ℤ) *
        PowerSeries.expand 56 (NeZero.ne 56) (PowerSeries.ramanujanPsi ℤ)) * K =
      eulerProd ℤ 2 * eulerProd ℤ 4 ^ 2 * eulerProd ℤ 14 * eulerProd ℤ 16 ^ 4 *
          eulerProd ℤ 56 ^ 6 -
        PowerSeries.X * (eulerProd ℤ 4 ^ 4 * eulerProd ℤ 8 * eulerProd ℤ 16 ^ 2 *
          eulerProd ℤ 28 ^ 4 * eulerProd ℤ 56 * eulerProd ℤ 112 ^ 2) +
        PowerSeries.X ^ 6 * (eulerProd ℤ 2 * eulerProd ℤ 8 ^ 6 * eulerProd ℤ 14 *
          eulerProd ℤ 28 ^ 2 * eulerProd ℤ 112 ^ 4) := by
    have h1 : (PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPsi ℤ) *
          PowerSeries.expand 28 (NeZero.ne 28) (PowerSeries.ramanujanPhi ℤ)) * K =
        eulerProd ℤ 2 * eulerProd ℤ 4 ^ 2 * eulerProd ℤ 14 * eulerProd ℤ 16 ^ 4 *
          eulerProd ℤ 56 ^ 6 := by
      calc
        _ = (PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPsi ℤ) * eulerProd ℤ 8) *
            (PowerSeries.expand 28 (NeZero.ne 28) (PowerSeries.ramanujanPhi ℤ) *
              eulerProd ℤ 28 ^ 2 * eulerProd ℤ 112 ^ 2) *
            (eulerProd ℤ 2 * eulerProd ℤ 4 ^ 2 * eulerProd ℤ 14 * eulerProd ℤ 16 ^ 2 *
              eulerProd ℤ 56) := by dsimp only [K]; ring
        _ = _ := by rw [hp8, hph28]; ring
    have h2 : (PowerSeries.C (-1 : ℤ) * PowerSeries.X *
          PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.ramanujanPsi ℤ) *
          PowerSeries.expand 14 (NeZero.ne 14) (PowerSeries.ramanujanPsi ℤ)) * K =
        -(PowerSeries.X * (eulerProd ℤ 4 ^ 4 * eulerProd ℤ 8 * eulerProd ℤ 16 ^ 2 *
          eulerProd ℤ 28 ^ 4 * eulerProd ℤ 56 * eulerProd ℤ 112 ^ 2)) := by
      rw [show (PowerSeries.C (-1 : ℤ) : ℤ⟦X⟧) = -1 by simp]
      calc
        _ = -(PowerSeries.X *
            ((PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.ramanujanPsi ℤ) * eulerProd ℤ 2) *
              (PowerSeries.expand 14 (NeZero.ne 14) (PowerSeries.ramanujanPsi ℤ) *
                eulerProd ℤ 14) *
              (eulerProd ℤ 4 ^ 2 * eulerProd ℤ 8 * eulerProd ℤ 16 ^ 2 * eulerProd ℤ 28 ^ 2 *
                eulerProd ℤ 56 * eulerProd ℤ 112 ^ 2))) := by dsimp only [K]; ring
        _ = _ := by rw [hp2, hp14]; ring
    have h3 : ((PowerSeries.C (-1 : ℤ) * PowerSeries.X) ^ 6 *
          PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPhi ℤ) *
          PowerSeries.expand 56 (NeZero.ne 56) (PowerSeries.ramanujanPsi ℤ)) * K =
        PowerSeries.X ^ 6 * (eulerProd ℤ 2 * eulerProd ℤ 8 ^ 6 * eulerProd ℤ 14 *
          eulerProd ℤ 28 ^ 2 * eulerProd ℤ 112 ^ 4) := by
      rw [show (PowerSeries.C (-1 : ℤ) : ℤ⟦X⟧) = -1 by simp]
      calc
        _ = PowerSeries.X ^ 6 *
            ((PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPhi ℤ) *
                eulerProd ℤ 4 ^ 2 * eulerProd ℤ 16 ^ 2) *
              (PowerSeries.expand 56 (NeZero.ne 56) (PowerSeries.ramanujanPsi ℤ) *
                eulerProd ℤ 56) *
              (eulerProd ℤ 2 * eulerProd ℤ 8 * eulerProd ℤ 14 * eulerProd ℤ 28 ^ 2 *
                eulerProd ℤ 112 ^ 2)) := by dsimp only [K]; ring
        _ = _ := by rw [hph4, hp56]; ring
    rw [add_mul, add_mul, h1, h2, h3, ← sub_eq_add_neg]
  have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) (hL.trans (hmul.trans hR))
  simp only [map_mul, map_add, map_sub, map_pow, map_eulerProd, PowerSeries.map_X] at hmap
  exact hmap

/-- Two-dissection identity for $f_1 f_7$:
`f_1 f_7 = f_2 f_{14} f_{16}^2 f_{56}^5 / (f_4 f_8 f_{28}^3 f_{112}^2) - X f_4 f_{28} +
  X^6 f_2 f_8^5 f_{14} f_{112}^2 / (f_4^3 f_{16}^2 f_{28} f_{56})`. -/
theorem two_dissection_eulerProd_one_mul_seven (R : Type*) [CommRing R] :
    eulerProd R 1 * eulerProd R 7 =
      eulerProd R 2 * eulerProd R 14 * eulerProd R 16 ^ 2 * eulerProd R 56 ^ 5 *
        Ring.inverse (eulerProd R 4 * eulerProd R 8 * eulerProd R 28 ^ 3 * eulerProd R 112 ^ 2) -
      PowerSeries.X * (eulerProd R 4 * eulerProd R 28) +
      PowerSeries.X ^ 6 *
        (eulerProd R 2 * eulerProd R 8 ^ 5 * eulerProd R 14 * eulerProd R 112 ^ 2 *
          Ring.inverse (eulerProd R 4 ^ 3 * eulerProd R 16 ^ 2 * eulerProd R 28 * eulerProd R 56))
      := by
  have u4 := isUnit_eulerProd R (NeZero.ne 4)
  have u8 := isUnit_eulerProd R (NeZero.ne 8)
  have u16 := isUnit_eulerProd R (NeZero.ne 16)
  have u28 := isUnit_eulerProd R (NeZero.ne 28)
  have u56 := isUnit_eulerProd R (NeZero.ne 56)
  have u112 := isUnit_eulerProd R (NeZero.ne 112)
  have ud1 : IsUnit (eulerProd R 4 * eulerProd R 8 * eulerProd R 28 ^ 3 * eulerProd R 112 ^ 2) :=
    ((u4.mul u8).mul (u28.pow 3)).mul (u112.pow 2)
  have ud2 : IsUnit (eulerProd R 4 ^ 3 * eulerProd R 16 ^ 2 * eulerProd R 28 * eulerProd R 56) :=
    (((u4.pow 3).mul (u16.pow 2)).mul u28).mul u56
  have uall : IsUnit (eulerProd R 4 ^ 3 * eulerProd R 8 * eulerProd R 16 ^ 2 *
      eulerProd R 28 ^ 3 * eulerProd R 56 * eulerProd R 112 ^ 2) :=
    (((((u4.pow 3).mul u8).mul (u16.pow 2)).mul (u28.pow 3)).mul u56).mul (u112.pow 2)
  refine uall.mul_right_cancel ?_
  rw [two_dissection_eulerProd_one_mul_seven_mul]
  calc
    (eulerProd R 2 * eulerProd R 4 ^ 2 * eulerProd R 14 * eulerProd R 16 ^ 4 *
          eulerProd R 56 ^ 6 -
        PowerSeries.X * (eulerProd R 4 ^ 4 * eulerProd R 8 * eulerProd R 16 ^ 2 *
          eulerProd R 28 ^ 4 * eulerProd R 56 * eulerProd R 112 ^ 2) +
        PowerSeries.X ^ 6 * (eulerProd R 2 * eulerProd R 8 ^ 6 * eulerProd R 14 *
          eulerProd R 28 ^ 2 * eulerProd R 112 ^ 4))
      = eulerProd R 2 * eulerProd R 4 ^ 2 * eulerProd R 14 * eulerProd R 16 ^ 4 *
          eulerProd R 56 ^ 6 *
          ((eulerProd R 4 * eulerProd R 8 * eulerProd R 28 ^ 3 * eulerProd R 112 ^ 2) *
            Ring.inverse (eulerProd R 4 * eulerProd R 8 * eulerProd R 28 ^ 3 *
              eulerProd R 112 ^ 2)) -
        PowerSeries.X * (eulerProd R 4 * eulerProd R 28) *
          (eulerProd R 4 ^ 3 * eulerProd R 8 * eulerProd R 16 ^ 2 * eulerProd R 28 ^ 3 *
            eulerProd R 56 * eulerProd R 112 ^ 2) +
        PowerSeries.X ^ 6 * (eulerProd R 2 * eulerProd R 8 ^ 6 * eulerProd R 14 *
          eulerProd R 28 ^ 2 * eulerProd R 112 ^ 4) *
          ((eulerProd R 4 ^ 3 * eulerProd R 16 ^ 2 * eulerProd R 28 * eulerProd R 56) *
            Ring.inverse (eulerProd R 4 ^ 3 * eulerProd R 16 ^ 2 * eulerProd R 28 *
              eulerProd R 56)) := by
          rw [Ring.mul_inverse_cancel _ ud1, Ring.mul_inverse_cancel _ ud2]; ring
    _ = _ := by ring

/-- Even $2$-dissection of $f_1 f_7$:
`dissect 2 0 (f_1 f_7) = f_1 f_7 f_8^2 f_{28}^5 / (f_2 f_4 f_{14}^3 f_{56}^2) +
  X^3 f_1 f_4^5 f_7 f_{56}^2 / (f_2^3 f_8^2 f_{14} f_{28})`. -/
theorem dissect_two_zero_eulerProd_one_mul_seven (R : Type*) [CommRing R] :
    PowerSeries.dissect 2 0 (eulerProd R 1 * eulerProd R 7) =
      eulerProd R 1 * eulerProd R 7 * eulerProd R 8 ^ 2 * eulerProd R 28 ^ 5 *
          Ring.inverse (eulerProd R 2 * eulerProd R 4 * eulerProd R 14 ^ 3 * eulerProd R 56 ^ 2) +
        PowerSeries.X ^ 3 *
          (eulerProd R 1 * eulerProd R 4 ^ 5 * eulerProd R 7 * eulerProd R 56 ^ 2 *
            Ring.inverse (eulerProd R 2 ^ 3 * eulerProd R 8 ^ 2 * eulerProd R 14 * eulerProd R 28))
      := by
  refine PowerSeries.dissect_two_zero_of_eq (h := -(eulerProd R 2 * eulerProd R 14)) ?_
  conv_lhs => rw [two_dissection_eulerProd_one_mul_seven]
  have u1 : IsUnit (eulerProd R 2 * eulerProd R 4 * eulerProd R 14 ^ 3 * eulerProd R 56 ^ 2) :=
    (((isUnit_eulerProd R (NeZero.ne 2)).mul (isUnit_eulerProd R (NeZero.ne 4))).mul
      ((isUnit_eulerProd R (NeZero.ne 14)).pow 3)).mul
      ((isUnit_eulerProd R (NeZero.ne 56)).pow 2)
  have u2 : IsUnit (eulerProd R 2 ^ 3 * eulerProd R 8 ^ 2 * eulerProd R 14 * eulerProd R 28) :=
    ((((isUnit_eulerProd R (NeZero.ne 2)).pow 3).mul
      ((isUnit_eulerProd R (NeZero.ne 8)).pow 2)).mul
      (isUnit_eulerProd R (NeZero.ne 14))).mul (isUnit_eulerProd R (NeZero.ne 28))
  simp only [map_add, map_neg, map_mul, map_pow, expand_eulerProd, PowerSeries.expand_X,
    expand_ringInverse_of_isUnit (NeZero.ne 2) u1,
    expand_ringInverse_of_isUnit (NeZero.ne 2) u2]
  norm_num only
  ring

/-- Odd $2$-dissection of $f_1 f_7$:
`dissect 2 1 (f_1 f_7) = -(f_2 f_{14})`. -/
theorem dissect_two_one_eulerProd_one_mul_seven (R : Type*) [CommRing R] :
    PowerSeries.dissect 2 1 (eulerProd R 1 * eulerProd R 7) =
      -(eulerProd R 2 * eulerProd R 14) := by
  refine PowerSeries.dissect_two_one_of_eq
    (g := eulerProd R 1 * eulerProd R 7 * eulerProd R 8 ^ 2 * eulerProd R 28 ^ 5 *
        Ring.inverse (eulerProd R 2 * eulerProd R 4 * eulerProd R 14 ^ 3 * eulerProd R 56 ^ 2) +
      PowerSeries.X ^ 3 *
        (eulerProd R 1 * eulerProd R 4 ^ 5 * eulerProd R 7 * eulerProd R 56 ^ 2 *
          Ring.inverse (eulerProd R 2 ^ 3 * eulerProd R 8 ^ 2 * eulerProd R 14 * eulerProd R 28)))
    ?_
  conv_lhs => rw [two_dissection_eulerProd_one_mul_seven]
  have u1 : IsUnit (eulerProd R 2 * eulerProd R 4 * eulerProd R 14 ^ 3 * eulerProd R 56 ^ 2) :=
    (((isUnit_eulerProd R (NeZero.ne 2)).mul (isUnit_eulerProd R (NeZero.ne 4))).mul
      ((isUnit_eulerProd R (NeZero.ne 14)).pow 3)).mul
      ((isUnit_eulerProd R (NeZero.ne 56)).pow 2)
  have u2 : IsUnit (eulerProd R 2 ^ 3 * eulerProd R 8 ^ 2 * eulerProd R 14 * eulerProd R 28) :=
    ((((isUnit_eulerProd R (NeZero.ne 2)).pow 3).mul
      ((isUnit_eulerProd R (NeZero.ne 8)).pow 2)).mul
      (isUnit_eulerProd R (NeZero.ne 14))).mul (isUnit_eulerProd R (NeZero.ne 28))
  simp only [map_add, map_neg, map_mul, map_pow, expand_eulerProd, PowerSeries.expand_X,
    expand_ringInverse_of_isUnit (NeZero.ne 2) u1,
    expand_ringInverse_of_isUnit (NeZero.ne 2) u2]
  norm_num only
  ring

end EqT6

/-! ### 3. Modulus-5 Infinite-Product and Five-Coset Theta Identities -/

section FiveCosets

/-- Infinite-product evaluation `f(X, X^9) * f(X^3, X^7) * (f_1 * f_4) = f_2^2 * f_5 * f_{20}`. -/
theorem ramanujanTheta_one_nine_mul_three_seven (R : Type*) [CommRing R] :
    ramanujanTheta (PowerSeries.X : R⟦X⟧) (PowerSeries.X ^ 9) *
        ramanujanTheta ((PowerSeries.X : R⟦X⟧) ^ 3) (PowerSeries.X ^ 7) *
        (eulerProd R 1 * eulerProd R 4) =
      eulerProd R 2 ^ 2 * eulerProd R 5 * eulerProd R 20 := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hsplit2 : (∏' i : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (i + 1))) =
      (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * (n + 1)))) := by
    have hp := PowerSeries.tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 2)
      (g := fun i : ℕ ↦ 1 + (PowerSeries.X : R⟦X⟧) ^ (i + 1)) fun d ↦
        ⟨d, fun i hi ↦ by rw [add_sub_cancel_left]; exact pow_dvd_pow _ (by omega)⟩
    rw [Finset.prod_range_succ, Finset.prod_range_one] at hp
    have h0 : (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * n + 0 + 1))) =
        ∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1)) :=
      tprod_congr fun n ↦ by congr 2
    have h1 : (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1 + 1))) =
        ∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * (n + 1))) :=
      tprod_congr fun n ↦ by congr 2
    rw [hp, h0, h1]
  have hsplit5 := tprod_one_add_X_pow_split_five R (NeZero.ne 2) 1
  rw [show 5 * 2 = 10 from rfl, show 2 + 1 = 3 from rfl, show 2 * 2 + 1 = 5 from rfl,
    show 3 * 2 + 1 = 7 from rfl, show 4 * 2 + 1 = 9 from rfl] at hsplit5
  have hP1 : (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) *
      (eulerProd R 1 * eulerProd R 4) = eulerProd R 2 ^ 2 := by
    have hp1 := tprod_one_add_X_pow_mul_eulerProd R one_ne_zero
    have hp2 := tprod_one_add_X_pow_mul_eulerProd R (NeZero.ne 2)
    simp only [one_mul, mul_one] at hp1
    rw [show (2 : ℕ) * 2 = 4 from rfl] at hp2
    calc
      (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) * (eulerProd R 1 * eulerProd R 4)
        = (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) *
            ((∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * (n + 1)))) * eulerProd R 2) *
            eulerProd R 1 := by rw [hp2]; ring
      _ = ((∏' i : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (i + 1))) * eulerProd R 1) *
            eulerProd R 2 := by rw [hsplit2]; ring
      _ = eulerProd R 2 ^ 2 := by rw [hp1]; ring
  have hP5 : (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (10 * n + 5))) *
      (eulerProd R 5 * eulerProd R 20) = eulerProd R 10 ^ 2 := by
    have hmul := congrArg (PowerSeries.expand 5 (NeZero.ne 5)) hP1
    have hmulti : Multipliable fun n : ℕ ↦ 1 + (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1) :=
      (PowerSeries.multipliable_one_add_mul_pow (PowerSeries.X : R⟦X⟧)
        (by simp : PowerSeries.constantCoeff ((PowerSeries.X : R⟦X⟧) ^ 2) = 0)).congr
        fun n ↦ by rw [← pow_mul, ← pow_succ']
    have hexp : PowerSeries.expand 5 (NeZero.ne 5)
          (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) =
        ∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (10 * n + 5)) := by
      rw [PowerSeries.expand_tprod hmulti 5 (NeZero.ne 5)]
      refine tprod_congr fun n ↦ ?_
      rw [map_add, map_one, map_pow, PowerSeries.expand_X, ← pow_mul,
        show 5 * (2 * n + 1) = 10 * n + 5 by ring]
    rw [map_mul, map_mul, map_pow, hexp, expand_eulerProd, expand_eulerProd,
      expand_eulerProd] at hmul
    rw [show 5 * 1 = 5 from rfl, show 5 * 4 = 20 from rfl, show 5 * 2 = 10 from rfl] at hmul
    exact hmul
  have hθ_19 := ramanujanTheta_X_pow_eq_tprod R one_ne_zero (NeZero.ne 9)
  rw [pow_one, show (1 : ℕ) + 9 = 10 from rfl] at hθ_19
  have hθ_37 := ramanujanTheta_X_pow_eq_tprod R (NeZero.ne 3) (NeZero.ne 7)
  rw [show (3 : ℕ) + 7 = 10 from rfl] at hθ_37
  refine ((isUnit_eulerProd R (NeZero.ne 10)).pow 2).mul_right_cancel ?_
  calc
    ramanujanTheta (PowerSeries.X : R⟦X⟧) (PowerSeries.X ^ 9) *
        ramanujanTheta ((PowerSeries.X : R⟦X⟧) ^ 3) (PowerSeries.X ^ 7) *
        (eulerProd R 1 * eulerProd R 4) * eulerProd R 10 ^ 2
      = (ramanujanTheta (PowerSeries.X : R⟦X⟧) (PowerSeries.X ^ 9) *
          ramanujanTheta ((PowerSeries.X : R⟦X⟧) ^ 3) (PowerSeries.X ^ 7) *
          (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (10 * n + 5)))) *
          (eulerProd R 1 * eulerProd R 4) * (eulerProd R 5 * eulerProd R 20) := by
          rw [← hP5]; ring
    _ = ((∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) *
            (eulerProd R 1 * eulerProd R 4)) *
          eulerProd R 10 ^ 2 * (eulerProd R 5 * eulerProd R 20) := by
          rw [hθ_19, hθ_37, hsplit5]; ring
    _ = eulerProd R 2 ^ 2 * eulerProd R 5 * eulerProd R 20 * eulerProd R 10 ^ 2 := by
          rw [hP1]; ring

/-- Five-coset identity `φ(X)^2 - φ(X^5)^2 = 4 X f(X, X^9) f(X^3, X^7)`. -/
theorem ramanujanPhi_sq_sub_expand_five (R : Type*) [CommRing R] :
    PowerSeries.ramanujanPhi R ^ 2 -
        PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.ramanujanPhi R) ^ 2 =
      4 * PowerSeries.X *
        ramanujanTheta (PowerSeries.X : R⟦X⟧) (PowerSeries.X ^ 9) *
        ramanujanTheta ((PowerSeries.X : R⟦X⟧) ^ 3) (PowerSeries.X ^ 7) := by
  have hint :
      PowerSeries.ramanujanPhi ℤ ^ 2 -
          PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.ramanujanPhi ℤ) ^ 2 =
        4 * PowerSeries.X *
          ramanujanTheta (PowerSeries.X : ℤ⟦X⟧) (PowerSeries.X ^ 9) *
          ramanujanTheta ((PowerSeries.X : ℤ⟦X⟧) ^ 3) (PowerSeries.X ^ 7) := by
    let F : ℤ × ℤ → ℤ⟦X⟧ := fun p ↦ (PowerSeries.X : ℤ⟦X⟧) ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)
    let Tθ : ℤ⟦X⟧ := PowerSeries.X *
      ramanujanTheta (PowerSeries.X : ℤ⟦X⟧) (PowerSeries.X ^ 9) *
      ramanujanTheta ((PowerSeries.X : ℤ⟦X⟧) ^ 3) (PowerSeries.X ^ 7)
    have hLHS : HasSum F (PowerSeries.ramanujanPhi ℤ ^ 2) := by
      have hs := hasSum_mul_X_pow_of_cutoff (c := fun _ : ℤ ↦ (1 : ℤ))
        (d := fun _ : ℤ ↦ (1 : ℤ))
        (ea := fun x : ℤ ↦ x.natAbs ^ 2) (eb := fun y : ℤ ↦ y.natAbs ^ 2)
        (by simpa using PowerSeries.hasSum_ramanujanPhi (R := ℤ))
        (by simpa using PowerSeries.hasSum_ramanujanPhi (R := ℤ))
        (by simpa only [one_mul] using cutoff_natAbs_sq one_ne_zero)
        (by simpa only [one_mul] using cutoff_natAbs_sq one_ne_zero)
      rw [sq]; refine hs.congr_fun fun p ↦ ?_; dsimp only [F]; rw [one_mul, one_smul]
    let eB : Fin 5 × (ℤ × ℤ) ≃ ℤ × ℤ :=
      { toFun := fun ⟨r, a, b⟩ ↦ match r with
          | 0 => (2 * a + b, a - 2 * b)
          | 1 => (a - 2 * b, -(2 * a + b - 1))
          | 2 => (-(2 * a + b - 1), -(a - 2 * b))
          | 3 => (2 * a + b - 1, a - 2 * b)
          | 4 => (-(a - 2 * b), 2 * a + b - 1)
        invFun := fun (x, y) ↦
          if (2 * x + y) % 5 = 0 then (0, (2 * x + y) / 5, (x - 2 * y) / 5)
          else if (2 * x + y) % 5 = 1 then (1, (x - 2 * y + 2) / 5, -(2 * x + y - 1) / 5)
          else if (2 * x + y) % 5 = 2 then (2, -(2 * x + y - 2) / 5, -(x - 2 * y - 1) / 5)
          else if (2 * x + y) % 5 = 3 then (3, (2 * x + y + 2) / 5, (x - 2 * y + 1) / 5)
          else (4, -(x - 2 * y - 2) / 5, (2 * x + y + 1) / 5)
        left_inv := fun ⟨r, a, b⟩ ↦ by
          fin_cases r <;> dsimp only <;> split_ifs <;>
            first | omega | (ext <;> dsimp only <;> omega)
        right_inv := fun (x, y) ↦ by
          dsimp only; split_ifs <;> ext <;> dsimp only <;> omega }
    have h0 : HasSum (fun q ↦ F (eB (0, q)))
        (PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.ramanujanPhi ℤ) ^ 2) := by
      have hs := hasSum_mul_X_pow_of_cutoff (c := fun _ : ℤ ↦ (1 : ℤ))
        (d := fun _ : ℤ ↦ (1 : ℤ))
        (ea := fun m : ℤ ↦ 5 * m.natAbs ^ 2) (eb := fun n : ℤ ↦ 5 * n.natAbs ^ 2)
        (by simpa using hasSum_expand_ramanujanPhi (NeZero.ne 5))
        (by simpa using hasSum_expand_ramanujanPhi (NeZero.ne 5))
        (cutoff_natAbs_sq (NeZero.ne 5)) (cutoff_natAbs_sq (NeZero.ne 5))
      rw [sq]; refine hs.congr_fun fun q ↦ ?_; dsimp only [eB, Equiv.coe_fn_mk, F]
      rw [one_mul, one_smul]; congr 1; zify; rw [sq_abs, sq_abs, sq_abs, sq_abs]; ring
    have hθ : HasSum (fun q : ℤ × ℤ ↦
        (PowerSeries.X : ℤ⟦X⟧) ^ (1 +
          Int.toNat ((1 * (q.1 * (q.1 + 1)) + 9 * (q.1 * (q.1 - 1))) / 2) +
          Int.toNat ((3 * (q.2 * (q.2 + 1)) + 7 * (q.2 * (q.2 - 1))) / 2))) Tθ := by
      have hs := (hasSum_mul_X_pow_of_cutoff (c := fun _ : ℤ ↦ (1 : ℤ))
        (d := fun _ : ℤ ↦ (1 : ℤ))
        (ea := fun a : ℤ ↦
          Int.toNat ((((1 : ℕ) : ℤ) * (a * (a + 1)) + ((9 : ℕ) : ℤ) * (a * (a - 1))) / 2))
        (eb := fun b : ℤ ↦
          Int.toNat ((((3 : ℕ) : ℤ) * (b * (b + 1)) + ((7 : ℕ) : ℤ) * (b * (b - 1))) / 2))
        (by simpa using hasSum_ramanujanTheta_X_pow ℤ one_ne_zero (NeZero.ne 9))
        (by simpa using hasSum_ramanujanTheta_X_pow ℤ (NeZero.ne 3) (NeZero.ne 7))
        (cutoff_theta_X_pow one_ne_zero (NeZero.ne 9))
        (cutoff_theta_X_pow (NeZero.ne 3) (NeZero.ne 7))).mul_left PowerSeries.X
      simp only [Nat.cast_one, Nat.cast_ofNat] at hs
      rw [← mul_assoc] at hs
      refine hs.congr_fun fun q ↦ ?_
      rw [show (1 : ℤ) * 1 = 1 from rfl, one_smul, add_assoc, pow_add, pow_add, pow_one]
    have hcoset : ∀ r : Fin 5, r ≠ 0 →
        (∀ a b : ℤ, (eB (r, a, b)).1.natAbs ^ 2 + (eB (r, a, b)).2.natAbs ^ 2 =
          1 + Int.toNat ((1 * (a * (a + 1)) + 9 * (a * (a - 1))) / 2) +
            Int.toNat ((3 * (b * (b + 1)) + 7 * (b * (b - 1))) / 2)) := by
      intro r hr a b
      have hnA : 0 ≤ (1 * (a * (a + 1)) + 9 * (a * (a - 1))) / 2 :=
        Int.ediv_nonneg (by rcases le_or_gt a 0 with ha | ha <;> nlinarith) (by decide)
      have hnB : 0 ≤ (3 * (b * (b + 1)) + 7 * (b * (b - 1))) / 2 :=
        Int.ediv_nonneg (by rcases le_or_gt b 0 with hb | hb <;> nlinarith) (by decide)
      have hdA : 2 * ((1 * (a * (a + 1)) + 9 * (a * (a - 1))) / 2) = 10 * a ^ 2 - 8 * a := by
        rw [show 1 * (a * (a + 1)) + 9 * (a * (a - 1)) = 2 * (5 * a ^ 2 - 4 * a) by ring,
          Int.mul_ediv_cancel_left _ (by decide)]; ring
      have hdB : 2 * ((3 * (b * (b + 1)) + 7 * (b * (b - 1))) / 2) = 10 * b ^ 2 - 4 * b := by
        rw [show 3 * (b * (b + 1)) + 7 * (b * (b - 1)) = 2 * (5 * b ^ 2 - 2 * b) by ring,
          Int.mul_ediv_cancel_left _ (by decide)]; ring
      fin_cases r
      · exact absurd rfl hr
      all_goals
        dsimp only [eB, Equiv.coe_fn_mk]; zify
        rw [Int.toNat_of_nonneg hnA, Int.toNat_of_nonneg hnB, sq_abs, sq_abs]; nlinarith
    have h1 : HasSum (fun q ↦ F (eB (1, q))) Tθ :=
      hθ.congr_fun fun q ↦ by dsimp only [F]; rw [hcoset 1 (by decide) q.1 q.2]
    have h2 : HasSum (fun q ↦ F (eB (2, q))) Tθ :=
      hθ.congr_fun fun q ↦ by dsimp only [F]; rw [hcoset 2 (by decide) q.1 q.2]
    have h3 : HasSum (fun q ↦ F (eB (3, q))) Tθ :=
      hθ.congr_fun fun q ↦ by dsimp only [F]; rw [hcoset 3 (by decide) q.1 q.2]
    have h4 : HasSum (fun q ↦ F (eB (4, q))) Tθ :=
      hθ.congr_fun fun q ↦ by dsimp only [F]; rw [hcoset 4 (by decide) q.1 q.2]
    have hRHS := hasSum_fin5_equiv eB h0 h1 h2 h3 h4
    rw [hLHS.unique hRHS]; dsimp only [Tθ]; ring
  have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hint
  simp only [map_sub, map_mul, map_pow, map_ofNat, map_ramanujanPhi, map_ramanujanTheta,
    PowerSeries.map_X, PowerSeries.map_expand] at hmap
  exact hmap

/-- Infinite-product evaluation `f(X, X^4) * f(X^2, X^3) * (f_1 * f_{10}) = f_2 * f_5^3`. -/
theorem ramanujanTheta_one_four_mul_two_three (R : Type*) [CommRing R] :
    ramanujanTheta (PowerSeries.X : R⟦X⟧) (PowerSeries.X ^ 4) *
        ramanujanTheta ((PowerSeries.X : R⟦X⟧) ^ 2) (PowerSeries.X ^ 3) *
        (eulerProd R 1 * eulerProd R 10) =
      eulerProd R 2 * eulerProd R 5 ^ 3 := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hsplit5 := tprod_one_add_X_pow_split_five R one_ne_zero 1
  simp only [mul_one, one_mul] at hsplit5
  rw [show (1 : ℕ) + 1 = 2 from rfl, show (2 : ℕ) + 1 = 3 from rfl,
    show (3 : ℕ) + 1 = 4 from rfl] at hsplit5
  have h5 : (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (5 * n + (4 + 1)))) =
      ∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (5 * (n + 1))) := tprod_congr fun n ↦ by congr 2
  rw [h5] at hsplit5
  have hθ_14 := ramanujanTheta_X_pow_eq_tprod R one_ne_zero (NeZero.ne 4)
  rw [pow_one, show (1 : ℕ) + 4 = 5 from rfl] at hθ_14
  have hθ_23 := ramanujanTheta_X_pow_eq_tprod R (NeZero.ne 2) (NeZero.ne 3)
  rw [show (2 : ℕ) + 3 = 5 from rfl] at hθ_23
  have hp1 := tprod_one_add_X_pow_mul_eulerProd R one_ne_zero
  have hp5 := tprod_one_add_X_pow_mul_eulerProd R (NeZero.ne 5)
  simp only [one_mul, mul_one] at hp1
  rw [show (2 : ℕ) * 5 = 10 from rfl] at hp5
  calc
    ramanujanTheta (PowerSeries.X : R⟦X⟧) (PowerSeries.X ^ 4) *
        ramanujanTheta ((PowerSeries.X : R⟦X⟧) ^ 2) (PowerSeries.X ^ 3) *
        (eulerProd R 1 * eulerProd R 10)
      = ramanujanTheta (PowerSeries.X : R⟦X⟧) (PowerSeries.X ^ 4) *
          ramanujanTheta ((PowerSeries.X : R⟦X⟧) ^ 2) (PowerSeries.X ^ 3) *
          eulerProd R 1 * ((∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (5 * (n + 1)))) *
            eulerProd R 5) := by rw [hp5]; ring
    _ = ((∏' i : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (i + 1))) * eulerProd R 1) *
          eulerProd R 5 ^ 3 := by rw [hθ_14, hθ_23, hsplit5]; ring
    _ = eulerProd R 2 * eulerProd R 5 ^ 3 := by rw [hp1]

/-- Five-coset identity `ψ(X)^2 - X ψ(X^5)^2 = f(X, X^4) f(X^2, X^3)`. -/
theorem ramanujanPsi_sq_sub_X_mul_expand_five (R : Type*) [CommRing R] :
    PowerSeries.ramanujanPsi R ^ 2 -
        PowerSeries.X * PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.ramanujanPsi R) ^ 2 =
      ramanujanTheta (PowerSeries.X : R⟦X⟧) (PowerSeries.X ^ 4) *
        ramanujanTheta ((PowerSeries.X : R⟦X⟧) ^ 2) (PowerSeries.X ^ 3) := by
  have hint :
      PowerSeries.ramanujanPsi ℤ ^ 2 -
          PowerSeries.X * PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.ramanujanPsi ℤ) ^ 2 =
        ramanujanTheta (PowerSeries.X : ℤ⟦X⟧) (PowerSeries.X ^ 4) *
          ramanujanTheta ((PowerSeries.X : ℤ⟦X⟧) ^ 2) (PowerSeries.X ^ 3) := by
    let ea : ℤ → ℕ := fun x ↦ (x * (x + 1) / 2).toNat
    let F : ℤ × ℤ → ℤ⟦X⟧ := fun p ↦ (PowerSeries.X : ℤ⟦X⟧) ^ (ea p.1 + ea p.2)
    let Tθ : ℤ⟦X⟧ := ramanujanTheta (PowerSeries.X : ℤ⟦X⟧) (PowerSeries.X ^ 4) *
      ramanujanTheta ((PowerSeries.X : ℤ⟦X⟧) ^ 2) (PowerSeries.X ^ 3)
    have hLHS : HasSum F (4 * PowerSeries.ramanujanPsi ℤ ^ 2) := by
      have hs := hasSum_mul_X_pow_of_cutoff (c := fun _ : ℤ ↦ (1 : ℤ))
        (d := fun _ : ℤ ↦ (1 : ℤ)) (ea := ea) (eb := ea)
        (by simpa using hasSum_two_mul_ramanujanPsi)
        (by simpa using hasSum_two_mul_ramanujanPsi)
        (by simpa only [one_mul] using cutoff_tri_int one_ne_zero)
        (by simpa only [one_mul] using cutoff_tri_int one_ne_zero)
      rw [show 4 * PowerSeries.ramanujanPsi ℤ ^ 2 =
        (2 * PowerSeries.ramanujanPsi ℤ) * (2 * PowerSeries.ramanujanPsi ℤ) by ring]
      refine hs.congr_fun fun p ↦ ?_; dsimp only [F]; rw [one_mul, one_smul]
    let eC : Fin 5 × (ℤ × ℤ) ≃ ℤ × ℤ :=
      { toFun := fun ⟨r, a, b⟩ ↦ match r with
          | 0 => (-2 * a + b, -a - 2 * b)
          | 1 => (2 * a - b, a + 2 * b + 1)
          | 2 => (2 * a - b - 1, a + 2 * b - 1)
          | 3 => (a + 2 * b - 1, -2 * a + b)
          | 4 => (-a - 2 * b, 2 * a - b - 1)
        invFun := fun (x, y) ↦
          if (2 * x + y) % 5 = 0 then (0, -(2 * x + y) / 5, (x - 2 * y) / 5)
          else if (2 * x + y) % 5 = 1 then (1, (2 * x + y - 1) / 5, -(x - 2 * y + 2) / 5)
          else if (2 * x + y) % 5 = 2 then (2, (2 * x + y + 3) / 5, -(x - 2 * y - 1) / 5)
          else if (2 * x + y) % 5 = 3 then (3, (x - 2 * y + 1) / 5, (2 * x + y + 2) / 5)
          else (4, -(x - 2 * y - 2) / 5, -(2 * x + y + 1) / 5)
        left_inv := fun ⟨r, a, b⟩ ↦ by
          fin_cases r <;> dsimp only <;> split_ifs <;>
            first | omega | (ext <;> dsimp only <;> omega)
        right_inv := fun (x, y) ↦ by
          dsimp only; split_ifs <;> ext <;> dsimp only <;> omega }
    have h1 : HasSum (fun q ↦ F (eC (1, q)))
        (4 * (PowerSeries.X *
          PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.ramanujanPsi ℤ) ^ 2)) := by
      have hs := (hasSum_mul_X_pow_of_cutoff (c := fun _ : ℤ ↦ (1 : ℤ))
        (d := fun _ : ℤ ↦ (1 : ℤ))
        (ea := fun m : ℤ ↦ 5 * (m * (m + 1) / 2).toNat)
        (eb := fun n : ℤ ↦ 5 * (n * (n + 1) / 2).toNat)
        (by simpa using hasSum_two_mul_expand_ramanujanPsi (NeZero.ne 5))
        (by simpa using hasSum_two_mul_expand_ramanujanPsi (NeZero.ne 5))
        (cutoff_tri_int (NeZero.ne 5)) (cutoff_tri_int (NeZero.ne 5))).mul_left PowerSeries.X
      rw [show 4 * (PowerSeries.X *
          PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.ramanujanPsi ℤ) ^ 2) =
        PowerSeries.X *
          ((2 * PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.ramanujanPsi ℤ)) *
            (2 * PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.ramanujanPsi ℤ))) by ring]
      refine hs.congr_fun fun q ↦ ?_
      dsimp only [eC, Equiv.coe_fn_mk, F]; rw [one_mul, one_smul, ← pow_succ']; congr 1
      have hA := two_mul_tri_int (2 * q.1 - q.2); have hB := two_mul_tri_int (q.1 + 2 * q.2 + 1)
      have hC := two_mul_tri_int q.1; have hD := two_mul_tri_int q.2
      zify [ea]
      rw [Int.toNat_of_nonneg (tri_int_nonneg _), Int.toNat_of_nonneg (tri_int_nonneg _),
        Int.toNat_of_nonneg (tri_int_nonneg _), Int.toNat_of_nonneg (tri_int_nonneg _)]
      nlinarith
    have hθ : HasSum (fun q : ℤ × ℤ ↦
        (PowerSeries.X : ℤ⟦X⟧) ^ (
          Int.toNat ((1 * (q.1 * (q.1 + 1)) + 4 * (q.1 * (q.1 - 1))) / 2) +
          Int.toNat ((2 * (q.2 * (q.2 + 1)) + 3 * (q.2 * (q.2 - 1))) / 2))) Tθ := by
      have hs := hasSum_mul_X_pow_of_cutoff (c := fun _ : ℤ ↦ (1 : ℤ))
        (d := fun _ : ℤ ↦ (1 : ℤ))
        (ea := fun a : ℤ ↦
          Int.toNat ((((1 : ℕ) : ℤ) * (a * (a + 1)) + ((4 : ℕ) : ℤ) * (a * (a - 1))) / 2))
        (eb := fun b : ℤ ↦
          Int.toNat ((((2 : ℕ) : ℤ) * (b * (b + 1)) + ((3 : ℕ) : ℤ) * (b * (b - 1))) / 2))
        (by simpa using hasSum_ramanujanTheta_X_pow ℤ one_ne_zero (NeZero.ne 4))
        (by simpa using hasSum_ramanujanTheta_X_pow ℤ (NeZero.ne 2) (NeZero.ne 3))
        (cutoff_theta_X_pow one_ne_zero (NeZero.ne 4))
        (cutoff_theta_X_pow (NeZero.ne 2) (NeZero.ne 3))
      simp only [Nat.cast_one, Nat.cast_ofNat] at hs
      refine hs.congr_fun fun q ↦ ?_; rw [show (1 : ℤ) * 1 = 1 from rfl, one_smul]
    have hcoset : ∀ r : Fin 5, r ≠ 1 →
        (∀ a b : ℤ, ea (eC (r, a, b)).1 + ea (eC (r, a, b)).2 =
          Int.toNat ((1 * (a * (a + 1)) + 4 * (a * (a - 1))) / 2) +
          Int.toNat ((2 * (b * (b + 1)) + 3 * (b * (b - 1))) / 2)) := by
      intro r hr a b
      have hnA : 0 ≤ (1 * (a * (a + 1)) + 4 * (a * (a - 1))) / 2 :=
        Int.ediv_nonneg (by rcases le_or_gt a 0 with ha | ha <;> nlinarith) (by decide)
      have hnB : 0 ≤ (2 * (b * (b + 1)) + 3 * (b * (b - 1))) / 2 :=
        Int.ediv_nonneg (by rcases le_or_gt b 0 with hb | hb <;> nlinarith) (by decide)
      have hdA : 2 * ((1 * (a * (a + 1)) + 4 * (a * (a - 1))) / 2) = 5 * a ^ 2 - 3 * a := by
        have h : (2 : ℤ) ∣ 5 * a ^ 2 - 3 * a := by
          rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨10 * k ^ 2 - 3 * k, by ring⟩
          · exact ⟨10 * k ^ 2 + 7 * k + 1, by ring⟩
        rw [show 1 * (a * (a + 1)) + 4 * (a * (a - 1)) = 5 * a ^ 2 - 3 * a by ring,
          Int.mul_ediv_cancel' h]
      have hdB : 2 * ((2 * (b * (b + 1)) + 3 * (b * (b - 1))) / 2) = 5 * b ^ 2 - b := by
        have h : (2 : ℤ) ∣ 5 * b ^ 2 - b := by
          rcases Int.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨10 * k ^ 2 - k, by ring⟩
          · exact ⟨10 * k ^ 2 + 9 * k + 2, by ring⟩
        rw [show 2 * (b * (b + 1)) + 3 * (b * (b - 1)) = 5 * b ^ 2 - b by ring,
          Int.mul_ediv_cancel' h]
      have h1 := two_mul_tri_int (eC (r, a, b)).1
      have h2 := two_mul_tri_int (eC (r, a, b)).2
      have hn1 := tri_int_nonneg (eC (r, a, b)).1
      have hn2 := tri_int_nonneg (eC (r, a, b)).2
      fin_cases r <;> first
        | exact absurd rfl hr
        | (dsimp only [eC, Equiv.coe_fn_mk] at h1 h2 hn1 hn2 ⊢
           zify [ea]
           rw [Int.toNat_of_nonneg hn1, Int.toNat_of_nonneg hn2,
             Int.toNat_of_nonneg hnA, Int.toNat_of_nonneg hnB]
           nlinarith)
    have h0 : HasSum (fun q ↦ F (eC (0, q))) Tθ :=
      hθ.congr_fun fun q ↦ by dsimp only [F]; rw [hcoset 0 (by decide) q.1 q.2]
    have h2 : HasSum (fun q ↦ F (eC (2, q))) Tθ :=
      hθ.congr_fun fun q ↦ by dsimp only [F]; rw [hcoset 2 (by decide) q.1 q.2]
    have h3 : HasSum (fun q ↦ F (eC (3, q))) Tθ :=
      hθ.congr_fun fun q ↦ by dsimp only [F]; rw [hcoset 3 (by decide) q.1 q.2]
    have h4 : HasSum (fun q ↦ F (eC (4, q))) Tθ :=
      hθ.congr_fun fun q ↦ by dsimp only [F]; rw [hcoset 4 (by decide) q.1 q.2]
    have hRHS := hasSum_fin5_equiv eC h0 h1 h2 h3 h4
    have heq : (4 : ℤ⟦X⟧) * (PowerSeries.ramanujanPsi ℤ ^ 2 -
        PowerSeries.X * PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.ramanujanPsi ℤ) ^ 2) =
        (4 : ℤ⟦X⟧) * Tθ := by rw [mul_sub, hLHS.unique hRHS]; ring
    exact mul_left_cancel₀ (int_cast_powerSeries_ne_zero (by decide : (4 : ℤ) ≠ 0)) heq
  have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hint
  simp only [map_sub, map_mul, map_pow, map_ramanujanPsi, map_ramanujanTheta,
    PowerSeries.map_X, PowerSeries.map_expand] at hmap
  exact hmap

end FiveCosets

/-! ### 4. Two-Dissection of $f_5 / f_1$ (`\eqref{t4}`) -/

section EqT4

private theorem ramanujanPhi_mul_expand_two_ramanujanPsi (R : Type*) [CommRing R] :
    PowerSeries.ramanujanPhi R *
        PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.ramanujanPsi R) =
      PowerSeries.ramanujanPsi R ^ 2 := by
  have u1 := (isUnit_eulerProd R one_ne_zero).pow 2
  have u2 := isUnit_eulerProd R (NeZero.ne 2)
  have u4 := (isUnit_eulerProd R (NeZero.ne 4)).pow 2
  refine ((u1.mul u4).mul u2).mul_right_cancel ?_
  have hphi := ramanujanPhi_mul_eulerProd R
  have hpsi1 := ramanujanPsi_mul_eulerProd R
  have hpsi2 := expand_ramanujanPsi_mul_eulerProd R (NeZero.ne 2)
  norm_num only at hpsi2
  calc
    PowerSeries.ramanujanPhi R *
        PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.ramanujanPsi R) *
        (eulerProd R 1 ^ 2 * eulerProd R 4 ^ 2 * eulerProd R 2)
      = (PowerSeries.ramanujanPhi R * eulerProd R 1 ^ 2 * eulerProd R 4 ^ 2) *
          (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.ramanujanPsi R) * eulerProd R 2) := by
          ring
    _ = eulerProd R 2 ^ 5 * eulerProd R 4 ^ 2 := by rw [hphi, hpsi2]
    _ = (PowerSeries.ramanujanPsi R * eulerProd R 1) ^ 2 * (eulerProd R 2 * eulerProd R 4 ^ 2) := by
          rw [hpsi1]; ring
    _ = PowerSeries.ramanujanPsi R ^ 2 *
          (eulerProd R 1 ^ 2 * eulerProd R 4 ^ 2 * eulerProd R 2) := by ring

/-- Cleared-denominator $2$-dissection identity for $f_5 / f_1$:
`f_5 * (f_2^3 * f_8 * f_{20} * f_{40}) =`
`f_1 * (f_2 * f_8^2 * f_{20}^3 + X * f_4^3 * f_{10} * f_{40}^2)`. -/
theorem two_dissection_eulerProd_five_div_one_mul (R : Type*) [CommRing R] :
    eulerProd R 5 * (eulerProd R 2 ^ 3 * eulerProd R 8 * eulerProd R 20 * eulerProd R 40) =
      eulerProd R 1 *
        (eulerProd R 2 * eulerProd R 8 ^ 2 * eulerProd R 20 ^ 3 +
          PowerSeries.X * (eulerProd R 4 ^ 3 * eulerProd R 10 * eulerProd R 40 ^ 2)) := by
  have hint :
      eulerProd ℤ 5 * (eulerProd ℤ 2 ^ 3 * eulerProd ℤ 8 * eulerProd ℤ 20 * eulerProd ℤ 40) =
        eulerProd ℤ 1 *
          (eulerProd ℤ 2 * eulerProd ℤ 8 ^ 2 * eulerProd ℤ 20 ^ 3 +
            PowerSeries.X * (eulerProd ℤ 4 ^ 3 * eulerProd ℤ 10 * eulerProd ℤ 40 ^ 2)) := by
    let F : ℤ⟦X⟧ := ramanujanTheta (PowerSeries.X : ℤ⟦X⟧) (PowerSeries.X ^ 9) *
      ramanujanTheta ((PowerSeries.X : ℤ⟦X⟧) ^ 3) (PowerSeries.X ^ 7)
    let G : ℤ⟦X⟧ := ramanujanTheta (PowerSeries.X : ℤ⟦X⟧) (PowerSeries.X ^ 4) *
      ramanujanTheta ((PowerSeries.X : ℤ⟦X⟧) ^ 2) (PowerSeries.X ^ 3)
    have hB := ramanujanPhi_sq_sub_expand_five ℤ
    have hC := ramanujanPsi_sq_sub_X_mul_expand_five ℤ
    have hphi := PowerSeries.ramanujanPhi_eq_expand_four_add (R := ℤ)
    have hphi5 := congrArg (PowerSeries.expand 5 (NeZero.ne 5)) hphi
    simp only [map_add, map_nsmul, map_mul, PowerSeries.expand_X, expand_expand] at hphi5
    norm_num only at hphi5
    have hB4 := congrArg (PowerSeries.expand 4 (NeZero.ne 4)) hB
    simp only [map_sub, map_mul, map_pow, map_ofNat, PowerSeries.expand_X, expand_expand] at hB4
    norm_num only at hB4
    have hC4 := congrArg (PowerSeries.expand 4 (NeZero.ne 4)) hC
    simp only [map_sub, map_mul, map_pow, PowerSeries.expand_X, expand_expand] at hC4
    norm_num only at hC4
    have hC8 := congrArg (PowerSeries.expand 8 (NeZero.ne 8)) hC
    simp only [map_sub, map_mul, map_pow, PowerSeries.expand_X, expand_expand] at hC8
    norm_num only at hC8
    have hpp4 := congrArg (PowerSeries.expand 4 (NeZero.ne 4))
      (ramanujanPhi_mul_expand_two_ramanujanPsi ℤ)
    simp only [map_mul, map_pow, expand_expand] at hpp4
    norm_num only at hpp4
    have hpp20 := congrArg (PowerSeries.expand 20 (NeZero.ne 20))
      (ramanujanPhi_mul_expand_two_ramanujanPsi ℤ)
    simp only [map_mul, map_pow, expand_expand] at hpp20
    norm_num only at hpp20
    have h4X : (4 : ℤ⟦X⟧) * PowerSeries.X * F =
        (4 : ℤ⟦X⟧) * PowerSeries.X *
          (PowerSeries.X ^ 3 * PowerSeries.expand 4 (NeZero.ne 4) F +
            PowerSeries.expand 4 (NeZero.ne 4) G +
            PowerSeries.X * PowerSeries.expand 8 (NeZero.ne 8) G) := by
      have h1 : PowerSeries.ramanujanPhi ℤ ^ 2 -
            PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.ramanujanPhi ℤ) ^ 2 =
          (PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPhi ℤ) ^ 2 -
            PowerSeries.expand 20 (NeZero.ne 20) (PowerSeries.ramanujanPhi ℤ) ^ 2) +
          4 * PowerSeries.X *
            (PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPhi ℤ) *
              PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPsi ℤ) -
            PowerSeries.X ^ 4 *
              PowerSeries.expand 20 (NeZero.ne 20) (PowerSeries.ramanujanPhi ℤ) *
              PowerSeries.expand 40 (NeZero.ne 40) (PowerSeries.ramanujanPsi ℤ)) +
          4 * PowerSeries.X ^ 2 *
            (PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPsi ℤ) ^ 2 -
            PowerSeries.X ^ 8 *
              PowerSeries.expand 40 (NeZero.ne 40) (PowerSeries.ramanujanPsi ℤ) ^ 2) := by
        conv_lhs => rw [hphi5]; lhs; rw [hphi]
        rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring
      have h2 : PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPhi ℤ) *
            PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPsi ℤ) -
          PowerSeries.X ^ 4 *
            PowerSeries.expand 20 (NeZero.ne 20) (PowerSeries.ramanujanPhi ℤ) *
            PowerSeries.expand 40 (NeZero.ne 40) (PowerSeries.ramanujanPsi ℤ) =
          PowerSeries.expand 4 (NeZero.ne 4) G := by
        dsimp only [G]; rw [hpp4, mul_assoc, hpp20, map_mul, ← hC4]
      have h3 : PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPsi ℤ) ^ 2 -
          PowerSeries.X ^ 8 *
            PowerSeries.expand 40 (NeZero.ne 40) (PowerSeries.ramanujanPsi ℤ) ^ 2 =
          PowerSeries.expand 8 (NeZero.ne 8) G := by
        dsimp only [G]; rw [map_mul, ← hC8]
      calc
        4 * PowerSeries.X * F
          = PowerSeries.ramanujanPhi ℤ ^ 2 -
              PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.ramanujanPhi ℤ) ^ 2 := by
            dsimp only [F]; rw [hB]; ring
        _ = 4 * PowerSeries.X ^ 4 * PowerSeries.expand 4 (NeZero.ne 4) F +
              4 * PowerSeries.X * PowerSeries.expand 4 (NeZero.ne 4) G +
              4 * PowerSeries.X ^ 2 * PowerSeries.expand 8 (NeZero.ne 8) G := by
            have hF4 : PowerSeries.expand 4 (NeZero.ne 4) F =
                PowerSeries.expand 4 (NeZero.ne 4)
                    (ramanujanTheta (PowerSeries.X : ℤ⟦X⟧) (PowerSeries.X ^ 9)) *
                  PowerSeries.expand 4 (NeZero.ne 4)
                    (ramanujanTheta ((PowerSeries.X : ℤ⟦X⟧) ^ 3) (PowerSeries.X ^ 7)) :=
              map_mul _ _ _
            rw [h1, hB4, h2, h3, hF4]; ring
        _ = _ := by ring
    have hF : F = PowerSeries.X ^ 3 * PowerSeries.expand 4 (NeZero.ne 4) F +
        PowerSeries.expand 4 (NeZero.ne 4) G +
        PowerSeries.X * PowerSeries.expand 8 (NeZero.ne 8) G :=
      mul_left_cancel₀
        (mul_ne_zero (int_cast_powerSeries_ne_zero (by decide : (4 : ℤ) ≠ 0))
          PowerSeries.X_ne_zero) h4X
    have hF_split : F =
        PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.expand 2 (NeZero.ne 2) G) +
        PowerSeries.X * PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.X * PowerSeries.expand 2 (NeZero.ne 2) F +
            PowerSeries.expand 4 (NeZero.ne 4) G) := by
      conv_lhs => rw [hF]
      simp only [map_add, map_mul, PowerSeries.expand_X, expand_expand]
      norm_num only
      ring
    have hd0 : PowerSeries.dissect 2 0 F = PowerSeries.expand 2 (NeZero.ne 2) G :=
      PowerSeries.dissect_two_zero_of_eq hF_split
    have hd1 : PowerSeries.dissect 2 1 F =
        PowerSeries.X * PowerSeries.expand 2 (NeZero.ne 2) F +
          PowerSeries.expand 4 (NeZero.ne 4) G :=
      PowerSeries.dissect_two_one_of_eq hF_split
    have hΔ : F - PowerSeries.dissect 2 1 F =
        -(PowerSeries.X * PowerSeries.expand 2 (NeZero.ne 2) (F - PowerSeries.dissect 2 1 F)) := by
      have hex := PowerSeries.eq_expand_two_dissect_add F
      rw [hd0, expand_expand] at hex; norm_num only at hex
      rw [map_sub, mul_sub]
      calc
        F - PowerSeries.dissect 2 1 F
          = (PowerSeries.expand 4 (NeZero.ne 4) G +
                PowerSeries.X * PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.dissect 2 1 F)) -
              (PowerSeries.X * PowerSeries.expand 2 (NeZero.ne 2) F +
                PowerSeries.expand 4 (NeZero.ne 4) G) := by
            conv_lhs => lhs; rw [hex]
            conv_lhs => rhs; rw [hd1]
        _ = _ := by ring
    have hd1_eq : PowerSeries.dissect 2 1 F = F :=
      (sub_eq_zero.mp (eq_zero_of_eq_neg_X_mul_expand_two _ hΔ)).symm
    have hFG : F = PowerSeries.expand 4 (NeZero.ne 4) G +
        PowerSeries.X * PowerSeries.expand 2 (NeZero.ne 2) F := by
      have hex := PowerSeries.eq_expand_two_dissect_add F
      rw [hd0, hd1_eq, expand_expand] at hex; norm_num only at hex; exact hex
    have hA : F * (eulerProd ℤ 1 * eulerProd ℤ 4) =
        eulerProd ℤ 2 ^ 2 * eulerProd ℤ 5 * eulerProd ℤ 20 :=
      ramanujanTheta_one_nine_mul_three_seven ℤ
    have hA2 : PowerSeries.expand 2 (NeZero.ne 2) F * (eulerProd ℤ 2 * eulerProd ℤ 8) =
        eulerProd ℤ 4 ^ 2 * eulerProd ℤ 10 * eulerProd ℤ 40 := by
      have h := congrArg (PowerSeries.expand 2 (NeZero.ne 2)) hA
      simp only [map_mul, map_pow, expand_eulerProd] at h; norm_num only at h; exact h
    have hG4 : PowerSeries.expand 4 (NeZero.ne 4) G * (eulerProd ℤ 4 * eulerProd ℤ 40) =
        eulerProd ℤ 8 * eulerProd ℤ 20 ^ 3 := by
      have h := congrArg (PowerSeries.expand 4 (NeZero.ne 4))
        (ramanujanTheta_one_four_mul_two_three ℤ)
      simp only [map_mul, map_pow, expand_eulerProd] at h; norm_num only at h
      dsimp only [G]; rw [map_mul]; exact h
    have hmul := congrArg (· * (eulerProd ℤ 1 * eulerProd ℤ 2 * eulerProd ℤ 4 *
      eulerProd ℤ 8 * eulerProd ℤ 40)) hFG
    calc
      eulerProd ℤ 5 * (eulerProd ℤ 2 ^ 3 * eulerProd ℤ 8 * eulerProd ℤ 20 * eulerProd ℤ 40)
        = (F * (eulerProd ℤ 1 * eulerProd ℤ 4)) *
            (eulerProd ℤ 2 * eulerProd ℤ 8 * eulerProd ℤ 40) := by rw [hA]; ring
      _ = F * (eulerProd ℤ 1 * eulerProd ℤ 2 * eulerProd ℤ 4 * eulerProd ℤ 8 * eulerProd ℤ 40) := by
            ring
      _ = (PowerSeries.expand 4 (NeZero.ne 4) G +
            PowerSeries.X * PowerSeries.expand 2 (NeZero.ne 2) F) *
            (eulerProd ℤ 1 * eulerProd ℤ 2 * eulerProd ℤ 4 * eulerProd ℤ 8 * eulerProd ℤ 40) := hmul
      _ = eulerProd ℤ 1 *
            (eulerProd ℤ 2 * eulerProd ℤ 8 *
                (PowerSeries.expand 4 (NeZero.ne 4) G * (eulerProd ℤ 4 * eulerProd ℤ 40)) +
              PowerSeries.X * (eulerProd ℤ 4 * eulerProd ℤ 40 *
                (PowerSeries.expand 2 (NeZero.ne 2) F * (eulerProd ℤ 2 * eulerProd ℤ 8)))) := by
            ring
      _ = eulerProd ℤ 1 *
            (eulerProd ℤ 2 * eulerProd ℤ 8 ^ 2 * eulerProd ℤ 20 ^ 3 +
              PowerSeries.X * (eulerProd ℤ 4 ^ 3 * eulerProd ℤ 10 * eulerProd ℤ 40 ^ 2)) := by
            rw [hG4, hA2]; ring
  have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hint
  simp only [map_mul, map_add, map_pow, map_eulerProd, PowerSeries.map_X] at hmap
  exact hmap

/-- Two-dissection identity for $f_5 / f_1$:
`f_5 / f_1 = f_8 f_{20}^2 / (f_2^2 f_{40}) + X f_4^3 f_{10} f_{40} / (f_2^3 f_8 f_{20})`. -/
theorem two_dissection_eulerProd_five_div_one (R : Type*) [CommRing R] :
    eulerProd R 5 * Ring.inverse (eulerProd R 1) =
      eulerProd R 8 * eulerProd R 20 ^ 2 * Ring.inverse (eulerProd R 2 ^ 2 * eulerProd R 40) +
        PowerSeries.X *
          (eulerProd R 4 ^ 3 * eulerProd R 10 * eulerProd R 40 *
            Ring.inverse (eulerProd R 2 ^ 3 * eulerProd R 8 * eulerProd R 20)) := by
  have u1 := isUnit_eulerProd R one_ne_zero
  have u2 := isUnit_eulerProd R (NeZero.ne 2)
  have u8 := isUnit_eulerProd R (NeZero.ne 8)
  have u20 := isUnit_eulerProd R (NeZero.ne 20)
  have u40 := isUnit_eulerProd R (NeZero.ne 40)
  have uA : IsUnit (eulerProd R 2 ^ 2 * eulerProd R 40) := (u2.pow 2).mul u40
  have uB : IsUnit (eulerProd R 2 ^ 3 * eulerProd R 8 * eulerProd R 20) :=
    ((u2.pow 3).mul u8).mul u20
  have uall : IsUnit (eulerProd R 2 ^ 3 * eulerProd R 8 * eulerProd R 20 * eulerProd R 40) :=
    uB.mul u40
  symm
  refine eq_mul_ringInverse_of_mul_eq u1 (uall.mul_right_cancel ?_)
  calc
    (eulerProd R 8 * eulerProd R 20 ^ 2 * Ring.inverse (eulerProd R 2 ^ 2 * eulerProd R 40) +
        PowerSeries.X * (eulerProd R 4 ^ 3 * eulerProd R 10 * eulerProd R 40 *
          Ring.inverse (eulerProd R 2 ^ 3 * eulerProd R 8 * eulerProd R 20))) *
        eulerProd R 1 * (eulerProd R 2 ^ 3 * eulerProd R 8 * eulerProd R 20 * eulerProd R 40)
      = eulerProd R 1 *
          (eulerProd R 2 * eulerProd R 8 ^ 2 * eulerProd R 20 ^ 3 *
              ((eulerProd R 2 ^ 2 * eulerProd R 40) *
                Ring.inverse (eulerProd R 2 ^ 2 * eulerProd R 40)) +
            PowerSeries.X * (eulerProd R 4 ^ 3 * eulerProd R 10 * eulerProd R 40 ^ 2) *
              ((eulerProd R 2 ^ 3 * eulerProd R 8 * eulerProd R 20) *
                Ring.inverse (eulerProd R 2 ^ 3 * eulerProd R 8 * eulerProd R 20))) := by ring
    _ = eulerProd R 1 *
          (eulerProd R 2 * eulerProd R 8 ^ 2 * eulerProd R 20 ^ 3 +
            PowerSeries.X * (eulerProd R 4 ^ 3 * eulerProd R 10 * eulerProd R 40 ^ 2)) := by
        rw [Ring.mul_inverse_cancel _ uA, Ring.mul_inverse_cancel _ uB]; ring
    _ = eulerProd R 5 * (eulerProd R 2 ^ 3 * eulerProd R 8 * eulerProd R 20 * eulerProd R 40) :=
        (two_dissection_eulerProd_five_div_one_mul R).symm

/-- Even $2$-dissection of $f_5 / f_1$:
`dissect 2 0 (f_5 / f_1) = f_4 f_{10}^2 / (f_1^2 f_{20})`. -/
theorem dissect_two_zero_eulerProd_five_div_one (R : Type*) [CommRing R] :
    PowerSeries.dissect 2 0 (eulerProd R 5 * Ring.inverse (eulerProd R 1)) =
      eulerProd R 4 * eulerProd R 10 ^ 2 * Ring.inverse (eulerProd R 1 ^ 2 * eulerProd R 20) := by
  refine PowerSeries.dissect_two_zero_of_eq
    (h := eulerProd R 2 ^ 3 * eulerProd R 5 * eulerProd R 20 *
      Ring.inverse (eulerProd R 1 ^ 3 * eulerProd R 4 * eulerProd R 10)) ?_
  conv_lhs => rw [two_dissection_eulerProd_five_div_one]
  have u1 : IsUnit (eulerProd R 1 ^ 2 * eulerProd R 20) :=
    ((isUnit_eulerProd R one_ne_zero).pow 2).mul (isUnit_eulerProd R (NeZero.ne 20))
  have u2 : IsUnit (eulerProd R 1 ^ 3 * eulerProd R 4 * eulerProd R 10) :=
    (((isUnit_eulerProd R one_ne_zero).pow 3).mul (isUnit_eulerProd R (NeZero.ne 4))).mul
      (isUnit_eulerProd R (NeZero.ne 10))
  simp only [map_mul, map_pow, expand_eulerProd,
    expand_ringInverse_of_isUnit (NeZero.ne 2) u1,
    expand_ringInverse_of_isUnit (NeZero.ne 2) u2]

/-- Odd $2$-dissection of $f_5 / f_1$:
`dissect 2 1 (f_5 / f_1) = f_2^3 f_5 f_{20} / (f_1^3 f_4 f_{10})`. -/
theorem dissect_two_one_eulerProd_five_div_one (R : Type*) [CommRing R] :
    PowerSeries.dissect 2 1 (eulerProd R 5 * Ring.inverse (eulerProd R 1)) =
      eulerProd R 2 ^ 3 * eulerProd R 5 * eulerProd R 20 *
        Ring.inverse (eulerProd R 1 ^ 3 * eulerProd R 4 * eulerProd R 10) := by
  refine PowerSeries.dissect_two_one_of_eq
    (g := eulerProd R 4 * eulerProd R 10 ^ 2 *
      Ring.inverse (eulerProd R 1 ^ 2 * eulerProd R 20)) ?_
  conv_lhs => rw [two_dissection_eulerProd_five_div_one]
  have u1 : IsUnit (eulerProd R 1 ^ 2 * eulerProd R 20) :=
    ((isUnit_eulerProd R one_ne_zero).pow 2).mul (isUnit_eulerProd R (NeZero.ne 20))
  have u2 : IsUnit (eulerProd R 1 ^ 3 * eulerProd R 4 * eulerProd R 10) :=
    (((isUnit_eulerProd R one_ne_zero).pow 3).mul (isUnit_eulerProd R (NeZero.ne 4))).mul
      (isUnit_eulerProd R (NeZero.ne 10))
  simp only [map_mul, map_pow, expand_eulerProd,
    expand_ringInverse_of_isUnit (NeZero.ne 2) u1,
    expand_ringInverse_of_isUnit (NeZero.ne 2) u2]

end EqT4

/-! ### 5. Two-Dissection of $f_1 f_5^3$ (`\eqref{t3}`) -/

section EqT3

/-- Cleared-denominator $2$-dissection identity for $f_1 f_5^3$:
`f_1 f_5^3 * (f_2 f_4 f_8^2) = f_2^4 f_4 f_8^2 f_{10} - X f_2^3 f_8^2 f_{10}^2 f_{20} +
  2 X^2 f_2 f_4^2 f_8^2 f_{20}^3 - 2 X^3 f_4^5 f_{10} f_{40}^2`. -/
theorem two_dissection_eulerProd_one_mul_five_cube_mul (R : Type*) [CommRing R] :
    eulerProd R 1 * eulerProd R 5 ^ 3 * (eulerProd R 2 * eulerProd R 4 * eulerProd R 8 ^ 2) =
      eulerProd R 2 ^ 4 * eulerProd R 4 * eulerProd R 8 ^ 2 * eulerProd R 10 -
        PowerSeries.X * (eulerProd R 2 ^ 3 * eulerProd R 8 ^ 2 * eulerProd R 10 ^ 2 *
          eulerProd R 20) +
        2 * PowerSeries.X ^ 2 * (eulerProd R 2 * eulerProd R 4 ^ 2 * eulerProd R 8 ^ 2 *
          eulerProd R 20 ^ 3) -
        2 * PowerSeries.X ^ 3 * (eulerProd R 4 ^ 5 * eulerProd R 10 * eulerProd R 40 ^ 2) := by
  let D0 : R⟦X⟧ := eulerProd R 2 ^ 3 * eulerProd R 8 * eulerProd R 20 * eulerProd R 40
  let U0 : R⟦X⟧ := eulerProd R 2 * eulerProd R 8 ^ 2 * eulerProd R 20 ^ 3
  let U1 : R⟦X⟧ := eulerProd R 4 ^ 3 * eulerProd R 10 * eulerProd R 40 ^ 2
  have ht4 : eulerProd R 5 * D0 = eulerProd R 1 * (U0 + PowerSeries.X * U1) :=
    two_dissection_eulerProd_five_div_one_mul R
  have hres := congrArg (PowerSeries.rescale (-1 : R)) ht4
  have hD0 : PowerSeries.rescale (-1 : R) D0 = D0 := by
    dsimp only [D0]; simp only [map_mul, map_pow,
      rescale_neg_one_eulerProd_even R (by decide : Even 2),
      rescale_neg_one_eulerProd_even R (by decide : Even 8),
      rescale_neg_one_eulerProd_even R (by decide : Even 20),
      rescale_neg_one_eulerProd_even R (by decide : Even 40)]
  have hU0 : PowerSeries.rescale (-1 : R) U0 = U0 := by
    dsimp only [U0]; simp only [map_mul, map_pow,
      rescale_neg_one_eulerProd_even R (by decide : Even 2),
      rescale_neg_one_eulerProd_even R (by decide : Even 8),
      rescale_neg_one_eulerProd_even R (by decide : Even 20)]
  have hU1 : PowerSeries.rescale (-1 : R) U1 = U1 := by
    dsimp only [U1]; simp only [map_mul, map_pow,
      rescale_neg_one_eulerProd_even R (by decide : Even 4),
      rescale_neg_one_eulerProd_even R (by decide : Even 10),
      rescale_neg_one_eulerProd_even R (by decide : Even 40)]
  simp only [map_mul, map_add, PowerSeries.rescale_X, hD0, hU0, hU1] at hres
  rw [show (PowerSeries.C (-1 : R) : R⟦X⟧) = -1 by simp, neg_mul, one_mul] at hres
  have hr1 := rescale_neg_one_eulerProd_odd_mul R one_ne_zero (by decide)
  have hr5 := rescale_neg_one_eulerProd_odd_mul R (NeZero.ne 5) (by decide)
  norm_num only at hr1 hr5
  have hFlip : eulerProd R 1 * eulerProd R 4 * eulerProd R 10 ^ 3 * D0 =
      eulerProd R 2 ^ 3 * eulerProd R 5 * eulerProd R 20 * (U0 - PowerSeries.X * U1) := by
    calc
      eulerProd R 1 * eulerProd R 4 * eulerProd R 10 ^ 3 * D0
        = eulerProd R 1 * eulerProd R 4 *
            (PowerSeries.rescale (-1 : R) (eulerProd R 5) * eulerProd R 5 * eulerProd R 20) *
            D0 := by rw [hr5]
      _ = (PowerSeries.rescale (-1 : R) (eulerProd R 5) * D0) *
            (eulerProd R 1 * eulerProd R 4 * eulerProd R 5 * eulerProd R 20) := by ring
      _ = (PowerSeries.rescale (-1 : R) (eulerProd R 1) * (U0 + (-PowerSeries.X) * U1)) *
            (eulerProd R 1 * eulerProd R 4 * eulerProd R 5 * eulerProd R 20) := by rw [hres]
      _ = (PowerSeries.rescale (-1 : R) (eulerProd R 1) * eulerProd R 1 * eulerProd R 4) *
            eulerProd R 5 * eulerProd R 20 * (U0 - PowerSeries.X * U1) := by ring
      _ = eulerProd R 2 ^ 3 * eulerProd R 5 * eulerProd R 20 * (U0 - PowerSeries.X * U1) := by
          rw [hr1]
  have u1 := isUnit_eulerProd R one_ne_zero
  have u5 := isUnit_eulerProd R (NeZero.ne 5)
  have hSq : eulerProd R 2 ^ 3 * eulerProd R 20 * (U0 ^ 2 - PowerSeries.X ^ 2 * U1 ^ 2) =
      eulerProd R 4 * eulerProd R 10 ^ 3 * D0 ^ 2 := by
    refine (u1.mul u5).mul_left_cancel ?_
    calc
      eulerProd R 1 * eulerProd R 5 *
          (eulerProd R 2 ^ 3 * eulerProd R 20 * (U0 ^ 2 - PowerSeries.X ^ 2 * U1 ^ 2))
        = (eulerProd R 1 * (U0 + PowerSeries.X * U1)) *
            (eulerProd R 2 ^ 3 * eulerProd R 5 * eulerProd R 20 * (U0 - PowerSeries.X * U1)) := by
            ring
      _ = (eulerProd R 5 * D0) * (eulerProd R 1 * eulerProd R 4 * eulerProd R 10 ^ 3 * D0) := by
            rw [← ht4, ← hFlip]
      _ = eulerProd R 1 * eulerProd R 5 * (eulerProd R 4 * eulerProd R 10 ^ 3 * D0 ^ 2) := by ring
  have hC : eulerProd R 1 * eulerProd R 5 ^ 3 * (eulerProd R 2 * eulerProd R 5 ^ 2) =
      eulerProd R 2 ^ 4 * eulerProd R 5 ^ 2 * eulerProd R 10 -
        PowerSeries.X * eulerProd R 1 ^ 2 * eulerProd R 10 ^ 5 := by
    have hpsi1 := ramanujanPsi_mul_eulerProd R
    have hpsi5 := expand_ramanujanPsi_mul_eulerProd R (NeZero.ne 5)
    norm_num only at hpsi5
    calc
      eulerProd R 1 * eulerProd R 5 ^ 3 * (eulerProd R 2 * eulerProd R 5 ^ 2)
        = (ramanujanTheta (PowerSeries.X : R⟦X⟧) (PowerSeries.X ^ 4) *
              ramanujanTheta ((PowerSeries.X : R⟦X⟧) ^ 2) (PowerSeries.X ^ 3) *
              (eulerProd R 1 * eulerProd R 10)) *
            (eulerProd R 1 * eulerProd R 5 ^ 2) := by
            rw [ramanujanTheta_one_four_mul_two_three]; ring
      _ = (ramanujanTheta (PowerSeries.X : R⟦X⟧) (PowerSeries.X ^ 4) *
              ramanujanTheta ((PowerSeries.X : R⟦X⟧) ^ 2) (PowerSeries.X ^ 3)) *
            (eulerProd R 1 ^ 2 * eulerProd R 5 ^ 2 * eulerProd R 10) := by ring
      _ = (PowerSeries.ramanujanPsi R ^ 2 -
              PowerSeries.X *
                PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.ramanujanPsi R) ^ 2) *
            (eulerProd R 1 ^ 2 * eulerProd R 5 ^ 2 * eulerProd R 10) := by
            rw [ramanujanPsi_sq_sub_X_mul_expand_five]
      _ = (PowerSeries.ramanujanPsi R * eulerProd R 1) ^ 2 * eulerProd R 5 ^ 2 * eulerProd R 10 -
            PowerSeries.X * (PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.ramanujanPsi R) *
              eulerProd R 5) ^ 2 * eulerProd R 1 ^ 2 * eulerProd R 10 := by ring
      _ = eulerProd R 2 ^ 4 * eulerProd R 5 ^ 2 * eulerProd R 10 -
            PowerSeries.X * eulerProd R 1 ^ 2 * eulerProd R 10 ^ 5 := by rw [hpsi1, hpsi5]; ring
  have hM_eq : eulerProd R 1 ^ 2 * eulerProd R 10 ^ 5 *
        (eulerProd R 4 ^ 2 * eulerProd R 10 * eulerProd R 2 ^ 3 * eulerProd R 20 * D0 ^ 2) =
      (eulerProd R 2 ^ 9 * eulerProd R 4 * eulerProd R 5 ^ 2 * eulerProd R 10 *
          eulerProd R 20 ^ 3 * eulerProd R 40 ^ 2) *
        (eulerProd R 2 ^ 3 * eulerProd R 8 ^ 2 * eulerProd R 10 ^ 2 * eulerProd R 20 -
          2 * PowerSeries.X * (eulerProd R 2 * eulerProd R 4 ^ 2 * eulerProd R 8 ^ 2 *
            eulerProd R 20 ^ 3) +
          2 * PowerSeries.X ^ 2 * (eulerProd R 4 ^ 5 * eulerProd R 10 * eulerProd R 40 ^ 2)) := by
    calc
      eulerProd R 1 ^ 2 * eulerProd R 10 ^ 5 *
          (eulerProd R 4 ^ 2 * eulerProd R 10 * eulerProd R 2 ^ 3 * eulerProd R 20 * D0 ^ 2)
        = eulerProd R 2 ^ 3 * eulerProd R 20 *
            (eulerProd R 1 * eulerProd R 4 * eulerProd R 10 ^ 3 * D0) ^ 2 := by ring
      _ = eulerProd R 2 ^ 6 * eulerProd R 5 ^ 2 * eulerProd R 20 ^ 2 *
            ((eulerProd R 2 ^ 3 * eulerProd R 20 * (U0 ^ 2 - PowerSeries.X ^ 2 * U1 ^ 2)) -
              2 * PowerSeries.X * eulerProd R 2 ^ 3 * eulerProd R 20 * U0 * U1 +
              2 * PowerSeries.X ^ 2 * eulerProd R 2 ^ 3 * eulerProd R 20 * U1 ^ 2) := by
            rw [hFlip]; ring
      _ = eulerProd R 2 ^ 6 * eulerProd R 5 ^ 2 * eulerProd R 20 ^ 2 *
            (eulerProd R 4 * eulerProd R 10 ^ 3 * D0 ^ 2 -
              2 * PowerSeries.X * eulerProd R 2 ^ 3 * eulerProd R 20 * U0 * U1 +
              2 * PowerSeries.X ^ 2 * eulerProd R 2 ^ 3 * eulerProd R 20 * U1 ^ 2) := by rw [hSq]
      _ = _ := by dsimp only [D0, U0, U1]; ring
  have uM : IsUnit (eulerProd R 2 ^ 9 * eulerProd R 4 * eulerProd R 5 ^ 2 * eulerProd R 10 *
      eulerProd R 20 ^ 3 * eulerProd R 40 ^ 2) :=
    ((((((isUnit_eulerProd R (NeZero.ne 2)).pow 9).mul
      (isUnit_eulerProd R (NeZero.ne 4))).mul (u5.pow 2)).mul
      (isUnit_eulerProd R (NeZero.ne 10))).mul
      ((isUnit_eulerProd R (NeZero.ne 20)).pow 3)).mul
      ((isUnit_eulerProd R (NeZero.ne 40)).pow 2)
  refine uM.mul_left_cancel ?_
  have hD_rel : eulerProd R 2 ^ 9 * eulerProd R 4 * eulerProd R 10 * eulerProd R 20 ^ 3 *
        eulerProd R 40 ^ 2 * (eulerProd R 4 * eulerProd R 8 ^ 2) =
      eulerProd R 4 ^ 2 * eulerProd R 10 * eulerProd R 2 ^ 3 * eulerProd R 20 * D0 ^ 2 := by
    dsimp only [D0]; ring
  calc
    (eulerProd R 2 ^ 9 * eulerProd R 4 * eulerProd R 5 ^ 2 * eulerProd R 10 *
          eulerProd R 20 ^ 3 * eulerProd R 40 ^ 2) *
        (eulerProd R 1 * eulerProd R 5 ^ 3 * (eulerProd R 2 * eulerProd R 4 * eulerProd R 8 ^ 2))
      = (eulerProd R 2 ^ 9 * eulerProd R 4 * eulerProd R 10 * eulerProd R 20 ^ 3 *
            eulerProd R 40 ^ 2 * (eulerProd R 4 * eulerProd R 8 ^ 2)) *
          (eulerProd R 1 * eulerProd R 5 ^ 3 * (eulerProd R 2 * eulerProd R 5 ^ 2)) := by ring
    _ = (eulerProd R 2 ^ 9 * eulerProd R 4 * eulerProd R 10 * eulerProd R 20 ^ 3 *
            eulerProd R 40 ^ 2 * (eulerProd R 4 * eulerProd R 8 ^ 2)) *
          (eulerProd R 2 ^ 4 * eulerProd R 5 ^ 2 * eulerProd R 10) -
        PowerSeries.X * (eulerProd R 1 ^ 2 * eulerProd R 10 ^ 5 *
          (eulerProd R 4 ^ 2 * eulerProd R 10 * eulerProd R 2 ^ 3 * eulerProd R 20 * D0 ^ 2)) := by
          rw [hC, mul_sub, hD_rel]; ring
    _ = (eulerProd R 2 ^ 9 * eulerProd R 4 * eulerProd R 5 ^ 2 * eulerProd R 10 *
            eulerProd R 20 ^ 3 * eulerProd R 40 ^ 2) *
          (eulerProd R 2 ^ 4 * eulerProd R 4 * eulerProd R 8 ^ 2 * eulerProd R 10 -
            PowerSeries.X * (eulerProd R 2 ^ 3 * eulerProd R 8 ^ 2 * eulerProd R 10 ^ 2 *
              eulerProd R 20) +
            2 * PowerSeries.X ^ 2 * (eulerProd R 2 * eulerProd R 4 ^ 2 * eulerProd R 8 ^ 2 *
              eulerProd R 20 ^ 3) -
            2 * PowerSeries.X ^ 3 * (eulerProd R 4 ^ 5 * eulerProd R 10 * eulerProd R 40 ^ 2)) := by
          rw [hM_eq]; ring

/-- Two-dissection identity for $f_1 f_5^3$:
`f_1 f_5^3 = f_2^3 f_{10} - X f_2^2 f_{10}^2 f_{20} / f_4 + 2 X^2 f_4 f_{20}^3 -
  2 X^3 f_4^4 f_{10} f_{40}^2 / (f_2 f_8^2)`. -/
theorem two_dissection_eulerProd_one_mul_five_cube (R : Type*) [CommRing R] :
    eulerProd R 1 * eulerProd R 5 ^ 3 =
      eulerProd R 2 ^ 3 * eulerProd R 10 -
        PowerSeries.X * (eulerProd R 2 ^ 2 * eulerProd R 10 ^ 2 * eulerProd R 20 *
          Ring.inverse (eulerProd R 4)) +
        2 * PowerSeries.X ^ 2 * (eulerProd R 4 * eulerProd R 20 ^ 3) -
        2 * PowerSeries.X ^ 3 *
          (eulerProd R 4 ^ 4 * eulerProd R 10 * eulerProd R 40 ^ 2 *
            Ring.inverse (eulerProd R 2 * eulerProd R 8 ^ 2)) := by
  have u2 := isUnit_eulerProd R (NeZero.ne 2)
  have u4 := isUnit_eulerProd R (NeZero.ne 4)
  have u8 := isUnit_eulerProd R (NeZero.ne 8)
  have u28 : IsUnit (eulerProd R 2 * eulerProd R 8 ^ 2) := u2.mul (u8.pow 2)
  have uall : IsUnit (eulerProd R 2 * eulerProd R 4 * eulerProd R 8 ^ 2) :=
    (u2.mul u4).mul (u8.pow 2)
  refine uall.mul_right_cancel ?_
  rw [two_dissection_eulerProd_one_mul_five_cube_mul]
  calc
    eulerProd R 2 ^ 4 * eulerProd R 4 * eulerProd R 8 ^ 2 * eulerProd R 10 -
        PowerSeries.X * (eulerProd R 2 ^ 3 * eulerProd R 8 ^ 2 * eulerProd R 10 ^ 2 *
          eulerProd R 20) +
        2 * PowerSeries.X ^ 2 * (eulerProd R 2 * eulerProd R 4 ^ 2 * eulerProd R 8 ^ 2 *
          eulerProd R 20 ^ 3) -
        2 * PowerSeries.X ^ 3 * (eulerProd R 4 ^ 5 * eulerProd R 10 * eulerProd R 40 ^ 2)
      = eulerProd R 2 ^ 4 * eulerProd R 4 * eulerProd R 8 ^ 2 * eulerProd R 10 -
          PowerSeries.X * (eulerProd R 2 ^ 3 * eulerProd R 8 ^ 2 * eulerProd R 10 ^ 2 *
            eulerProd R 20) * (eulerProd R 4 * Ring.inverse (eulerProd R 4)) +
          2 * PowerSeries.X ^ 2 * (eulerProd R 2 * eulerProd R 4 ^ 2 * eulerProd R 8 ^ 2 *
            eulerProd R 20 ^ 3) -
          2 * PowerSeries.X ^ 3 * (eulerProd R 4 ^ 5 * eulerProd R 10 * eulerProd R 40 ^ 2) *
            ((eulerProd R 2 * eulerProd R 8 ^ 2) *
              Ring.inverse (eulerProd R 2 * eulerProd R 8 ^ 2)) := by
          rw [Ring.mul_inverse_cancel _ u4, Ring.mul_inverse_cancel _ u28]; ring
    _ = _ := by ring

/-- Even $2$-dissection of $f_1 f_5^3$:
`dissect 2 0 (f_1 f_5^3) = f_1^3 f_5 + 2 X f_2 f_{10}^3`. -/
theorem dissect_two_zero_eulerProd_one_mul_five_cube (R : Type*) [CommRing R] :
    PowerSeries.dissect 2 0 (eulerProd R 1 * eulerProd R 5 ^ 3) =
      eulerProd R 1 ^ 3 * eulerProd R 5 + 2 * PowerSeries.X * (eulerProd R 2 * eulerProd R 10 ^ 3)
      := by
  refine PowerSeries.dissect_two_zero_of_eq
    (h := -(eulerProd R 1 ^ 2 * eulerProd R 5 ^ 2 * eulerProd R 10 *
        Ring.inverse (eulerProd R 2)) -
      2 * PowerSeries.X * (eulerProd R 2 ^ 4 * eulerProd R 5 * eulerProd R 20 ^ 2 *
        Ring.inverse (eulerProd R 1 * eulerProd R 4 ^ 2))) ?_
  conv_lhs => rw [two_dissection_eulerProd_one_mul_five_cube]
  have u2 := isUnit_eulerProd R (NeZero.ne 2)
  have u14 : IsUnit (eulerProd R 1 * eulerProd R 4 ^ 2) :=
    (isUnit_eulerProd R one_ne_zero).mul ((isUnit_eulerProd R (NeZero.ne 4)).pow 2)
  simp only [map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat, expand_eulerProd,
    PowerSeries.expand_X, expand_ringInverse_of_isUnit (NeZero.ne 2) u2,
    expand_ringInverse_of_isUnit (NeZero.ne 2) u14]
  norm_num only
  ring

/-- Odd $2$-dissection of $f_1 f_5^3$:
`dissect 2 1 (f_1 f_5^3) = -(f_1^2 f_5^2 f_{10} / f_2) - 2 X f_2^4 f_5 f_{20}^2 / (f_1 f_4^2)`. -/
theorem dissect_two_one_eulerProd_one_mul_five_cube (R : Type*) [CommRing R] :
    PowerSeries.dissect 2 1 (eulerProd R 1 * eulerProd R 5 ^ 3) =
      -(eulerProd R 1 ^ 2 * eulerProd R 5 ^ 2 * eulerProd R 10 * Ring.inverse (eulerProd R 2)) -
        2 * PowerSeries.X * (eulerProd R 2 ^ 4 * eulerProd R 5 * eulerProd R 20 ^ 2 *
          Ring.inverse (eulerProd R 1 * eulerProd R 4 ^ 2)) := by
  refine PowerSeries.dissect_two_one_of_eq
    (g := eulerProd R 1 ^ 3 * eulerProd R 5 +
      2 * PowerSeries.X * (eulerProd R 2 * eulerProd R 10 ^ 3)) ?_
  conv_lhs => rw [two_dissection_eulerProd_one_mul_five_cube]
  have u2 := isUnit_eulerProd R (NeZero.ne 2)
  have u14 : IsUnit (eulerProd R 1 * eulerProd R 4 ^ 2) :=
    (isUnit_eulerProd R one_ne_zero).mul ((isUnit_eulerProd R (NeZero.ne 4)).pow 2)
  simp only [map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat, expand_eulerProd,
    PowerSeries.expand_X, expand_ringInverse_of_isUnit (NeZero.ne 2) u2,
    expand_ringInverse_of_isUnit (NeZero.ne 2) u14]
  norm_num only
  ring

end EqT3

end Papers.arxiv_2104_05303
