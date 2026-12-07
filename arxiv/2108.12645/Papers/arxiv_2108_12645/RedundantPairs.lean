module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Ekholm, Piotr Kucharski, Pietro
   Longhi, "Knot homologies and generalized quiver partition functions", arXiv:2108.12645 (v2),
   https://arxiv.org/abs/2108.12645. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12645.Defs
public import PaperLib.Analysis.QCalculus.QGauss

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Redundant Pairs, Birth/Death Moves, and Prequivers

Degree-`μ` redundant pairs, fractional framing shifts, birth/death cancellation and its refined
`t`-deformation, `d_N`/`sl_1` pairs, prequiver expansion, the general quiver-prequiver coefficient
identity, the prequiver conjecture, and the trefoil unlinking equivalence, under standard Lean
axioms.

## Source correspondence

Formalizes Sections 3.6.2, 3.6.3, and 5.1 (`conj:prequivers` / Conjecture 5.1, `eq:Q and preQ`,
`eq:3_1 quiver`, `eq:3_1 prequiver linked`, `eq:3_1 prequiver unlinked`) of `arXiv:2108.12645v2`.

## Formalization Notes (`arXiv:2108.12645v2`)

- Section 3.6.3 refined canceling-pair identity carries an extra factor `q^(μ r^2 - μ r)` on the
  displayed RHS (`r = 2, t = 0`); `cancelingPair_refined_deformation` proves `μ ρ r^2 + 2 μ r S`.
- Section 3.6.2 single-node formula for `i*` writes `q^(μ^2 d^2) x^{d μ}` instead of
  `q^(μ d^2) x^d`; `redundantPairQuiver` follows Definition 3.5 and the canceling-pair identity.
- Section 5.1.1 (`eq:3_1 prequiver linked`/`unlinked`) writes `x_* = a^2 q^(-3) (-t)` whereas
  exact unlinking (`x_2 = q^(-1) x_1 x_*`) matches `eq:3_1 quiver` at `x_* = a^2 q^(-2) (-t)`.
-/

public section

namespace Papers.arxiv_2108_12645

open QAnalogue

variable {K : Type*} [Field K]

/-! ### Private `q`-series helpers -/

private lemma qPochhammer_eq_tauCeti {R : Type*} [CommRing R] (a q : R) (n : ℕ) :
    qPochhammer a q n = TauCeti.qPochhammer a q n := by
  rw [QAnalogue.qPochhammer_def, TauCeti.qPochhammer_def]
private lemma sum_qBinomial_finite' (z : K) {q : K} {n : ℕ} (hqn : qPochhammer q q n ≠ 0) :
    (∑ k ∈ Finset.range (n + 1), (-1 : K) ^ k * q ^ (k.choose 2) * z ^ k /
        (qPochhammer q q k * qPochhammer q q (n - k))) = qPochhammer z q n / qPochhammer q q n := by
  simp only [qPochhammer_eq_tauCeti] at hqn ⊢; exact QCalculus.sum_qBinomial_finite z hqn
private lemma two_mul_choose_two_int (k : ℕ) :
    2 * ((k.choose 2 : ℕ) : ℤ) = (k : ℤ) ^ 2 - (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right]; push_cast; linarith
private lemma neg_one_zpow_even_shift (a b : ℤ) : (-1 : K) ^ (a + 2 * b) = (-1 : K) ^ a := by
  rw [zpow_add₀ (by norm_num : (-1 : K) ≠ 0), zpow_mul]; norm_num
private lemma inv_pnat_pow_eq_zpow (q : Kˣ) (μ : ℕ+) (k : ℕ) :
    (((q⁻¹ : Kˣ) : K) ^ (μ : ℕ)) ^ k = (q : K) ^ (-((μ : ℤ) * (k : ℤ))) := by
  rw [Units.val_inv_eq_inv_val, ← pow_mul, inv_pow, ← zpow_natCast, ← zpow_neg]; congr 1
private lemma q_zpow_sq_sub (q : Kˣ) (μ : ℕ+) (k : ℕ) :
    (q : K) ^ ((μ : ℤ) * ((k : ℤ) ^ 2 - (k : ℤ))) = ((q : K) ^ (2 * (μ : ℕ))) ^ (k.choose 2) := by
  rw [← pow_mul, ← zpow_natCast]; congr 1
  push_cast; linear_combination -(μ : ℤ) * two_mul_choose_two_int k
private lemma neg_zpow_two_mul (q : K) (a b : ℕ) :
    (-q) ^ (2 * (a : ℤ) * (b : ℤ)) = (q ^ 2) ^ (a * b) := by
  rw [show 2 * (a : ℤ) * (b : ℤ) = ((2 * (a * b) : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, pow_mul, neg_sq]
private lemma neg_q_zpow_sq_mul_inv (q : Kˣ) (b : ℕ) :
    (-(q : K)) ^ ((b : ℤ) ^ 2) * ((q⁻¹ : Kˣ) : K) ^ b =
      (-1 : K) ^ b * ((q : K) ^ 2) ^ (b.choose 2) := by
  have hc := two_mul_choose_two_int b
  rw [show -(q : K) = (-1 : K) * (q : K) by ring, mul_zpow,
    show (-1 : K) ^ ((b : ℤ) ^ 2) = (-1 : K) ^ b by
      rw [show (b : ℤ) ^ 2 = (b : ℤ) + 2 * ((b.choose 2 : ℕ) : ℤ) by linarith,
        neg_one_zpow_even_shift, zpow_natCast],
    mul_assoc, Units.val_inv_eq_inv_val, inv_pow, ← zpow_natCast (q : K) b, ← zpow_neg,
    ← zpow_add₀ q.ne_zero, show (q : K) ^ ((b : ℤ) ^ 2 + -(b : ℤ)) = ((q : K) ^ 2) ^ (b.choose 2)
      by rw [← pow_mul, ← zpow_natCast]; congr 1; push_cast; linarith]
private lemma prod_zpow_eq_zpow_sum {ι : Type*} (s : Finset ι) {x : K} (hx : x ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, x ^ (f i) = x ^ (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add₀ hx, ih]
private lemma prod_qPochhammer_suffix {A : Type*} [CommRing A] (z Q : A) {k : ℕ} (c : Fin k → ℕ) :
    (∏ i : Fin k,
      qPochhammer (z * Q ^ (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), c j)) Q (c i)) =
      qPochhammer z Q (∑ i : Fin k, c i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]; simp_rw [Finset.sum_filter, Fin.sum_univ_succ]
    simp only [lt_irrefl, ↓reduceIte, Fin.succ_pos, zero_add,
      show ∀ i : Fin k, ¬ i.succ < 0 from fun _ ↦ not_lt_of_ge (Fin.zero_le _),
      Fin.succ_lt_succ_iff, ← Finset.sum_filter]
    rw [ih (fun i ↦ c i.succ), mul_comm, ← qPochhammer_add, add_comm]

/-! ### Canceling-pair identities -/

/-- Refined deformation identity for a degree-`μ` canceling pair: summing over `d ≤ r` with
`x_{m+2} = -t q^{-μ} x_{m+1}` gives `(-1)^{ρ r} q^{μ ρ r^2 + 2 μ r S} (-t; q^{2μ})_r /
(q^{2μ}; q^{2μ})_r`. -/
theorem cancelingPair_refined_deformation (μ : ℕ+) (ρ S : ℤ) (r : ℕ) (q : Kˣ) (t : K)
    (hq : qPochhammer ((q : K) ^ (2 * (μ : ℕ))) ((q : K) ^ (2 * (μ : ℕ))) r ≠ 0) :
    (∑ d ∈ Finset.range (r + 1),
        (-1 : K) ^ ((ρ + 1) * (r : ℤ) + (d : ℤ)) *
        (q : K) ^ ((μ : ℤ) * ρ * (r : ℤ) ^ 2 + (μ : ℤ) * ((r - d : ℕ) : ℤ) ^ 2 +
          2 * (μ : ℤ) * (r : ℤ) * S) * (-t * ((q⁻¹ : Kˣ) : K) ^ (μ : ℕ)) ^ (r - d) /
        (qPochhammer ((q : K) ^ (2 * (μ : ℕ))) ((q : K) ^ (2 * (μ : ℕ))) d *
          qPochhammer ((q : K) ^ (2 * (μ : ℕ))) ((q : K) ^ (2 * (μ : ℕ))) (r - d))) =
      (-1 : K) ^ (ρ * (r : ℤ)) *
        (q : K) ^ ((μ : ℤ) * ρ * (r : ℤ) ^ 2 + 2 * (μ : ℤ) * (r : ℤ) * S) *
        qPochhammer (-t) ((q : K) ^ (2 * (μ : ℕ))) r /
        qPochhammer ((q : K) ^ (2 * (μ : ℕ))) ((q : K) ^ (2 * (μ : ℕ))) r := by
  let q2μ : K := (q : K) ^ (2 * (μ : ℕ))
  let B : ℤ := (μ : ℤ) * ρ * (r : ℤ) ^ 2 + 2 * (μ : ℤ) * (r : ℤ) * S
  rw [← Finset.sum_range_reflect, mul_div_assoc, ← sum_qBinomial_finite' (-t) hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkr : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk); have hsub := Int.ofNat_sub hkr
  rw [show r + 1 - 1 - k = r - k by omega, Nat.sub_sub_self hkr, mul_pow, inv_pnat_pow_eq_zpow,
    show (-1 : K) ^ ((ρ + 1) * (r : ℤ) + ((r - k : ℕ) : ℤ)) =
        (-1 : K) ^ (ρ * (r : ℤ)) * (-1 : K) ^ k by
      rw [show (ρ + 1) * (r : ℤ) + ((r - k : ℕ) : ℤ) =
            (ρ * (r : ℤ) + (k : ℤ)) + 2 * ((r - k : ℕ) : ℤ) by linarith,
        neg_one_zpow_even_shift, zpow_add₀ (by norm_num : (-1 : K) ≠ 0), zpow_natCast]]
  have hqp : (q : K) ^ ((μ : ℤ) * ρ * (r : ℤ) ^ 2 + (μ : ℤ) * (k : ℤ) ^ 2 +
        2 * (μ : ℤ) * (r : ℤ) * S) * (q : K) ^ (-((μ : ℤ) * (k : ℤ))) =
      (q : K) ^ B * q2μ ^ (k.choose 2) := by
    rw [← q_zpow_sq_sub q μ k, ← zpow_add₀ q.ne_zero, ← zpow_add₀ q.ne_zero]; congr 1; ring
  linear_combination ((-1 : K) ^ (ρ * (r : ℤ)) * (-1 : K) ^ k * (-t) ^ k /
      (qPochhammer q2μ q2μ k * qPochhammer q2μ q2μ (r - k))) * hqp

/-- General unrefined canceling-pair identity (partition of unity): at `x_{m+2} = q^{-μ} x_{m+1}`,
the sum over `d ≤ r` equals `1` if `r = 0` and `0` if `r > 0`. -/
theorem cancelingPair_partition_of_unit (μ : ℕ+) (ρ S : ℤ) (r : ℕ) (q : Kˣ)
    (hq : qPochhammer ((q : K) ^ (2 * (μ : ℕ))) ((q : K) ^ (2 * (μ : ℕ))) r ≠ 0) :
    (∑ d ∈ Finset.range (r + 1),
        (-1 : K) ^ ((ρ + 1) * (r : ℤ) + (d : ℤ)) *
        (q : K) ^ ((μ : ℤ) * ρ * (r : ℤ) ^ 2 + (μ : ℤ) * ((r - d : ℕ) : ℤ) ^ 2 +
          2 * (μ : ℤ) * (r : ℤ) * S - (μ : ℤ) * ((r - d : ℕ) : ℤ)) /
        (qPochhammer ((q : K) ^ (2 * (μ : ℕ))) ((q : K) ^ (2 * (μ : ℕ))) d *
          qPochhammer ((q : K) ^ (2 * (μ : ℕ))) ((q : K) ^ (2 * (μ : ℕ))) (r - d))) =
      if r = 0 then 1 else 0 := by
  have h := cancelingPair_refined_deformation μ ρ S r q (-1) hq; rw [neg_neg] at h
  refine (Finset.sum_congr rfl fun d _ ↦ ?_).trans
    (h.trans (by cases r <;> simp [qPochhammer_succ_left]))
  congr 1; rw [one_mul, inv_pnat_pow_eq_zpow, mul_assoc ((-1 : K) ^ _), ← zpow_add₀ q.ne_zero]
  congr 2

/-- Factoring out `(1 + t)` from `(-t; Q)_r` for `r ≥ 1`. -/
theorem qPochhammer_neg_factor_one_add {A : Type*} [CommRing A] (t Q : A) {r : ℕ} (hr : 1 ≤ r) :
    qPochhammer (-t) Q r = (1 + t) * ∏ j ∈ Finset.Ico 1 r, (1 + t * Q ^ j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [qPochhammer_succ_left, qPochhammer_def, Finset.prod_Ico_eq_prod_range,
    show m + 1 - 1 = m by omega, show (1 : A) - -t = 1 + t by ring]
  exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ by rw [pow_add, pow_one]; ring)

/-- Strict positivity of `(-t; Q)_r` for `0 ≤ t`, `0 ≤ Q` in a strictly ordered commutative ring,
supporting the degree `(0, 0, 1)` differential on Bott-equivariant vortices. -/
theorem qPochhammer_neg_pos_of_nonneg {A : Type*} [CommRing A] [LinearOrder A]
    [IsStrictOrderedRing A] {t Q : A} (ht : 0 ≤ t) (hQ : 0 ≤ Q) (r : ℕ) :
    0 < qPochhammer (-t) Q r := by
  rw [qPochhammer_def]
  exact Finset.prod_pos fun k _ ↦ by
    linarith [mul_nonneg ht (pow_nonneg hQ k), show (1 : A) - -t * Q ^ k = 1 + t * Q ^ k by ring]

/-! ### Birth/death insertion and degree-`μ` redundant pairs -/

/-- Insert a degree-`μ` redundant pair with self/mutual arrow count `ρ` (`C_{m,m} = C_{m,m+1}
= ρ/μ`, `C_{m+1,m+1} = (ρ+1)/μ`) and common arrow counts `links : Fin m → ℤ` to existing nodes. -/
def insertRedundantPair {m : ℕ} (Q : GeneralizedQuiver m) (μ : ℕ+) (ρ : ℤ) (links : Fin m → ℤ) :
    GeneralizedQuiver (m + 2) where
  mult := fun i ↦ if hi : i.val < m then Q.mult ⟨i.val, hi⟩ else μ
  arrows := Matrix.of fun i j ↦
    if hi : i.val < m then
      if hj : j.val < m then Q.arrows ⟨i.val, hi⟩ ⟨j.val, hj⟩ else links ⟨i.val, hi⟩
    else if hj : j.val < m then links ⟨j.val, hj⟩
    else if i.val = m + 1 ∧ j.val = m + 1 then ρ + 1 else ρ
  signs := fun i ↦ if hi : i.val < m then Q.signs ⟨i.val, hi⟩ else if i.val = m then 1 else -1

lemma insertRedundantPair_mult {m : ℕ} (Q : GeneralizedQuiver m) (μ : ℕ+) (ρ : ℤ)
    (links : Fin m → ℤ) (i : Fin (m + 2)) : (insertRedundantPair Q μ ρ links).mult i =
      if hi : i.val < m then Q.mult ⟨i.val, hi⟩ else μ := by rfl
lemma insertRedundantPair_arrows {m : ℕ} (Q : GeneralizedQuiver m) (μ : ℕ+) (ρ : ℤ)
    (links : Fin m → ℤ) (i j : Fin (m + 2)) : (insertRedundantPair Q μ ρ links).arrows i j =
      if hi : i.val < m then
        if hj : j.val < m then Q.arrows ⟨i.val, hi⟩ ⟨j.val, hj⟩ else links ⟨i.val, hi⟩
      else if hj : j.val < m then links ⟨j.val, hj⟩
      else if i.val = m + 1 ∧ j.val = m + 1 then ρ + 1 else ρ := by rfl
lemma insertRedundantPair_signs {m : ℕ} (Q : GeneralizedQuiver m) (μ : ℕ+) (ρ : ℤ)
    (links : Fin m → ℤ) (i : Fin (m + 2)) : (insertRedundantPair Q μ ρ links).signs i =
      if hi : i.val < m then Q.signs ⟨i.val, hi⟩ else if i.val = m then 1 else -1 := by rfl

/-- Inserting a redundant pair preserves symmetry of a generalized quiver. -/
theorem insertRedundantPair_isSymmetric {m : ℕ} {Q : GeneralizedQuiver m} (hQ : Q.IsSymmetric)
    (μ : ℕ+) (ρ : ℤ) (links : Fin m → ℤ) : (insertRedundantPair Q μ ρ links).IsSymmetric := by
  rw [GeneralizedQuiver.isSymmetric_iff_arrows_isSymm] at hQ ⊢
  ext i j; simp only [Matrix.transpose_apply, insertRedundantPair_arrows]
  split_ifs with hj hi hi' hj' h1 h2 <;> first | rfl | exact hQ.apply _ _ | omega

/-- Linking weight `α_i = C_{i, m+1} μ_i` between existing node `i` and the inserted pair. -/
def insertLinkWeight {m : ℕ} (Q : GeneralizedQuiver m) (μ : ℕ+) (links : Fin m → ℤ)
    (i : Fin m) : ℤ := if Q.mult i = μ then links i else links i * (Q.mult i : ℤ)
lemma insertLinkWeight_def {m : ℕ} (Q : GeneralizedQuiver m) (μ : ℕ+) (links : Fin m → ℤ)
    (i : Fin m) : insertLinkWeight Q μ links i =
      if Q.mult i = μ then links i else links i * (Q.mult i : ℤ) := by rfl

/-- Extension of `d₀ : Fin m →₀ ℕ` by counts `(d₁, d₂)` on the inserted redundant pair. -/
noncomputable def extendDimVec {m : ℕ} (d₀ : Fin m →₀ ℕ) (d₁ d₂ : ℕ) : Fin (m + 2) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦
    if hi : i.val < m then d₀ ⟨i.val, hi⟩ else if i.val = m then d₁ else d₂
@[simp] lemma extendDimVec_apply {m : ℕ} (d₀ : Fin m →₀ ℕ) (d₁ d₂ : ℕ) (i : Fin (m + 2)) :
    extendDimVec d₀ d₁ d₂ i =
      if hi : i.val < m then d₀ ⟨i.val, hi⟩ else if i.val = m then d₁ else d₂ := by rfl

@[to_additive]
private lemma prod_fin_add_two {M : Type*} [CommMonoid M] {m : ℕ} (f : Fin (m + 2) → M) :
    ∏ i : Fin (m + 2), f i =
      (∏ i : Fin m, f (i.castAdd 2)) * f ⟨m, by omega⟩ * f ⟨m + 1, by omega⟩ := by
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]; rfl

/-- Birth/death invariance at the unrefined level: summing the unrefined coefficients of
`insertRedundantPair Q μ ρ links` over `d + (r - d) = r` with `x_{m+2} = q^{-μ} x_{m+1}`
recovers `Q.unrefinedCoeff q d₀` at `r = 0` and cancels to `0` for `r > 0`. -/
theorem insertRedundantPair_unrefined_cancel {m : ℕ} {Q : GeneralizedQuiver m}
    (hQ : Q.IsSymmetric) (μ : ℕ+) (ρ : ℤ) (links : Fin m → ℤ) (d₀ : Fin m →₀ ℕ) (r : ℕ)
    (q : Kˣ) (hq : qPochhammer ((q : K) ^ (2 * (μ : ℕ))) ((q : K) ^ (2 * (μ : ℕ))) r ≠ 0) :
    (∑ d ∈ Finset.range (r + 1),
        (insertRedundantPair Q μ ρ links).unrefinedCoeff q (extendDimVec d₀ d (r - d)) *
        (((q⁻¹ : Kˣ) : K) ^ (μ : ℕ)) ^ (r - d)) =
      if r = 0 then Q.unrefinedCoeff q d₀ else 0 := by
  let Q' := insertRedundantPair Q μ ρ links
  let S : ℤ := ∑ i : Fin m, insertLinkWeight Q μ links i * (d₀ i : ℤ)
  let P (n : ℕ+) (k : ℕ) : K :=
    (qPochhammer ((q : K) ^ (2 * (n : ℕ))) ((q : K) ^ (2 * (n : ℕ))) k)⁻¹
  let n₁ : Fin (m + 2) := ⟨m, by omega⟩; let n₂ : Fin (m + 2) := ⟨m + 1, by omega⟩
  have hQ'sym := insertRedundantPair_isSymmetric hQ μ ρ links
  have hlink (i : Fin m) (j : Fin (m + 2)) (hj : m ≤ j.val) :
      Q'.quadWeight (i.castAdd 2) j = (μ : ℤ) * insertLinkWeight Q μ links i := by
    simp only [GeneralizedQuiver.quadWeight_def, Q', insertRedundantPair_mult,
      insertRedundantPair_arrows, Fin.val_castAdd, i.isLt, ↓reduceDIte,
      show ¬ j.val < m by omega, insertLinkWeight_def]
    split_ifs with hμ <;> [rw [hμ]; skip] <;> ring
  rw [show (if r = 0 then Q.unrefinedCoeff q d₀ else 0) =
      Q.unrefinedCoeff q d₀ * (if r = 0 then 1 else 0) by split_ifs <;> simp,
    ← cancelingPair_partition_of_unit μ ρ S r q hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hsub := Int.ofNat_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hd))
  let v := extendDimVec d₀ d (r - d)
  let E : ℤ := (μ : ℤ) * ρ * (r : ℤ) ^ 2 + (μ : ℤ) * ((r - d : ℕ) : ℤ) ^ 2 +
    2 * (μ : ℤ) * (r : ℤ) * S
  have hdiag : Q'.diagExp v = Q.diagExp d₀ + ρ * (d : ℤ) + (ρ + 1) * ((r - d : ℕ) : ℤ) := by
    rw [GeneralizedQuiver.diagExp_def, sum_fin_add_two, GeneralizedQuiver.diagExp_def]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_) ?_ <;>
      simp [Q', v, GeneralizedQuiver.diagWeight_def, insertRedundantPair_arrows]
  have hquad : Q'.quadExp v = Q.quadExp d₀ + E := by
    let t (u w : Fin (m + 2)) : ℤ := Q'.quadWeight u w * (v u : ℤ) * (v w : ℤ)
    rw [GeneralizedQuiver.quadExp_def]; change ∑ u, ∑ w, t u w = _
    rw [sum_fin_add_two]; simp_rw [sum_fin_add_two (f := t _)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hQ0 : ∑ i : Fin m, ∑ j : Fin m, t (i.castAdd 2) (j.castAdd 2) = Q.quadExp d₀ := by
      rw [GeneralizedQuiver.quadExp_def]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp [t, Q', v, GeneralizedQuiver.quadWeight_def, insertRedundantPair_mult,
          insertRedundantPair_arrows]
    have h1 : (∑ i : Fin m, t (i.castAdd 2) n₁) + (∑ i : Fin m, t (i.castAdd 2) n₂) =
        (μ : ℤ) * (r : ℤ) * S := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [t]; rw [hlink i n₁ le_rfl, hlink i n₂ (Nat.le_succ m)]
      simp only [v, n₁, n₂, extendDimVec_apply, Fin.val_castAdd, i.isLt, lt_irrefl, ↓reduceDIte,
        ↓reduceIte, show ¬ m + 1 < m by omega, show m + 1 ≠ m by omega, hsub]; ring
    have h2 : (∑ j : Fin m, t n₁ (j.castAdd 2)) + (∑ j : Fin m, t n₂ (j.castAdd 2)) =
        (μ : ℤ) * (r : ℤ) * S := by
      rw [← h1]; congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_ <;>
        (dsimp only [t]; rw [GeneralizedQuiver.quadWeight_symm hQ'sym]; ring)
    have hpair : t n₁ n₁ + t n₁ n₂ + t n₂ n₁ + t n₂ n₂ =
        (μ : ℤ) * ρ * (r : ℤ) ^ 2 + (μ : ℤ) * ((r - d : ℕ) : ℤ) ^ 2 := by
      simp only [t, Q', v, n₁, n₂, GeneralizedQuiver.quadWeight_def, insertRedundantPair_mult,
        insertRedundantPair_arrows, extendDimVec_apply, lt_irrefl, ↓reduceDIte, ↓reduceIte,
        show ¬ m + 1 < m by omega, show m + 1 ≠ m by omega, show m ≠ m + 1 by omega,
        false_and, and_false, and_self, hsub]; ring
    dsimp only [E]; linarith
  have hprod : (∏ i : Fin (m + 2), P (Q'.mult i) (v i)) =
      (∏ i : Fin m, P (Q.mult i) (d₀ i)) * (P μ d * P μ (r - d)) := by
    rw [prod_fin_add_two, mul_assoc]; exact congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun i _ ↦ by simp [Q', v, insertRedundantPair_mult])
      (by simp [Q', v, insertRedundantPair_mult, show ¬ m + 1 < m by omega])
  rw [GeneralizedQuiver.unrefinedCoeff_def, GeneralizedQuiver.unrefinedCoeff_def]
  change (-1 : K) ^ (Q'.diagExp v) * (q : K) ^ (Q'.quadExp v) * (∏ i, P (Q'.mult i) (v i)) * _ =
    ((-1 : K) ^ (Q.diagExp d₀) * (q : K) ^ (Q.quadExp d₀) * (∏ i, P (Q.mult i) (d₀ i))) * _
  rw [hdiag, hquad, zpow_add₀ q.ne_zero, hprod, inv_pnat_pow_eq_zpow, div_eq_mul_inv, mul_inv,
    show (-1 : K) ^ (Q.diagExp d₀ + ρ * (d : ℤ) + (ρ + 1) * ((r - d : ℕ) : ℤ)) =
        (-1 : K) ^ (Q.diagExp d₀) * (-1 : K) ^ ((ρ + 1) * (r : ℤ) + (d : ℤ)) by
      rw [← zpow_add₀ (by norm_num : (-1 : K) ≠ 0),
        show Q.diagExp d₀ + ((ρ + 1) * (r : ℤ) + (d : ℤ)) =
          (Q.diagExp d₀ + ρ * (d : ℤ) + (ρ + 1) * ((r - d : ℕ) : ℤ)) + 2 * (d : ℤ) by
            rw [hsub]; ring, neg_one_zpow_even_shift]]
  change _ = _ * (_ * (q : K) ^ (E - (μ : ℤ) * ((r - d : ℕ) : ℤ)) * (P μ d * P μ (r - d)))
  have hqE : (q : K) ^ E * (q : K) ^ (-((μ : ℤ) * ((r - d : ℕ) : ℤ))) =
      (q : K) ^ (E - (μ : ℤ) * ((r - d : ℕ) : ℤ)) := by
    rw [← zpow_add₀ q.ne_zero, sub_eq_add_neg]
  linear_combination ((-1 : K) ^ (Q.diagExp d₀) * (-1 : K) ^ ((ρ + 1) * (r : ℤ) + (d : ℤ)) *
      (q : K) ^ (Q.quadExp d₀) * (∏ i : Fin m, P (Q.mult i) (d₀ i)) * (P μ d * P μ (r - d))) *
    hqE

/-- The degree-`μ` redundant pair quiver with fractional framing `f / μ ∈ (1/μ)ℤ`: two nodes of
multiplicity `μ`, arrow matrix `!![f, f; f, f + 1]`, and opposite signs `![1, -1]`. -/
def redundantPairQuiver (μ : ℕ+) (f : ℤ) : GeneralizedQuiver 2 where
  mult := ![μ, μ]; arrows := Matrix.of ![![f, f], ![f, f + 1]]; signs := ![1, -1]
lemma redundantPairQuiver_def (μ : ℕ+) (f : ℤ) :
    redundantPairQuiver μ f = ⟨![μ, μ], Matrix.of ![![f, f], ![f, f + 1]], ![1, -1]⟩ := by rfl
@[simp] lemma redundantPairQuiver_mult (μ : ℕ+) (f : ℤ) :
    (redundantPairQuiver μ f).mult = ![μ, μ] := by rfl
@[simp] lemma redundantPairQuiver_arrows (μ : ℕ+) (f : ℤ) :
    (redundantPairQuiver μ f).arrows = Matrix.of ![![f, f], ![f, f + 1]] := by rfl
@[simp] lemma redundantPairQuiver_signs (μ : ℕ+) (f : ℤ) :
    (redundantPairQuiver μ f).signs = ![1, -1] := by rfl

/-- Every degree-`μ` redundant pair quiver is symmetric. -/
theorem redundantPairQuiver_isSymmetric (μ : ℕ+) (f : ℤ) :
    (redundantPairQuiver μ f).IsSymmetric := by
  rw [GeneralizedQuiver.isSymmetric_iff_arrows_isSymm]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Rational adjacency matrix of a degree-`μ` redundant pair of fractional framing `f / μ`. -/
theorem redundantPairQuiver_adjMatrix (μ : ℕ+) (f : ℤ) :
    (redundantPairQuiver μ f).adjMatrix = Matrix.of ![![(f : ℚ) / (μ : ℚ), (f : ℚ) / (μ : ℚ)],
        ![(f : ℚ) / (μ : ℚ), ((f + 1 : ℤ) : ℚ) / (μ : ℚ)]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [GeneralizedQuiver.adjMatrix_apply]

/-- At zero framing `f = 0`, the adjacency matrix of the degree-`μ` redundant pair is
`!![0, 0; 0, 1/μ]`. -/
theorem redundantPairQuiver_adjMatrix_zero (μ : ℕ+) :
    (redundantPairQuiver μ 0).adjMatrix = Matrix.of ![![0, 0], ![0, 1 / (μ : ℚ)]] := by
  rw [redundantPairQuiver_adjMatrix]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Integral framing shift by `g` shifts `redundantPairQuiver μ f` to `f + g * μ`. -/
theorem redundantPairQuiver_frameShift (μ : ℕ+) (f g : ℤ) :
    (redundantPairQuiver μ f).frameShift g = redundantPairQuiver μ (f + g * (μ : ℤ)) := by
  ext i j <;> [simp; (fin_cases i <;> fin_cases j <;>
    simp [GeneralizedQuiver.frameShift_arrows_apply, add_right_comm]); simp]

/-- Unrefined cancellation for a standalone degree-`μ` redundant pair with fractional framing
`f / μ`: specializing `x₂ = q^{-μ} x₁` gives `1` at `r = 0` and `0` for `r > 0`. -/
theorem redundantPair_unrefined_cancel (μ : ℕ+) (f : ℤ) (r : ℕ) (q : Kˣ) (x₁ : K)
    (hq : qPochhammer ((q : K) ^ (2 * (μ : ℕ))) ((q : K) ^ (2 * (μ : ℕ))) r ≠ 0) :
    (∑ d ∈ Finset.range (r + 1),
        (redundantPairQuiver μ f).unrefinedCoeff q
          (Finsupp.single 0 d + Finsupp.single 1 (r - d)) *
        x₁ ^ d * (((q⁻¹ : Kˣ) : K) ^ (μ : ℕ) * x₁) ^ (r - d)) =
      if r = 0 then 1 else 0 := by
  let Q₀ : GeneralizedQuiver 0 := ⟨Fin.elim0, Matrix.of fun i _ ↦ Fin.elim0 i, Fin.elim0⟩
  have h := insertRedundantPair_unrefined_cancel (Q := Q₀)
    (by rw [GeneralizedQuiver.isSymmetric_iff_arrows_isSymm]; ext i; exact Fin.elim0 i)
    μ f Fin.elim0 0 r q hq
  rw [show insertRedundantPair Q₀ μ f Fin.elim0 = redundantPairQuiver μ f by
        ext i j <;> [fin_cases i <;> rfl; (fin_cases i <;> fin_cases j <;> rfl);
          fin_cases i <;> rfl],
    show Q₀.unrefinedCoeff q 0 = 1 by simp [GeneralizedQuiver.unrefinedCoeff_def,
      GeneralizedQuiver.diagExp_def, GeneralizedQuiver.quadExp_def]] at h
  rw [show (if r = 0 then (1 : K) else 0) = x₁ ^ r * (if r = 0 then 1 else 0) by
      split_ifs with hr <;> [subst hr; skip] <;> simp, ← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [show extendDimVec (0 : Fin 0 →₀ ℕ) d (r - d) =
        Finsupp.single 0 d + Finsupp.single 1 (r - d) by ext i; fin_cases i <;> simp,
    mul_pow, ← show x₁ ^ d * x₁ ^ (r - d) = x₁ ^ r by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hd))]]; ring

/-- `d_N`-pair partner variable `x₂ = x₁ a² q^{-2N - 1} (-t)`. -/
def dNPairVar (x₁ : K) (a q : Kˣ) (N : ℤ) (t : K) : K :=
  x₁ * (a : K) ^ 2 * (q : K) ^ (-2 * N - 1) * (-t)
lemma dNPairVar_def (x₁ : K) (a q : Kˣ) (N : ℤ) (t : K) :
    dNPairVar x₁ a q N t = x₁ * (a : K) ^ 2 * (q : K) ^ (-2 * N - 1) * (-t) := by rfl

/-- Specializing `a = q^N` in a `d_N` pair recovers `x₂ = x₁ q⁻¹ (-t)`. -/
theorem dNPairVar_spec_qPow (x₁ : K) (a q : Kˣ) (N : ℤ) (t : K) (ha : (a : K) = (q : K) ^ N) :
    dNPairVar x₁ a q N t = x₁ * ((q⁻¹ : Kˣ) : K) * (-t) := by
  rw [dNPairVar_def, ha, ← zpow_natCast ((q : K) ^ N) 2, ← zpow_mul, mul_assoc x₁,
    ← zpow_add₀ q.ne_zero, show N * (2 : ℕ) + (-2 * N - 1) = -1 by push_cast; ring,
    zpow_neg_one, Units.val_inv_eq_inv_val]

/-- At `N = 1`, `dNPairVar` yields the `sl_1`-pair relation `x₂ = x₁ a² q⁻³ (-t)`. -/
theorem dNPairVar_one (x₁ : K) (a q : Kˣ) (t : K) :
    dNPairVar x₁ a q 1 t = x₁ * (a : K) ^ 2 * ((q⁻¹ : Kˣ) : K) ^ 3 * (-t) := by
  rw [dNPairVar_def, show (-2 * 1 - 1 : ℤ) = -(3 : ℕ) by norm_num, zpow_neg, zpow_natCast,
    Units.val_inv_eq_inv_val, inv_pow]

/-- Degree-1 `sl_1` deformation at `μ = 1, f = 0`: setting `x₂ = x₁ q⁻¹ (-t)` yields the `r = 1`
linear term `(1 + t) / (1 - q²) * x₁`, vanishing at `t = -1`. -/
theorem degree_one_sl1_deformation (q : Kˣ) (t x₁ : K) (hq : 1 - (q : K) ^ 2 ≠ 0) :
    ((∑ d ∈ Finset.range 2,
        (redundantPairQuiver 1 0).unrefinedCoeff q
          (Finsupp.single 0 d + Finsupp.single 1 (1 - d)) *
        x₁ ^ d * (x₁ * ((q⁻¹ : Kˣ) : K) * (-t)) ^ (1 - d)) =
      (1 + t) / (1 - (q : K) ^ 2) * x₁) ∧
    (1 + (-1 : K)) / (1 - (q : K) ^ 2) * x₁ = 0 := by
  refine ⟨?_, by simp⟩; rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp [GeneralizedQuiver.unrefinedCoeff_def, GeneralizedQuiver.diagExp_single,
    GeneralizedQuiver.diagWeight_def, GeneralizedQuiver.quadExp_def,
    GeneralizedQuiver.quadWeight_def, Fin.sum_univ_two, Fin.prod_univ_two]
  field_simp [hq]; ring

/-! ### Prequivers and the general quiver-prequiver identity -/

/-- Adjacency matrix of a prequiver with `1` spectator node and `k` `sl_1`-pair nodes. -/
abbrev PrequiverMatrix (k : ℕ) := Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ

/-- First node `1 + 2 i` of the `i`-th `sl_1` pair inside `Fin (1 + 2 * k)`. -/
def pairFirst {k : ℕ} (i : Fin k) : Fin (1 + 2 * k) := ⟨1 + 2 * i.val, by omega⟩
/-- Second (partner) node `2 + 2 i` of the `i`-th `sl_1` pair inside `Fin (1 + 2 * k)`. -/
def pairSecond {k : ℕ} (i : Fin k) : Fin (1 + 2 * k) := ⟨2 + 2 * i.val, by omega⟩
@[simp] lemma pairFirst_val {k : ℕ} (i : Fin k) : (pairFirst i).val = 1 + 2 * i.val := by rfl
@[simp] lemma pairSecond_val {k : ℕ} (i : Fin k) : (pairSecond i).val = 2 + 2 * i.val := by rfl

/-- Expand a `(k + 1) × (k + 1)` prequiver adjacency matrix `Ccheck` into the `(1 + 2k) ×
(1 + 2k)` preferred `sl_1`-pair quiver matrix with blocks `F_i`, `D_i`, and `U_{ij}`. -/
def prequiverExpand {k : ℕ} (Ccheck : PrequiverMatrix k) :
    Matrix (Fin (1 + 2 * k)) (Fin (1 + 2 * k)) ℤ :=
  Matrix.of fun u v ↦
    let bu : Fin (k + 1) := ⟨(u.val + 1) / 2, by omega⟩
    let bv : Fin (k + 1) := ⟨(v.val + 1) / 2, by omega⟩
    let pu := u.val != 0 && u.val % 2 == 0; let pv := v.val != 0 && v.val % 2 == 0
    Ccheck bu bv + if bu < bv then if pu then 1 else 0
      else if bv < bu then if pv then 1 else 0 else if pu && pv then 1 else 0
lemma prequiverExpand_apply {k : ℕ} (Ccheck : PrequiverMatrix k) (u v : Fin (1 + 2 * k)) :
    prequiverExpand Ccheck u v =
      let bu : Fin (k + 1) := ⟨(u.val + 1) / 2, by omega⟩
      let bv : Fin (k + 1) := ⟨(v.val + 1) / 2, by omega⟩
      let pu := u.val != 0 && u.val % 2 == 0; let pv := v.val != 0 && v.val % 2 == 0
      Ccheck bu bv + if bu < bv then if pu then 1 else 0
        else if bv < bu then if pv then 1 else 0 else if pu && pv then 1 else 0 := by rfl

/-- Expansion of a symmetric prequiver matrix is symmetric. -/
theorem prequiverExpand_isSymm {k : ℕ} {Ccheck : PrequiverMatrix k} (hC : Ccheck.IsSymm) :
    (prequiverExpand Ccheck).IsSymm := by
  ext u v; simp only [Matrix.transpose_apply, prequiverExpand_apply]; rw [hC.apply]; congr 1
  by_cases h1 : (⟨(u.val + 1) / 2, by omega⟩ : Fin (k + 1)) < ⟨(v.val + 1) / 2, by omega⟩
  · simp [h1, not_lt.mpr h1.le]
  · by_cases h2 : (⟨(v.val + 1) / 2, by omega⟩ : Fin (k + 1)) < ⟨(u.val + 1) / 2, by omega⟩ <;>
      simp [h1, h2, Bool.and_comm]

/-- Block entry formulas (`F_i`, `D_i`, `U_{ij}`, and transposes) of `prequiverExpand`. -/
theorem prequiverExpand_blocks {k : ℕ} (Ccheck : PrequiverMatrix k) (i j : Fin k) :
    prequiverExpand Ccheck 0 0 = Ccheck 0 0 ∧
    prequiverExpand Ccheck 0 (pairFirst j) = Ccheck 0 j.succ ∧
    prequiverExpand Ccheck 0 (pairSecond j) = Ccheck 0 j.succ ∧
    prequiverExpand Ccheck (pairFirst i) 0 = Ccheck i.succ 0 ∧
    prequiverExpand Ccheck (pairSecond i) 0 = Ccheck i.succ 0 ∧
    prequiverExpand Ccheck (pairFirst i) (pairFirst j) = Ccheck i.succ j.succ ∧
    prequiverExpand Ccheck (pairFirst i) (pairSecond j) =
      Ccheck i.succ j.succ + (if j < i then 1 else 0) ∧
    prequiverExpand Ccheck (pairSecond i) (pairFirst j) =
      Ccheck i.succ j.succ + (if i < j then 1 else 0) ∧
    prequiverExpand Ccheck (pairSecond i) (pairSecond j) = Ccheck i.succ j.succ + 1 := by
  have hb0 : (⟨((0 : Fin (1 + 2 * k)).val + 1) / 2, by omega⟩ : Fin (k + 1)) = 0 :=
    Fin.ext (by simp)
  have hb1 (t : Fin k) : (⟨((pairFirst t).val + 1) / 2, by omega⟩ : Fin (k + 1)) = t.succ :=
    Fin.ext (by simp; omega)
  have hb2 (t : Fin k) : (⟨((pairSecond t).val + 1) / 2, by omega⟩ : Fin (k + 1)) = t.succ :=
    Fin.ext (by simp; omega)
  have hp0 : ((0 : Fin (1 + 2 * k)).val != 0 && (0 : Fin (1 + 2 * k)).val % 2 == 0) = false :=
    by simp
  have hp1 (t : Fin k) : ((pairFirst t).val != 0 && (pairFirst t).val % 2 == 0) = false := by simp
  have hp2 (t : Fin k) : ((pairSecond t).val != 0 && (pairSecond t).val % 2 == 0) = true :=
    by simp
  have hzL (u : Fin (1 + 2 * k)) :
      prequiverExpand Ccheck 0 u = Ccheck 0 ⟨(u.val + 1) / 2, by omega⟩ := by
    simp only [prequiverExpand_apply, hb0, hp0, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      not_lt_of_ge (Fin.zero_le _), ite_self, add_zero]
  have hzR (u : Fin (1 + 2 * k)) :
      prequiverExpand Ccheck u 0 = Ccheck ⟨(u.val + 1) / 2, by omega⟩ 0 := by
    simp only [prequiverExpand_apply, hb0, hp0, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      not_lt_of_ge (Fin.zero_le _), ite_self, add_zero]
  refine ⟨by rw [hzL, hb0], by rw [hzL, hb1], by rw [hzL, hb2], by rw [hzR, hb1],
    by rw [hzR, hb2], by simp only [prequiverExpand_apply, hb1, hp1, Bool.and_self,
      Bool.false_eq_true, ↓reduceIte, ite_self, add_zero], ?_, ?_,
    by simp only [prequiverExpand_apply, hb2, hp2, Bool.and_self, ↓reduceIte, ite_self]⟩
  · simp only [prequiverExpand_apply, hb1, hb2, hp1, hp2, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, Fin.succ_lt_succ_iff]
    rcases lt_trichotomy i j with hij | rfl | hji <;> [simp [hij, not_lt.mpr hij.le]; simp;
      simp [hji, not_lt.mpr hji.le]]
  · simp only [prequiverExpand_apply, hb1, hb2, hp1, hp2, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, Fin.succ_lt_succ_iff]
    rcases lt_trichotomy i j with hij | rfl | hji <;> [simp [hij]; simp;
      simp [hji, not_lt.mpr hji.le]]

/-- Integer quadratic form `d · C · d = ∑_{u, v} C_{u v} d_u d_v`. -/
def quadForm {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℕ) : ℤ :=
  ∑ u : Fin n, ∑ v : Fin n, C u v * (d u : ℤ) * (d v : ℤ)
lemma quadForm_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℕ) :
    quadForm C d = ∑ u : Fin n, ∑ v : Fin n, C u v * (d u : ℤ) * (d v : ℤ) := by rfl

/-- Expanded dimension vector splitting each `dc i.succ` into `(dc i.succ - db i, db i)`. -/
def prequiverDimVec {k : ℕ} (dc : Fin (k + 1) → ℕ) (db : Fin k → ℕ) : Fin (1 + 2 * k) → ℕ :=
  fun u ↦ if h0 : u.val = 0 then dc 0 else if u.val % 2 = 0 then db ⟨(u.val - 1) / 2, by omega⟩
    else dc ⟨(u.val + 1) / 2, by omega⟩ - db ⟨(u.val - 1) / 2, by omega⟩
lemma prequiverDimVec_def {k : ℕ} (dc : Fin (k + 1) → ℕ) (db : Fin k → ℕ) (u : Fin (1 + 2 * k)) :
    prequiverDimVec dc db u = if h0 : u.val = 0 then dc 0
      else if u.val % 2 = 0 then db ⟨(u.val - 1) / 2, by omega⟩
      else dc ⟨(u.val + 1) / 2, by omega⟩ - db ⟨(u.val - 1) / 2, by omega⟩ := by rfl
@[simp] lemma prequiverDimVec_zero {k : ℕ} (dc : Fin (k + 1) → ℕ) (db : Fin k → ℕ) :
    prequiverDimVec dc db 0 = dc 0 := by simp [prequiverDimVec_def]
@[simp] lemma prequiverDimVec_pairFirst {k : ℕ} (dc : Fin (k + 1) → ℕ) (db : Fin k → ℕ)
    (i : Fin k) : prequiverDimVec dc db (pairFirst i) = dc i.succ - db i := by
  simp only [prequiverDimVec_def, pairFirst_val, show 1 + 2 * i.val ≠ 0 by omega, ↓reduceDIte,
    show (1 + 2 * i.val) % 2 ≠ 0 by omega, ↓reduceIte]; congr 2 <;> ext <;> simp; omega
@[simp] lemma prequiverDimVec_pairSecond {k : ℕ} (dc : Fin (k + 1) → ℕ) (db : Fin k → ℕ)
    (i : Fin k) : prequiverDimVec dc db (pairSecond i) = db i := by
  simp only [prequiverDimVec_def, pairSecond_val, show 2 + 2 * i.val ≠ 0 by omega, ↓reduceDIte,
    show (2 + 2 * i.val) % 2 = 0 by omega, ↓reduceIte]; congr 1; ext; simp; omega

@[to_additive sum_fin_one_add_two_mul]
private lemma prod_fin_one_add_two_mul {M : Type*} [CommMonoid M] {k : ℕ}
    (f : Fin (1 + 2 * k) → M) :
    (∏ u : Fin (1 + 2 * k), f u) = f 0 * ∏ i : Fin k, (f (pairFirst i) * f (pairSecond i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (Fin.last (1 + 2 * k)).castSucc = pairFirst (Fin.last k) := Fin.ext (by simp)
    have h2 : Fin.last (1 + 2 * k + 1) = pairSecond (Fin.last k) := Fin.ext (by simp; omega)
    calc (∏ u : Fin (1 + 2 * (k + 1)), f u)
        = (∏ u : Fin (1 + 2 * k + 1), f u.castSucc) * f (Fin.last (1 + 2 * k + 1)) :=
          Fin.prod_univ_castSucc (n := 1 + 2 * k + 1) (f := f)
      _ = _ := by
          rw [Fin.prod_univ_castSucc (n := 1 + 2 * k) (f := fun u ↦ f u.castSucc), h1, h2,
            mul_assoc, ih (fun u ↦ f u.castSucc.castSucc), Fin.prod_univ_castSucc, mul_assoc]; rfl

/-- Exact quadratic-form decomposition for `prequiverExpand`:
`d · (prequiverExpand Ccheck) · d = dc · Ccheck · dc + ∑_i (db_i^2 + 2 db_i ∑_{j > i} dc_{j+1})`.
-/
theorem prequiverExpand_quadForm {k : ℕ} (Ccheck : PrequiverMatrix k) (dc : Fin (k + 1) → ℕ)
    (db : Fin k → ℕ) (hdb : ∀ i : Fin k, db i ≤ dc i.succ) :
    quadForm (prequiverExpand Ccheck) (prequiverDimVec dc db) =
      quadForm Ccheck dc +
        ∑ i : Fin k, ((db i : ℤ) ^ 2 + 2 * (db i : ℤ) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), (dc j.succ : ℤ)) := by
  let d := prequiverDimVec dc db
  let t (u v : Fin (1 + 2 * k)) : ℤ := prequiverExpand Ccheck u v * (d u : ℤ) * (d v : ℤ)
  let tc (I J : Fin (k + 1)) : ℤ := Ccheck I J * (dc I : ℤ) * (dc J : ℤ)
  have hsum (i : Fin k) : (d (pairFirst i) : ℤ) + (d (pairSecond i) : ℤ) = dc i.succ := by
    simp only [d, prequiverDimVec_pairFirst, prequiverDimVec_pairSecond, Int.ofNat_sub (hdb i)]
    ring
  rw [quadForm_def]; change ∑ u, ∑ v, t u v = _
  rw [sum_fin_one_add_two_mul]; simp_rw [sum_fin_one_add_two_mul (f := t _)]
  trans (tc 0 0 + ∑ j : Fin k, tc 0 j.succ) +
      ∑ i : Fin k, ((tc i.succ 0 + ∑ j : Fin k, tc i.succ j.succ) + ((db i : ℤ) ^ 2 +
        (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), (db i : ℤ) * (dc j.succ : ℤ)) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j < i), (dc i.succ : ℤ) * (db j : ℤ))))
  · refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ ↦ ?_))
      (Finset.sum_congr rfl fun i _ ↦ ?_)
    · dsimp only [t, tc]; rw [prequiverExpand_apply]; simp [d]
    · obtain ⟨_, h01, h02, _⟩ := prequiverExpand_blocks Ccheck j j
      dsimp only [t, tc]; rw [h01, h02, ← mul_add, hsum j]; simp [d]
    · obtain ⟨_, _, _, h10, h20, _⟩ := prequiverExpand_blocks Ccheck i i
      rw [show ∀ a b c e : ℤ, (a + b) + (c + e) = (a + c) + (b + e) by intros; ring,
        show t (pairFirst i) 0 + t (pairSecond i) 0 = tc i.succ 0 by
          dsimp only [t, tc]; rw [h10, h20, ← hsum i]; simp only [d, prequiverDimVec_zero]; ring,
        ← Finset.sum_add_distrib]
      trans tc i.succ 0 + ∑ j : Fin k, (tc i.succ j.succ +
          ((if j = i then (db i : ℤ) ^ 2 else 0) +
            (if i < j then (db i : ℤ) * (dc j.succ : ℤ) else 0) +
            (if j < i then (dc i.succ : ℤ) * (db j : ℤ) else 0)))
      · refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
        obtain ⟨_, _, _, _, _, h11, h12, h21, h22⟩ := prequiverExpand_blocks Ccheck i j
        dsimp only [t, tc]; rw [h11, h12, h21, h22]
        have hd1 := hsum i; have hd2 := hsum j
        have hbi : (d (pairSecond i) : ℤ) = (db i : ℤ) := by simp [d]
        have hbj : (d (pairSecond j) : ℤ) = (db j : ℤ) := by simp [d]
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp only [hij, ne_of_gt hij, not_lt.mpr hij.le, ↓reduceIte, add_zero]
          rw [← hd1, ← hd2, ← hbi]; ring
        · simp only [lt_irrefl, ↓reduceIte, add_zero]; rw [← hd1, ← hbi]; ring
        · simp only [hji, ne_of_lt hji, not_lt.mpr hji.le, ↓reduceIte, add_zero]
          rw [← hd1, ← hd2, ← hbj]; ring
      · simp_rw [Finset.sum_add_distrib]
        rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ i) h),
          ← Finset.sum_filter, ← Finset.sum_filter]; ring
  · simp_rw [Finset.sum_add_distrib]
    rw [← add_assoc, show (tc 0 0 + ∑ j : Fin k, tc 0 j.succ) + (∑ i : Fin k, tc i.succ 0 +
          ∑ i : Fin k, ∑ j : Fin k, tc i.succ j.succ) = quadForm Ccheck dc by
        rw [quadForm_def]; change _ = ∑ I, ∑ J, tc I J
        rw [Fin.sum_univ_succ]; simp_rw [Fin.sum_univ_succ]; rw [Finset.sum_add_distrib],
      show (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j < i),
            (dc i.succ : ℤ) * (db j : ℤ)) =
          ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j),
            (db i : ℤ) * (dc j.succ : ℤ) by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring,
      add_assoc (∑ i : Fin k, (db i : ℤ) ^ 2)]
    refine congrArg (quadForm Ccheck dc + ·) (congrArg _ ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum]; ring

/-- General quiver-prequiver coefficient identity: for every `k : ℕ`, every prequiver matrix
`Ccheck`, every prequiver dimension vector `dc : Fin (k + 1) → ℕ`, and generic `q : Kˣ`, summing
the expanded `(1 + 2k)`-node quiver over all `sl_1`-pair splittings reproduces
`(-a² q⁻² t; q²)_{dc_1 + ... + dc_k} (-q)^{dc · Ccheck · dc} / ∏ (q²; q²)_{dc_i}`. -/
theorem prequiver_eq_quiver_coeff {k : ℕ} (Ccheck : PrequiverMatrix k) (dc : Fin (k + 1) → ℕ)
    (a q t : Kˣ) (hq : IsQGeneric q) :
    (∑ db ∈ Finset.univ.pi (fun i : Fin k ↦ Finset.range (dc i.succ + 1)),
        (-(q : K)) ^ (quadForm (prequiverExpand Ccheck)
          (prequiverDimVec dc fun i ↦ db i (Finset.mem_univ i))) *
        ((a : K) ^ 2 * ((q⁻¹ : Kˣ) : K) ^ 3 * (-(t : K))) ^
          (∑ i : Fin k, db i (Finset.mem_univ i)) /
        ∏ u : Fin (1 + 2 * k),
          qPochhammer ((q : K) ^ 2) ((q : K) ^ 2)
            (prequiverDimVec dc (fun i ↦ db i (Finset.mem_univ i)) u)) =
      qPochhammer (-((a : K) ^ 2) * ((q⁻¹ : Kˣ) : K) ^ 2 * (t : K)) ((q : K) ^ 2)
          (∑ i : Fin k, dc i.succ) *
        (-(q : K)) ^ (quadForm Ccheck dc) /
        ∏ i : Fin (k + 1), qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) (dc i) := by
  let q2 : K := (q : K) ^ 2; let P (n : ℕ) : K := qPochhammer q2 q2 n
  let u0 : K := (a : K) ^ 2 * ((q⁻¹ : Kˣ) : K) ^ 3 * (-(t : K))
  let z0 : K := -((a : K) ^ 2) * ((q⁻¹ : Kˣ) : K) ^ 2 * (t : K)
  let suf (i : Fin k) : ℕ := ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), dc j.succ
  let term (i : Fin k) (b : ℕ) : K :=
    (-1 : K) ^ b * q2 ^ (b.choose 2) * (z0 * q2 ^ (suf i)) ^ b / (P b * P (dc i.succ - b))
  have hnegq : (-(q : K)) ≠ 0 := neg_ne_zero.mpr q.ne_zero
  have hu0 : u0 = ((q⁻¹ : Kˣ) : K) * z0 := by dsimp only [u0, z0]; ring
  trans ((-(q : K)) ^ (quadForm Ccheck dc) / P (dc 0)) *
      ∑ db ∈ Finset.univ.pi (fun i : Fin k ↦ Finset.range (dc i.succ + 1)),
        ∏ i : Fin k, term i (db i (Finset.mem_univ i))
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun db hdb_mem ↦ ?_
    let fdb : Fin k → ℕ := fun i ↦ db i (Finset.mem_univ i)
    have hdb (i : Fin k) : fdb i ≤ dc i.succ :=
      Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_pi.mp hdb_mem i (Finset.mem_univ i)))
    rw [prequiverExpand_quadForm Ccheck dc fdb hdb, zpow_add₀ hnegq, prod_fin_one_add_two_mul,
      prequiverDimVec_zero]
    simp only [prequiverDimVec_pairFirst, prequiverDimVec_pairSecond, term]
    have hpow : (-(q : K)) ^ (∑ i : Fin k, ((fdb i : ℤ) ^ 2 +
          2 * (fdb i : ℤ) * ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), (dc j.succ : ℤ))) *
        u0 ^ (∑ i : Fin k, fdb i) =
      ∏ i : Fin k, ((-1 : K) ^ (fdb i) * q2 ^ ((fdb i).choose 2) *
        (z0 * q2 ^ (suf i)) ^ (fdb i)) := by
      rw [← prod_zpow_eq_zpow_sum Finset.univ hnegq, ← Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [show (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), (dc j.succ : ℤ)) = (suf i : ℤ)
          by simp [suf], zpow_add₀ hnegq, neg_zpow_two_mul, mul_comm (fdb i), pow_mul,
        hu0, mul_pow ((q⁻¹ : Kˣ) : K) z0, mul_pow z0]
      linear_combination (z0 ^ (fdb i) * (q2 ^ (suf i)) ^ (fdb i)) *
        neg_q_zpow_sq_mul_inv q (fdb i)
    rw [mul_assoc ((-(q : K)) ^ (quadForm Ccheck dc)), hpow, Finset.prod_div_distrib,
      mul_div_mul_comm]
    congr 2; exact Finset.prod_congr rfl fun _ _ ↦ mul_comm _ _
  · rw [← prod_qPochhammer_suffix z0 q2 (fun i ↦ dc i.succ), Fin.prod_univ_succ]
    trans ((-(q : K)) ^ (quadForm Ccheck dc) / P (dc 0)) *
        ∏ i : Fin k, (qPochhammer (z0 * q2 ^ (suf i)) q2 (dc i.succ) / P (dc i.succ))
    · refine congrArg _ (Eq.symm ?_)
      rw [Finset.prod_congr rfl fun i _ ↦ (sum_qBinomial_finite' (z0 * q2 ^ (suf i))
          (qPochhammer_sq_ne_zero_of_isQGeneric hq _)).symm, Finset.prod_sum]
      exact Finset.sum_congr rfl fun f _ ↦ Finset.prod_attach Finset.univ fun i ↦
        term i (f i (Finset.mem_univ i))
    · rw [Finset.prod_div_distrib]; ring

/-- Standard-quiver form of `prequiver_eq_quiver_coeff` via `GeneralizedQuiver.ofMatrix`. -/
theorem prequiver_eq_quiver_unrefinedCoeff {k : ℕ} {Ccheck : PrequiverMatrix k}
    (hC : Ccheck.IsSymm) (dc : Fin (k + 1) → ℕ) (a q t : Kˣ) (hq : IsQGeneric q) :
    (∑ db ∈ Finset.univ.pi (fun i : Fin k ↦ Finset.range (dc i.succ + 1)),
        (GeneralizedQuiver.ofMatrix (prequiverExpand Ccheck)).unrefinedCoeff q
          (Finsupp.equivFunOnFinite.symm (prequiverDimVec dc fun i ↦ db i (Finset.mem_univ i))) *
        ((a : K) ^ 2 * ((q⁻¹ : Kˣ) : K) ^ 3 * (-(t : K))) ^
          (∑ i : Fin k, db i (Finset.mem_univ i))) =
      qPochhammer (-((a : K) ^ 2) * ((q⁻¹ : Kˣ) : K) ^ 2 * (t : K)) ((q : K) ^ 2)
          (∑ i : Fin k, dc i.succ) *
        (GeneralizedQuiver.ofMatrix Ccheck).unrefinedCoeff q (Finsupp.equivFunOnFinite.symm dc) :=
  by
  have hof {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hS : C.IsSymm) (d : Fin n → ℕ) :
      (GeneralizedQuiver.ofMatrix C).unrefinedCoeff q (Finsupp.equivFunOnFinite.symm d) =
        (-(q : K)) ^ (quadForm C d) /
          ∏ u : Fin n, qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) (d u) := by
    rw [GeneralizedQuiver.standardQuiver_unrefinedCoeff_eq_efimov
      (by rw [GeneralizedQuiver.isSymmetric_iff_arrows_isSymm, GeneralizedQuiver.ofMatrix_arrows]
          exact hS) (GeneralizedQuiver.isStandard_ofMatrix _) hq]
    simp [quadForm_def, Finset.prod_inv_distrib, div_eq_mul_inv]
  simp_rw [hof (prequiverExpand_isSymm hC), hof hC, div_mul_eq_mul_div]
  rw [prequiver_eq_quiver_coeff Ccheck dc a q t hq]; ring

/-! ### Trefoil specialization and unlinking -/

/-- The `2 × 2` prequiver adjacency matrix for the trefoil knot. -/
def trefoilPrequiver : PrequiverMatrix 1 := Matrix.of ![![0, 1], ![1, 2]]
lemma trefoilPrequiver_def : trefoilPrequiver = Matrix.of ![![0, 1], ![1, 2]] := by rfl

/-- The `3 × 3` quiver adjacency matrix for the trefoil knot. -/
def trefoilQuiverMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![0, 1, 1], ![1, 2, 2], ![1, 2, 3]]
lemma trefoilQuiverMatrix_def :
    trefoilQuiverMatrix = Matrix.of ![![0, 1, 1], ![1, 2, 2], ![1, 2, 3]] := by rfl

/-- Symmetry of the trefoil prequiver. -/
theorem trefoilPrequiver_isSymm : trefoilPrequiver.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Expanding `trefoilPrequiver` reproduces `trefoilQuiverMatrix` identically. -/
theorem prequiverExpand_trefoil : prequiverExpand trefoilPrequiver = trefoilQuiverMatrix := by
  ext u v; fin_cases u <;> fin_cases v <;>
    simp [prequiverExpand_apply, trefoilPrequiver_def, trefoilQuiverMatrix_def]

/-- Trefoil specialization of `prequiver_eq_quiver_coeff` (`k = 1`). -/
theorem trefoil_prequiver_eq_quiver_coeff (dc : Fin 2 → ℕ) (a q t : Kˣ) (hq : IsQGeneric q) :
    (∑ b ∈ Finset.range (dc 1 + 1),
        (-(q : K)) ^ (quadForm trefoilQuiverMatrix ![dc 0, dc 1 - b, b]) *
        ((a : K) ^ 2 * ((q⁻¹ : Kˣ) : K) ^ 3 * (-(t : K))) ^ b /
        (qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) (dc 0) *
          qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) (dc 1 - b) *
          qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) b)) =
      qPochhammer (-((a : K) ^ 2) * ((q⁻¹ : Kˣ) : K) ^ 2 * (t : K)) ((q : K) ^ 2) (dc 1) *
        (-(q : K)) ^ (quadForm trefoilPrequiver dc) /
        (qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) (dc 0) *
          qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) (dc 1)) := by
  have h := prequiver_eq_quiver_coeff trefoilPrequiver dc a q t hq
  rw [prequiverExpand_trefoil, Fin.sum_univ_one, Fin.prod_univ_two,
    show Fin.succ (0 : Fin 1) = (1 : Fin 2) from rfl] at h
  rw [← h]; refine Finset.sum_bij (fun b _ _ _ ↦ b)
    (fun b hb ↦ Finset.mem_pi.mpr fun i _ ↦ by fin_cases i; exact hb)
    (fun _ _ _ _ heq ↦ congrFun (congrFun heq 0) (Finset.mem_univ 0))
    (fun f hf ↦ ⟨f 0 (Finset.mem_univ 0), Finset.mem_pi.mp hf 0 (Finset.mem_univ 0), by
      funext i hi; fin_cases i; rfl⟩) (fun b _ ↦ ?_)
  rw [show prequiverDimVec dc (fun _ : Fin 1 ↦ b) = ![dc 0, dc 1 - b, b] by
      funext u; fin_cases u <;> simp [prequiverDimVec_def],
    Fin.sum_univ_one, Fin.prod_univ_three]; rfl

/-- The `3 × 3` linked prequiver matrix for the trefoil with an extra `x`-independent node. -/
def trefoilLinkedMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![0, 1, 0], ![1, 2, 1], ![0, 1, 0]]
lemma trefoilLinkedMatrix_def :
    trefoilLinkedMatrix = Matrix.of ![![0, 1, 0], ![1, 2, 1], ![0, 1, 0]] := by rfl

/-- The `4 × 4` unlinked trefoil quiver matrix with detached fourth (`x`-independent) node. -/
def trefoilUnlinkedMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![0, 1, 1, 0], ![1, 2, 2, 0], ![1, 2, 3, 0], ![0, 0, 0, 0]]
lemma trefoilUnlinkedMatrix_def : trefoilUnlinkedMatrix =
    Matrix.of ![![0, 1, 1, 0], ![1, 2, 2, 0], ![1, 2, 3, 0], ![0, 0, 0, 0]] := by rfl

/-- In `trefoilUnlinkedMatrix`, the fourth node is detached and the leading `3 × 3` block equals
`trefoilQuiverMatrix`, splitting the `4`-node quadratic form. -/
theorem trefoilUnlinkedMatrix_detached (d : Fin 4 → ℕ) :
    (∀ i : Fin 3, trefoilUnlinkedMatrix i.castSucc 3 = 0 ∧
      trefoilUnlinkedMatrix 3 i.castSucc = 0) ∧ trefoilUnlinkedMatrix 3 3 = 0 ∧
    (∀ i j : Fin 3, trefoilUnlinkedMatrix i.castSucc j.castSucc = trefoilQuiverMatrix i j) ∧
    quadForm trefoilUnlinkedMatrix d = quadForm trefoilQuiverMatrix (fun i ↦ d i.castSucc) :=
  ⟨fun i ↦ by fin_cases i <;> simp [trefoilUnlinkedMatrix_def], rfl,
    fun i j ↦ by fin_cases i <;> fin_cases j <;>
      simp [trefoilUnlinkedMatrix_def, trefoilQuiverMatrix_def],
    by simp [quadForm_def, Fin.sum_univ_four, Fin.sum_univ_three, trefoilUnlinkedMatrix_def,
      trefoilQuiverMatrix_def]⟩

private lemma qPochhammer_ne_zero_of_le {Q : K} {m n : ℕ} (hmn : m ≤ n)
    (hn : qPochhammer Q Q n ≠ 0) : qPochhammer Q Q m ≠ 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [qPochhammer_add] at hn; exact left_ne_zero_of_mul hn

private lemma sum_qBinom_div_qPochhammer {Q : K} (n m : ℕ) (hQm : qPochhammer Q Q m ≠ 0) :
    (∑ b ∈ Finset.range (m + 1),
        (-1 : K) ^ b * Q ^ (b.choose 2) * qBinom Q n b / qPochhammer Q Q (m - b)) =
      Q ^ (n * m) / qPochhammer Q Q m := by
  induction n with
  | zero => rw [Finset.sum_range_succ']; simp
  | succ n ih =>
    cases m with
    | zero => simp
    | succ m =>
      let P (k : ℕ) : K := qPochhammer Q Q k
      let c (b : ℕ) : K := (-1 : K) ^ b * Q ^ (b.choose 2) * qBinom Q n b
      let g (k b : ℕ) : K := c b * Q ^ b / P (k - b)
      trans Q ^ (m + 1) * ∑ b ∈ Finset.range (m + 2), c b / P (m + 1 - b)
      · trans (∑ b ∈ Finset.range (m + 2), g (m + 1) b) - ∑ b ∈ Finset.range (m + 1), g m b
        · rw [Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ' _ (m + 1),
            show (-1 : K) ^ 0 * Q ^ (0 : ℕ).choose 2 * qBinom Q (n + 1) 0 / P (m + 1 - 0) =
              g (m + 1) 0 by simp [g, c], add_sub_right_comm, ← Finset.sum_sub_distrib]
          refine congrArg (· + _) (Finset.sum_congr rfl fun b _ ↦ ?_)
          dsimp only [g, c]; rw [qBinom_succ_succ, show m + 1 - (b + 1) = m - b by omega,
            show (b + 1).choose 2 = b.choose 2 + b by
              rw [Nat.choose_succ_succ' b 1, Nat.choose_one_right, add_comm],
            pow_add Q, pow_succ (-1 : K) b, pow_succ Q b]; ring
        · rw [Finset.sum_range_succ (g (m + 1)) (m + 1), add_sub_right_comm,
            ← Finset.sum_sub_distrib, Finset.sum_range_succ _ (m + 1), mul_add, Finset.mul_sum]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun b hb ↦ ?_) (by simp [g, P, mul_comm])
          have hbm : b ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
          have h1 : P (m + 1 - b) ≠ 0 := qPochhammer_ne_zero_of_le (by omega) hQm
          have h0 : P (m - b) ≠ 0 := qPochhammer_ne_zero_of_le (by omega) hQm
          dsimp only [g, P] at h1 h0 ⊢
          rw [show m + 1 - b = (m - b) + 1 by omega, qPochhammer_succ_right] at h1 ⊢
          field_simp [h0, right_ne_zero_of_mul h1]
          have hpow : Q ^ b * Q ^ (m - b + 1) = Q ^ (m + 1) := by
            rw [← pow_add]; congr 1; omega
          linear_combination c b * hpow
      · rw [ih, ← mul_div_assoc, ← pow_add]; congr 2; ring

/-- Exact unlinking coefficient identity for the trefoil prequiver: for every `(n₀, n₁, m)` and
generic `q : Kˣ`, the coefficient of `x₀^{n₀} x₁^{n₁} u^m` in `P_{linked}(x₀, x₁, u)` equals
its coefficient in `P_{unlinked}(x₀, x₁, q⁻¹ x₁ u, u)`. -/
theorem trefoil_unlinking_coeff_eq (n₀ n₁ m : ℕ) (q : Kˣ) (hq : IsQGeneric q) :
    (-(q : K)) ^ (quadForm trefoilLinkedMatrix ![n₀, n₁, m]) /
        (qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) n₀ *
          qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) n₁ *
          qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) m) =
      ∑ b ∈ Finset.range (min n₁ m + 1),
        (-(q : K)) ^ (quadForm trefoilUnlinkedMatrix ![n₀, n₁ - b, b, m - b]) *
          ((q⁻¹ : Kˣ) : K) ^ b /
        (qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) n₀ *
          qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) (n₁ - b) *
          qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) b *
          qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) (m - b)) := by
  let q2 : K := (q : K) ^ 2; let P (k : ℕ) : K := qPochhammer q2 q2 k
  have hP (k : ℕ) : P k ≠ 0 := qPochhammer_sq_ne_zero_of_isQGeneric hq k
  have hconv : (∑ b ∈ Finset.range (min n₁ m + 1),
        (-1 : K) ^ b * q2 ^ (b.choose 2) * qBinom q2 n₁ b / P (m - b)) = q2 ^ (n₁ * m) / P m := by
    rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right n₁ m)))
      fun b hb hbnot ↦ by
        rw [qBinom_eq_zero_of_lt q2 (by simp only [Finset.mem_range] at hb hbnot; omega)]; simp]
    exact sum_qBinom_div_qPochhammer n₁ m (hP m)
  change _ / (P n₀ * P n₁ * P m) = ∑ b ∈ _, _ / (P n₀ * P (n₁ - b) * P b * P (m - b))
  rw [show (-(q : K)) ^ (quadForm trefoilLinkedMatrix ![n₀, n₁, m]) / (P n₀ * P n₁ * P m) =
        ((-(q : K)) ^ (2 * (n₀ : ℤ) * (n₁ : ℤ) + 2 * (n₁ : ℤ) ^ 2) / (P n₀ * P n₁)) *
          (q2 ^ (n₁ * m) / P m) by
      rw [show quadForm trefoilLinkedMatrix ![n₀, n₁, m] =
            2 * (n₀ : ℤ) * (n₁ : ℤ) + 2 * (n₁ : ℤ) ^ 2 + 2 * (n₁ : ℤ) * (m : ℤ) by
          simp [quadForm_def, Fin.sum_univ_three, trefoilLinkedMatrix_def]; ring,
        zpow_add₀ (neg_ne_zero.mpr q.ne_zero), neg_zpow_two_mul]; dsimp only [q2]; ring,
    ← hconv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hbn : b ≤ n₁ := by have := Finset.mem_range.mp hb; omega
  have hqbin : qBinom q2 n₁ b = P n₁ / (P b * P (n₁ - b)) := by
    have h1 := hP b; have h2 := hP (n₁ - b)
    simp only [P, qPochhammer_eq_tauCeti] at h1 h2 ⊢
    exact QCalculus.qBinom_eq_qPochhammer_div hbn h1 h2
  conv_rhs =>
    rw [show quadForm trefoilUnlinkedMatrix ![n₀, n₁ - b, b, m - b] =
          2 * (n₀ : ℤ) * (n₁ : ℤ) + 2 * (n₁ : ℤ) ^ 2 + (b : ℤ) ^ 2 by
        simp [quadForm_def, Fin.sum_univ_four, trefoilUnlinkedMatrix_def, Int.ofNat_sub hbn]
        ring,
      zpow_add₀ (neg_ne_zero.mpr q.ne_zero), mul_assoc, neg_q_zpow_sq_mul_inv q b]
  rw [hqbin]; field_simp [hP n₀, hP n₁, hP b, hP (n₁ - b), hP (m - b)]; rfl

/-- Reconstruction of `Ccheck` from `prequiverExpand Ccheck`: `prequiverExpand` is injective on
`(k + 1) × (k + 1)` integer matrices. -/
theorem prequiverExpand_injective {k : ℕ} :
    Function.Injective (prequiverExpand (k := k)) := by
  intro C₁ C₂ h
  ext I J
  refine Fin.cases ?_ (fun i ↦ ?_) I <;> refine Fin.cases ?_ (fun j ↦ ?_) J
  · simpa [prequiverExpand_apply] using congrFun (congrFun h 0) 0
  · have h1 := (prequiverExpand_blocks C₁ j j).2.1
    have h2 := (prequiverExpand_blocks C₂ j j).2.1
    rw [← h1, ← h2, h]
  · have h1 := (prequiverExpand_blocks C₁ i i).2.2.2.1
    have h2 := (prequiverExpand_blocks C₂ i i).2.2.2.1
    rw [← h1, ← h2, h]
  · have h1 := (prequiverExpand_blocks C₁ i j).2.2.2.2.2.1
    have h2 := (prequiverExpand_blocks C₂ i j).2.2.2.2.2.1
    rw [← h1, ← h2, h]

/-- Expanded `(1 + 2k)`-node `KnotChangeOfVars` induced by prequiver change-of-variables data
`cv : KnotChangeOfVars (k + 1)`, implementing `x_0 = x̌_0`, `x_{2i-1} = x̌_i`, and
`x_{2i} = x̌_i a² q⁻³ (-t)`. -/
def prequiverChangeOfVars {k : ℕ} (cv : KnotChangeOfVars (k + 1)) :
    KnotChangeOfVars (1 + 2 * k) where
  aDeg u := cv.aDeg ⟨(u.val + 1) / 2, by omega⟩ +
    if u.val != 0 && u.val % 2 == 0 then 2 else 0
  qDeg u := cv.qDeg ⟨(u.val + 1) / 2, by omega⟩ -
    if u.val != 0 && u.val % 2 == 0 then 2 else 0

@[simp] lemma prequiverChangeOfVars_zero {k : ℕ} (cv : KnotChangeOfVars (k + 1)) :
    (prequiverChangeOfVars cv).aDeg 0 = cv.aDeg 0 ∧
      (prequiverChangeOfVars cv).qDeg 0 = cv.qDeg 0 := by
  simp [prequiverChangeOfVars]

lemma prequiverChangeOfVars_pair {k : ℕ} (cv : KnotChangeOfVars (k + 1)) (i : Fin k) :
    (prequiverChangeOfVars cv).aDeg (pairFirst i) = cv.aDeg i.succ ∧
    (prequiverChangeOfVars cv).qDeg (pairFirst i) = cv.qDeg i.succ ∧
    (prequiverChangeOfVars cv).aDeg (pairSecond i) = cv.aDeg i.succ + 2 ∧
    (prequiverChangeOfVars cv).qDeg (pairSecond i) = cv.qDeg i.succ - 2 := by
  have hb1 : (⟨((pairFirst i).val + 1) / 2, by omega⟩ : Fin (k + 1)) = i.succ :=
    Fin.ext (by simp; omega)
  have hb2 : (⟨((pairSecond i).val + 1) / 2, by omega⟩ : Fin (k + 1)) = i.succ :=
    Fin.ext (by simp; omega)
  have hp1 : (((pairFirst i).val != 0 && (pairFirst i).val % 2 == 0)) = false := by simp
  have hp2 : (((pairSecond i).val != 0 && (pairSecond i).val % 2 == 0)) = true := by simp
  dsimp only [prequiverChangeOfVars]
  rw [hb1, hb2, hp1, hp2]
  simp

/-- Standard (`μ_i = 1`, `x_i ~ x`) knots-quivers representation over a characteristic-zero field
`K` of a symmetrically colored HOMFLY-PT superpolynomial family `P_r(a, q, t)`. -/
def HasStandardQuiverRepresentation (P : ℕ → Kˣ → Kˣ → Kˣ → K) : Prop :=
  CharZero K ∧
    ∃ (m : ℕ) (C : Matrix (Fin m) (Fin m) ℤ) (cv : KnotChangeOfVars m),
      C.IsSymm ∧
        ∀ (a q t : Kˣ) (r : ℕ), IsQTGeneric q t →
          (GeneralizedQuiver.ofMatrix C).specializedCoeff cv a q t r =
            P r a q t / qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) r

/-- Explicit unfolding of `HasStandardQuiverRepresentation`. -/
lemma hasStandardQuiverRepresentation_iff (P : ℕ → Kˣ → Kˣ → Kˣ → K) :
    HasStandardQuiverRepresentation P ↔
      CharZero K ∧
        ∃ (m : ℕ) (C : Matrix (Fin m) (Fin m) ℤ) (cv : KnotChangeOfVars m),
          C.IsSymm ∧
            ∀ (a q t : Kˣ) (r : ℕ), IsQTGeneric q t →
              (GeneralizedQuiver.ofMatrix C).specializedCoeff cv a q t r =
                P r a q t / qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) r := Iff.rfl

/-- Prequiver conjecture over a characteristic-zero field `K` for a symmetrically colored
HOMFLY-PT superpolynomial family `P_r(a, q, t)`: if `P` admits a standard (`x_i ~ x`) quiver
representation, then `P` admits a preferred `sl_1`-pair quiver representation expanded from a
symmetric prequiver `Ccheck` with spectator entry `Ccheck 0 0 = 0`, unique across all pair counts
`k'` up to relabeling of the `sl_1` pairs. -/
def PrequiverConjecture (P : ℕ → Kˣ → Kˣ → Kˣ → K) : Prop :=
  CharZero K ∧
    (HasStandardQuiverRepresentation P →
      ∃ (k : ℕ) (Ccheck : PrequiverMatrix k) (cv : KnotChangeOfVars (k + 1)),
        Ccheck.IsSymm ∧ Ccheck 0 0 = 0 ∧
          (∀ (a q t : Kˣ) (r : ℕ), IsQTGeneric q t →
            (GeneralizedQuiver.ofMatrix (prequiverExpand Ccheck)).specializedCoeff
                (prequiverChangeOfVars cv) a q t r =
              P r a q t / qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) r) ∧
          ∀ (k' : ℕ) (Ccheck' : PrequiverMatrix k') (cv' : KnotChangeOfVars (k' + 1)),
            Ccheck'.IsSymm → Ccheck' 0 0 = 0 →
            (∀ (a q t : Kˣ) (r : ℕ), IsQTGeneric q t →
              (GeneralizedQuiver.ofMatrix (prequiverExpand Ccheck')).specializedCoeff
                  (prequiverChangeOfVars cv') a q t r =
                P r a q t / qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) r) →
            ∃ e : Fin k' ≃ Fin k,
              (∀ i j : Fin k', Ccheck' i.succ j.succ = Ccheck (e i).succ (e j).succ) ∧
              (∀ i : Fin k', Ccheck' 0 i.succ = Ccheck 0 (e i).succ) ∧
              (∀ i : Fin k', cv'.aDeg i.succ = cv.aDeg (e i).succ ∧
                cv'.qDeg i.succ = cv.qDeg (e i).succ) ∧
              cv'.aDeg 0 = cv.aDeg 0 ∧ cv'.qDeg 0 = cv.qDeg 0)

/-- Explicit unfolding of `PrequiverConjecture`. -/
lemma prequiverConjecture_iff (P : ℕ → Kˣ → Kˣ → Kˣ → K) :
    PrequiverConjecture P ↔
      CharZero K ∧
        (HasStandardQuiverRepresentation P →
          ∃ (k : ℕ) (Ccheck : PrequiverMatrix k) (cv : KnotChangeOfVars (k + 1)),
            Ccheck.IsSymm ∧ Ccheck 0 0 = 0 ∧
              (∀ (a q t : Kˣ) (r : ℕ), IsQTGeneric q t →
                (GeneralizedQuiver.ofMatrix (prequiverExpand Ccheck)).specializedCoeff
                    (prequiverChangeOfVars cv) a q t r =
                  P r a q t / qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) r) ∧
              ∀ (k' : ℕ) (Ccheck' : PrequiverMatrix k') (cv' : KnotChangeOfVars (k' + 1)),
                Ccheck'.IsSymm → Ccheck' 0 0 = 0 →
                (∀ (a q t : Kˣ) (r : ℕ), IsQTGeneric q t →
                  (GeneralizedQuiver.ofMatrix (prequiverExpand Ccheck')).specializedCoeff
                      (prequiverChangeOfVars cv') a q t r =
                    P r a q t / qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) r) →
                ∃ e : Fin k' ≃ Fin k,
                  (∀ i j : Fin k', Ccheck' i.succ j.succ = Ccheck (e i).succ (e j).succ) ∧
                  (∀ i : Fin k', Ccheck' 0 i.succ = Ccheck 0 (e i).succ) ∧
                  (∀ i : Fin k', cv'.aDeg i.succ = cv.aDeg (e i).succ ∧
                    cv'.qDeg i.succ = cv.qDeg (e i).succ) ∧
                  cv'.aDeg 0 = cv.aDeg 0 ∧ cv'.qDeg 0 = cv.qDeg 0) := Iff.rfl

private lemma specializedCoeff_zero_matrix_one (cv : KnotChangeOfVars 1)
    {a q t : Kˣ} (hqt : IsQTGeneric q t) (r : ℕ) :
    (GeneralizedQuiver.ofMatrix (Matrix.of fun (_ _ : Fin 1) ↦ (0 : ℤ))).specializedCoeff
        cv a q t r =
      ((q : K) ^ (cv.qDeg 0) * (a : K) ^ (cv.aDeg 0)) ^ r /
        qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) r := by
  let d_r : ∀ i : Fin 1, i ∈ Finset.univ → ℕ := fun _ _ ↦ r
  rw [GeneralizedQuiver.specializedCoeff_def, Finset.sum_eq_single d_r]
  · have hf : (Finsupp.equivFunOnFinite.symm fun i ↦ d_r i (Finset.mem_univ i)) =
        Finsupp.single 0 r := Finsupp.ext fun j ↦ by fin_cases j; simp [d_r]
    rw [hf, GeneralizedQuiver.refinedCoeff_def, Fin.prod_univ_one, Fin.prod_univ_one]
    simp [d_r, GeneralizedQuiver.diagExp_single, GeneralizedQuiver.quadExp_single,
      refinedFactor_one 1 q t r (qPochhammer_refined_ne_zero_of_isQTGeneric hqt 1 1 r)]
    ring
  · intro d hd hne; exfalso; apply hne
    simp only [Finset.mem_filter, Fin.sum_univ_one, GeneralizedQuiver.ofMatrix_mult,
      PNat.val_ofNat, one_mul] at hd
    funext i hi; fin_cases i; exact hd.2
  · intro hnot
    exact absurd (by simp [d_r]) hnot

private lemma neg_one_mul_neg_zpow_aux (t : K) (n : ℤ) :
    (-1 : K) ^ n * (-t) ^ n = t ^ n := by rw [← mul_zpow, neg_one_mul, neg_neg]

private lemma specializedCoeff_ofMatrix_level1 {m : ℕ} (C : Matrix (Fin m) (Fin m) ℤ)
    (cv : KnotChangeOfVars m) {a q t : Kˣ} (hqt : IsQTGeneric q t) :
    (GeneralizedQuiver.ofMatrix C).specializedCoeff cv a q t 1 *
        qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) 1 =
      ∑ i : Fin m, (a : K) ^ (cv.aDeg i) * (q : K) ^ (cv.qDeg i) * (t : K) ^ (C i i) := by
  classical
  let Q := GeneralizedQuiver.ofMatrix C
  have hP1 := qPochhammer_sq_ne_zero_of_isQGeneric hqt.isQGeneric 1
  have hR1 := refinedFactor_one 1 q t 1 (qPochhammer_refined_ne_zero_of_isQTGeneric hqt 1 1 1)
  rw [GeneralizedQuiver.specializedCoeff_def, Finset.sum_mul]
  refine (Finset.sum_bij (fun (i : Fin m) _ (k : Fin m) _ ↦ if k = i then 1 else 0)
    ?_ ?_ ?_ ?_).symm
  · intro i _; simp only [Finset.mem_filter, Finset.mem_pi, Finset.mem_range,
      GeneralizedQuiver.ofMatrix_mult, PNat.val_ofNat, one_mul]
    exact ⟨fun k _ ↦ by split_ifs <;> omega, by simp⟩
  · intro i₁ _ i₂ _ h; have hi := congrFun (congrFun h i₁) (Finset.mem_univ i₁)
    simp only [↓reduceIte] at hi; split_ifs at hi with heq; exact heq
  · intro d hd; simp only [Finset.mem_filter, Finset.mem_pi, Finset.mem_range,
      GeneralizedQuiver.ofMatrix_mult, PNat.val_ofNat, one_mul] at hd
    obtain ⟨i, _, hi0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ x, d x _ ≠ 0)
    have hi1 : d i (Finset.mem_univ i) = 1 := by have := hd.1 i (Finset.mem_univ i); omega
    refine ⟨i, Finset.mem_univ i, funext fun k ↦ funext fun hk ↦ ?_⟩
    by_cases hki : k = i
    · subst hki; simp [hi1]
    · simp only [hki, ↓reduceIte]
      have hle := Finset.add_le_sum (f := fun u : Fin m ↦ d u (Finset.mem_univ u))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ k) (Ne.symm hki)
      have hk_eq : d k hk = d k (Finset.mem_univ k) := rfl; omega
  · intro i _; symm
    have hf : (Finsupp.equivFunOnFinite.symm fun k : Fin m ↦ if k = i then 1 else 0) =
        Finsupp.single i 1 := by ext k; simp [Finsupp.single_apply, eq_comm]
    have hrf : (∏ k : Fin m, refinedFactor (Q.mult k) (Q.signs k) q t (Finsupp.single i 1 k)) =
        (qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) 1)⁻¹ :=
      Finset.prod_eq_single i (fun k _ hki ↦ by simp [Ne.symm hki])
        (fun hi ↦ absurd (Finset.mem_univ i) hi) |>.trans (by simp [Q, hR1])
    have hsp : (∏ k : Fin m, (((q : K) ^ (cv.qDeg k - Q.diagWeight k) * (a : K) ^ (cv.aDeg k) *
        (-(t : K)) ^ (Q.diagWeight k)) ^ (if k = i then 1 else 0))) =
        (q : K) ^ (cv.qDeg i - C i i) * (a : K) ^ (cv.aDeg i) * (-(t : K)) ^ (C i i) :=
      Finset.prod_eq_single i (fun k _ hki ↦ by simp [hki])
        (fun hi ↦ absurd (Finset.mem_univ i) hi) |>.trans (by simp [Q])
    have hqadd : (q : K) ^ (C i i) * (q : K) ^ (cv.qDeg i - C i i) = (q : K) ^ (cv.qDeg i) := by
      rw [← zpow_add₀ q.ne_zero]; congr 1; ring
    rw [hf, GeneralizedQuiver.refinedCoeff_def, show Q.diagExp (Finsupp.single i 1) = C i i by
      simp [Q], show Q.quadExp (Finsupp.single i 1) = C i i by simp [Q], hrf, hsp]
    trans (a : K) ^ cv.aDeg i * ((q : K) ^ C i i * (q : K) ^ (cv.qDeg i - C i i)) *
        ((-1 : K) ^ C i i * (-(t : K)) ^ C i i) *
        ((qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) 1)⁻¹ *
          qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) 1)
    · ring
    · rw [hqadd, neg_one_mul_neg_zpow_aux, inv_mul_cancel₀ hP1, mul_one]

/-- Non-vacuous unknot verification of `PrequiverConjecture` over `ℚ`: for `P_r = 1`, `k = 0`
(`0` `sl_1` pairs, single spectator node `Ccheck = !![0]`) uniquely reproduces
`P_r / (q²; q²)_r` across all pair counts `k'`. -/
theorem prequiverConjecture_unknot_rat :
    PrequiverConjecture (K := ℚ) (fun _ _ _ _ ↦ 1) := by
  refine ⟨inferInstance, fun _ ↦ ⟨0, Matrix.of fun _ _ ↦ 0, ⟨fun _ ↦ 0, fun _ ↦ 0⟩,
    by ext i j; rfl, rfl, ?_, ?_⟩⟩
  · intro a q t r hqt
    have hC : prequiverExpand (k := 0) (Matrix.of fun _ _ ↦ 0) = Matrix.of fun _ _ ↦ 0 := by
      ext u v; fin_cases u; fin_cases v; rfl
    rw [hC, specializedCoeff_zero_matrix_one _ hqt r]
    simp
  · intro k' Ccheck' cv' _ _ hspec
    let q0 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    have hqt_pos : ∀ {t : ℚˣ}, 0 < (t : ℚ) → IsQTGeneric q0 t := fun {t} ht ↦ by
      rw [isQTGeneric_iff]
      refine ⟨(isQGeneric_iff _).mpr fun n hn ↦ ?_, fun n σ _ ↦ ?_⟩
      · simp only [q0, Units.val_mk0]
        have hge : (2 : ℚ) ^ 2 ≤ (2 : ℚ) ^ (2 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith [show (2 : ℚ) ^ 2 = 4 by norm_num]
      · simp only [q0, Units.val_mk0]
        have htσ : 0 < (t : ℚ) ^ (σ : ℤ) := by positivity
        have hpos : (0 : ℚ) < (2 : ℚ) ^ (2 * n) * (t : ℚ) ^ (σ : ℤ) := mul_pos (by positivity) htσ
        linarith
    have hsum_eq : ∀ (a t : ℚˣ), 0 < (t : ℚ) →
        ∑ u : Fin (1 + 2 * k'),
          (a : ℚ) ^ ((prequiverChangeOfVars cv').aDeg u) *
            (2 : ℚ) ^ ((prequiverChangeOfVars cv').qDeg u) *
            (t : ℚ) ^ (prequiverExpand Ccheck' u u) = 1 := by
      intro a t ht
      have hqt := hqt_pos ht
      have hP1 := qPochhammer_sq_ne_zero_of_isQGeneric hqt.isQGeneric 1
      have hs := congrArg (· * qPochhammer ((q0 : ℚ) ^ 2) ((q0 : ℚ) ^ 2) 1) (hspec a q0 t 1 hqt)
      rw [specializedCoeff_ofMatrix_level1 _ _ hqt, div_mul_cancel₀ _ hP1] at hs
      simpa [q0] using hs
    have hdiag0 : ∀ u : Fin (1 + 2 * k'), prequiverExpand Ccheck' u u = 0 := fun u ↦ by
      let qu := (prequiverChangeOfVars cv').qDeg u
      let cu := prequiverExpand Ccheck' u u
      have hle : ∀ (t : ℚˣ), 0 < (t : ℚ) → (2 : ℚ) ^ qu * (t : ℚ) ^ cu ≤ 1 := fun t ht ↦ by
        have h1 := hsum_eq 1 t ht
        simp only [Units.val_one, one_zpow, one_mul] at h1
        rw [← h1]
        exact Finset.single_le_sum
          (f := fun v ↦ (2 : ℚ) ^ ((prequiverChangeOfVars cv').qDeg v) *
            (t : ℚ) ^ (prequiverExpand Ccheck' v v))
          (fun v _ ↦ by positivity) (Finset.mem_univ u)
      let M : ℕ := qu.natAbs + 1
      have hM_pos : 0 < (2 : ℚ) ^ M := by positivity
      let tM : ℚˣ := Units.mk0 ((2 : ℚ) ^ M) hM_pos.ne'
      have hq_le : -qu ≤ (qu.natAbs : ℤ) := by omega
      have hM_cast : (M : ℤ) = (qu.natAbs : ℤ) + 1 := rfl
      rcases lt_trichotomy cu 0 with hneg | hzero | hpos
      · exfalso
        have h1 := hle tM⁻¹ (by simp [tM, hM_pos])
        have hval : (2 : ℚ) ^ qu * ((tM⁻¹ : ℚˣ) : ℚ) ^ cu = (2 : ℚ) ^ (qu - (M : ℤ) * cu) := by
          simp only [tM, Units.val_inv_eq_inv_val, Units.val_mk0, ← zpow_natCast, ← zpow_neg,
            ← zpow_mul, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), sub_eq_add_neg, neg_mul]
        rw [hval] at h1
        have hexp : 0 < qu - (M : ℤ) * cu := by nlinarith
        linarith [one_lt_zpow₀ (a := (2 : ℚ)) (by norm_num) hexp]
      · exact hzero
      · exfalso
        have h1 := hle tM (by simp [tM, hM_pos])
        have hval : (2 : ℚ) ^ qu * (tM : ℚ) ^ cu = (2 : ℚ) ^ (qu + (M : ℤ) * cu) := by
          simp only [tM, Units.val_mk0, ← zpow_natCast, ← zpow_mul,
            ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
        rw [hval] at h1
        have hexp : 0 < qu + (M : ℤ) * cu := by nlinarith
        linarith [one_lt_zpow₀ (a := (2 : ℚ)) (by norm_num) hexp]
    have hk'0 : k' = 0 := by
      by_contra hk'
      let i0 : Fin k' := ⟨0, Nat.pos_of_ne_zero hk'⟩
      have h1 := (prequiverExpand_blocks Ccheck' i0 i0).2.2.2.2.2.1
      have h2 := (prequiverExpand_blocks Ccheck' i0 i0).2.2.2.2.2.2.2.2
      have hd1 := hdiag0 (pairFirst i0)
      have hd2 := hdiag0 (pairSecond i0)
      omega
    subst hk'0
    have hev : ∀ a : ℚˣ, (a : ℚ) ^ (cv'.aDeg 0) * (2 : ℚ) ^ (cv'.qDeg 0) = 1 := fun a ↦ by
      have hs := hsum_eq a 1 zero_lt_one
      simpa [Fin.sum_univ_one] using hs
    have hq1 : (2 : ℚ) ^ (cv'.qDeg 0) = 1 := by simpa using hev 1
    have ha1 : (2 : ℚ) ^ (cv'.aDeg 0) = 1 := by
      have h2a := hev q0
      rw [hq1, mul_one] at h2a; simpa [q0] using h2a
    have hzpow_zero : ∀ z : ℤ, (2 : ℚ) ^ z = 1 → z = 0 := fun z hz ↦ by
      rcases lt_trichotomy z 0 with hlt | rfl | hgt
      · linarith [zpow_lt_one_of_neg₀ (a := (2 : ℚ)) (by norm_num) hlt]
      · rfl
      · linarith [one_lt_zpow₀ (a := (2 : ℚ)) (by norm_num) hgt]
    exact ⟨Equiv.refl (Fin 0), fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, hzpow_zero _ ha1, hzpow_zero _ hq1⟩

/-! ### Non-vacuous rational witness -/

/-- Non-vacuous witness verifying `IsQGeneric` at `q = 2 ∈ ℚˣ`, confirming the trefoil prequiver
expansion, and checking `q⁻¹ x₁ x_* = dNPairVar x₁ a q 1 t` at `x_* = a² q⁻² (-t)`. -/
theorem redundantPairs_rat_witness :
    let q : ℚˣ := Units.mk0 2 (by norm_num)
    IsQGeneric q ∧ prequiverExpand trefoilPrequiver = trefoilQuiverMatrix ∧
      ∀ (x : ℚ) (a t : ℚˣ),
        ((q⁻¹ : ℚˣ) : ℚ) * x * ((a : ℚ) ^ 2 * ((q⁻¹ : ℚˣ) : ℚ) ^ 2 * (-(t : ℚ))) =
          dNPairVar x a q 1 (t : ℚ) := by
  refine ⟨(isQGeneric_iff _).mpr fun k hk ↦ ?_, prequiverExpand_trefoil, fun x a t ↦ ?_⟩
  · simp only [Units.val_mk0]
    have hge : (2 : ℚ) ^ 2 ≤ (2 : ℚ) ^ (2 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact ne_of_gt (by linarith [show (2 : ℚ) ^ 2 = 4 by norm_num])
  · rw [dNPairVar_one]; ring

end Papers.arxiv_2108_12645
