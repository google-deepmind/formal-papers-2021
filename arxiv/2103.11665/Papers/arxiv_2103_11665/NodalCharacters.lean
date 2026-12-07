module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ziteng Huang, Weijun Fang, Fang-Wei Fu, "New constructions of MDS self-dual and self-orthogonal
codes via GRS codes", arXiv:2103.11665 (v2), https://arxiv.org/abs/2103.11665. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_11665.EvaluationSets

/-!
# Nodal Derivative Character Formulas on `S` and `T`

This module proves the quadratic-character evaluations of nodal derivatives on the coset-union
evaluation sets `S` (`evalSetS`) and `T` (`evalSetT`) inside `namespace Papers.arxiv_2103_11665`,
including the combined parity formulas for the `r ≡ 1 (mod 4)` and `r ≡ 3 (mod 4)` families and
evaluation-set failure lemmas used in the Example 2 discrepancy analysis.

## Main declarations

* `Papers.arxiv_2103_11665.quadraticChar_nodalDeriv_evalSetS_left`,
  `Papers.arxiv_2103_11665.quadraticChar_nodalDeriv_evalSetS_right`: quadratic character of
  `nodalDeriv (evalSetS θ a b s t)` on the left and right branches of `S` (Eq. (2) and Eq. (3)).
* `Papers.arxiv_2103_11665.quadraticChar_nodalDeriv_evalSetT_left`,
  `Papers.arxiv_2103_11665.quadraticChar_nodalDeriv_evalSetT_right`: quadratic character of
  `nodalDeriv (evalSetT θ a b s t)` on the left and right branches of `T` (Eq. (5) and Eq. (6)).
* `Papers.arxiv_2103_11665.quadraticChar_nodalDeriv_evalSetS_of_even`,
  `Papers.arxiv_2103_11665.quadraticChar_mul_nodalDeriv_evalSetS_of_odd`,
  `Papers.arxiv_2103_11665.quadraticChar_nodalDeriv_evalSetT_of_odd`,
  `Papers.arxiv_2103_11665.quadraticChar_mul_nodalDeriv_evalSetT_of_even`: combined branch
  character formulas on `S` and `T`.
* `Papers.arxiv_2103_11665.quadraticChar_nodalDeriv_evalSetT_left_of_even`,
  `Papers.arxiv_2103_11665.not_exists_const_quadraticChar_nodalDeriv_evalSetT_of_even`,
  `Papers.arxiv_2103_11665.quadraticChar_neg_mul_nodalDeriv_evalSetT_left_of_odd`,
  `Papers.arxiv_2103_11665.not_forall_quadraticChar_neg_mul_nodalDeriv_evalSetT_of_odd`:
  symbolic criterion failure lemmas on `evalSetT` under swapped parity.

## Source correspondence

* `New-constr-of-MDS-self-dual.tex` (`arXiv:2103.11665v2`, Sec. 3):
  * Eq. (2) (``): `quadraticChar_nodalDeriv_evalSetS_left`.
  * Eq. (3) (``): `quadraticChar_nodalDeriv_evalSetS_right`.
  * Eq. (5) (``): `quadraticChar_nodalDeriv_evalSetT_left`.
  * Eq. (6) (``): `quadraticChar_nodalDeriv_evalSetT_right`.

## Formalization Notes

None.
-/

public section

noncomputable section

open TauCeti

namespace Papers.arxiv_2103_11665

/-! ### 1. Nodal Polynomial and Frobenius-Ratio Helper Lemmas -/

section NodalDerivCharacterFormulas

variable {F : Type*} [Field F]

variable [DecidableEq F] in
private lemma eval_nodal_biUnion {κ : Type*} (u : Finset κ) (f : κ → Finset F)
    (hdisj : Set.PairwiseDisjoint (u : Set κ) f) (x : F) :
    (Lagrange.nodal (u.biUnion f) id).eval x =
      ∏ i ∈ u, (Lagrange.nodal (f i) id).eval x := by
  classical
  rw [Lagrange.eval_nodal, Finset.prod_biUnion hdisj]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Lagrange.eval_nodal]

private lemma eval_nodal_ne_zero_of_notMem {s : Finset F} {x : F} (hx : x ∉ s) :
    (Lagrange.nodal s id).eval x ≠ 0 := by
  rw [Lagrange.eval_nodal, Finset.prod_ne_zero_iff]
  intro b hb
  exact sub_ne_zero.mpr (fun h ↦ hx (h ▸ hb))

variable [Fintype F]

private lemma xi_pow_ma_pow_div_two {r a b : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ : Fˣ}
    (hθ : orderOf θ = Fintype.card F - 1)
    (ha : a ∣ r ^ 2 - 1) (hb_even : Even b) (h2a : 2 * a ∣ b * (r + 1)) :
    (((θ ^ (b / 2) : Fˣ) : F) ^ ((r ^ 2 - 1) / a)) ^ ((r + 1) / 2) =
      (-1 : F) ^ ((r + 1) * b / (2 * a)) := by
  have hrpos : 1 ≤ r ^ 2 := hF ▸ Fintype.card_pos
  have ha0 : 0 < a := by
    rcases eq_or_ne a 0 with rfl | ha0
    · exfalso
      have hr1 : r ^ 2 - 1 = 0 := zero_dvd_iff.mp ha
      have hcard1 : Fintype.card F = 1 := by omega
      exact absurd hcard1 (Nat.ne_of_gt Fintype.one_lt_card)
    · omega
  have h2a_pos : 0 < 2 * a := by omega
  have ha_mul : a * ((r ^ 2 - 1) / a) = r ^ 2 - 1 := Nat.mul_div_cancel' ha
  have hb_mul : 2 * (b / 2) = b := Nat.mul_div_cancel' (even_iff_two_dvd.mp hb_even)
  have hr_mul : 2 * ((r + 1) / 2) = r + 1 := by rcases hr with ⟨k, rfl⟩; omega
  have hF_mul : 2 * (Fintype.card F / 2) = r ^ 2 - 1 := by
    rw [hF]
    rcases hr with ⟨k, rfl⟩
    have : (2 * k + 1) ^ 2 = 2 * (2 * k * (k + 1)) + 1 := by ring
    omega
  have hd_mul : 2 * a * ((r + 1) * b / (2 * a)) = (r + 1) * b := by
    rw [mul_comm (r + 1) b]
    exact Nat.mul_div_cancel' h2a
  have hexp : b / 2 * (((r ^ 2 - 1) / a) * ((r + 1) / 2)) =
      Fintype.card F / 2 * ((r + 1) * b / (2 * a)) := by
    apply Nat.eq_of_mul_eq_mul_left h2a_pos
    calc 2 * a * (b / 2 * (((r ^ 2 - 1) / a) * ((r + 1) / 2)))
        = (2 * (b / 2)) * (a * ((r ^ 2 - 1) / a)) * ((r + 1) / 2) := by ring
      _ = b * (r ^ 2 - 1) * ((r + 1) / 2) := by rw [hb_mul, ha_mul]
      _ = b * (2 * (Fintype.card F / 2)) * ((r + 1) / 2) := by rw [hF_mul]
      _ = (Fintype.card F / 2) * ((2 * ((r + 1) / 2)) * b) := by ring
      _ = (Fintype.card F / 2) * ((r + 1) * b) := by rw [hr_mul]
      _ = 2 * a * (Fintype.card F / 2 * ((r + 1) * b / (2 * a))) := by
          conv_lhs => rw [← hd_mul]
          ring
  rw [Units.val_pow_eq_pow_val, ← pow_mul, ← pow_mul, hexp, pow_mul,
    primitive_unit_pow_card_div_two hF hr hθ]

private lemma xi_odd_pow_ma_pow_div_two {r a b : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ : Fˣ}
    (hθ : orderOf θ = Fintype.card F - 1)
    (ha : a ∣ r ^ 2 - 1) (hb_even : Even b) (h2a : 2 * a ∣ b * (r + 1)) (j : ℕ) :
    ((((θ ^ (b / 2)) ^ (2 * j + 1) : Fˣ) : F) ^ ((r ^ 2 - 1) / a)) ^ ((r + 1) / 2) =
      (-1 : F) ^ (((r + 1) * b / (2 * a)) * (2 * j + 1)) := by
  calc ((((θ ^ (b / 2)) ^ (2 * j + 1) : Fˣ) : F) ^ ((r ^ 2 - 1) / a)) ^ ((r + 1) / 2)
      = ((((θ ^ (b / 2) : Fˣ) : F) ^ ((r ^ 2 - 1) / a)) ^ ((r + 1) / 2)) ^ (2 * j + 1) := by
        rw [Units.val_pow_eq_pow_val]
        simp only [← pow_mul]
        congr 1
        ring
    _ = (-1 : F) ^ (((r + 1) * b / (2 * a)) * (2 * j + 1)) := by
        rw [xi_pow_ma_pow_div_two hF hr hθ ha hb_even h2a, ← pow_mul]

private lemma beta_pow_ma_pow_div_two {r a b : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ : Fˣ}
    (hθ : orderOf θ = Fintype.card F - 1)
    (ha : a ∣ r ^ 2 - 1) (hb_even : Even b) (h2a : 2 * a ∣ b * (r + 1)) (i : ℕ) :
    ((((θ ^ b) ^ i : Fˣ) : F) ^ ((r ^ 2 - 1) / a)) ^ ((r + 1) / 2) = (-1 : F) ^ 0 := by
  have hb2 : ((θ ^ b : Fˣ) : F) = ((θ ^ (b / 2) : Fˣ) : F) ^ 2 := by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm,
      Nat.mul_div_cancel' (even_iff_two_dvd.mp hb_even)]
  rw [Units.val_pow_eq_pow_val, hb2, pow_right_comm _ i, pow_right_comm _ i,
    pow_right_comm _ 2, pow_right_comm _ 2,
    xi_pow_ma_pow_div_two hF hr hθ ha hb_even h2a,
    pow_right_comm (-1 : F) _ 2, neg_one_sq, one_pow, one_pow, pow_zero]

private lemma gamma_pow_ma_eq_neg_one {r a : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ : Fˣ}
    (hθ : orderOf θ = Fintype.card F - 1)
    (ha : a ∣ r ^ 2 - 1) (ha4 : a % 4 = 2) (j : ℕ) :
    (((θ ^ (a / 2)) ^ (2 * j + 1) : Fˣ) : F) ^ ((r ^ 2 - 1) / a) = -1 := by
  have ha_mul : a * ((r ^ 2 - 1) / a) = r ^ 2 - 1 := Nat.mul_div_cancel' ha
  have ha_half : 2 * (a / 2) = a := by omega
  have hF_mul : 2 * (Fintype.card F / 2) = r ^ 2 - 1 := by
    rw [hF]
    rcases hr with ⟨k, rfl⟩
    have : (2 * k + 1) ^ 2 = 2 * (2 * k * (k + 1)) + 1 := by ring
    omega
  have hexp : a / 2 * ((r ^ 2 - 1) / a) = Fintype.card F / 2 := by
    apply Nat.eq_of_mul_eq_mul_left two_pos
    calc 2 * (a / 2 * ((r ^ 2 - 1) / a))
        = (2 * (a / 2)) * ((r ^ 2 - 1) / a) := by ring
      _ = r ^ 2 - 1 := by rw [ha_half, ha_mul]
      _ = 2 * (Fintype.card F / 2) := hF_mul.symm
  have hodd : Odd (2 * j + 1) := ⟨j, rfl⟩
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← pow_mul, ← pow_mul,
    show a / 2 * ((2 * j + 1) * ((r ^ 2 - 1) / a)) =
      (a / 2 * ((r ^ 2 - 1) / a)) * (2 * j + 1) by ring,
    hexp, pow_mul, primitive_unit_pow_card_div_two hF hr hθ, hodd.neg_one_pow]

private lemma gamma_pow_mb_mul_r_sub_one {r a b : ℕ}
    (hF : Fintype.card F = r ^ 2) {θ : Fˣ}
    (ha_even : Even a) (hb : b ∣ r ^ 2 - 1) (h2b : 2 * b ∣ a * (r - 1)) :
    (θ ^ (a / 2)) ^ (((r ^ 2 - 1) / b) * (r - 1)) = 1 := by
  have hb_pos : 0 < 2 * b := by
    rcases eq_or_ne b 0 with rfl | hb0
    · exfalso
      have hr1 : r ^ 2 - 1 = 0 := zero_dvd_iff.mp hb
      have hpos : 1 ≤ r ^ 2 := hF ▸ Fintype.card_pos
      have hcard1 : Fintype.card F = 1 := by omega
      exact absurd hcard1 (Nat.ne_of_gt Fintype.one_lt_card)
    · omega
  have ha_mul : 2 * (a / 2) = a := Nat.mul_div_cancel' (even_iff_two_dvd.mp ha_even)
  have hb_mul : b * ((r ^ 2 - 1) / b) = Fintype.card F - 1 := by
    rw [hF, Nat.mul_div_cancel' hb]
  have hd_mul : 2 * b * (a * (r - 1) / (2 * b)) = a * (r - 1) := Nat.mul_div_cancel' h2b
  have hexp : a / 2 * (((r ^ 2 - 1) / b) * (r - 1)) =
      (Fintype.card F - 1) * (a * (r - 1) / (2 * b)) := by
    apply Nat.eq_of_mul_eq_mul_left hb_pos
    calc 2 * b * (a / 2 * (((r ^ 2 - 1) / b) * (r - 1)))
        = (b * ((r ^ 2 - 1) / b)) * ((2 * (a / 2)) * (r - 1)) := by ring
      _ = (Fintype.card F - 1) * (a * (r - 1)) := by rw [hb_mul, ha_mul]
      _ = 2 * b * ((Fintype.card F - 1) * (a * (r - 1) / (2 * b))) := by
          conv_lhs => rw [← hd_mul]
          ring
  apply Units.ext
  rw [← pow_mul, hexp, pow_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    FiniteField.pow_card_sub_one_eq_one (θ : F) θ.ne_zero, one_pow, Units.val_one]

private lemma alpha_pow_mb_mul_r_sub_one {r a b : ℕ}
    (hF : Fintype.card F = r ^ 2) {θ : Fˣ}
    (ha_even : Even a) (hb : b ∣ r ^ 2 - 1) (h2b : 2 * b ∣ a * (r - 1)) :
    (θ ^ a) ^ (((r ^ 2 - 1) / b) * (r - 1)) = 1 := by
  have ha2 : θ ^ a = (θ ^ (a / 2)) ^ 2 := by
    rw [← pow_mul, mul_comm, Nat.mul_div_cancel' (even_iff_two_dvd.mp ha_even)]
  rw [ha2, ← pow_mul, mul_comm 2, pow_mul, gamma_pow_mb_mul_r_sub_one hF ha_even hb h2b, one_pow]

private lemma xi_pow_mb_mul_r_sub_one {r b : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ : Fˣ}
    (hb : b ∣ r ^ 2 - 1) (hb_even : Even b) :
    (θ ^ (b / 2)) ^ (((r ^ 2 - 1) / b) * (r - 1)) = 1 := by
  have hb_mul : 2 * (b / 2) = b := Nat.mul_div_cancel' (even_iff_two_dvd.mp hb_even)
  have hr_mul : 2 * ((r - 1) / 2) = r - 1 := by rcases hr with ⟨k, rfl⟩; omega
  have hdiv : b * ((r ^ 2 - 1) / b) = Fintype.card F - 1 := by
    rw [hF, Nat.mul_div_cancel' hb]
  have hexp : b / 2 * (((r ^ 2 - 1) / b) * (r - 1)) =
      (Fintype.card F - 1) * ((r - 1) / 2) := by
    calc b / 2 * (((r ^ 2 - 1) / b) * (r - 1))
        = b / 2 * (((r ^ 2 - 1) / b) * (2 * ((r - 1) / 2))) := by rw [hr_mul]
      _ = (2 * (b / 2) * ((r ^ 2 - 1) / b)) * ((r - 1) / 2) := by ring
      _ = (Fintype.card F - 1) * ((r - 1) / 2) := by rw [hb_mul, hdiv]
  apply Units.ext
  rw [← pow_mul, hexp, pow_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    FiniteField.pow_card_sub_one_eq_one (θ : F) θ.ne_zero, one_pow, Units.val_one]

private lemma beta_pow_mb_mul_r_sub_one {r b : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ : Fˣ}
    (hb : b ∣ r ^ 2 - 1) (hb_even : Even b) :
    (θ ^ b) ^ (((r ^ 2 - 1) / b) * (r - 1)) = 1 := by
  have hb2 : θ ^ b = (θ ^ (b / 2)) ^ 2 := by
    rw [← pow_mul, mul_comm, Nat.mul_div_cancel' (even_iff_two_dvd.mp hb_even)]
  rw [hb2, ← pow_mul, mul_comm 2, pow_mul, xi_pow_mb_mul_r_sub_one hF hr hb hb_even, one_pow]

private lemma pow_r_eq_self_of_pow_sub_one_eq_one {r : ℕ}
    (hF : Fintype.card F = r ^ 2) {u : Fˣ} {m : ℕ}
    (hu : u ^ (m * (r - 1)) = 1) :
    ((u : F) ^ m) ^ r = (u : F) ^ m := by
  have hrpos : 1 ≤ r := pos_of_card_sq hF
  have huF : ((u : F) ^ m) ^ (r - 1) = 1 := by
    simpa [pow_mul, Units.val_pow_eq_pow_val] using congrArg Units.val hu
  calc ((u : F) ^ m) ^ r
      = ((u : F) ^ m) ^ (r - 1 + 1) := by rw [Nat.sub_add_cancel hrpos]
    _ = ((u : F) ^ m) ^ (r - 1) * (u : F) ^ m := pow_succ _ _
    _ = (u : F) ^ m := by rw [huF, one_mul]

variable [DecidableEq F]

private lemma mem_evalSetSRight_pow_ma_pow_div_two {r a b t : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ : Fˣ}
    (hθ : orderOf θ = Fintype.card F - 1)
    (ha : a ∣ r ^ 2 - 1) (ha4 : a % 4 = 2) (hb_even : Even b) (h2a : 2 * a ∣ b * (r + 1))
    {x : F} (hx : x ∈ evalSetSRight θ a b t) :
    (x ^ ((r ^ 2 - 1) / a)) ^ ((r + 1) / 2) = (-1 : F) ^ ((r + 1) / 2) := by
  rw [evalSetSRight_def, Finset.mem_biUnion] at hx
  obtain ⟨j, _, hxj⟩ := hx
  obtain ⟨u, hu, rfl⟩ := mem_cosetFinset.mp hxj
  have hβ1 : (θ ^ b) ^ (((r ^ 2 - 1) / a) * ((r + 1) / 2)) = 1 := by
    apply Units.ext
    simpa [pow_mul, Units.val_pow_eq_pow_val] using
      beta_pow_ma_pow_div_two hF hr hθ ha hb_even h2a 1
  have hu1 : (u : F) ^ (((r ^ 2 - 1) / a) * ((r + 1) / 2)) = 1 := by
    simpa [Units.val_pow_eq_pow_val] using
      congrArg Units.val (pow_eq_one_of_mem_zpowers hβ1 hu)
  rw [mul_pow, mul_pow, gamma_pow_ma_eq_neg_one hF hr hθ ha ha4 j, ← pow_mul, hu1, mul_one]

private lemma mem_evalSetTLeft_pow_ma_pow_div_two {r a b t : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ : Fˣ}
    (hθ : orderOf θ = Fintype.card F - 1)
    (ha : a ∣ r ^ 2 - 1) (hb_even : Even b) (h2a : 2 * a ∣ b * (r + 1))
    {x : F} (hx : x ∈ evalSetTLeft θ a b t) :
    (x ^ ((r ^ 2 - 1) / a)) ^ ((r + 1) / 2) = (-1 : F) ^ 0 := by
  rw [evalSetTLeft_def, evalSetSLeft_def, Finset.mem_biUnion] at hx
  obtain ⟨i, _, hxi⟩ := hx
  obtain ⟨u, hu, rfl⟩ := mem_cosetFinset.mp hxi
  have hα1 : (((θ ^ a) ^ i : Fˣ) : F) ^ ((r ^ 2 - 1) / a) = 1 := by
    have ha_mul : a * ((r ^ 2 - 1) / a) = Fintype.card F - 1 := by
      rw [hF, Nat.mul_div_cancel' ha]
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← pow_mul, ← pow_mul,
      show a * (i * ((r ^ 2 - 1) / a)) = (a * ((r ^ 2 - 1) / a)) * i by ring,
      ha_mul, pow_mul, FiniteField.pow_card_sub_one_eq_one (θ : F) θ.ne_zero, one_pow]
  have hβ1 : (θ ^ b) ^ (((r ^ 2 - 1) / a) * ((r + 1) / 2)) = 1 := by
    apply Units.ext
    simpa [pow_mul, Units.val_pow_eq_pow_val] using
      beta_pow_ma_pow_div_two hF hr hθ ha hb_even h2a 1
  have hu1 : (u : F) ^ (((r ^ 2 - 1) / a) * ((r + 1) / 2)) = 1 := by
    simpa [Units.val_pow_eq_pow_val] using
      congrArg Units.val (pow_eq_one_of_mem_zpowers hβ1 hu)
  rw [mul_pow, hα1, one_mul, ← pow_mul, hu1, pow_zero]

private lemma pow_mb_pow_r_eq_self_of_mem_cosetFinset {r m : ℕ}
    (hF : Fintype.card F = r ^ 2) {g c : Fˣ}
    (hg : g ^ (m * (r - 1)) = 1) (hc : c ^ (m * (r - 1)) = 1)
    {x : F} (hx : x ∈ cosetFinset (Subgroup.zpowers g) c) :
    (x ^ m) ^ r = x ^ m := by
  obtain ⟨u, hu, rfl⟩ := mem_cosetFinset.mp hx
  have hcu : (c * u) ^ (m * (r - 1)) = 1 := by
    rw [mul_pow, hc, pow_eq_one_of_mem_zpowers hg hu, mul_one]
  simpa [Units.val_mul] using pow_r_eq_self_of_pow_sub_one_eq_one hF hcu

private lemma quadraticChar_eval_nodal_cosetFinset_B_eq_one {r b : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ c : Fˣ}
    (hθ : orderOf θ = Fintype.card F - 1) (hb : b ∣ r ^ 2 - 1)
    (hc : c ^ (((r ^ 2 - 1) / b) * (r - 1)) = 1)
    {x : F} (hx_not : x ∉ cosetFinset (Subgroup.zpowers (θ ^ b)) c)
    (hx_r : (x ^ ((r ^ 2 - 1) / b)) ^ r = x ^ ((r ^ 2 - 1) / b)) :
    quadraticChar F
      ((Lagrange.nodal (cosetFinset (Subgroup.zpowers (θ ^ b)) c) id).eval x) = 1 := by
  have hne0 : (Lagrange.nodal (cosetFinset (Subgroup.zpowers (θ ^ b)) c) id).eval x ≠ 0 :=
    eval_nodal_ne_zero_of_notMem hx_not
  have hcardB : Fintype.card (Subgroup.zpowers (θ ^ b)) = (r ^ 2 - 1) / b := by
    rw [card_zpowers_pow_of_orderOf hθ (hF ▸ hb), hF]
  refine quadraticChar_of_pow_eq_self hF hr hne0 ?_
  rw [eval_nodal_cosetFinset, hcardB, sub_pow_eq_of_card_sq hF hr, hx_r,
    pow_r_eq_self_of_pow_sub_one_eq_one hF hc]

private lemma quadraticChar_eval_nodal_cosetFinset_A {r a : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ c : Fˣ}
    (hθ : orderOf θ = Fintype.card F - 1) (ha : a ∣ r ^ 2 - 1)
    {x : F} (hx_not : x ∉ cosetFinset (Subgroup.zpowers (θ ^ a)) c)
    {e₁ e₂ : ℕ}
    (hx : (x ^ ((r ^ 2 - 1) / a)) ^ ((r + 1) / 2) = (-1 : F) ^ e₁)
    (hc : ((c : F) ^ ((r ^ 2 - 1) / a)) ^ ((r + 1) / 2) = (-1 : F) ^ e₂) :
    quadraticChar F
      ((Lagrange.nodal (cosetFinset (Subgroup.zpowers (θ ^ a)) c) id).eval x) =
      (-1 : ℤ) ^ ((r + 1) / 2 + e₁ + e₂) := by
  have hne0 : (Lagrange.nodal (cosetFinset (Subgroup.zpowers (θ ^ a)) c) id).eval x ≠ 0 :=
    eval_nodal_ne_zero_of_notMem hx_not
  have hcardA : Fintype.card (Subgroup.zpowers (θ ^ a)) = (r ^ 2 - 1) / a := by
    rw [card_zpowers_pow_of_orderOf hθ (hF ▸ ha), hF]
  rw [eval_nodal_cosetFinset, hcardA] at hne0 ⊢
  exact quadraticChar_sub_of_pow_div_two_eq hF hr hx hc hne0

/-! ### 2. Branch Character Formulas on `S` and `T` -/

/-- Nodal derivative quadratic character on the left branch of `evalSetS`:
for `x ∈ evalSetSLeft θ a b s`,
`quadraticChar F (nodalDeriv (evalSetS θ a b s t) x) = (-1 : ℤ) ^ (((r + 1) / 2) * (s - 1))`. -/
theorem quadraticChar_nodalDeriv_evalSetS_left {r a b s t : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ : Fˣ}
    (hθ : orderOf θ = Fintype.card F - 1)
    (ha : a ∣ r ^ 2 - 1) (hb : b ∣ r ^ 2 - 1)
    (ha4 : a % 4 = 2) (hb_even : Even b)
    (h2a : 2 * a ∣ b * (r + 1)) (h2b : 2 * b ∣ a * (r - 1))
    (hs : s ≤ a / Nat.gcd a b) (ht : t ≤ b / Nat.gcd a b)
    {x : F} (hx : x ∈ evalSetSLeft θ a b s) :
    quadraticChar F (nodalDeriv (evalSetS θ a b s t) x) =
      (-1 : ℤ) ^ (((r + 1) / 2) * (s - 1)) := by
  have ha_even : Even a := ⟨a / 2, by omega⟩
  have haF : a ∣ Fintype.card F - 1 := hF ▸ ha
  have hbF : b ∣ Fintype.card F - 1 := hF ▸ hb
  have hcardA : Fintype.card (Subgroup.zpowers (θ ^ a)) = (r ^ 2 - 1) / a := by
    rw [card_zpowers_pow_of_orderOf hθ haF, hF]
  have hdisjLR := disjoint_evalSetSLeft_evalSetSRight hF hr hθ ha4 hb_even (s := s) (t := t)
  rw [evalSetS_def, nodalDeriv_disjoint_union hdisjLR hx, map_mul]
  have hx_not_R : x ∉ evalSetSRight θ a b t := Finset.disjoint_left.mp hdisjLR hx
  rw [evalSetSLeft_def, Finset.mem_biUnion] at hx
  obtain ⟨i, hi, hxi⟩ := hx
  rw [evalSetSLeft_def,
    nodalDeriv_disjoint_biUnion _ _ (pairwiseDisjoint_evalSetSLeft hθ haF hbF hs) hi hxi,
    map_mul, map_prod]
  have hα : quadraticChar F ((θ ^ a : Fˣ) : F) = 1 := by
    rw [Units.val_pow_eq_pow_val, quadraticChar_unit_pow_generator hF hr hθ,
      Even.neg_one_pow ha_even]
  have hma_dvd : Fintype.card (Subgroup.zpowers (θ ^ a)) ∣ Fintype.card F - 1 := by
    rw [hcardA, hF]
    exact Nat.div_dvd_of_dvd ha
  have hma_even : Even (Fintype.card (Subgroup.zpowers (θ ^ a))) := by
    rw [hcardA]
    exact (two_mul_dvd_sq_sub_one_of_mod_four_eq_two hr ha ha4).2
  have hhead : quadraticChar F
      (nodalDeriv (cosetFinset (Subgroup.zpowers (θ ^ a)) ((θ ^ b) ^ i)) x) = 1 := by
    rw [quadraticChar_nodalDeriv_cosetFinset_zpowers hF hr hma_dvd hma_even hα hxi,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← pow_mul,
      quadraticChar_unit_pow_generator hF hr hθ, Even.neg_one_pow (hb_even.mul_right i)]
  have hx_ma : (x ^ ((r ^ 2 - 1) / a)) ^ ((r + 1) / 2) = (-1 : F) ^ 0 := by
    rw [← hcardA, pow_card_eq_of_mem_cosetFinset hxi, hcardA]
    exact beta_pow_ma_pow_div_two hF hr hθ ha hb_even h2a i
  have hu : ∏ l ∈ (Finset.range s).erase i,
      quadraticChar F
        ((Lagrange.nodal (cosetFinset (Subgroup.zpowers (θ ^ a)) ((θ ^ b) ^ l)) id).eval x) =
      (-1 : ℤ) ^ (((r + 1) / 2) * (s - 1)) := by
    have hcongr : ∏ l ∈ (Finset.range s).erase i,
        quadraticChar F
          ((Lagrange.nodal (cosetFinset (Subgroup.zpowers (θ ^ a)) ((θ ^ b) ^ l)) id).eval x) =
        ∏ _l ∈ (Finset.range s).erase i, (-1 : ℤ) ^ ((r + 1) / 2) := by
      refine Finset.prod_congr rfl fun l hl ↦ ?_
      have hx_not_l : x ∉ cosetFinset (Subgroup.zpowers (θ ^ a)) ((θ ^ b) ^ l) :=
        Finset.disjoint_left.mp
          (pairwiseDisjoint_evalSetSLeft hθ haF hbF hs hi
            (Finset.mem_of_mem_erase hl) (Finset.ne_of_mem_erase hl).symm) hxi
      simpa using quadraticChar_eval_nodal_cosetFinset_A hF hr hθ ha hx_not_l hx_ma
        (beta_pow_ma_pow_div_two hF hr hθ ha hb_even h2a l)
    rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem hi, Finset.card_range, ← pow_mul]
  have hx_mb : (x ^ ((r ^ 2 - 1) / b)) ^ r = x ^ ((r ^ 2 - 1) / b) :=
    pow_mb_pow_r_eq_self_of_mem_cosetFinset hF
      (alpha_pow_mb_mul_r_sub_one hF ha_even hb h2b)
      (by
        rw [← pow_mul, mul_comm i, pow_mul, beta_pow_mb_mul_r_sub_one hF hr hb hb_even, one_pow])
      hxi
  have hB : quadraticChar F ((Lagrange.nodal (evalSetSRight θ a b t) id).eval x) = 1 := by
    rw [evalSetSRight_def,
      eval_nodal_biUnion _ _ (pairwiseDisjoint_evalSetSRight hθ haF hbF ha_even ht), map_prod]
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hx_not_j : x ∉ cosetFinset (Subgroup.zpowers (θ ^ b))
        ((θ ^ (a / 2)) ^ (2 * j + 1)) := by
      intro hxj
      exact hx_not_R (evalSetSRight_def θ a b t ▸ Finset.mem_biUnion.mpr ⟨j, hj, hxj⟩)
    refine quadraticChar_eval_nodal_cosetFinset_B_eq_one hF hr hθ hb ?_ hx_not_j hx_mb
    rw [← pow_mul, mul_comm (2 * j + 1), pow_mul,
      gamma_pow_mb_mul_r_sub_one hF ha_even hb h2b, one_pow]
  rw [hhead, one_mul, hu, hB, mul_one]

/-- Nodal derivative quadratic character on the right branch of `evalSetS`:
for `x ∈ evalSetSRight θ a b t`, `quadraticChar F (nodalDeriv (evalSetS θ a b s t) x) = -1`. -/
theorem quadraticChar_nodalDeriv_evalSetS_right {r a b s t : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ : Fˣ}
    (hθ : orderOf θ = Fintype.card F - 1)
    (hr4 : r % 4 = 1) (ha : a ∣ r ^ 2 - 1) (hb : b ∣ r ^ 2 - 1)
    (ha4 : a % 4 = 2) (hb_even : Even b)
    (h2a : 2 * a ∣ b * (r + 1)) (h2b : 2 * b ∣ a * (r - 1))
    (hs : s ≤ a / Nat.gcd a b) (ht : t ≤ b / Nat.gcd a b)
    {x : F} (hx : x ∈ evalSetSRight θ a b t) :
    quadraticChar F (nodalDeriv (evalSetS θ a b s t) x) = -1 := by
  have ha_even : Even a := ⟨a / 2, by omega⟩
  have haF : a ∣ Fintype.card F - 1 := hF ▸ ha
  have hbF : b ∣ Fintype.card F - 1 := hF ▸ hb
  have hcardB : Fintype.card (Subgroup.zpowers (θ ^ b)) = (r ^ 2 - 1) / b := by
    rw [card_zpowers_pow_of_orderOf hθ hbF, hF]
  have hdisjRL :=
    (disjoint_evalSetSLeft_evalSetSRight hF hr hθ ha4 hb_even (s := s) (t := t)).symm
  rw [evalSetS_def, Finset.union_comm, nodalDeriv_disjoint_union hdisjRL hx, map_mul]
  have hx_not_L : x ∉ evalSetSLeft θ a b s := Finset.disjoint_left.mp hdisjRL hx
  have hx_ma : (x ^ ((r ^ 2 - 1) / a)) ^ ((r + 1) / 2) = (-1 : F) ^ ((r + 1) / 2) :=
    mem_evalSetSRight_pow_ma_pow_div_two hF hr hθ ha ha4 hb_even h2a hx
  rw [evalSetSRight_def, Finset.mem_biUnion] at hx
  obtain ⟨i, hi, hxi⟩ := hx
  rw [evalSetSRight_def,
    nodalDeriv_disjoint_biUnion _ _ (pairwiseDisjoint_evalSetSRight hθ haF hbF ha_even ht) hi hxi,
    map_mul, map_prod]
  have hβ : quadraticChar F ((θ ^ b : Fˣ) : F) = 1 := by
    rw [Units.val_pow_eq_pow_val, quadraticChar_unit_pow_generator hF hr hθ,
      Even.neg_one_pow hb_even]
  have hmb_dvd : Fintype.card (Subgroup.zpowers (θ ^ b)) ∣ Fintype.card F - 1 := by
    rw [hcardB, hF]
    exact Nat.div_dvd_of_dvd hb
  have hmb_even : Even (Fintype.card (Subgroup.zpowers (θ ^ b))) := by
    rw [hcardB]
    exact (two_mul_b_dvd_sq_sub_one_of_mod_four_eq_one hr4 ha4 hb h2b).2
  have hhead : quadraticChar F
      (nodalDeriv (cosetFinset (Subgroup.zpowers (θ ^ b)) ((θ ^ (a / 2)) ^ (2 * i + 1))) x) =
      -1 := by
    have hodd_half : Odd (a / 2 * (2 * i + 1)) := by
      have ha_half : Odd (a / 2) := ⟨a / 4, by omega⟩
      exact ha_half.mul ⟨i, rfl⟩
    rw [quadraticChar_nodalDeriv_cosetFinset_zpowers hF hr hmb_dvd hmb_even hβ hxi,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← pow_mul,
      quadraticChar_unit_pow_generator hF hr hθ, Odd.neg_one_pow hodd_half]
  have hx_mb : (x ^ ((r ^ 2 - 1) / b)) ^ r = x ^ ((r ^ 2 - 1) / b) :=
    pow_mb_pow_r_eq_self_of_mem_cosetFinset hF
      (beta_pow_mb_mul_r_sub_one hF hr hb hb_even)
      (by
        rw [← pow_mul, mul_comm (2 * i + 1), pow_mul,
          gamma_pow_mb_mul_r_sub_one hF ha_even hb h2b, one_pow])
      hxi
  have hB : ∏ l ∈ (Finset.range t).erase i,
      quadraticChar F
        ((Lagrange.nodal (cosetFinset (Subgroup.zpowers (θ ^ b))
          ((θ ^ (a / 2)) ^ (2 * l + 1))) id).eval x) = 1 := by
    refine Finset.prod_eq_one fun l hl ↦ ?_
    have hx_not_l : x ∉ cosetFinset (Subgroup.zpowers (θ ^ b))
        ((θ ^ (a / 2)) ^ (2 * l + 1)) :=
      Finset.disjoint_left.mp
        (pairwiseDisjoint_evalSetSRight hθ haF hbF ha_even ht hi
          (Finset.mem_of_mem_erase hl) (Finset.ne_of_mem_erase hl).symm) hxi
    refine quadraticChar_eval_nodal_cosetFinset_B_eq_one hF hr hθ hb ?_ hx_not_l hx_mb
    rw [← pow_mul, mul_comm (2 * l + 1), pow_mul,
      gamma_pow_mb_mul_r_sub_one hF ha_even hb h2b, one_pow]
  have hw : quadraticChar F ((Lagrange.nodal (evalSetSLeft θ a b s) id).eval x) = 1 := by
    rw [evalSetSLeft_def,
      eval_nodal_biUnion _ _ (pairwiseDisjoint_evalSetSLeft hθ haF hbF hs), map_prod]
    refine Finset.prod_eq_one fun h hh ↦ ?_
    have hx_not_h : x ∉ cosetFinset (Subgroup.zpowers (θ ^ a)) ((θ ^ b) ^ h) := by
      intro hxh
      exact hx_not_L (evalSetSLeft_def θ a b s ▸ Finset.mem_biUnion.mpr ⟨h, hh, hxh⟩)
    rw [quadraticChar_eval_nodal_cosetFinset_A hF hr hθ ha hx_not_h hx_ma
      (beta_pow_ma_pow_div_two hF hr hθ ha hb_even h2a h),
      add_zero, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hhead, hB, hw, mul_one, mul_one]

/-- Nodal derivative quadratic character on the left branch of `evalSetT`:
for `x ∈ evalSetTLeft θ a b t`,
`quadraticChar F (nodalDeriv (evalSetT θ a b s t) x) =
  (-1 : ℤ) ^ (((r + 1) * b / (2 * a)) * s ^ 2)`. -/
theorem quadraticChar_nodalDeriv_evalSetT_left {r a b s t : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ : Fˣ}
    (hθ : orderOf θ = Fintype.card F - 1)
    (hr4 : r % 4 = 3) (ha : a ∣ r ^ 2 - 1) (hb : b ∣ r ^ 2 - 1)
    (ha_even : Even a) (hb4 : b % 4 = 2)
    (h2a : 2 * a ∣ b * (r + 1)) (h2b : 2 * b ∣ a * (r - 1))
    (hs : s ≤ a / Nat.gcd a b) (ht : t ≤ b / Nat.gcd a b)
    {x : F} (hx : x ∈ evalSetTLeft θ a b t) :
    quadraticChar F (nodalDeriv (evalSetT θ a b s t) x) =
      (-1 : ℤ) ^ (((r + 1) * b / (2 * a)) * s ^ 2) := by
  have hb_even : Even b := ⟨b / 2, by omega⟩
  have haF : a ∣ Fintype.card F - 1 := hF ▸ ha
  have hbF : b ∣ Fintype.card F - 1 := hF ▸ hb
  have hs' : s ≤ a / Nat.gcd b a := by rwa [Nat.gcd_comm]
  have ht' : t ≤ b / Nat.gcd b a := by rwa [Nat.gcd_comm]
  have hcardB : Fintype.card (Subgroup.zpowers (θ ^ b)) = (r ^ 2 - 1) / b := by
    rw [card_zpowers_pow_of_orderOf hθ hbF, hF]
  have hdisjLR := disjoint_evalSetSLeft_evalSetSRight hF hr hθ hb4 ha_even (s := t) (t := s)
  rw [evalSetT_def, evalSetTLeft_def, evalSetTRight_def,
    nodalDeriv_disjoint_union hdisjLR (evalSetTLeft_def θ a b t ▸ hx), map_mul]
  have hx_not_R : x ∉ evalSetSRight θ b a s :=
    Finset.disjoint_left.mp hdisjLR (evalSetTLeft_def θ a b t ▸ hx)
  have hx_ma : (x ^ ((r ^ 2 - 1) / a)) ^ ((r + 1) / 2) = (-1 : F) ^ 0 :=
    mem_evalSetTLeft_pow_ma_pow_div_two hF hr hθ ha hb_even h2a hx
  rw [evalSetTLeft_def, evalSetSLeft_def, Finset.mem_biUnion] at hx
  obtain ⟨i, hi, hxi⟩ := hx
  rw [evalSetSLeft_def,
    nodalDeriv_disjoint_biUnion _ _ (pairwiseDisjoint_evalSetSLeft hθ hbF haF ht') hi hxi,
    map_mul, map_prod]
  have hβ : quadraticChar F ((θ ^ b : Fˣ) : F) = 1 := by
    rw [Units.val_pow_eq_pow_val, quadraticChar_unit_pow_generator hF hr hθ,
      Even.neg_one_pow hb_even]
  have hmb_dvd : Fintype.card (Subgroup.zpowers (θ ^ b)) ∣ Fintype.card F - 1 := by
    rw [hcardB, hF]
    exact Nat.div_dvd_of_dvd hb
  have hmb_even : Even (Fintype.card (Subgroup.zpowers (θ ^ b))) := by
    rw [hcardB]
    exact (two_mul_dvd_sq_sub_one_of_mod_four_eq_two hr hb hb4).2
  have hhead : quadraticChar F
      (nodalDeriv (cosetFinset (Subgroup.zpowers (θ ^ b)) ((θ ^ a) ^ i)) x) = 1 := by
    rw [quadraticChar_nodalDeriv_cosetFinset_zpowers hF hr hmb_dvd hmb_even hβ hxi,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← pow_mul,
      quadraticChar_unit_pow_generator hF hr hθ, Even.neg_one_pow (ha_even.mul_right i)]
  have hx_mb : (x ^ ((r ^ 2 - 1) / b)) ^ r = x ^ ((r ^ 2 - 1) / b) :=
    pow_mb_pow_r_eq_self_of_mem_cosetFinset hF
      (beta_pow_mb_mul_r_sub_one hF hr hb hb_even)
      (by
        rw [← pow_mul, mul_comm i, pow_mul, alpha_pow_mb_mul_r_sub_one hF ha_even hb h2b, one_pow])
      hxi
  have hB : ∏ l ∈ (Finset.range t).erase i,
      quadraticChar F
        ((Lagrange.nodal (cosetFinset (Subgroup.zpowers (θ ^ b)) ((θ ^ a) ^ l)) id).eval x) =
      1 := by
    refine Finset.prod_eq_one fun l hl ↦ ?_
    have hx_not_l : x ∉ cosetFinset (Subgroup.zpowers (θ ^ b)) ((θ ^ a) ^ l) :=
      Finset.disjoint_left.mp
        (pairwiseDisjoint_evalSetSLeft hθ hbF haF ht' hi
          (Finset.mem_of_mem_erase hl) (Finset.ne_of_mem_erase hl).symm) hxi
    refine quadraticChar_eval_nodal_cosetFinset_B_eq_one hF hr hθ hb ?_ hx_not_l hx_mb
    rw [← pow_mul, mul_comm l, pow_mul, alpha_pow_mb_mul_r_sub_one hF ha_even hb h2b, one_pow]
  have hr_half_even : Even ((r + 1) / 2) := ⟨(r + 1) / 4, by omega⟩
  have hu' : quadraticChar F ((Lagrange.nodal (evalSetSRight θ b a s) id).eval x) =
      (-1 : ℤ) ^ (((r + 1) * b / (2 * a)) * s ^ 2) := by
    rw [evalSetSRight_def,
      eval_nodal_biUnion _ _ (pairwiseDisjoint_evalSetSRight hθ hbF haF hb_even hs'), map_prod]
    have hcongr : ∏ h ∈ Finset.range s,
        quadraticChar F
          ((Lagrange.nodal (cosetFinset (Subgroup.zpowers (θ ^ a))
            ((θ ^ (b / 2)) ^ (2 * h + 1))) id).eval x) =
        ∏ _h ∈ Finset.range s, (-1 : ℤ) ^ ((r + 1) * b / (2 * a)) := by
      refine Finset.prod_congr rfl fun h hh ↦ ?_
      have hx_not_h : x ∉ cosetFinset (Subgroup.zpowers (θ ^ a))
          ((θ ^ (b / 2)) ^ (2 * h + 1)) := by
        intro hxh
        exact hx_not_R (evalSetSRight_def θ b a s ▸ Finset.mem_biUnion.mpr ⟨h, hh, hxh⟩)
      rw [quadraticChar_eval_nodal_cosetFinset_A hF hr hθ ha hx_not_h hx_ma
        (xi_odd_pow_ma_pow_div_two hF hr hθ ha hb_even h2a h),
        add_zero, pow_add, Even.neg_one_pow hr_half_even, one_mul, mul_comm, pow_mul,
        Odd.neg_one_pow ⟨h, rfl⟩]
    rw [hcongr, Finset.prod_const, Finset.card_range, ← pow_mul]
    rcases Nat.even_or_odd s with hs_ev | hs_od
    · rw [Even.neg_one_pow (hs_ev.mul_left _),
        Even.neg_one_pow ((hs_ev.pow_of_ne_zero (by decide)).mul_left _)]
    · rw [mul_comm _ s, pow_mul, Odd.neg_one_pow hs_od,
        mul_comm _ (s ^ 2), pow_mul, Odd.neg_one_pow hs_od.pow]
  rw [hhead, hB, mul_one, one_mul, hu']

/-- Nodal derivative quadratic character on the right branch of `evalSetT`:
for `x ∈ evalSetTRight θ a b s`, `quadraticChar F (nodalDeriv (evalSetT θ a b s t) x) = -1`. -/
theorem quadraticChar_nodalDeriv_evalSetT_right {r a b s t : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ : Fˣ}
    (hθ : orderOf θ = Fintype.card F - 1)
    (hr4 : r % 4 = 3) (ha : a ∣ r ^ 2 - 1) (hb : b ∣ r ^ 2 - 1)
    (ha_even : Even a) (hb4 : b % 4 = 2)
    (h2a : 2 * a ∣ b * (r + 1)) (h2b : 2 * b ∣ a * (r - 1))
    (hs : s ≤ a / Nat.gcd a b) (ht : t ≤ b / Nat.gcd a b)
    {x : F} (hx : x ∈ evalSetTRight θ a b s) :
    quadraticChar F (nodalDeriv (evalSetT θ a b s t) x) = -1 := by
  have hb_even : Even b := ⟨b / 2, by omega⟩
  have haF : a ∣ Fintype.card F - 1 := hF ▸ ha
  have hbF : b ∣ Fintype.card F - 1 := hF ▸ hb
  have hs' : s ≤ a / Nat.gcd b a := by rwa [Nat.gcd_comm]
  have ht' : t ≤ b / Nat.gcd b a := by rwa [Nat.gcd_comm]
  have hcardA : Fintype.card (Subgroup.zpowers (θ ^ a)) = (r ^ 2 - 1) / a := by
    rw [card_zpowers_pow_of_orderOf hθ haF, hF]
  have hdisjRL :=
    (disjoint_evalSetSLeft_evalSetSRight hF hr hθ hb4 ha_even (s := t) (t := s)).symm
  rw [evalSetT_def, evalSetTLeft_def, evalSetTRight_def, Finset.union_comm,
    nodalDeriv_disjoint_union hdisjRL (evalSetTRight_def θ a b s ▸ hx), map_mul]
  have hx_not_L : x ∉ evalSetSLeft θ b a t :=
    Finset.disjoint_left.mp hdisjRL (evalSetTRight_def θ a b s ▸ hx)
  rw [evalSetTRight_def, evalSetSRight_def, Finset.mem_biUnion] at hx
  obtain ⟨i, hi, hxi⟩ := hx
  rw [evalSetSRight_def,
    nodalDeriv_disjoint_biUnion _ _ (pairwiseDisjoint_evalSetSRight hθ hbF haF hb_even hs') hi hxi,
    map_mul, map_prod]
  have hα : quadraticChar F ((θ ^ a : Fˣ) : F) = 1 := by
    rw [Units.val_pow_eq_pow_val, quadraticChar_unit_pow_generator hF hr hθ,
      Even.neg_one_pow ha_even]
  have hma_dvd : Fintype.card (Subgroup.zpowers (θ ^ a)) ∣ Fintype.card F - 1 := by
    rw [hcardA, hF]
    exact Nat.div_dvd_of_dvd ha
  have hma_even : Even (Fintype.card (Subgroup.zpowers (θ ^ a))) := by
    rw [hcardA]
    exact (two_mul_a_dvd_sq_sub_one_of_mod_four_eq_three hr4 hb4 ha h2a).2
  have hhead : quadraticChar F
      (nodalDeriv (cosetFinset (Subgroup.zpowers (θ ^ a)) ((θ ^ (b / 2)) ^ (2 * i + 1))) x) =
      -1 := by
    have hodd_half : Odd (b / 2 * (2 * i + 1)) := by
      have hb_half : Odd (b / 2) := ⟨b / 4, by omega⟩
      exact hb_half.mul ⟨i, rfl⟩
    rw [quadraticChar_nodalDeriv_cosetFinset_zpowers hF hr hma_dvd hma_even hα hxi,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← pow_mul,
      quadraticChar_unit_pow_generator hF hr hθ, Odd.neg_one_pow hodd_half]
  have hx_ma : (x ^ ((r ^ 2 - 1) / a)) ^ ((r + 1) / 2) =
      (-1 : F) ^ (((r + 1) * b / (2 * a)) * (2 * i + 1)) := by
    rw [← hcardA, pow_card_eq_of_mem_cosetFinset hxi, hcardA]
    exact xi_odd_pow_ma_pow_div_two hF hr hθ ha hb_even h2a i
  have hr_half_even : Even ((r + 1) / 2) := ⟨(r + 1) / 4, by omega⟩
  have hw' : ∏ l ∈ (Finset.range s).erase i,
      quadraticChar F
        ((Lagrange.nodal (cosetFinset (Subgroup.zpowers (θ ^ a))
          ((θ ^ (b / 2)) ^ (2 * l + 1))) id).eval x) = 1 := by
    refine Finset.prod_eq_one fun l hl ↦ ?_
    have hx_not_l : x ∉ cosetFinset (Subgroup.zpowers (θ ^ a))
        ((θ ^ (b / 2)) ^ (2 * l + 1)) :=
      Finset.disjoint_left.mp
        (pairwiseDisjoint_evalSetSRight hθ hbF haF hb_even hs' hi
          (Finset.mem_of_mem_erase hl) (Finset.ne_of_mem_erase hl).symm) hxi
    rw [quadraticChar_eval_nodal_cosetFinset_A hF hr hθ ha hx_not_l hx_ma
      (xi_odd_pow_ma_pow_div_two hF hr hθ ha hb_even h2a l)]
    have hev_sum : Even ((r + 1) / 2 + ((r + 1) * b / (2 * a)) * (2 * i + 1) +
        ((r + 1) * b / (2 * a)) * (2 * l + 1)) := by
      have hev_two : Even (((r + 1) * b / (2 * a)) * (2 * i + 1) +
          ((r + 1) * b / (2 * a)) * (2 * l + 1)) :=
        ⟨((r + 1) * b / (2 * a)) * (i + l + 1), by ring⟩
      rw [add_assoc]
      exact hr_half_even.add hev_two
    exact Even.neg_one_pow hev_sum
  have hx_mb : (x ^ ((r ^ 2 - 1) / b)) ^ r = x ^ ((r ^ 2 - 1) / b) :=
    pow_mb_pow_r_eq_self_of_mem_cosetFinset hF
      (alpha_pow_mb_mul_r_sub_one hF ha_even hb h2b)
      (by
        rw [← pow_mul, mul_comm (2 * i + 1), pow_mul,
          xi_pow_mb_mul_r_sub_one hF hr hb hb_even, one_pow])
      hxi
  have hB : quadraticChar F ((Lagrange.nodal (evalSetSLeft θ b a t) id).eval x) = 1 := by
    rw [evalSetSLeft_def,
      eval_nodal_biUnion _ _ (pairwiseDisjoint_evalSetSLeft hθ hbF haF ht'), map_prod]
    refine Finset.prod_eq_one fun h hh ↦ ?_
    have hx_not_h : x ∉ cosetFinset (Subgroup.zpowers (θ ^ b)) ((θ ^ a) ^ h) := by
      intro hxh
      exact hx_not_L (evalSetSLeft_def θ b a t ▸ Finset.mem_biUnion.mpr ⟨h, hh, hxh⟩)
    refine quadraticChar_eval_nodal_cosetFinset_B_eq_one hF hr hθ hb ?_ hx_not_h hx_mb
    rw [← pow_mul, mul_comm h, pow_mul, alpha_pow_mb_mul_r_sub_one hF ha_even hb h2b, one_pow]
  rw [hhead, hw', hB, mul_one, mul_one]

/-! ### 3. Combined Parity Formulas and Discrepancy-Failure Witnesses -/

/-- On `evalSetS θ a b s t`, when `r % 4 = 1` and `Even s`, every `x ∈ S` satisfies
`quadraticChar F (nodalDeriv S x) = -1`. -/
theorem quadraticChar_nodalDeriv_evalSetS_of_even {r a b s t : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ : Fˣ}
    (hθ : orderOf θ = Fintype.card F - 1)
    (hr4 : r % 4 = 1) (ha : a ∣ r ^ 2 - 1) (hb : b ∣ r ^ 2 - 1)
    (ha4 : a % 4 = 2) (hb_even : Even b)
    (h2a : 2 * a ∣ b * (r + 1)) (h2b : 2 * b ∣ a * (r - 1))
    (hs1 : 1 ≤ s) (hs : s ≤ a / Nat.gcd a b) (ht : t ≤ b / Nat.gcd a b)
    (hs_even : Even s) {x : F} (hx : x ∈ evalSetS θ a b s t) :
    quadraticChar F (nodalDeriv (evalSetS θ a b s t) x) = -1 := by
  rw [evalSetS_def, Finset.mem_union] at hx
  rcases hx with hxL | hxR
  · rw [quadraticChar_nodalDeriv_evalSetS_left hF hr hθ ha hb ha4 hb_even h2a h2b hs ht hxL]
    have hr_half_odd : Odd ((r + 1) / 2) := ⟨(r + 1) / 4, by omega⟩
    have hs_sub_odd : Odd (s - 1) := by
      rcases hs_even with ⟨k, rfl⟩
      exact ⟨k - 1, by omega⟩
    exact Odd.neg_one_pow (hr_half_odd.mul hs_sub_odd)
  · exact quadraticChar_nodalDeriv_evalSetS_right hF hr hθ hr4 ha hb ha4 hb_even h2a h2b hs ht hxR

/-- On `evalSetS θ a b s t`, when `r % 4 = 1` and `Odd s`, every `x ∈ S` satisfies
`quadraticChar F (x * nodalDeriv S x) = 1`. -/
theorem quadraticChar_mul_nodalDeriv_evalSetS_of_odd {r a b s t : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ : Fˣ}
    (hθ : orderOf θ = Fintype.card F - 1)
    (hr4 : r % 4 = 1) (ha : a ∣ r ^ 2 - 1) (hb : b ∣ r ^ 2 - 1)
    (ha4 : a % 4 = 2) (hb_even : Even b)
    (h2a : 2 * a ∣ b * (r + 1)) (h2b : 2 * b ∣ a * (r - 1))
    (hs : s ≤ a / Nat.gcd a b) (ht : t ≤ b / Nat.gcd a b)
    (hs_odd : Odd s) {x : F} (hx : x ∈ evalSetS θ a b s t) :
    quadraticChar F (x * nodalDeriv (evalSetS θ a b s t) x) = 1 := by
  have ha_even : Even a := ⟨a / 2, by omega⟩
  rw [map_mul]
  rw [evalSetS_def, Finset.mem_union] at hx
  rcases hx with hxL | hxR
  · rw [quadraticChar_of_mem_evalSetSLeft hF hr hθ ha_even hb_even hxL, one_mul,
      quadraticChar_nodalDeriv_evalSetS_left hF hr hθ ha hb ha4 hb_even h2a h2b hs ht hxL]
    have hs_sub_even : Even (s - 1) := by
      rcases hs_odd with ⟨k, rfl⟩
      exact ⟨k, by omega⟩
    exact Even.neg_one_pow (hs_sub_even.mul_left _)
  · rw [quadraticChar_of_mem_evalSetSRight hF hr hθ ha4 hb_even hxR,
      quadraticChar_nodalDeriv_evalSetS_right hF hr hθ hr4 ha hb ha4 hb_even h2a h2b hs ht hxR]
    norm_num

/-- On `evalSetT θ a b s t`, when `r % 4 = 3` and `Odd (((r + 1) * b / (2 * a)) * s ^ 2)`, every
`x ∈ T` satisfies `quadraticChar F (nodalDeriv T x) = -1`. -/
theorem quadraticChar_nodalDeriv_evalSetT_of_odd {r a b s t : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ : Fˣ}
    (hθ : orderOf θ = Fintype.card F - 1)
    (hr4 : r % 4 = 3) (ha : a ∣ r ^ 2 - 1) (hb : b ∣ r ^ 2 - 1)
    (ha_even : Even a) (hb4 : b % 4 = 2)
    (h2a : 2 * a ∣ b * (r + 1)) (h2b : 2 * b ∣ a * (r - 1))
    (hs : s ≤ a / Nat.gcd a b) (ht : t ≤ b / Nat.gcd a b)
    (hodd : Odd (((r + 1) * b / (2 * a)) * s ^ 2))
    {x : F} (hx : x ∈ evalSetT θ a b s t) :
    quadraticChar F (nodalDeriv (evalSetT θ a b s t) x) = -1 := by
  rw [evalSetT_def, Finset.mem_union] at hx
  rcases hx with hxL | hxR
  · rw [quadraticChar_nodalDeriv_evalSetT_left hF hr hθ hr4 ha hb ha_even hb4 h2a h2b hs ht hxL,
      Odd.neg_one_pow hodd]
  · exact quadraticChar_nodalDeriv_evalSetT_right hF hr hθ hr4 ha hb ha_even hb4 h2a h2b hs ht hxR

/-- On `evalSetT θ a b s t`, when `r % 4 = 3` and `Even (((r + 1) * b / (2 * a)) * s ^ 2)`, every
`x ∈ T` satisfies `quadraticChar F (x * nodalDeriv T x) = 1`. -/
theorem quadraticChar_mul_nodalDeriv_evalSetT_of_even {r a b s t : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ : Fˣ}
    (hθ : orderOf θ = Fintype.card F - 1)
    (hr4 : r % 4 = 3) (ha : a ∣ r ^ 2 - 1) (hb : b ∣ r ^ 2 - 1)
    (ha_even : Even a) (hb4 : b % 4 = 2)
    (h2a : 2 * a ∣ b * (r + 1)) (h2b : 2 * b ∣ a * (r - 1))
    (hs : s ≤ a / Nat.gcd a b) (ht : t ≤ b / Nat.gcd a b)
    (heven : Even (((r + 1) * b / (2 * a)) * s ^ 2))
    {x : F} (hx : x ∈ evalSetT θ a b s t) :
    quadraticChar F (x * nodalDeriv (evalSetT θ a b s t) x) = 1 := by
  have hb_even : Even b := ⟨b / 2, by omega⟩
  rw [map_mul]
  rw [evalSetT_def, Finset.mem_union] at hx
  rcases hx with hxL | hxR
  · have hxL' : x ∈ evalSetSLeft θ b a t := evalSetTLeft_def θ a b t ▸ hxL
    rw [quadraticChar_of_mem_evalSetSLeft hF hr hθ hb_even ha_even hxL', one_mul,
      quadraticChar_nodalDeriv_evalSetT_left hF hr hθ hr4 ha hb ha_even hb4 h2a h2b hs ht hxL,
      Even.neg_one_pow heven]
  · have hxR' : x ∈ evalSetSRight θ b a s := evalSetTRight_def θ a b s ▸ hxR
    rw [quadraticChar_of_mem_evalSetSRight hF hr hθ hb4 ha_even hxR',
      quadraticChar_nodalDeriv_evalSetT_right hF hr hθ hr4 ha hb ha_even hb4 h2a h2b hs ht hxR]
    norm_num

/-- On the left branch of `evalSetT` when `r % 4 = 3` and `Even (((r + 1) * b / (2 * a)) * s ^ 2)`,
`quadraticChar F (nodalDeriv T x) = 1` (opposite in sign to `-1` on the right branch). -/
theorem quadraticChar_nodalDeriv_evalSetT_left_of_even {r a b s t : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ : Fˣ}
    (hθ : orderOf θ = Fintype.card F - 1)
    (hr4 : r % 4 = 3) (ha : a ∣ r ^ 2 - 1) (hb : b ∣ r ^ 2 - 1)
    (ha_even : Even a) (hb4 : b % 4 = 2)
    (h2a : 2 * a ∣ b * (r + 1)) (h2b : 2 * b ∣ a * (r - 1))
    (hs : s ≤ a / Nat.gcd a b) (ht : t ≤ b / Nat.gcd a b)
    (heven : Even (((r + 1) * b / (2 * a)) * s ^ 2))
    {x : F} (hx : x ∈ evalSetTLeft θ a b t) :
    quadraticChar F (nodalDeriv (evalSetT θ a b s t) x) = 1 := by
  rw [quadraticChar_nodalDeriv_evalSetT_left hF hr hθ hr4 ha hb ha_even hb4 h2a h2b hs ht hx,
    Even.neg_one_pow heven]

/-- When `r % 4 = 3`, `1 ≤ s`, `1 ≤ t`, and `Even (((r + 1) * b / (2 * a)) * s ^ 2)`, the
quadratic character of `nodalDeriv (evalSetT θ a b s t)` is non-constant on `evalSetT`, so the
constant-character even-length GRS self-duality criterion fails on `T`. -/
theorem not_exists_const_quadraticChar_nodalDeriv_evalSetT_of_even {r a b s t : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ : Fˣ}
    (hθ : orderOf θ = Fintype.card F - 1)
    (hr4 : r % 4 = 3) (ha : a ∣ r ^ 2 - 1) (hb : b ∣ r ^ 2 - 1)
    (ha_even : Even a) (hb4 : b % 4 = 2)
    (h2a : 2 * a ∣ b * (r + 1)) (h2b : 2 * b ∣ a * (r - 1))
    (hs1 : 1 ≤ s) (hs : s ≤ a / Nat.gcd a b) (ht1 : 1 ≤ t) (ht : t ≤ b / Nat.gcd a b)
    (heven : Even (((r + 1) * b / (2 * a)) * s ^ 2)) :
    ¬ ∃ c : ℤ, ∀ x ∈ evalSetT θ a b s t,
      quadraticChar F (nodalDeriv (evalSetT θ a b s t) x) = c := by
  rintro ⟨c, hc⟩
  have hx1L : (1 : F) ∈ evalSetTLeft θ a b t := by
    rw [evalSetTLeft_def, evalSetSLeft_def, Finset.mem_biUnion]
    exact ⟨0, Finset.mem_range.mpr ht1, mem_cosetFinset.mpr ⟨1, Subgroup.one_mem _, by simp⟩⟩
  have hx2R : ((θ ^ (b / 2) : Fˣ) : F) ∈ evalSetTRight θ a b s := by
    rw [evalSetTRight_def, evalSetSRight_def, Finset.mem_biUnion]
    exact ⟨0, Finset.mem_range.mpr hs1, mem_cosetFinset.mpr ⟨1, Subgroup.one_mem _, by simp⟩⟩
  have h1 := hc 1 (evalSetT_def θ a b s t ▸ Finset.mem_union_left _ hx1L)
  have h2 := hc ((θ ^ (b / 2) : Fˣ) : F) (evalSetT_def θ a b s t ▸ Finset.mem_union_right _ hx2R)
  rw [quadraticChar_nodalDeriv_evalSetT_left_of_even hF hr hθ hr4 ha hb ha_even hb4 h2a h2b hs ht
    heven hx1L] at h1
  rw [quadraticChar_nodalDeriv_evalSetT_right hF hr hθ hr4 ha hb ha_even hb4 h2a h2b hs ht
    hx2R] at h2
  omega

/-- On the left branch of `evalSetT` when `r % 4 = 3` and
`Odd (((r + 1) * b / (2 * a)) * s ^ 2)`, `quadraticChar F (-x * nodalDeriv T x) = -1` (violating
the `= 1` translation-infinity condition). -/
theorem quadraticChar_neg_mul_nodalDeriv_evalSetT_left_of_odd {r a b s t : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ : Fˣ}
    (hθ : orderOf θ = Fintype.card F - 1)
    (hr4 : r % 4 = 3) (ha : a ∣ r ^ 2 - 1) (hb : b ∣ r ^ 2 - 1)
    (ha_even : Even a) (hb4 : b % 4 = 2)
    (h2a : 2 * a ∣ b * (r + 1)) (h2b : 2 * b ∣ a * (r - 1))
    (hs : s ≤ a / Nat.gcd a b) (ht : t ≤ b / Nat.gcd a b)
    (hodd : Odd (((r + 1) * b / (2 * a)) * s ^ 2))
    {x : F} (hx : x ∈ evalSetTLeft θ a b t) :
    quadraticChar F (-x * nodalDeriv (evalSetT θ a b s t) x) = -1 := by
  have hb_even : Even b := ⟨b / 2, by omega⟩
  have hxL' : x ∈ evalSetSLeft θ b a t := evalSetTLeft_def θ a b t ▸ hx
  rw [neg_mul, neg_eq_neg_one_mul, map_mul, quadraticChar_neg_one_of_card_sq hF hr, one_mul,
    map_mul, quadraticChar_of_mem_evalSetSLeft hF hr hθ hb_even ha_even hxL', one_mul,
    quadraticChar_nodalDeriv_evalSetT_left hF hr hθ hr4 ha hb ha_even hb4 h2a h2b hs ht hx,
    Odd.neg_one_pow hodd]

/-- When `r % 4 = 3`, `1 ≤ t`, and `Odd (((r + 1) * b / (2 * a)) * s ^ 2)`, the
translation-infinity criterion `∀ x ∈ evalSetT θ a b s t, quadraticChar F (-x * nodalDeriv T x) = 1`
fails at `1 ∈ evalSetTLeft θ a b t`. -/
theorem not_forall_quadraticChar_neg_mul_nodalDeriv_evalSetT_of_odd {r a b s t : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ : Fˣ}
    (hθ : orderOf θ = Fintype.card F - 1)
    (hr4 : r % 4 = 3) (ha : a ∣ r ^ 2 - 1) (hb : b ∣ r ^ 2 - 1)
    (ha_even : Even a) (hb4 : b % 4 = 2)
    (h2a : 2 * a ∣ b * (r + 1)) (h2b : 2 * b ∣ a * (r - 1))
    (hs : s ≤ a / Nat.gcd a b) (ht1 : 1 ≤ t) (ht : t ≤ b / Nat.gcd a b)
    (hodd : Odd (((r + 1) * b / (2 * a)) * s ^ 2)) :
    ¬ ∀ x ∈ evalSetT θ a b s t,
      quadraticChar F (-x * nodalDeriv (evalSetT θ a b s t) x) = 1 := by
  intro hforall
  have hx1L : (1 : F) ∈ evalSetTLeft θ a b t := by
    rw [evalSetTLeft_def, evalSetSLeft_def, Finset.mem_biUnion]
    exact ⟨0, Finset.mem_range.mpr ht1, mem_cosetFinset.mpr ⟨1, Subgroup.one_mem _, by simp⟩⟩
  have h1 := hforall 1 (evalSetT_def θ a b s t ▸ Finset.mem_union_left _ hx1L)
  rw [quadraticChar_neg_mul_nodalDeriv_evalSetT_left_of_odd hF hr hθ hr4 ha hb ha_even hb4 h2a h2b
    hs ht hodd hx1L] at h1
  omega

end NodalDerivCharacterFormulas

end Papers.arxiv_2103_11665
