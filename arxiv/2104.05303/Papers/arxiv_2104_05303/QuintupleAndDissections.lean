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

public import Papers.arxiv_2104_05303.Defs

/-!
# Watson's Quintuple Product Identity and the 5- and 7-Dissections of $f_1$ and $f_4^3$

Formalization in Lean with standard axioms of Watson's quintuple product identity over any
commutative ring, the Rogers–Ramanujan continued-fraction series $R(X)$, Ramanujan's $5$- and
$7$-dissections of $f_1$, and the $5$-dissection of $f_4^3$, for Rinchin Drema and Nipen Saikia,
*"Arithmetic Properties For $(r,s)$-Regular Partition Functions With Distinct Parts"*
(`arXiv:2104.05303v2`).

## Main declarations

* `Papers.arxiv_2104_05303.quintuple_product_identity`: Watson's quintuple product identity
  for $f(z, z y) f(-z^4 y, -y)$ over any commutative ring with Hausdorff topology.
* `Papers.arxiv_2104_05303.rogersRamanujanR`: the Rogers–Ramanujan series
  $R(X) = f(-X^2, -X^3) / f(-X, -X^4)$, together with its unit, product, and $f_1 f_5$ laws.
* `Papers.arxiv_2104_05303.eulerProd_one_eq_five_dissection` and
  `Papers.arxiv_2104_05303.dissect_five_zero_eulerProd_one`–`dissect_five_four_eulerProd_one`:
  the $5$-dissection of $f_1$.
* `Papers.arxiv_2104_05303.ramanujanA`, `Papers.arxiv_2104_05303.ramanujanB`,
  `Papers.arxiv_2104_05303.ramanujanC`,
  `Papers.arxiv_2104_05303.eulerProd_one_eq_seven_dissection`,
  and `dissect_seven_zero_eulerProd_one`–`dissect_seven_six_eulerProd_one`: the $7$-dissection of
  $f_1$.
* `Papers.arxiv_2104_05303.dissect_five_one_eulerProd_four_cube`,
  `Papers.arxiv_2104_05303.dissect_five_two_eulerProd_four_cube`, and
  `Papers.arxiv_2104_05303.dissect_five_three_eulerProd_four_cube`: the $5$-dissection identities
  for $f_4^3$ used in modulo-$4$ congruences.

## Source correspondence

Source file: `main.tex` (`arXiv:2104.05303v2`, Sections 2 and 4):

* Section 2, Lemma 2.2 (`\eqref{u7}`, lines 251–256):
  `ramanujanA`, `ramanujanB`, `ramanujanC`, `dissect_seven_zero_eulerProd_one` through
  `dissect_seven_six_eulerProd_one`, `eulerProd_one_eq_seven_dissection`.
* Section 2, Lemma 2.3 (`\eqref{g1}`, lines 258–261):
  `rogersRamanujanR`, `rogersRamanujanR_eq_tprod`, `eulerProd_one_mul_eulerProd_five`,
  `dissect_five_zero_eulerProd_one` through `dissect_five_four_eulerProd_one`,
  `eulerProd_one_eq_five_dissection`, `eulerProd_one_eq_five_dissection_mul`.
* Section 4, Proof of Theorem 1.4 (`\eqref{s17}`–`\eqref{e13}`, lines 360–370):
  `dissect_five_zero_eulerProd_four_cube` through `dissect_five_four_eulerProd_four_cube`.

## Formalization Notes

None.
-/

public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2104_05303

/-! ### 1. Watson's Quintuple Product Identity -/

section QuintupleProduct

private lemma zero_le_mul_three_sub_two (k : ℤ) : 0 ≤ k * (3 * k - 2) := by
  rcases le_or_gt k 0 with hk | hk <;> nlinarith

private lemma zero_le_three_mul_add_one_mul_add_one (k : ℤ) : 0 ≤ (3 * k + 1) * (k + 1) := by
  rcases le_or_gt k (-1) with hk | hk <;> nlinarith

private lemma zero_le_two_mul_mul_succ (n : ℤ) : 0 ≤ 2 * n * (n + 1) := by
  rcases le_or_gt n (-1) with hn | hn <;> nlinarith

private lemma two_dvd_mul_sub_one (m : ℤ) : (2 : ℤ) ∣ m * (m - 1) := by
  obtain ⟨q, rfl | rfl⟩ := Int.even_or_odd' m
  · exact ⟨q * (2 * q - 1), by ring⟩
  · exact ⟨(2 * q + 1) * q, by ring⟩

private lemma zero_le_mul_sub_one_div_two (m : ℤ) : 0 ≤ m * (m - 1) / 2 := by
  have : 0 ≤ m * (m - 1) := by rcases le_or_gt m 0 with hm | hm <;> nlinarith
  omega

private lemma sq_le_pentagonal_neg (k : ℤ) : k.natAbs ^ 2 ≤ pentagonal (-k) := by
  have h := two_mul_natCast_pentagonal_neg k
  have hle : 2 * k ^ 2 ≤ k * (3 * k + 1) := by
    have h0 : 0 ≤ k * (k + 1) := by rcases le_or_gt k (-1) with hk | hk <;> nlinarith
    linarith
  have hcast : ((k.natAbs ^ 2 : ℕ) : ℤ) = k ^ 2 := by push_cast; simp [sq_abs]
  omega

private lemma X_pow_dvd_negOnePow_mul_pow {R : Type*} [CommRing R] {y : R⟦X⟧}
    (hXy : (PowerSeries.X : R⟦X⟧) ∣ y) {d : ℕ} {k : ℤ}
    (hk : k ∉ Finset.Icc (-(d : ℤ) - 1) (d + 1)) (a : R⟦X⟧) :
    (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ k.negOnePow • (a * y ^ pentagonal (-k)) := by
  rw [Finset.mem_Icc] at hk
  have hgt : d + 1 ≤ pentagonal (-k) :=
    ((show d + 1 ≤ k.natAbs by omega).trans (Nat.le_self_pow two_ne_zero _)).trans
      (sq_le_pentagonal_neg k)
  rw [Units.smul_def, zsmul_eq_mul]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
    ((pow_dvd_pow (PowerSeries.X : R⟦X⟧) hgt).trans (pow_dvd_pow_of_dvd hXy _)) _) _

private lemma coeff_hasSum_eq_sum_of_X_pow_dvd {ι R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {f : ι → R⟦X⟧} {A : R⟦X⟧} (hf : HasSum f A) {d : ℕ} {S : Finset ι}
    (hS : ∀ i ∉ S, (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ f i) :
    PowerSeries.coeff d A = ∑ i ∈ S, PowerSeries.coeff d (f i) :=
  ((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff R).mp hf d).unique
    (hasSum_sum_of_ne_finset_zero fun i hi ↦
      PowerSeries.X_pow_dvd_iff.mp (hS i hi) d (Nat.lt_succ_self d))

private lemma summable_of_X_pow_dvd {ι R : Type*} [CommRing R] [TopologicalSpace R]
    {f : ι → R⟦X⟧}
    (hf : ∀ d : ℕ, ∃ S : Finset ι, ∀ i ∉ S, (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ f i) :
    Summable f := by
  classical
  refine ⟨PowerSeries.mk fun d ↦ ∑ i ∈ (hf d).choose, PowerSeries.coeff d (f i), ?_⟩
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d; rw [PowerSeries.coeff_mk]
  exact hasSum_sum_of_ne_finset_zero fun i hi ↦
    PowerSeries.X_pow_dvd_iff.mp ((hf d).choose_spec i hi) d (Nat.lt_succ_self d)

private lemma hasSum_add_of_X_pow_dvd {ι R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {f g : ι → R⟦X⟧} {A B : R⟦X⟧} (hf : HasSum f A) (hg : HasSum g B)
    (hf_dvd : ∀ d : ℕ, ∃ S : Finset ι, ∀ i ∉ S, (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ f i)
    (hg_dvd : ∀ d : ℕ, ∃ T : Finset ι, ∀ i ∉ T, (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ g i) :
    HasSum (fun i ↦ f i + g i) (A + B) := by
  classical
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d
  obtain ⟨S, hS⟩ := hf_dvd d; obtain ⟨T, hT⟩ := hg_dvd d
  have hS' : ∀ i ∉ S ∪ T, (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ f i :=
    fun i hi ↦ hS i fun h ↦ hi (Finset.mem_union_left T h)
  have hT' : ∀ i ∉ S ∪ T, (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ g i :=
    fun i hi ↦ hT i fun h ↦ hi (Finset.mem_union_right S h)
  rw [map_add, coeff_hasSum_eq_sum_of_X_pow_dvd hf hS', coeff_hasSum_eq_sum_of_X_pow_dvd hg hT',
    ← Finset.sum_add_distrib]
  refine hasSum_sum_of_ne_finset_zero fun i hi ↦ by
    rw [map_add, PowerSeries.X_pow_dvd_iff.mp (hS' i hi) d (Nat.lt_succ_self d),
      PowerSeries.X_pow_dvd_iff.mp (hT' i hi) d (Nat.lt_succ_self d), add_zero]

private lemma hasSum_zsmul_of_X_pow_dvd {ι R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {f : ι → R⟦X⟧} {A : R⟦X⟧} (c : ℤˣ) (hf : HasSum f A)
    (hf_dvd : ∀ d : ℕ, ∃ S : Finset ι, ∀ i ∉ S, (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ f i) :
    HasSum (fun i ↦ c • f i) (c • A) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d
  obtain ⟨S, hS⟩ := hf_dvd d
  rw [Units.smul_def, map_zsmul, coeff_hasSum_eq_sum_of_X_pow_dvd hf hS, Finset.smul_sum]
  refine hasSum_sum_of_ne_finset_zero fun i hi ↦ by
    rw [Units.smul_def, map_zsmul,
      PowerSeries.X_pow_dvd_iff.mp (hS i hi) d (Nat.lt_succ_self d), smul_zero]

private lemma hasSum_prod_fintype_of_X_pow_dvd {α ι R : Type*} [Fintype α] [CommRing R]
    [TopologicalSpace R] [T2Space R] {f : α × ι → R⟦X⟧} {L : R⟦X⟧} (hf : HasSum f L)
    (hf_dvd : ∀ d : ℕ, ∃ S : Finset ι,
      ∀ a : α, ∀ i ∉ S, (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ f (a, i)) :
    HasSum (fun i : ι ↦ ∑ a : α, f (a, i)) L := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d
  obtain ⟨S, hS⟩ := hf_dvd d
  have hL := coeff_hasSum_eq_sum_of_X_pow_dvd hf (S := (Finset.univ : Finset α) ×ˢ S) fun p hp ↦ by
    rw [Finset.mem_product, not_and_or] at hp
    exact hp.elim (fun h ↦ absurd (Finset.mem_univ p.1) h) (hS p.1 p.2)
  rw [hL, Finset.sum_product_right]; simp only [map_sum]
  exact hasSum_sum_of_ne_finset_zero fun i hi ↦
    Finset.sum_eq_zero fun a _ ↦ PowerSeries.X_pow_dvd_iff.mp (hS a i hi) d (Nat.lt_succ_self d)

private lemma tsum_eq_sum_of_X_pow_dvd {α ι R : Type*} [Fintype α] [CommRing R]
    [TopologicalSpace R] [T2Space R] {f : α × ι → R⟦X⟧} {L : R⟦X⟧} {g : α → R⟦X⟧}
    (hf : HasSum f L) (hg : ∀ a : α, HasSum (fun i ↦ f (a, i)) (g a))
    (hf_dvd : ∀ d : ℕ, ∃ S : Finset ι,
      ∀ a : α, ∀ i ∉ S, (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ f (a, i)) :
    L = ∑ a : α, g a := by
  ext d; obtain ⟨S, hS⟩ := hf_dvd d
  have hL := coeff_hasSum_eq_sum_of_X_pow_dvd hf (S := (Finset.univ : Finset α) ×ˢ S) fun p hp ↦ by
    rw [Finset.mem_product, not_and_or] at hp
    exact hp.elim (fun h ↦ absurd (Finset.mem_univ p.1) h) (hS p.1 p.2)
  rw [map_sum, hL, Finset.sum_product]
  exact Finset.sum_congr rfl fun a _ ↦ (coeff_hasSum_eq_sum_of_X_pow_dvd (hg a) (hS a)).symm

private lemma hasSum_prod_mul_of_X_pow_dvd {ι κ R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {f : ι → R⟦X⟧} {g : κ → R⟦X⟧} {A B : R⟦X⟧}
    (hf : HasSum f A) (hg : HasSum g B)
    (hf_dvd : ∀ d : ℕ, ∃ S : Finset ι, ∀ i ∉ S, (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ f i)
    (hg_dvd : ∀ d : ℕ, ∃ T : Finset κ, ∀ j ∉ T, (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ g j) :
    HasSum (fun p : ι × κ ↦ f p.1 * g p.2) (A * B) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d
  obtain ⟨S, hS⟩ := hf_dvd d; obtain ⟨T, hT⟩ := hg_dvd d
  have hA : (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ A - ∑ i ∈ S, f i :=
    PowerSeries.X_pow_dvd_iff.mpr fun k hk ↦ by
      rw [map_sub, map_sum, sub_eq_zero]
      exact ((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff R).mp hf k).unique
        (hasSum_sum_of_ne_finset_zero fun i hi ↦ PowerSeries.X_pow_dvd_iff.mp (hS i hi) k hk)
  have hB : (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ B - ∑ j ∈ T, g j :=
    PowerSeries.X_pow_dvd_iff.mpr fun k hk ↦ by
      rw [map_sub, map_sum, sub_eq_zero]
      exact ((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff R).mp hg k).unique
        (hasSum_sum_of_ne_finset_zero fun j hj ↦ PowerSeries.X_pow_dvd_iff.mp (hT j hj) k hk)
  have hAB : (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ A * B - (∑ i ∈ S, f i) * (∑ j ∈ T, g j) := by
    rw [show A * B - (∑ i ∈ S, f i) * (∑ j ∈ T, g j) =
      (A - ∑ i ∈ S, f i) * B + (∑ i ∈ S, f i) * (B - ∑ j ∈ T, g j) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hA _) (dvd_mul_of_dvd_right hB _)
  have hcoeff := PowerSeries.X_pow_dvd_iff.mp hAB d (Nat.lt_succ_self d)
  rw [map_sub, sub_eq_zero, Finset.sum_mul_sum, ← Finset.sum_product', map_sum] at hcoeff
  rw [hcoeff]
  refine hasSum_sum_of_ne_finset_zero fun p hp ↦ PowerSeries.X_pow_dvd_iff.mp (by
    rw [Finset.mem_product, not_and_or] at hp
    exact hp.elim (fun h ↦ dvd_mul_of_dvd_left (hS p.1 h) _)
      (fun h ↦ dvd_mul_of_dvd_right (hT p.2 h) _)) d (Nat.lt_succ_self d)

private lemma mul_succ_div_two_add_mul_pred_div_two' (n : ℕ) :
    n * (n + 1) / 2 + n * (n - 1) / 2 = n ^ 2 := by
  have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
  have h2 : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
    rcases n with _ | m
    · simp
    · exact Nat.mul_div_cancel'
        (even_iff_two_dvd.mp (Nat.mul_comm (m + 1) m ▸ Nat.even_mul_succ_self m))
  have h2n : 2 * (n * (n + 1) / 2 + n * (n - 1) / 2) = 2 * n ^ 2 := by
    rw [mul_add, h1, h2]
    rcases n with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]; ring
  exact Nat.mul_left_cancel two_pos h2n

private lemma negSucc_tri_sum' (n : ℕ) :
    n * (n + 1) / 2 + (n + 1) * (n + 2) / 2 = (n + 1) ^ 2 := by
  have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
  have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (n + 1)))
  exact Nat.mul_left_cancel two_pos (by rw [mul_add, h1, h2]; ring)

private lemma two_mul_tri_nat (j : ℕ) : (2 : ℤ) * (j * (j + 1) / 2 : ℕ) = (j : ℤ) * (j + 1) := by
  exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self j))

private lemma two_mul_tri_pred_nat (j : ℕ) :
    (2 : ℤ) * (j * (j - 1) / 2 : ℕ) = (j : ℤ) * (j - 1) := by
  rcases j with _ | m
  · simp
  · have h := Nat.mul_div_cancel'
      (even_iff_two_dvd.mp (Nat.mul_comm (m + 1) m ▸ Nat.even_mul_succ_self m))
    rw [Nat.add_sub_cancel, show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring]
    exact_mod_cast h

private lemma jacobiTerm_z_mul_y {R : Type*} [CommRing R] (z y : R⟦X⟧) (m : ℤ) :
    QAnalogue.jacobiTerm z (z * y) m = z ^ (m ^ 2).toNat * y ^ (m * (m - 1) / 2).toNat := by
  cases m with
  | ofNat j =>
    rw [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, ← Nat.cast_pow, Int.toNat_natCast,
      ← two_mul_tri_pred_nat j, Int.mul_ediv_cancel_left _ (by norm_num), Int.toNat_natCast,
      mul_pow, ← mul_assoc, ← pow_add, mul_succ_div_two_add_mul_pred_div_two']
  | negSucc j =>
    have hj : (Int.negSucc j : ℤ) = -((j : ℤ) + 1) := Int.negSucc_eq j
    rw [QAnalogue.jacobiTerm_negSucc, hj, neg_sq,
      show -((j : ℤ) + 1) * (-((j : ℤ) + 1) - 1) = ((j + 1 : ℕ) : ℤ) * ((j + 1 : ℕ) + 1) by
        push_cast; ring,
      ← Nat.cast_add_one, ← Nat.cast_pow, Int.toNat_natCast, ← two_mul_tri_nat (j + 1),
      Int.mul_ediv_cancel_left _ (by norm_num), Int.toNat_natCast, mul_pow, ← mul_assoc, ← pow_add,
      negSucc_tri_sum']

private lemma jacobiTerm_neg_z_pow_four_y_neg_y {R : Type*} [CommRing R] (z y : R⟦X⟧) (n : ℤ) :
    QAnalogue.jacobiTerm (-(z ^ 4 * y)) (-y) n =
      n.negOnePow • (z ^ (2 * n * (n + 1)).toNat * y ^ (n ^ 2).toNat) := by
  rw [QAnalogue.jacobiTerm_neg_neg, ← Int.coe_negOnePow (R⟦X⟧) n, ← zsmul_eq_mul, ← Units.smul_def]
  congr 1
  cases n with
  | ofNat j =>
    have h4 : 2 * (Int.ofNat j : ℤ) * ((Int.ofNat j : ℤ) + 1) =
        ((4 * (j * (j + 1) / 2) : ℕ) : ℤ) := by
      rw [Int.ofNat_eq_natCast, Nat.cast_mul, show ((4 : ℕ) : ℤ) = 2 * 2 by rfl, mul_assoc 2 2,
        two_mul_tri_nat j]; ring
    rw [h4, Int.toNat_natCast, Int.ofNat_eq_natCast, ← Nat.cast_pow, Int.toNat_natCast,
      QAnalogue.jacobiTerm_natCast, mul_pow, mul_assoc, ← pow_add,
      mul_succ_div_two_add_mul_pred_div_two', ← pow_mul, mul_comm 4]
  | negSucc j =>
    have hj : (Int.negSucc j : ℤ) = -((j : ℤ) + 1) := Int.negSucc_eq j
    have h4 : 2 * (Int.negSucc j : ℤ) * ((Int.negSucc j : ℤ) + 1) =
        ((4 * (j * (j + 1) / 2) : ℕ) : ℤ) := by
      rw [hj, Nat.cast_mul, show ((4 : ℕ) : ℤ) = 2 * 2 by rfl, mul_assoc 2 2,
        two_mul_tri_nat j]; ring
    rw [h4, Int.toNat_natCast, QAnalogue.jacobiTerm_negSucc, hj, neg_sq, ← Nat.cast_add_one,
      ← Nat.cast_pow, Int.toNat_natCast, mul_pow, mul_assoc, ← pow_add, negSucc_tri_sum',
      ← pow_mul, mul_comm 4]

private lemma tprod_one_sub_pow_succ_eq_hasSum_pentagonal {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] {q : R⟦X⟧} (hq : PowerSeries.constantCoeff q = 0) :
    HasSum (fun t : ℤ ↦ t.negOnePow • q ^ pentagonal (-t)) (∏' n : ℕ, (1 - q ^ (n + 1))) := by
  have hXq : (PowerSeries.X : R⟦X⟧) ∣ q := PowerSeries.X_dvd_iff.mpr hq
  have hg : ∀ d : ℕ, ∃ B : ℕ, ∀ i : ℕ, B ≤ i →
      (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ (1 - q ^ (i + 1)) - 1 := fun d ↦
    ⟨d, fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr ((pow_dvd_pow (PowerSeries.X : R⟦X⟧) (by omega : d + 1 ≤ i + 1)).trans
        (pow_dvd_pow_of_dvd hXq (i + 1)))⟩
  have hprod_split := PowerSeries.tprod_eq_prod_range_tprod_mul_add (NeZero.ne 3) hg
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at hprod_split
  have h0 : (∏' n : ℕ, (1 - q ^ (3 * n + 0 + 1))) =
      ∏' n : ℕ, (1 + (-q) * ((-q) * (-q ^ 2)) ^ n) := tprod_congr fun n ↦ by
    rw [show (-q) * ((-q) * (-q ^ 2)) ^ n = -q ^ (3 * n + 0 + 1) by
      rw [show (-q) * (-q ^ 2) = q ^ 3 by ring, ← pow_mul, pow_succ]; ring, sub_eq_add_neg]
  have h1 : (∏' n : ℕ, (1 - q ^ (3 * n + 1 + 1))) =
      ∏' n : ℕ, (1 + (-q ^ 2) * ((-q) * (-q ^ 2)) ^ n) := tprod_congr fun n ↦ by
    rw [show (-q ^ 2) * ((-q) * (-q ^ 2)) ^ n = -q ^ (3 * n + 1 + 1) by
      rw [show (-q) * (-q ^ 2) = q ^ 3 by ring, ← pow_mul, neg_mul, ← pow_add]; ring,
      sub_eq_add_neg]
  have h2 : (∏' n : ℕ, (1 - q ^ (3 * n + 2 + 1))) =
      ∏' n : ℕ, (1 - ((-q) * (-q ^ 2)) ^ (n + 1)) := tprod_congr fun n ↦ by
    rw [show (-q) * (-q ^ 2) = q ^ 3 by ring, ← pow_mul, show 3 * (n + 1) = 3 * n + 2 + 1 by ring]
  have hq2 : PowerSeries.constantCoeff (-q ^ 2) = 0 := by simp [hq]
  have hq1 : PowerSeries.constantCoeff (-q) = 0 := by simp [hq]
  have hsum_jtp : HasSum (QAnalogue.jacobiTerm (-q) (-q ^ 2)) (∏' n : ℕ, (1 - q ^ (n + 1))) := by
    have heq : (∏' n : ℕ, (1 - q ^ (n + 1))) = PowerSeries.mk fun n ↦ PowerSeries.coeff n
        (∑ k ∈ Finset.Icc (-(n : ℤ)) n, QAnalogue.jacobiTerm (-q) (-q ^ 2) k) := by
      rw [hprod_split, h0, h1, h2]
      calc (∏' n : ℕ, (1 + (-q) * ((-q) * (-q ^ 2)) ^ n)) *
              (∏' n : ℕ, (1 + (-q ^ 2) * ((-q) * (-q ^ 2)) ^ n)) *
              (∏' n : ℕ, (1 - ((-q) * (-q ^ 2)) ^ (n + 1)))
          = (∏' n : ℕ, (1 - ((-q) * (-q ^ 2)) ^ (n + 1))) *
              (∏' n : ℕ, (1 + (-q) * ((-q) * (-q ^ 2)) ^ n)) *
              (∏' n : ℕ, (1 + (-q ^ 2) * ((-q) * (-q ^ 2)) ^ n)) := by ring
        _ = ∑' k : ℤ, QAnalogue.jacobiTerm (-q) (-q ^ 2) k :=
            PowerSeries.jacobi_triple_product hq1 hq2
        _ = _ := (PowerSeries.hasSum_jacobiTerm hq1 hq2).tsum_eq
    rw [heq]; exact PowerSeries.hasSum_jacobiTerm hq1 hq2
  refine ((Equiv.neg ℤ).hasSum_iff.mpr hsum_jtp).congr_fun fun t ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Equiv.neg_apply, QAnalogue.jacobiTerm_neg_neg, ← Int.negOnePow_neg t]
  cases hk : -t with
  | ofNat j =>
    have hpent : pentagonal (j : ℤ) = j * (j + 1) / 2 + 2 * (j * (j - 1) / 2) :=
      Nat.cast_injective (R := ℤ) (by
        have hp := two_mul_natCast_pentagonal (j : ℤ)
        have h1' := two_mul_tri_nat j; have h2' := two_mul_tri_pred_nat j
        have hring : (j : ℤ) * (3 * (j : ℤ) - 1) =
            (j : ℤ) * (j + 1) + 2 * ((j : ℤ) * (j - 1)) := by ring
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; linarith)
    rw [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast,
      ← Int.coe_negOnePow (R⟦X⟧) (j : ℤ), ← zsmul_eq_mul, ← Units.smul_def]
    congr 1; rw [hpent, pow_add, ← pow_mul, mul_comm 2]
  | negSucc j =>
    have hj : (Int.negSucc j : ℤ) = -((j : ℤ) + 1) := Int.negSucc_eq j
    have hpent : pentagonal (Int.negSucc j) = j * (j + 1) / 2 + 2 * ((j + 1) * (j + 2) / 2) :=
      Nat.cast_injective (R := ℤ) (by
        have hp := two_mul_natCast_pentagonal (Int.negSucc j)
        have h1' := two_mul_tri_nat j; have h2' := two_mul_tri_nat (j + 1)
        have hring : (Int.negSucc j : ℤ) * (3 * (Int.negSucc j : ℤ) - 1) =
            (j : ℤ) * (j + 1) + 2 * (((j + 1 : ℕ) : ℤ) * ((j + 1 : ℕ) + 1)) := by
          rw [hj]; push_cast; ring
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; linarith)
    rw [QAnalogue.jacobiTerm_negSucc, ← Int.coe_negOnePow (R⟦X⟧) (Int.negSucc j),
      ← zsmul_eq_mul, ← Units.smul_def]
    congr 1; rw [hpent, pow_add, ← pow_mul, mul_comm 2]

private lemma qpi_fiber_term_eq {R : Type*} [CommRing R] {z y : R⟦X⟧} {m n t k expr : ℤ}
    (hnn : 0 ≤ expr) (hsn : n.negOnePow = t.negOnePow * k.negOnePow)
    (hz : m ^ 2 + 2 * n * (n + 1) = 2 * (t * (3 * t + 1)) + expr)
    (hy : m * (m - 1) + 2 * n ^ 2 = 2 * (t * (3 * t + 1)) + k * (3 * k + 1)) :
    n.negOnePow • (z ^ (m ^ 2 + 2 * n * (n + 1)).toNat * y ^ (m * (m - 1) / 2 + n ^ 2).toNat) =
      (t.negOnePow • (z ^ 4 * y ^ 2) ^ pentagonal (-t)) *
        (k.negOnePow • (z ^ expr.toNat * y ^ pentagonal (-k))) := by
  have hpt := two_mul_natCast_pentagonal_neg t; have hpk := two_mul_natCast_pentagonal_neg k
  have hm := Int.mul_ediv_cancel' (two_dvd_mul_sub_one m)
  have hze : (m ^ 2 + 2 * n * (n + 1)).toNat = 4 * pentagonal (-t) + expr.toNat := by omega
  have hye : (m * (m - 1) / 2 + n ^ 2).toNat = 2 * pentagonal (-t) + pentagonal (-k) := by
    have h2 : 2 * (m * (m - 1) / 2 + n ^ 2) =
        2 * (2 * (pentagonal (-t) : ℤ) + (pentagonal (-k) : ℤ)) := by
      rw [mul_add, hm]; linarith
    omega
  rw [hze, hye, hsn, mul_pow, ← pow_mul, ← pow_mul, mul_comm 4, mul_comm 2, pow_add, pow_add,
    Units.smul_def, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul,
    Units.val_mul, Int.cast_mul]; ring

/-- **Watson's quintuple product identity**: for any commutative ring $R$ with Hausdorff topology
and formal power series $z, y \in R\llbracket X \rrbracket$ with zero constant coefficients,
$f(z, z y) \, f(-z^4 y, -y) = (z^4 y^2; z^4 y^2)_\infty \sum_{k \in \mathbb{Z}} (-1)^k
(z^{k(3k-2)} + z^{(3k+1)(k+1)}) y^{k(3k+1)/2}$. -/
theorem quintuple_product_identity {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {z y : R⟦X⟧} (hz : PowerSeries.constantCoeff z = 0)
    (hy : PowerSeries.constantCoeff y = 0) :
    ramanujanTheta z (z * y) * ramanujanTheta (-(z ^ 4 * y)) (-y) =
      (∏' n : ℕ, (1 - (z ^ 4 * y ^ 2) ^ (n + 1))) *
        ∑' k : ℤ, k.negOnePow •
          (z ^ (k * (3 * k - 2)).toNat * y ^ pentagonal (-k) +
            z ^ ((3 * k + 1) * (k + 1)).toNat * y ^ pentagonal (-k)) := by
  have hXz : (PowerSeries.X : R⟦X⟧) ∣ z := PowerSeries.X_dvd_iff.mpr hz
  have hXy : (PowerSeries.X : R⟦X⟧) ∣ y := PowerSeries.X_dvd_iff.mpr hy
  let F : ℤ × ℤ → R⟦X⟧ := fun (m, n) ↦
    n.negOnePow • (z ^ (m ^ 2 + 2 * n * (n + 1)).toNat * y ^ (m * (m - 1) / 2 + n ^ 2).toNat)
  have hF_eq : ∀ m n : ℤ,
      QAnalogue.jacobiTerm z (z * y) m * QAnalogue.jacobiTerm (-(z ^ 4 * y)) (-y) n =
        F (m, n) := fun m n ↦ by
    rw [jacobiTerm_z_mul_y, jacobiTerm_neg_z_pow_four_y_neg_y, Units.smul_def, zsmul_eq_mul,
      mul_left_comm, ← zsmul_eq_mul, ← Units.smul_def]
    congr 1
    have h1 : (m ^ 2 + 2 * n * (n + 1)).toNat = (m ^ 2).toNat + (2 * n * (n + 1)).toNat := by
      have := sq_nonneg m; have := zero_le_two_mul_mul_succ n; omega
    have h2 : (m * (m - 1) / 2 + n ^ 2).toNat = (m * (m - 1) / 2).toNat + (n ^ 2).toNat := by
      have := zero_le_mul_sub_one_div_two m; have := sq_nonneg n; omega
    rw [h1, h2, pow_add, pow_add]; ring
  have hF_dvd : ∀ d : ℕ, ∃ S : Finset (ℤ × ℤ), ∀ p ∉ S, (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ F p :=
    fun d ↦ ⟨Finset.Icc (-(d : ℤ) - 1) (d + 1) ×ˢ Finset.Icc (-(d : ℤ) - 1) (d + 1),
      fun ⟨m, n⟩ hp ↦ by
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, not_and_or] at hp
        have hgt : d + 1 ≤ m.natAbs ^ 2 + n.natAbs ^ 2 := by
          dsimp only at hp
          rcases hp with hm | hn
          · exact ((by omega : d + 1 ≤ m.natAbs).trans (Nat.le_self_pow two_ne_zero _)).trans
              (Nat.le_add_right _ _)
          · exact ((by omega : d + 1 ≤ n.natAbs).trans (Nat.le_self_pow two_ne_zero _)).trans
              (Nat.le_add_left _ _)
        have hm_cast : ((m.natAbs ^ 2 : ℕ) : ℤ) = m ^ 2 := by push_cast; simp [sq_abs]
        have hn_cast : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by push_cast; simp [sq_abs]
        have hmle : m.natAbs ^ 2 ≤ (m ^ 2 + 2 * n * (n + 1)).toNat := by
          have := zero_le_two_mul_mul_succ n; omega
        have hnle : n.natAbs ^ 2 ≤ (m * (m - 1) / 2 + n ^ 2).toNat := by
          have := zero_le_mul_sub_one_div_two m; omega
        have hXmn : (PowerSeries.X : R⟦X⟧) ^ (m.natAbs ^ 2 + n.natAbs ^ 2) ∣
            z ^ (m ^ 2 + 2 * n * (n + 1)).toNat * y ^ (m * (m - 1) / 2 + n ^ 2).toNat := by
          rw [pow_add]
          exact mul_dvd_mul
            ((pow_dvd_pow (PowerSeries.X : R⟦X⟧) hmle).trans (pow_dvd_pow_of_dvd hXz _))
            ((pow_dvd_pow (PowerSeries.X : R⟦X⟧) hnle).trans (pow_dvd_pow_of_dvd hXy _))
        dsimp only [F]; rw [Units.smul_def, zsmul_eq_mul]
        exact dvd_mul_of_dvd_right ((pow_dvd_pow (PowerSeries.X : R⟦X⟧) hgt).trans hXmn) _⟩
  have hLHS : HasSum F (ramanujanTheta z (z * y) * ramanujanTheta (-(z ^ 4 * y)) (-y)) := by
    have hzy : PowerSeries.constantCoeff (z * y) = 0 := by rw [map_mul, hz, zero_mul]
    have hz4y : PowerSeries.constantCoeff (-(z ^ 4 * y)) = 0 := by
      rw [map_neg, map_mul, map_pow, hz, zero_pow four_ne_zero, zero_mul, neg_zero]
    have hny : PowerSeries.constantCoeff (-y) = 0 := by rw [map_neg, hy, neg_zero]
    have hmul := hasSum_prod_mul_of_X_pow_dvd (hasSum_ramanujanTheta hz hzy)
      (hasSum_ramanujanTheta hz4y hny)
      (fun d ↦ ⟨Finset.Icc (-(d : ℤ) - 1) (d + 1), fun m hm ↦ by
        rw [Finset.mem_Icc] at hm
        have hgt : d + 1 ≤ m.natAbs ^ 2 :=
          (show d + 1 ≤ m.natAbs by omega).trans (Nat.le_self_pow two_ne_zero _)
        have hm_sq : (m ^ 2).toNat = m.natAbs ^ 2 := by
          have : ((m.natAbs ^ 2 : ℕ) : ℤ) = m ^ 2 := by push_cast; simp [sq_abs]
          omega
        rw [jacobiTerm_z_mul_y, hm_sq]
        exact dvd_mul_of_dvd_left
          ((pow_dvd_pow (PowerSeries.X : R⟦X⟧) hgt).trans (pow_dvd_pow_of_dvd hXz _)) _⟩)
      (fun d ↦ ⟨Finset.Icc (-(d : ℤ) - 1) (d + 1), fun n hn ↦ by
        rw [Finset.mem_Icc] at hn
        have hgt : d + 1 ≤ n.natAbs ^ 2 :=
          (show d + 1 ≤ n.natAbs by omega).trans (Nat.le_self_pow two_ne_zero _)
        have hn_sq : (n ^ 2).toNat = n.natAbs ^ 2 := by
          have : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by push_cast; simp [sq_abs]
          omega
        rw [jacobiTerm_neg_z_pow_four_y_neg_y, hn_sq, Units.smul_def, zsmul_eq_mul]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
          ((pow_dvd_pow (PowerSeries.X : R⟦X⟧) hgt).trans (pow_dvd_pow_of_dvd hXy _)) _) _⟩)
    exact hmul.congr_fun fun p ↦ (hF_eq p.1 p.2).symm
  let splitEquiv : Fin 3 × (ℤ × ℤ) ≃ ℤ × ℤ :=
    { toFun := fun ⟨r, k, n⟩ ↦ (3 * k + (r.val : ℤ) - 2 * n, n)
      invFun := fun ⟨m, n⟩ ↦ (⟨((m + 2 * n) % 3).toNat, by omega⟩, (m + 2 * n) / 3, n)
      left_inv := fun ⟨⟨r, hr⟩, k, n⟩ ↦ by
        have hsum : 3 * k + (r : ℤ) - 2 * n + 2 * n = 3 * k + (r : ℤ) := by ring
        ext1
        · ext1; dsimp only; rw [hsum, Int.mul_add_emod_self_left,
            Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
        · ext1
          · dsimp only; rw [hsum, Int.mul_add_ediv_left _ _ (by norm_num),
              Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
          · rfl
      right_inv := fun ⟨m, n⟩ ↦ by
        dsimp only; have hdm := Int.mul_ediv_add_emod (m + 2 * n) 3
        have hmod : 0 ≤ (m + 2 * n) % 3 := Int.emod_nonneg _ (by norm_num)
        ext1 <;> omega }
  have hLHS_split : HasSum (fun p : Fin 3 × (ℤ × ℤ) ↦ F (splitEquiv p))
      (ramanujanTheta z (z * y) * ramanujanTheta (-(z ^ 4 * y)) (-y)) :=
    splitEquiv.hasSum_iff.mpr hLHS
  have hfiber_sum : ∀ r : Fin 3, Summable (fun p : ℤ × ℤ ↦ F (splitEquiv (r, p))) := fun r ↦
    summable_of_X_pow_dvd fun d ↦ by
      obtain ⟨S, hS⟩ := hF_dvd d
      refine ⟨S.image fun p ↦ (splitEquiv.symm p).2, fun p hp ↦
        hS (splitEquiv (r, p)) fun hmem ↦ hp ?_⟩
      exact Finset.mem_image.mpr ⟨splitEquiv (r, p), hmem,
        congrArg Prod.snd (splitEquiv.left_inv (r, p))⟩
  have hLHS_fin3 :
      ramanujanTheta z (z * y) * ramanujanTheta (-(z ^ 4 * y)) (-y) =
        (∑' p : ℤ × ℤ, F (splitEquiv (0, p))) + (∑' p : ℤ × ℤ, F (splitEquiv (1, p))) +
          (∑' p : ℤ × ℤ, F (splitEquiv (2, p))) := by
    have hsum := tsum_eq_sum_of_X_pow_dvd hLHS_split (fun r ↦ (hfiber_sum r).hasSum) fun d ↦ by
      obtain ⟨S, hS⟩ := hF_dvd d
      exact ⟨S.image fun p ↦ (splitEquiv.symm p).2, fun r p hp ↦
        hS (splitEquiv (r, p)) fun hmem ↦ hp (Finset.mem_image.mpr
          ⟨splitEquiv (r, p), hmem, congrArg Prod.snd (splitEquiv.left_inv (r, p))⟩)⟩
    rw [Fin.sum_univ_three] at hsum; rw [hsum, add_assoc]
  have hS2_zero : (∑' p : ℤ × ℤ, F (splitEquiv (2, p))) = 0 := by
    let e2 : Bool × (ℤ × ℕ) ≃ ℤ × ℤ :=
      { toFun := fun ⟨b, k, j⟩ ↦ if b then (k, k + 1 + (j : ℤ)) else (k, k - (j : ℤ))
        invFun := fun ⟨k, n⟩ ↦
          if n ≤ k then (false, k, (k - n).toNat) else (true, k, (n - k - 1).toNat)
        left_inv := fun ⟨b, k, j⟩ ↦ by
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · rw [ite_eq_left_iff.mpr (fun h ↦ by exfalso; omega)]
            simp only [Prod.mk.injEq, true_and]; omega
          · rw [ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega)]
            simp only [Prod.mk.injEq, true_and]; omega
        right_inv := fun ⟨k, n⟩ ↦ by
          dsimp only; by_cases h : n ≤ k <;>
            simp only [h, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq, true_and] <;> omega }
    have h2_hasSum : HasSum (fun p : Bool × (ℤ × ℕ) ↦ F (splitEquiv (2, e2 p)))
        (∑' p : ℤ × ℤ, F (splitEquiv (2, p))) :=
      e2.hasSum_iff.mpr (hfiber_sum 2).hasSum
    have hf2_dvd : ∀ d : ℕ, ∃ S : Finset (ℤ × ℕ),
        ∀ b : Bool, ∀ p ∉ S, (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ F (splitEquiv (2, e2 (b, p))) :=
      fun d ↦ by
        obtain ⟨S, hS⟩ := hF_dvd d
        exact ⟨S.image fun p ↦ (e2.symm (splitEquiv.symm p).2).2, fun b p hp ↦
          hS (splitEquiv (2, e2 (b, p))) fun hmem ↦ hp (Finset.mem_image.mpr
            ⟨splitEquiv (2, e2 (b, p)), hmem, by
              rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]⟩)⟩
    have hfib2 := hasSum_prod_fintype_of_X_pow_dvd h2_hasSum hf2_dvd
    have hzero_fun : ∀ p : ℤ × ℕ,
        (∑ b : Bool, F (splitEquiv (2, e2 (b, p)))) = 0 := fun ⟨k, j⟩ ↦ by
      rw [Fintype.sum_bool]; dsimp only [e2, splitEquiv, F]
      simp only [Equiv.coe_fn_mk, Fin.val_two, Nat.cast_ofNat, Bool.false_eq_true, ↓reduceIte]
      set n1 : ℤ := k + 1 + (j : ℤ); set m1 : ℤ := 3 * k + 2 - 2 * n1
      set n2 : ℤ := k - (j : ℤ); set m2 : ℤ := 3 * k + 2 - 2 * n2
      have hz_eq : (m1 ^ 2 + 2 * n1 * (n1 + 1)).toNat = (m2 ^ 2 + 2 * n2 * (n2 + 1)).toNat := by
        congr 1; simp only [m1, m2, n1, n2]; ring
      have hy_eq : (m1 * (m1 - 1) / 2 + n1 ^ 2).toNat = (m2 * (m2 - 1) / 2 + n2 ^ 2).toNat := by
        have h1 := Int.mul_ediv_cancel' (two_dvd_mul_sub_one m1)
        have h2 := Int.mul_ediv_cancel' (two_dvd_mul_sub_one m2)
        have hm1 : 2 * (m1 * (m1 - 1) / 2 + n1 ^ 2) = 2 * (m2 * (m2 - 1) / 2 + n2 ^ 2) := by
          rw [mul_add, mul_add, h1, h2]; simp only [m1, m2, n1, n2]; ring
        congr 1; omega
      have hsign : (n1.negOnePow : ℤ) + (n2.negOnePow : ℤ) = 0 := by
        have hneg : n1.negOnePow * n2.negOnePow = -1 := by
          rw [← Int.negOnePow_add, show n1 + n2 = 2 * k + 1 by simp only [n1, n2]; ring,
            Int.negOnePow_two_mul_add_one]
        have h12 : n1.negOnePow = -n2.negOnePow := by
          calc n1.negOnePow = (n1.negOnePow * n2.negOnePow) * n2.negOnePow := by
                rw [mul_assoc, ← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul, mul_one]
            _ = -n2.negOnePow := by rw [hneg, neg_one_mul]
        rw [h12, Units.val_neg, neg_add_cancel]
      rw [hz_eq, hy_eq, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, ← add_mul,
        ← Int.cast_add, hsign, Int.cast_zero, zero_mul]
    exact (hasSum_zero.unique (hfib2.congr_fun fun p ↦ (hzero_fun p).symm)).symm
  let g1 : ℤ → R⟦X⟧ := fun k ↦
    k.negOnePow • (z ^ (k * (3 * k - 2)).toNat * y ^ pentagonal (-k))
  let g2 : ℤ → R⟦X⟧ := fun k ↦
    k.negOnePow • (z ^ ((3 * k + 1) * (k + 1)).toNat * y ^ pentagonal (-k))
  let fT : ℤ → R⟦X⟧ := fun t ↦ t.negOnePow • (z ^ 4 * y ^ 2) ^ pentagonal (-t)
  have hg1_dvd : ∀ d : ℕ, ∃ S : Finset ℤ, ∀ k ∉ S, (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ g1 k :=
    fun d ↦ ⟨Finset.Icc (-(d : ℤ) - 1) (d + 1), fun _ hk ↦ X_pow_dvd_negOnePow_mul_pow hXy hk _⟩
  have hg2_dvd : ∀ d : ℕ, ∃ S : Finset ℤ, ∀ k ∉ S, (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ g2 k :=
    fun d ↦ ⟨Finset.Icc (-(d : ℤ) - 1) (d + 1), fun _ hk ↦ X_pow_dvd_negOnePow_mul_pow hXy hk _⟩
  have hfT_dvd : ∀ d : ℕ, ∃ S : Finset ℤ, ∀ t ∉ S, (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ fT t :=
    fun d ↦ ⟨Finset.Icc (-(d : ℤ) - 1) (d + 1), fun t ht ↦ by
      have hXz4y2 : (PowerSeries.X : R⟦X⟧) ∣ z ^ 4 * y ^ 2 :=
        dvd_mul_of_dvd_right (dvd_pow hXy two_ne_zero) _
      simpa [fT] using X_pow_dvd_negOnePow_mul_pow hXz4y2 ht (1 : R⟦X⟧)⟩
  have hg_has : HasSum (fun k : ℤ ↦ g1 k + g2 k) ((∑' k : ℤ, g1 k) + (∑' k : ℤ, g2 k)) :=
    hasSum_add_of_X_pow_dvd (summable_of_X_pow_dvd hg1_dvd).hasSum
      (summable_of_X_pow_dvd hg2_dvd).hasSum hg1_dvd hg2_dvd
  have hRHS_hasSum : HasSum (fun p : ℤ × ℤ ↦ fT p.1 * (g1 p.2 + g2 p.2))
      ((∏' n : ℕ, (1 - (z ^ 4 * y ^ 2) ^ (n + 1))) * ∑' k : ℤ, (g1 k + g2 k)) := by
    have hq0 : PowerSeries.constantCoeff (z ^ 4 * y ^ 2) = 0 := by
      rw [map_mul, map_pow, map_pow, hz, zero_pow four_ne_zero, zero_mul]
    rw [hg_has.tsum_eq]
    refine hasSum_prod_mul_of_X_pow_dvd (f := fT) (g := fun k ↦ g1 k + g2 k)
      (tprod_one_sub_pow_succ_eq_hasSum_pentagonal hq0) hg_has hfT_dvd fun d ↦ ?_
    obtain ⟨S1, hS1⟩ := hg1_dvd d; obtain ⟨S2, hS2⟩ := hg2_dvd d
    exact ⟨S1 ∪ S2, fun k hk ↦ dvd_add (hS1 k fun h ↦ hk (Finset.mem_union_left S2 h))
      (hS2 k fun h ↦ hk (Finset.mem_union_right S1 h))⟩
  let e0 : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun ⟨t, k⟩ ↦ (-k, -k + t), invFun := fun ⟨k', n'⟩ ↦ (n' - k', -k'),
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> ring, right_inv := fun ⟨_, _⟩ ↦ by ext <;> ring }
  let e1 : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun ⟨t, k⟩ ↦ (k, k - t), invFun := fun ⟨k', n'⟩ ↦ (k' - n', k'),
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> ring, right_inv := fun ⟨_, _⟩ ↦ by ext <;> ring }
  have hS0_has : HasSum (fun p : ℤ × ℤ ↦ fT p.1 * g1 p.2) (∑' p : ℤ × ℤ, F (splitEquiv (0, p))) :=
    (e0.hasSum_iff.mpr (hfiber_sum 0).hasSum).congr_fun fun ⟨t, k⟩ ↦ by
      dsimp only [Function.comp_apply, e0, splitEquiv, F, fT, g1]
      simp only [Equiv.coe_fn_mk, Fin.val_zero, Nat.cast_zero]
      exact (qpi_fiber_term_eq (zero_le_mul_three_sub_two k)
        (by rw [Int.negOnePow_add, Int.negOnePow_neg, mul_comm]) (by ring) (by ring)).symm
  have hS1_has : HasSum (fun p : ℤ × ℤ ↦ fT p.1 * g2 p.2) (∑' p : ℤ × ℤ, F (splitEquiv (1, p))) :=
    (e1.hasSum_iff.mpr (hfiber_sum 1).hasSum).congr_fun fun ⟨t, k⟩ ↦ by
      dsimp only [Function.comp_apply, e1, splitEquiv, F, fT, g2]
      simp only [Equiv.coe_fn_mk, Fin.val_one, Nat.cast_one]
      exact (qpi_fiber_term_eq (zero_le_three_mul_add_one_mul_add_one k)
        (by rw [sub_eq_add_neg, Int.negOnePow_add, Int.negOnePow_neg, mul_comm])
        (by ring) (by ring)).symm
  have hprod_dvd : ∀ {h : ℤ → R⟦X⟧},
      (∀ d : ℕ, ∃ S : Finset ℤ, ∀ k ∉ S, (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ h k) →
      ∀ d : ℕ, ∃ S : Finset (ℤ × ℤ), ∀ p ∉ S, (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ fT p.1 * h p.2 :=
    fun hh d ↦ by
      obtain ⟨S1, hS1⟩ := hfT_dvd d; obtain ⟨S2, hS2⟩ := hh d
      exact ⟨S1 ×ˢ S2, fun p hp ↦ by
        rw [Finset.mem_product, not_and_or] at hp
        exact hp.elim (fun h1 ↦ dvd_mul_of_dvd_left (hS1 p.1 h1) _)
          (fun h2 ↦ dvd_mul_of_dvd_right (hS2 p.2 h2) _)⟩
  have hS01_eq : (∑' p : ℤ × ℤ, F (splitEquiv (0, p))) + (∑' p : ℤ × ℤ, F (splitEquiv (1, p))) =
      (∏' n : ℕ, (1 - (z ^ 4 * y ^ 2) ^ (n + 1))) * ∑' k : ℤ, (g1 k + g2 k) :=
    ((hasSum_add_of_X_pow_dvd hS0_has hS1_has (hprod_dvd hg1_dvd) (hprod_dvd hg2_dvd)).congr_fun
      fun p ↦ by rw [← mul_add]).unique hRHS_hasSum
  rw [hLHS_fin3, hS2_zero, add_zero, hS01_eq]
  refine congrArg _ (tsum_congr fun k ↦ ?_)
  dsimp only [g1, g2]; rw [← smul_add]

end QuintupleProduct

/-! ### 2. Unified JTP + QPI Dissection Helper -/

section UnifiedDissections

/-- Constant coefficient of `ramanujanTheta a b` is `1`. -/
@[simp] theorem constantCoeff_ramanujanTheta {R : Type*} [CommRing R] (a b : R⟦X⟧) :
    PowerSeries.constantCoeff (ramanujanTheta a b) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_ramanujanTheta]
  simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton,
    QAnalogue.jacobiTerm_zero, PowerSeries.coeff_one, ↓reduceIte]

/-- `ramanujanTheta a b` is a unit in `R⟦X⟧`. -/
theorem isUnit_ramanujanTheta {R : Type*} [CommRing R] (a b : R⟦X⟧) :
    IsUnit (ramanujanTheta a b) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_ramanujanTheta a b]
  exact isUnit_one

private lemma dvd_one_sub_X_pow_add {R : Type*} [CommRing R] (p r : ℕ) (hp : 0 < p) :
    ∀ d : ℕ, ∃ B : ℕ, ∀ i : ℕ, B ≤ i →
      (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ (1 - (PowerSeries.X : R⟦X⟧) ^ (p * i + r)) - 1 :=
  fun d ↦ ⟨d + 1, fun i hi ↦ by
    rw [sub_sub_cancel_left]
    exact dvd_neg.mpr
      (pow_dvd_pow _ (hi.trans (Nat.le_add_right_of_le (Nat.le_mul_of_pos_left i hp))))⟩

private lemma dvd_one_add_X_pow_add {R : Type*} [CommRing R] (p r : ℕ) (hp : 0 < p) :
    ∀ d : ℕ, ∃ B : ℕ, ∀ i : ℕ, B ≤ i →
      (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ (1 + (PowerSeries.X : R⟦X⟧) ^ (p * i + r)) - 1 :=
  fun d ↦ ⟨d + 1, fun i hi ↦ by
    rw [add_sub_cancel_left]
    exact pow_dvd_pow _ (hi.trans (Nat.le_add_right_of_le (Nat.le_mul_of_pos_left i hp)))⟩

private lemma tprod_one_sub_mul_tprod_one_sub_add {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {p r : ℕ} (hp : 0 < p) :
    (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * p * n + r))) *
        (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * p * n + (p + r)))) =
      ∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (p * n + r)) := by
  have h := PowerSeries.tprod_eq_prod_range_tprod_mul_add (NeZero.ne 2)
    (dvd_one_sub_X_pow_add (R := R) p r hp)
  rw [Finset.prod_range_succ, Finset.prod_range_one] at h; rw [h]
  congr 1 <;> refine tprod_congr fun n ↦ ?_ <;> congr 2 <;> ring

private lemma ramanujanTheta_X_pow_eq_tprod {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ramanujanTheta ((PowerSeries.X : R⟦X⟧) ^ a) (PowerSeries.X ^ b) =
      (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ ((a + b) * n + a))) *
        (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ ((a + b) * n + b))) *
        eulerProd R (a + b) := by
  have ha0 : PowerSeries.constantCoeff ((PowerSeries.X : R⟦X⟧) ^ a) = 0 := by simp [ha.ne']
  have hb0 : PowerSeries.constantCoeff ((PowerSeries.X : R⟦X⟧) ^ b) = 0 := by simp [hb.ne']
  rw [ramanujanTheta_eq_tprod ha0 hb0, eulerProd_eq_tprod R (by omega : a + b ≠ 0)]
  congr 1
  · congr 1
    · exact tprod_congr fun n ↦ by rw [← pow_add, ← pow_mul, ← pow_add, add_comm a]
    · exact tprod_congr fun n ↦ by rw [← pow_add, ← pow_mul, ← pow_add, add_comm b]
  · exact tprod_congr fun n ↦ by rw [← pow_add, ← pow_mul]

private lemma ramanujanTheta_neg_X_pow_eq_tprod {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ramanujanTheta (-(PowerSeries.X : R⟦X⟧) ^ a) (-PowerSeries.X ^ b) =
      (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ ((a + b) * n + a))) *
        (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ ((a + b) * n + b))) *
        eulerProd R (a + b) := by
  have ha0 : PowerSeries.constantCoeff (-(PowerSeries.X : R⟦X⟧) ^ a) = 0 := by simp [ha.ne']
  have hb0 : PowerSeries.constantCoeff (-(PowerSeries.X : R⟦X⟧) ^ b) = 0 := by simp [hb.ne']
  have hmul : (-(PowerSeries.X : R⟦X⟧) ^ a) * (-(PowerSeries.X : R⟦X⟧) ^ b) =
      PowerSeries.X ^ (a + b) := by rw [neg_mul_neg, ← pow_add]
  rw [ramanujanTheta_eq_tprod ha0 hb0, eulerProd_eq_tprod R (by omega : a + b ≠ 0)]
  congr 1
  · congr 1
    · exact tprod_congr fun n ↦ by
        rw [hmul, ← pow_mul, neg_mul, ← pow_add, add_comm a, ← sub_eq_add_neg]
    · exact tprod_congr fun n ↦ by
        rw [hmul, ← pow_mul, neg_mul, ← pow_add, add_comm b, ← sub_eq_add_neg]
  · exact tprod_congr fun n ↦ by rw [hmul, ← pow_mul]

private lemma theta_mul_quintuple_factor (R : Type*) [CommRing R] {p a : ℕ}
    (ha : 0 < a) (h2a : 2 * a < p) :
    ramanujanTheta ((PowerSeries.X : R⟦X⟧) ^ a) (PowerSeries.X ^ (p - a)) *
        ramanujanTheta (-(PowerSeries.X : R⟦X⟧) ^ (p + 2 * a)) (-PowerSeries.X ^ (p - 2 * a)) *
        ramanujanTheta (-(PowerSeries.X : R⟦X⟧) ^ a) (-PowerSeries.X ^ (p - a)) =
      eulerProd R (2 * p) * eulerProd R p *
        ramanujanTheta (-(PowerSeries.X : R⟦X⟧) ^ (2 * a)) (-PowerSeries.X ^ (p - 2 * a)) := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hp : 0 < p := by omega
  have hpa : 0 < p - a := by omega
  have hp2a : 0 < p - 2 * a := by omega
  rw [ramanujanTheta_X_pow_eq_tprod ha hpa,
    ramanujanTheta_neg_X_pow_eq_tprod (by omega : 0 < p + 2 * a) hp2a,
    ramanujanTheta_neg_X_pow_eq_tprod ha hpa,
    ramanujanTheta_neg_X_pow_eq_tprod (by omega : 0 < 2 * a) hp2a,
    show a + (p - a) = p by omega, show (p + 2 * a) + (p - 2 * a) = 2 * p by omega,
    show 2 * a + (p - 2 * a) = p by omega]
  have hsq1 : (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (p * n + a))) *
        (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (p * n + a))) =
      ∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * p * n + 2 * a)) := by
    rw [PowerSeries.tprod_mul_tprod (dvd_one_add_X_pow_add p a hp) (dvd_one_sub_X_pow_add p a hp)]
    exact tprod_congr fun n ↦ by
      rw [show (1 + (PowerSeries.X : R⟦X⟧) ^ (p * n + a)) *
            (1 - (PowerSeries.X : R⟦X⟧) ^ (p * n + a)) =
          1 - (PowerSeries.X ^ (p * n + a)) ^ 2 by ring, ← pow_mul]
      congr 2; ring
  have hsq2 : (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (p * n + (p - a)))) *
        (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (p * n + (p - a)))) =
      ∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * p * n + (p + (p - 2 * a)))) := by
    rw [PowerSeries.tprod_mul_tprod (dvd_one_add_X_pow_add p (p - a) hp)
      (dvd_one_sub_X_pow_add p (p - a) hp)]
    exact tprod_congr fun n ↦ by
      rw [show (1 + (PowerSeries.X : R⟦X⟧) ^ (p * n + (p - a))) *
          (1 - (PowerSeries.X : R⟦X⟧) ^ (p * n + (p - a))) =
        1 - (PowerSeries.X ^ (p * n + (p - a))) ^ 2 by ring, ← pow_mul, Nat.add_mul,
        show p * n * 2 = 2 * p * n by ring, show (p - a) * 2 = p + (p - 2 * a) by omega]
  have hjoin1 := tprod_one_sub_mul_tprod_one_sub_add (R := R) (p := p) (r := 2 * a) hp
  have hjoin2 := tprod_one_sub_mul_tprod_one_sub_add (R := R) (p := p) (r := p - 2 * a) hp
  calc _ = ((∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (p * n + a))) *
            (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (p * n + a)))) *
          (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * p * n + (p + 2 * a)))) *
          ((∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * p * n + (p - 2 * a)))) *
            ((∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (p * n + (p - a)))) *
              (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (p * n + (p - a)))))) *
          (eulerProd R (2 * p) * eulerProd R p * eulerProd R p) := by ring
    _ = _ := by rw [hsq1, hsq2, hjoin1, hjoin2]; ring

private lemma dissect_X_pow_smul {R : Type*} [CommRing R] (p r : ℕ) (hr : r < p) (c : ℤ)
    (d : ℕ) :
    PowerSeries.dissect p r (c • (PowerSeries.X : R⟦X⟧) ^ (p * d + r)) =
      c • (PowerSeries.X : R⟦X⟧) ^ d := by
  have hp0 : 0 < p := by omega
  ext n; rw [PowerSeries.coeff_dissect, map_zsmul, map_zsmul, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_X_pow]
  by_cases hnd : n = d
  · subst hnd; simp
  · have hne : p * n + r ≠ p * d + r :=
      fun h ↦ hnd (Nat.mul_left_cancel hp0 (Nat.add_right_cancel h))
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnd), smul_zero]

private lemma dissect_X_pow_smul_eq_zero {R : Type*} [CommRing R] (p r : ℕ) (hr : r < p)
    (c : ℤ) {e : ℕ} (hne : e % p ≠ r) :
    PowerSeries.dissect p r (c • (PowerSeries.X : R⟦X⟧) ^ e) = 0 := by
  ext n; rw [PowerSeries.coeff_dissect, map_zero, map_zsmul, PowerSeries.coeff_X_pow]
  split_ifs with h1
  · exfalso; exact hne (by rw [← h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hr])
  · simp

private lemma dissect_eulerProd_one_eq_of_qpi (R : Type*) [CommRing R]
    {p a r : ℕ} (ha : 0 < a) (h2a : 2 * a < p) (hr : r < p) {e1 e2 : ℤ → ℤ} (s : ℤˣ)
    (hinj : Function.Injective (Sum.elim e1 e2))
    (hcover : ∀ m : ℤ, pentagonal m % p = r → m ∈ Set.range (Sum.elim e1 e2))
    (hsign1 : ∀ k : ℤ, (e1 k).negOnePow = s * k.negOnePow)
    (hsign2 : ∀ k : ℤ, (e2 k).negOnePow = s * k.negOnePow)
    (hexp1 : ∀ k : ℤ,
      pentagonal (e1 k) = p * (a * (k * (3 * k - 2)).toNat + (p - 2 * a) * pentagonal (-k)) + r)
    (hexp2 : ∀ k : ℤ,
      pentagonal (e2 k) =
        p * (a * ((3 * k + 1) * (k + 1)).toNat + (p - 2 * a) * pentagonal (-k)) + r) :
    PowerSeries.dissect p r (eulerProd R 1) =
      s • (eulerProd R p *
        ramanujanTheta (-(PowerSeries.X : R⟦X⟧) ^ (2 * a)) (-PowerSeries.X ^ (p - 2 * a)) *
        Ring.inverse
          (ramanujanTheta (-(PowerSeries.X : R⟦X⟧) ^ a) (-PowerSeries.X ^ (p - a)))) := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hb : 0 < p - 2 * a := by omega
  have hXy : (PowerSeries.X : R⟦X⟧) ∣ PowerSeries.X ^ (p - 2 * a) := dvd_pow_self _ hb.ne'
  let g1 : ℤ → R⟦X⟧ := fun k ↦
    k.negOnePow • (((PowerSeries.X : R⟦X⟧) ^ a) ^ (k * (3 * k - 2)).toNat *
      (PowerSeries.X ^ (p - 2 * a)) ^ pentagonal (-k))
  let g2 : ℤ → R⟦X⟧ := fun k ↦
    k.negOnePow • (((PowerSeries.X : R⟦X⟧) ^ a) ^ ((3 * k + 1) * (k + 1)).toNat *
      (PowerSeries.X ^ (p - 2 * a)) ^ pentagonal (-k))
  have hg1_dvd : ∀ d : ℕ, ∃ S : Finset ℤ, ∀ k ∉ S, (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ g1 k :=
    fun d ↦ ⟨Finset.Icc (-(d : ℤ) - 1) (d + 1), fun _ hk ↦ X_pow_dvd_negOnePow_mul_pow hXy hk _⟩
  have hg2_dvd : ∀ d : ℕ, ∃ S : Finset ℤ, ∀ k ∉ S, (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ g2 k :=
    fun d ↦ ⟨Finset.Icc (-(d : ℤ) - 1) (d + 1), fun _ hk ↦ X_pow_dvd_negOnePow_mul_pow hXy hk _⟩
  have hg1_sum := summable_of_X_pow_dvd hg1_dvd; have hg2_sum := summable_of_X_pow_dvd hg2_dvd
  have hsum_elim : HasSum (Sum.elim (fun k ↦ s • g1 k) (fun k ↦ s • g2 k))
      (PowerSeries.dissect p r (eulerProd R 1)) := by
    have h0 := (hinj.hasSum_iff fun m hm ↦ dissect_X_pow_smul_eq_zero p r hr _ fun hmod ↦
      hm (hcover m hmod)).mpr (PowerSeries.hasSum_dissect (hasSum_eulerProd_one R) p r)
    refine h0.congr_fun fun x ↦ ?_
    rcases x with k | k
    · dsimp only [Function.comp_apply, Sum.elim_inl, g1]
      rw [← pow_mul, ← pow_mul, ← pow_add, Units.smul_def, Units.smul_def, Units.smul_def,
        hsign1 k, Units.val_mul, hexp1 k, dissect_X_pow_smul p r hr, mul_smul]
    · dsimp only [Function.comp_apply, Sum.elim_inr, g2]
      rw [← pow_mul, ← pow_mul, ← pow_add, Units.smul_def, Units.smul_def, Units.smul_def,
        hsign2 k, Units.val_mul, hexp2 k, dissect_X_pow_smul p r hr, mul_smul]
  have hfib_bool : PowerSeries.dissect p r (eulerProd R 1) =
      (s • ∑' k : ℤ, g1 k) + (s • ∑' k : ℤ, g2 k) := by
    have hbool : HasSum (fun q : Bool × ℤ ↦ if q.1 then s • g2 q.2 else s • g1 q.2)
        (PowerSeries.dissect p r (eulerProd R 1)) :=
      ((Equiv.boolProdEquivSum ℤ).hasSum_iff.mpr hsum_elim).congr_fun fun ⟨b, _⟩ ↦ by
        cases b <;> rfl
    have heq := tsum_eq_sum_of_X_pow_dvd hbool
      (g := fun b ↦ if b then s • ∑' k : ℤ, g2 k else s • ∑' k : ℤ, g1 k)
      (fun b ↦ by
        cases b
        · exact hasSum_zsmul_of_X_pow_dvd s hg1_sum.hasSum hg1_dvd
        · exact hasSum_zsmul_of_X_pow_dvd s hg2_sum.hasSum hg2_dvd)
      (fun d ↦ ⟨Finset.Icc (-(d : ℤ) - 1) (d + 1), fun b _ hk ↦ by
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> dsimp only [g1, g2] <;>
          rw [Units.smul_def, zsmul_eq_mul] <;>
          exact dvd_mul_of_dvd_right (X_pow_dvd_negOnePow_mul_pow hXy hk _) _⟩)
    rw [Fintype.sum_bool] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq
    rw [heq, add_comm]
  have hg_add := hasSum_add_of_X_pow_dvd hg1_sum.hasSum hg2_sum.hasSum hg1_dvd hg2_dvd
  have hdissect_tsum : PowerSeries.dissect p r (eulerProd R 1) = s • ∑' k : ℤ, (g1 k + g2 k) := by
    rw [hfib_bool, ← smul_add, ← hg_add.tsum_eq]
  have hqpi := quintuple_product_identity (R := R) (z := (PowerSeries.X : R⟦X⟧) ^ a)
    (y := PowerSeries.X ^ (p - 2 * a)) (by simp [ha.ne']) (by simp [hb.ne'])
  have hs_sq : s * s = 1 := by rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  have htsum_eq : (∑' k : ℤ, k.negOnePow •
      (((PowerSeries.X : R⟦X⟧) ^ a) ^ (k * (3 * k - 2)).toNat *
          (PowerSeries.X ^ (p - 2 * a)) ^ pentagonal (-k) +
        ((PowerSeries.X : R⟦X⟧) ^ a) ^ ((3 * k + 1) * (k + 1)).toNat *
          (PowerSeries.X ^ (p - 2 * a)) ^ pentagonal (-k))) =
      s • PowerSeries.dissect p r (eulerProd R 1) := by
    rw [hdissect_tsum, smul_smul, hs_sq, one_smul]
    refine tsum_congr fun k ↦ ?_; dsimp only [g1, g2]; rw [← smul_add]
  have hz_y : (PowerSeries.X : R⟦X⟧) ^ a * PowerSeries.X ^ (p - 2 * a) = PowerSeries.X ^ (p - a) :=
    by rw [← pow_add]; congr 1; omega
  have hz4_y : ((PowerSeries.X : R⟦X⟧) ^ a) ^ 4 * PowerSeries.X ^ (p - 2 * a) =
      PowerSeries.X ^ (p + 2 * a) := by rw [← pow_mul, ← pow_add]; congr 1; omega
  have hz4_y2 : (((PowerSeries.X : R⟦X⟧) ^ a) ^ 4 * (PowerSeries.X ^ (p - 2 * a)) ^ 2) =
      PowerSeries.X ^ (2 * p) := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
  have heuler2p : (∏' n : ℕ, (1 - ((PowerSeries.X : R⟦X⟧) ^ (2 * p)) ^ (n + 1))) =
      eulerProd R (2 * p) := by
    rw [eulerProd_eq_tprod R (by omega : 2 * p ≠ 0)]; exact tprod_congr fun n ↦ by rw [← pow_mul]
  rw [hz_y, hz4_y, hz4_y2, heuler2p, htsum_eq] at hqpi
  have hmul_theta := congrArg
    (· * ramanujanTheta (-(PowerSeries.X : R⟦X⟧) ^ a) (-PowerSeries.X ^ (p - a))) hqpi.symm
  rw [mul_smul_comm, smul_mul_assoc, theta_mul_quintuple_factor R ha h2a] at hmul_theta
  have he2p_unit : IsUnit (eulerProd R (2 * p)) := isUnit_eulerProd R (by omega)
  have hcancel1 : PowerSeries.dissect p r (eulerProd R 1) *
      ramanujanTheta (-(PowerSeries.X : R⟦X⟧) ^ a) (-PowerSeries.X ^ (p - a)) =
      s • (eulerProd R p *
        ramanujanTheta (-(PowerSeries.X : R⟦X⟧) ^ (2 * a)) (-PowerSeries.X ^ (p - 2 * a))) := by
    have hs_eq := congrArg (s • ·) hmul_theta
    rw [smul_smul, hs_sq, one_smul, mul_assoc] at hs_eq
    have hinv := congrArg (Ring.inverse (eulerProd R (2 * p)) * ·) hs_eq
    rwa [← mul_assoc (Ring.inverse _), Ring.inverse_mul_cancel _ he2p_unit, one_mul, mul_smul_comm,
      mul_assoc (eulerProd R (2 * p)), ← mul_assoc (Ring.inverse _),
      Ring.inverse_mul_cancel _ he2p_unit, one_mul] at hinv
  rw [eq_mul_ringInverse_of_mul_eq (isUnit_ramanujanTheta _ _) hcancel1, smul_mul_assoc]

private lemma dissect_eulerProd_one_eq_neg_eulerProd (R : Type*) [CommRing R]
    {p r : ℕ} (hp : 0 < p) (hr : r < p) {e : ℤ → ℤ} (hinj : Function.Injective e)
    (hcover : ∀ m : ℤ, pentagonal m % p = r → m ∈ Set.range e)
    (hsign : ∀ k : ℤ, (e k).negOnePow = -k.negOnePow)
    (hexp : ∀ k : ℤ, pentagonal (e k) = p * (p * pentagonal k) + r) :
    PowerSeries.dissect p r (eulerProd R 1) = -eulerProd R p := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have h1 : HasSum (fun k : ℤ ↦ -(k.negOnePow • (PowerSeries.X : R⟦X⟧) ^ (p * pentagonal k)))
      (PowerSeries.dissect p r (eulerProd R 1)) := by
    have h0 := (hinj.hasSum_iff fun m hm ↦ dissect_X_pow_smul_eq_zero p r hr _ fun hmod ↦
      hm (hcover m hmod)).mpr (PowerSeries.hasSum_dissect (hasSum_eulerProd_one R) p r)
    refine h0.congr_fun fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Units.smul_def, Units.smul_def, hsign k, Units.val_neg, neg_smul, hexp k,
      PowerSeries.dissect_neg, dissect_X_pow_smul p r hr]
  have he : HasSum (fun k : ℤ ↦ k.negOnePow • (PowerSeries.X : R⟦X⟧) ^ (p * pentagonal k))
      (eulerProd R p) := by
    have he0 := PowerSeries.hasSum_expand (hasSum_eulerProd_one R) p hp.ne'
    rw [expand_eulerProd, Nat.mul_one] at he0
    exact he0.congr_fun fun k ↦ by
      rw [Units.smul_def, Units.smul_def, map_zsmul, map_pow, PowerSeries.expand_X, ← pow_mul]
  have hdvd : ∀ d : ℕ, ∃ S : Finset ℤ, ∀ k ∉ S, (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
      k.negOnePow • (PowerSeries.X : R⟦X⟧) ^ (p * pentagonal k) := fun d ↦
    ⟨Finset.Icc (-(d : ℤ) - 1) (d + 1), fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      have ⟨_, _⟩ := neg_le_and_le_of_pentagonal_le (le_rfl : pentagonal k ≤ pentagonal k)
      have hgt : d + 1 ≤ p * pentagonal k :=
        (show d + 1 ≤ pentagonal k by omega).trans (Nat.le_mul_of_pos_left _ hp)
      rw [Units.smul_def, zsmul_eq_mul]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ hgt) _⟩
  have hneg := (hasSum_zsmul_of_X_pow_dvd (-1 : ℤˣ) he hdvd).congr_fun fun k ↦ by
    rw [Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul]
  rw [Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul] at hneg
  exact h1.unique hneg

private lemma dissect_eulerProd_one_eq_zero_of_mod_ne (R : Type*) [CommRing R] {p r : ℕ}
    (hr : r < p) (hne : ∀ m : ℤ, pentagonal m % p ≠ r) :
    PowerSeries.dissect p r (eulerProd R 1) = 0 := by
  ext n; rw [PowerSeries.coeff_dissect, map_zero, eulerProd_one]
  exact PowerSeries.coeff_pentagonalSeries_eq_zero _ fun ⟨m, hm⟩ ↦
    hne m (by rw [hm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr])

private lemma dissect_X_pow_mul_expand {R : Type*} [CommRing R] {m k r : ℕ}
    (hm : m ≠ 0) (hk : k < m) (hr : r < m) (f : R⟦X⟧) :
    PowerSeries.dissect m r ((PowerSeries.X : R⟦X⟧) ^ k * PowerSeries.expand m hm f) =
      if k = r then f else 0 := by
  rw [PowerSeries.dissect_mul_expand hm hr]
  split_ifs with hkr
  · subst hkr
    rw [show (PowerSeries.X : R⟦X⟧) ^ k = (PowerSeries.X : R⟦X⟧) ^ k * 1 from (mul_one _).symm,
      PowerSeries.dissect_X_pow_mul, PowerSeries.dissect_one_zero hm, one_mul]
  · have h0 : PowerSeries.dissect m r ((PowerSeries.X : R⟦X⟧) ^ k) = 0 := by
      ext n; rw [PowerSeries.coeff_dissect, map_zero, PowerSeries.coeff_X_pow, ite_eq_right_iff]
      intro h; exact absurd (by
        have := congrArg (· % m) h
        simpa [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hr] using this.symm) hkr
    rw [h0, zero_mul]

private lemma pentagonal_qpi_exp (p a r : ℕ) (v : ℤ) {k expr : ℤ} (hnn : 0 ≤ expr)
    (hring : v * (3 * v - 1) =
      2 * (p : ℤ) * a * expr + p * ((p : ℤ) - 2 * a) * (k * (3 * k + 1)) + 2 * r)
    (h2a : 2 * a ≤ p) :
    pentagonal v = p * (a * expr.toNat + (p - 2 * a) * pentagonal (-k)) + r := by
  have h1 := two_mul_natCast_pentagonal v
  have h2 := two_mul_natCast_pentagonal_neg k
  have hk := Int.toNat_of_nonneg hnn
  have hsub : ((p - 2 * a : ℕ) : ℤ) = (p : ℤ) - 2 * a := by omega
  have h2eq : 2 * (pentagonal v : ℤ) =
      2 * ((p : ℤ) * (a * (expr.toNat : ℤ) + ((p - 2 * a : ℕ) : ℤ) * pentagonal (-k)) + r) := by
    calc 2 * (pentagonal v : ℤ) = v * (3 * v - 1) := h1
      _ = 2 * ((p : ℤ) * (a * (expr.toNat : ℤ) + ((p - 2 * a : ℕ) : ℤ) * pentagonal (-k)) + r) := by
          rw [hring, hk, hsub, ← h2]; ring
  exact Nat.cast_injective (R := ℤ) (by simp only [Nat.cast_add, Nat.cast_mul]; omega)

private lemma pentagonal_neg_euler_exp (p r : ℕ) (v k : ℤ)
    (hring : v * (3 * v - 1) = (p : ℤ) * p * (k * (3 * k - 1)) + 2 * r) :
    pentagonal v = p * (p * pentagonal k) + r := by
  have h1 := two_mul_natCast_pentagonal v
  have h2 := two_mul_natCast_pentagonal k
  have h2eq : 2 * (pentagonal v : ℤ) = 2 * ((p : ℤ) * (p * pentagonal k) + r) := by
    calc 2 * (pentagonal v : ℤ) = v * (3 * v - 1) := h1
      _ = _ := by rw [hring, ← h2]; ring
  exact Nat.cast_injective (R := ℤ) (by simp only [Nat.cast_add, Nat.cast_mul]; omega)

private lemma two_mul_pentagonal_emod (p : ℕ) (m : ℤ) :
    (2 * (pentagonal m : ℤ)) % (p : ℤ) = ((m % p) * (3 * (m % p) - 1)) % p := by
  have h2 := two_mul_natCast_pentagonal m
  have hring : 2 * (pentagonal m : ℤ) =
      (p : ℤ) * (3 * p * (m / p) ^ 2 + 6 * (m / p) * (m % p) - m / p) +
        (m % p) * (3 * (m % p) - 1) := by
    calc 2 * (pentagonal m : ℤ) = m * (3 * m - 1) := h2
      _ = ((p : ℤ) * (m / p) + m % p) * (3 * ((p : ℤ) * (m / p) + m % p) - 1) := by
          rw [Int.mul_ediv_add_emod]
      _ = _ := by ring
  rw [hring, Int.mul_add_emod_self_left]

private lemma negOnePow_even_add (q r : ℤ) : (2 * q + r).negOnePow = r.negOnePow := by
  rw [Int.negOnePow_add, Int.negOnePow_two_mul, one_mul]

private lemma negOnePow_add_one (k : ℤ) : (k + 1).negOnePow = (-1 : ℤˣ) * k.negOnePow := by
  rw [Int.negOnePow_add, Int.negOnePow_one, mul_comm]

private lemma constantCoeff_ringInverse_of_one {R : Type*} [CommRing R] {u : R⟦X⟧}
    (hu : IsUnit u) (hc : PowerSeries.constantCoeff u = 1) :
    PowerSeries.constantCoeff (Ring.inverse u) = 1 := by
  have h := congrArg PowerSeries.constantCoeff (Ring.mul_inverse_cancel u hu)
  rwa [map_mul, map_one, hc, one_mul] at h

private lemma isUnit_tprod_one_sub_X_pow_add {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {p r : ℕ} (hp : 0 < p) (hr : 0 < r) :
    IsUnit (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (p * n + r))) := by
  have heq : (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (p * n + r))) =
      ∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ r * ((PowerSeries.X : R⟦X⟧) ^ p) ^ n) :=
    tprod_congr fun n ↦ by rw [← pow_mul, ← pow_add, add_comm r]
  rw [heq]
  exact PowerSeries.isUnit_tprod_one_sub_mul_pow (by simp [hr.ne']) (by simp [hp.ne'])

private lemma sum_elim_inj {e1 e2 : ℤ → ℤ} (h1 : ∀ a b, e1 a = e1 b → a = b)
    (h2 : ∀ a b, e2 a = e2 b → a = b) (h12 : ∀ a b, e1 a = e2 b → False) :
    Function.Injective (Sum.elim e1 e2) := by
  rintro (a | a) (b | b) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
  exacts [congrArg Sum.inl (h1 a b h), (h12 a b h).elim,
    (h12 b a h.symm).elim, congrArg Sum.inr (h2 a b h)]

end UnifiedDissections

/-! ### 3. Rogers–Ramanujan Series $R(X)$ and the $5$-Dissection of $f_1$ -/

section FiveDissection

/-- The Rogers–Ramanujan series $R(X) = f(-X^2, -X^3) / f(-X, -X^4)$ in $R\llbracket X
\rrbracket$. -/
noncomputable def rogersRamanujanR (R : Type*) [CommRing R] : R⟦X⟧ :=
  ramanujanTheta (-(PowerSeries.X : R⟦X⟧) ^ 2) (-PowerSeries.X ^ 3) *
    Ring.inverse (ramanujanTheta (-PowerSeries.X) (-PowerSeries.X ^ 4))

/-- Definitional unfolding of `rogersRamanujanR`. -/
theorem rogersRamanujanR_def (R : Type*) [CommRing R] :
    rogersRamanujanR R =
      ramanujanTheta (-(PowerSeries.X : R⟦X⟧) ^ 2) (-PowerSeries.X ^ 3) *
        Ring.inverse (ramanujanTheta (-PowerSeries.X) (-PowerSeries.X ^ 4)) := by
  unfold rogersRamanujanR; rfl

/-- The constant coefficient of `rogersRamanujanR R` is `1`. -/
@[simp] theorem constantCoeff_rogersRamanujanR (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (rogersRamanujanR R) = 1 := by
  rw [rogersRamanujanR_def, map_mul, constantCoeff_ramanujanTheta, one_mul]
  exact constantCoeff_ringInverse_of_one (isUnit_ramanujanTheta _ _)
    (constantCoeff_ramanujanTheta _ _)

/-- `rogersRamanujanR R` is a unit in `R⟦X⟧`. -/
theorem isUnit_rogersRamanujanR (R : Type*) [CommRing R] : IsUnit (rogersRamanujanR R) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_rogersRamanujanR]; exact isUnit_one

/-- Ring homomorphisms commute with `rogersRamanujanR`. -/
@[simp] theorem map_rogersRamanujanR {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (rogersRamanujanR R) = rogersRamanujanR S := by
  rw [rogersRamanujanR_def, rogersRamanujanR_def, map_mul, map_ramanujanTheta,
    map_ringInverse_of_isUnit _ (isUnit_ramanujanTheta _ _), map_ramanujanTheta]
  simp only [map_neg, map_pow, PowerSeries.map_X]

/-- Dilation `PowerSeries.expand` on `rogersRamanujanR`. -/
theorem expand_rogersRamanujanR {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) :
    PowerSeries.expand m hm (rogersRamanujanR R) =
      ramanujanTheta (-(PowerSeries.X : R⟦X⟧) ^ (2 * m)) (-PowerSeries.X ^ (3 * m)) *
        Ring.inverse (ramanujanTheta (-(PowerSeries.X : R⟦X⟧) ^ m) (-PowerSeries.X ^ (4 * m))) := by
  rw [rogersRamanujanR_def, map_mul, expand_ramanujanTheta hm (by simp) (by simp),
    expand_ringInverse_of_isUnit hm (isUnit_ramanujanTheta _ _),
    expand_ramanujanTheta hm (by simp) (by simp)]
  simp only [map_neg, map_pow, PowerSeries.expand_X, ← pow_mul, Nat.mul_comm m]

/-- Infinite product formula $R(X) = (X^2; X^5)_\infty (X^3; X^5)_\infty / ((X; X^5)_\infty
(X^4; X^5)_\infty)$. -/
theorem rogersRamanujanR_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    rogersRamanujanR R =
      (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * n + 2))) *
        (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * n + 3))) *
        Ring.inverse
          ((∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * n + 1))) *
            (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * n + 4)))) := by
  have h14 := ramanujanTheta_neg_X_pow_eq_tprod (R := R) (a := 1) (b := 4) (by decide) (by decide)
  rw [pow_one] at h14
  rw [rogersRamanujanR_def, ramanujanTheta_neg_X_pow_eq_tprod (by decide) (by decide), h14]
  norm_num only
  have hu := (isUnit_tprod_one_sub_X_pow_add (R := R) (p := 5) (r := 1) (by decide) (by decide)).mul
    (isUnit_tprod_one_sub_X_pow_add (R := R) (p := 5) (r := 4) (by decide) (by decide))
  rw [ringInverse_mul hu (isUnit_eulerProd R (NeZero.ne 5)),
    mul_comm _ (Ring.inverse (eulerProd R 5)), mul_assoc _ (eulerProd R 5),
    ← mul_assoc (eulerProd R 5), eulerProd_mul_ringInverse R (NeZero.ne 5), one_mul]

/-- Product law $f_1 f_5 = f(-X, -X^4) f(-X^2, -X^3)$. -/
theorem eulerProd_one_mul_eulerProd_five (R : Type*) [CommRing R] :
    eulerProd R 1 * eulerProd R 5 =
      ramanujanTheta (-PowerSeries.X : R⟦X⟧) (-PowerSeries.X ^ 4) *
        ramanujanTheta (-(PowerSeries.X : R⟦X⟧) ^ 2) (-PowerSeries.X ^ 3) := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hsplit := PowerSeries.tprod_eq_prod_range_tprod_mul_add (NeZero.ne 5)
    (dvd_one_sub_X_pow_add (R := R) 1 1 one_pos)
  simp only [one_mul, Finset.prod_range_succ, Finset.prod_range_zero] at hsplit
  have h14 := ramanujanTheta_neg_X_pow_eq_tprod (R := R) (a := 1) (b := 4) (by decide) (by decide)
  rw [pow_one] at h14
  rw [eulerProd_eq_tprod R one_ne_zero, eulerProd_eq_tprod R (NeZero.ne 5), h14,
    ramanujanTheta_neg_X_pow_eq_tprod (by decide) (by decide)]
  norm_num only
  rw [← eulerProd_eq_tprod R (NeZero.ne 5)]
  have h1p : (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (1 * (n + 1)))) =
      ∏' i : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (i + 1)) := tprod_congr fun n ↦ by rw [one_mul]
  have h4 : (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * n + 4 + 1))) = eulerProd R 5 :=
    (eulerProd_eq_tprod R (NeZero.ne 5)).symm
  rw [h1p, hsplit, h4]; ring

private lemma pentagonal_mod_five (m : ℤ) :
    (m % 5 = 0 ∧ pentagonal m % 5 = 0) ∨ (m % 5 = 1 ∧ pentagonal m % 5 = 1) ∨
      (m % 5 = 2 ∧ pentagonal m % 5 = 0) ∨ (m % 5 = 3 ∧ pentagonal m % 5 = 2) ∨
      (m % 5 = 4 ∧ pentagonal m % 5 = 2) := by
  have hmod := two_mul_pentagonal_emod 5 m
  norm_num only at hmod
  have hs0 : 0 ≤ m % 5 := Int.emod_nonneg m (by norm_num)
  have hs5 : m % 5 < 5 := Int.emod_lt_of_pos m (by norm_num)
  rcases (by omega : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4) with
    h | h | h | h | h <;> rw [h] at hmod <;> norm_num at hmod <;> omega

/-- `(5, 0)`-dissection of `eulerProd R 1`: `f_5 * R(X)`. -/
theorem dissect_five_zero_eulerProd_one (R : Type*) [CommRing R] :
    PowerSeries.dissect 5 0 (eulerProd R 1) = eulerProd R 5 * rogersRamanujanR R := by
  have h := dissect_eulerProd_one_eq_of_qpi R (p := 5) (a := 1) (r := 0) (by decide) (by decide)
    (by decide) (e1 := fun k ↦ 5 * k) (e2 := fun k ↦ 5 * k + 2) 1
    (sum_elim_inj (fun _ _ h ↦ by omega) (fun _ _ h ↦ by omega) (fun _ _ h ↦ by omega))
    (fun m hm ↦ by
      rcases pentagonal_mod_five m with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
        first | omega | exact ⟨.inl (m / 5), by dsimp; omega⟩ |
          exact ⟨.inr (m / 5), by dsimp; omega⟩)
    (fun k ↦ by rw [one_mul, show 5 * k = 2 * (2 * k) + k by ring, negOnePow_even_add])
    (fun k ↦ by rw [one_mul, show 5 * k + 2 = 2 * (2 * k + 1) + k by ring, negOnePow_even_add])
    (fun k ↦ pentagonal_qpi_exp 5 1 0 (5 * k) (zero_le_mul_three_sub_two k) (by ring) (by decide))
    (fun k ↦ pentagonal_qpi_exp 5 1 0 (5 * k + 2)
      (zero_le_three_mul_add_one_mul_add_one k) (by ring) (by decide))
  simpa only [one_smul, Nat.mul_one, Nat.reduceSub, Nat.reduceMul, pow_one, mul_assoc,
    rogersRamanujanR_def] using h

/-- `(5, 1)`-dissection of `eulerProd R 1`: `-f_5`. -/
theorem dissect_five_one_eulerProd_one (R : Type*) [CommRing R] :
    PowerSeries.dissect 5 1 (eulerProd R 1) = -eulerProd R 5 :=
  dissect_eulerProd_one_eq_neg_eulerProd R (p := 5) (r := 1) (by decide) (by decide)
    (e := fun t ↦ 1 - 5 * t) (fun a b h ↦ by dsimp at h; omega)
    (fun m hm ↦ by
      rcases pentagonal_mod_five m with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
        first | omega | exact ⟨-(m / 5), by dsimp; omega⟩)
    (fun t ↦ by
      rw [show 1 - 5 * t = 2 * (-3 * t) + (t + 1) by ring, negOnePow_even_add, negOnePow_add_one,
        neg_one_mul])
    (fun t ↦ pentagonal_neg_euler_exp 5 1 (1 - 5 * t) t (by ring))

/-- `(5, 2)`-dissection of `eulerProd R 1`: `-f_5 * R(X)⁻¹`. -/
theorem dissect_five_two_eulerProd_one (R : Type*) [CommRing R] :
    PowerSeries.dissect 5 2 (eulerProd R 1) =
      -(eulerProd R 5 * Ring.inverse (rogersRamanujanR R)) := by
  have h := dissect_eulerProd_one_eq_of_qpi R (p := 5) (a := 2) (r := 2) (by decide) (by decide)
    (by decide) (e1 := fun k ↦ 5 * k - 1) (e2 := fun k ↦ 5 * k + 3) (-1)
    (sum_elim_inj (fun _ _ h ↦ by omega) (fun _ _ h ↦ by omega) (fun _ _ h ↦ by omega))
    (fun m hm ↦ by
      rcases pentagonal_mod_five m with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        first | omega | exact ⟨.inr (m / 5), by dsimp; omega⟩ |
          exact ⟨.inl (m / 5 + 1), by dsimp; omega⟩)
    (fun k ↦ by
      rw [show 5 * k - 1 = 2 * (2 * k - 1) + (k + 1) by ring, negOnePow_even_add,
        negOnePow_add_one])
    (fun k ↦ by
      rw [show 5 * k + 3 = 2 * (2 * k + 1) + (k + 1) by ring, negOnePow_even_add,
        negOnePow_add_one])
    (fun k ↦ pentagonal_qpi_exp 5 2 2 (5 * k - 1)
      (zero_le_mul_three_sub_two k) (by ring) (by decide))
    (fun k ↦ pentagonal_qpi_exp 5 2 2 (5 * k + 3)
      (zero_le_three_mul_add_one_mul_add_one k) (by ring) (by decide))
  norm_num only at h
  rw [h, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul, pow_one,
    ramanujanTheta_comm (-(PowerSeries.X : R⟦X⟧) ^ 4) (-PowerSeries.X), rogersRamanujanR_def,
    ringInverse_mul (isUnit_ramanujanTheta _ _)
      (isUnit_ringInverse.mpr (isUnit_ramanujanTheta _ _)),
    ringInverse_ringInverse (isUnit_ramanujanTheta _ _)]
  ring

/-- `(5, 3)`-dissection of `eulerProd R 1` vanishes. -/
theorem dissect_five_three_eulerProd_one (R : Type*) [CommRing R] :
    PowerSeries.dissect 5 3 (eulerProd R 1) = 0 :=
  dissect_eulerProd_one_eq_zero_of_mod_ne R (by decide) fun m ↦ by
    rcases pentagonal_mod_five m with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega

/-- `(5, 4)`-dissection of `eulerProd R 1` vanishes. -/
theorem dissect_five_four_eulerProd_one (R : Type*) [CommRing R] :
    PowerSeries.dissect 5 4 (eulerProd R 1) = 0 :=
  dissect_eulerProd_one_eq_zero_of_mod_ne R (by decide) fun m ↦ by
    rcases pentagonal_mod_five m with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega

/-- Ramanujan's $5$-dissection of $f_1$: $f_1 = f_{25}(R(X^5) - X - X^2 R(X^5)^{-1})$. -/
theorem eulerProd_one_eq_five_dissection (R : Type*) [CommRing R] :
    eulerProd R 1 = eulerProd R 25 *
      (PowerSeries.expand 5 (NeZero.ne 5) (rogersRamanujanR R) - PowerSeries.X -
        PowerSeries.X ^ 2 *
          Ring.inverse (PowerSeries.expand 5 (NeZero.ne 5) (rogersRamanujanR R))) := by
  have hsum := PowerSeries.eq_sum_expand_dissect (NeZero.ne 5) (eulerProd R 1)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum
  rw [dissect_five_zero_eulerProd_one, dissect_five_one_eulerProd_one,
    dissect_five_two_eulerProd_one, dissect_five_three_eulerProd_one,
    dissect_five_four_eulerProd_one] at hsum
  simp only [map_zero, mul_zero, add_zero, map_neg, map_mul, expand_eulerProd,
    expand_ringInverse_of_isUnit (NeZero.ne 5) (isUnit_rogersRamanujanR R)] at hsum
  norm_num only at hsum; rw [hsum]; ring

/-- Multiplicative form of the $5$-dissection of $f_1$:
$f_1 R(X^5) = f_{25}(R(X^5)^2 - X R(X^5) - X^2)$. -/
theorem eulerProd_one_eq_five_dissection_mul (R : Type*) [CommRing R] :
    eulerProd R 1 * PowerSeries.expand 5 (NeZero.ne 5) (rogersRamanujanR R) =
      eulerProd R 25 * (PowerSeries.expand 5 (NeZero.ne 5) (rogersRamanujanR R) ^ 2 -
        PowerSeries.X * PowerSeries.expand 5 (NeZero.ne 5) (rogersRamanujanR R) -
        PowerSeries.X ^ 2) := by
  have hu : IsUnit (PowerSeries.expand 5 (NeZero.ne 5) (rogersRamanujanR R)) :=
    (PowerSeries.expand 5 (NeZero.ne 5)).toRingHom.isUnit_map (isUnit_rogersRamanujanR R)
  rw [eulerProd_one_eq_five_dissection, mul_assoc, sub_mul, sub_mul,
    mul_assoc (PowerSeries.X ^ 2), Ring.inverse_mul_cancel _ hu]; ring

end FiveDissection

/-! ### 4. Ramanujan's $A, B, C$ Series and the $7$-Dissection of $f_1$ -/

section SevenDissection

/-- Ramanujan's auxiliary theta series $A(X) = f(-X^3, -X^4)$. -/
noncomputable def ramanujanA (R : Type*) [CommRing R] : R⟦X⟧ :=
  ramanujanTheta (-(PowerSeries.X : R⟦X⟧) ^ 3) (-PowerSeries.X ^ 4)

/-- Definitional unfolding of `ramanujanA`. -/
theorem ramanujanA_def (R : Type*) [CommRing R] :
    ramanujanA R = ramanujanTheta (-(PowerSeries.X : R⟦X⟧) ^ 3) (-PowerSeries.X ^ 4) := by
  unfold ramanujanA; rfl

/-- Constant coefficient of `ramanujanA R` is `1`. -/
@[simp] theorem constantCoeff_ramanujanA (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (ramanujanA R) = 1 := constantCoeff_ramanujanTheta _ _

/-- `ramanujanA R` is a unit in `R⟦X⟧`. -/
theorem isUnit_ramanujanA (R : Type*) [CommRing R] : IsUnit (ramanujanA R) :=
  isUnit_ramanujanTheta _ _

/-- Ring homomorphisms commute with `ramanujanA`. -/
@[simp] theorem map_ramanujanA {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (ramanujanA R) = ramanujanA S := by
  rw [ramanujanA_def, ramanujanA_def, map_ramanujanTheta]; simp [PowerSeries.map_X]

/-- Ramanujan's auxiliary theta series $B(X) = f(-X^2, -X^5)$. -/
noncomputable def ramanujanB (R : Type*) [CommRing R] : R⟦X⟧ :=
  ramanujanTheta (-(PowerSeries.X : R⟦X⟧) ^ 2) (-PowerSeries.X ^ 5)

/-- Definitional unfolding of `ramanujanB`. -/
theorem ramanujanB_def (R : Type*) [CommRing R] :
    ramanujanB R = ramanujanTheta (-(PowerSeries.X : R⟦X⟧) ^ 2) (-PowerSeries.X ^ 5) := by
  unfold ramanujanB; rfl

/-- Constant coefficient of `ramanujanB R` is `1`. -/
@[simp] theorem constantCoeff_ramanujanB (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (ramanujanB R) = 1 := constantCoeff_ramanujanTheta _ _

/-- `ramanujanB R` is a unit in `R⟦X⟧`. -/
theorem isUnit_ramanujanB (R : Type*) [CommRing R] : IsUnit (ramanujanB R) :=
  isUnit_ramanujanTheta _ _

/-- Ring homomorphisms commute with `ramanujanB`. -/
@[simp] theorem map_ramanujanB {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (ramanujanB R) = ramanujanB S := by
  rw [ramanujanB_def, ramanujanB_def, map_ramanujanTheta]; simp [PowerSeries.map_X]

/-- Ramanujan's auxiliary theta series $C(X) = f(-X, -X^6)$. -/
noncomputable def ramanujanC (R : Type*) [CommRing R] : R⟦X⟧ :=
  ramanujanTheta (-PowerSeries.X : R⟦X⟧) (-PowerSeries.X ^ 6)

/-- Definitional unfolding of `ramanujanC`. -/
theorem ramanujanC_def (R : Type*) [CommRing R] :
    ramanujanC R = ramanujanTheta (-PowerSeries.X : R⟦X⟧) (-PowerSeries.X ^ 6) := by
  unfold ramanujanC; rfl

/-- Constant coefficient of `ramanujanC R` is `1`. -/
@[simp] theorem constantCoeff_ramanujanC (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (ramanujanC R) = 1 := constantCoeff_ramanujanTheta _ _

/-- `ramanujanC R` is a unit in `R⟦X⟧`. -/
theorem isUnit_ramanujanC (R : Type*) [CommRing R] : IsUnit (ramanujanC R) :=
  isUnit_ramanujanTheta _ _

/-- Ring homomorphisms commute with `ramanujanC`. -/
@[simp] theorem map_ramanujanC {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (ramanujanC R) = ramanujanC S := by
  rw [ramanujanC_def, ramanujanC_def, map_ramanujanTheta]; simp [PowerSeries.map_X]

private lemma pentagonal_mod_seven (m : ℤ) :
    (m % 7 = 0 ∧ pentagonal m % 7 = 0) ∨ (m % 7 = 1 ∧ pentagonal m % 7 = 1) ∨
      (m % 7 = 2 ∧ pentagonal m % 7 = 5) ∨ (m % 7 = 3 ∧ pentagonal m % 7 = 5) ∨
      (m % 7 = 4 ∧ pentagonal m % 7 = 1) ∨ (m % 7 = 5 ∧ pentagonal m % 7 = 0) ∨
      (m % 7 = 6 ∧ pentagonal m % 7 = 2) := by
  have hmod := two_mul_pentagonal_emod 7 m
  norm_num only at hmod
  have hs0 : 0 ≤ m % 7 := Int.emod_nonneg m (by norm_num)
  have hs7 : m % 7 < 7 := Int.emod_lt_of_pos m (by norm_num)
  rcases (by omega : m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨
      m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6) with h | h | h | h | h | h | h <;>
    rw [h] at hmod <;> norm_num at hmod <;> omega

/-- `(7, 0)`-dissection of `eulerProd R 1`: `f_7 * (B(X) * C(X)⁻¹)`. -/
theorem dissect_seven_zero_eulerProd_one (R : Type*) [CommRing R] :
    PowerSeries.dissect 7 0 (eulerProd R 1) =
      eulerProd R 7 * (ramanujanB R * Ring.inverse (ramanujanC R)) := by
  have h := dissect_eulerProd_one_eq_of_qpi R (p := 7) (a := 1) (r := 0) (by decide) (by decide)
    (by decide) (e1 := fun k ↦ -7 * k) (e2 := fun k ↦ -7 * k - 2) 1
    (sum_elim_inj (fun _ _ h ↦ by omega) (fun _ _ h ↦ by omega) (fun _ _ h ↦ by omega))
    (fun m hm ↦ by
      rcases pentagonal_mod_seven m with
        ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;>
        first | omega | exact ⟨.inl (-(m / 7)), by dsimp; omega⟩ |
          exact ⟨.inr (-(m / 7) - 1), by dsimp; omega⟩)
    (fun k ↦ by rw [one_mul, show -7 * k = 2 * (-4 * k) + k by ring, negOnePow_even_add])
    (fun k ↦ by rw [one_mul, show -7 * k - 2 = 2 * (-4 * k - 1) + k by ring, negOnePow_even_add])
    (fun k ↦ pentagonal_qpi_exp 7 1 0 (-7 * k) (zero_le_mul_three_sub_two k) (by ring) (by decide))
    (fun k ↦ pentagonal_qpi_exp 7 1 0 (-7 * k - 2)
      (zero_le_three_mul_add_one_mul_add_one k) (by ring) (by decide))
  simpa only [one_smul, Nat.mul_one, Nat.reduceSub, Nat.reduceMul, pow_one, mul_assoc,
    ramanujanB_def, ramanujanC_def] using h

/-- `(7, 1)`-dissection of `eulerProd R 1`: `-(f_7 * (A(X) * B(X)⁻¹))`. -/
theorem dissect_seven_one_eulerProd_one (R : Type*) [CommRing R] :
    PowerSeries.dissect 7 1 (eulerProd R 1) =
      -(eulerProd R 7 * (ramanujanA R * Ring.inverse (ramanujanB R))) := by
  have h := dissect_eulerProd_one_eq_of_qpi R (p := 7) (a := 2) (r := 1) (by decide) (by decide)
    (by decide) (e1 := fun k ↦ -7 * k + 1) (e2 := fun k ↦ -7 * k - 3) (-1)
    (sum_elim_inj (fun _ _ h ↦ by omega) (fun _ _ h ↦ by omega) (fun _ _ h ↦ by omega))
    (fun m hm ↦ by
      rcases pentagonal_mod_seven m with
        ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
        first | omega | exact ⟨.inl (-(m / 7)), by dsimp; omega⟩ |
          exact ⟨.inr (-(m / 7) - 1), by dsimp; omega⟩)
    (fun k ↦ by
      rw [show -7 * k + 1 = 2 * (-4 * k) + (k + 1) by ring, negOnePow_even_add, negOnePow_add_one])
    (fun k ↦ by
      rw [show -7 * k - 3 = 2 * (-4 * k - 2) + (k + 1) by ring, negOnePow_even_add,
        negOnePow_add_one])
    (fun k ↦ pentagonal_qpi_exp 7 2 1 (-7 * k + 1)
      (zero_le_mul_three_sub_two k) (by ring) (by decide))
    (fun k ↦ pentagonal_qpi_exp 7 2 1 (-7 * k - 3)
      (zero_le_three_mul_add_one_mul_add_one k) (by ring) (by decide))
  norm_num only at h
  rw [h, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul,
    ramanujanTheta_comm (-(PowerSeries.X : R⟦X⟧) ^ 4) (-PowerSeries.X ^ 3),
    ramanujanA_def, ramanujanB_def, mul_assoc]

/-- `(7, 2)`-dissection of `eulerProd R 1`: `-f_7`. -/
theorem dissect_seven_two_eulerProd_one (R : Type*) [CommRing R] :
    PowerSeries.dissect 7 2 (eulerProd R 1) = -eulerProd R 7 :=
  dissect_eulerProd_one_eq_neg_eulerProd R (p := 7) (r := 2) (by decide) (by decide)
    (e := fun t ↦ 7 * t - 1) (fun a b h ↦ by dsimp at h; omega)
    (fun m hm ↦ by
      rcases pentagonal_mod_seven m with
        ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;>
        first | omega | exact ⟨m / 7 + 1, by dsimp; omega⟩)
    (fun t ↦ by
      rw [show 7 * t - 1 = 2 * (3 * t - 1) + (t + 1) by ring, negOnePow_even_add, negOnePow_add_one,
        neg_one_mul])
    (fun t ↦ pentagonal_neg_euler_exp 7 2 (7 * t - 1) t (by ring))

/-- `(7, 3)`-dissection of `eulerProd R 1` vanishes. -/
theorem dissect_seven_three_eulerProd_one (R : Type*) [CommRing R] :
    PowerSeries.dissect 7 3 (eulerProd R 1) = 0 :=
  dissect_eulerProd_one_eq_zero_of_mod_ne R (by decide) fun m ↦ by
    rcases pentagonal_mod_seven m with
      ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega

/-- `(7, 4)`-dissection of `eulerProd R 1` vanishes. -/
theorem dissect_seven_four_eulerProd_one (R : Type*) [CommRing R] :
    PowerSeries.dissect 7 4 (eulerProd R 1) = 0 :=
  dissect_eulerProd_one_eq_zero_of_mod_ne R (by decide) fun m ↦ by
    rcases pentagonal_mod_seven m with
      ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega

/-- `(7, 5)`-dissection of `eulerProd R 1`: `f_7 * (C(X) * A(X)⁻¹)`. -/
theorem dissect_seven_five_eulerProd_one (R : Type*) [CommRing R] :
    PowerSeries.dissect 7 5 (eulerProd R 1) =
      eulerProd R 7 * (ramanujanC R * Ring.inverse (ramanujanA R)) := by
  have h := dissect_eulerProd_one_eq_of_qpi R (p := 7) (a := 3) (r := 5) (by decide) (by decide)
    (by decide) (e1 := fun k ↦ -7 * k + 2) (e2 := fun k ↦ -7 * k - 4) 1
    (sum_elim_inj (fun _ _ h ↦ by omega) (fun _ _ h ↦ by omega) (fun _ _ h ↦ by omega))
    (fun m hm ↦ by
      rcases pentagonal_mod_seven m with
        ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
        first | omega | exact ⟨.inl (-(m / 7)), by dsimp; omega⟩ |
          exact ⟨.inr (-(m / 7) - 1), by dsimp; omega⟩)
    (fun k ↦ by rw [one_mul, show -7 * k + 2 = 2 * (-4 * k + 1) + k by ring, negOnePow_even_add])
    (fun k ↦ by rw [one_mul, show -7 * k - 4 = 2 * (-4 * k - 2) + k by ring, negOnePow_even_add])
    (fun k ↦ pentagonal_qpi_exp 7 3 5 (-7 * k + 2)
      (zero_le_mul_three_sub_two k) (by ring) (by decide))
    (fun k ↦ pentagonal_qpi_exp 7 3 5 (-7 * k - 4)
      (zero_le_three_mul_add_one_mul_add_one k) (by ring) (by decide))
  norm_num only at h
  rw [h, one_smul, pow_one, ramanujanTheta_comm (-(PowerSeries.X : R⟦X⟧) ^ 6) (-PowerSeries.X),
    ramanujanC_def, ramanujanA_def, mul_assoc]

/-- `(7, 6)`-dissection of `eulerProd R 1` vanishes. -/
theorem dissect_seven_six_eulerProd_one (R : Type*) [CommRing R] :
    PowerSeries.dissect 7 6 (eulerProd R 1) = 0 :=
  dissect_eulerProd_one_eq_zero_of_mod_ne R (by decide) fun m ↦ by
    rcases pentagonal_mod_seven m with
      ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega

/-- Ramanujan's $7$-dissection of $f_1$:
$f_1 = f_{49}(B(X^7)/C(X^7) - X A(X^7)/B(X^7) - X^2 + X^5 C(X^7)/A(X^7))$. -/
theorem eulerProd_one_eq_seven_dissection (R : Type*) [CommRing R] :
    eulerProd R 1 = eulerProd R 49 *
      (PowerSeries.expand 7 (NeZero.ne 7) (ramanujanB R) *
          Ring.inverse (PowerSeries.expand 7 (NeZero.ne 7) (ramanujanC R)) -
        PowerSeries.X * (PowerSeries.expand 7 (NeZero.ne 7) (ramanujanA R) *
          Ring.inverse (PowerSeries.expand 7 (NeZero.ne 7) (ramanujanB R))) -
        PowerSeries.X ^ 2 +
        PowerSeries.X ^ 5 * (PowerSeries.expand 7 (NeZero.ne 7) (ramanujanC R) *
          Ring.inverse (PowerSeries.expand 7 (NeZero.ne 7) (ramanujanA R)))) := by
  have hsum := PowerSeries.eq_sum_expand_dissect (NeZero.ne 7) (eulerProd R 1)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum
  rw [dissect_seven_zero_eulerProd_one, dissect_seven_one_eulerProd_one,
    dissect_seven_two_eulerProd_one, dissect_seven_three_eulerProd_one,
    dissect_seven_four_eulerProd_one, dissect_seven_five_eulerProd_one,
    dissect_seven_six_eulerProd_one] at hsum
  simp only [map_zero, mul_zero, add_zero, map_neg, map_mul, expand_eulerProd,
    expand_ringInverse_of_isUnit (NeZero.ne 7) (isUnit_ramanujanA R),
    expand_ringInverse_of_isUnit (NeZero.ne 7) (isUnit_ramanujanB R),
    expand_ringInverse_of_isUnit (NeZero.ne 7) (isUnit_ramanujanC R)] at hsum
  norm_num only at hsum; rw [hsum]; ring

end SevenDissection

/-! ### 5. $5$-Dissection of $f_4^3$ -/

section FourCubeDissection

private lemma eulerProd_four_cube_decomp (R : Type*) [CommRing R] :
    eulerProd R 4 ^ 3 =
      PowerSeries.expand 5 (NeZero.ne 5) (eulerProd R 20 ^ 3 *
          (PowerSeries.expand 4 (NeZero.ne 4) (rogersRamanujanR R) ^ 3 -
            3 * PowerSeries.X ^ 4 *
              Ring.inverse (PowerSeries.expand 4 (NeZero.ne 4) (rogersRamanujanR R)) ^ 2)) +
        PowerSeries.X ^ 2 * PowerSeries.expand 5 (NeZero.ne 5)
          (5 * PowerSeries.X ^ 2 * eulerProd R 20 ^ 3) +
        PowerSeries.X ^ 4 * PowerSeries.expand 5 (NeZero.ne 5) (eulerProd R 20 ^ 3 *
          (-3 * PowerSeries.expand 4 (NeZero.ne 4) (rogersRamanujanR R) ^ 2 -
            PowerSeries.X ^ 4 *
              Ring.inverse (PowerSeries.expand 4 (NeZero.ne 4) (rogersRamanujanR R)) ^ 3)) := by
  have h5 := NeZero.ne 5; have h4 := NeZero.ne 4
  set r := PowerSeries.expand 4 h4 (rogersRamanujanR R); set ri := Ring.inverse r
  have hr_unit : IsUnit r :=
    (PowerSeries.expand 4 h4).toRingHom.isUnit_map (isUnit_rogersRamanujanR R)
  have h5_unit : IsUnit (PowerSeries.expand 5 h5 (rogersRamanujanR R)) :=
    (PowerSeries.expand 5 h5).toRingHom.isUnit_map (isUnit_rogersRamanujanR R)
  have hri : r * ri = 1 := Ring.mul_inverse_cancel r hr_unit
  have h20 : PowerSeries.expand 4 h4 (PowerSeries.expand 5 h5 (rogersRamanujanR R)) =
      PowerSeries.expand 5 h5 r :=
    (PowerSeries.expand_mul (R := R) 4 h4 5 h5 (rogersRamanujanR R)).symm.trans
      (PowerSeries.expand_mul (R := R) 5 h5 4 h4 (rogersRamanujanR R))
  have h4_eq := congrArg (PowerSeries.expand 4 h4) (eulerProd_one_eq_five_dissection R)
  rw [expand_eulerProd, Nat.mul_one, map_mul, expand_eulerProd, show 4 * 25 = 5 * 20 by rfl,
    ← expand_eulerProd R h5 20, map_sub, map_sub, map_mul, map_pow, PowerSeries.expand_X,
    ← pow_mul, show 4 * 2 = 8 by rfl, expand_ringInverse_of_isUnit h4 h5_unit, h20,
    ← expand_ringInverse_of_isUnit h5 hr_unit] at h4_eq
  set r5 := PowerSeries.expand 5 h5 r; set ri5 := PowerSeries.expand 5 h5 ri
  have h5_inv : r5 * ri5 = 1 := by rw [← map_mul, hri, map_one]
  have hcube : (r5 - (PowerSeries.X : R⟦X⟧) ^ 4 - (PowerSeries.X : R⟦X⟧) ^ 8 * ri5) ^ 3 =
      (r5 ^ 3 - 3 * PowerSeries.X ^ 20 * ri5 ^ 2) + 5 * PowerSeries.X ^ 12 +
        (-3 * PowerSeries.X ^ 4 * r5 ^ 2 - PowerSeries.X ^ 24 * ri5 ^ 3) := by
    rw [← sub_eq_zero, show (r5 - (PowerSeries.X : R⟦X⟧) ^ 4 - (PowerSeries.X : R⟦X⟧) ^ 8 * ri5) ^
          3 - ((r5 ^ 3 - 3 * PowerSeries.X ^ 20 * ri5 ^ 2) + 5 * PowerSeries.X ^ 12 +
          (-3 * PowerSeries.X ^ 4 * r5 ^ 2 - PowerSeries.X ^ 24 * ri5 ^ 3)) =
        (1 - r5 * ri5) *
          (3 * PowerSeries.X ^ 8 * r5 - 6 * PowerSeries.X ^ 12 - 3 * PowerSeries.X ^ 16 * ri5) by
      ring, h5_inv, sub_self, zero_mul]
  rw [h4_eq, mul_pow, hcube]
  simp only [map_mul, map_sub, map_pow, map_neg, map_ofNat, PowerSeries.expand_X, ← pow_mul]
  ring

private lemma dissect_five_decomp_eq {R : Type*} [CommRing R] {f0 f2 f4 : R⟦X⟧} {r : ℕ}
    (hr : r < 5) :
    PowerSeries.dissect 5 r (PowerSeries.expand 5 (NeZero.ne 5) f0 +
        PowerSeries.X ^ 2 * PowerSeries.expand 5 (NeZero.ne 5) f2 +
        PowerSeries.X ^ 4 * PowerSeries.expand 5 (NeZero.ne 5) f4) =
      (if 0 = r then f0 else 0) + (if 2 = r then f2 else 0) + (if 4 = r then f4 else 0) := by
  rw [PowerSeries.dissect_add, PowerSeries.dissect_add,
    show PowerSeries.expand 5 (NeZero.ne 5) f0 =
      (PowerSeries.X : R⟦X⟧) ^ 0 * PowerSeries.expand 5 (NeZero.ne 5) f0 by simp,
    dissect_X_pow_mul_expand (NeZero.ne 5) (by decide) hr,
    dissect_X_pow_mul_expand (NeZero.ne 5) (by decide) hr,
    dissect_X_pow_mul_expand (NeZero.ne 5) (by decide) hr]

/-- `(5, 0)`-dissection of `f_4^3`. -/
theorem dissect_five_zero_eulerProd_four_cube (R : Type*) [CommRing R] :
    PowerSeries.dissect 5 0 (eulerProd R 4 ^ 3) =
      eulerProd R 20 ^ 3 * (PowerSeries.expand 4 (NeZero.ne 4) (rogersRamanujanR R) ^ 3 -
        3 * PowerSeries.X ^ 4 *
          Ring.inverse (PowerSeries.expand 4 (NeZero.ne 4) (rogersRamanujanR R)) ^ 2) := by
  rw [eulerProd_four_cube_decomp, dissect_five_decomp_eq (by decide)]; simp

/-- `(5, 1)`-dissection of `f_4^3` vanishes. -/
theorem dissect_five_one_eulerProd_four_cube (R : Type*) [CommRing R] :
    PowerSeries.dissect 5 1 (eulerProd R 4 ^ 3) = 0 := by
  rw [eulerProd_four_cube_decomp, dissect_five_decomp_eq (by decide)]; simp

/-- `(5, 2)`-dissection of `f_4^3`: `5 * X^2 * f_{20}^3`. -/
theorem dissect_five_two_eulerProd_four_cube (R : Type*) [CommRing R] :
    PowerSeries.dissect 5 2 (eulerProd R 4 ^ 3) = 5 * PowerSeries.X ^ 2 * eulerProd R 20 ^ 3 := by
  rw [eulerProd_four_cube_decomp, dissect_five_decomp_eq (by decide)]; simp

/-- `(5, 3)`-dissection of `f_4^3` vanishes. -/
theorem dissect_five_three_eulerProd_four_cube (R : Type*) [CommRing R] :
    PowerSeries.dissect 5 3 (eulerProd R 4 ^ 3) = 0 := by
  rw [eulerProd_four_cube_decomp, dissect_five_decomp_eq (by decide)]; simp

/-- `(5, 4)`-dissection of `f_4^3`. -/
theorem dissect_five_four_eulerProd_four_cube (R : Type*) [CommRing R] :
    PowerSeries.dissect 5 4 (eulerProd R 4 ^ 3) =
      eulerProd R 20 ^ 3 * (-3 * PowerSeries.expand 4 (NeZero.ne 4) (rogersRamanujanR R) ^ 2 -
        PowerSeries.X ^ 4 *
          Ring.inverse (PowerSeries.expand 4 (NeZero.ne 4) (rogersRamanujanR R)) ^ 3) := by
  rw [eulerProd_four_cube_decomp, dissect_five_decomp_eq (by decide)]; simp

end FourCubeDissection

end Papers.arxiv_2104_05303
