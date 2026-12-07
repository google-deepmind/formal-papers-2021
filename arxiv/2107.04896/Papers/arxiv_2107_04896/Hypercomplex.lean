module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xingde Dai and Wei Huang, "Euclidean Algebras", arXiv:2107.04896v2 (v1, 2021-07-10),
https://arxiv.org/abs/2107.04896. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2107_04896.Algebra

import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Hypercomplex Numbers, Davenport's Algebra, and the 4D System `ℝ_4`

This module formalizes Sections 7 (`\label{ss:hn}`) and 8 (`\label{ss:4d}`, items 1–4) of
Xingde Dai and Wei Huang, *Euclidean Algebras* (`arXiv:2107.04896v2`, 2021-07-10), together with
the group-algebra quotient relation from Section 1 (`\label{intro}`), Davenport's 4-dimensional
commutative hypercomplex algebra `A`, the complete solution set of `v ^ 2 = ±1` in
`EuclideanAlgebra 4` refuting `\label{thm:n=4}`, and the complete odd/even resolution of the
Section 7 conjecture.

## Main declarations

- **Group-algebra quotient relation**: `EuclideanAlgebra.shiftGroupGen`,
  `EuclideanAlgebra.shiftGroupHom`, `EuclideanAlgebra.groupAlgebraToEuclidean`,
  `EuclideanAlgebra.groupAlgebraToEuclidean_surjective`,
  `EuclideanAlgebra.ker_groupAlgebraToEuclidean`,
  `EuclideanAlgebra.groupAlgebraQuotAlgEquiv`,
  `EuclideanAlgebra.finrank_monoidAlgebra_shiftGroup`,
  `EuclideanAlgebra.finrank_monoidAlgebra_shiftGroup_ne`.
- **Davenport's algebra `A`**: `EuclideanAlgebra.DavenportAlgebra`,
  `EuclideanAlgebra.davOne`, `EuclideanAlgebra.davI`, `EuclideanAlgebra.davJ`,
  `EuclideanAlgebra.davK`, `EuclideanAlgebra.davenportAlgEquivComplexProd`,
  `EuclideanAlgebra.davenport_mul_table`, `EuclideanAlgebra.davenportBasis`.
- **Four-dimensional algebra `ℝ_4` (Section 8 items 1–4)**: `EuclideanAlgebra.dist_four_eq`,
  `EuclideanAlgebra.mul_four_basis_table`, `EuclideanAlgebra.varsigFourMatrix`,
  `EuclideanAlgebra.varsigMatrix_four_eq`, `EuclideanAlgebra.mul_four_eq_vecMul`,
  `EuclideanAlgebra.coord_mul_four`, `EuclideanAlgebra.det_varsigFourMatrix`,
  `EuclideanAlgebra.detNorm_four_mul`.
- **Refutation of `\label{thm:n=4}`**: `EuclideanAlgebra.sq_eq_one_or_neg_one_four_iff`,
  `EuclideanAlgebra.nodup_sq_eq_one_or_neg_one_four`,
  `EuclideanAlgebra.davenportBasisInR4`, `EuclideanAlgebra.davenportBasisInR4_sq`,
  `EuclideanAlgebra.euclideanFourAlgEquivDavenport`, `EuclideanAlgebra.not_thm_n_eq_four`.
- **Odd/even classification of the Section 7 conjecture**:
  `EuclideanAlgebra.not_exists_basis_sq_eq_pm_one_of_odd`,
  `EuclideanAlgebra.evenAlgEquivComplexPi`,
  `EuclideanAlgebra.exists_basis_sq_eq_pm_one_of_even`.

## Source correspondence

All references are to `main.tex` (`arXiv:2107.04896v2`):
- Section 1 & Section 7 (`\label{ss:hn}`, group algebra vs. `ℝ_n`): `groupAlgebraToEuclidean`,
  `groupAlgebraQuotAlgEquiv`, `finrank_monoidAlgebra_shiftGroup`,
  `finrank_monoidAlgebra_shiftGroup_ne`.
- Section 7 (Davenport's algebra `A`): `DavenportAlgebra`, `davOne`, `davI`, `davJ`, `davK`,
  `davenportAlgEquivComplexProd`, `davenportBasis`.
- Section 7 (`\label{thm:n=4}` and Section 7 conjecture): `sq_eq_one_or_neg_one_four_iff`,
  `davenportBasisInR4`, `euclideanFourAlgEquivDavenport`, `not_thm_n_eq_four`,
  `not_exists_basis_sq_eq_pm_one_of_odd`, `exists_basis_sq_eq_pm_one_of_even`.
- Section 8 (`\label{ss:4d}` items 1–4): `dist_four_eq`, `mul_four_basis_table`,
  `varsigFourMatrix`, `mul_four_eq_vecMul`, `detNorm_four_mul`. (Items 5–6 on zero divisors and
  the 4D Haar measure depend on Section 4–5 and reside with `ZeroDivisors` / `HaarMeasure`.)

-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2107_04896

namespace EuclideanAlgebra

/-! ### Group-algebra quotient relation (`ℝ[G_n] ↠ ℝ_n`) -/

section GroupAlgebra

/-- The canonical generator `shiftUnit n` as an element of `shiftGroup n`. -/
def shiftGroupGen (n : ℕ) : shiftGroup n :=
  ⟨shiftUnit n, mem_shiftGroup_iff.mpr ⟨1, zpow_one _⟩⟩

@[simp]
theorem coe_shiftGroupGen (n : ℕ) :
    ((shiftGroupGen n : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) =
      shiftMatrix n := by simp [shiftGroupGen]

/-- Coercion of `shiftGroupGen n ^ k` to `Matrix (Fin n) (Fin n) ℝ` equals `shiftMatrix n ^ k`. -/
theorem coe_shiftGroupGen_pow (n k : ℕ) :
    (((shiftGroupGen n ^ k : shiftGroup n) : (Matrix (Fin n) (Fin n) ℝ)ˣ) :
        Matrix (Fin n) (Fin n) ℝ) = shiftMatrix n ^ k := by simp

private lemma shiftGroup_exists_nat_pow (n : ℕ) (g : shiftGroup n) :
    ∃ m : ℕ, g = shiftGroupGen n ^ m := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨0, Subtype.ext (Units.ext (Subsingleton.elim _ _))⟩
  · have hord : shiftUnit n ^ (2 * n) = 1 :=
      Units.ext (by simpa using shiftMatrix_pow_two_mul_n n)
    obtain ⟨k, hk⟩ := mem_shiftGroup_iff.mp g.2
    let r : ℤ := k % (2 * n : ℤ)
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg k (by positivity)
    refine ⟨r.toNat, Subtype.ext ?_⟩
    have hpowz : shiftUnit n ^ (2 * n : ℤ) = 1 := by
      rw [show (2 * n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, hord]
    calc
      (g : (Matrix (Fin n) (Fin n) ℝ)ˣ) = shiftUnit n ^ k := hk.symm
      _ = shiftUnit n ^ ((2 * n : ℤ) * (k / (2 * n : ℤ)) + r) := by rw [Int.mul_ediv_add_emod]
      _ = (shiftUnit n ^ (2 * n : ℤ)) ^ (k / (2 * n : ℤ)) * shiftUnit n ^ r := by
          rw [zpow_add, zpow_mul]
      _ = shiftUnit n ^ r.toNat := by
          rw [hpowz, one_zpow, one_mul, ← zpow_natCast, Int.toNat_of_nonneg hr_nonneg]
      _ = ((shiftGroupGen n ^ r.toNat : shiftGroup n) : (Matrix (Fin n) (Fin n) ℝ)ˣ) := by
          simp [shiftGroupGen]

/-- `shiftGroupGen n ^ k` equals `⟨shiftUnit n ^ k, _⟩` in `shiftGroup n`. -/
theorem shiftGroupGen_pow_eq (n k : ℕ) :
    shiftGroupGen n ^ k =
      ⟨shiftUnit n ^ k, mem_shiftGroup_iff.mpr ⟨k, zpow_natCast _ _⟩⟩ := by
  ext; simp [shiftGroupGen]

/-- Every matrix in `shiftGroup n` lies in the matrix subalgebra `shiftSubalgebra n`. -/
theorem shiftGroup_mem_shiftSubalgebra (n : ℕ) (g : shiftGroup n) :
    ((g : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) ∈ shiftSubalgebra n := by
  obtain ⟨m, rfl⟩ := shiftGroup_exists_nat_pow n g
  rw [coe_shiftGroupGen_pow]; exact shiftMatrix_pow_mem_shiftSubalgebra n m

/-- The canonical monoid homomorphism `shiftGroup n →* EuclideanAlgebra n`. -/
noncomputable def shiftGroupHom (n : ℕ) : shiftGroup n →* EuclideanAlgebra n where
  toFun g := (varsigAlgEquiv n).symm
    ⟨((g : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ),
      shiftGroup_mem_shiftSubalgebra n g⟩
  map_one' := by apply (varsigAlgEquiv n).injective; apply Subtype.ext; simp
  map_mul' _ _ := by apply (varsigAlgEquiv n).injective; apply Subtype.ext; simp

/-- `varsigAlgEquiv n (shiftGroupHom n g)` coerces to the underlying matrix of `g`. -/
theorem coe_varsigAlgEquiv_shiftGroupHom (n : ℕ) (g : shiftGroup n) :
    ((varsigAlgEquiv n (shiftGroupHom n g) : shiftSubalgebra n) : Matrix (Fin n) (Fin n) ℝ) =
      ((g : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) := by
  change (((varsigAlgEquiv n ((varsigAlgEquiv n).symm _)) : shiftSubalgebra n) :
    Matrix (Fin n) (Fin n) ℝ) = _; simp

/-- `shiftGroupHom n` maps `shiftGroupGen n ^ (m : ℕ)` (`m : Fin n`) to `basisVec n m`. -/
theorem shiftGroupHom_shiftGroupGen_pow_fin (n : ℕ) (m : Fin n) :
    shiftGroupHom n (shiftGroupGen n ^ (m : ℕ)) = basisVec n m := by
  apply (varsigAlgEquiv n).injective; apply Subtype.ext
  rw [coe_varsigAlgEquiv_shiftGroupHom, coe_shiftGroupGen_pow, coe_varsigAlgEquiv_basisVec]

/-- For `2 ≤ n`, `shiftGroupHom n` maps `shiftGroupGen n ^ k` to `genW n hn ^ k`. -/
theorem shiftGroupHom_shiftGroupGen_pow {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    shiftGroupHom n (shiftGroupGen n ^ k) = genW n hn ^ k := by
  apply (varsigAlgEquiv n).injective; apply Subtype.ext
  rw [map_pow (varsigAlgEquiv n), Subalgebra.coe_pow, coe_varsigAlgEquiv_shiftGroupHom,
    coe_shiftGroupGen_pow, coe_varsigAlgEquiv_genW]

/-- The canonical surjective `ℝ`-algebra homomorphism from `MonoidAlgebra ℝ (shiftGroup n)` onto
`EuclideanAlgebra n`. -/
noncomputable def groupAlgebraToEuclidean (n : ℕ) :
    MonoidAlgebra ℝ (shiftGroup n) →ₐ[ℝ] EuclideanAlgebra n :=
  MonoidAlgebra.lift ℝ (EuclideanAlgebra n) (shiftGroup n) (shiftGroupHom n)

/-- Defining formula for `groupAlgebraToEuclidean n`. -/
theorem groupAlgebraToEuclidean_def (n : ℕ) :
    groupAlgebraToEuclidean n =
      MonoidAlgebra.lift ℝ (EuclideanAlgebra n) (shiftGroup n) (shiftGroupHom n) := rfl

@[simp]
theorem groupAlgebraToEuclidean_single (n : ℕ) (g : shiftGroup n) (r : ℝ) :
    groupAlgebraToEuclidean n (MonoidAlgebra.single g r) = r • shiftGroupHom n g := by
  rw [groupAlgebraToEuclidean_def, MonoidAlgebra.lift_single]

/-- For `2 ≤ n`, `groupAlgebraToEuclidean n` sends `[g ^ k]` to `(genW n hn) ^ k`. -/
theorem groupAlgebraToEuclidean_single_pow_genW {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    groupAlgebraToEuclidean n (MonoidAlgebra.single (shiftGroupGen n ^ k) 1) = genW n hn ^ k := by
  rw [groupAlgebraToEuclidean_single, one_smul, shiftGroupHom_shiftGroupGen_pow hn k]

/-- `groupAlgebraToEuclidean n` is surjective for every `n`. -/
theorem groupAlgebraToEuclidean_surjective (n : ℕ) :
    Function.Surjective (groupAlgebraToEuclidean n) := by
  intro x
  refine ⟨∑ m : Fin n, MonoidAlgebra.single (shiftGroupGen n ^ (m : ℕ)) (coord m x), ?_⟩
  simp only [map_sum, groupAlgebraToEuclidean_single, shiftGroupHom_shiftGroupGen_pow_fin]
  exact sum_coord_smul_basisVec x

private lemma groupAlgebraToEuclidean_rel_mem_ker (n : ℕ) :
    MonoidAlgebra.single (shiftGroupGen n ^ n) (1 : ℝ) + 1 ∈
      RingHom.ker (groupAlgebraToEuclidean n) := by
  rw [RingHom.mem_ker]; simp only [map_add, map_one, groupAlgebraToEuclidean_single, one_smul]
  apply (varsigAlgEquiv n).injective; apply Subtype.ext
  rw [map_add, map_one, map_zero, Subalgebra.coe_add, OneMemClass.coe_one, ZeroMemClass.coe_zero,
    coe_varsigAlgEquiv_shiftGroupHom, coe_shiftGroupGen_pow, shiftMatrix_pow_n, neg_add_cancel]

/-- The kernel of `groupAlgebraToEuclidean n` is the principal ideal generated by
`MonoidAlgebra.single (shiftGroupGen n ^ n) 1 + 1` (corresponding to `g ^ n + I_n = 0`). -/
theorem ker_groupAlgebraToEuclidean (n : ℕ) :
    RingHom.ker (groupAlgebraToEuclidean n) =
      Ideal.span {MonoidAlgebra.single (shiftGroupGen n ^ n) (1 : ℝ) + 1} := by
  let I : Ideal (MonoidAlgebra ℝ (shiftGroup n)) :=
    Ideal.span {MonoidAlgebra.single (shiftGroupGen n ^ n) (1 : ℝ) + 1}
  refine le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
    (groupAlgebraToEuclidean_rel_mem_ker n)))
  have hrep : ∀ y : MonoidAlgebra ℝ (shiftGroup n), ∃ c : Fin n → ℝ,
      Ideal.Quotient.mk I y = Ideal.Quotient.mk I
        (∑ m : Fin n, c m • MonoidAlgebra.single (shiftGroupGen n ^ (m : ℕ)) (1 : ℝ)) := by
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add x₁ x₂ h₁ h₂ =>
      obtain ⟨c₁, hc₁⟩ := h₁; obtain ⟨c₂, hc₂⟩ := h₂
      exact ⟨c₁ + c₂, by simp only [map_add, hc₁, hc₂, Pi.add_apply, add_smul,
        Finset.sum_add_distrib]⟩
    | single g r =>
      rcases eq_or_ne n 0 with rfl | hn
      · refine ⟨0, ?_⟩
        have h1mem : (1 : MonoidAlgebra ℝ (shiftGroup 0)) ∈ I := by
          have hmem : MonoidAlgebra.single (shiftGroupGen 0 ^ 0) (1 : ℝ) + 1 ∈ I :=
            Ideal.subset_span (Set.mem_singleton _)
          rw [pow_zero, MonoidAlgebra.one_def, ← MonoidAlgebra.single_add, one_add_one_eq_two]
            at hmem
          have hmul := I.mul_mem_left (MonoidAlgebra.single (1 : shiftGroup 0) (2⁻¹ : ℝ)) hmem
          rwa [MonoidAlgebra.single_mul_single, one_mul, inv_mul_cancel₀ (by norm_num),
            ← MonoidAlgebra.one_def] at hmul
        have htop : I = ⊤ := by rw [Ideal.eq_top_iff_one]; exact h1mem
        exact @Subsingleton.elim _ (Ideal.Quotient.subsingleton_iff.mpr htop) _ _
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
        obtain ⟨k, rfl⟩ := shiftGroup_exists_nat_pow n g
        let m : Fin n := ⟨k % n, Nat.mod_lt k hn_pos⟩
        refine ⟨fun j ↦ if j = m then r * (-1 : ℝ) ^ (k / n) else 0, ?_⟩
        have hmk_pow_n : Ideal.Quotient.mkₐ ℝ I
            (MonoidAlgebra.single (shiftGroupGen n ^ n) (1 : ℝ)) =
            (-1 : ℝ) • (1 : MonoidAlgebra ℝ (shiftGroup n) ⧸ I) := by
          rw [neg_smul, one_smul, eq_neg_iff_add_eq_zero, ← map_one (Ideal.Quotient.mkₐ ℝ I),
            ← map_add]
          change Ideal.Quotient.mk I _ = 0
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
        have hsingle : MonoidAlgebra.single (shiftGroupGen n ^ k) r =
            r • ((MonoidAlgebra.single (shiftGroupGen n ^ n) (1 : ℝ)) ^ (k / n) *
              MonoidAlgebra.single (shiftGroupGen n ^ (m : ℕ)) 1) := by
          rw [MonoidAlgebra.single_pow, one_pow, MonoidAlgebra.single_mul_single, one_mul,
            ← pow_mul, ← pow_add, Nat.div_add_mod, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        change Ideal.Quotient.mkₐ ℝ I _ = Ideal.Quotient.mkₐ ℝ I _
        rw [hsingle, map_smul, map_mul, map_pow, hmk_pow_n, smul_pow, one_pow, smul_mul_assoc,
          one_mul, smul_smul, map_sum, Finset.sum_eq_single m]
        · simp only [↓reduceIte, map_smul]
        · intro j _ hj; simp [hj]
        · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  intro x hx
  have hx0 : groupAlgebraToEuclidean n x = 0 := by simpa [RingHom.mem_ker] using hx
  obtain ⟨c, hc⟩ := hrep x
  let r : MonoidAlgebra ℝ (shiftGroup n) :=
    ∑ m : Fin n, c m • MonoidAlgebra.single (shiftGroupGen n ^ (m : ℕ)) 1
  have hsub_mem : x - r ∈ I := Ideal.Quotient.eq.mp hc
  have hr0 : groupAlgebraToEuclidean n r = 0 := by
    have hker_sub : x - r ∈ RingHom.ker (groupAlgebraToEuclidean n) :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (groupAlgebraToEuclidean_rel_mem_ker n))
        hsub_mem
    rw [RingHom.mem_ker] at hker_sub
    have hsub : groupAlgebraToEuclidean n (x - r) = 0 := hker_sub
    rwa [map_sub, hx0, zero_sub, neg_eq_zero] at hsub
  have hlin : ∑ m : Fin n, c m • basisVec n m = 0 := by
    simpa [r, map_sum, map_smul, shiftGroupHom_shiftGroupGen_pow_fin] using hr0
  have hc0 : ∀ m : Fin n, c m = 0 := by
    have hli := (basisFun n).linearIndependent
    rw [show ⇑(basisFun n) = basisVec n from funext (basisFun_apply n)] at hli
    exact Fintype.linearIndependent_iff.mp hli c hlin
  have hr_zero : r = 0 := by simp [r, hc0]
  simpa [hr_zero] using hsub_mem

private lemma groupAlgebraToEuclidean_vanish (n : ℕ) :
    ∀ x ∈ Ideal.span {MonoidAlgebra.single (shiftGroupGen n ^ n) (1 : ℝ) + 1},
      groupAlgebraToEuclidean n x = 0 := by
  intro x hx
  rw [← ker_groupAlgebraToEuclidean n, RingHom.mem_ker] at hx
  exact hx

private noncomputable def groupAlgebraQuotHom (n : ℕ) :
    (MonoidAlgebra ℝ (shiftGroup n) ⧸
        Ideal.span {MonoidAlgebra.single (shiftGroupGen n ^ n) (1 : ℝ) + 1}) →ₐ[ℝ]
      EuclideanAlgebra n :=
  Ideal.Quotient.liftₐ _ (groupAlgebraToEuclidean n) (groupAlgebraToEuclidean_vanish n)

private lemma groupAlgebraQuotHom_mk (n : ℕ) (x : MonoidAlgebra ℝ (shiftGroup n)) :
    groupAlgebraQuotHom n (Ideal.Quotient.mk _ x) = groupAlgebraToEuclidean n x := by
  have hcomp := AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp
    (Ideal.span {MonoidAlgebra.single (shiftGroupGen n ^ n) (1 : ℝ) + 1})
    (groupAlgebraToEuclidean n) (groupAlgebraToEuclidean_vanish n)) x
  simpa [groupAlgebraQuotHom, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] using hcomp

private theorem groupAlgebraQuotHom_bijective (n : ℕ) :
    Function.Bijective (groupAlgebraQuotHom n) := by
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [groupAlgebraQuotHom_mk] at hq
    rw [Ideal.Quotient.eq_zero_iff_mem, ← ker_groupAlgebraToEuclidean n, RingHom.mem_ker]
    exact hq
  · intro y
    obtain ⟨x, rfl⟩ := groupAlgebraToEuclidean_surjective n y
    exact ⟨Ideal.Quotient.mk _ x, groupAlgebraQuotHom_mk n x⟩

/-- Canonical `ℝ`-algebra isomorphism identifying `EuclideanAlgebra n` with the quotient of the
group algebra `MonoidAlgebra ℝ (shiftGroup n)` by the ideal `⟨[g^n] + 1⟩`. -/
@[no_expose] noncomputable def groupAlgebraQuotAlgEquiv (n : ℕ) :
    (MonoidAlgebra ℝ (shiftGroup n) ⧸
        Ideal.span {MonoidAlgebra.single (shiftGroupGen n ^ n) (1 : ℝ) + 1}) ≃ₐ[ℝ]
      EuclideanAlgebra n :=
  AlgEquiv.ofBijective (groupAlgebraQuotHom n) (groupAlgebraQuotHom_bijective n)

@[simp]
theorem groupAlgebraQuotAlgEquiv_mk (n : ℕ) (x : MonoidAlgebra ℝ (shiftGroup n)) :
    groupAlgebraQuotAlgEquiv n (Ideal.Quotient.mk _ x) = groupAlgebraToEuclidean n x := by
  rw [groupAlgebraQuotAlgEquiv, AlgEquiv.ofBijective_apply, groupAlgebraQuotHom_mk]

/-- For `1 ≤ n`, the group algebra `MonoidAlgebra ℝ (shiftGroup n)` has real dimension `2 * n`. -/
theorem finrank_monoidAlgebra_shiftGroup {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (MonoidAlgebra ℝ (shiftGroup n)) = 2 * n := by
  rw [Module.finrank_eq_nat_card_basis (MonoidAlgebra.basis (shiftGroup n) ℝ),
    natCard_shiftGroup hn]

/-- For `1 ≤ n`, the `2 * n`-dimensional group algebra `MonoidAlgebra ℝ (shiftGroup n)` does not
have the same real dimension as the `n`-dimensional quotient `EuclideanAlgebra n`. -/
theorem finrank_monoidAlgebra_shiftGroup_ne {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (MonoidAlgebra ℝ (shiftGroup n)) ≠ Module.finrank ℝ (EuclideanAlgebra n) := by
  rw [finrank_monoidAlgebra_shiftGroup hn, finrank_euclideanAlgebra n]; omega

end GroupAlgebra

/-! ### Davenport's 4-dimensional commutative hypercomplex algebra `A` -/

section Davenport

/-- Davenport's 4-dimensional commutative hypercomplex algebra `A`, modeled on
`EuclideanSpace ℝ (Fin 4)` with basis `{1, davI, davJ, davK}`. -/
@[ext]
structure DavenportAlgebra where
  /-- The underlying vector in `EuclideanSpace ℝ (Fin 4)`. -/
  toEuclidean : EuclideanSpace ℝ (Fin 4)

namespace DavenportAlgebra

@[simp] theorem mk_toEuclidean (x : DavenportAlgebra) :
    (⟨x.toEuclidean⟩ : DavenportAlgebra) = x := rfl
@[simp] theorem toEuclidean_mk (v : EuclideanSpace ℝ (Fin 4)) :
    (⟨v⟩ : DavenportAlgebra).toEuclidean = v := rfl

/-- `DavenportAlgebra.toEuclidean` is injective. -/
theorem toEuclidean_injective :
    Function.Injective (DavenportAlgebra.toEuclidean :
      DavenportAlgebra → EuclideanSpace ℝ (Fin 4)) :=
  fun _ _ h ↦ DavenportAlgebra.ext h

end DavenportAlgebra

/-- Map sending `u : DavenportAlgebra` to its two complex components in `ℂ × ℂ`. -/
def davToComplexProdFun (u : DavenportAlgebra) : ℂ × ℂ :=
  (⟨u.toEuclidean 0 - u.toEuclidean 3, u.toEuclidean 1 + u.toEuclidean 2⟩,
   ⟨u.toEuclidean 0 + u.toEuclidean 3, u.toEuclidean 1 - u.toEuclidean 2⟩)

/-- Inverse map reconstructing a `DavenportAlgebra` element from `(z₁, z₂) : ℂ × ℂ`. -/
noncomputable def complexProdToDavFun (p : ℂ × ℂ) : DavenportAlgebra :=
  ⟨WithLp.toLp 2 ![(p.1.re + p.2.re) / 2, (p.1.im + p.2.im) / 2,
    (p.1.im - p.2.im) / 2, (p.2.re - p.1.re) / 2]⟩

@[simp] theorem complexProdToDavFun_davToComplexProdFun (u : DavenportAlgebra) :
    complexProdToDavFun (davToComplexProdFun u) = u := by
  apply DavenportAlgebra.toEuclidean_injective
  ext i; fin_cases i <;> simp [complexProdToDavFun, davToComplexProdFun]

@[simp] theorem davToComplexProdFun_complexProdToDavFun (p : ℂ × ℂ) :
    davToComplexProdFun (complexProdToDavFun p) = p := by
  ext1 <;> apply Complex.ext <;> simp [davToComplexProdFun, complexProdToDavFun] <;> ring

/-- `davToComplexProdFun` preserves vector addition. -/
theorem davToComplexProdFun_add (u v : DavenportAlgebra) :
    davToComplexProdFun ⟨u.toEuclidean + v.toEuclidean⟩ =
      davToComplexProdFun u + davToComplexProdFun v := by
  ext1 <;> apply Complex.ext <;> simp [davToComplexProdFun] <;> ring

/-- `davToComplexProdFun` sends `0` to `0`. -/
theorem davToComplexProdFun_zero : davToComplexProdFun ⟨0⟩ = 0 := by
  ext1 <;> apply Complex.ext <;> simp [davToComplexProdFun]

/-- `davToComplexProdFun` commutes with negation. -/
theorem davToComplexProdFun_neg (u : DavenportAlgebra) :
    davToComplexProdFun ⟨-u.toEuclidean⟩ = -davToComplexProdFun u := by
  ext1 <;> apply Complex.ext <;> simp [davToComplexProdFun] <;> ring

/-- `davToComplexProdFun` commutes with real scalar multiplication. -/
theorem davToComplexProdFun_smul (r : ℝ) (u : DavenportAlgebra) :
    davToComplexProdFun ⟨r • u.toEuclidean⟩ = r • davToComplexProdFun u := by
  ext1 <;> apply Complex.ext <;> simp [davToComplexProdFun] <;> ring

/-- Injectivity of `davToComplexProdFun`. -/
theorem davToComplexProdFun_injective : Function.Injective davToComplexProdFun :=
  fun _ _ h ↦ by
    have h' := congrArg complexProdToDavFun h
    rwa [complexProdToDavFun_davToComplexProdFun, complexProdToDavFun_davToComplexProdFun] at h'

/-- Multiplication on `DavenportAlgebra` induced via `ℂ × ℂ`. -/
noncomputable def davMul (u v : DavenportAlgebra) : DavenportAlgebra :=
  complexProdToDavFun (davToComplexProdFun u * davToComplexProdFun v)

@[simp] theorem davToComplexProdFun_davMul (u v : DavenportAlgebra) :
    davToComplexProdFun (davMul u v) = davToComplexProdFun u * davToComplexProdFun v :=
  davToComplexProdFun_complexProdToDavFun _

/-- Commutative ring structure on `DavenportAlgebra`. -/
noncomputable instance instCommRingDavenportAlgebra : CommRing DavenportAlgebra where
  add u v := ⟨u.toEuclidean + v.toEuclidean⟩
  zero := ⟨0⟩
  neg u := ⟨-u.toEuclidean⟩
  sub u v := ⟨u.toEuclidean - v.toEuclidean⟩
  nsmul k u := ⟨k • u.toEuclidean⟩
  zsmul k u := ⟨k • u.toEuclidean⟩
  one := complexProdToDavFun 1
  mul := davMul
  npow k u := complexProdToDavFun (davToComplexProdFun u ^ k)
  natCast k := complexProdToDavFun k
  intCast k := complexProdToDavFun k
  add_assoc _ _ _ := DavenportAlgebra.ext (add_assoc _ _ _)
  zero_add _ := DavenportAlgebra.ext (zero_add _)
  add_zero _ := DavenportAlgebra.ext (add_zero _)
  nsmul_zero u := DavenportAlgebra.ext (zero_smul ℕ u.toEuclidean)
  nsmul_succ k u := DavenportAlgebra.ext (by
    change (k + 1) • u.toEuclidean = k • u.toEuclidean + u.toEuclidean; rw [add_smul, one_smul])
  zsmul_zero' u := DavenportAlgebra.ext (zero_smul ℤ u.toEuclidean)
  zsmul_succ' k u := DavenportAlgebra.ext (by
    change ((k : ℤ) + 1) • u.toEuclidean = (k : ℤ) • u.toEuclidean + u.toEuclidean
    rw [add_smul, one_smul])
  zsmul_neg' k u := DavenportAlgebra.ext (by
    change Int.negSucc k • u.toEuclidean = -((↑(k + 1) : ℤ) • u.toEuclidean)
    rw [Int.negSucc_eq, neg_smul]; push_cast; rfl)
  neg_add_cancel _ := DavenportAlgebra.ext (neg_add_cancel _)
  add_comm _ _ := DavenportAlgebra.ext (add_comm _ _)
  sub_eq_add_neg _ _ := DavenportAlgebra.ext (sub_eq_add_neg _ _)
  mul_assoc _ _ _ := davToComplexProdFun_injective (by
    change davToComplexProdFun (davMul (davMul _ _) _) =
      davToComplexProdFun (davMul _ (davMul _ _))
    simp [mul_assoc])
  one_mul _ := davToComplexProdFun_injective (by
    change davToComplexProdFun (davMul (complexProdToDavFun 1) _) = _
    simp [davToComplexProdFun_complexProdToDavFun])
  mul_one _ := davToComplexProdFun_injective (by
    change davToComplexProdFun (davMul _ (complexProdToDavFun 1)) = _
    simp [davToComplexProdFun_complexProdToDavFun])
  zero_mul _ := davToComplexProdFun_injective (by
    change davToComplexProdFun (davMul ⟨0⟩ _) = davToComplexProdFun ⟨0⟩
    simp [davToComplexProdFun_zero])
  mul_zero _ := davToComplexProdFun_injective (by
    change davToComplexProdFun (davMul _ ⟨0⟩) = davToComplexProdFun ⟨0⟩
    simp [davToComplexProdFun_zero])
  npow_zero _ := davToComplexProdFun_injective (by
    change davToComplexProdFun (complexProdToDavFun _) = davToComplexProdFun (complexProdToDavFun 1)
    simp [davToComplexProdFun_complexProdToDavFun])
  npow_succ _ _ := davToComplexProdFun_injective (by
    change davToComplexProdFun (complexProdToDavFun _) =
      davToComplexProdFun (davMul (complexProdToDavFun _) _)
    simp [davToComplexProdFun_complexProdToDavFun, pow_succ])
  left_distrib u v w := davToComplexProdFun_injective (by
    change davToComplexProdFun (davMul u ⟨v.toEuclidean + w.toEuclidean⟩) =
      davToComplexProdFun ⟨(davMul u v).toEuclidean + (davMul u w).toEuclidean⟩
    simp [davToComplexProdFun_add, mul_add])
  right_distrib u v w := davToComplexProdFun_injective (by
    change davToComplexProdFun (davMul ⟨u.toEuclidean + v.toEuclidean⟩ w) =
      davToComplexProdFun ⟨(davMul u w).toEuclidean + (davMul v w).toEuclidean⟩
    simp [davToComplexProdFun_add, add_mul])
  natCast_zero := davToComplexProdFun_injective (by
    change davToComplexProdFun (complexProdToDavFun ((0 : ℕ) : ℂ × ℂ)) =
      davToComplexProdFun (⟨0⟩ : DavenportAlgebra)
    simp [davToComplexProdFun_complexProdToDavFun, davToComplexProdFun_zero])
  natCast_succ k := davToComplexProdFun_injective (by
    change davToComplexProdFun (complexProdToDavFun ↑(k + 1)) =
      davToComplexProdFun ⟨(complexProdToDavFun ↑k).toEuclidean +
        (complexProdToDavFun 1).toEuclidean⟩
    simp [davToComplexProdFun_add, davToComplexProdFun_complexProdToDavFun])
  intCast_ofNat _ := rfl
  intCast_negSucc k := davToComplexProdFun_injective (by
    change davToComplexProdFun (complexProdToDavFun (Int.negSucc k)) =
      davToComplexProdFun ⟨-(complexProdToDavFun ↑(k + 1)).toEuclidean⟩
    simp [davToComplexProdFun_neg, davToComplexProdFun_complexProdToDavFun, Int.cast_negSucc])
  mul_comm _ _ := davToComplexProdFun_injective (by
    change davToComplexProdFun (davMul _ _) = davToComplexProdFun (davMul _ _)
    simp [mul_comm])

/-- `ℝ`-algebra structure on `DavenportAlgebra`. -/
noncomputable instance instAlgebraRealDavenportAlgebra : Algebra ℝ DavenportAlgebra where
  smul r u := ⟨r • u.toEuclidean⟩
  algebraMap :=
    { toFun := fun r ↦ complexProdToDavFun (algebraMap ℝ (ℂ × ℂ) r)
      map_one' := davToComplexProdFun_injective (by
        change davToComplexProdFun (complexProdToDavFun (algebraMap ℝ (ℂ × ℂ) 1)) =
          davToComplexProdFun (complexProdToDavFun 1)
        simp [davToComplexProdFun_complexProdToDavFun])
      map_mul' r s := davToComplexProdFun_injective (by
        change davToComplexProdFun (complexProdToDavFun (algebraMap ℝ (ℂ × ℂ) (r * s))) =
          davToComplexProdFun (davMul (complexProdToDavFun _) (complexProdToDavFun _))
        simp [davToComplexProdFun_complexProdToDavFun])
      map_zero' := davToComplexProdFun_injective (by
        change davToComplexProdFun (complexProdToDavFun (algebraMap ℝ (ℂ × ℂ) 0)) =
          davToComplexProdFun ⟨0⟩
        simp [davToComplexProdFun_complexProdToDavFun, davToComplexProdFun_zero])
      map_add' r s := davToComplexProdFun_injective (by
        change davToComplexProdFun (complexProdToDavFun (algebraMap ℝ (ℂ × ℂ) (r + s))) =
          davToComplexProdFun ⟨(complexProdToDavFun _).toEuclidean +
            (complexProdToDavFun _).toEuclidean⟩
        simp [davToComplexProdFun_add, davToComplexProdFun_complexProdToDavFun]) }
  commutes' _ _ := mul_comm _ _
  smul_def' r u := davToComplexProdFun_injective (by
    change davToComplexProdFun ⟨r • u.toEuclidean⟩ =
      davToComplexProdFun (davMul (complexProdToDavFun (algebraMap ℝ (ℂ × ℂ) r)) u)
    rw [davToComplexProdFun_smul, davToComplexProdFun_davMul,
      davToComplexProdFun_complexProdToDavFun]
    ext1 <;> apply Complex.ext <;> simp [Complex.real_smul])

namespace DavenportAlgebra

@[simp] theorem toEuclidean_zero : (0 : DavenportAlgebra).toEuclidean = 0 := rfl
@[simp] theorem toEuclidean_add (u v : DavenportAlgebra) :
    (u + v).toEuclidean = u.toEuclidean + v.toEuclidean := rfl
@[simp] theorem toEuclidean_sub (u v : DavenportAlgebra) :
    (u - v).toEuclidean = u.toEuclidean - v.toEuclidean := rfl
@[simp] theorem toEuclidean_neg (u : DavenportAlgebra) :
    (-u).toEuclidean = -u.toEuclidean := rfl
@[simp] theorem toEuclidean_smul (r : ℝ) (u : DavenportAlgebra) :
    (r • u).toEuclidean = r • u.toEuclidean := rfl

end DavenportAlgebra

/-- The `ℝ`-algebra isomorphism `DavenportAlgebra ≃ₐ[ℝ] ℂ × ℂ`. -/
noncomputable def davenportAlgEquivComplexProd : DavenportAlgebra ≃ₐ[ℝ] ℂ × ℂ where
  toFun := davToComplexProdFun
  invFun := complexProdToDavFun
  left_inv := complexProdToDavFun_davToComplexProdFun
  right_inv := davToComplexProdFun_complexProdToDavFun
  map_mul' := davToComplexProdFun_davMul
  map_add' := davToComplexProdFun_add
  commutes' _ := davToComplexProdFun_complexProdToDavFun _

@[simp]
theorem davenportAlgEquivComplexProd_apply (u : DavenportAlgebra) :
    davenportAlgEquivComplexProd u =
      (⟨u.toEuclidean 0 - u.toEuclidean 3, u.toEuclidean 1 + u.toEuclidean 2⟩,
       ⟨u.toEuclidean 0 + u.toEuclidean 3, u.toEuclidean 1 - u.toEuclidean 2⟩) := rfl

@[simp]
theorem davenportAlgEquivComplexProd_symm_apply (p : ℂ × ℂ) :
    davenportAlgEquivComplexProd.symm p =
      ⟨WithLp.toLp 2 ![(p.1.re + p.2.re) / 2, (p.1.im + p.2.im) / 2,
        (p.1.im - p.2.im) / 2, (p.2.re - p.1.re) / 2]⟩ := rfl

/-- The identity basis element `1` in `DavenportAlgebra`. -/
noncomputable def davOne : DavenportAlgebra := ⟨EuclideanSpace.basisFun (Fin 4) ℝ 0⟩

/-- The basis element `\mathbf{i}` in `DavenportAlgebra`. -/
noncomputable def davI : DavenportAlgebra := ⟨EuclideanSpace.basisFun (Fin 4) ℝ 1⟩

/-- The basis element `\mathbf{j}` in `DavenportAlgebra`. -/
noncomputable def davJ : DavenportAlgebra := ⟨EuclideanSpace.basisFun (Fin 4) ℝ 2⟩

/-- The basis element `\mathbf{k}` in `DavenportAlgebra`. -/
noncomputable def davK : DavenportAlgebra := ⟨EuclideanSpace.basisFun (Fin 4) ℝ 3⟩

@[simp] theorem davOne_eq_one : davOne = 1 := by
  apply davenportAlgEquivComplexProd.injective
  rw [map_one]
  ext1 <;> apply Complex.ext <;> simp [davOne, EuclideanSpace.basisFun_apply]

/-- Image of `davI` under `davenportAlgEquivComplexProd`. -/
theorem davenportAlgEquivComplexProd_davI :
    davenportAlgEquivComplexProd davI = (Complex.I, Complex.I) := by
  ext1 <;> apply Complex.ext <;> simp [davI, EuclideanSpace.basisFun_apply]

/-- Image of `davJ` under `davenportAlgEquivComplexProd`. -/
theorem davenportAlgEquivComplexProd_davJ :
    davenportAlgEquivComplexProd davJ = (Complex.I, -Complex.I) := by
  ext1 <;> apply Complex.ext <;> simp [davJ, EuclideanSpace.basisFun_apply]

/-- Image of `davK` under `davenportAlgEquivComplexProd`. -/
theorem davenportAlgEquivComplexProd_davK :
    davenportAlgEquivComplexProd davK = (-1, 1) := by
  ext1 <;> apply Complex.ext <;> simp [davK, EuclideanSpace.basisFun_apply]

@[simp] theorem davI_mul_davJ : davI * davJ = davK := by
  apply davenportAlgEquivComplexProd.injective
  rw [map_mul, davenportAlgEquivComplexProd_davI, davenportAlgEquivComplexProd_davJ,
    davenportAlgEquivComplexProd_davK]
  ext1 <;> apply Complex.ext <;> simp

@[simp] theorem davJ_mul_davI : davJ * davI = davK := by rw [mul_comm, davI_mul_davJ]

@[simp] theorem davJ_mul_davK : davJ * davK = -davI := by
  apply davenportAlgEquivComplexProd.injective
  rw [map_mul, map_neg, davenportAlgEquivComplexProd_davJ, davenportAlgEquivComplexProd_davK,
    davenportAlgEquivComplexProd_davI]
  ext1 <;> apply Complex.ext <;> simp

@[simp] theorem davK_mul_davJ : davK * davJ = -davI := by rw [mul_comm, davJ_mul_davK]

@[simp] theorem davK_mul_davI : davK * davI = -davJ := by
  apply davenportAlgEquivComplexProd.injective
  rw [map_mul, map_neg, davenportAlgEquivComplexProd_davK, davenportAlgEquivComplexProd_davI,
    davenportAlgEquivComplexProd_davJ]
  ext1 <;> apply Complex.ext <;> simp

@[simp] theorem davI_mul_davK : davI * davK = -davJ := by rw [mul_comm, davK_mul_davI]

@[simp] theorem davI_sq : davI ^ 2 = -1 := by
  apply davenportAlgEquivComplexProd.injective
  rw [map_pow, map_neg, map_one, davenportAlgEquivComplexProd_davI]
  ext1 <;> apply Complex.ext <;> simp [sq]

@[simp] theorem davJ_sq : davJ ^ 2 = -1 := by
  apply davenportAlgEquivComplexProd.injective
  rw [map_pow, map_neg, map_one, davenportAlgEquivComplexProd_davJ]
  ext1 <;> apply Complex.ext <;> simp [sq]

@[simp] theorem davK_sq : davK ^ 2 = 1 := by
  apply davenportAlgEquivComplexProd.injective
  rw [map_pow, map_one, davenportAlgEquivComplexProd_davK]
  ext1 <;> apply Complex.ext <;> simp [sq]

/-- Negated square relation `-davK ^ 2 = -1` in `DavenportAlgebra`. -/
theorem neg_davK_sq : -(davK ^ 2) = -1 := by rw [davK_sq]

/-- All defining multiplication-table relations of Davenport's 4-dimensional algebra `A`. -/
theorem davenport_mul_table :
    davI * davJ = davK ∧ davJ * davI = davK ∧
    davJ * davK = -davI ∧ davK * davJ = -davI ∧
    davK * davI = -davJ ∧ davI * davK = -davJ ∧
    davI ^ 2 = -1 ∧ davJ ^ 2 = -1 ∧ -(davK ^ 2) = -1 :=
  ⟨davI_mul_davJ, davJ_mul_davI, davJ_mul_davK, davK_mul_davJ,
   davK_mul_davI, davI_mul_davK, davI_sq, davJ_sq, neg_davK_sq⟩

/-- Linear equivalence between `DavenportAlgebra` and `EuclideanSpace ℝ (Fin 4)`. -/
def davToEuclideanLinearEquiv : DavenportAlgebra ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun := DavenportAlgebra.toEuclidean
  invFun := DavenportAlgebra.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The standard linear basis `{1, davI, davJ, davK}` of `DavenportAlgebra`. -/
noncomputable def davenportBasis : Module.Basis (Fin 4) ℝ DavenportAlgebra :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map davToEuclideanLinearEquiv.symm

@[simp] theorem davenportBasis_zero : davenportBasis 0 = 1 := by
  rw [davenportBasis, Module.Basis.map_apply]
  exact davOne_eq_one
@[simp] theorem davenportBasis_one : davenportBasis 1 = davI := by
  simp [davenportBasis, davToEuclideanLinearEquiv, davI]
@[simp] theorem davenportBasis_two : davenportBasis 2 = davJ := by
  simp [davenportBasis, davToEuclideanLinearEquiv, davJ]
@[simp] theorem davenportBasis_three : davenportBasis 3 = davK := by
  simp [davenportBasis, davToEuclideanLinearEquiv, davK]

@[simp] theorem davenportBasis_repr (u : DavenportAlgebra) (m : Fin 4) :
    davenportBasis.repr u m = u.toEuclidean m := by
  simp [davenportBasis, davToEuclideanLinearEquiv]

/-- Coordinate expansion `u = a + b • davI + c • davJ + d • davK` in `DavenportAlgebra`. -/
theorem davenport_expansion (u : DavenportAlgebra) :
    u = u.toEuclidean 0 • (1 : DavenportAlgebra) + u.toEuclidean 1 • davI +
      u.toEuclidean 2 • davJ + u.toEuclidean 3 • davK := by
  have hsum := davenportBasis.sum_repr u
  rw [Fin.sum_univ_four] at hsum
  simpa [add_assoc] using hsum.symm

end Davenport

/-! ### Four-dimensional Euclidean algebra `ℝ_4` (Section 8 items 1–4) -/

section FourDim

/-- Explicit 4D Euclidean distance formula in `EuclideanAlgebra 4`. -/
theorem dist_four_eq (u v : EuclideanAlgebra 4) :
    dist u v =
      √((coord 0 u - coord 0 v) ^ 2 + (coord 1 u - coord 1 v) ^ 2 +
        (coord 2 u - coord 2 v) ^ 2 + (coord 3 u - coord 3 v) ^ 2) := by
  rw [dist_eq_sqrt_sum_sq, Fin.sum_univ_four]

/-- Complete `4 × 4` multiplication table of the standard basis of `EuclideanAlgebra 4`. -/
theorem mul_four_basis_table :
    (basisVec 4 0 * basisVec 4 0 = basisVec 4 0 ∧
     basisVec 4 0 * basisVec 4 1 = basisVec 4 1 ∧
     basisVec 4 0 * basisVec 4 2 = basisVec 4 2 ∧
     basisVec 4 0 * basisVec 4 3 = basisVec 4 3) ∧
    (basisVec 4 1 * basisVec 4 0 = basisVec 4 1 ∧
     basisVec 4 1 * basisVec 4 1 = basisVec 4 2 ∧
     basisVec 4 1 * basisVec 4 2 = basisVec 4 3 ∧
     basisVec 4 1 * basisVec 4 3 = -basisVec 4 0) ∧
    (basisVec 4 2 * basisVec 4 0 = basisVec 4 2 ∧
     basisVec 4 2 * basisVec 4 1 = basisVec 4 3 ∧
     basisVec 4 2 * basisVec 4 2 = -basisVec 4 0 ∧
     basisVec 4 2 * basisVec 4 3 = -basisVec 4 1) ∧
    (basisVec 4 3 * basisVec 4 0 = basisVec 4 3 ∧
     basisVec 4 3 * basisVec 4 1 = -basisVec 4 0 ∧
     basisVec 4 3 * basisVec 4 2 = -basisVec 4 1 ∧
     basisVec 4 3 * basisVec 4 3 = -basisVec 4 2) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    simp [basisVec_mul_basisVec]

/-- The explicit `4 × 4` matrix `ς(u)` representing `u : EuclideanAlgebra 4`. -/
noncomputable def varsigFourMatrix (u : EuclideanAlgebra 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => coord 0 u | 0, 1 => coord 1 u | 0, 2 => coord 2 u | 0, 3 => coord 3 u
    | 1, 0 => -coord 3 u | 1, 1 => coord 0 u | 1, 2 => coord 1 u | 1, 3 => coord 2 u
    | 2, 0 => -coord 2 u | 2, 1 => -coord 3 u | 2, 2 => coord 0 u | 2, 3 => coord 1 u
    | 3, 0 => -coord 1 u | 3, 1 => -coord 2 u | 3, 2 => -coord 3 u | 3, 3 => coord 0 u

/-- `varsigMatrix 4 u.toEuclidean` equals the explicit matrix `varsigFourMatrix u`. -/
theorem varsigMatrix_four_eq (u : EuclideanAlgebra 4) :
    varsigMatrix 4 u.toEuclidean = varsigFourMatrix u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [varsigMatrix_apply, coord_def, varsigFourMatrix]

/-- Explicit `4 × 4` matrix multiplication formula
`u * v = v * u = v ᵥ* varsigFourMatrix u = u ᵥ* varsigFourMatrix v`. -/
theorem mul_four_eq_vecMul (u v : EuclideanAlgebra 4) :
    (u * v).toEuclidean.ofLp = Matrix.vecMul v.toEuclidean.ofLp (varsigFourMatrix u) ∧
      (u * v).toEuclidean.ofLp = Matrix.vecMul u.toEuclidean.ofLp (varsigFourMatrix v) :=
  ⟨by rw [mul_eq_vecMul_varsigMatrix, varsigMatrix_four_eq],
   by rw [mul_comm u v, mul_eq_vecMul_varsigMatrix, varsigMatrix_four_eq]⟩

/-- Explicit coordinate formulas for multiplication in `EuclideanAlgebra 4`. -/
theorem coord_mul_four (u v : EuclideanAlgebra 4) :
    coord 0 (u * v) =
      coord 0 u * coord 0 v - coord 1 u * coord 3 v -
        coord 2 u * coord 2 v - coord 3 u * coord 1 v ∧
    coord 1 (u * v) =
      coord 0 u * coord 1 v + coord 1 u * coord 0 v -
        coord 2 u * coord 3 v - coord 3 u * coord 2 v ∧
    coord 2 (u * v) =
      coord 0 u * coord 2 v + coord 1 u * coord 1 v +
        coord 2 u * coord 0 v - coord 3 u * coord 3 v ∧
    coord 3 (u * v) =
      coord 0 u * coord 3 v + coord 1 u * coord 2 v +
        coord 2 u * coord 1 v + coord 3 u * coord 0 v := by
  have h := (mul_four_eq_vecMul u v).1
  have h0 := congrFun h 0; have h1 := congrFun h 1
  have h2 := congrFun h 2; have h3 := congrFun h 3
  simp only [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_four, varsigFourMatrix, Matrix.of_apply,
    ← coord_def] at h0 h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Explicit formula for `det (varsigFourMatrix u)` as a sum of two squares. -/
theorem det_varsigFourMatrix (u : EuclideanAlgebra 4) :
    (varsigFourMatrix u).det =
      (coord 0 u ^ 2 - coord 2 u ^ 2 + 2 * coord 1 u * coord 3 u) ^ 2 +
        (coord 3 u ^ 2 - coord 1 u ^ 2 + 2 * coord 0 u * coord 2 u) ^ 2 := by
  have hsa10 : Fin.succAbove (1 : Fin 4) 0 = 0 := by decide
  have hsa11 : Fin.succAbove (1 : Fin 4) 1 = 2 := by decide
  have hsa12 : Fin.succAbove (1 : Fin 4) 2 = 3 := by decide
  have hsa20 : Fin.succAbove (2 : Fin 4) 0 = 0 := by decide
  have hsa21 : Fin.succAbove (2 : Fin 4) 1 = 1 := by decide
  have hsa22 : Fin.succAbove (2 : Fin 4) 2 = 3 := by decide
  have hsa30 : Fin.succAbove (3 : Fin 4) 0 = 0 := by decide
  have hsa31 : Fin.succAbove (3 : Fin 4) 1 = 1 := by decide
  have hsa32 : Fin.succAbove (3 : Fin 4) 2 = 2 := by decide
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).1 = 3 by rfl, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show Fin.succ (2 : Fin 3) = 3 by rfl, hsa10, hsa11, hsa12, hsa20, hsa21, hsa22,
    hsa30, hsa31, hsa32, varsigFourMatrix, Matrix.of_apply]
  norm_num; ring

/-- Multiplicativity of `detNorm` in `EuclideanAlgebra 4`. -/
theorem detNorm_four_mul (u v : EuclideanAlgebra 4) :
    detNorm (u * v) = detNorm u * detNorm v :=
  detNorm_mul u v

end FourDim

/-! ### Algebraic evaluation via `algEquivPolyQuot` -/

section PolyQuotEval

private lemma aeval_ideal_vanish {B : Type*} [CommRing B] [Algebra ℝ B] {n : ℕ}
    (b : B) (hb : b ^ n = -1) :
    ∀ p ∈ Ideal.span {(Polynomial.X : Polynomial ℝ) ^ n + 1}, Polynomial.aeval b p = 0 := by
  intro p hp
  rw [Ideal.mem_span_singleton] at hp; obtain ⟨q, rfl⟩ := hp
  simp only [map_mul, map_add, map_pow, Polynomial.aeval_X, map_one, hb, neg_add_cancel, zero_mul]

private noncomputable def evalByGenW {B : Type*} [CommRing B] [Algebra ℝ B] {n : ℕ}
    (b : B) (hb : b ^ n = -1) : EuclideanAlgebra n →ₐ[ℝ] B :=
  (Ideal.Quotient.liftₐ _ (Polynomial.aeval b) (aeval_ideal_vanish b hb)).comp
    (algEquivPolyQuot n).toAlgHom

private lemma evalByGenW_genW {B : Type*} [CommRing B] [Algebra ℝ B] {n : ℕ}
    (hn : 2 ≤ n) (b : B) (hb : b ^ n = -1) :
    evalByGenW b hb (genW n hn) = b := by
  change Ideal.Quotient.liftₐ _ (Polynomial.aeval b) (aeval_ideal_vanish b hb)
    (algEquivPolyQuot n (genW n hn)) = b
  rw [algEquivPolyQuot_genW]
  have hcomp := AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp
    (Ideal.span {(Polynomial.X : Polynomial ℝ) ^ n + 1})
    (Polynomial.aeval b) (aeval_ideal_vanish b hb)) Polynomial.X
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at hcomp
  exact hcomp.trans (Polynomial.aeval_X b)

private lemma evalByGenW_apply {B : Type*} [CommRing B] [Algebra ℝ B] {n : ℕ}
    (hn : 2 ≤ n) (b : B) (hb : b ^ n = -1) (x : EuclideanAlgebra n) :
    evalByGenW b hb x = ∑ m : Fin n, coord m x • b ^ (m : ℕ) := by
  conv_lhs => rw [← sum_coord_smul_basisVec x]
  simp only [map_sum, map_smul, ← genW_pow hn (Fin.isLt _), map_pow, evalByGenW_genW]

end PolyQuotEval

/-! ### Complete classification of `v ^ 2 = ±1` in `ℝ_4` and refutation of `\label{thm:n=4}` -/

section RefutationFour

private lemma sq_coord_four (v : EuclideanAlgebra 4) :
    coord 0 (v ^ 2) = coord 0 v ^ 2 - 2 * coord 1 v * coord 3 v - coord 2 v ^ 2 ∧
    coord 1 (v ^ 2) = 2 * coord 0 v * coord 1 v - 2 * coord 2 v * coord 3 v ∧
    coord 2 (v ^ 2) = 2 * coord 0 v * coord 2 v + coord 1 v ^ 2 - coord 3 v ^ 2 ∧
    coord 3 (v ^ 2) = 2 * coord 0 v * coord 3 v + 2 * coord 1 v * coord 2 v := by
  rw [sq]; obtain ⟨h0, h1, h2, h3⟩ := coord_mul_four v v; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private lemma coord_one_four (i : Fin 4) :
    coord i (1 : EuclideanAlgebra 4) = if i = 0 then 1 else 0 := by
  rw [← basisVec_zero_eq_one (by decide : 1 ≤ 4), coord_basisVec]; rfl

private lemma four_eq_of_coords {v : EuclideanAlgebra 4} {c₀ c₁ c₂ c₃ : ℝ}
    (h0 : coord 0 v = c₀) (h1 : coord 1 v = c₁) (h2 : coord 2 v = c₂) (h3 : coord 3 v = c₃) :
    v = c₀ • basisVec 4 0 + c₁ • basisVec 4 1 + c₂ • basisVec 4 2 + c₃ • basisVec 4 3 := by
  apply toEuclidean_injective; ext i; fin_cases i <;> simp [← coord_def, h0, h1, h2, h3]

private lemma sq_comb_13_four (a b : ℝ) :
    (a • basisVec 4 1 + b • basisVec 4 3) ^ 2 =
      (-2 * a * b) • (1 : EuclideanAlgebra 4) + (a ^ 2 - b ^ 2) • basisVec 4 2 := by
  apply toEuclidean_injective
  ext i; fin_cases i <;>
    simp [← coord_def, (sq_coord_four _).1, (sq_coord_four _).2.1,
      (sq_coord_four _).2.2.1, (sq_coord_four _).2.2.2]

/-- Exact classification of all solutions to `v ^ 2 = ±1` in `EuclideanAlgebra 4`: there are
exactly 8 solutions, not 4. -/
theorem sq_eq_one_or_neg_one_four_iff (v : EuclideanAlgebra 4) :
    (v ^ 2 = 1 ∨ v ^ 2 = -1) ↔
      v ∈ ({1, -1, basisVec 4 2, -basisVec 4 2,
        (1 / Real.sqrt 2) • (basisVec 4 1 + basisVec 4 3),
        -(1 / Real.sqrt 2) • (basisVec 4 1 + basisVec 4 3),
        (1 / Real.sqrt 2) • (basisVec 4 1 - basisVec 4 3),
        -(1 / Real.sqrt 2) • (basisVec 4 1 - basisVec 4 3)} : Set (EuclideanAlgebra 4)) := by
  have hsqrt2 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  constructor
  · intro hv
    obtain ⟨s0, s1, s2, s3⟩ := sq_coord_four v
    set a₀ := coord 0 v; set a₁ := coord 1 v; set a₂ := coord 2 v; set a₃ := coord 3 v
    have hsys1 : a₀ ^ 2 - 2 * a₁ * a₃ - a₂ ^ 2 = 1 ∨ a₀ ^ 2 - 2 * a₁ * a₃ - a₂ ^ 2 = -1 := by
      rcases hv with h | h <;> have h0 := congrArg (coord 0) h <;>
        simp only [coord_one_four, coord_neg, ↓reduceIte] at h0 <;> [left; right] <;> linarith
    have hsys123 : 2 * a₀ * a₁ - 2 * a₂ * a₃ = 0 ∧ 2 * a₀ * a₂ + a₁ ^ 2 - a₃ ^ 2 = 0 ∧
        2 * a₀ * a₃ + 2 * a₁ * a₂ = 0 := by
      rcases hv with h | h <;>
        have hc1 := congrArg (coord 1) h <;>
        have hc2 := congrArg (coord 2) h <;>
        have hc3 := congrArg (coord 3) h <;>
        simp only [coord_one_four, coord_neg, Fin.reduceEq, ↓reduceIte, neg_zero] at hc1 hc2 hc3 <;>
        refine ⟨by linarith, by linarith, by linarith⟩
    obtain ⟨h2, h3, h4⟩ := hsys123
    rcases eq_or_ne a₀ 0 with ha0 | ha0
    · rw [ha0] at hsys1 h2 h3 h4
      simp only [mul_zero, zero_mul, zero_pow two_ne_zero, zero_sub, zero_add] at hsys1 h2 h3 h4
      have ha12 : a₁ = 0 ∨ a₂ = 0 := mul_eq_zero.mp (by linarith : a₁ * a₂ = 0)
      rcases ha12 with ha1 | ha2
      · have ha3sq : a₃ ^ 2 = 0 := by rw [ha1] at h3; linarith
        have ha3 : a₃ = 0 := sq_eq_zero_iff.mp ha3sq
        have ha2sq : a₂ ^ 2 = 1 := by
          rcases hsys1 with h | h
          · exfalso; rw [ha1] at h; linarith [sq_nonneg a₂]
          · rw [ha1] at h; linarith
        rcases sq_eq_one_iff.mp ha2sq with ha2 | ha2
        · right; right; left
          simpa [basisVec_zero_eq_one (by decide : 1 ≤ 4)] using
            four_eq_of_coords ha0 ha1 ha2 ha3
        · right; right; right; left
          simpa [basisVec_zero_eq_one (by decide : 1 ≤ 4)] using
            four_eq_of_coords ha0 ha1 ha2 ha3
      · have ha3_pm : a₃ = a₁ ∨ a₃ = -a₁ := sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
        rcases ha3_pm with ha3 | ha3
        · have ha1sq : a₁ ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
            rw [ha2, ha3] at hsys1; rw [hsqrt2]
            rcases hsys1 with h | h
            · exfalso; linarith [sq_nonneg a₁]
            · linarith
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha1sq with ha1 | ha1
          · right; right; right; right; left
            rw [four_eq_of_coords ha0 ha1 ha2 (show a₃ = 1 / Real.sqrt 2 by rw [ha3, ha1])]
            simp [smul_add]
          · right; right; right; right; right; left
            rw [four_eq_of_coords ha0 ha1 ha2 (show a₃ = -(1 / Real.sqrt 2) by rw [ha3, ha1])]
            simp [smul_add, neg_smul]
        · have ha1sq : a₁ ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
            rw [ha2, ha3] at hsys1; rw [hsqrt2]
            rcases hsys1 with h | h
            · linarith
            · exfalso; linarith [sq_nonneg a₁]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha1sq with ha1 | ha1
          · right; right; right; right; right; right; left
            rw [four_eq_of_coords ha0 ha1 ha2 (show a₃ = -(1 / Real.sqrt 2) by rw [ha3, ha1])]
            simp [sub_eq_add_neg]
          · right; right; right; right; right; right; right
            rw [four_eq_of_coords ha0 ha1 ha2
              (show a₃ = 1 / Real.sqrt 2 by rw [ha3, ha1, neg_neg])]
            simp [neg_smul, sub_eq_add_neg, add_comm]
    · have ha13id : 2 * a₀ * (a₁ ^ 2 + a₃ ^ 2) = 0 := by linear_combination a₁ * h2 + a₃ * h4
      have ha13 : a₁ ^ 2 + a₃ ^ 2 = 0 :=
        (mul_eq_zero.mp ha13id).resolve_left (mul_ne_zero two_ne_zero ha0)
      have ha1 : a₁ = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg a₁, sq_nonneg a₃])
      have ha3 : a₃ = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg a₁, sq_nonneg a₃])
      rw [ha1, ha3] at h3 hsys1
      have ha2 : a₂ = 0 := (mul_eq_zero.mp (by linarith : a₀ * a₂ = 0)).resolve_left ha0
      rw [ha2] at hsys1
      have ha0sq : a₀ ^ 2 = 1 := by
        rcases hsys1 with h | h
        · linarith
        · exfalso; linarith [sq_nonneg a₀]
      have hb0 : basisVec 4 0 = 1 := basisVec_zero_eq_one (by decide : 1 ≤ 4)
      rcases sq_eq_one_iff.mp ha0sq with ha0_1 | ha0_1
      · left; simpa [hb0] using four_eq_of_coords ha0_1 ha1 ha2 ha3
      · right; left; simpa [hb0] using four_eq_of_coords ha0_1 ha1 ha2 ha3
  · intro hv
    have hmul2 : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by rw [← sq, hsqrt2]
    have hb0 : basisVec 4 0 = 1 := basisVec_zero_eq_one (by decide : 1 ≤ 4)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left; norm_num
    · left; norm_num
    · right; rw [sq, mul_four_basis_table.2.2.1.2.2.1, hb0]
    · right; rw [neg_sq, sq, mul_four_basis_table.2.2.1.2.2.1, hb0]
    · right; rw [smul_add, sq_comb_13_four, hsqrt2, sub_self, zero_smul, add_zero, mul_assoc,
        hmul2]; norm_num
    · right; rw [neg_smul, neg_sq, smul_add, sq_comb_13_four, hsqrt2, sub_self, zero_smul,
        add_zero, mul_assoc, hmul2]; norm_num
    · left; rw [smul_sub, sub_eq_add_neg, ← neg_smul, sq_comb_13_four, neg_sq, hsqrt2, sub_self,
        zero_smul, add_zero, mul_neg, mul_assoc, hmul2]; norm_num
    · left; rw [neg_smul, neg_sq, smul_sub, sub_eq_add_neg, ← neg_smul, sq_comb_13_four, neg_sq,
        hsqrt2, sub_self, zero_smul, add_zero, mul_neg, mul_assoc, hmul2]; norm_num

/-- The 8 solutions to `v ^ 2 = ±1` in `EuclideanAlgebra 4` are pairwise distinct. -/
theorem nodup_sq_eq_one_or_neg_one_four :
    ([1, -1, basisVec 4 2, -basisVec 4 2,
      (1 / Real.sqrt 2) • (basisVec 4 1 + basisVec 4 3),
      -(1 / Real.sqrt 2) • (basisVec 4 1 + basisVec 4 3),
      (1 / Real.sqrt 2) • (basisVec 4 1 - basisVec 4 3),
      -(1 / Real.sqrt 2) • (basisVec 4 1 - basisVec 4 3)] :
      List (EuclideanAlgebra 4)).Nodup := by
  refine List.Nodup.of_map
    (fun v : EuclideanAlgebra 4 ↦ (coord 0 v, coord 1 v, coord 2 v, coord 3 v)) ?_
  have hs : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or, Prod.mk.injEq, coord_one_four, coord_neg, coord_add, coord_sub, coord_smul,
    coord_basisVec, Fin.reduceEq, ↓reduceIte, neg_zero, mul_one, mul_zero, add_zero, zero_add,
    sub_zero, zero_sub, List.nodup_nil, true_and, and_true]
  norm_num only
  simp only [false_and, and_false, true_and, and_true, not_false_eq_true]
  repeat' constructor
  all_goals intro h; linarith

private noncomputable def davR4Vec : Fin 4 → EuclideanAlgebra 4
  | 0 => 1
  | 1 => basisVec 4 2
  | 2 => (1 / Real.sqrt 2) • (basisVec 4 1 + basisVec 4 3)
  | 3 => (1 / Real.sqrt 2) • (basisVec 4 3 - basisVec 4 1)

private lemma linearIndependent_davR4Vec : LinearIndependent ℝ davR4Vec := by
  rw [Fintype.linearIndependent_iff]
  intro c hc m
  have h0 := congrArg (coord 0) hc; have h1 := congrArg (coord 1) hc
  have h2 := congrArg (coord 2) hc; have h3 := congrArg (coord 3) hc
  simp only [Fin.sum_univ_four, davR4Vec, coord_add, coord_sub, coord_smul, coord_zero,
    coord_one_four, coord_basisVec, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero,
    zero_add, sub_zero, zero_sub] at h0 h1 h2 h3
  have hs : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have hdiff : c 2 - c 3 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hs
  have hsum : c 2 + c 3 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hs
  have hc2 : c 2 = 0 := by linarith
  have hc3 : c 3 = 0 := by linarith
  fin_cases m <;> [exact h0; exact h2; exact hc2; exact hc3]

/-- Explicit basis `{v₀, v₁, v₂, v₃}` of `EuclideanAlgebra 4` whose elements satisfy `v_m ^ 2 = ±1`
and reproduce Davenport's multiplication table. -/
@[no_expose] noncomputable def davenportBasisInR4 : Module.Basis (Fin 4) ℝ (EuclideanAlgebra 4) :=
  basisOfLinearIndependentOfCardEqFinrank linearIndependent_davR4Vec
    (by simp [finrank_euclideanAlgebra])

/-- Zeroth basis vector of `davenportBasisInR4`. -/
@[simp] theorem davenportBasisInR4_zero : davenportBasisInR4 0 = 1 := by
  rw [davenportBasisInR4, coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
/-- First basis vector of `davenportBasisInR4`. -/
@[simp] theorem davenportBasisInR4_one : davenportBasisInR4 1 = basisVec 4 2 := by
  rw [davenportBasisInR4, coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
/-- Second basis vector of `davenportBasisInR4`. -/
@[simp] theorem davenportBasisInR4_two :
    davenportBasisInR4 2 = (1 / Real.sqrt 2) • (basisVec 4 1 + basisVec 4 3) := by
  rw [davenportBasisInR4, coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
/-- Third basis vector of `davenportBasisInR4`. -/
@[simp] theorem davenportBasisInR4_three :
    davenportBasisInR4 3 = (1 / Real.sqrt 2) • (basisVec 4 3 - basisVec 4 1) := by
  rw [davenportBasisInR4, coe_basisOfLinearIndependentOfCardEqFinrank]; rfl

/-- Every basis vector of `davenportBasisInR4` satisfies `v ^ 2 = 1 ∨ v ^ 2 = -1`. -/
theorem davenportBasisInR4_sq (m : Fin 4) :
    davenportBasisInR4 m ^ 2 = 1 ∨ davenportBasisInR4 m ^ 2 = -1 := by
  rw [sq_eq_one_or_neg_one_four_iff]
  fin_cases m <;> dsimp only
  · simp
  · simp
  · simp
  · right; right; right; right; right; right; right
    rw [show (⟨3, (by decide : 3 < 4)⟩ : Fin 4) = 3 from rfl, davenportBasisInR4_three]
    change (1 / Real.sqrt 2) • (basisVec 4 3 - basisVec 4 1) =
      -(1 / Real.sqrt 2) • (basisVec 4 1 - basisVec 4 3)
    module

private lemma davW_sq :
    (((1 / Real.sqrt 2) • (davJ - davK)) : DavenportAlgebra) ^ 2 = davI := by
  have h2 : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  calc
    ((1 / Real.sqrt 2) • (davJ - davK)) ^ 2
        = ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) •
            (davJ ^ 2 - (davJ * davK + davK * davJ) + davK ^ 2) := by
          rw [sq, smul_mul_smul_comm]; congr 1; ring
    _ = (1 / 2 : ℝ) • (-1 - (-davI + -davI) + 1) := by
          rw [h2, davJ_sq, davJ_mul_davK, davK_mul_davJ, davK_sq]
    _ = davI := by
          have hsimp : (-1 - (-davI + -davI) + 1 : DavenportAlgebra) = (2 : ℝ) • davI := by
            rw [two_smul]; abel
          rw [hsimp, smul_smul]; norm_num

private lemma davW_pow_four :
    (((1 / Real.sqrt 2) • (davJ - davK)) : DavenportAlgebra) ^ 4 = -1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, davW_sq, davI_sq]

private noncomputable def euclideanFourToDavenport : EuclideanAlgebra 4 →ₐ[ℝ] DavenportAlgebra :=
  evalByGenW ((1 / Real.sqrt 2) • (davJ - davK)) davW_pow_four

private lemma euclideanFourToDavenport_agree (x : EuclideanAlgebra 4) :
    euclideanFourToDavenport x =
      davenportBasisInR4.equiv davenportBasis (Equiv.refl (Fin 4)) x := by
  change euclideanFourToDavenport.toLinearMap x =
    (davenportBasisInR4.equiv davenportBasis (Equiv.refl (Fin 4))).toLinearMap x
  refine LinearMap.congr_fun (davenportBasisInR4.ext fun m ↦ ?_) x
  have h2 : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hw : euclideanFourToDavenport (basisVec 4 1) = (1 / Real.sqrt 2) • (davJ - davK) := by
    simpa [euclideanFourToDavenport, genW_def] using evalByGenW_genW (by decide : 2 ≤ 4)
      ((1 / Real.sqrt 2) • (davJ - davK)) davW_pow_four
  have hw2 : euclideanFourToDavenport (basisVec 4 2) = davI := by
    have hpow : basisVec 4 2 = genW 4 (by decide : 2 ≤ 4) ^ 2 :=
      (genW_pow (by decide : 2 ≤ 4) (by decide : 2 < 4)).symm
    rw [hpow, map_pow, show genW 4 (by decide : 2 ≤ 4) = basisVec 4 1 from rfl, hw, davW_sq]
  have hw3 : euclideanFourToDavenport (basisVec 4 3) = (1 / Real.sqrt 2) • (davJ + davK) := by
    rw [mul_four_basis_table.2.1.2.2.1.symm, map_mul, hw, hw2, smul_mul_assoc, sub_mul,
      davJ_mul_davI, davK_mul_davI, sub_neg_eq_add, add_comm]
  fin_cases m <;> dsimp only
  · rw [show (⟨0, (by decide : 0 < 4)⟩ : Fin 4) = 0 from rfl, LinearEquiv.coe_coe,
      Module.Basis.equiv_apply, Equiv.refl_apply]
    change euclideanFourToDavenport (davenportBasisInR4 0) = davenportBasis 0
    rw [davenportBasisInR4_zero, map_one, davenportBasis_zero]
  · rw [show (⟨1, (by decide : 1 < 4)⟩ : Fin 4) = 1 from rfl, LinearEquiv.coe_coe,
      Module.Basis.equiv_apply, Equiv.refl_apply]
    change euclideanFourToDavenport (davenportBasisInR4 1) = davenportBasis 1
    rw [davenportBasisInR4_one, hw2, davenportBasis_one]
  · rw [show (⟨2, (by decide : 2 < 4)⟩ : Fin 4) = 2 from rfl, LinearEquiv.coe_coe,
      Module.Basis.equiv_apply, Equiv.refl_apply]
    change euclideanFourToDavenport (davenportBasisInR4 2) = davenportBasis 2
    rw [davenportBasisInR4_two, map_smul, map_add, hw, hw3, davenportBasis_two, ← smul_add,
      smul_smul, h2]
    have hsum : davJ - davK + (davJ + davK) = (2 : ℝ) • davJ := by rw [two_smul]; abel
    rw [hsum, smul_smul]; norm_num
  · rw [show (⟨3, (by decide : 3 < 4)⟩ : Fin 4) = 3 from rfl, LinearEquiv.coe_coe,
      Module.Basis.equiv_apply, Equiv.refl_apply]
    change euclideanFourToDavenport (davenportBasisInR4 3) = davenportBasis 3
    rw [davenportBasisInR4_three, map_smul, map_sub, hw, hw3, davenportBasis_three, ← smul_sub,
      smul_smul, h2]
    have hdiff : davJ + davK - (davJ - davK) = (2 : ℝ) • davK := by rw [two_smul]; abel
    rw [hdiff, smul_smul]; norm_num

/-- Explicit `ℝ`-algebra isomorphism `EuclideanAlgebra 4 ≃ₐ[ℝ] DavenportAlgebra` mapping
`davenportBasisInR4 0 ↦ 1`, `davenportBasisInR4 1 ↦ davI`, `davenportBasisInR4 2 ↦ davJ`, and
`davenportBasisInR4 3 ↦ davK`. -/
@[no_expose] noncomputable def euclideanFourAlgEquivDavenport :
    EuclideanAlgebra 4 ≃ₐ[ℝ] DavenportAlgebra :=
  let linEquiv := davenportBasisInR4.equiv davenportBasis (Equiv.refl (Fin 4))
  { euclideanFourToDavenport with
    invFun := linEquiv.symm
    left_inv := fun x ↦ by
      change linEquiv.symm (euclideanFourToDavenport x) = x
      rw [euclideanFourToDavenport_agree, linEquiv.symm_apply_apply]
    right_inv := fun y ↦ by
      change euclideanFourToDavenport (linEquiv.symm y) = y
      rw [euclideanFourToDavenport_agree, linEquiv.apply_symm_apply] }

private lemma euclideanFourAlgEquivDavenport_apply (x : EuclideanAlgebra 4) :
    euclideanFourAlgEquivDavenport x = euclideanFourToDavenport x := by
  rw [euclideanFourAlgEquivDavenport]; rfl

/-- `euclideanFourAlgEquivDavenport` sends `davenportBasisInR4 0` to `1`. -/
theorem euclideanFourAlgEquivDavenport_apply_zero :
    euclideanFourAlgEquivDavenport (davenportBasisInR4 0) = 1 := by
  rw [euclideanFourAlgEquivDavenport_apply, euclideanFourToDavenport_agree,
    Module.Basis.equiv_apply, Equiv.refl_apply, davenportBasis_zero]
/-- `euclideanFourAlgEquivDavenport` sends `davenportBasisInR4 1` to `davI`. -/
theorem euclideanFourAlgEquivDavenport_apply_one :
    euclideanFourAlgEquivDavenport (davenportBasisInR4 1) = davI := by
  rw [euclideanFourAlgEquivDavenport_apply, euclideanFourToDavenport_agree,
    Module.Basis.equiv_apply, Equiv.refl_apply, davenportBasis_one]
/-- `euclideanFourAlgEquivDavenport` sends `davenportBasisInR4 2` to `davJ`. -/
theorem euclideanFourAlgEquivDavenport_apply_two :
    euclideanFourAlgEquivDavenport (davenportBasisInR4 2) = davJ := by
  rw [euclideanFourAlgEquivDavenport_apply, euclideanFourToDavenport_agree,
    Module.Basis.equiv_apply, Equiv.refl_apply, davenportBasis_two]
/-- `euclideanFourAlgEquivDavenport` sends `davenportBasisInR4 3` to `davK`. -/
theorem euclideanFourAlgEquivDavenport_apply_three :
    euclideanFourAlgEquivDavenport (davenportBasisInR4 3) = davK := by
  rw [euclideanFourAlgEquivDavenport_apply, euclideanFourToDavenport_agree,
    Module.Basis.equiv_apply, Equiv.refl_apply, davenportBasis_three]

/-- `EuclideanAlgebra 4` admits an `ℝ`-basis of elements whose squares are `±1` and is
`ℝ`-algebra isomorphic to `DavenportAlgebra`. -/
theorem not_thm_n_eq_four :
    (∃ b : Module.Basis (Fin 4) ℝ (EuclideanAlgebra 4), ∀ m, b m ^ 2 = 1 ∨ b m ^ 2 = -1) ∧
      Nonempty (EuclideanAlgebra 4 ≃ₐ[ℝ] DavenportAlgebra) :=
  ⟨⟨davenportBasisInR4, davenportBasisInR4_sq⟩, ⟨euclideanFourAlgEquivDavenport⟩⟩

end RefutationFour

/-! ### Odd/even classification of the Section 7 conjecture -/

section ConjectureClassification

/-- For every odd `n ≥ 3`, `EuclideanAlgebra n` admits no `ℝ`-basis whose elements all satisfy
`b m ^ 2 = ±1`. -/
theorem not_exists_basis_sq_eq_pm_one_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    ¬ ∃ b : Module.Basis (Fin n) ℝ (EuclideanAlgebra n), ∀ m, b m ^ 2 = 1 ∨ b m ^ 2 = -1 := by
  rintro ⟨b, hb⟩
  have hn2 : 2 ≤ n := by omega
  let φ : EuclideanAlgebra n →ₐ[ℝ] ℝ := evalByGenW (-1 : ℝ) (by rw [hodd.neg_one_pow])
  have hsq_one : ∀ m : Fin n, b m ^ 2 = 1 := by
    intro m; rcases hb m with hm | hm
    · exact hm
    · exfalso
      have hneg := congrArg φ hm; rw [map_pow, map_neg, map_one] at hneg
      linarith [sq_nonneg (φ (b m))]
  let ζ : ℂ := Complex.exp (Complex.I * Real.pi / n)
  have hζ_pow : ζ ^ n = -1 := by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (n : ℂ) * (Complex.I * Real.pi / n) = Real.pi * Complex.I by field_simp [hn0]]
    exact Complex.exp_pi_mul_I
  let ψ : EuclideanAlgebra n →ₐ[ℝ] ℂ := evalByGenW ζ hζ_pow
  have him_basis : ∀ m : Fin n, (ψ (b m)).im = 0 := by
    intro m
    rcases sq_eq_one_iff.mp (show ψ (b m) ^ 2 = 1 by rw [← map_pow, hsq_one m, map_one]) with
      h | h <;> simp [h]
  have him_zero : ∀ x : EuclideanAlgebra n, (ψ x).im = 0 := by
    intro x
    rw [← b.sum_repr x, map_sum]
    simp only [map_smul, Complex.im_sum, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, him_basis, mul_zero, Finset.sum_const_zero]
  have hw := him_zero (genW n hn2); rw [evalByGenW_genW] at hw
  have hζ_im : ζ.im = Real.sin (Real.pi / n) := by
    dsimp only [ζ]
    rw [show Complex.I * Real.pi / n = ((Real.pi / n : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im]
  have hsin_pos : 0 < Real.sin (Real.pi / n) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by positivity))
      (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < n)))
  linarith

private noncomputable def evenTheta (k : ℕ) (j : Fin k) : ℝ :=
  (2 * (j : ℝ) + 1) * Real.pi / (2 * (k : ℝ))

private noncomputable def evenZeta (k : ℕ) (j : Fin k) : ℂ :=
  Complex.exp (evenTheta k j * Complex.I)

private lemma evenTheta_pos {k : ℕ} (hk : 1 ≤ k) (j : Fin k) : 0 < evenTheta k j := by
  dsimp only [evenTheta]; positivity

private lemma evenTheta_lt_pi {k : ℕ} (hk : 1 ≤ k) (j : Fin k) : evenTheta k j < Real.pi := by
  dsimp only [evenTheta]
  have hjk : (2 * (j : ℝ) + 1) < 2 * (k : ℝ) := by
    have hj := j.isLt; exact_mod_cast (by omega : 2 * j.1 + 1 < 2 * k)
  rw [mul_div_right_comm]
  exact mul_lt_of_lt_one_left Real.pi_pos ((div_lt_one (by positivity : (0 : ℝ) < 2 * k)).mpr hjk)

private lemma evenTheta_strictMono (k : ℕ) : StrictMono (evenTheta k) := by
  intro i j hij; dsimp only [evenTheta]
  rcases eq_or_ne k 0 with rfl | hk
  · exact Fin.elim0 i
  · apply div_lt_div_of_pos_right _ (by positivity)
    apply mul_lt_mul_of_pos_right _ Real.pi_pos
    have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij; linarith

private lemma evenZeta_pow {k : ℕ} (hk : 1 ≤ k) (j : Fin k) : evenZeta k j ^ (2 * k) = -1 := by
  dsimp only [evenZeta, evenTheta]; rw [← Complex.exp_nat_mul]
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : ((2 * k : ℕ) : ℂ) *
      (((2 * (j : ℝ) + 1) * Real.pi / (2 * (k : ℝ)) : ℝ) * Complex.I) =
      Real.pi * Complex.I + ((j : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp [hk0]; ring
  rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I,
    Complex.exp_two_pi_mul_I, one_pow, mul_one]

private lemma evenZeta_injective {k : ℕ} (hk : 1 ≤ k) : Function.Injective (evenZeta k) := by
  intro i j hij
  have hre := congrArg Complex.re hij
  simp only [evenZeta, Complex.exp_ofReal_mul_I_re] at hre
  exact (evenTheta_strictMono k).injective (Real.strictAntiOn_cos.injOn
    ⟨(evenTheta_pos hk i).le, (evenTheta_lt_pi hk i).le⟩
    ⟨(evenTheta_pos hk j).le, (evenTheta_lt_pi hk j).le⟩ hre)

private lemma evenZeta_ne_star {k : ℕ} (hk : 1 ≤ k) (i j : Fin k) :
    evenZeta k i ≠ star (evenZeta k j) := by
  intro h; have him := congrArg Complex.im h
  simp only [evenZeta, Complex.star_def, Complex.conj_im, Complex.exp_ofReal_mul_I_im] at him
  linarith [Real.sin_pos_of_pos_of_lt_pi (evenTheta_pos hk i) (evenTheta_lt_pi hk i),
    Real.sin_pos_of_pos_of_lt_pi (evenTheta_pos hk j) (evenTheta_lt_pi hk j)]

/-- Explicit `ℝ`-algebra isomorphism `EuclideanAlgebra (2 * k) ≃ₐ[ℝ] (Fin k → ℂ)` for every
`k : ℕ`. -/
@[no_expose] noncomputable def evenAlgEquivComplexPi (k : ℕ) :
    EuclideanAlgebra (2 * k) ≃ₐ[ℝ] (Fin k → ℂ) :=
  if hk0 : k = 0 then
    { toFun := 0, invFun := 0
      left_inv := fun _ ↦ by subst hk0; exact toEuclidean_injective 0 (Subsingleton.elim _ _)
      right_inv := fun _ ↦ by subst hk0; exact Subsingleton.elim _ _
      map_mul' := fun _ _ ↦ by subst hk0; exact Subsingleton.elim _ _
      map_add' := fun _ _ ↦ by subst hk0; exact Subsingleton.elim _ _
      commutes' := fun _ ↦ by subst hk0; exact Subsingleton.elim _ _ }
  else
    have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hn2 : 2 ≤ 2 * k := by omega
    let Φ : EuclideanAlgebra (2 * k) →ₐ[ℝ] (Fin k → ℂ) :=
      evalByGenW (evenZeta k) (funext fun j ↦ evenZeta_pow hk j)
    have hinj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]; intro x hx
      let p : Polynomial ℝ := ∑ m : Fin (2 * k), Polynomial.C (coord m x) * Polynomial.X ^ (m : ℕ)
      have hp_eval : ∀ z : ℂ, Polynomial.eval₂ (algebraMap ℝ ℂ) z p =
          ∑ m : Fin (2 * k), (coord m x : ℂ) * z ^ (m : ℕ) := fun z ↦ by
        change Polynomial.eval₂RingHom (algebraMap ℝ ℂ) z p = _
        simp only [p, map_sum, map_mul, map_pow, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_C, Polynomial.eval₂_X, Complex.coe_algebraMap]
      have hp_zeta : ∀ j : Fin k, Polynomial.eval₂ (algebraMap ℝ ℂ) (evenZeta k j) p = 0 := by
        intro j; have hxj := congrFun hx j; rw [evalByGenW_apply hn2] at hxj
        simpa [hp_eval, Complex.real_smul] using hxj
      have hp_star : ∀ j : Fin k,
          Polynomial.eval₂ (algebraMap ℝ ℂ) (star (evenZeta k j)) p = 0 := by
        intro j
        have hconj : Polynomial.eval₂ (algebraMap ℝ ℂ) (star (evenZeta k j)) p =
            star (Polynomial.eval₂ (algebraMap ℝ ℂ) (evenZeta k j) p) := by
          rw [hp_eval, hp_eval, star_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [star_mul, star_pow, Complex.star_def, Complex.conj_ofReal, mul_comm]
        rw [hconj, hp_zeta j, star_zero]
      have hp0 : p = 0 := by
        by_contra hpne
        let Z₁ : Finset ℂ := Finset.univ.image (evenZeta k)
        let Z₂ : Finset ℂ := Finset.univ.image (star ∘ evenZeta k)
        have hZ1 : Z₁.card = k := by
          rw [Finset.card_image_of_injective _ (evenZeta_injective hk), Finset.card_fin]
        have hZ2 : Z₂.card = k := by
          rw [Finset.card_image_of_injective _ (star_injective.comp (evenZeta_injective hk)),
            Finset.card_fin]
        have hdisj : Disjoint Z₁ Z₂ := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
          rw [Finset.mem_image] at hz1 hz2
          obtain ⟨i, _, rfl⟩ := hz1; obtain ⟨j, _, hj⟩ := hz2
          exact evenZeta_ne_star hk i j hj.symm
        let Z : Finset ℂ := Z₁ ∪ Z₂
        have hZcard : Z.card = 2 * k := by
          rw [Finset.card_union_of_disjoint hdisj, hZ1, hZ2, two_mul]
        have hsub : Z ⊆ (p.map (algebraMap ℝ ℂ)).roots.toFinset := by
          intro z hz
          rw [Multiset.mem_toFinset, Polynomial.mem_roots_map_of_injective
            (FaithfulSMul.algebraMap_injective ℝ ℂ) hpne]
          rcases Finset.mem_union.mp hz with hz1 | hz2
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz1; exact hp_zeta j
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz2; exact hp_star j
        have hdeg : p.natDegree ≤ 2 * k - 1 :=
          Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ ↦
            (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := m.isLt; omega)
        have hle : Z.card ≤ p.natDegree :=
          (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
            ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le))
        omega
      apply toEuclidean_injective; ext m
      change coord m x = 0
      have hc : p.coeff (m : ℕ) = coord m x := by
        change (Polynomial.lcoeff ℝ (m : ℕ)) p = coord m x
        rw [map_sum, Finset.sum_eq_single m]
        · simp
        · intro m' _ hm'
          simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
          split_ifs with h
          · exact absurd (Fin.ext h.symm) hm'
          · rfl
        · exact fun hm ↦ absurd (Finset.mem_univ _) hm
      rw [← hc, hp0, Polynomial.coeff_zero]
    have hfinrank : Module.finrank ℝ (EuclideanAlgebra (2 * k)) =
        Module.finrank ℝ (Fin k → ℂ) := by
      rw [finrank_euclideanAlgebra, Module.finrank_pi_fintype, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, Complex.finrank_real_complex, smul_eq_mul, mul_comm]
    AlgEquiv.ofBijective Φ
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp
        (show Function.Injective Φ.toLinearMap from hinj)⟩

private def pmOneReal (k : ℕ) (j t : Fin k) : ℝ :=
  if j.1 ≠ 0 ∧ t = j then -1 else 1

private lemma linearIndependent_pmOneReal {k : ℕ} (hk : 1 ≤ k) :
    LinearIndependent ℝ (pmOneReal k) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have h0 := congrFun hc ⟨0, hk⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, pmOneReal] at h0
  have hsum0 : ∑ i : Fin k, c i = 0 := by
    simpa [show ∀ i : Fin k, ¬(i.1 ≠ 0 ∧ (⟨0, hk⟩ : Fin k) = i) from fun i h ↦
      h.1 (congrArg Fin.val h.2.symm)] using h0
  have hpos : ∀ i : Fin k, i.1 ≠ 0 → c i = 0 := by
    intro i hi_val
    have hti := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, pmOneReal] at hti
    have hdiff : ∑ m : Fin k, (c m * (if m.1 ≠ 0 ∧ i = m then (-1 : ℝ) else 1) - c m) = 0 := by
      rw [Finset.sum_sub_distrib]; linarith
    rw [Finset.sum_eq_single i] at hdiff
    · simp only [hi_val, ne_eq, not_false_eq_true, true_and, ↓reduceIte] at hdiff; linarith
    · intro m _ hm; simp [show ¬(m.1 ≠ 0 ∧ i = m) from fun h ↦ hm h.2.symm]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  by_cases hj0 : j.1 = 0
  · have h0_val : c ⟨0, hk⟩ = 0 := by
      rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ ⟨0, hk⟩)] at hsum0
      have herase : ∑ i ∈ Finset.univ.erase ⟨0, hk⟩, c i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ hpos i fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      linarith
    rwa [show j = ⟨0, hk⟩ from Fin.ext hj0]
  · exact hpos j hj0

private noncomputable def pmOneComplexVec (k : ℕ) : Fin k ⊕ Fin k → (Fin k → ℂ)
  | Sum.inl j => fun t ↦ (pmOneReal k j t : ℂ)
  | Sum.inr j => fun t ↦ (pmOneReal k j t : ℂ) * Complex.I

private lemma linearIndependent_pmOneComplexVec {k : ℕ} (hk : 1 ≤ k) :
    LinearIndependent ℝ (pmOneComplexVec k) := by
  rw [Fintype.linearIndependent_iff]; intro c hc m
  have hre : ∑ j : Fin k, c (Sum.inl j) • pmOneReal k j = 0 := by
    ext t; have ht := congrArg Complex.re (congrFun hc t)
    simp only [Finset.sum_apply, Fintype.sum_sum_type, Pi.smul_apply, Complex.real_smul,
      pmOneComplexVec, Pi.zero_apply, Complex.zero_re] at ht
    simpa [smul_eq_mul] using ht
  have him : ∑ j : Fin k, c (Sum.inr j) • pmOneReal k j = 0 := by
    ext t; have ht := congrArg Complex.im (congrFun hc t)
    simp only [Finset.sum_apply, Fintype.sum_sum_type, Pi.smul_apply, Complex.real_smul,
      pmOneComplexVec, Pi.zero_apply, Complex.zero_im] at ht
    simpa [smul_eq_mul] using ht
  rcases m with j | j
  · exact Fintype.linearIndependent_iff.mp (linearIndependent_pmOneReal hk) _ hre j
  · exact Fintype.linearIndependent_iff.mp (linearIndependent_pmOneReal hk) _ him j

/-- For every even dimension `n = 2 * k` (`1 ≤ k`), `EuclideanAlgebra (2 * k)` admits an `ℝ`-basis
whose elements all satisfy `b m ^ 2 = ±1`. -/
theorem exists_basis_sq_eq_pm_one_of_even {k : ℕ} (hk : 1 ≤ k) :
    ∃ b : Module.Basis (Fin (2 * k)) ℝ (EuclideanAlgebra (2 * k)),
      ∀ m, b m ^ 2 = 1 ∨ b m ^ 2 = -1 := by
  have hfinrank : Fintype.card (Fin k ⊕ Fin k) = Module.finrank ℝ (Fin k → ℂ) := by
    rw [Fintype.card_sum, Fintype.card_fin, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, Complex.finrank_real_complex, smul_eq_mul, mul_comm,
      two_mul]
  let bPiSum : Module.Basis (Fin k ⊕ Fin k) ℝ (Fin k → ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank' (pmOneComplexVec k)
      (linearIndependent_pmOneComplexVec hk) hfinrank
  let eIdx : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
    finSumFinEquiv.trans (finCongr (by omega : k + k = 2 * k))
  let b : Module.Basis (Fin (2 * k)) ℝ (EuclideanAlgebra (2 * k)) :=
    (bPiSum.reindex eIdx).map (evenAlgEquivComplexPi k).symm.toLinearEquiv
  refine ⟨b, fun m ↦ ?_⟩
  have hsq : bPiSum (eIdx.symm m) ^ 2 = 1 ∨ bPiSum (eIdx.symm m) ^ 2 = -1 := by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank']
    cases eIdx.symm m with
    | inl j =>
      left; ext t
      simp only [pmOneComplexVec, Pi.pow_apply, Pi.one_apply, pmOneReal]; split_ifs <;> norm_num
    | inr j =>
      right; ext t
      simp only [pmOneComplexVec, Pi.pow_apply, Pi.neg_apply, Pi.one_apply, pmOneReal]
      split_ifs <;> simp
  have hb_eq : b m = (evenAlgEquivComplexPi k).symm (bPiSum (eIdx.symm m)) := by simp [b]
  rcases hsq with h | h
  · left; rw [hb_eq, ← map_pow, h, map_one]
  · right; rw [hb_eq, ← map_pow, h, map_neg, map_one]

end ConjectureClassification

end EuclideanAlgebra

end Papers.arxiv_2107_04896
