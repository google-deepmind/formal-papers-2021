module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamar Chidiac, Winfried Hochstättler,
   "Independent Hyperplanes in Oriented Paving Matroids", arXiv:2101.12290v1,
   https://arxiv.org/abs/2101.12290. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Representable
public import Papers.arxiv_2101_12290.MainTheorem


/-!
# Euclidean Unit-Cube Counterexample at `(n, r) = (8, 4)` (`arXiv:2101.12290v1` §2)

This module constructs the Euclidean unit-cube matroid `unitCubeMatroid` on `{0, 1}³ ⊂ ℝ³`
(`8` elements, rank `4`) as a verified counterexample proving that Section 2's unguarded
specialization $f(8, 4) = 336 / 39 \cong 8.6$ of Theorem 2 fails below $n \ge 5 + r$,
while attaining equality (`168 = 168`) in the Kelly–Moser $n \ge 4 + r$ bound
`oriented_paving_kelly_moser_nat_bound`.

## Axioms

All results in this module are proved purely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source correspondence

In `Independent_hyperplanes_in_oriented_paving_matroids.tex`,
Section 2 (lines 230–235, Theorem 2; documented in
`README.md#formalization-notes` Item 2):

- `unitCubePoints`, `unitCubeMatroid`, `unitCubeMatroid_isRepresentableOver_real`,
  `unitCubeMatroid_isOrientable`, `unitCubeMatroid_ncard_ground`, `unitCubeMatroid_rank`,
  `unitCubeMatroid_isPaving`, `unitCubeMatroid_simple`, `unitCubeMatroid_ncard_indepHyperplane`,
  `unitCubeMatroid_violates_f84`, `unitCubeMatroid_kellyMoser_eq`.
-/

public section

open Set Matroid Submodule

namespace Papers.arxiv_2101_12290

/-! ### Euclidean Unit-Cube Counterexample at `(n, r) = (8, 4)` (`unitCubeMatroid`) -/

section UnitCubeCounterexample

private def unitCubeInt : Fin 8 → (Fin 4 → ℤ)
  | 0 => ![0, 0, 1, 1]
  | 1 => ![1, 0, 1, 1]
  | 2 => ![1, 0, 0, 1]
  | 3 => ![0, 0, 0, 1]
  | 4 => ![0, 1, 1, 1]
  | 5 => ![1, 1, 1, 1]
  | 6 => ![1, 1, 0, 1]
  | 7 => ![0, 1, 0, 1]

/-- Homogeneous real coordinates `{0, 1}³ × {1} ⊂ ℝ⁴` for the `8` vertices of the Euclidean unit
cube in `ℝ³` (ordered in `1`-to-`1` correspondence with Figure 3's `ag32CubeVec`). -/
noncomputable def unitCubePoints : Fin 8 → (Fin 4 → ℝ)
  | 0 => ![0, 0, 1, 1]
  | 1 => ![1, 0, 1, 1]
  | 2 => ![1, 0, 0, 1]
  | 3 => ![0, 0, 0, 1]
  | 4 => ![0, 1, 1, 1]
  | 5 => ![1, 1, 1, 1]
  | 6 => ![1, 1, 0, 1]
  | 7 => ![0, 1, 0, 1]

/-- Unfolded definition of `unitCubePoints`. -/
theorem unitCubePoints_def :
    unitCubePoints = fun i : Fin 8 ↦ match i with
      | 0 => ![0, 0, 1, 1]
      | 1 => ![1, 0, 1, 1]
      | 2 => ![1, 0, 0, 1]
      | 3 => ![0, 0, 0, 1]
      | 4 => ![0, 1, 1, 1]
      | 5 => ![1, 1, 1, 1]
      | 6 => ![1, 1, 0, 1]
      | 7 => ![0, 1, 0, 1] := by rfl

private lemma unitCubePoints_eq_cast (i : Fin 8) (j : Fin 4) :
    unitCubePoints i j = (unitCubeInt i j : ℝ) := by
  fin_cases i <;> fin_cases j <;> norm_num [unitCubePoints, unitCubeInt]

@[simp]
private lemma unitCubePoints_last (i : Fin 8) : unitCubePoints i 3 = 1 := by
  fin_cases i <;> rfl

private lemma unitCubePoints_zero_or_one (i : Fin 8) (j : Fin 4) :
    unitCubePoints i j = 0 ∨ unitCubePoints i j = 1 := by
  fin_cases i <;> fin_cases j <;> simp [unitCubePoints]

private lemma unitCubePoints_injective : Function.Injective unitCubePoints := by
  intro i j hij
  have hint : unitCubeInt i = unitCubeInt j := funext fun k ↦ by
    have hk := congr_fun hij k
    rw [unitCubePoints_eq_cast, unitCubePoints_eq_cast] at hk
    exact Int.cast_inj.mp hk
  fin_cases i <;> fin_cases j <;> revert hint <;> decide

/-- The real vector matroid of the `8` vertices `{0, 1}³ ⊂ ℝ³` of the Euclidean unit cube. -/
noncomputable def unitCubeMatroid : Matroid (Fin 8) :=
  Matroid.vectorMatroid ℝ unitCubePoints Set.univ

/-- Unfolded definition of `unitCubeMatroid`. -/
theorem unitCubeMatroid_def :
    unitCubeMatroid = Matroid.vectorMatroid ℝ unitCubePoints Set.univ := by rfl

/-- Ground set of `unitCubeMatroid`. -/
@[simp]
theorem unitCubeMatroid_ground : unitCubeMatroid.E = Set.univ := by rfl

/-- Finiteness of `unitCubeMatroid`. -/
instance instFiniteUnitCubeMatroid : unitCubeMatroid.Finite := ⟨Set.finite_univ⟩

/-- `unitCubeMatroid` is representable over `ℝ`. -/
theorem unitCubeMatroid_isRepresentableOver_real : unitCubeMatroid.IsRepresentableOver ℝ :=
  Matroid.IsRepresentableOver.of_vectorMatroid unitCubeMatroid_def

/-- `unitCubeMatroid` is orientable (as a real-representable matroid). -/
theorem unitCubeMatroid_isOrientable : unitCubeMatroid.IsOrientable :=
  unitCubeMatroid_isRepresentableOver_real.isOrientable

/-- Ground-set cardinality of `unitCubeMatroid`. -/
theorem unitCubeMatroid_ncard_ground : unitCubeMatroid.E.ncard = 8 := by
  rw [unitCubeMatroid_ground, ncard_univ, Nat.card_fin]

private def unitCubeIndepNormal : Finset (Fin 8) → (Fin 4 → ℤ)
  | s =>
    if s = {0, 2, 5} then ![1, -1, 1, -1]
    else if s = {0, 2, 7} then ![-1, -1, -1, 1]
    else if s = {0, 5, 7} then ![-1, 1, 1, -1]
    else if s = {2, 5, 7} then ![1, 1, -1, -1]
    else if s = {1, 3, 4} then ![1, 1, -1, 0]
    else if s = {1, 3, 6} then ![1, -1, -1, 0]
    else if s = {1, 4, 6} then ![1, 1, 1, -2]
    else ![1, -1, 1, 0]

private lemma unitCubeMatroid_indep_of_ncard_le_three {I : Set (Fin 8)} (hI : I.ncard ≤ 3) :
    unitCubeMatroid.Indep I := by
  classical
  rw [unitCubeMatroid_def, Matroid.vectorMatroid_indep_iff, and_iff_right (subset_univ I)]
  let _ : Fintype I := Fintype.ofFinite I
  have hcard : Fintype.card I ≤ 3 := by
    rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  by_contra hci
  have hne_exists : ∃ j : I, j ≠ i ∧ c j ≠ 0 := by
    by_contra hall0; push Not at hall0
    have hsum1 : ∑ x : I, c x • unitCubePoints x.1 = c i • unitCubePoints i.1 :=
      Finset.sum_eq_single i (fun j _ hji ↦ by rw [hall0 j hji, zero_smul]) (by simp)
    have h3 := congr_fun (hsum1.symm.trans hc) 3
    simp [hci] at h3
  obtain ⟨j, hji, hcj⟩ := hne_exists
  by_cases hex3 : ∃ m : I, m ≠ i ∧ m ≠ j ∧ c m ≠ 0
  · obtain ⟨m, hmi, hmj, _⟩ := hex3
    have huniv : (Finset.univ : Finset I) = {i, j, m} := by
      symm
      refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
      rw [Finset.card_insert_of_notMem (by simp [hji.symm, hmi.symm]),
        Finset.card_insert_of_notMem (by simp [hmj.symm]), Finset.card_singleton]
      exact hcard
    have hsum3 : c i • unitCubePoints i.1 + c j • unitCubePoints j.1 +
        c m • unitCubePoints m.1 = 0 := by
      rw [← hc, huniv, Finset.sum_insert (by simp [hji.symm, hmi.symm]),
        Finset.sum_insert (by simp [hmj.symm]), Finset.sum_singleton, add_assoc]
    have hlast : c i + c j + c m = 0 := by simpa [add_assoc] using congr_fun hsum3 3
    have hij_ne : unitCubePoints i.1 ≠ unitCubePoints j.1 :=
      fun heq ↦ hji (Subtype.ext (unitCubePoints_injective heq).symm)
    obtain ⟨k, hk⟩ : ∃ k : Fin 4, unitCubePoints i.1 k ≠ unitCubePoints j.1 k := by
      by_contra hall; push Not at hall; exact hij_ne (funext hall)
    have hcoord := congr_fun hsum3 k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
    rcases unitCubePoints_zero_or_one i.1 k with hi0 | hi1 <;>
      rcases unitCubePoints_zero_or_one j.1 k with hj0 | hj1 <;>
      rcases unitCubePoints_zero_or_one m.1 k with hm0 | hm1
    · exact hk (hi0.trans hj0.symm)
    · exact hk (hi0.trans hj0.symm)
    · rw [hi0, hj1, hm0] at hcoord; exact hcj (by linarith)
    · rw [hi0, hj1, hm1] at hcoord; exact hci (by linarith)
    · rw [hi1, hj0, hm0] at hcoord; exact hci (by linarith)
    · rw [hi1, hj0, hm1] at hcoord; exact hcj (by linarith)
    · exact hk (hi1.trans hj1.symm)
    · exact hk (hi1.trans hj1.symm)
  · push Not at hex3
    have hsum2 : ∑ x : I, c x • unitCubePoints x.1 =
        c i • unitCubePoints i.1 + c j • unitCubePoints j.1 := by
      rw [← Finset.sum_subset (s₁ := {i, j}) (Finset.subset_univ _), Finset.sum_pair hji.symm]
      intro m _ hm; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      rw [hex3 m hm.1 hm.2, zero_smul]
    have h2 : c i • unitCubePoints i.1 + c j • unitCubePoints j.1 = 0 := hsum2.symm.trans hc
    have hlast : c i + c j = 0 := by simpa using congr_fun h2 3
    have hcj' : c j = -c i := eq_neg_of_add_eq_zero_right hlast
    have heq : unitCubePoints i.1 = unitCubePoints j.1 := funext fun k ↦ by
      have hk := congr_fun h2 k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hcj'] at hk
      have hmul : c i * (unitCubePoints i.1 k - unitCubePoints j.1 k) = 0 := by
        linear_combination hk
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hci)
    exact hji (Subtype.ext (unitCubePoints_injective heq).symm)

private lemma unitCubeMatroid_indep_four_of_normal {a b c d : Fin 8}
    (hd : d ∉ ({a, b, c} : Finset (Fin 8)))
    (n : Fin 4 → ℤ)
    (ha : ∑ k : Fin 4, n k * unitCubeInt a k = 0)
    (hb : ∑ k : Fin 4, n k * unitCubeInt b k = 0)
    (hc : ∑ k : Fin 4, n k * unitCubeInt c k = 0)
    (hd_nz : ∑ k : Fin 4, n k * unitCubeInt d k ≠ 0) :
    unitCubeMatroid.Indep ({a, b, c, d} : Set (Fin 8)) := by
  have hind3 : unitCubeMatroid.Indep ({a, b, c} : Set (Fin 8)) := by
    have hle : ({a, b, c} : Set (Fin 8)).ncard ≤ 3 :=
      (ncard_insert_le _ _).trans (Nat.succ_le_succ ((ncard_insert_le _ _).trans
        (Nat.succ_le_succ (by rw [ncard_singleton]))))
    exact unitCubeMatroid_indep_of_ncard_le_three hle
  have hd_not : d ∉ ({a, b, c} : Set (Fin 8)) := by simpa using hd
  have hd_ncl : d ∉ unitCubeMatroid.closure ({a, b, c} : Set (Fin 8)) := by
    rw [unitCubeMatroid_def, Matroid.mem_vectorMatroid_closure_iff, inter_univ]
    rintro ⟨_, hmem⟩
    let φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ ∑ k : Fin 4, (n k : ℝ) * v k
        map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r v ↦ by simp [mul_left_comm, Finset.mul_sum] }
    have hker : ∀ x ∈ unitCubePoints '' ({a, b, c} : Set (Fin 8)), φ x = 0 := by
      rintro _ ⟨x, hxa | hxb | hxc, rfl⟩
      · rw [show x = a from hxa]
        have hcast : ((∑ k : Fin 4, n k * unitCubeInt a k : ℤ) : ℝ) = 0 := by exact_mod_cast ha
        simpa [φ, unitCubePoints_eq_cast] using hcast
      · rw [show x = b from hxb]
        have hcast : ((∑ k : Fin 4, n k * unitCubeInt b k : ℤ) : ℝ) = 0 := by exact_mod_cast hb
        simpa [φ, unitCubePoints_eq_cast] using hcast
      · rw [show x = c from hxc]
        have hcast : ((∑ k : Fin 4, n k * unitCubeInt c k : ℤ) : ℝ) = 0 := by exact_mod_cast hc
        simpa [φ, unitCubePoints_eq_cast] using hcast
    have hφd : φ (unitCubePoints d) = 0 :=
      Submodule.span_induction (p := fun w _ ↦ φ w = 0) (fun w hw ↦ hker w hw)
        (map_zero φ) (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
        (fun r x _ hx ↦ by rw [map_smul, hx, smul_zero]) hmem
    have hφd_int : ((∑ k : Fin 4, n k * unitCubeInt d k : ℤ) : ℝ) = 0 := by
      push_cast
      simpa [φ, unitCubePoints_eq_cast] using hφd
    exact hd_nz (Int.cast_eq_zero.mp hφd_int)
  have hins : unitCubeMatroid.Indep (insert d ({a, b, c} : Set (Fin 8))) :=
    (hind3.notMem_closure_iff_of_notMem hd_not
      (unitCubeMatroid_ground.symm ▸ mem_univ d)).mp hd_ncl
  refine hins.subset fun x hx ↦ ?_
  rcases hx with rfl | rfl | rfl | rfl <;> simp

/-- `unitCubeMatroid` has rank `4`. -/
theorem unitCubeMatroid_rank : unitCubeMatroid.rank = 4 := by
  have hle : unitCubeMatroid.rank ≤ 4 := by
    rw [unitCubeMatroid_def, Matroid.vectorMatroid_rank_eq_finrank]
    exact (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)
  have hind3 : unitCubeMatroid.Indep ({0, 2, 5} : Set (Fin 8)) :=
    unitCubeMatroid_indep_of_ncard_le_three (by
      rw [ncard_insert_of_notMem (by decide), ncard_insert_of_notMem (by decide), ncard_singleton])
  have hnot_cl : (7 : Fin 8) ∉ unitCubeMatroid.closure ({0, 2, 5} : Set (Fin 8)) := by
    rw [unitCubeMatroid_def, Matroid.mem_vectorMatroid_closure_iff, inter_univ]
    rintro ⟨_, hmem⟩
    let φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ v 0 - v 1 + v 2 - v 3
        map_add' := fun u v ↦ by dsimp; ring
        map_smul' := fun r v ↦ by dsimp; ring }
    have hφ7 : φ (unitCubePoints 7) = 0 :=
      Submodule.span_induction (p := fun w _ ↦ φ w = 0)
        (by rintro _ ⟨x, rfl | rfl | rfl, rfl⟩ <;> norm_num [φ, unitCubePoints])
        (map_zero φ) (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
        (fun r x _ hx ↦ by rw [map_smul, hx, smul_zero]) hmem
    norm_num [φ, unitCubePoints] at hφ7
  have hind4 : unitCubeMatroid.Indep (insert (7 : Fin 8) ({0, 2, 5} : Set (Fin 8))) :=
    (hind3.notMem_closure_iff_of_notMem (by decide)
      (unitCubeMatroid_ground.symm ▸ mem_univ 7)).mp hnot_cl
  have hge : 4 ≤ unitCubeMatroid.rank := by
    have hcard : (insert (7 : Fin 8) ({0, 2, 5} : Set (Fin 8))).ncard = 4 := by
      rw [ncard_insert_of_notMem (by decide), ncard_insert_of_notMem (by decide),
        ncard_insert_of_notMem (by decide), ncard_singleton]
    rw [← hcard, ← hind4.rk_eq_ncard]
    exact unitCubeMatroid.rk_le_rank _
  omega

/-- **Paving Property of `unitCubeMatroid`**: no `3` vertices of `{0, 1}³ ⊂ ℝ³` are collinear, so
every subset of size `< 4` is linearly independent over `ℝ`. -/
theorem unitCubeMatroid_isPaving : unitCubeMatroid.IsPaving := by
  rw [Matroid.isPaving_iff_forall_indep]
  intro I _ hlt
  rw [← unitCubeMatroid.cast_rank_eq, unitCubeMatroid_rank,
    ← (Set.toFinite I).cast_ncard_eq] at hlt
  have hnat : I.ncard < 4 := Nat.cast_lt.mp hlt
  exact unitCubeMatroid_indep_of_ncard_le_three (by omega)

/-- `unitCubeMatroid` is simple. -/
theorem unitCubeMatroid_simple : unitCubeMatroid.Simple :=
  unitCubeMatroid_isPaving.simple_of_three_le_rank (by rw [unitCubeMatroid_rank]; omega)

private def unitCubeIndepPlanes : Finset (Finset (Fin 8)) :=
  { {0, 2, 5}, {0, 2, 7}, {0, 5, 7}, {2, 5, 7},
    {1, 3, 4}, {1, 3, 6}, {1, 4, 6}, {3, 4, 6} }

private lemma finset_card_three_eq_unit {S : Finset (Fin 8)} (h : S.card = 3) :
    ∃ a b c : Fin 8, a < b ∧ b < c ∧ S = {a, b, c} := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h
  rcases lt_trichotomy a b with hab' | rfl | hba'
  · rcases lt_trichotomy b c with hbc' | rfl | hcb'
    · exact ⟨a, b, c, hab', hbc', rfl⟩
    · exact absurd rfl hbc
    · rcases lt_trichotomy a c with hac' | rfl | hca'
      · refine ⟨a, c, b, hac', hcb', ?_⟩
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · exact absurd rfl hac
      · refine ⟨c, a, b, hca', hab', ?_⟩
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · exact absurd rfl hab
  · rcases lt_trichotomy a c with hac' | rfl | hca'
    · refine ⟨b, a, c, hba', hac', ?_⟩
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · exact absurd rfl hac
    · rcases lt_trichotomy b c with hbc' | rfl | hcb'
      · refine ⟨b, c, a, hbc', hca', ?_⟩
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · exact absurd rfl hbc
      · refine ⟨c, b, a, hcb', hba', ?_⟩
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- **Independent Hyperplanes of `unitCubeMatroid` (`README.md#formalization-notes` Item 2)**:
`unitCubeMatroid` has
exactly `8` independent hyperplanes (the `4 + 4` triangular faces of the two inscribed regular
tetrahedra `{0, 2, 5, 7}` and `{1, 3, 4, 6}`). -/
theorem unitCubeMatroid_ncard_indepHyperplane :
    {H : Set (Fin 8) | IsIndepHyperplane unitCubeMatroid H}.ncard = 8 := by
  have hfaces_norm : ∀ T ∈ unitCubeIndepPlanes, T.card = 3 ∧
      (∀ x ∈ T, ∑ k : Fin 4, unitCubeIndepNormal T k * unitCubeInt x k = 0) ∧
      (∀ d : Fin 8, d ∉ T → ∑ k : Fin 4, unitCubeIndepNormal T k * unitCubeInt d k ≠ 0) := by
    intro T hT
    simp only [unitCubeIndepPlanes, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hnonfaces_dep : ∀ a : Fin 8, ∀ b : Fin 8, ∀ c : Fin 8, a < b → b < c →
      ({a, b, c} : Finset (Fin 8)) ∉ unitCubeIndepPlanes →
      ∃ d : Fin 8, d ∉ ({a, b, c} : Finset (Fin 8)) ∧
        ((∀ k : Fin 4, unitCubeInt d k = unitCubeInt a k + unitCubeInt b k - unitCubeInt c k) ∨
         (∀ k : Fin 4, unitCubeInt d k = unitCubeInt a k + unitCubeInt c k - unitCubeInt b k) ∨
         (∀ k : Fin 4, unitCubeInt d k = unitCubeInt b k + unitCubeInt c k - unitCubeInt a k)) := by
    intro a; fin_cases a <;> decide
  have heq : {H : Set (Fin 8) | IsIndepHyperplane unitCubeMatroid H} =
      ((fun T : Finset (Fin 8) ↦ (T : Set (Fin 8))) ''
        (unitCubeIndepPlanes : Set (Finset (Fin 8)))) := by
    ext H
    simp only [mem_ofPred_eq, mem_image, Finset.mem_coe]
    constructor
    · intro hH
      have hcard3 : H.ncard = 3 := by
        rw [(isIndepHyperplane_iff_ncard_eq_rank_sub_one hH.isHyperplane).mp hH,
          unitCubeMatroid_rank]
      let T : Finset (Fin 8) := (Set.toFinite H).toFinset
      have hTcard : T.card = 3 := (ncard_eq_toFinset_card H (Set.toFinite H)).symm.trans hcard3
      obtain ⟨a, b, c, hab, hbc, hT_eq⟩ := finset_card_three_eq_unit hTcard
      have hTH : (T : Set (Fin 8)) = H := Set.Finite.coe_toFinset (Set.toFinite H)
      by_contra hnot
      have hnotT : ({a, b, c} : Finset (Fin 8)) ∉ unitCubeIndepPlanes :=
        fun hmem ↦ hnot ⟨T, hT_eq ▸ hmem, hTH⟩
      obtain ⟨d, hd_not, hd_rel⟩ := hnonfaces_dep a b c hab hbc hnotT
      have hdH : d ∉ H := fun hd ↦ hd_not (hT_eq ▸ (Set.Finite.mem_toFinset _).mpr hd)
      have haH : a ∈ H := hTH ▸ (hT_eq ▸ by simp)
      have hbH : b ∈ H := hTH ▸ (hT_eq ▸ by simp)
      have hcH : c ∈ H := hTH ▸ (hT_eq ▸ by simp)
      have hd_cl : d ∈ unitCubeMatroid.closure H := by
        rw [unitCubeMatroid_def, Matroid.mem_vectorMatroid_closure_iff, inter_univ]
        refine ⟨mem_univ d, ?_⟩
        have haS := Submodule.subset_span (R := ℝ) (mem_image_of_mem unitCubePoints haH)
        have hbS := Submodule.subset_span (R := ℝ) (mem_image_of_mem unitCubePoints hbH)
        have hcS := Submodule.subset_span (R := ℝ) (mem_image_of_mem unitCubePoints hcH)
        rcases hd_rel with h1 | h2 | h3
        · have hdR : unitCubePoints d = unitCubePoints a + unitCubePoints b - unitCubePoints c :=
            funext fun k ↦ by simp [unitCubePoints_eq_cast, h1 k]
          rw [hdR]; exact Submodule.sub_mem _ (Submodule.add_mem _ haS hbS) hcS
        · have hdR : unitCubePoints d = unitCubePoints a + unitCubePoints c - unitCubePoints b :=
            funext fun k ↦ by simp [unitCubePoints_eq_cast, h2 k]
          rw [hdR]; exact Submodule.sub_mem _ (Submodule.add_mem _ haS hcS) hbS
        · have hdR : unitCubePoints d = unitCubePoints b + unitCubePoints c - unitCubePoints a :=
            funext fun k ↦ by simp [unitCubePoints_eq_cast, h3 k]
          rw [hdR]; exact Submodule.sub_mem _ (Submodule.add_mem _ hbS hcS) haS
      exact hdH (hH.isHyperplane.isFlat.closure ▸ hd_cl)
    · rintro ⟨T, hT, rfl⟩
      obtain ⟨hTcard, hnorm0, hnorm_nz⟩ := hfaces_norm T hT
      obtain ⟨a, b, c, _, _, hT_eq⟩ := finset_card_three_eq_unit hTcard
      have hindT : unitCubeMatroid.Indep (T : Set (Fin 8)) :=
        unitCubeMatroid_indep_of_ncard_le_three (by rw [ncard_coe_finset, hTcard])
      have hflatT : unitCubeMatroid.IsFlat (T : Set (Fin 8)) := by
        rw [Matroid.isFlat_iff_closure_eq]
        refine Subset.antisymm (fun d hd ↦ ?_)
          (unitCubeMatroid.subset_closure _ (unitCubeMatroid_ground.symm ▸ subset_univ _))
        by_contra hdT
        have hd_not : d ∉ ({a, b, c} : Finset (Fin 8)) := hT_eq ▸ hdT
        have hind4 : unitCubeMatroid.Indep ({a, b, c, d} : Set (Fin 8)) :=
          unitCubeMatroid_indep_four_of_normal hd_not (unitCubeIndepNormal T)
            (hnorm0 a (hT_eq ▸ by simp)) (hnorm0 b (hT_eq ▸ by simp))
            (hnorm0 c (hT_eq ▸ by simp)) (hnorm_nz d hdT)
        have hsub : insert d (T : Set (Fin 8)) ⊆ ({a, b, c, d} : Set (Fin 8)) := by
          intro x hx
          rcases hx with rfl | hxT
          · simp
          · have hx' : x ∈ ({a, b, c} : Finset (Fin 8)) := hT_eq ▸ hxT
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
            rcases hx' with rfl | rfl | rfl <;> simp
        exact ((hindT.notMem_closure_iff_of_notMem hdT
          (unitCubeMatroid_ground.symm ▸ mem_univ d)).mpr (hind4.subset hsub)) hd
      have hrkT : unitCubeMatroid.rk (T : Set (Fin 8)) + 1 = unitCubeMatroid.rank := by
        rw [hindT.rk_eq_ncard, ncard_coe_finset, hTcard, unitCubeMatroid_rank]
      exact isIndepHyperplane_iff.mpr
        ⟨Matroid.isHyperplane_iff_rk_add_one_eq_rank.mpr ⟨hflatT, hrkT⟩, hindT⟩
  rw [heq, ncard_image_of_injective _ Finset.coe_injective, ncard_coe_finset]
  decide

/-- **Counterexample to Unguarded `f(8, 4)` (`README.md#formalization-notes` Item 2)**:
`unitCubeMatroid` is an
orientable simple paving matroid of rank `4` on `8` elements with `8 < f(8, 4) = 336 / 39`
independent hyperplanes, confirming the necessity of Theorem 2's hypothesis `n ≥ 5 + r`. -/
theorem unitCubeMatroid_violates_f84 :
    ({H : Set (Fin 8) | IsIndepHyperplane unitCubeMatroid H}.ncard : ℝ) <
      indepHyperplaneBound 8 4 := by
  rw [unitCubeMatroid_ncard_indepHyperplane, indepHyperplaneBound_apply]
  have hc : Nat.choose 8 2 = 28 := by decide
  rw [hc]
  norm_num

/-- **Sharpness of the Kelly–Moser Bound at `(n, r) = (8, 4)`**: `unitCubeMatroid` attains equality
`6 * C(8, 2) = 7 * (4 - 1) * 8 = 168` in `oriented_paving_kelly_moser_nat_bound`. -/
theorem unitCubeMatroid_kellyMoser_eq :
    6 * Nat.choose unitCubeMatroid.E.ncard (unitCubeMatroid.rank - 2) =
      7 * (unitCubeMatroid.rank - 1) *
        {H : Set (Fin 8) | IsIndepHyperplane unitCubeMatroid H}.ncard := by
  rw [unitCubeMatroid_ncard_ground, unitCubeMatroid_rank, unitCubeMatroid_ncard_indepHyperplane]
  decide

end UnitCubeCounterexample

end Papers.arxiv_2101_12290
