module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Andrea Švob, "Switching for
   2-designs", arXiv:2108.02529, https://arxiv.org/abs/2108.02529. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_02529.TradeSubdesigns
public import Papers.arxiv_2108_02529.BushHadamard
public import Papers.arxiv_2108_02529.OrbitSwitching

/-!
# Structural Non-Preservation Theorems under Design Switching

This module proves the structural non-preservation theorems and derived-design separations of
`arXiv:2108.02529v2` constructively on explicit non-degenerate symmetric `2`-designs under
standard Lean axioms.

## Main declarations

- `pRank_two_menonBlocks_bushSixteenWitness`,
  `pRank_two_menonBlocks_switchBushMatrix_bushSixteenWitness`,
  `exists_isSwitchingEquivalent_pRank_ne`: `p`-rank non-preservation when `p ∣ k - l` (`2`-rank
  changes from `6` to `7` on `bushSixteenWitness`).
- `not_areHadamardEquivalent_bushSixteenWitness_switch`,
  `exists_switchBushMatrix_not_areHadamardEquivalent`: Hadamard inequivalence under Bush-type
  Menon switching via `4`-row dot-sum invariants.
- `pgThreeTwoBlocks`, `pgThreeTwoSwitchedOne`, `pgThreeTwoSwitchedThree`,
  `exists_nonIso_switchBlocks_of_two_lt_card`,
  `exists_isSwitchingEquivalent_not_nonempty_autMulEquiv`,
  `exists_isSwitchingEquivalent_not_isSelfDual`: non-isomorphism for `2 < |B₁|`, full automorphism
  group non-preservation, and self-duality non-preservation on `PG(3, 2)`.
- `isQuasiSymmetric_derivedBlocks_pgThreeTwo`,
  `not_isQuasiSymmetric_derivedBlocks_dual_pgThreeTwoSwitchedThree`,
  `isEmpty_iso_dual_pgThreeTwoSwitchedThree_pgThreeTwo`: Remark 7 separation between quasi-symmetric
  and non-quasi-symmetric derived `2-(k, l, l - 1)` designs.

## Source correspondence

- `main.tex` (`arXiv:2108.02529v2`):
  - Remark 4 (lines 161–162) and Section 3 (lines 168–170):
    `exists_nonIso_switchBlocks_of_two_lt_card`,
    `exists_isSwitchingEquivalent_not_nonempty_autMulEquiv`,
    `exists_isSwitchingEquivalent_pRank_ne`, `exists_isSwitchingEquivalent_not_isSelfDual`.
  - Example 5 (lines 224–226), Example 6 (lines 268–271), Remark 7 (lines 276–277), and Section 4
    (lines 344–347): `exists_switchBushMatrix_not_areHadamardEquivalent`,
    `isEmpty_iso_dual_pgThreeTwoSwitchedThree_pgThreeTwo`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix
open BlockIncidence

namespace Papers.arxiv_2108_02529

private def sumFin {M : Type*} [AddZeroClass M] : ∀ n : ℕ, (Fin n → M) → M
  | 0, _ => 0
  | n + 1, f => sumFin n (f ∘ Fin.castSucc) + f (Fin.last n)

private lemma sum_eq_sumFin {M : Type*} [AddCommMonoid M] :
    ∀ (n : ℕ) (f : Fin n → M), (∑ x : Fin n, f x) = sumFin n f
  | 0, _ => Fin.sum_univ_zero _
  | n + 1, f => by rw [Fin.sum_univ_castSucc, sum_eq_sumFin n, sumFin]; rfl

private lemma ite_one_zero_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then 1 else 0) = (if Q then 1 else 0) := by
  by_cases hQ : Q <;> [simp [h.mpr hQ, hQ]; simp [mt h.mp hQ, hQ]]

section BushSixteenSeparations

private lemma matrix_rank_eq_of_mul_and_inv {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    {r : ℕ} {M : Matrix m n K} (L : Matrix m (Fin r) K) (R : Matrix (Fin r) n K)
    (P : Matrix (Fin r) m K) (Q : Matrix n (Fin r) K)
    (hLR : M = L * R) (hPQ : P * M * Q = 1) : M.rank = r := by
  refine le_antisymm ((hLR ▸ Matrix.rank_mul_le_left L R).trans
    ((Matrix.rank_le_card_width L).trans_eq (Fintype.card_fin r))) ?_
  calc r = (1 : Matrix (Fin r) (Fin r) K).rank := by rw [Matrix.rank_one, Fintype.card_fin]
    _ = (P * M * Q).rank := by rw [hPQ]
    _ ≤ M.rank := (Matrix.rank_mul_le_left (P * M) Q).trans (Matrix.rank_mul_le_right P M)

private def fin4ProdEquiv : (Fin (2 * 2) × Fin (2 * 2)) ≃ Fin 16 where
  toFun p := ⟨4 * p.1.1 + p.2.1, by omega⟩
  invFun k := (⟨k.1 / 4, by omega⟩, ⟨k.1 % 4, by omega⟩)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv k := by ext; dsimp; omega

private def bush16Local (p q : Fin (2 * 2) × Fin (2 * 2)) : ℤ :=
  walshFourMatrix (q.1 - p.1) p.2 * walshFourMatrix (q.1 - p.1) q.2

private def bush16SwLocal (p q : Fin (2 * 2) × Fin (2 * 2)) : ℤ :=
  if p.1 = 0 ∧ p.1 ≠ q.1 then -bush16Local p q else bush16Local p q

private lemma bushSixteenWitness_apply_eq (p q : Fin (2 * 2) × Fin (2 * 2)) :
    bushSixteenWitness p q = bush16Local p q := rfl

private lemma switchBushMatrix_bushSixteenWitness_apply_eq (p q : Fin (2 * 2) × Fin (2 * 2)) :
    switchBushMatrix 2 bushSixteenWitness {0} p q = bush16SwLocal p q := by
  simp [switchBushMatrix_apply, bushSixteenWitness_apply_eq, bush16SwLocal]

private def flatMenonMat16 (f : (Fin (2 * 2) × Fin (2 * 2)) → (Fin (2 * 2) × Fin (2 * 2)) → ℤ) :
    Matrix (Fin 16) (Fin 16) (ZMod 2) :=
  Matrix.of fun i j ↦ if f (fin4ProdEquiv.symm i) (fin4ProdEquiv.symm j) = -1 then 1 else 0

private lemma pRank_two_menonBlocks_eq_flat (H : Matrix (Fin (2 * 2) × Fin (2 * 2))
    (Fin (2 * 2) × Fin (2 * 2)) ℤ) (f : _ → _ → ℤ) (hf : ∀ p q, H p q = f p q) :
    pRank 2 (menonBlocksOfHadamard H) = (flatMenonMat16 f).rank := by
  have hsub : flatMenonMat16 f = (incidenceMatrix (ZMod 2) (menonBlocksOfHadamard H)).submatrix
      fin4ProdEquiv.symm fin4ProdEquiv.symm := by
    ext i j; change (if f _ _ = -1 then (1 : ZMod 2) else 0) = incidenceMatrix (ZMod 2) _ _ _
    simp [incidenceMatrix_apply, mem_menonBlocksOfHadamard_iff, hf]
  rw [pRank_def, ← Matrix.rank_submatrix _ fin4ProdEquiv.symm fin4ProdEquiv.symm, ← hsub]

private def factorL16 {r : ℕ} (M : Matrix (Fin 16) (Fin 16) (ZMod 2)) (piv : Fin r → Fin 16) :
    Matrix (Fin 16) (Fin r) (ZMod 2) := Matrix.of fun i k ↦ M i (piv k)

private def maskMatZMod2 {m n : ℕ} (masks : Fin m → ℕ) : Matrix (Fin m) (Fin n) (ZMod 2) :=
  Matrix.of fun r c ↦ if (masks r).testBit c.1 then 1 else 0

private def selMat16 {r : ℕ} (piv : Fin r → Fin 16) : Matrix (Fin r) (Fin 16) (ZMod 2) :=
  Matrix.of fun k i ↦ if i = piv k then 1 else 0

/-- The `2`-rank of `menonBlocksOfHadamard bushSixteenWitness` equals `6`. -/
theorem pRank_two_menonBlocks_bushSixteenWitness :
    pRank 2 (menonBlocksOfHadamard bushSixteenWitness) = 6 := by
  rw [pRank_two_menonBlocks_eq_flat bushSixteenWitness bush16Local bushSixteenWitness_apply_eq]
  let piv : Fin 6 → Fin 16 := ![0, 1, 2, 4, 5, 8]
  let P := selMat16 piv
  refine matrix_rank_eq_of_mul_and_inv (factorL16 (flatMenonMat16 bush16Local) piv)
    (maskMatZMod2 ![14857, 1738, 52428, 40016, 27808, 65280]) P
    (Pᵀ * maskMatZMod2 ![21, 41, 33, 2, 1, 5]) ?_ ?_
  · ext i j; apply ZMod.val_injective; revert i j; decide
  · ext r c; apply ZMod.val_injective; revert r c; decide

/-- Switching block row `{0}` of `bushSixteenWitness` increases the `2`-rank to `7`. -/
theorem pRank_two_menonBlocks_switchBushMatrix_bushSixteenWitness :
    pRank 2 (menonBlocksOfHadamard (switchBushMatrix 2 bushSixteenWitness {0})) = 7 := by
  rw [pRank_two_menonBlocks_eq_flat _ bush16SwLocal switchBushMatrix_bushSixteenWitness_apply_eq]
  let piv : Fin 7 → Fin 16 := ![0, 1, 2, 4, 5, 8, 12]
  let P := selMat16 piv
  refine matrix_rank_eq_of_mul_and_inv (factorL16 (flatMenonMat16 bush16SwLocal) piv)
    (maskMatZMod2 ![51721, 1738, 52428, 27728, 27808, 3840, 61440]) P
    (Pᵀ * maskMatZMod2 ![122, 64, 72, 4, 104, 106, 111]) ?_ ?_
  · ext i j; apply ZMod.val_injective; revert i j; decide
  · ext r c; apply ZMod.val_injective; revert r c; decide

/-- Design switching does not preserve `p`-rank when `p ∣ k - l`. -/
theorem exists_isSwitchingEquivalent_pRank_ne :
    ∃ (P B : Type) (_ : Fintype P) (_ : Fintype B) (blocks₁ blocks₂ : B → Finset P)
      (v k l p : ℕ), Fact p.Prime ∧ p ∣ k - l ∧ IsSymmetricTwoDesign blocks₁ v k l ∧
        IsSymmetricTwoDesign blocks₂ v k l ∧ IsSwitchingEquivalent blocks₁ blocks₂ ∧
        pRank p blocks₁ ≠ pRank p blocks₂ := by
  have hB := bushSixteenWitness_properties.1
  have hD₁ := bushSixteenWitness_properties.2.1
  have hsw := hB.isSwitchingEquivalent_menonBlocks_switchBushMatrix {0}
  refine ⟨_, _, inferInstance, inferInstance, menonBlocksOfHadamard bushSixteenWitness,
    menonBlocksOfHadamard (switchBushMatrix 2 bushSixteenWitness {0}), 16, 6, 2, 2,
    ⟨Nat.prime_two⟩, by decide, hD₁, hsw.isSymmetricTwoDesign hD₁, hsw, ?_⟩
  rw [pRank_two_menonBlocks_bushSixteenWitness,
    pRank_two_menonBlocks_switchBushMatrix_bushSixteenWitness]; decide

private def bush16PairMasks : Fin 31 → ℕ :=
  ![0, 255, 3855, 4080, 13107, 13260, 15420, 15555, 22102, 22185, 22873, 22950, 25957, 26010,
    27242, 27285, 38250, 38293, 39525, 39578, 42585, 42662, 43350, 43433, 49980, 50115, 52275,
    52428, 61455, 61680, 65280]

private def bush16PairVec (u : Fin 31) (k : Fin 16) : ℤ :=
  if (bush16PairMasks u).testBit k.1 then -1 else 1

private lemma bush16_exists_pairVec (i j : Fin 16) :
    ∃ u : Fin 31, ∀ k : Fin 16,
      bush16Local (fin4ProdEquiv.symm i) (fin4ProdEquiv.symm k) *
        bush16Local (fin4ProdEquiv.symm j) (fin4ProdEquiv.symm k) = bush16PairVec u k := by
  revert i j; decide

private lemma bush16PairVec_dot_natAbs (u v : Fin 31) :
    Int.natAbs (∑ k : Fin 16, bush16PairVec u k * bush16PairVec v k) ∈ ({0, 16} : Finset ℕ) := by
  rw [sum_eq_sumFin]; revert u v; decide

private lemma bushSixteenWitness_quadSum_natAbs_mem (a b c d : Fin (2 * 2) × Fin (2 * 2)) :
    Int.natAbs (∑ q : Fin (2 * 2) × Fin (2 * 2),
      bushSixteenWitness a q * bushSixteenWitness b q *
        bushSixteenWitness c q * bushSixteenWitness d q) ∈ ({0, 16} : Finset ℕ) := by
  obtain ⟨u, hu⟩ := bush16_exists_pairVec (fin4ProdEquiv a) (fin4ProdEquiv b)
  obtain ⟨v, hv⟩ := bush16_exists_pairVec (fin4ProdEquiv c) (fin4ProdEquiv d)
  have hsum : (∑ q, bushSixteenWitness a q * bushSixteenWitness b q *
        bushSixteenWitness c q * bushSixteenWitness d q) =
      ∑ k : Fin 16, bush16PairVec u k * bush16PairVec v k := by
    rw [← fin4ProdEquiv.symm.sum_comp]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hu' := hu k; have hv' := hv k
    rw [fin4ProdEquiv.symm_apply_apply, fin4ProdEquiv.symm_apply_apply] at hu' hv'
    simp only [bushSixteenWitness_apply_eq]
    rw [show bush16Local a (fin4ProdEquiv.symm k) * bush16Local b (fin4ProdEquiv.symm k) *
        bush16Local c (fin4ProdEquiv.symm k) * bush16Local d (fin4ProdEquiv.symm k) =
        (bush16Local a (fin4ProdEquiv.symm k) * bush16Local b (fin4ProdEquiv.symm k)) *
          (bush16Local c (fin4ProdEquiv.symm k) * bush16Local d (fin4ProdEquiv.symm k)) by ring,
      hu', hv']
  rw [hsum]; exact bush16PairVec_dot_natAbs u v

private lemma switchBushMatrix_bushSixteenWitness_quadSum_eight :
    Int.natAbs (∑ q : Fin (2 * 2) × Fin (2 * 2),
      switchBushMatrix 2 bushSixteenWitness {0} (0, 0) q *
        switchBushMatrix 2 bushSixteenWitness {0} (1, 0) q *
        switchBushMatrix 2 bushSixteenWitness {0} (2, 0) q *
        switchBushMatrix 2 bushSixteenWitness {0} (3, 0) q) = 8 := by
  rw [← fin4ProdEquiv.symm.sum_comp, sum_eq_sumFin]
  simp only [switchBushMatrix_bushSixteenWitness_apply_eq]; decide

/-- Switching `{0}` on `bushSixteenWitness` produces a Hadamard-inequivalent matrix. -/
theorem not_areHadamardEquivalent_bushSixteenWitness_switch :
    ¬ AreHadamardEquivalent bushSixteenWitness (switchBushMatrix 2 bushSixteenWitness {0}) := by
  intro heq
  obtain ⟨a', b', c', d', hEq⟩ := heq.quadSum_natAbs_mem (0, 0) (1, 0) (2, 0) (3, 0)
  have hmem := bushSixteenWitness_quadSum_natAbs_mem a' b' c' d'
  rw [← hEq, switchBushMatrix_bushSixteenWitness_quadSum_eight] at hmem; revert hmem; decide

/-- Switching a Bush-type Menon design can yield Hadamard-inequivalent Bush-type Hadamard
matrices. -/
theorem exists_switchBushMatrix_not_areHadamardEquivalent :
    ∃ (n : ℕ) (H : Matrix (Fin (2 * n) × Fin (2 * n)) (Fin (2 * n) × Fin (2 * n)) ℤ)
      (S : Finset (Fin (2 * n))), 2 ≤ n ∧ IsBushHadamard n H ∧
        IsSymmetricTwoDesign (menonBlocksOfHadamard H) (4 * n ^ 2) (2 * n ^ 2 - n) (n ^ 2 - n) ∧
        IsSymmetricTwoDesign (menonBlocksOfHadamard (switchBushMatrix n H S))
          (4 * n ^ 2) (2 * n ^ 2 - n) (n ^ 2 - n) ∧
        IsSwitchingEquivalent (menonBlocksOfHadamard H)
          (menonBlocksOfHadamard (switchBushMatrix n H S)) ∧
        ¬ AreHadamardEquivalent H (switchBushMatrix n H S) := by
  have hB := bushSixteenWitness_properties.1
  have hD := hB.isSymmetricTwoDesign_menonBlocks (by decide)
  have hsw := hB.isSwitchingEquivalent_menonBlocks_switchBushMatrix {0}
  exact ⟨2, bushSixteenWitness, {0}, by decide, hB, hD, hsw.isSymmetricTwoDesign hD, hsw,
    not_areHadamardEquivalent_bushSixteenWitness_switch⟩

end BushSixteenSeparations

section ProjectiveSpaceThreeTwo

private def pop15 (w : ℕ) : ℕ := sumFin 15 fun x ↦ if w.testBit x.1 then 1 else 0

/-- The symmetric `2-(15, 7, 3)` design of points and hyperplanes of `PG(3, 2)` on `Fin 15`,
identifying `i : Fin 15` with `i.1 + 1 ∈ {1, …, 15}` under the 4-bit dot product modulo `2`. -/
def pgThreeTwoBlocks (b : Fin 15) : Finset (Fin 15) :=
  Finset.univ.filter fun x : Fin 15 ↦
    let m := (b.1 + 1) &&& (x.1 + 1)
    ((m.testBit 0).xor (m.testBit 1)).xor ((m.testBit 2).xor (m.testBit 3)) = false

/-- Definitional unfolding of `pgThreeTwoBlocks`. -/
lemma pgThreeTwoBlocks_def : pgThreeTwoBlocks = fun b : Fin 15 ↦
    Finset.univ.filter fun x : Fin 15 ↦
      let m := (b.1 + 1) &&& (x.1 + 1)
      ((m.testBit 0).xor (m.testBit 1)).xor ((m.testBit 2).xor (m.testBit 3)) = false := rfl

/-- Incidence characterization for `pgThreeTwoBlocks`. -/
@[simp, grind =]
lemma mem_pgThreeTwoBlocks_iff {b x : Fin 15} :
    x ∈ pgThreeTwoBlocks b ↔
      (((b.1 + 1) &&& (x.1 + 1)).testBit 0 |>.xor (((b.1 + 1) &&& (x.1 + 1)).testBit 1)).xor
        ((((b.1 + 1) &&& (x.1 + 1)).testBit 2).xor (((b.1 + 1) &&& (x.1 + 1)).testBit 3)) =
        false := by simp [pgThreeTwoBlocks_def]

/-- `pgThreeTwoBlocks` is a symmetric `2-(15, 7, 3)` design. -/
theorem isSymmetricTwoDesign_pgThreeTwo : IsSymmetricTwoDesign pgThreeTwoBlocks 15 7 3 := by
  rw [isSymmetricTwoDesign_iff, isTwoDesign_iff_filter]
  refine ⟨⟨Fintype.card_fin 15, by decide, by decide, ?_, ?_⟩, Fintype.card_fin 15⟩
  · intro b; revert b; decide
  · intro p₁ p₂ hne; revert p₁ p₂ hne; decide

/-- `pgThreeTwoBlocks` is self-dual, witnessed by the identity polarity on `Fin 15`. -/
theorem isSelfDual_pgThreeTwo : IsSelfDual pgThreeTwoBlocks :=
  ⟨Iso.mkOfEquivs (Equiv.refl (Fin 15)) (Equiv.refl (Fin 15)) fun x b ↦ by
    simp only [Equiv.refl_apply, mem_dualBlocks_iff, mem_pgThreeTwoBlocks_iff,
      Nat.and_comm (b.1 + 1) (x.1 + 1)]⟩

/-- Design obtained from `pgThreeTwoBlocks` by switching `{0, 1, 3, 6}`. -/
noncomputable def pgThreeTwoSwitchedOne : Fin 15 → Finset (Fin 15) :=
  switchBlocks pgThreeTwoBlocks {0, 1, 3, 6}

/-- Definitional unfolding of `pgThreeTwoSwitchedOne`. -/
lemma pgThreeTwoSwitchedOne_def :
    pgThreeTwoSwitchedOne = switchBlocks pgThreeTwoBlocks {0, 1, 3, 6} := rfl

/-- Block evaluation of `pgThreeTwoSwitchedOne`. -/
@[simp, grind =]
lemma pgThreeTwoSwitchedOne_apply (b : Fin 15) :
    pgThreeTwoSwitchedOne b = switchBlocks pgThreeTwoBlocks {0, 1, 3, 6} b := rfl

/-- Design obtained from `pgThreeTwoBlocks` by switching `{0, 1, 3, 6}`, `{0, 1, 4, 5}`, and
`{0, 1, 7, 10}`. -/
noncomputable def pgThreeTwoSwitchedThree : Fin 15 → Finset (Fin 15) :=
  switchBlocks (switchBlocks pgThreeTwoSwitchedOne {0, 1, 4, 5}) {0, 1, 7, 10}

/-- Definitional unfolding of `pgThreeTwoSwitchedThree`. -/
lemma pgThreeTwoSwitchedThree_def : pgThreeTwoSwitchedThree =
    switchBlocks (switchBlocks pgThreeTwoSwitchedOne {0, 1, 4, 5}) {0, 1, 7, 10} := rfl

/-- Block evaluation of `pgThreeTwoSwitchedThree`. -/
@[simp, grind =]
lemma pgThreeTwoSwitchedThree_apply (b : Fin 15) : pgThreeTwoSwitchedThree b =
    switchBlocks (switchBlocks pgThreeTwoSwitchedOne {0, 1, 4, 5}) {0, 1, 7, 10} b := rfl

private def blocksOfMask15 (m : Fin 15 → ℕ) (b : Fin 15) : Finset (Fin 15) :=
  Finset.univ.filter fun x ↦ (m b).testBit x.1

private def switchBlocksComp15 (blocks : Fin 15 → Finset (Fin 15))
    (B₁ : Finset (Fin 15)) (b : Fin 15) : Finset (Fin 15) :=
  let act := Finset.univ.filter fun p ↦ (∃ c ∈ B₁, p ∈ blocks c) ∧ (∃ c ∈ B₁, p ∉ blocks c)
  if b ∈ B₁ then symmDiff (blocks b) act else blocks b

private lemma switchBlocks_eq_switchBlocksComp15 (blocks : Fin 15 → Finset (Fin 15))
    (B₁ : Finset (Fin 15)) : switchBlocks blocks B₁ = switchBlocksComp15 blocks B₁ := by
  funext b; ext p; rw [mem_switchBlocks_iff]
  simp only [switchBlocksComp15, Xor, mem_switchingActivePoints_iff]
  by_cases hb : b ∈ B₁ <;> simp [hb, Finset.mem_symmDiff]

private def pgMask0 : Fin 15 → ℕ :=
  ![10922, 6553, 19660, 1927, 21202, 25057, 13492, 127, 21802, 26137, 13132, 30727, 11602, 7777,
    19252]
private def pgMask1 : Fin 15 → ℕ :=
  ![5525, 9894, 19660, 14520, 21202, 25057, 2955, 127, 21802, 26137, 13132, 30727, 11602, 7777,
    19252]
private def pgMask2 : Fin 15 → ℕ :=
  ![25314, 20945, 19660, 14520, 9637, 5782, 2955, 127, 21802, 26137, 13132, 30727, 11602, 7777,
    19252]
private def pgMask3 : Fin 15 → ℕ :=
  ![4445, 8814, 19660, 14520, 9637, 5782, 2955, 29632, 21802, 26137, 16627, 30727, 11602, 7777,
    19252]
private def pgDualMask3 : Fin 15 → ℕ :=
  ![11857, 7522, 18487, 847, 22057, 25882, 13447, 1276, 20945, 25314, 13108, 30796, 10665, 6810,
    20356]

private lemma pgThreeTwoBlocks_eq_mask : pgThreeTwoBlocks = blocksOfMask15 pgMask0 := by
  funext b; ext x; revert b x; decide

private lemma pgThreeTwoSwitchedOne_eq_mask : pgThreeTwoSwitchedOne = blocksOfMask15 pgMask1 := by
  rw [pgThreeTwoSwitchedOne_def, switchBlocks_eq_switchBlocksComp15, pgThreeTwoBlocks_eq_mask]
  funext b; ext x; revert b x; decide

private lemma pgSwitchedTwo_eq_mask :
    switchBlocks pgThreeTwoSwitchedOne {0, 1, 4, 5} = blocksOfMask15 pgMask2 := by
  rw [switchBlocks_eq_switchBlocksComp15, pgThreeTwoSwitchedOne_eq_mask]
  funext b; ext x; revert b x; decide

private lemma pgThreeTwoSwitchedThree_eq_mask :
    pgThreeTwoSwitchedThree = blocksOfMask15 pgMask3 := by
  rw [pgThreeTwoSwitchedThree_def, pgSwitchedTwo_eq_mask, switchBlocks_eq_switchBlocksComp15]
  funext b; ext x; revert b x; decide

private lemma dualBlocks_pgThreeTwoSwitchedThree_eq_mask :
    dualBlocks pgThreeTwoSwitchedThree = blocksOfMask15 pgDualMask3 := by
  funext p; ext b; rw [mem_dualBlocks_iff, pgThreeTwoSwitchedThree_eq_mask]; revert p b; decide

/-- `{0, 1, 3, 6}` is a switching set of `pgThreeTwoBlocks`. -/
theorem isSwitchingSet_pgThreeTwo_four :
    IsSwitchingSet pgThreeTwoBlocks ({0, 1, 3, 6} : Finset (Fin 15)) := by
  rw [pgThreeTwoBlocks_eq_mask, isSwitchingSet_iff_two_mul]; decide

private lemma isSwitchingSet_pgSwitchedOne_second :
    IsSwitchingSet pgThreeTwoSwitchedOne ({0, 1, 4, 5} : Finset (Fin 15)) := by
  rw [pgThreeTwoSwitchedOne_eq_mask, isSwitchingSet_iff_two_mul]; decide

private lemma isSwitchingSet_pgSwitchedTwo_third :
    IsSwitchingSet (switchBlocks pgThreeTwoSwitchedOne {0, 1, 4, 5})
      ({0, 1, 7, 10} : Finset (Fin 15)) := by
  rw [pgSwitchedTwo_eq_mask, isSwitchingSet_iff_two_mul]; decide

/-- `pgThreeTwoSwitchedOne` is switching-equivalent to `pgThreeTwoBlocks`. -/
theorem isSwitchingEquivalent_pgThreeTwo_switchedOne :
    IsSwitchingEquivalent pgThreeTwoBlocks pgThreeTwoSwitchedOne :=
  IsSwitchingEquivalent.of_switch isSwitchingSet_pgThreeTwo_four

/-- `pgThreeTwoSwitchedOne` is a symmetric `2-(15, 7, 3)` design. -/
theorem isSymmetricTwoDesign_pgThreeTwoSwitchedOne :
    IsSymmetricTwoDesign pgThreeTwoSwitchedOne 15 7 3 :=
  isSwitchingEquivalent_pgThreeTwo_switchedOne.isSymmetricTwoDesign isSymmetricTwoDesign_pgThreeTwo

/-- `pgThreeTwoSwitchedThree` is switching-equivalent to `pgThreeTwoBlocks`. -/
theorem isSwitchingEquivalent_pgThreeTwo_switchedThree :
    IsSwitchingEquivalent pgThreeTwoBlocks pgThreeTwoSwitchedThree :=
  (isSwitchingEquivalent_pgThreeTwo_switchedOne.trans
    (IsSwitchingEquivalent.of_switch isSwitchingSet_pgSwitchedOne_second)).trans
    (IsSwitchingEquivalent.of_switch isSwitchingSet_pgSwitchedTwo_third)

/-- `pgThreeTwoSwitchedThree` is a symmetric `2-(15, 7, 3)` design. -/
theorem isSymmetricTwoDesign_pgThreeTwoSwitchedThree :
    IsSymmetricTwoDesign pgThreeTwoSwitchedThree 15 7 3 :=
  isSwitchingEquivalent_pgThreeTwo_switchedThree.isSymmetricTwoDesign
    isSymmetricTwoDesign_pgThreeTwo

private def tripleInterThreeCount {P B : Type*} [Fintype B] [DecidableEq P] [DecidableEq B]
    (blocks : B → Finset P) : ℕ :=
  ∑ b₁ : B, ∑ b₂ : B, ∑ b₃ : B,
    if b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ ∧ (blocks b₁ ∩ blocks b₂ ∩ blocks b₃).card = 3 then 1 else 0

private def tripleInterThreePointDeg {P B : Type*} [Fintype B] [DecidableEq P] [DecidableEq B]
    (blocks : B → Finset P) (p : P) : ℕ :=
  ∑ b₁ : B, ∑ b₂ : B, ∑ b₃ : B,
    if b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ ∧ (blocks b₁ ∩ blocks b₂ ∩ blocks b₃).card = 3 ∧
        p ∈ blocks b₁ ∧ p ∈ blocks b₂ ∧ p ∈ blocks b₃ then 1 else 0

private lemma iso_inter3_card_eq {P₁ B₁ P₂ B₂ : Type*} [DecidableEq P₁] [DecidableEq P₂]
    {blocks₁ : B₁ → Finset P₁} {blocks₂ : B₂ → Finset P₂} (e : Iso blocks₁ blocks₂)
    (b₁ b₂ b₃ : B₁) :
    (blocks₂ (Iso.blockEquiv e b₁) ∩ blocks₂ (Iso.blockEquiv e b₂) ∩
      blocks₂ (Iso.blockEquiv e b₃)).card = (blocks₁ b₁ ∩ blocks₁ b₂ ∩ blocks₁ b₃).card := by
  refine Finset.card_bij (fun y _ ↦ e.pointEquiv.symm y) (fun y hy ↦ ?_)
    (fun _ _ _ _ h ↦ e.pointEquiv.symm.injective h) (fun x hx ↦ ?_)
  · simp only [Finset.mem_inter] at hy ⊢
    exact ⟨⟨(Iso.mem_blocks_symm_iff e y b₁).mpr hy.1.1,
      (Iso.mem_blocks_symm_iff e y b₂).mpr hy.1.2⟩, (Iso.mem_blocks_symm_iff e y b₃).mpr hy.2⟩
  · simp only [Finset.mem_inter] at hx
    exact ⟨e.pointEquiv x, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
      ⟨(Iso.mem_blocks_iff e x b₁).mpr hx.1.1, (Iso.mem_blocks_iff e x b₂).mpr hx.1.2⟩,
      (Iso.mem_blocks_iff e x b₃).mpr hx.2⟩, e.pointEquiv.symm_apply_apply x⟩

private lemma iso_tripleInterThreeCount_eq {P₁ B₁ P₂ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    [DecidableEq P₁] [DecidableEq B₁] [DecidableEq P₂] [DecidableEq B₂]
    {blocks₁ : B₁ → Finset P₁} {blocks₂ : B₂ → Finset P₂} (e : Iso blocks₁ blocks₂) :
    tripleInterThreeCount blocks₁ = tripleInterThreeCount blocks₂ := by
  symm
  rw [tripleInterThreeCount, tripleInterThreeCount, ← (Iso.blockEquiv e).sum_comp]
  refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
  rw [← (Iso.blockEquiv e).sum_comp]; refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
  rw [← (Iso.blockEquiv e).sum_comp]; refine Finset.sum_congr rfl fun b₃ _ ↦ ite_one_zero_congr ?_
  rw [(Iso.blockEquiv e).injective.ne_iff, (Iso.blockEquiv e).injective.ne_iff,
    (Iso.blockEquiv e).injective.ne_iff, iso_inter3_card_eq e b₁ b₂ b₃]

private lemma iso_tripleInterThreePointDeg_eq {P₁ B₁ P₂ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    [DecidableEq P₁] [DecidableEq B₁] [DecidableEq P₂] [DecidableEq B₂]
    {blocks₁ : B₁ → Finset P₁} {blocks₂ : B₂ → Finset P₂} (e : Iso blocks₁ blocks₂) (p : P₁) :
    tripleInterThreePointDeg blocks₂ (e.pointEquiv p) = tripleInterThreePointDeg blocks₁ p := by
  rw [tripleInterThreePointDeg, tripleInterThreePointDeg, ← (Iso.blockEquiv e).sum_comp]
  refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
  rw [← (Iso.blockEquiv e).sum_comp]; refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
  rw [← (Iso.blockEquiv e).sum_comp]; refine Finset.sum_congr rfl fun b₃ _ ↦ ite_one_zero_congr ?_
  rw [(Iso.blockEquiv e).injective.ne_iff, (Iso.blockEquiv e).injective.ne_iff,
    (Iso.blockEquiv e).injective.ne_iff, iso_inter3_card_eq e b₁ b₂ b₃,
    Iso.mem_blocks_iff e p b₁, Iso.mem_blocks_iff e p b₂, Iso.mem_blocks_iff e p b₃]

private lemma card_blocksOfMask15_inter3_eq (m : Fin 15 → ℕ) (b₁ b₂ b₃ : Fin 15) :
    (blocksOfMask15 m b₁ ∩ blocksOfMask15 m b₂ ∩ blocksOfMask15 m b₃).card =
      pop15 (m b₁ &&& m b₂ &&& m b₃) := by
  have heq : blocksOfMask15 m b₁ ∩ blocksOfMask15 m b₂ ∩ blocksOfMask15 m b₃ =
      Finset.univ.filter (fun x : Fin 15 ↦ (m b₁ &&& m b₂ &&& m b₃).testBit x.1) := by
    ext x; simp only [blocksOfMask15, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
      true_and, Nat.testBit_and, Bool.and_eq_true]
  rw [heq, Finset.card_filter, sum_eq_sumFin, pop15]

private def fastTripleCount15 (m : Fin 15 → ℕ) : ℕ :=
  sumFin 15 fun b₁ ↦ sumFin 15 fun b₂ ↦ sumFin 15 fun b₃ ↦
    if b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ ∧ pop15 (m b₁ &&& m b₂ &&& m b₃) = 3 then 1 else 0

private def fastPointDeg15 (m : Fin 15 → ℕ) (p : Fin 15) : ℕ :=
  sumFin 15 fun b₁ ↦ sumFin 15 fun b₂ ↦ sumFin 15 fun b₃ ↦
    if b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ ∧ pop15 (m b₁ &&& m b₂ &&& m b₃) = 3 ∧
        (m b₁ &&& m b₂ &&& m b₃).testBit p.1 = true then 1 else 0

private lemma tripleInterThreeCount_blocksOfMask15 (m : Fin 15 → ℕ) :
    tripleInterThreeCount (blocksOfMask15 m) = fastTripleCount15 m := by
  rw [tripleInterThreeCount, fastTripleCount15, sum_eq_sumFin]
  refine congrArg (sumFin 15) (funext fun b₁ ↦ ?_)
  rw [sum_eq_sumFin]; refine congrArg (sumFin 15) (funext fun b₂ ↦ ?_)
  rw [sum_eq_sumFin]; refine congrArg (sumFin 15) (funext fun b₃ ↦ ?_)
  rw [card_blocksOfMask15_inter3_eq]

private lemma tripleInterThreePointDeg_blocksOfMask15 (m : Fin 15 → ℕ) (p : Fin 15) :
    tripleInterThreePointDeg (blocksOfMask15 m) p = fastPointDeg15 m p := by
  rw [tripleInterThreePointDeg, fastPointDeg15, sum_eq_sumFin]
  refine congrArg (sumFin 15) (funext fun b₁ ↦ ?_)
  rw [sum_eq_sumFin]; refine congrArg (sumFin 15) (funext fun b₂ ↦ ?_)
  rw [sum_eq_sumFin]; refine congrArg (sumFin 15) (funext fun b₃ ↦ ite_one_zero_congr ?_)
  rw [card_blocksOfMask15_inter3_eq]
  simp only [blocksOfMask15, Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and,
    Bool.and_eq_true, and_assoc]

/-- `pgThreeTwoBlocks` and `pgThreeTwoSwitchedOne` are non-isomorphic (`35 * 6 = 210` vs
`19 * 6 = 114` ordered triples of blocks intersecting in `3` points). -/
theorem isEmpty_iso_pgThreeTwo_switchedOne :
    IsEmpty (Iso pgThreeTwoBlocks pgThreeTwoSwitchedOne) := by
  refine ⟨fun e ↦ ?_⟩
  have hcard := iso_tripleInterThreeCount_eq e
  rw [pgThreeTwoBlocks_eq_mask, pgThreeTwoSwitchedOne_eq_mask,
    tripleInterThreeCount_blocksOfMask15, tripleInterThreeCount_blocksOfMask15] at hcard
  have h0 : fastTripleCount15 pgMask0 = 210 := by decide
  have h1 : fastTripleCount15 pgMask1 = 114 := by decide
  omega

/-- Concrete non-isomorphism witness for switching `{0, 1, 3, 6}` on `PG(3, 2)`. -/
theorem nonIso_pgThreeTwo_switchBlocks_four :
    IsSwitchingSet pgThreeTwoBlocks ({0, 1, 3, 6} : Finset (Fin 15)) ∧
      2 < ({0, 1, 3, 6} : Finset (Fin 15)).card ∧
      IsEmpty (Iso pgThreeTwoBlocks pgThreeTwoSwitchedOne) :=
  ⟨isSwitchingSet_pgThreeTwo_four, by decide, isEmpty_iso_pgThreeTwo_switchedOne⟩

/-- Switching a symmetric `2`-design with respect to a switching set of cardinality greater than
`2` can produce a non-isomorphic design. -/
theorem exists_nonIso_switchBlocks_of_two_lt_card :
    ∃ (P B : Type) (_ : Fintype P) (_ : Fintype B) (blocks : B → Finset P)
      (B₁ : Finset B) (v k l : ℕ),
      IsSymmetricTwoDesign blocks v k l ∧ IsSwitchingSet blocks B₁ ∧ 2 < B₁.card ∧
        IsEmpty (Iso blocks (switchBlocks blocks B₁)) :=
  ⟨Fin 15, Fin 15, inferInstance, inferInstance, pgThreeTwoBlocks, {0, 1, 3, 6}, 15, 7, 3,
    isSymmetricTwoDesign_pgThreeTwo, isSwitchingSet_pgThreeTwo_four, by decide,
    isEmpty_iso_pgThreeTwo_switchedOne⟩

private lemma autToPointPerm_injective_of_injective {P B : Type*} {blocks : B → Finset P}
    (hinj : Function.Injective blocks) : Function.Injective (autToPointPerm blocks) := by
  rw [injective_iff_map_eq_one]; intro g hg
  have hpt : ∀ x : P, g.pointEquiv x = x := fun x ↦ by
    simpa [autToPointPerm_apply] using Equiv.Perm.ext_iff.mp hg x
  have hblk : ∀ b : B, Aut.blockEquiv g b = b := fun b ↦ hinj <| by
    ext x; have hmem := Aut.mem_blocks_iff g x b; rwa [hpt x] at hmem
  ext x
  · exact hpt x
  · obtain ⟨b, rfl⟩ := (Line.equiv blocks).symm.surjective x
    have hb := hblk b; rw [Aut.blockEquiv_def, Iso.blockEquiv_def] at hb
    simpa using congrArg (Line.equiv blocks).symm hb

private lemma perm_pow_fix_of_mapsTo {α : Type*} {π : Equiv.Perm α}
    {S : Finset α} {n m : ℕ} (hcard : S.card = n) (hmap : ∀ x ∈ S, π x ∈ S)
    (hdvd : ∀ d, 1 ≤ d → d ≤ n → d ∣ m) {x : α} (hx : x ∈ S) : (π ^ m) x = x := by
  have hperiod : ∃ d, (1 ≤ d ∧ d ≤ n) ∧ (π ^ d) x = x := by
    have hmem : ∀ k : ℕ, (π ^ k) x ∈ S := fun k ↦ by
      induction k with
      | zero => simpa using hx
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hmap _ ih
    let f : Fin (n + 1) → S := fun k ↦ ⟨(π ^ k.1) x, hmem k.1⟩
    have hlt : Fintype.card S < Fintype.card (Fin (n + 1)) := by
      rw [Fintype.card_coe, hcard, Fintype.card_fin]; omega
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
    have hval : (π ^ i.1) x = (π ^ j.1) x := congrArg Subtype.val heq
    rcases lt_trichotomy i.1 j.1 with hlt' | heq' | hgt'
    · refine ⟨j.1 - i.1, ⟨by omega, by omega⟩, (π ^ i.1).injective ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hlt'.le, hval]
    · exact (hij (Fin.ext heq')).elim
    · refine ⟨i.1 - j.1, ⟨by omega, by omega⟩, (π ^ j.1).injective ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hgt'.le, ← hval]
  obtain ⟨d, ⟨hd1, hdn⟩, hdx⟩ := hperiod
  obtain ⟨q, rfl⟩ := hdvd d hd1 hdn
  clear hdvd
  induction q with
  | zero => simp
  | succ q ih => rw [mul_add, mul_one, pow_add, Equiv.Perm.mul_apply, hdx, ih]

/-- Point permutation of order `7` on `Fin 15` preserving `pgThreeTwoBlocks`. -/
def pgThreeTwoOrderSevenPtPerm : Equiv.Perm (Fin 15) where
  toFun := ![1, 3, 5, 2, 0, 6, 4, 7, 9, 11, 13, 10, 8, 14, 12]
  invFun := ![4, 0, 3, 1, 6, 2, 5, 7, 12, 8, 11, 9, 14, 10, 13]
  left_inv x := by revert x; decide
  right_inv x := by revert x; decide

/-- Contragredient block permutation of order `7` on `Fin 15` preserving `pgThreeTwoBlocks`. -/
def pgThreeTwoOrderSevenBlkPerm : Equiv.Perm (Fin 15) where
  toFun := ![2, 3, 6, 0, 1, 4, 5, 7, 10, 11, 14, 8, 9, 12, 13]
  invFun := ![3, 4, 0, 1, 5, 6, 2, 7, 11, 12, 8, 9, 13, 14, 10]
  left_inv b := by revert b; decide
  right_inv b := by revert b; decide

/-- Incidence compatibility of `pgThreeTwoOrderSevenPtPerm` and `pgThreeTwoOrderSevenBlkPerm`. -/
lemma pgThreeTwoOrderSeven_mem_iff (x b : Fin 15) :
    pgThreeTwoOrderSevenPtPerm x ∈ pgThreeTwoBlocks (pgThreeTwoOrderSevenBlkPerm b) ↔
      x ∈ pgThreeTwoBlocks b := by revert x b; decide

/-- Explicit order-`7` automorphism of `pgThreeTwoBlocks`. -/
def pgThreeTwoOrderSevenAut : Aut pgThreeTwoBlocks :=
  Aut.mkOfEquivs pgThreeTwoOrderSevenPtPerm pgThreeTwoOrderSevenBlkPerm
    pgThreeTwoOrderSeven_mem_iff

/-- Definitional unfolding of `pgThreeTwoOrderSevenAut`. -/
lemma pgThreeTwoOrderSevenAut_def :
    pgThreeTwoOrderSevenAut = Aut.mkOfEquivs pgThreeTwoOrderSevenPtPerm
      pgThreeTwoOrderSevenBlkPerm pgThreeTwoOrderSeven_mem_iff := rfl

private lemma pointEquiv_pgThreeTwoOrderSevenAut :
    pgThreeTwoOrderSevenAut.pointEquiv = pgThreeTwoOrderSevenPtPerm := by
  rw [pgThreeTwoOrderSevenAut_def, Aut.toIso_mkOfEquivs, Iso.pointEquiv_mkOfEquivs]

/-- `pgThreeTwoOrderSevenAut` satisfies `g ^ 7 = 1`. -/
theorem pgThreeTwoOrderSevenAut_pow_seven : pgThreeTwoOrderSevenAut ^ 7 = 1 := by
  apply autToPointPerm_injective_of_injective isSymmetricTwoDesign_pgThreeTwo.injective_blocks
  rw [map_pow, map_one, autToPointPerm_apply, pointEquiv_pgThreeTwoOrderSevenAut]
  apply Equiv.Perm.ext; intro x; revert x; decide

/-- `pgThreeTwoOrderSevenAut` is nontrivial. -/
theorem pgThreeTwoOrderSevenAut_ne_one : pgThreeTwoOrderSevenAut ≠ 1 := by
  intro h
  have h0 : pgThreeTwoOrderSevenAut.pointEquiv 0 = (1 : Aut pgThreeTwoBlocks).pointEquiv 0 :=
    congrArg (fun g ↦ g.pointEquiv 0) h
  rw [pointEquiv_pgThreeTwoOrderSevenAut] at h0; revert h0; decide

private lemma sw1_corePts_iff (p : Fin 15) :
    p ∈ ({6, 7, 14} : Finset (Fin 15)) ↔ fastPointDeg15 pgMask1 p = 42 := by revert p; decide

private lemma sw1_coreBlks_iff (b : Fin 15) :
    b ∈ ({2, 4, 5} : Finset (Fin 15)) ↔
      ({6, 7, 14} : Finset (Fin 15)) ⊆ blocksOfMask15 pgMask1 b := by revert b; decide

private lemma sw1_partition_univ (x : Fin 15) :
    x ∈ ({6, 7, 14} : Finset (Fin 15)) ∨ x ∈ blocksOfMask15 pgMask1 2 \ {6, 7, 14} ∨
      x ∈ blocksOfMask15 pgMask1 4 \ {6, 7, 14} ∨ x ∈ blocksOfMask15 pgMask1 5 \ {6, 7, 14} := by
  revert x; decide

private lemma dvd_six_of_le_three (d : ℕ) (h1 : 1 ≤ d) (h3 : d ≤ 3) : d ∣ 6 := by
  interval_cases d <;> decide

private lemma dvd_twelve_of_le_four (d : ℕ) (h1 : 1 ≤ d) (h4 : d ≤ 4) : d ∣ 12 := by
  interval_cases d <;> decide

/-- Every automorphism of `pgThreeTwoSwitchedOne` has order dividing `72`. -/
theorem aut_pgThreeTwoSwitchedOne_pow_seventyTwo (g : Aut pgThreeTwoSwitchedOne) :
    g ^ 72 = 1 := by
  have hdeg : ∀ (k : Aut pgThreeTwoSwitchedOne) (p : Fin 15),
      fastPointDeg15 pgMask1 (k.pointEquiv p) = fastPointDeg15 pgMask1 p := fun k p ↦ by
    rw [← tripleInterThreePointDeg_blocksOfMask15, ← tripleInterThreePointDeg_blocksOfMask15,
      ← pgThreeTwoSwitchedOne_eq_mask]
    exact iso_tripleInterThreePointDeg_eq k.toIso p
  have hcore_pt : ∀ (k : Aut pgThreeTwoSwitchedOne) (p : Fin 15),
      p ∈ ({6, 7, 14} : Finset (Fin 15)) → k.pointEquiv p ∈ ({6, 7, 14} : Finset (Fin 15)) :=
    fun k p hp ↦ (sw1_corePts_iff _).mpr ((hdeg k p).trans ((sw1_corePts_iff p).mp hp))
  have hcore_blk : ∀ b ∈ ({2, 4, 5} : Finset (Fin 15)),
      Aut.blockEquiv g b ∈ ({2, 4, 5} : Finset (Fin 15)) := fun b hb ↦ by
    rw [sw1_coreBlks_iff, ← pgThreeTwoSwitchedOne_eq_mask]; intro y hy
    have hsub := (sw1_coreBlks_iff b).mp hb (hcore_pt g⁻¹ y hy)
    rw [← pgThreeTwoSwitchedOne_eq_mask] at hsub
    exact (Aut.mem_blocks_symm_iff g y b).mp hsub
  let h := g ^ 6
  have hh_pt : ∀ p ∈ ({6, 7, 14} : Finset (Fin 15)), h.pointEquiv p = p := fun p hp ↦ by
    rw [show h.pointEquiv = g.pointEquiv ^ 6 by
      rw [← autToPointPerm_apply, map_pow, autToPointPerm_apply]]
    exact perm_pow_fix_of_mapsTo (by decide) (hcore_pt g) dvd_six_of_le_three hp
  have hh_blk : ∀ b ∈ ({2, 4, 5} : Finset (Fin 15)), Aut.blockEquiv h b = b := fun b hb ↦ by
    rw [show Aut.blockEquiv h = Aut.blockEquiv g ^ 6 by
      rw [← autToBlockPerm_apply, map_pow, autToBlockPerm_apply]]
    exact perm_pow_fix_of_mapsTo (by decide) hcore_blk dvd_six_of_le_three hb
  have hh_sdiff : ∀ b ∈ ({2, 4, 5} : Finset (Fin 15)),
      ∀ x ∈ blocksOfMask15 pgMask1 b \ {6, 7, 14},
        h.pointEquiv x ∈ blocksOfMask15 pgMask1 b \ {6, 7, 14} := fun b hb x hx ↦ by
    rcases Finset.mem_sdiff.mp hx with ⟨hxb, hxnot⟩
    rw [Finset.mem_sdiff, ← pgThreeTwoSwitchedOne_eq_mask]
    rw [← pgThreeTwoSwitchedOne_eq_mask] at hxb
    refine ⟨?_, fun hmem ↦ hxnot ((h.pointEquiv.injective (hh_pt _ hmem)) ▸ hmem)⟩
    have h1 := (Aut.mem_blocks_iff h x b).mpr hxb; rwa [hh_blk b hb] at h1
  apply autToPointPerm_injective_of_injective
    isSymmetricTwoDesign_pgThreeTwoSwitchedOne.injective_blocks
  rw [show (72 : ℕ) = 6 * 12 by decide, pow_mul, map_pow, map_one, autToPointPerm_apply]
  change h.pointEquiv ^ 12 = 1
  apply Equiv.Perm.ext; intro x; simp only [Equiv.Perm.one_apply]
  rcases sw1_partition_univ x with hx | hx2 | hx4 | hx5
  · exact perm_pow_fix_of_mapsTo (n := 3) (m := 12) (by decide) (hcore_pt h)
      (fun d h1 h3 ↦ dvd_trans (dvd_six_of_le_three d h1 h3) ⟨2, rfl⟩) hx
  · exact perm_pow_fix_of_mapsTo (n := 4) (m := 12) (by decide)
      (hh_sdiff 2 (by decide)) dvd_twelve_of_le_four hx2
  · exact perm_pow_fix_of_mapsTo (n := 4) (m := 12) (by decide)
      (hh_sdiff 4 (by decide)) dvd_twelve_of_le_four hx4
  · exact perm_pow_fix_of_mapsTo (n := 4) (m := 12) (by decide)
      (hh_sdiff 5 (by decide)) dvd_twelve_of_le_four hx5

/-- The full automorphism groups of `pgThreeTwoBlocks` and `pgThreeTwoSwitchedOne` are not
isomorphic. -/
theorem isEmpty_autMulEquiv_pgThreeTwo_switchedOne :
    IsEmpty (Aut pgThreeTwoBlocks ≃* Aut pgThreeTwoSwitchedOne) := by
  refine ⟨fun φ ↦ pgThreeTwoOrderSevenAut_ne_one ?_⟩
  let g₀ := pgThreeTwoOrderSevenAut
  have hg7 : g₀ ^ 7 = 1 := pgThreeTwoOrderSevenAut_pow_seven
  have hg72 : g₀ ^ 72 = 1 := φ.injective <| by
    rw [map_pow, map_one]; exact aut_pgThreeTwoSwitchedOne_pow_seventyTwo (φ g₀)
  have h217 : 72 * 3 + 1 = 7 * 31 := by decide
  calc g₀ = (g₀ ^ 72) ^ 3 * g₀ := by rw [hg72]; simp
    _ = g₀ ^ (72 * 3 + 1) := by rw [← pow_mul, ← pow_succ]
    _ = (g₀ ^ 7) ^ 31 := by rw [h217, pow_mul]
    _ = 1 := by rw [hg7, one_pow]

/-- Design switching does not preserve the isomorphism type of the full automorphism group of a
symmetric `2`-design. -/
theorem exists_isSwitchingEquivalent_not_nonempty_autMulEquiv :
    ∃ (P B : Type) (_ : Fintype P) (_ : Fintype B) (blocks₁ blocks₂ : B → Finset P) (v k l : ℕ),
      IsSymmetricTwoDesign blocks₁ v k l ∧ IsSymmetricTwoDesign blocks₂ v k l ∧
        IsSwitchingEquivalent blocks₁ blocks₂ ∧ ¬ Nonempty (Aut blocks₁ ≃* Aut blocks₂) :=
  ⟨Fin 15, Fin 15, inferInstance, inferInstance, pgThreeTwoBlocks, pgThreeTwoSwitchedOne,
    15, 7, 3, isSymmetricTwoDesign_pgThreeTwo, isSymmetricTwoDesign_pgThreeTwoSwitchedOne,
    isSwitchingEquivalent_pgThreeTwo_switchedOne,
    not_nonempty_iff.mpr isEmpty_autMulEquiv_pgThreeTwo_switchedOne⟩

private lemma pgSwitchedThree_pointDeg_le_eighteen (p : Fin 15) :
    fastPointDeg15 pgMask3 p ≤ 18 := by revert p; decide

private lemma pgDualSwitchedThree_pointDeg_two :
    fastPointDeg15 pgDualMask3 2 = 42 := by decide

/-- `pgThreeTwoSwitchedThree` is not self-dual: every point lies in at most `3` (`18 / 6`)
size-`3` triple-block intersections, whereas point `2` of its dual lies in `7` (`42 / 6`). -/
theorem not_isSelfDual_pgThreeTwoSwitchedThree : ¬ IsSelfDual pgThreeTwoSwitchedThree := by
  rintro ⟨e⟩
  let x₀ : Fin 15 := e.symm.pointEquiv 2
  have hdeg : tripleInterThreePointDeg pgThreeTwoSwitchedThree x₀ =
      tripleInterThreePointDeg (dualBlocks pgThreeTwoSwitchedThree) 2 :=
    iso_tripleInterThreePointDeg_eq e.symm 2
  rw [dualBlocks_pgThreeTwoSwitchedThree_eq_mask, pgThreeTwoSwitchedThree_eq_mask,
    tripleInterThreePointDeg_blocksOfMask15, tripleInterThreePointDeg_blocksOfMask15,
    pgDualSwitchedThree_pointDeg_two] at hdeg
  have hle := pgSwitchedThree_pointDeg_le_eighteen x₀
  omega

/-- Design switching does not preserve self-duality of symmetric `2`-designs. -/
theorem exists_isSwitchingEquivalent_not_isSelfDual :
    ∃ (P B : Type) (_ : Fintype P) (_ : Fintype B) (blocks₁ blocks₂ : B → Finset P) (v k l : ℕ),
      IsSymmetricTwoDesign blocks₁ v k l ∧ IsSymmetricTwoDesign blocks₂ v k l ∧
        IsSwitchingEquivalent blocks₁ blocks₂ ∧ IsSelfDual blocks₁ ∧ ¬ IsSelfDual blocks₂ :=
  ⟨Fin 15, Fin 15, inferInstance, inferInstance, pgThreeTwoBlocks, pgThreeTwoSwitchedThree,
    15, 7, 3, isSymmetricTwoDesign_pgThreeTwo, isSymmetricTwoDesign_pgThreeTwoSwitchedThree,
    isSwitchingEquivalent_pgThreeTwo_switchedThree, isSelfDual_pgThreeTwo,
    not_isSelfDual_pgThreeTwoSwitchedThree⟩

private lemma card_derivedBlocks_inter_blocksOfMask15 (m : Fin 15 → ℕ) (b₀ : Fin 15)
    (b₁ b₂ : {b : Fin 15 // b ≠ b₀}) :
    (derivedBlocks (blocksOfMask15 m) b₀ b₁ ∩ derivedBlocks (blocksOfMask15 m) b₀ b₂).card =
      pop15 (m b₀ &&& m b₁.1 &&& m b₂.1) := by
  rw [← card_blocksOfMask15_inter3_eq]
  refine Finset.card_bij (fun p _ ↦ p.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · intro p hp
    rcases Finset.mem_inter.mp hp with ⟨h1, h2⟩
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_inter.mpr ⟨p.2, mem_derivedBlocks_iff.mp h1⟩, mem_derivedBlocks_iff.mp h2⟩
  · intro x hx
    rcases Finset.mem_inter.mp hx with ⟨h01, h2⟩
    rcases Finset.mem_inter.mp h01 with ⟨h0, h1⟩
    exact ⟨⟨x, h0⟩, Finset.mem_inter.mpr ⟨mem_derivedBlocks_iff.mpr h1,
      mem_derivedBlocks_iff.mpr h2⟩, rfl⟩

/-- Every derived `2-(7, 3, 2)` design of `pgThreeTwoBlocks` is quasi-symmetric with intersection
numbers `1` and `3`. -/
theorem isQuasiSymmetric_derivedBlocks_pgThreeTwo (b₀ : Fin 15) :
    IsQuasiSymmetric (derivedBlocks pgThreeTwoBlocks b₀) := by
  have h13 : ∀ c₁ c₂ : Fin 15, c₁ ≠ b₀ → c₂ ≠ b₀ → c₁ ≠ c₂ →
      pop15 (pgMask0 b₀ &&& pgMask0 c₁ &&& pgMask0 c₂) = 1 ∨
        pop15 (pgMask0 b₀ &&& pgMask0 c₁ &&& pgMask0 c₂) = 3 := by
    revert b₀; decide
  rw [pgThreeTwoBlocks_eq_mask, isQuasiSymmetric_iff_inter]
  refine ⟨1, 3, fun b₁ b₂ hne ↦ ?_⟩
  rw [card_derivedBlocks_inter_blocksOfMask15]
  exact h13 b₁.1 b₂.1 b₁.2 b₂.2 fun h ↦ hne (Subtype.ext h)

/-- None of the `15` derived `2-(7, 3, 2)` designs of `dualBlocks pgThreeTwoSwitchedThree` is
quasi-symmetric. -/
theorem not_isQuasiSymmetric_derivedBlocks_dual_pgThreeTwoSwitchedThree (b₀ : Fin 15) :
    ¬ IsQuasiSymmetric (derivedBlocks (dualBlocks pgThreeTwoSwitchedThree) b₀) := by
  have h3vals : ∀ r ∈ ({0, 1, 2} : Finset ℕ), ∃ c₁ c₂ : Fin 15,
      c₁ ≠ b₀ ∧ c₂ ≠ b₀ ∧ c₁ ≠ c₂ ∧
        pop15 (pgDualMask3 b₀ &&& pgDualMask3 c₁ &&& pgDualMask3 c₂) = r := by
    revert b₀; decide
  rw [dualBlocks_pgThreeTwoSwitchedThree_eq_mask, isQuasiSymmetric_iff_inter]
  rintro ⟨x, y, hxy⟩
  have hmem : ∀ r ∈ ({0, 1, 2} : Finset ℕ), r = x ∨ r = y := fun r hr ↦ by
    obtain ⟨c₁, c₂, hc₁, hc₂, hne, hpop⟩ := h3vals r hr
    have hcard := hxy (b₁ := ⟨c₁, hc₁⟩) (b₂ := ⟨c₂, hc₂⟩) fun h ↦ hne (congrArg Subtype.val h)
    rwa [card_derivedBlocks_inter_blocksOfMask15, hpop] at hcard
  have h0 := hmem 0 (by decide)
  have h1 := hmem 1 (by decide)
  have h2 := hmem 2 (by decide)
  omega

/-- Derived-design non-isomorphism witness (`isEmpty_iso_of_not_isQuasiSymmetric_derivedBlocks`):
`dualBlocks pgThreeTwoSwitchedThree` is non-isomorphic to `pgThreeTwoBlocks` because none of its
derived designs is quasi-symmetric, whereas every derived design of `pgThreeTwoBlocks` is. -/
theorem isEmpty_iso_dual_pgThreeTwoSwitchedThree_pgThreeTwo :
    IsEmpty (Iso (dualBlocks pgThreeTwoSwitchedThree) pgThreeTwoBlocks) :=
  isEmpty_iso_of_not_isQuasiSymmetric_derivedBlocks
    not_isQuasiSymmetric_derivedBlocks_dual_pgThreeTwoSwitchedThree
    ⟨0, isQuasiSymmetric_derivedBlocks_pgThreeTwo 0⟩

end ProjectiveSpaceThreeTwo

end Papers.arxiv_2108_02529

end
