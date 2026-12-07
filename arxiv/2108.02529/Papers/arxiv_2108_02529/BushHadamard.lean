module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Andrea Švob, "Switching for
   2-designs", arXiv:2108.02529, https://arxiv.org/abs/2108.02529. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_02529.RegularHadamard
public import Papers.arxiv_2108_02529.Switching

/-!
# Bush-Type Hadamard Matrices and Switching

This module formalizes Bush-type Hadamard matrices of order `4 * n ^ 2`, their regularity and
associated symmetric `2-(4n^2, 2n^2 - n, n^2 - n)` Menon designs, the `2 * n` diagonal-block
switching sets, multi-subset Bush switching, and block-negacyclic preservation from
`arXiv:2108.02529v2` (Section 3.2, lines 287–339), under standard Lean axioms.

## Main declarations

- `IsBushHadamard`, `isBushHadamard_iff`, `IsBushHadamard.isRegularHadamardWith`,
  `IsBushHadamard.isSymmetricTwoDesign_menonBlocks`: Bush-type Hadamard matrices of order
  `4 * n ^ 2`, regularity (`2 * n`), and induced Menon symmetric `2`-designs (`2 ≤ n`).
- `bushBlockRow`, `card_bushBlockRow`, `disjoint_bushBlockRow`, `pairwiseDisjoint_bushBlockRow`:
  the `2 * n` pairwise-disjoint block-row subsets of cardinality `2 * n`.
- `switchBushMatrix`, `IsBushHadamard.isSwitchingSetWith_bushBlockRow`,
  `IsBushHadamard.isSwitchingSet_bushBlockRow`, `IsBushHadamard.switchBushMatrix`,
  `IsBushHadamard.menonBlocksOfHadamard_switchBushMatrix_insert`,
  `IsBushHadamard.isSwitchingEquivalent_menonBlocks_switchBushMatrix`,
  `IsBushHadamard.injective_switchBushMatrix`,
  `IsBushHadamard.injective_menonBlocks_switchBushMatrix`,
  `IsBushHadamard.ncard_range_menonBlocks_switchBushMatrix`,
  `IsBushHadamard.ncard_image_nonempty_menonBlocks_switchBushMatrix`: Bush switching, preservation
  of Bush-type structure, switching equivalence, injectivity, and counts `2 ^ (2 * n)` and
  `2 ^ (2 * n) - 1`.
- `IsBlockNegacyclic`, `IsBlockNegacyclic.switchBushMatrix_univ`, `bushMatrixEquiv`,
  `IsBushHadamard.isHadamard_reindex`: block-negacyclic preservation on `Finset.univ` and
  flattening to `Fin (4 * n ^ 2)`.
- `walshFourMatrix`, `bushOfNormalizedHadamard`, `isBushHadamard_bushOfNormalizedHadamard`,
  `bushSixteenWitness`, `bushSixteenWitness_properties`, `blockNegacyclicBushFour`,
  `blockNegacyclicBushFour_properties`: Kharaghani-type construction and concrete witnesses.

## Source correspondence

- `main.tex` (`arXiv:2108.02529v2`):
  - Section `` (lines 287–305): `IsBushHadamard`, `bushBlockRow`,
    `switchBushMatrix`, `IsBushHadamard.isSymmetricTwoDesign_menonBlocks`,
    `IsBushHadamard.isSwitchingEquivalent_menonBlocks_switchBushMatrix`,
    `IsBushHadamard.ncard_range_menonBlocks_switchBushMatrix`, `bushOfNormalizedHadamard`.
  - Example `` (line 316): `IsBlockNegacyclic`,
    `IsBlockNegacyclic.switchBushMatrix_univ`.

## Formalization Notes

- Section `` (line 304) writes `2^n - 1` designs when switching subsets of the
  `2n` diagonal-block switching sets; the `2n` pairwise-disjoint switching sets yield
  `2 ^ (2 * n)` distinct designs (`2 ^ (2 * n) - 1` from nonempty subsets), matching `64 = 2 ^ 6`
  (`n = 3`) and `1024 = 2 ^ 10` (`n = 5`) in Examples ``–``.
- Section `` (line 301) implicitly requires `2 ≤ n` so `(4n^2, 2n^2 - n, n^2 - n)`
  satisfies `1 < k < v - 1` (`n = 1` gives `k = 1`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2108_02529

private lemma isRegularInt_of_ne_zero {z : ℤ} (hz : z ≠ 0) : IsRegular z :=
  ⟨fun _ _ h ↦ mul_left_cancel₀ hz h, fun _ _ h ↦ mul_right_cancel₀ hz h⟩

private lemma sign_mul_sign_mem {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

section BushTypeHadamard

/-- A square integer matrix `H` indexed by `Fin (2 * n) × Fin (2 * n)` is a Bush-type Hadamard
matrix of order `4 * n ^ 2` if `H.IsHadamard`, every diagonal `(2n × 2n)` block `H_{i, i}` is
the all-ones matrix, and every off-diagonal `(2n × 2n)` block `H_{i, j}` (`i ≠ j`) has zero row
and column sums. -/
def IsBushHadamard (n : ℕ)
    (H : Matrix (Fin (2 * n) × Fin (2 * n)) (Fin (2 * n) × Fin (2 * n)) ℤ) : Prop :=
  H.IsHadamard ∧ (∀ i a b, H (i, a) (i, b) = 1) ∧
    ∀ i j, i ≠ j → (∀ a, ∑ b, H (i, a) (j, b) = 0) ∧ (∀ b, ∑ a, H (i, a) (j, b) = 0)

/-- Definitional unfolding of `IsBushHadamard`. -/
lemma isBushHadamard_def (n : ℕ)
    (H : Matrix (Fin (2 * n) × Fin (2 * n)) (Fin (2 * n) × Fin (2 * n)) ℤ) :
    IsBushHadamard n H =
      (H.IsHadamard ∧ (∀ i a b, H (i, a) (i, b) = 1) ∧
        ∀ i j, i ≠ j → (∀ a, ∑ b, H (i, a) (j, b) = 0) ∧ (∀ b, ∑ a, H (i, a) (j, b) = 0)) := rfl

/-- Characterization of `IsBushHadamard`. -/
@[simp, grind =]
lemma isBushHadamard_iff {n : ℕ}
    {H : Matrix (Fin (2 * n) × Fin (2 * n)) (Fin (2 * n) × Fin (2 * n)) ℤ} :
    IsBushHadamard n H ↔
      H.IsHadamard ∧ (∀ i a b, H (i, a) (i, b) = 1) ∧
        ∀ i j, i ≠ j → (∀ a, ∑ b, H (i, a) (j, b) = 0) ∧ (∀ b, ∑ a, H (i, a) (j, b) = 0) :=
  Iff.rfl

namespace IsBushHadamard

variable {n : ℕ} {H : Matrix (Fin (2 * n) × Fin (2 * n)) (Fin (2 * n) × Fin (2 * n)) ℤ}

/-- Every Bush-type Hadamard matrix is a Hadamard matrix. -/
lemma isHadamard (hH : IsBushHadamard n H) : H.IsHadamard := hH.1

/-- Every diagonal block of a Bush-type Hadamard matrix is all ones. -/
lemma diag_eq_one (hH : IsBushHadamard n H) (i a b : Fin (2 * n)) : H (i, a) (i, b) = 1 :=
  hH.2.1 i a b

/-- Every off-diagonal block `(i, j)` (`i ≠ j`) has zero row sums. -/
lemma offDiag_row_sum_eq_zero (hH : IsBushHadamard n H) {i j : Fin (2 * n)} (hij : i ≠ j)
    (a : Fin (2 * n)) : ∑ b : Fin (2 * n), H (i, a) (j, b) = 0 := (hH.2.2 i j hij).1 a

/-- Every off-diagonal block `(i, j)` (`i ≠ j`) has zero column sums. -/
lemma offDiag_col_sum_eq_zero (hH : IsBushHadamard n H) {i j : Fin (2 * n)} (hij : i ≠ j)
    (b : Fin (2 * n)) : ∑ a : Fin (2 * n), H (i, a) (j, b) = 0 := (hH.2.2 i j hij).2 b

/-- Every Bush-type Hadamard matrix of order `4 * n ^ 2` is regular Hadamard with constant row
and column sum `2 * n`. -/
theorem isRegularHadamardWith (hH : IsBushHadamard n H) : IsRegularHadamardWith H (2 * n : ℤ) := by
  refine ⟨hH.isHadamard, fun ⟨i, a⟩ ↦ ?_, fun ⟨j, b⟩ ↦ ?_⟩
  · rw [Fintype.sum_prod_type, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hoff : ∑ j ∈ Finset.univ.erase i, ∑ b : Fin (2 * n), H (i, a) (j, b) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hH.offDiag_row_sum_eq_zero (Finset.ne_of_mem_erase hj).symm a
    simp [hH.diag_eq_one i a, hoff]
  · rw [Fintype.sum_prod_type, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hoff : ∑ i ∈ Finset.univ.erase j, ∑ a : Fin (2 * n), H (i, a) (j, b) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ hH.offDiag_col_sum_eq_zero (Finset.ne_of_mem_erase hi) b
    simp [hH.diag_eq_one j, hoff]

/-- For `2 ≤ n`, the Menon design `menonBlocksOfHadamard H` of a Bush-type Hadamard matrix of
order `4 * n ^ 2` is a symmetric `2-(4n^2, 2n^2 - n, n^2 - n)` design. -/
theorem isSymmetricTwoDesign_menonBlocks (hH : IsBushHadamard n H) (hn : 2 ≤ n) :
    IsSymmetricTwoDesign (menonBlocksOfHadamard H) (4 * n ^ 2) (2 * n ^ 2 - n) (n ^ 2 - n) := by
  have hcard : Fintype.card (Fin (2 * n) × Fin (2 * n)) = 4 * n ^ 2 := by
    simp only [Fintype.card_prod, Fintype.card_fin]; ring
  exact hH.isRegularHadamardWith.isSymmetricTwoDesign_menonBlocks hn hcard

end IsBushHadamard

end BushTypeHadamard

section BushSwitchingSets

/-- The `s`-th block row `{(s, a) | a : Fin (2 * n)}` in `Fin (2 * n) × Fin (2 * n)`. -/
def bushBlockRow (n : ℕ) (s : Fin (2 * n)) : Finset (Fin (2 * n) × Fin (2 * n)) :=
  Finset.univ.filter fun p ↦ p.1 = s

/-- Definitional unfolding of `bushBlockRow`. -/
lemma bushBlockRow_def (n : ℕ) (s : Fin (2 * n)) :
    bushBlockRow n s = Finset.univ.filter fun p ↦ p.1 = s := rfl

/-- Membership in `bushBlockRow n s`. -/
@[simp, grind =]
lemma mem_bushBlockRow_iff {n : ℕ} {s : Fin (2 * n)} {p : Fin (2 * n) × Fin (2 * n)} :
    p ∈ bushBlockRow n s ↔ p.1 = s := by simp [bushBlockRow_def]

/-- Each block row `bushBlockRow n s` has cardinality `2 * n`. -/
lemma card_bushBlockRow (n : ℕ) (s : Fin (2 * n)) : (bushBlockRow n s).card = 2 * n := by
  have hbij : (bushBlockRow n s).card = (Finset.univ : Finset (Fin (2 * n))).card := by
    refine Finset.card_bij (fun p _ ↦ p.2) (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ h2 ↦ ?_) (fun b _ ↦ ⟨(s, b), mem_bushBlockRow_iff.mpr rfl, rfl⟩)
    exact Prod.ext ((mem_bushBlockRow_iff.mp hp₁).trans (mem_bushBlockRow_iff.mp hp₂).symm) h2
  simpa using hbij

/-- Distinct block rows `bushBlockRow n s₁` and `bushBlockRow n s₂` are disjoint. -/
lemma disjoint_bushBlockRow {n : ℕ} {s₁ s₂ : Fin (2 * n)} (hne : s₁ ≠ s₂) :
    Disjoint (bushBlockRow n s₁) (bushBlockRow n s₂) :=
  Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦
    hne ((mem_bushBlockRow_iff.mp hp₁).symm.trans (mem_bushBlockRow_iff.mp hp₂))

/-- The `2 * n` block rows `bushBlockRow n s` are pairwise disjoint. -/
lemma pairwiseDisjoint_bushBlockRow (n : ℕ) :
    (Set.univ : Set (Fin (2 * n))).PairwiseDisjoint (bushBlockRow n) :=
  fun _ _ _ _ hne ↦ disjoint_bushBlockRow hne

end BushSwitchingSets

section BushMatrixSwitching

/-- Switching the `S`-indexed block rows of a `Fin (2 * n) × Fin (2 * n)` matrix `H` on their
off-diagonal blocks: negates `H p q` whenever `p.1 ∈ S` and `p.1 ≠ q.1`. -/
def switchBushMatrix (n : ℕ)
    (H : Matrix (Fin (2 * n) × Fin (2 * n)) (Fin (2 * n) × Fin (2 * n)) ℤ)
    (S : Finset (Fin (2 * n))) :
    Matrix (Fin (2 * n) × Fin (2 * n)) (Fin (2 * n) × Fin (2 * n)) ℤ :=
  Matrix.of fun p q ↦ if p.1 ∈ S ∧ p.1 ≠ q.1 then -H p q else H p q

/-- Definitional unfolding of `switchBushMatrix`. -/
lemma switchBushMatrix_def (n : ℕ)
    (H : Matrix (Fin (2 * n) × Fin (2 * n)) (Fin (2 * n) × Fin (2 * n)) ℤ)
    (S : Finset (Fin (2 * n))) :
    switchBushMatrix n H S =
      Matrix.of fun p q ↦ if p.1 ∈ S ∧ p.1 ≠ q.1 then -H p q else H p q := rfl

/-- Entry evaluation of `switchBushMatrix`. -/
@[simp, grind =]
lemma switchBushMatrix_apply (n : ℕ)
    (H : Matrix (Fin (2 * n) × Fin (2 * n)) (Fin (2 * n) × Fin (2 * n)) ℤ)
    (S : Finset (Fin (2 * n))) (p q : Fin (2 * n) × Fin (2 * n)) :
    switchBushMatrix n H S p q = if p.1 ∈ S ∧ p.1 ≠ q.1 then -H p q else H p q := rfl

/-- Switching no block rows leaves `H` unchanged. -/
@[simp]
lemma switchBushMatrix_empty (n : ℕ)
    (H : Matrix (Fin (2 * n) × Fin (2 * n)) (Fin (2 * n) × Fin (2 * n)) ℤ) :
    switchBushMatrix n H ∅ = H := by ext p q; simp

namespace IsBushHadamard

variable {n : ℕ} {H : Matrix (Fin (2 * n) × Fin (2 * n)) (Fin (2 * n) × Fin (2 * n)) ℤ}

/-- Each block row `bushBlockRow n s` is a switching set of `menonBlocksOfHadamard H` with
zero-point set `P₁ = bushBlockRow n s` and one-point set `P₂ = ∅`. -/
theorem isSwitchingSetWith_bushBlockRow (hH : IsBushHadamard n H) (s : Fin (2 * n)) :
    IsSwitchingSetWith (menonBlocksOfHadamard H)
      (bushBlockRow n s) (bushBlockRow n s) ∅ := by
  rw [isSwitchingSetWith_iff_filter]
  refine ⟨fun p hp b hb ↦ ?_, fun _ hp ↦ (Finset.notMem_empty _ hp).elim, fun p hp₁ _ ↦ ?_⟩
  · rw [mem_bushBlockRow_iff] at hp hb
    have hb' : b = (s, b.2) := Prod.ext hb rfl
    have hp' : p = (s, p.2) := Prod.ext hp rfl
    rw [mem_menonBlocksOfHadamard_iff, hb', hp', hH.diag_eq_one s b.2 p.2]
    decide
  · rw [mem_bushBlockRow_iff] at hp₁
    have hpm : ∀ a : Fin (2 * n), H (s, a) p = 1 ∨ H (s, a) p = -1 := fun a ↦
      Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.isHadamard.apply_mem (s, a) p)
    have hcol0 : ∑ a : Fin (2 * n), H (s, a) p = 0 :=
      hH.offDiag_col_sum_eq_zero (Ne.symm hp₁) p.2
    have hdiff :
        ((Finset.univ.filter fun a : Fin (2 * n) ↦ H (s, a) p ≠ -1).card : ℤ) -
          ((Finset.univ.filter fun a : Fin (2 * n) ↦ H (s, a) p = -1).card : ℤ) = 0 := by
      have hterm : ∀ a : Fin (2 * n), H (s, a) p =
          (if H (s, a) p ≠ -1 then (1 : ℤ) else 0) -
            (if H (s, a) p = -1 then (1 : ℤ) else 0) := fun a ↦ by
        rcases hpm a with h1 | h1 <;> simp [h1]
      rw [Finset.sum_congr rfl fun a _ ↦ hterm a, Finset.sum_sub_distrib,
        Finset.sum_boole, Finset.sum_boole] at hcol0
      simpa only [Finset.filter_univ_mem] using hcol0
    have hbij : ∀ (Q : ℤ → Prop) [DecidablePred Q],
        ((bushBlockRow n s).filter fun b ↦ Q (H b p)).card =
          (Finset.univ.filter fun a : Fin (2 * n) ↦ Q (H (s, a) p)).card := by
      intro Q _
      refine Finset.card_bij (fun b _ ↦ b.2) (fun b hb ↦ ?_) (fun b₁ hb₁ b₂ hb₂ h2 ↦ ?_)
        (fun a ha ↦ ⟨(s, a), Finset.mem_filter.mpr
          ⟨mem_bushBlockRow_iff.mpr rfl, (Finset.mem_filter.mp ha).2⟩, rfl⟩)
      · rcases Finset.mem_filter.mp hb with ⟨hbrow, hQ⟩
        have hb' : b = (s, b.2) := Prod.ext (mem_bushBlockRow_iff.mp hbrow) rfl
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hb']⟩
      · exact Prod.ext
          ((mem_bushBlockRow_iff.mp (Finset.mem_filter.mp hb₁).1).trans
            (mem_bushBlockRow_iff.mp (Finset.mem_filter.mp hb₂).1).symm) h2
    simp only [mem_menonBlocksOfHadamard_iff, hbij (· = -1), hbij (· ≠ -1)]
    omega

/-- Each block row `bushBlockRow n s` is a switching set of `menonBlocksOfHadamard H`. -/
theorem isSwitchingSet_bushBlockRow (hH : IsBushHadamard n H) (s : Fin (2 * n)) :
    IsSwitchingSet (menonBlocksOfHadamard H) (bushBlockRow n s) :=
  ⟨_, _, hH.isSwitchingSetWith_bushBlockRow s⟩

/-- Switching any subset `S` of block rows of a Bush-type Hadamard matrix produces a Bush-type
Hadamard matrix. -/
theorem switchBushMatrix (hH : IsBushHadamard n H) (S : Finset (Fin (2 * n))) :
    IsBushHadamard n (Papers.arxiv_2108_02529.switchBushMatrix n H S) := by
  let H' := Papers.arxiv_2108_02529.switchBushMatrix n H S
  have hentry : ∀ p q, H' p q ∈ unitary ℤ := fun p q ↦ by
    have h1 : H p q = 1 ∨ H p q = -1 :=
      Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.isHadamard.apply_mem p q)
    rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
    change (if p.1 ∈ S ∧ p.1 ≠ q.1 then -H p q else H p q) = 1 ∨
      (if p.1 ∈ S ∧ p.1 ≠ q.1 then -H p q else H p q) = -1
    split_ifs <;> rcases h1 with h | h <;> simp [h]
  have hmul : H' * H'ᴴ =
      (Fintype.card (Fin (2 * n) × Fin (2 * n)) : ℤ) •
        (1 : Matrix (Fin (2 * n) × Fin (2 * n)) (Fin (2 * n) × Fin (2 * n)) ℤ) := by
    ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    have horth := congr_fun (congr_fun hH.isHadamard.mul_conjTranspose (i₁, a₁)) (i₂, a₂)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at horth
    by_cases hi : i₁ = i₂
    · subst hi
      have hterm : ∀ q : Fin (2 * n) × Fin (2 * n),
          H' (i₁, a₁) q * H' (i₁, a₂) q = H (i₁, a₁) q * H (i₁, a₂) q := fun q ↦ by
        simp only [H', switchBushMatrix_apply]; split_ifs <;> ring
      simp_rw [hterm]; exact horth
    · have hne_prod : (i₁, a₁) ≠ (i₂, a₂) := fun h ↦ hi (congrArg Prod.fst h)
      simp only [hne_prod, ↓reduceIte, mul_zero] at horth ⊢
      let sgn : Fin (2 * n) → ℤ := fun i ↦ if i ∈ S then -1 else 1
      have horth_i₁ : ∑ b : Fin (2 * n), H (i₁, a₁) (i₁, b) * H (i₂, a₂) (i₁, b) = 0 := by
        simp_rw [hH.diag_eq_one i₁ a₁, one_mul]
        exact hH.offDiag_row_sum_eq_zero (Ne.symm hi) a₂
      have horth_i₂ : ∑ b : Fin (2 * n), H (i₁, a₁) (i₂, b) * H (i₂, a₂) (i₂, b) = 0 := by
        simp_rw [hH.diag_eq_one i₂ a₂, mul_one]
        exact hH.offDiag_row_sum_eq_zero hi a₁
      have hblock_j : ∀ j : Fin (2 * n),
          (∑ b : Fin (2 * n), H' (i₁, a₁) (j, b) * H' (i₂, a₂) (j, b)) =
            sgn i₁ * sgn i₂ * ∑ b : Fin (2 * n), H (i₁, a₁) (j, b) * H (i₂, a₂) (j, b) :=
        fun j ↦ by
          by_cases hj₁ : j = i₁
          · subst hj₁; rw [horth_i₁, mul_zero]
            have hterm : ∀ b : Fin (2 * n),
                H' (j, a₁) (j, b) * H' (i₂, a₂) (j, b) = sgn i₂ * H (i₂, a₂) (j, b) := fun b ↦ by
              simp only [H', switchBushMatrix_apply, hH.diag_eq_one j a₁ b, ne_eq,
                not_true_eq_false, and_false, ↓reduceIte, one_mul]
              by_cases hS₂ : i₂ ∈ S <;> simp [sgn, hS₂, Ne.symm hi]
            simp_rw [hterm, ← Finset.mul_sum, hH.offDiag_row_sum_eq_zero (Ne.symm hi) a₂, mul_zero]
          · by_cases hj₂ : j = i₂
            · subst hj₂; rw [horth_i₂, mul_zero]
              have hterm : ∀ b : Fin (2 * n),
                  H' (i₁, a₁) (j, b) * H' (j, a₂) (j, b) = sgn i₁ * H (i₁, a₁) (j, b) := fun b ↦ by
                simp only [H', switchBushMatrix_apply, hH.diag_eq_one j a₂ b, ne_eq,
                  not_true_eq_false, and_false, ↓reduceIte, mul_one]
                by_cases hS₁ : i₁ ∈ S <;> simp [sgn, hS₁, hi]
              simp_rw [hterm, ← Finset.mul_sum, hH.offDiag_row_sum_eq_zero hi a₁, mul_zero]
            · have hterm : ∀ b : Fin (2 * n), H' (i₁, a₁) (j, b) * H' (i₂, a₂) (j, b) =
                  sgn i₁ * sgn i₂ * (H (i₁, a₁) (j, b) * H (i₂, a₂) (j, b)) := fun b ↦ by
                simp only [H', switchBushMatrix_apply]
                by_cases h1 : i₁ ∈ S <;> by_cases h2 : i₂ ∈ S <;>
                  simp [sgn, h1, h2, Ne.symm hj₁, Ne.symm hj₂]
              simp_rw [hterm, ← Finset.mul_sum]
      rw [Fintype.sum_prod_type] at horth ⊢
      simp_rw [hblock_j, ← Finset.mul_sum, horth, mul_zero]
  have hH' : H'.IsHadamard := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · refine ⟨hentry, hmul, ?_⟩
      ext ⟨i, _⟩; exact Fin.elim0 i
    · have hcard_ne : (Fintype.card (Fin (2 * n) × Fin (2 * n)) : ℤ) ≠ 0 := by
        simp only [Fintype.card_prod, Fintype.card_fin]
        exact Nat.cast_ne_zero.mpr (by nlinarith)
      exact Matrix.IsHadamard.of_mul_conjTranspose hentry hmul (isRegularInt_of_ne_zero hcard_ne)
  refine ⟨hH', fun i a b ↦ ?_, fun i j hij ↦ ⟨fun a ↦ ?_, fun b ↦ ?_⟩⟩
  · simp [switchBushMatrix_apply, hH.diag_eq_one i a b]
  · simp only [switchBushMatrix_apply, hij, ne_eq, not_false_eq_true, and_true]
    split_ifs
    · simp [Finset.sum_neg_distrib, hH.offDiag_row_sum_eq_zero hij a]
    · exact hH.offDiag_row_sum_eq_zero hij a
  · simp only [switchBushMatrix_apply, hij, ne_eq, not_false_eq_true, and_true]
    split_ifs
    · simp [Finset.sum_neg_distrib, hH.offDiag_col_sum_eq_zero hij b]
    · exact hH.offDiag_col_sum_eq_zero hij b

/-- Inserting a fresh block row `s ∉ S` into `switchBushMatrix n H S` corresponds at the
Menon-design level to switching `menonBlocksOfHadamard (switchBushMatrix n H S)` on
`bushBlockRow n s`. -/
theorem menonBlocksOfHadamard_switchBushMatrix_insert (hH : IsBushHadamard n H)
    {S : Finset (Fin (2 * n))} {s : Fin (2 * n)} (hs : s ∉ S) :
    menonBlocksOfHadamard (Papers.arxiv_2108_02529.switchBushMatrix n H (insert s S)) =
      switchBlocks
        (menonBlocksOfHadamard (Papers.arxiv_2108_02529.switchBushMatrix n H S))
        (bushBlockRow n s) := by
  let HS := Papers.arxiv_2108_02529.switchBushMatrix n H S
  have hHS : IsBushHadamard n HS := hH.switchBushMatrix S
  have hsw : IsSwitchingSetWith (menonBlocksOfHadamard HS)
      (bushBlockRow n s) (bushBlockRow n s) ∅ :=
    hHS.isSwitchingSetWith_bushBlockRow s
  have hB₁ : (bushBlockRow n s).Nonempty := ⟨(s, s), mem_bushBlockRow_iff.mpr rfl⟩
  have hpm : ∀ p q, H p q = 1 ∨ H p q = -1 := fun p q ↦
    Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.isHadamard.apply_mem p q)
  funext b
  ext p
  rw [mem_menonBlocksOfHadamard_iff, mem_switchBlocks_iff, Xor,
    ← hsw.notMem_and_notMem_iff_mem_switchingActivePoints hB₁,
    mem_bushBlockRow_iff, mem_bushBlockRow_iff, mem_menonBlocksOfHadamard_iff]
  simp only [Finset.notMem_empty, not_false_eq_true, and_true, switchBushMatrix_apply,
    Finset.mem_insert]
  by_cases hbs : b.1 = s
  · by_cases hps : p.1 = s
    · simp [hbs, hps]
    · have hsp : s ≠ p.1 := Ne.symm hps
      rcases hpm b p with h1 | h1 <;> simp [hbs, hs, hps, hsp, h1]
  · simp [hbs]

/-- For every subset `S` of block rows, `menonBlocksOfHadamard (switchBushMatrix n H S)` is
switching-equivalent to `menonBlocksOfHadamard H`. -/
theorem isSwitchingEquivalent_menonBlocks_switchBushMatrix (hH : IsBushHadamard n H)
    (S : Finset (Fin (2 * n))) :
    IsSwitchingEquivalent (menonBlocksOfHadamard H)
      (menonBlocksOfHadamard (Papers.arxiv_2108_02529.switchBushMatrix n H S)) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [switchBushMatrix_empty]
    exact IsSwitchingEquivalent.refl _
  | @insert s S hs ih =>
    rw [hH.menonBlocksOfHadamard_switchBushMatrix_insert hs]
    exact ih.trans (IsSwitchingEquivalent.of_switch
      ((hH.switchBushMatrix S).isSwitchingSet_bushBlockRow s))

/-- For `1 ≤ n`, distinct subsets `S` of block rows produce distinct matrices
`switchBushMatrix n H S`. -/
theorem injective_switchBushMatrix (hH : IsBushHadamard n H) (hn : 1 ≤ n) :
    Function.Injective (Papers.arxiv_2108_02529.switchBushMatrix n H) := by
  intro S₁ S₂ heq
  ext i
  have htwo : 2 ≤ 2 * n := by omega
  let a0 : Fin (2 * n) := ⟨0, by omega⟩
  let j : Fin (2 * n) := if i.1 = 0 then ⟨1, htwo⟩ else a0
  have hij : i ≠ j := by
    intro h; dsimp [j] at h
    split_ifs at h with hi0
    · have := congrArg Fin.val h; simp [hi0] at this
    · exact hi0 (congrArg Fin.val h)
  have hent := congr_fun (congr_fun heq (i, a0)) (j, a0)
  simp only [switchBushMatrix_apply, hij, ne_eq, not_false_eq_true, and_true] at hent
  have hnz : H (i, a0) (j, a0) ≠ 0 := by
    rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.isHadamard.apply_mem (i, a0) (j, a0))
      with h1 | h1 <;> simp [h1]
  by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> simp only [h1, h2, ↓reduceIte] at hent
  · exact iff_of_true h1 h2
  · exact (hnz (by omega)).elim
  · exact (hnz (by omega)).elim
  · exact iff_of_false h1 h2

/-- For `1 ≤ n`, distinct subsets `S` of block rows produce distinct Menon designs
`menonBlocksOfHadamard (switchBushMatrix n H S)`. -/
theorem injective_menonBlocks_switchBushMatrix (hH : IsBushHadamard n H) (hn : 1 ≤ n) :
    Function.Injective
      (fun S : Finset (Fin (2 * n)) ↦
        menonBlocksOfHadamard (Papers.arxiv_2108_02529.switchBushMatrix n H S)) := by
  intro S₁ S₂ heq
  dsimp only at heq
  have h1 := hadamardOfBlocks_menonBlocksOfHadamard_of_isHadamard
    (hH.switchBushMatrix S₁).isHadamard
  have h2 := hadamardOfBlocks_menonBlocksOfHadamard_of_isHadamard
    (hH.switchBushMatrix S₂).isHadamard
  have hmat : Papers.arxiv_2108_02529.switchBushMatrix n H S₁ =
      Papers.arxiv_2108_02529.switchBushMatrix n H S₂ := by
    rw [← h1, ← h2, heq]
  exact hH.injective_switchBushMatrix hn hmat

/-- For `2 ≤ n`, switching subsets of the `2 * n` block rows of a Bush-type Hadamard matrix
produces exactly `2 ^ (2 * n)` distinct switching-equivalent symmetric Menon designs. -/
theorem ncard_range_menonBlocks_switchBushMatrix (hH : IsBushHadamard n H) (hn : 2 ≤ n) :
    Set.ncard (Set.range fun S : Finset (Fin (2 * n)) ↦
      menonBlocksOfHadamard (Papers.arxiv_2108_02529.switchBushMatrix n H S)) =
        2 ^ (2 * n) := by
  have hn1 : 1 ≤ n := Nat.le_of_succ_le hn
  rw [Set.ncard_range_of_injective (hH.injective_menonBlocks_switchBushMatrix hn1),
    Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_fin]

/-- For `2 ≤ n`, switching nonempty subsets of the `2 * n` block rows of a Bush-type Hadamard
matrix produces exactly `2 ^ (2 * n) - 1` distinct switched designs. -/
theorem ncard_image_nonempty_menonBlocks_switchBushMatrix (hH : IsBushHadamard n H) (hn : 2 ≤ n) :
    Set.ncard ((fun S : Finset (Fin (2 * n)) ↦
        menonBlocksOfHadamard (Papers.arxiv_2108_02529.switchBushMatrix n H S)) ''
      {S : Finset (Fin (2 * n)) | S.Nonempty}) = 2 ^ (2 * n) - 1 := by
  have hn1 : 1 ≤ n := Nat.le_of_succ_le hn
  rw [Set.ncard_image_of_injective _ (hH.injective_menonBlocks_switchBushMatrix hn1)]
  have hset : {S : Finset (Fin (2 * n)) | S.Nonempty} =
      ((Finset.univ.erase (∅ : Finset (Fin (2 * n))) : Finset (Finset (Fin (2 * n)))) :
        Set (Finset (Fin (2 * n)))) := by
    ext S; simp [Finset.nonempty_iff_ne_empty]
  rw [hset, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

end IsBushHadamard

/-- A `Fin (2 * n) × Fin (2 * n)` block matrix `H = [H_{i,j}]` is block negacyclic if each
block row `i + 1` shifts block row `i` one block to the right while negating the wraparound
block: `H_{i+1, j+1} = H_{i, j}` and `H_{i+1, 0} = -H_{i, 2n - 1}`. -/
def IsBlockNegacyclic (n : ℕ)
    (H : Matrix (Fin (2 * n) × Fin (2 * n)) (Fin (2 * n) × Fin (2 * n)) ℤ) : Prop :=
  (∀ (i j : Fin (2 * n)) (hi : i.1 + 1 < 2 * n) (hj : j.1 + 1 < 2 * n) (a b : Fin (2 * n)),
    H (⟨i.1 + 1, hi⟩, a) (⟨j.1 + 1, hj⟩, b) = H (i, a) (j, b)) ∧
  (∀ (i : Fin (2 * n)) (hi : i.1 + 1 < 2 * n) (a b : Fin (2 * n)),
    H (⟨i.1 + 1, hi⟩, a) (⟨0, by omega⟩, b) = -H (i, a) (⟨2 * n - 1, by omega⟩, b))

/-- Definitional unfolding of `IsBlockNegacyclic`. -/
lemma isBlockNegacyclic_def (n : ℕ)
    (H : Matrix (Fin (2 * n) × Fin (2 * n)) (Fin (2 * n) × Fin (2 * n)) ℤ) :
    IsBlockNegacyclic n H =
      ((∀ (i j : Fin (2 * n)) (hi : i.1 + 1 < 2 * n) (hj : j.1 + 1 < 2 * n) (a b : Fin (2 * n)),
          H (⟨i.1 + 1, hi⟩, a) (⟨j.1 + 1, hj⟩, b) = H (i, a) (j, b)) ∧
        (∀ (i : Fin (2 * n)) (hi : i.1 + 1 < 2 * n) (a b : Fin (2 * n)),
          H (⟨i.1 + 1, hi⟩, a) (⟨0, by omega⟩, b) = -H (i, a) (⟨2 * n - 1, by omega⟩, b))) :=
  rfl

/-- Characterization of `IsBlockNegacyclic`. -/
@[simp, grind =]
lemma isBlockNegacyclic_iff {n : ℕ}
    {H : Matrix (Fin (2 * n) × Fin (2 * n)) (Fin (2 * n) × Fin (2 * n)) ℤ} :
    IsBlockNegacyclic n H ↔
      (∀ (i j : Fin (2 * n)) (hi : i.1 + 1 < 2 * n) (hj : j.1 + 1 < 2 * n) (a b : Fin (2 * n)),
        H (⟨i.1 + 1, hi⟩, a) (⟨j.1 + 1, hj⟩, b) = H (i, a) (j, b)) ∧
      (∀ (i : Fin (2 * n)) (hi : i.1 + 1 < 2 * n) (a b : Fin (2 * n)),
        H (⟨i.1 + 1, hi⟩, a) (⟨0, by omega⟩, b) = -H (i, a) (⟨2 * n - 1, by omega⟩, b)) :=
  Iff.rfl

/-- Switching with respect to all `2 * n` block rows preserves block-negacyclicity. -/
theorem IsBlockNegacyclic.switchBushMatrix_univ {n : ℕ}
    {H : Matrix (Fin (2 * n) × Fin (2 * n)) (Fin (2 * n) × Fin (2 * n)) ℤ}
    (hbn : IsBlockNegacyclic n H) :
    IsBlockNegacyclic n (switchBushMatrix n H Finset.univ) := by
  refine ⟨fun i j hi hj a b ↦ ?_, fun i hi a b ↦ ?_⟩
  · simp only [switchBushMatrix_apply, Finset.mem_univ, true_and]
    by_cases hij : i = j
    · subst hij
      have hsucc : (⟨i.1 + 1, hi⟩ : Fin (2 * n)) = ⟨i.1 + 1, hj⟩ := rfl
      rw [hsucc]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      exact hbn.1 i i hi hj a b
    · have hij' : (⟨i.1 + 1, hi⟩ : Fin (2 * n)) ≠ ⟨j.1 + 1, hj⟩ := fun h ↦
        hij (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
      simp only [hij, hij', ne_eq, not_false_eq_true, ↓reduceIte]
      exact congrArg Neg.neg (hbn.1 i j hi hj a b)
  · simp only [switchBushMatrix_apply, Finset.mem_univ, true_and]
    have hne₁ : (⟨i.1 + 1, hi⟩ : Fin (2 * n)) ≠ ⟨0, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this
    have hne₂ : i ≠ ⟨2 * n - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    simp only [hne₁, hne₂, ne_eq, not_false_eq_true, ↓reduceIte]
    exact congrArg Neg.neg (hbn.2 i hi a b)

/-- Canonical equivalence flattening block-matrix indices `Fin (2 * n) × Fin (2 * n)` into
`Fin (4 * n ^ 2)`. -/
def bushMatrixEquiv (n : ℕ) : (Fin (2 * n) × Fin (2 * n)) ≃ Fin (4 * n ^ 2) :=
  finProdFinEquiv.trans (Fin.castOrderIso (by ring)).toEquiv

/-- Definitional unfolding of `bushMatrixEquiv`. -/
lemma bushMatrixEquiv_def (n : ℕ) :
    bushMatrixEquiv n = finProdFinEquiv.trans (Fin.castOrderIso (by ring)).toEquiv := rfl

/-- Reindexing a Bush-type Hadamard matrix along `bushMatrixEquiv n` yields a Hadamard matrix of
order `4 * n ^ 2` on `Fin (4 * n ^ 2)`. -/
theorem IsBushHadamard.isHadamard_reindex {n : ℕ}
    {H : Matrix (Fin (2 * n) × Fin (2 * n)) (Fin (2 * n) × Fin (2 * n)) ℤ}
    (hH : IsBushHadamard n H) :
    (H.reindex (bushMatrixEquiv n) (bushMatrixEquiv n)).IsHadamard :=
  hH.isHadamard.reindex (bushMatrixEquiv n) (bushMatrixEquiv n)

end BushMatrixSwitching

section Witnesses

/-- The `4 × 4` Walsh–Hadamard matrix on `Fin 4` with first row all `1`s. -/
def walshFourMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j ↦
    if (i.1 / 2) * (j.1 / 2) + (i.1 % 2) * (j.1 % 2) ≡ 0 [MOD 2] then 1 else -1

/-- `walshFourMatrix` is a Hadamard matrix of order `4`. -/
lemma walshFourMatrix_isHadamard : walshFourMatrix.IsHadamard := by
  refine Matrix.IsHadamard.of_mul_conjTranspose (fun i j ↦ ?_) ?_
    (isRegularInt_of_ne_zero (by decide))
  · rw [Unitary.mem_iff_eq_one_or_eq_neg_one]; fin_cases i <;> fin_cases j <;> decide
  · ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> decide

/-- The `0`-th row of `walshFourMatrix` is all ones. -/
lemma walshFourMatrix_zero_row (j : Fin 4) : walshFourMatrix 0 j = 1 := by
  fin_cases j <;> decide

/-- Kharaghani-type construction lifting a `2n × 2n` matrix `M` to a block matrix of order
`4 * n ^ 2` via `H_{(i, a), (j, b)} = M (j - i) a * M (j - i) b`. -/
def bushOfNormalizedHadamard (n : ℕ) (M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℤ) :
    Matrix (Fin (2 * n) × Fin (2 * n)) (Fin (2 * n) × Fin (2 * n)) ℤ :=
  Matrix.of fun p q ↦ M (q.1 - p.1) p.2 * M (q.1 - p.1) q.2

/-- Definitional unfolding of `bushOfNormalizedHadamard`. -/
lemma bushOfNormalizedHadamard_def (n : ℕ) (M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℤ) :
    bushOfNormalizedHadamard n M =
      Matrix.of fun p q ↦ M (q.1 - p.1) p.2 * M (q.1 - p.1) q.2 := rfl

/-- Evaluation of `bushOfNormalizedHadamard`. -/
@[simp, grind =]
lemma bushOfNormalizedHadamard_apply (n : ℕ)
    (M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℤ) (i a j b : Fin (2 * n)) :
    bushOfNormalizedHadamard n M (i, a) (j, b) = M (j - i) a * M (j - i) b := rfl

/-- If `M` is a `2n × 2n` Hadamard matrix (`1 ≤ n`) with row `0` all ones, then
`bushOfNormalizedHadamard n M` is a Bush-type Hadamard matrix of order `4 * n ^ 2`. -/
theorem isBushHadamard_bushOfNormalizedHadamard (n : ℕ) [NeZero n]
    {M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℤ} (hM : M.IsHadamard) (hrow0 : ∀ b, M 0 b = 1) :
    IsBushHadamard n (bushOfNormalizedHadamard n M) := by
  let H := bushOfNormalizedHadamard n M
  have hpm : ∀ x y, M x y = 1 ∨ M x y = -1 := fun x y ↦
    Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hM.apply_mem x y)
  have hentry : ∀ p q, H p q ∈ unitary ℤ := fun p q ↦
    Unitary.mem_iff_eq_one_or_eq_neg_one.mpr (sign_mul_sign_mem (hpm _ _) (hpm _ _))
  have hmul : H * Hᴴ =
      (Fintype.card (Fin (2 * n) × Fin (2 * n)) : ℤ) •
        (1 : Matrix (Fin (2 * n) × Fin (2 * n)) (Fin (2 * n) × Fin (2 * n)) ℤ) := by
    ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fintype.sum_prod_type]
    have hterm : ∀ j b : Fin (2 * n), H (i₁, a₁) (j, b) * H (i₂, a₂) (j, b) =
        M (j - i₁) a₁ * M (j - i₂) a₂ * (M (j - i₁) b * M (j - i₂) b) := fun j b ↦ by
      simp only [H, bushOfNormalizedHadamard_apply]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hrow_orth : ∀ k₁ k₂ : Fin (2 * n),
        ∑ b : Fin (2 * n), M k₁ b * M k₂ b = if k₁ = k₂ then (2 * n : ℤ) else 0 := fun k₁ k₂ ↦ by
      have h1 := congr_fun (congr_fun hM.mul_conjTranspose k₁) k₂
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.one_apply] using h1
    by_cases hi : i₁ = i₂
    · subst hi
      have hcol_orth := congr_fun (congr_fun hM.conjTranspose_mul a₁) a₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
        Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fintype.card_fin] at hcol_orth
      have hsub_eq : ∀ j : Fin (2 * n),
          M (j - i₁) a₁ * M (j - i₁) a₂ * (∑ b : Fin (2 * n), M (j - i₁) b * M (j - i₁) b) =
            (2 * n : ℤ) * (M (j - i₁) a₁ * M (j - i₁) a₂) := fun j ↦ by
        rw [hrow_orth (j - i₁) (j - i₁)]; simp only [↓reduceIte]; ring
      simp_rw [hsub_eq, ← Finset.mul_sum]
      have hshift : ∑ j : Fin (2 * n), M (j - i₁) a₁ * M (j - i₁) a₂ =
          ∑ k : Fin (2 * n), M k a₁ * M k a₂ :=
        Fintype.sum_equiv (Equiv.subRight i₁) _ _ fun _ ↦ rfl
      rw [hshift, hcol_orth]
      by_cases ha : a₁ = a₂
      · subst ha
        simp only [Fintype.card_prod, Fintype.card_fin, ↓reduceIte, mul_one]; push_cast; ring
      · have hne : (i₁, a₁) ≠ (i₁, a₂) := fun h ↦ ha (congrArg Prod.snd h)
        simp [ha, hne]
    · have hne : (i₁, a₁) ≠ (i₂, a₂) := fun h ↦ hi (congrArg Prod.fst h)
      have hzero : ∀ j : Fin (2 * n),
          M (j - i₁) a₁ * M (j - i₂) a₂ * ∑ b : Fin (2 * n), M (j - i₁) b * M (j - i₂) b = 0 :=
        fun j ↦ by
          have hdiff : j - i₁ ≠ j - i₂ := fun h ↦ hi (sub_right_injective h)
          rw [hrow_orth (j - i₁) (j - i₂)]
          simp [hdiff]
      simp [hzero, hne]
  have hcard_ne : (Fintype.card (Fin (2 * n) × Fin (2 * n)) : ℤ) ≠ 0 := by
    have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr (by nlinarith)
  have hzero_sum : ∀ {i j : Fin (2 * n)}, i ≠ j → ∑ c : Fin (2 * n), M (j - i) c = 0 :=
    fun {i j} hij ↦ by
      have hne0 : (0 : Fin (2 * n)) ≠ j - i := fun h ↦ hij (sub_eq_zero.mp h.symm).symm
      have h1 := congr_fun (congr_fun hM.mul_conjTranspose 0) (j - i)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
        Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hne0, ↓reduceIte, mul_zero] at h1
      simpa [hrow0] using h1
  refine ⟨Matrix.IsHadamard.of_mul_conjTranspose hentry hmul (isRegularInt_of_ne_zero hcard_ne),
    fun i a b ↦ by simp [bushOfNormalizedHadamard_apply, hrow0],
    fun i j hij ↦ ⟨fun a ↦ ?_, fun b ↦ ?_⟩⟩
  · simp only [bushOfNormalizedHadamard_apply, ← Finset.mul_sum, hzero_sum hij, mul_zero]
  · simp only [bushOfNormalizedHadamard_apply, ← Finset.sum_mul, hzero_sum hij, zero_mul]

/-- Explicit order-`16` (`n = 2`) Bush-type Hadamard matrix witness, inhabiting the Menon design
`(16, 6, 2)` and exact `2 ^ 4 = 16` switching count. -/
def bushSixteenWitness : Matrix (Fin (2 * 2) × Fin (2 * 2)) (Fin (2 * 2) × Fin (2 * 2)) ℤ :=
  bushOfNormalizedHadamard 2 walshFourMatrix

/-- Non-vacuity witness: `bushSixteenWitness` is a Bush-type Hadamard matrix of order `16`,
inducing a symmetric `(16, 6, 2)` Menon design with `16` distinct switched designs. -/
theorem bushSixteenWitness_properties :
    IsBushHadamard 2 bushSixteenWitness ∧
      IsSymmetricTwoDesign (menonBlocksOfHadamard bushSixteenWitness) 16 6 2 ∧
      Set.ncard (Set.range fun S : Finset (Fin 4) ↦
        menonBlocksOfHadamard (switchBushMatrix 2 bushSixteenWitness S)) = 16 := by
  have hB : IsBushHadamard 2 bushSixteenWitness :=
    isBushHadamard_bushOfNormalizedHadamard 2 walshFourMatrix_isHadamard walshFourMatrix_zero_row
  exact ⟨hB, hB.isSymmetricTwoDesign_menonBlocks (by decide),
    hB.ncard_range_menonBlocks_switchBushMatrix (by decide)⟩

/-- An explicit `4 × 4` (`n = 1`) block-negacyclic Bush-type Hadamard matrix. -/
def blockNegacyclicBushFour : Matrix (Fin (2 * 1) × Fin (2 * 1)) (Fin (2 * 1) × Fin (2 * 1)) ℤ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then 1
    else if p.1 < q.1 then (if p.2 = q.2 then 1 else -1)
    else (if p.2 = q.2 then -1 else 1)

/-- Positive and negative benchmark witnesses for `IsBlockNegacyclic` and `switchBushMatrix`:
`blockNegacyclicBushFour` is Bush-type and block negacyclic, switching all block rows
(`Finset.univ`) preserves both properties, while switching only `{0}` breaks
block-negacyclicity. -/
theorem blockNegacyclicBushFour_properties :
    IsBushHadamard 1 blockNegacyclicBushFour ∧
      IsBlockNegacyclic 1 blockNegacyclicBushFour ∧
      IsBlockNegacyclic 1 (switchBushMatrix 1 blockNegacyclicBushFour Finset.univ) ∧
      ¬ IsBlockNegacyclic 1 (switchBushMatrix 1 blockNegacyclicBushFour {0}) := by
  have hH : blockNegacyclicBushFour.IsHadamard := by
    refine Matrix.IsHadamard.of_mul_conjTranspose (fun p q ↦ ?_) ?_
      (isRegularInt_of_ne_zero (by decide))
    · rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
      rcases p with ⟨i, a⟩; rcases q with ⟨j, b⟩
      fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;> decide
    · ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
        Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      fin_cases i₁ <;> fin_cases a₁ <;> fin_cases i₂ <;> fin_cases a₂ <;> decide
  have hB : IsBushHadamard 1 blockNegacyclicBushFour := by
    refine ⟨hH, fun i a b ↦ ?_, fun i j hij ↦ ⟨fun a ↦ ?_, fun b ↦ ?_⟩⟩
    · fin_cases i <;> fin_cases a <;> fin_cases b <;> decide
    · fin_cases i <;> fin_cases j <;> fin_cases a <;> revert hij <;> decide
    · fin_cases i <;> fin_cases j <;> fin_cases b <;> revert hij <;> decide
  have hbn : IsBlockNegacyclic 1 blockNegacyclicBushFour := by
    have hfin0 : ∀ (k : Fin (2 * 1)), k.1 + 1 < 2 * 1 → k = 0 := fun k hk ↦ by
      fin_cases k
      · rfl
      · exfalso; revert hk; decide
    refine ⟨fun i j hi hj a b ↦ ?_, fun i hi a b ↦ ?_⟩
    · rcases hfin0 i hi with rfl; rcases hfin0 j hj with rfl
      change blockNegacyclicBushFour (1, a) (1, b) = blockNegacyclicBushFour (0, a) (0, b)
      fin_cases a <;> fin_cases b <;> decide
    · rcases hfin0 i hi with rfl
      change blockNegacyclicBushFour (1, a) (0, b) = -blockNegacyclicBushFour (0, a) (1, b)
      fin_cases a <;> fin_cases b <;> decide
  have hneg : ¬ IsBlockNegacyclic 1 (switchBushMatrix 1 blockNegacyclicBushFour {0}) := by
    intro hbad; have heq := hbad.2 0 (by decide) 0 0; revert heq; decide
  exact ⟨hB, hbn, hbn.switchBushMatrix_univ, hneg⟩

/-- On the order-`16` (`n = 2`) Bush-type Hadamard matrix `bushSixteenWitness`, switching over
nonempty subsets of the `2 * 2 = 4` diagonal-block switching sets produces
`15 = 2 ^ (2 * 2) - 1` distinct Menon `2-(16, 6, 2)` designs, which strictly exceeds
`2 ^ 2 - 1 = 3`. -/
theorem bushSixteenWitness_nonempty_switch_count :
    Set.ncard ((fun S : Finset (Fin (2 * 2)) ↦
        menonBlocksOfHadamard (switchBushMatrix 2 bushSixteenWitness S)) ''
      {S : Finset (Fin (2 * 2)) | S.Nonempty}) = 15 ∧
    (15 : ℕ) ≠ 2 ^ 2 - 1 :=
  ⟨bushSixteenWitness_properties.1.ncard_image_nonempty_menonBlocks_switchBushMatrix (by decide),
    by decide⟩

/-- Order-`4` boundary witness (`u = n = 1`): `blockNegacyclicBushFour` is both a Bush-type and a
regular Hadamard matrix of order `4 * 1 ^ 2 = 4`, whereas no symmetric `2-(4, 1, 0)` design
exists under the standing block-size bound `1 < k < v - 1`. -/
theorem not_exists_menonDesign_order_four :
    IsBushHadamard 1 blockNegacyclicBushFour ∧
      IsRegularHadamard blockNegacyclicBushFour ∧
      ¬ ∃ blocks : (Fin (2 * 1) × Fin (2 * 1)) → Finset (Fin (2 * 1) × Fin (2 * 1)),
          IsSymmetricTwoDesign blocks (4 * 1 ^ 2) (2 * 1 ^ 2 - 1) (1 ^ 2 - 1) := by
  have hB := blockNegacyclicBushFour_properties.1
  refine ⟨hB, ⟨2 * (1 : ℤ), hB.isRegularHadamardWith⟩, ?_⟩
  rintro ⟨_, hD⟩
  have hk1 := hD.isTwoDesign.one_lt_blockSize
  omega

end Witnesses

end Papers.arxiv_2108_02529

end
