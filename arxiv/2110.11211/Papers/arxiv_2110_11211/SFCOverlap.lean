module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Griebel, Marc A. Schweitzer, Lukas
   Troska, "A Dimension-Oblivious Domain Decomposition Method Based on Space-Filling Curves",
   arXiv:2110.11211, https://arxiv.org/abs/2110.11211, DOI: https://doi.org/10.1137/21m1454481.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2110_11211.SFCPartition

import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cyclic SFC Subdomain Enlargement, Half-Integer Multiplicity, and Fault Tolerance

Formalizes cyclic fractional 1D enlargement of space-filling curve subdomains, uniform `n + 1`
overlap multiplicity at half-integer overlap parameters `γ = n / 2` (`n ≤ P - 1`) for *every*
space-filling curve bijection, fault-tolerant covering under `≤ n` processor failures, and
sharpness witnesses from Section 3 (`method.tex`) of M. Griebel, M. A. Schweitzer, and L. Troska,
*"A dimension-oblivious domain decomposition method based on space-filling curves"*, SISC 2023
(`arXiv:2110.11211v3`) under standard Lean axioms:

1. **Cyclic shift and fractional boundary slices**: cyclic processor shift
   `Papers.arxiv_2110_11211.sfcCyclicShift`, prefix slice
   `Papers.arxiv_2110_11211.balancedBlockHead`, and suffix slice
   `Papers.arxiv_2110_11211.balancedBlockTail`, which partition each balanced block into
   disjoint halves at `η = 1 / 2`.
2. **Cyclically enlarged overlapping subdomains**: 1D enlarged block
   `Papers.arxiv_2110_11211.sfcOverlapBlock` and enlarged subdomain
   `Papers.arxiv_2110_11211.sfcOverlapSubdomain`, monotonicity in `γ`, explicit evaluations at
   `γ = 0`, `γ = 1 / 2`, `γ = 1`, and `γ = 2`, and global covering.
3. **Half-integer uniform overlap multiplicity and fault-tolerant covering**: overlap multiplicity
   `Papers.arxiv_2110_11211.sfcOverlapCount`, uniform `n + 1` multiplicity at `γ = n / 2` for
   `n ≤ P - 1` (`Papers.arxiv_2110_11211.sfcOverlapCount_half_nat`), redundancy lower bound for
   `n / 2 ≤ γ`, saturation at `P` when `P ≤ n`, surviving-processor covering under `≤ n` failures
   (`Papers.arxiv_2110_11211.biUnion_sdiff_sfcOverlapSubdomain_of_card_le`), and a witness of
   non-uniform multiplicity at `γ = 1 / 4`.

## Main declarations

- `Papers.arxiv_2110_11211.sfcCyclicShift`, `Papers.arxiv_2110_11211.sfcCyclicShift_injOn_Icc`,
  `Papers.arxiv_2110_11211.balancedBlockHead`, `Papers.arxiv_2110_11211.balancedBlockTail`,
  `Papers.arxiv_2110_11211.disjoint_balancedBlockHead_balancedBlockTail_half`,
  `Papers.arxiv_2110_11211.balancedBlockHead_union_balancedBlockTail_half`.
- `Papers.arxiv_2110_11211.sfcOverlapBlock`, `Papers.arxiv_2110_11211.sfcOverlapSubdomain`,
  `Papers.arxiv_2110_11211.sfcOverlapSubdomain_zero`,
  `Papers.arxiv_2110_11211.sfcOverlapSubdomain_one_half`,
  `Papers.arxiv_2110_11211.sfcOverlapSubdomain_one`,
  `Papers.arxiv_2110_11211.sfcOverlapSubdomain_two`,
  `Papers.arxiv_2110_11211.sfcOverlapSubdomain_mono`,
  `Papers.arxiv_2110_11211.biUnion_sfcOverlapSubdomain`.
- `Papers.arxiv_2110_11211.sfcOverlapCount`,
  `Papers.arxiv_2110_11211.sfcOverlapCount_half_nat`,
  `Papers.arxiv_2110_11211.sfcOverlapCount_ge_of_half_nat_le`,
  `Papers.arxiv_2110_11211.sfcOverlapCount_half_nat_of_le`,
  `Papers.arxiv_2110_11211.biUnion_sdiff_sfcOverlapSubdomain_of_card_le`,
  `Papers.arxiv_2110_11211.exists_sfcOverlapSubdomain_quarter_count_ne`.

## Source correspondence

- `method.tex`:
  - Lines 239–280, ``: `sfcCyclicShift`, `balancedBlockHead`, `balancedBlockTail`,
    `sfcOverlapBlock`, `sfcOverlapSubdomain`, `sfcOverlapSubdomain_zero`,
    `sfcOverlapSubdomain_one_half`, `sfcOverlapSubdomain_one`, `sfcOverlapSubdomain_two`,
    `sfcOverlapSubdomain_mono`, `biUnion_sfcOverlapSubdomain`.
  - Lines 453–466, ``, ``:
    `sfcOverlapCount`, `sfcOverlapCount_half_nat`, `sfcOverlapCount_ge_of_half_nat_le`,
    `sfcOverlapCount_half_nat_of_le`, `biUnion_sdiff_sfcOverlapSubdomain_of_card_le`,
    `exists_sfcOverlapSubdomain_quarter_count_ne`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_11211

/-! ### 1. Cyclic Processor Shift and Fractional Boundary Slices -/

section CyclicEnlargement
/-- Cyclic processor index shift `(i + s) mod P` on `Fin P` (`1 ≤ P`) for `s : ℤ`. -/
def sfcCyclicShift {P : ℕ} (hP : 1 ≤ P) (i : Fin P) (s : ℤ) : Fin P :=
  ⟨(((i.1 : ℤ) + s) % (P : ℤ)).toNat, by
    have h1 : 0 ≤ ((i.1 : ℤ) + s) % (P : ℤ) := Int.emod_nonneg _ (by omega)
    have h2 : ((i.1 : ℤ) + s) % (P : ℤ) < (P : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega⟩
theorem sfcCyclicShift_def {P : ℕ} (hP : 1 ≤ P) (i : Fin P) (s : ℤ) :
    ((sfcCyclicShift hP i s).1 : ℤ) = ((i.1 : ℤ) + s) % (P : ℤ) := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
@[simp, grind =] theorem val_sfcCyclicShift {P : ℕ} (hP : 1 ≤ P) (i : Fin P) (s : ℤ) :
    ((sfcCyclicShift hP i s).1 : ℤ) = ((i.1 : ℤ) + s) % (P : ℤ) := sfcCyclicShift_def hP i s
@[simp, grind =] theorem sfcCyclicShift_zero {P : ℕ} (hP : 1 ≤ P) (i : Fin P) :
    sfcCyclicShift hP i 0 = i := by
  apply Fin.ext; rw [← Int.natCast_inj, val_sfcCyclicShift, add_zero]
  exact Int.emod_eq_of_lt (by omega) (by have := i.2; omega)
@[simp, grind =] theorem sfcCyclicShift_add {P : ℕ} (hP : 1 ≤ P) (i : Fin P) (s₁ s₂ : ℤ) :
    sfcCyclicShift hP (sfcCyclicShift hP i s₁) s₂ = sfcCyclicShift hP i (s₁ + s₂) := by
  apply Fin.ext
  rw [← Int.natCast_inj, val_sfcCyclicShift, val_sfcCyclicShift, val_sfcCyclicShift,
    Int.emod_add_emod, add_assoc]
theorem sfcCyclicShift_eq_iff {P : ℕ} (hP : 1 ≤ P) (i j : Fin P) (s : ℤ) :
    sfcCyclicShift hP i s = j ↔ i = sfcCyclicShift hP j (-s) := by
  exact ⟨by rintro rfl; rw [sfcCyclicShift_add, add_neg_cancel, sfcCyclicShift_zero],
    by rintro rfl; rw [sfcCyclicShift_add, neg_add_cancel, sfcCyclicShift_zero]⟩
/-- `sfcCyclicShift hP i` is injective on every integer interval `Set.Icc a b` of width
`b - a < P`. -/
theorem sfcCyclicShift_injOn_Icc {P : ℕ} (hP : 1 ≤ P) (i : Fin P) {a b : ℤ}
    (hab : b - a < (P : ℤ)) : Set.InjOn (sfcCyclicShift hP i) (Set.Icc a b) := by
  intro s₁ hs₁ s₂ hs₂ heq; rw [Set.mem_Icc] at hs₁ hs₂
  have hmod : ((i.1 : ℤ) + s₁) % (P : ℤ) = ((i.1 : ℤ) + s₂) % (P : ℤ) := by
    rw [← val_sfcCyclicShift hP, ← val_sfcCyclicShift hP, heq]
  have hd1 := Int.emod_add_mul_ediv ((i.1 : ℤ) + s₁) (P : ℤ)
  have hd2 := Int.emod_add_mul_ediv ((i.1 : ℤ) + s₂) (P : ℤ)
  set k := ((i.1 : ℤ) + s₁) / (P : ℤ) - ((i.1 : ℤ) + s₂) / (P : ℤ)
  have hsub : s₁ - s₂ = (P : ℤ) * k := by
    calc s₁ - s₂ = ((i.1 : ℤ) + s₁) - ((i.1 : ℤ) + s₂) := by ring
      _ = (((i.1 : ℤ) + s₁) % (P : ℤ) + (P : ℤ) * (((i.1 : ℤ) + s₁) / (P : ℤ))) -
          (((i.1 : ℤ) + s₂) % (P : ℤ) + (P : ℤ) * (((i.1 : ℤ) + s₂) / (P : ℤ))) := by
        rw [hd1, hd2]
      _ = (P : ℤ) * k := by rw [hmod]; ring
  have hk0 : k = 0 := by nlinarith
  linarith [hsub, show (P : ℤ) * k = 0 by rw [hk0, mul_zero]]
private lemma card_image_sfcCyclicShift_Icc {P : ℕ} (hP : 1 ≤ P) (j : Fin P) {a b : ℤ}
    (hab : b - a < (P : ℤ)) :
    ((Finset.Icc a b).image (sfcCyclicShift hP j)).card = (b + 1 - a).toNat := by
  rw [Finset.card_image_of_injOn, Int.card_Icc]
  rw [Finset.coe_Icc]; exact sfcCyclicShift_injOn_Icc hP j hab

/-- Prefix slice `Ω̃_k^{η,-}` consisting of the first `min ⌊η Ñ_k⌋₊ Ñ_k` indices of
`balancedBlock N P k`. -/
noncomputable def balancedBlockHead (N P : ℕ) (k : Fin P) (η : ℝ) : Finset (Fin N) :=
  (balancedBlock N P k).filter fun x ↦
    x.1 < balancedBlockOffset N P k +
      min ⌊η * (balancedBlockSize N P k : ℝ)⌋₊ (balancedBlockSize N P k)
theorem balancedBlockHead_def (N P : ℕ) (k : Fin P) (η : ℝ) :
    balancedBlockHead N P k η = (balancedBlock N P k).filter fun x ↦
      x.1 < balancedBlockOffset N P k +
        min ⌊η * (balancedBlockSize N P k : ℝ)⌋₊ (balancedBlockSize N P k) := by rfl
@[simp, grind =] theorem mem_balancedBlockHead {N P : ℕ} {k : Fin P} {η : ℝ} {x : Fin N} :
    x ∈ balancedBlockHead N P k η ↔ x ∈ balancedBlock N P k ∧
      x.1 < balancedBlockOffset N P k +
        min ⌊η * (balancedBlockSize N P k : ℝ)⌋₊ (balancedBlockSize N P k) := by
  rw [balancedBlockHead_def, Finset.mem_filter]
private lemma balancedBlockHead_subset (N P : ℕ) (k : Fin P) (η : ℝ) :
    balancedBlockHead N P k η ⊆ balancedBlock N P k := by
  rw [balancedBlockHead_def]; exact Finset.filter_subset _ _

/-- Suffix slice `Ω̃_k^{η,+}` consisting of the last `min ⌈η Ñ_k⌉₊ Ñ_k` indices of
`balancedBlock N P k`. -/
noncomputable def balancedBlockTail (N P : ℕ) (k : Fin P) (η : ℝ) : Finset (Fin N) :=
  (balancedBlock N P k).filter fun x ↦
    balancedBlockOffset N P k +
      (balancedBlockSize N P k -
        min ⌈η * (balancedBlockSize N P k : ℝ)⌉₊ (balancedBlockSize N P k)) ≤ x.1
theorem balancedBlockTail_def (N P : ℕ) (k : Fin P) (η : ℝ) :
    balancedBlockTail N P k η = (balancedBlock N P k).filter fun x ↦
      balancedBlockOffset N P k +
        (balancedBlockSize N P k -
          min ⌈η * (balancedBlockSize N P k : ℝ)⌉₊ (balancedBlockSize N P k)) ≤ x.1 := by rfl
@[simp, grind =] theorem mem_balancedBlockTail {N P : ℕ} {k : Fin P} {η : ℝ} {x : Fin N} :
    x ∈ balancedBlockTail N P k η ↔ x ∈ balancedBlock N P k ∧
      balancedBlockOffset N P k +
        (balancedBlockSize N P k -
          min ⌈η * (balancedBlockSize N P k : ℝ)⌉₊ (balancedBlockSize N P k)) ≤ x.1 := by
  rw [balancedBlockTail_def, Finset.mem_filter]
private lemma balancedBlockTail_subset (N P : ℕ) (k : Fin P) (η : ℝ) :
    balancedBlockTail N P k η ⊆ balancedBlock N P k := by
  rw [balancedBlockTail_def]; exact Finset.filter_subset _ _

/-- For `η ≤ 1`, both `⌊η * Ñ_k⌋₊ ≤ Ñ_k` and `⌈η * Ñ_k⌉₊ ≤ Ñ_k` hold automatically. -/
theorem floor_and_ceil_mul_balancedBlockSize_le {N P : ℕ} (k : Fin P) {η : ℝ} (hη : η ≤ 1) :
    ⌊η * (balancedBlockSize N P k : ℝ)⌋₊ ≤ balancedBlockSize N P k ∧
      ⌈η * (balancedBlockSize N P k : ℝ)⌉₊ ≤ balancedBlockSize N P k := by
  have hM : (0 : ℝ) ≤ (balancedBlockSize N P k : ℝ) := Nat.cast_nonneg _
  have hmul : η * (balancedBlockSize N P k : ℝ) ≤ (balancedBlockSize N P k : ℝ) := by nlinarith
  exact ⟨Nat.floor_le_of_le hmul, Nat.ceil_le.mpr hmul⟩
theorem mem_balancedBlockHead_of_le_one_iff {N P : ℕ} {k : Fin P} {η : ℝ} (hη : η ≤ 1)
    {x : Fin N} : x ∈ balancedBlockHead N P k η ↔ x ∈ balancedBlock N P k ∧
      x.1 < balancedBlockOffset N P k + ⌊η * (balancedBlockSize N P k : ℝ)⌋₊ := by
  rw [mem_balancedBlockHead, min_eq_left (floor_and_ceil_mul_balancedBlockSize_le k hη).1]
theorem mem_balancedBlockTail_of_le_one_iff {N P : ℕ} {k : Fin P} {η : ℝ} (hη : η ≤ 1)
    {x : Fin N} : x ∈ balancedBlockTail N P k η ↔ x ∈ balancedBlock N P k ∧
      balancedBlockOffset N P k +
        (balancedBlockSize N P k - ⌈η * (balancedBlockSize N P k : ℝ)⌉₊) ≤ x.1 := by
  rw [mem_balancedBlockTail, min_eq_left (floor_and_ceil_mul_balancedBlockSize_le k hη).2]
private lemma balancedBlockHead_of_nonpos {N P : ℕ} (k : Fin P) {η : ℝ} (hη : η ≤ 0) :
    balancedBlockHead N P k η = ∅ := by
  have hfl := Nat.floor_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg hη (Nat.cast_nonneg (balancedBlockSize N P k)))
  rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
  rw [mem_balancedBlockHead, hfl, min_eq_left (Nat.zero_le _), add_zero, mem_balancedBlock] at hx
  omega
private lemma balancedBlockTail_of_nonpos {N P : ℕ} (k : Fin P) {η : ℝ} (hη : η ≤ 0) :
    balancedBlockTail N P k η = ∅ := by
  have hcl := Nat.ceil_eq_zero.mpr
    (mul_nonpos_of_nonpos_of_nonneg hη (Nat.cast_nonneg (balancedBlockSize N P k)))
  rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
  rw [mem_balancedBlockTail, hcl, min_eq_left (Nat.zero_le _), Nat.sub_zero,
    mem_balancedBlock] at hx
  omega
@[simp, grind =] theorem balancedBlockHead_zero (N P : ℕ) (k : Fin P) :
    balancedBlockHead N P k 0 = ∅ := by exact balancedBlockHead_of_nonpos k le_rfl
@[simp, grind =] theorem balancedBlockTail_zero (N P : ℕ) (k : Fin P) :
    balancedBlockTail N P k 0 = ∅ := by exact balancedBlockTail_of_nonpos k le_rfl

private lemma floor_and_ceil_half_mul_nat (M : ℕ) :
    ⌊(1 / 2 : ℝ) * (M : ℝ)⌋₊ = M / 2 ∧ M - ⌈(1 / 2 : ℝ) * (M : ℝ)⌉₊ = M / 2 := by
  set q := M / 2; set r := M % 2; have hM : M = 2 * q + r := (Nat.div_add_mod M 2).symm
  rcases (by omega : r = 0 ∨ r = 1) with hr0 | hr1
  · rw [show (1 / 2 : ℝ) * (M : ℝ) = (q : ℝ) by rw [show M = 2 * q by omega]; push_cast; ring,
      Nat.floor_natCast, Nat.ceil_natCast]; omega
  · have hval : (1 / 2 : ℝ) * (M : ℝ) = (q : ℝ) + 1 / 2 := by
      rw [show M = 2 * q + 1 by omega]; push_cast; ring
    have hfl : ⌊(q : ℝ) + 1 / 2⌋₊ = q := by
      rw [Nat.floor_eq_iff (by positivity)]; constructor <;> [linarith; (push_cast; linarith)]
    have hcl : ⌈(q : ℝ) + 1 / 2⌉₊ = q + 1 := by
      rw [Nat.ceil_eq_iff (by omega), Nat.add_sub_cancel]
      constructor <;> [linarith; (push_cast; linarith)]
    rw [hval, hfl, hcl]; omega
/-- At `η = 1 / 2`, the prefix slice `Ω̃_k^{1/2,-}` and suffix slice `Ω̃_k^{1/2,+}` are
disjoint. -/
theorem disjoint_balancedBlockHead_balancedBlockTail_half (N P : ℕ) (k : Fin P) :
    Disjoint (balancedBlockHead N P k (1 / 2)) (balancedBlockTail N P k (1 / 2)) := by
  rw [Finset.disjoint_left]; intro x hhead htail
  rw [mem_balancedBlockHead_of_le_one_iff (by norm_num), (floor_and_ceil_half_mul_nat _).1]
    at hhead
  rw [mem_balancedBlockTail_of_le_one_iff (by norm_num), (floor_and_ceil_half_mul_nat _).2]
    at htail
  omega
/-- At `η = 1 / 2`, the prefix slice `Ω̃_k^{1/2,-}` and suffix slice `Ω̃_k^{1/2,+}` cover
`balancedBlock N P k`. -/
theorem balancedBlockHead_union_balancedBlockTail_half (N P : ℕ) (k : Fin P) :
    balancedBlockHead N P k (1 / 2) ∪ balancedBlockTail N P k (1 / 2) = balancedBlock N P k := by
  ext x
  rw [Finset.mem_union, mem_balancedBlockHead_of_le_one_iff (by norm_num),
    mem_balancedBlockTail_of_le_one_iff (by norm_num), (floor_and_ceil_half_mul_nat _).1,
    (floor_and_ceil_half_mul_nat _).2]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦
    if hlt : x.1 < balancedBlockOffset N P k + balancedBlockSize N P k / 2 then Or.inl ⟨hx, hlt⟩
    else Or.inr ⟨hx, by omega⟩⟩

/-! ### 2. Cyclically Enlarged Overlapping Subdomains -/

/-- Cyclically enlarged 1D index block `Ω_i` in `Fin N` for overlap parameter `γ : ℝ`, adjoining
`⌊γ⌋₊` full neighboring blocks on each side together with fractional boundary slices of width
`γ - ⌊γ⌋₊`. -/
noncomputable def sfcOverlapBlock (N P : ℕ) (hP : 1 ≤ P) (γ : ℝ) (i : Fin P) : Finset (Fin N) :=
  balancedBlock N P i ∪
    (Finset.Icc 1 ⌊γ⌋₊).biUnion
      (fun k ↦ balancedBlock N P (sfcCyclicShift hP i (-(k : ℤ))) ∪
        balancedBlock N P (sfcCyclicShift hP i (k : ℤ))) ∪
    balancedBlockTail N P (sfcCyclicShift hP i (-(⌊γ⌋₊ : ℤ) - 1)) (γ - (⌊γ⌋₊ : ℝ)) ∪
    balancedBlockHead N P (sfcCyclicShift hP i ((⌊γ⌋₊ : ℤ) + 1)) (γ - (⌊γ⌋₊ : ℝ))
theorem sfcOverlapBlock_def (N P : ℕ) (hP : 1 ≤ P) (γ : ℝ) (i : Fin P) :
    sfcOverlapBlock N P hP γ i = balancedBlock N P i ∪
      (Finset.Icc 1 ⌊γ⌋₊).biUnion
        (fun k ↦ balancedBlock N P (sfcCyclicShift hP i (-(k : ℤ))) ∪
          balancedBlock N P (sfcCyclicShift hP i (k : ℤ))) ∪
      balancedBlockTail N P (sfcCyclicShift hP i (-(⌊γ⌋₊ : ℤ) - 1)) (γ - (⌊γ⌋₊ : ℝ)) ∪
      balancedBlockHead N P (sfcCyclicShift hP i ((⌊γ⌋₊ : ℤ) + 1)) (γ - (⌊γ⌋₊ : ℝ)) := by rfl
private lemma balancedBlock_subset_sfcOverlapBlock (N P : ℕ) (hP : 1 ≤ P) (γ : ℝ) (i : Fin P) :
    balancedBlock N P i ⊆ sfcOverlapBlock N P hP γ i := by
  rw [sfcOverlapBlock_def]
  exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
private lemma sfcOverlapBlock_of_nonpos {N P : ℕ} (hP : 1 ≤ P) {γ : ℝ} (hγ : γ ≤ 0) (i : Fin P) :
    sfcOverlapBlock N P hP γ i = balancedBlock N P i := by
  have hfl : ⌊γ⌋₊ = 0 := Nat.floor_of_nonpos hγ
  have hη : γ - (⌊γ⌋₊ : ℝ) ≤ 0 := by rw [hfl]; simp [hγ]
  rw [sfcOverlapBlock_def, balancedBlockTail_of_nonpos _ hη, balancedBlockHead_of_nonpos _ hη, hfl]
  simp
@[simp, grind =] theorem sfcOverlapBlock_zero (N P : ℕ) (hP : 1 ≤ P) (i : Fin P) :
    sfcOverlapBlock N P hP 0 i = balancedBlock N P i := by
  exact sfcOverlapBlock_of_nonpos (N := N) hP le_rfl i
private lemma sfcOverlapBlock_natCast (N P : ℕ) (hP : 1 ≤ P) (m : ℕ) (i : Fin P) :
    sfcOverlapBlock N P hP (m : ℝ) i = balancedBlock N P i ∪ (Finset.Icc 1 m).biUnion
      (fun k ↦ balancedBlock N P (sfcCyclicShift hP i (-(k : ℤ))) ∪
        balancedBlock N P (sfcCyclicShift hP i (k : ℤ))) := by
  rw [sfcOverlapBlock_def, Nat.floor_natCast, sub_self, balancedBlockTail_zero,
    balancedBlockHead_zero, Finset.union_empty, Finset.union_empty]
private lemma mem_sfcOverlapBlock_iff_of_mem_balancedBlock {N P : ℕ} (hP : 1 ≤ P) {γ : ℝ}
    {j i : Fin P} {x : Fin N} (hx : x ∈ balancedBlock N P j) :
    x ∈ sfcOverlapBlock N P hP γ i ↔
      (∃ s ∈ Finset.Icc (-(⌊γ⌋₊ : ℤ)) (⌊γ⌋₊ : ℤ), i = sfcCyclicShift hP j s) ∨
        (x ∈ balancedBlockTail N P j (γ - (⌊γ⌋₊ : ℝ)) ∧
          i = sfcCyclicShift hP j ((⌊γ⌋₊ : ℤ) + 1)) ∨
        (x ∈ balancedBlockHead N P j (γ - (⌊γ⌋₊ : ℝ)) ∧
          i = sfcCyclicShift hP j (-(⌊γ⌋₊ : ℤ) - 1)) := by
  have owner_eq : ∀ {m : Fin P}, x ∈ balancedBlock N P m → m = j := fun hm ↦ by
    by_contra hmj; exact Finset.disjoint_left.mp (disjoint_balancedBlock hmj) hm hx
  rw [sfcOverlapBlock_def]; constructor
  · intro hmem
    rcases Finset.mem_union.mp hmem with hmem12 | h_head
    · rcases Finset.mem_union.mp hmem12 with hmem1 | h_tail
      · rcases Finset.mem_union.mp hmem1 with h_self | h_bi
        · exact Or.inl ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by
            rw [sfcCyclicShift_zero, owner_eq h_self]⟩
        · rcases Finset.mem_biUnion.mp h_bi with ⟨k, hk, hxk⟩; rw [Finset.mem_Icc] at hk
          rcases Finset.mem_union.mp hxk with h_neg | h_pos
          · have hsh := (sfcCyclicShift_eq_iff hP i j (-(k : ℤ))).mp (owner_eq h_neg)
            rw [neg_neg] at hsh
            exact Or.inl ⟨(k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hsh⟩
          · exact Or.inl ⟨-(k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              (sfcCyclicShift_eq_iff hP i j (k : ℤ)).mp (owner_eq h_pos)⟩
      · have h_eq := owner_eq (balancedBlockTail_subset _ _ _ _ h_tail); rw [h_eq] at h_tail
        have hsh := (sfcCyclicShift_eq_iff hP i j (-(⌊γ⌋₊ : ℤ) - 1)).mp h_eq
        rw [show -(-(⌊γ⌋₊ : ℤ) - 1) = (⌊γ⌋₊ : ℤ) + 1 by ring] at hsh
        exact Or.inr (Or.inl ⟨h_tail, hsh⟩)
    · have h_eq := owner_eq (balancedBlockHead_subset _ _ _ _ h_head); rw [h_eq] at h_head
      have hsh := (sfcCyclicShift_eq_iff hP i j ((⌊γ⌋₊ : ℤ) + 1)).mp h_eq
      rw [show -((⌊γ⌋₊ : ℤ) + 1) = -(⌊γ⌋₊ : ℤ) - 1 by ring] at hsh
      exact Or.inr (Or.inr ⟨h_head, hsh⟩)
  · rintro (⟨s, hs, rfl⟩ | ⟨htail, rfl⟩ | ⟨hhead, rfl⟩)
    · rw [Finset.mem_Icc] at hs; refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      rcases lt_trichotomy s 0 with hslt | rfl | hsgt
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨(-s).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_union_right _ ?_⟩)
        rwa [sfcCyclicShift_add, Int.toNat_of_nonneg (by omega), add_neg_cancel,
          sfcCyclicShift_zero]
      · rw [sfcCyclicShift_zero]; exact Finset.mem_union_left _ hx
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨s.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_union_left _ ?_⟩)
        rwa [sfcCyclicShift_add, Int.toNat_of_nonneg (by omega), add_neg_cancel,
          sfcCyclicShift_zero]
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      rwa [sfcCyclicShift_add, show ((⌊γ⌋₊ : ℤ) + 1) + (-(⌊γ⌋₊ : ℤ) - 1) = 0 by ring,
        sfcCyclicShift_zero]
    · refine Finset.mem_union_right _ ?_
      rwa [sfcCyclicShift_add, show (-(⌊γ⌋₊ : ℤ) - 1) + ((⌊γ⌋₊ : ℤ) + 1) = 0 by ring,
        sfcCyclicShift_zero]
private lemma sfcOverlapBlock_mono {N P : ℕ} (hP : 1 ≤ P) {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) (i : Fin P) :
    sfcOverlapBlock N P hP γ₁ i ⊆ sfcOverlapBlock N P hP γ₂ i := by
  by_cases hγ₁ : γ₁ ≤ 0
  · rw [sfcOverlapBlock_of_nonpos hP hγ₁]; exact balancedBlock_subset_sfcOverlapBlock N P hP γ₂ i
  · intro x hx; obtain ⟨j, hj, -⟩ := existsUnique_mem_balancedBlock hP x
    rw [mem_sfcOverlapBlock_iff_of_mem_balancedBlock hP hj] at hx ⊢
    have hg_le : ⌊γ₁⌋₊ ≤ ⌊γ₂⌋₊ := Nat.floor_mono hγ
    rcases eq_or_lt_of_le hg_le with hg_eq | hg_lt
    · rw [hg_eq] at hx; have hη : γ₁ - (⌊γ₂⌋₊ : ℝ) ≤ γ₂ - (⌊γ₂⌋₊ : ℝ) := by linarith
      have hm := mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg (balancedBlockSize N P j))
      rcases hx with h_s | ⟨htail, hsh⟩ | ⟨hhead, hsh⟩
      · exact Or.inl h_s
      · rw [mem_balancedBlockTail] at htail; have hcl := Nat.ceil_mono hm
        exact Or.inr (Or.inl ⟨mem_balancedBlockTail.mpr ⟨htail.1, by omega⟩, hsh⟩)
      · rw [mem_balancedBlockHead] at hhead; have hfl := Nat.floor_mono hm
        exact Or.inr (Or.inr ⟨mem_balancedBlockHead.mpr ⟨hhead.1, by omega⟩, hsh⟩)
    · rcases hx with ⟨s, hs, hsh⟩ | ⟨_, hsh⟩ | ⟨_, hsh⟩
      · rw [Finset.mem_Icc] at hs; exact Or.inl ⟨s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hsh⟩
      · exact Or.inl ⟨(⌊γ₁⌋₊ : ℤ) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hsh⟩
      · exact Or.inl ⟨-(⌊γ₁⌋₊ : ℤ) - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hsh⟩

section OverlapSubdomain
variable {N : ℕ} {V : Type*}
/-- Cyclically enlarged overlapping subdomain `Ω_i ⊆ V` with overlap parameter `γ : ℝ` induced by
`σ : Fin N ≃ V`. -/
noncomputable def sfcOverlapSubdomain (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (γ : ℝ) (i : Fin P) :
    Finset V := (sfcOverlapBlock N P hP γ i).map σ.toEmbedding
theorem sfcOverlapSubdomain_def (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (γ : ℝ) (i : Fin P) :
    sfcOverlapSubdomain σ P hP γ i = (sfcOverlapBlock N P hP γ i).map σ.toEmbedding := by rfl
@[simp, grind =] theorem mem_sfcOverlapSubdomain {σ : Fin N ≃ V} {P : ℕ} {hP : 1 ≤ P} {γ : ℝ}
    {i : Fin P} {v : V} :
    v ∈ sfcOverlapSubdomain σ P hP γ i ↔ σ.symm v ∈ sfcOverlapBlock N P hP γ i := by
  rw [sfcOverlapSubdomain_def, Finset.mem_map_equiv]
/-- Every initial disjoint subdomain `Ω̃_i` is contained in its enlarged subdomain `Ω_i`. -/
theorem sfcDisjointSubdomain_subset_sfcOverlapSubdomain (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P)
    (γ : ℝ) (i : Fin P) : sfcDisjointSubdomain σ P i ⊆ sfcOverlapSubdomain σ P hP γ i := by
  rw [sfcDisjointSubdomain_def, sfcOverlapSubdomain_def]
  exact Finset.map_subset_map.mpr (balancedBlock_subset_sfcOverlapBlock N P hP γ i)
@[simp, grind =] theorem sfcOverlapSubdomain_zero (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (i : Fin P) :
    sfcOverlapSubdomain σ P hP 0 i = sfcDisjointSubdomain σ P i := by
  rw [sfcOverlapSubdomain_def, sfcOverlapBlock_zero, sfcDisjointSubdomain_def]
/-- Whenever `1 ≤ P` and `P ≤ N`, every enlarged subdomain `Ω_i` is nonempty. -/
theorem sfcOverlapSubdomain_nonempty {P : ℕ} (hP : 1 ≤ P) (hPN : P ≤ N) (σ : Fin N ≃ V) (γ : ℝ)
    (i : Fin P) : (sfcOverlapSubdomain σ P hP γ i).Nonempty := by
  exact (sfcDisjointSubdomain_nonempty hPN σ i).mono
    (sfcDisjointSubdomain_subset_sfcOverlapSubdomain σ P hP γ i)
/-- Monotonicity of `sfcOverlapSubdomain` in the overlap parameter `γ`. -/
theorem sfcOverlapSubdomain_mono {P : ℕ} (hP : 1 ≤ P) {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) (σ : Fin N ≃ V)
    (i : Fin P) : sfcOverlapSubdomain σ P hP γ₁ i ⊆ sfcOverlapSubdomain σ P hP γ₂ i := by
  rw [sfcOverlapSubdomain_def, sfcOverlapSubdomain_def]
  exact Finset.map_subset_map.mpr (sfcOverlapBlock_mono hP hγ i)
end OverlapSubdomain

/-- At `γ = 1 / 2`, the enlarged subdomain `Ω_i` equals `Ω̃_i` together with the adjacent suffix
half of block `i - 1` and the adjacent prefix half of block `i + 1`. -/
theorem sfcOverlapSubdomain_one_half {N : ℕ} {V : Type*} [DecidableEq V] (σ : Fin N ≃ V) (P : ℕ)
    (hP : 1 ≤ P) (i : Fin P) : sfcOverlapSubdomain σ P hP (1 / 2) i =
      sfcDisjointSubdomain σ P i ∪
        (balancedBlockTail N P (sfcCyclicShift hP i (-1)) (1 / 2)).map σ.toEmbedding ∪
        (balancedBlockHead N P (sfcCyclicShift hP i 1) (1 / 2)).map σ.toEmbedding := by
  have hfl : ⌊(1 / 2 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  rw [sfcOverlapSubdomain_def, sfcOverlapBlock_def, hfl, show Finset.Icc 1 0 = ∅ from rfl]
  simp only [Finset.biUnion_empty, Finset.union_empty, Nat.cast_zero, neg_zero, zero_sub, zero_add,
    sub_zero]
  ext v; simp [mem_sfcDisjointSubdomain]
/-- At `γ = 1`, the enlarged subdomain satisfies `Ω_i = Ω̃_i ∪ Ω̃_{i - 1} ∪ Ω̃_{i + 1}`. -/
theorem sfcOverlapSubdomain_one {N : ℕ} {V : Type*} [DecidableEq V] (σ : Fin N ≃ V) (P : ℕ)
    (hP : 1 ≤ P) (i : Fin P) : sfcOverlapSubdomain σ P hP 1 i =
      sfcDisjointSubdomain σ P i ∪ sfcDisjointSubdomain σ P (sfcCyclicShift hP i (-1)) ∪
        sfcDisjointSubdomain σ P (sfcCyclicShift hP i 1) := by
  rw [sfcOverlapSubdomain_def, show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, sfcOverlapBlock_natCast,
    show Finset.Icc 1 1 = ({1} : Finset ℕ) from rfl]
  ext v; simp [mem_sfcDisjointSubdomain]
/-- At `γ = 2`, the enlarged subdomain satisfies
`Ω_i = Ω̃_i ∪ Ω̃_{i - 1} ∪ Ω̃_{i + 1} ∪ Ω̃_{i - 2} ∪ Ω̃_{i + 2}`. -/
theorem sfcOverlapSubdomain_two {N : ℕ} {V : Type*} [DecidableEq V] (σ : Fin N ≃ V) (P : ℕ)
    (hP : 1 ≤ P) (i : Fin P) : sfcOverlapSubdomain σ P hP 2 i =
      sfcDisjointSubdomain σ P i ∪ sfcDisjointSubdomain σ P (sfcCyclicShift hP i (-1)) ∪
        sfcDisjointSubdomain σ P (sfcCyclicShift hP i 1) ∪
        sfcDisjointSubdomain σ P (sfcCyclicShift hP i (-2)) ∪
        sfcDisjointSubdomain σ P (sfcCyclicShift hP i 2) := by
  rw [sfcOverlapSubdomain_def, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, sfcOverlapBlock_natCast,
    show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
  ext v; simp [mem_sfcDisjointSubdomain]
/-- For `1 ≤ P`, the enlarged subdomains cover all of `V`. -/
theorem biUnion_sfcOverlapSubdomain {N : ℕ} {V : Type*} [Fintype V] [DecidableEq V] {P : ℕ}
    (hP : 1 ≤ P) (σ : Fin N ≃ V) (γ : ℝ) :
    Finset.univ.biUnion (sfcOverlapSubdomain σ P hP γ) = Finset.univ := by
  apply Finset.eq_univ_of_forall; intro v
  have hv : v ∈ Finset.univ.biUnion (sfcDisjointSubdomain σ P) := by
    rw [biUnion_sfcDisjointSubdomain hP σ]; exact Finset.mem_univ v
  rcases Finset.mem_biUnion.mp hv with ⟨i, hi, hvi⟩
  exact Finset.mem_biUnion.mpr
    ⟨i, hi, sfcDisjointSubdomain_subset_sfcOverlapSubdomain σ P hP γ i hvi⟩

/-! ### 3. Half-Integer Overlap Multiplicity and Fault-Tolerant Covering -/

section OverlapMultiplicity
variable {N : ℕ} {V : Type*} [DecidableEq V]
/-- Overlap multiplicity `|{i : Fin P | v ∈ Ω_i}|` counting enlarged subdomains containing
`v : V`. -/
noncomputable def sfcOverlapCount (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (γ : ℝ) (v : V) : ℕ :=
  (Finset.univ.filter fun i : Fin P ↦ v ∈ sfcOverlapSubdomain σ P hP γ i).card
theorem sfcOverlapCount_def (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (γ : ℝ) (v : V) :
    sfcOverlapCount σ P hP γ v =
      (Finset.univ.filter fun i : Fin P ↦ v ∈ sfcOverlapSubdomain σ P hP γ i).card := by rfl
/-- Every fine grid point `v : V` belongs to at least one enlarged subdomain whenever `1 ≤ P`. -/
theorem sfcOverlapCount_pos (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (γ : ℝ) (v : V) :
    1 ≤ sfcOverlapCount σ P hP γ v := by
  rw [sfcOverlapCount_def, Finset.one_le_card]
  obtain ⟨j, hj, -⟩ := existsUnique_mem_balancedBlock hP (σ.symm v)
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j,
    mem_sfcOverlapSubdomain.mpr (balancedBlock_subset_sfcOverlapBlock N P hP γ j hj)⟩⟩
/-- Every overlap multiplicity is bounded above by the total number of subdomains `P`. -/
theorem sfcOverlapCount_le (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (γ : ℝ) (v : V) :
    sfcOverlapCount σ P hP γ v ≤ P := by
  rw [sfcOverlapCount_def]; exact le_trans (Finset.card_filter_le _ _) (by simp)
/-- Half-integer uniform overlap multiplicity: for `1 ≤ P` and `n ≤ P - 1`, every bijection
`σ : Fin N ≃ V` and every `v : V` has exact overlap multiplicity `n + 1` at `γ = n / 2`. -/
theorem sfcOverlapCount_half_nat {P n : ℕ} (hP : 1 ≤ P) (hn : n ≤ P - 1) (σ : Fin N ≃ V) (v : V) :
    sfcOverlapCount σ P hP ((n : ℝ) / 2) v = n + 1 := by
  obtain ⟨j, hj, -⟩ := existsUnique_mem_balancedBlock hP (σ.symm v); rw [sfcOverlapCount_def]
  rcases Nat.even_or_odd' n with ⟨g, rfl | rfl⟩
  · rw [show ((2 * g : ℕ) : ℝ) / 2 = (g : ℝ) by push_cast; ring]
    have hset : (Finset.univ.filter fun i : Fin P ↦ v ∈ sfcOverlapSubdomain σ P hP (g : ℝ) i) =
        (Finset.Icc (-(g : ℤ)) (g : ℤ)).image (sfcCyclicShift hP j) := by
      ext i; rw [Finset.mem_filter, Finset.mem_image, mem_sfcOverlapSubdomain,
        mem_sfcOverlapBlock_iff_of_mem_balancedBlock hP hj]; simp [Nat.floor_natCast, eq_comm]
    rw [hset, card_image_sfcCyclicShift_Icc hP j (by omega)]; omega
  · rw [show ((2 * g + 1 : ℕ) : ℝ) / 2 = (g : ℝ) + 1 / 2 by push_cast; ring]
    have hfl : ⌊(g : ℝ) + 1 / 2⌋₊ = g := by
      rw [Nat.floor_eq_iff (by positivity)]; constructor <;> [linarith; (push_cast; linarith)]
    have hη : (g : ℝ) + 1 / 2 - (g : ℝ) = 1 / 2 := by ring
    have hdisj := disjoint_balancedBlockHead_balancedBlockTail_half N P j
    have hx_split : σ.symm v ∈ balancedBlockHead N P j (1 / 2) ∪
        balancedBlockTail N P j (1 / 2) := by rwa [balancedBlockHead_union_balancedBlockTail_half]
    rcases Finset.mem_union.mp hx_split with hx_head | hx_tail
    · have hx_nt := Finset.disjoint_left.mp hdisj hx_head
      have hset : (Finset.univ.filter fun i : Fin P ↦
            v ∈ sfcOverlapSubdomain σ P hP ((g : ℝ) + 1 / 2) i) =
          (Finset.Icc (-(g : ℤ) - 1) (g : ℤ)).image (sfcCyclicShift hP j) := by
        ext i; rw [Finset.mem_filter, Finset.mem_image, mem_sfcOverlapSubdomain,
          mem_sfcOverlapBlock_iff_of_mem_balancedBlock hP hj, hfl, hη]
        simp only [Finset.mem_univ, true_and, hx_head, hx_nt, false_and, false_or, Finset.mem_Icc]
        exact ⟨fun h ↦ h.elim (fun ⟨s, ⟨h1, h2⟩, hs⟩ ↦ ⟨s, ⟨by omega, h2⟩, hs.symm⟩)
            (fun hs ↦ ⟨-(g : ℤ) - 1, ⟨le_rfl, by omega⟩, hs.symm⟩),
          fun ⟨s, ⟨h1, h2⟩, hs⟩ ↦ if hlow : s = -(g : ℤ) - 1 then Or.inr (by rw [← hs, hlow])
            else Or.inl ⟨s, ⟨by omega, h2⟩, hs.symm⟩⟩
      rw [hset, card_image_sfcCyclicShift_Icc hP j (by omega)]; omega
    · have hx_nh := Finset.disjoint_right.mp hdisj hx_tail
      have hset : (Finset.univ.filter fun i : Fin P ↦
            v ∈ sfcOverlapSubdomain σ P hP ((g : ℝ) + 1 / 2) i) =
          (Finset.Icc (-(g : ℤ)) ((g : ℤ) + 1)).image (sfcCyclicShift hP j) := by
        ext i; rw [Finset.mem_filter, Finset.mem_image, mem_sfcOverlapSubdomain,
          mem_sfcOverlapBlock_iff_of_mem_balancedBlock hP hj, hfl, hη]
        simp only [Finset.mem_univ, true_and, hx_tail, hx_nh, false_and, or_false, Finset.mem_Icc]
        exact ⟨fun h ↦ h.elim (fun ⟨s, ⟨h1, h2⟩, hs⟩ ↦ ⟨s, ⟨h1, by omega⟩, hs.symm⟩)
            (fun hs ↦ ⟨(g : ℤ) + 1, ⟨by omega, le_rfl⟩, hs.symm⟩),
          fun ⟨s, ⟨h1, h2⟩, hs⟩ ↦ if hhi : s = (g : ℤ) + 1 then Or.inr (by rw [← hs, hhi])
            else Or.inl ⟨s, ⟨h1, by omega⟩, hs.symm⟩⟩
      rw [hset, card_image_sfcCyclicShift_Icc hP j (by omega)]; omega
/-- Fault-tolerance redundancy lower bound: whenever `(n : ℝ) / 2 ≤ γ` and `n ≤ P - 1`, every
point `v : V` belongs to at least `n + 1` enlarged subdomains. -/
theorem sfcOverlapCount_ge_of_half_nat_le {P n : ℕ} (hP : 1 ≤ P) (hn : n ≤ P - 1) {γ : ℝ}
    (hγ : (n : ℝ) / 2 ≤ γ) (σ : Fin N ≃ V) (v : V) : n + 1 ≤ sfcOverlapCount σ P hP γ v := by
  rw [← sfcOverlapCount_half_nat hP hn σ v, sfcOverlapCount_def, sfcOverlapCount_def]
  exact Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hi).1, sfcOverlapSubdomain_mono hP hγ σ i (Finset.mem_filter.mp hi).2⟩
/-- Sharpness of the upper bound `n ≤ P - 1`: when `P ≤ n`, the overlap multiplicity at
`γ = n / 2` saturates at `P`, strictly below `n + 1`. -/
theorem sfcOverlapCount_half_nat_of_le {P n : ℕ} (hP : 1 ≤ P) (hn : P ≤ n) (σ : Fin N ≃ V)
    (v : V) : sfcOverlapCount σ P hP ((n : ℝ) / 2) v = P ∧
      sfcOverlapCount σ P hP ((n : ℝ) / 2) v < n + 1 := by
  have hγ : ((P - 1 : ℕ) : ℝ) / 2 ≤ (n : ℝ) / 2 := by
    linarith [show ((P - 1 : ℕ) : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr (by omega)]
  have hge := sfcOverlapCount_ge_of_half_nat_le hP le_rfl hγ σ v
  have hle := sfcOverlapCount_le σ P hP ((n : ℝ) / 2) v
  exact ⟨by omega, by omega⟩
end OverlapMultiplicity

/-- Fault-tolerant covering under processor failures: for `(n : ℝ) / 2 ≤ γ` and `n ≤ P - 1`, the
surviving processors `Finset.univ \ F` still cover all of `V` whenever `F.card ≤ n`. -/
theorem biUnion_sdiff_sfcOverlapSubdomain_of_card_le {N P n : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (hP : 1 ≤ P) (hn : n ≤ P - 1) {γ : ℝ} (hγ : (n : ℝ) / 2 ≤ γ)
    (σ : Fin N ≃ V) {F : Finset (Fin P)} (hF : F.card ≤ n) :
    (Finset.univ \ F).biUnion (sfcOverlapSubdomain σ P hP γ) = Finset.univ := by
  apply Finset.eq_univ_of_forall; intro v
  have hcard := lt_of_le_of_lt hF (sfcOverlapCount_ge_of_half_nat_le hP hn hγ σ v)
  rw [sfcOverlapCount_def] at hcard
  obtain ⟨i, hi_mem, hi_notF⟩ := Finset.not_subset.mp fun hsub ↦
    not_le_of_gt hcard (Finset.card_le_card hsub)
  exact Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi_notF⟩, (Finset.mem_filter.mp hi_mem).2⟩

/-- Non-uniform overlap multiplicity at a non-half-integer parameter: for `γ = 1 / 4`, `P = 3`,
`N = 6`, and `σ = Equiv.refl (Fin 6)`, a single enlarged subdomain contains points whose overlap
multiplicities differ (`1 ≠ 2`). -/
theorem exists_sfcOverlapSubdomain_quarter_count_ne :
    ∃ (i : Fin 3) (u w : Fin 6),
      u ∈ sfcOverlapSubdomain (Equiv.refl (Fin 6)) 3 (by decide) (1 / 4) i ∧
        w ∈ sfcOverlapSubdomain (Equiv.refl (Fin 6)) 3 (by decide) (1 / 4) i ∧
        sfcOverlapCount (Equiv.refl (Fin 6)) 3 (by decide) (1 / 4) u ≠
          sfcOverlapCount (Equiv.refl (Fin 6)) 3 (by decide) (1 / 4) w := by
  have hP : 1 ≤ 3 := by decide
  have hs0 : balancedBlockSize 6 3 0 = 2 := balancedBlockSize_of_dvd (by decide) 0
  have ho0 : balancedBlockOffset 6 3 0 = 0 := balancedBlockOffset_zero 6 3
  have h0_blk : (0 : Fin 6) ∈ balancedBlock 6 3 0 := by rw [mem_balancedBlock, ho0, hs0]; decide
  have h1_blk : (1 : Fin 6) ∈ balancedBlock 6 3 0 := by rw [mem_balancedBlock, ho0, hs0]; decide
  have h0_in0 : (0 : Fin 6) ∈ sfcOverlapSubdomain (Equiv.refl (Fin 6)) 3 hP (1 / 4) 0 :=
    mem_sfcOverlapSubdomain.mpr (balancedBlock_subset_sfcOverlapBlock 6 3 hP _ 0 h0_blk)
  have h1_in0 : (1 : Fin 6) ∈ sfcOverlapSubdomain (Equiv.refl (Fin 6)) 3 hP (1 / 4) 0 :=
    mem_sfcOverlapSubdomain.mpr (balancedBlock_subset_sfcOverlapBlock 6 3 hP _ 0 h1_blk)
  refine ⟨0, 0, 1, h0_in0, h1_in0, ?_⟩
  have hfl_q : ⌊(1 / 4 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  have hfl_m : ⌊(1 / 4 : ℝ) * (2 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  have hcl_m : ⌈(1 / 4 : ℝ) * (2 : ℝ)⌉₊ = 1 := by
    rw [Nat.ceil_eq_iff (by decide)]; push_cast; norm_num
  have h0_nh : (0 : Fin 6) ∉ balancedBlockHead 6 3 0 (1 / 4) := by
    rw [mem_balancedBlockHead, ho0, hs0, Nat.cast_ofNat, hfl_m]; rintro ⟨_, h⟩; omega
  have h0_nt : (0 : Fin 6) ∉ balancedBlockTail 6 3 0 (1 / 4) := by
    rw [mem_balancedBlockTail, ho0, hs0, Nat.cast_ofNat, hcl_m]; rintro ⟨_, h⟩; omega
  have h1_tail : (1 : Fin 6) ∈ balancedBlockTail 6 3 0 (1 / 4) := by
    rw [mem_balancedBlockTail, ho0, hs0, Nat.cast_ofNat, hcl_m]; exact ⟨h1_blk, by decide⟩
  have hset0 : (Finset.univ.filter fun k : Fin 3 ↦
        (0 : Fin 6) ∈ sfcOverlapSubdomain (Equiv.refl (Fin 6)) 3 hP (1 / 4) k) = {0} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_singleton, mem_sfcOverlapSubdomain,
      Finset.mem_univ, true_and, Equiv.refl_symm, Equiv.refl_apply,
      mem_sfcOverlapBlock_iff_of_mem_balancedBlock hP h0_blk, hfl_q, Nat.cast_zero, sub_zero,
      h0_nh, h0_nt, false_and, or_false, neg_zero, Finset.Icc_self, exists_eq_left,
      sfcCyclicShift_zero]
  have h1_in1 : (1 : Fin 6) ∈ sfcOverlapSubdomain (Equiv.refl (Fin 6)) 3 hP (1 / 4) 1 := by
    simp only [mem_sfcOverlapSubdomain, Equiv.refl_symm, Equiv.refl_apply,
      mem_sfcOverlapBlock_iff_of_mem_balancedBlock hP h1_blk, hfl_q, Nat.cast_zero, sub_zero]
    exact Or.inr (Or.inl ⟨h1_tail,
      Fin.ext (Int.natCast_inj.mp (by rw [zero_add, val_sfcCyclicShift]; decide))⟩)
  have hle2 : ({0, 1} : Finset (Fin 3)).card ≤
      sfcOverlapCount (Equiv.refl (Fin 6)) 3 hP (1 / 4) 1 := by
    rw [sfcOverlapCount_def]
    exact Finset.card_le_card fun k hk ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, by
        rcases Finset.mem_insert.mp hk with rfl | hk1
        · exact h1_in0
        · rwa [Finset.mem_singleton.mp hk1]⟩
  have hc0 : sfcOverlapCount (Equiv.refl (Fin 6)) 3 hP (1 / 4) 0 = 1 := by
    rw [sfcOverlapCount_def, hset0]; rfl
  rw [hc0]; rw [show ({0, 1} : Finset (Fin 3)).card = 2 from rfl] at hle2; omega
end CyclicEnlargement

end Papers.arxiv_2110_11211
