module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theodore P. Papalexopoulos, Christian
   Tjandraatmadja, Ross Anderson, Juan Pablo Vielma, and David Belanger, "Constrained Discrete
   Black-Box Optimization using Mixed-Integer Programming", arXiv:2110.09569 (v3),
   https://arxiv.org/abs/2110.09569. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.InformationTheory.Hamming

/-!
# One-Hot Binary Encoding and No-Good Constraints (`arXiv:2110.09569v3`)

Formalization of the domain one-hot encoding and binary no-good constraints from Section 3.3
(`\label{sec:algo_opt}`) of Papalexopoulos, Tjandraatmadja, Anderson, Vielma, and Belanger,
*Constrained Discrete Black-Box Optimization using Mixed-Integer Programming*
(`arXiv:2110.09569v3`).

## Main declarations

- **One-hot binary encoding**: `Papers.arxiv_2110_09569.oneHotEncode`,
  `Papers.arxiv_2110_09569.IsOneHotVec`, `Papers.arxiv_2110_09569.IsOneHotLPRelax`,
  `Papers.arxiv_2110_09569.isOneHotVec_oneHotEncode`,
  `Papers.arxiv_2110_09569.IsOneHotVec.isOneHotLPRelax`,
  `Papers.arxiv_2110_09569.oneHotEncode_injective`,
  `Papers.arxiv_2110_09569.existsUnique_eq_one_of_isOneHotVec`,
  `Papers.arxiv_2110_09569.existsUnique_of_isOneHotVec`,
  `Papers.arxiv_2110_09569.oneHotEquiv`,
  `Papers.arxiv_2110_09569.eq_one_iff_oneHotEquiv_symm_apply_eq`, and
  `Papers.arxiv_2110_09569.isOneHotLPRelax_not_isOneHotVec_witness`.
- **Binary no-good constraints**: `Papers.arxiv_2110_09569.noGoodExpr`,
  `Papers.arxiv_2110_09569.noGoodExpr_eq_sum_filter_add`,
  `Papers.arxiv_2110_09569.SatisfiesNoGoodCut`,
  `Papers.arxiv_2110_09569.noGoodExpr_eq_hammingDist`,
  `Papers.arxiv_2110_09569.satisfiesNoGoodCut_one_iff_ne`, and
  `Papers.arxiv_2110_09569.forall_satisfiesNoGoodCut_one_iff_notMem`.
- **One-hot Hamming distance and tightened RHS-2 cuts**:
  `Papers.arxiv_2110_09569.hammingDist_oneHotEncode`,
  `Papers.arxiv_2110_09569.noGoodExpr_oneHotEncode`,
  `Papers.arxiv_2110_09569.satisfiesNoGoodCut_two_iff_ne_of_isOneHotVec`,
  `Papers.arxiv_2110_09569.satisfiesNoGoodCut_two_iff_one_of_isOneHotVec`,
  `Papers.arxiv_2110_09569.satisfiesNoGoodCut_two_oneHotEncode_iff_ne`,
  `Papers.arxiv_2110_09569.forall_satisfiesNoGoodCut_two_iff_notMem`,
  `Papers.arxiv_2110_09569.isOneHotVec_and_noGoodCuts_iff_mem_image_diff`, and
  `Papers.arxiv_2110_09569.strict_lp_tightening_witness`.

## Source correspondence

Corresponds to `ms.tex`, Section 3.3 (`\label{sec:algo_opt}`,
`ms.tex:274–285`):
- **Domain (`ms.tex:274`)**: `oneHotEncode`, `IsOneHotVec`, `IsOneHotLPRelax`, `oneHotEquiv`, and
  LP-relaxation non-integrality gap `isOneHotLPRelax_not_isOneHotVec_witness`.
- **No-good Constraints (`ms.tex:278–285`, Eq. (3))**: `noGoodExpr`,
  `noGoodExpr_eq_sum_filter_add`, `SatisfiesNoGoodCut`, `noGoodExpr_eq_hammingDist`,
  `satisfiesNoGoodCut_one_iff_ne`, and `forall_satisfiesNoGoodCut_one_iff_notMem`.
- **Tightened RHS-2 No-Good Cut (`ms.tex:284`)**: `hammingDist_oneHotEncode`,
  `noGoodExpr_oneHotEncode`, `satisfiesNoGoodCut_two_iff_ne_of_isOneHotVec`,
  `forall_satisfiesNoGoodCut_two_iff_notMem`, and `strict_lp_tightening_witness`.
-/

@[expose] public section

open Optimization

namespace Papers.arxiv_2110_09569

/-! ### One-hot binary encoding and LP relaxation -/

section OneHotEncoding

variable {ι : Type*} {α : ι → Type*}

/-- Flattened one-hot encoding `z_{i,j} = 1` if `x i = j` else `0` for `x : ∀ i, α i`. -/
def oneHotEncode [∀ i, DecidableEq (α i)] (x : ∀ i, α i) : (Σ i, α i) → ℝ :=
  fun p ↦ if x p.1 = p.2 then 1 else 0

lemma oneHotEncode_def [∀ i, DecidableEq (α i)] (x : ∀ i, α i) :
    oneHotEncode x = fun p ↦ if x p.1 = p.2 then 1 else 0 := rfl

@[simp, grind =]
lemma oneHotEncode_apply [∀ i, DecidableEq (α i)] (x : ∀ i, α i) (p : Σ i, α i) :
    oneHotEncode x p = if x p.1 = p.2 then 1 else 0 := rfl

/-- `oneHotEncode x p = 1` if and only if coordinate `p.1` of `x` equals `p.2`. -/
lemma oneHotEncode_eq_one_iff [∀ i, DecidableEq (α i)] {x : ∀ i, α i} {p : Σ i, α i} :
    oneHotEncode x p = 1 ↔ x p.1 = p.2 := by
  simp only [oneHotEncode_apply]
  split_ifs with h <;> simp [h]

/-- `oneHotEncode x p = 0` if and only if coordinate `p.1` of `x` differs from `p.2`. -/
lemma oneHotEncode_eq_zero_iff [∀ i, DecidableEq (α i)] {x : ∀ i, α i} {p : Σ i, α i} :
    oneHotEncode x p = 0 ↔ x p.1 ≠ p.2 := by
  simp only [oneHotEncode_apply]
  split_ifs with h <;> simp [h]

/-- Every coordinate of `oneHotEncode x` is binary (`0` or `1`). -/
theorem isBinaryVec_oneHotEncode [∀ i, DecidableEq (α i)] (x : ∀ i, α i) :
    IsBinaryVec (oneHotEncode x) := fun p ↦ by
  rw [oneHotEncode_apply]
  exact isBinary_ite (x p.1 = p.2)

/-- The one-hot encoding map `oneHotEncode` is injective. -/
theorem oneHotEncode_injective [∀ i, DecidableEq (α i)] :
    Function.Injective (oneHotEncode (α := α)) := by
  intro x y hxy
  ext i
  have hi : oneHotEncode x ⟨i, x i⟩ = oneHotEncode y ⟨i, x i⟩ := congrFun hxy ⟨i, x i⟩
  rw [(oneHotEncode_eq_one_iff (p := ⟨i, x i⟩)).mpr rfl, eq_comm, oneHotEncode_eq_one_iff] at hi
  exact hi.symm

section FiniteFibers

variable [∀ i, Fintype (α i)]

/-- A vector `z : (Σ i, α i) → ℝ` is a valid one-hot vector if it is binary and sums to `1` on
each fiber `α i`. -/
def IsOneHotVec (z : (Σ i, α i) → ℝ) : Prop :=
  IsBinaryVec z ∧ ∀ i : ι, ∑ j : α i, z ⟨i, j⟩ = 1

lemma isOneHotVec_def (z : (Σ i, α i) → ℝ) :
    IsOneHotVec z = (IsBinaryVec z ∧ ∀ i : ι, ∑ j : α i, z ⟨i, j⟩ = 1) := rfl

@[simp, grind =]
lemma isOneHotVec_iff {z : (Σ i, α i) → ℝ} :
    IsOneHotVec z ↔ IsBinaryVec z ∧ ∀ i : ι, ∑ j : α i, z ⟨i, j⟩ = 1 := Iff.rfl

/-- LP relaxation of the one-hot constraints: `z` lies in `[0, 1]^(Σ i, α i)` and sums to `1`
on each fiber `α i`. -/
def IsOneHotLPRelax (z : (Σ i, α i) → ℝ) : Prop :=
  IsUnitIntervalVec z ∧ ∀ i : ι, ∑ j : α i, z ⟨i, j⟩ = 1

lemma isOneHotLPRelax_def (z : (Σ i, α i) → ℝ) :
    IsOneHotLPRelax z = (IsUnitIntervalVec z ∧ ∀ i : ι, ∑ j : α i, z ⟨i, j⟩ = 1) := rfl

@[simp, grind =]
lemma isOneHotLPRelax_iff {z : (Σ i, α i) → ℝ} :
    IsOneHotLPRelax z ↔ IsUnitIntervalVec z ∧ ∀ i : ι, ∑ j : α i, z ⟨i, j⟩ = 1 := Iff.rfl

/-- The one-hot encoding `oneHotEncode x` satisfies `IsOneHotVec`. -/
theorem isOneHotVec_oneHotEncode [∀ i, DecidableEq (α i)] (x : ∀ i, α i) :
    IsOneHotVec (oneHotEncode x) := by
  refine ⟨isBinaryVec_oneHotEncode x, fun i ↦ ?_⟩
  classical
  simp [oneHotEncode_apply]

/-- Every one-hot binary vector satisfies the one-hot LP relaxation. -/
theorem IsOneHotVec.isOneHotLPRelax {z : (Σ i, α i) → ℝ} (hz : IsOneHotVec z) :
    IsOneHotLPRelax z :=
  ⟨hz.1.isUnitIntervalVec, hz.2⟩

/-- In any one-hot vector `z`, each fiber `α i` contains a unique element `j`
with `z ⟨i, j⟩ = 1`. -/
theorem existsUnique_eq_one_of_isOneHotVec {z : (Σ i, α i) → ℝ} (hz : IsOneHotVec z) (i : ι) :
    ∃! j : α i, z ⟨i, j⟩ = 1 := by
  classical
  have hsum : ∑ j : α i, z ⟨i, j⟩ =
      ((Finset.univ.filter fun j : α i ↦ z ⟨i, j⟩ = 1).card : ℝ) := by
    have hcongr : ∑ j : α i, z ⟨i, j⟩ = ∑ j : α i, if z ⟨i, j⟩ = 1 then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases (isBinary_iff _).mp (hz.1 ⟨i, j⟩) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hcongr, Finset.sum_boole]
  have hcard : (Finset.univ.filter fun j : α i ↦ z ⟨i, j⟩ = 1).card = 1 := by
    exact_mod_cast hsum.symm.trans (hz.2 i)
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
  have hjMem : j ∈ Finset.univ.filter fun k : α i ↦ z ⟨i, k⟩ = 1 := by
    rw [hj]; exact Finset.mem_singleton_self j
  refine ⟨j, (Finset.mem_filter.mp hjMem).2, fun k hk ↦ ?_⟩
  have hkMem : k ∈ Finset.univ.filter fun m : α i ↦ z ⟨i, m⟩ = 1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
  rw [hj, Finset.mem_singleton] at hkMem
  exact hkMem

/-- Every one-hot binary vector `z` is the encoding `oneHotEncode x` of a unique `x : ∀ i, α i`. -/
theorem existsUnique_of_isOneHotVec [∀ i, DecidableEq (α i)] {z : (Σ i, α i) → ℝ}
    (hz : IsOneHotVec z) : ∃! x : ∀ i, α i, oneHotEncode x = z := by
  classical
  have hfiber := fun i ↦ existsUnique_eq_one_of_isOneHotVec hz i
  let x : ∀ i, α i := fun i ↦ (hfiber i).exists.choose
  have hx : oneHotEncode x = z := by
    funext ⟨i, j⟩
    have hxspec : z ⟨i, x i⟩ = 1 := (hfiber i).exists.choose_spec
    rw [oneHotEncode_apply]
    dsimp only
    split_ifs with hij
    · rw [← hij, hxspec]
    · symm
      exact (hz.1 ⟨i, j⟩).eq_zero_of_ne_one fun hj1 ↦
        hij ((hfiber i).unique hj1 hxspec).symm
  exact ⟨x, hx, fun y hy ↦ oneHotEncode_injective (hy.trans hx.symm)⟩

/-- Explicit equivalence between decision vectors `∀ i, α i` and valid one-hot binary vectors
`{z : (Σ i, α i) → ℝ // IsOneHotVec z}`. -/
noncomputable def oneHotEquiv [∀ i, DecidableEq (α i)] :
    (∀ i, α i) ≃ {z : (Σ i, α i) → ℝ // IsOneHotVec z} where
  toFun x := ⟨oneHotEncode x, isOneHotVec_oneHotEncode x⟩
  invFun z := (existsUnique_of_isOneHotVec z.2).exists.choose
  left_inv x := oneHotEncode_injective
    (existsUnique_of_isOneHotVec (isOneHotVec_oneHotEncode x)).exists.choose_spec
  right_inv z := Subtype.ext (existsUnique_of_isOneHotVec z.2).exists.choose_spec

@[simp, grind =]
lemma oneHotEquiv_apply [∀ i, DecidableEq (α i)] (x : ∀ i, α i) :
    (oneHotEquiv x : (Σ i, α i) → ℝ) = oneHotEncode x := rfl

@[simp, grind =]
lemma oneHotEquiv_symm_apply [∀ i, DecidableEq (α i)] (x : ∀ i, α i)
    (hx : IsOneHotVec (oneHotEncode x)) :
    oneHotEquiv.symm ⟨oneHotEncode x, hx⟩ = x :=
  (oneHotEquiv.symm_apply_eq).mpr (Subtype.ext rfl)

/-- Re-encoding the decoded vector `oneHotEquiv.symm ⟨z, hz⟩` recovers `z`. -/
@[simp, grind =]
lemma oneHotEncode_oneHotEquiv_symm [∀ i, DecidableEq (α i)] {z : (Σ i, α i) → ℝ}
    (hz : IsOneHotVec z) :
    oneHotEncode (oneHotEquiv.symm ⟨z, hz⟩) = z :=
  congrArg Subtype.val (oneHotEquiv.apply_symm_apply ⟨z, hz⟩)

/-- A valid one-hot binary vector `z` takes value `1` at `⟨i, j⟩` if and only if its decoded
decision vector assigns `j` to coordinate `i`. -/
theorem eq_one_iff_oneHotEquiv_symm_apply_eq [∀ i, DecidableEq (α i)]
    {z : (Σ i, α i) → ℝ} (hz : IsOneHotVec z) (i : ι) (j : α i) :
    z ⟨i, j⟩ = 1 ↔ (oneHotEquiv.symm ⟨z, hz⟩) i = j := by
  conv_lhs => rw [← oneHotEncode_oneHotEquiv_symm hz]
  exact oneHotEncode_eq_one_iff

end FiniteFibers

/-- LP-relaxation non-integrality gap witness on `ι = Fin 1`, `α _ = Fin 2`: the midpoint vector
`(1/2, 1/2)` satisfies `IsOneHotLPRelax` and fails `IsOneHotVec`. -/
theorem isOneHotLPRelax_not_isOneHotVec_witness :
    IsOneHotLPRelax (fun _ : (Σ _ : Fin 1, Fin 2) ↦ (1 / 2 : ℝ)) ∧
      ¬ IsOneHotVec (fun _ : (Σ _ : Fin 1, Fin 2) ↦ (1 / 2 : ℝ)) := by
  refine ⟨⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ by norm_num⟩, fun h ↦ ?_⟩
  have h0 := (isBinary_iff _).mp (h.1 ⟨0, 0⟩)
  rcases h0 with h0 | h1
  · norm_num at h0
  · norm_num at h1

end OneHotEncoding

/-! ### Binary no-good constraints (Eq. (3)) -/

section BinaryNoGood

variable {κ : Type*} [Fintype κ]

/-- No-good linear expression `∑ p : κ, (if zBar p = 0 then z p else 1 - z p)` measuring distance
from a reference binary vector `zBar`. -/
noncomputable def noGoodExpr (z zBar : κ → ℝ) : ℝ :=
  ∑ p : κ, if zBar p = 0 then z p else (1 - z p)

lemma noGoodExpr_def (z zBar : κ → ℝ) :
    noGoodExpr z zBar = ∑ p : κ, if zBar p = 0 then z p else (1 - z p) := rfl

@[simp, grind =]
lemma noGoodExpr_apply (z zBar : κ → ℝ) :
    noGoodExpr z zBar = ∑ p : κ, if zBar p = 0 then z p else (1 - z p) := rfl

/-- Partition form of `noGoodExpr` whenever `zBar` is binary:
`∑_{zBar p = 0} z p + ∑_{zBar p = 1} (1 - z p)`. -/
theorem noGoodExpr_eq_sum_filter_add (z : κ → ℝ) {zBar : κ → ℝ} (hzBar : IsBinaryVec zBar) :
    noGoodExpr z zBar =
      (∑ p with zBar p = 0, z p) + (∑ p with zBar p = 1, (1 - z p)) := by
  rw [noGoodExpr_apply, Finset.sum_ite]
  congr 1
  refine Finset.sum_congr (Finset.ext fun p ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases isBinaryVec_iff.mp hzBar p with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Satisfaction of the no-good constraint `r ≤ noGoodExpr z zBar` with RHS radius `r`. -/
def SatisfiesNoGoodCut (r : ℝ) (z zBar : κ → ℝ) : Prop :=
  r ≤ noGoodExpr z zBar

lemma satisfiesNoGoodCut_def (r : ℝ) (z zBar : κ → ℝ) :
    SatisfiesNoGoodCut r z zBar = (r ≤ noGoodExpr z zBar) := rfl

@[simp, grind =]
lemma satisfiesNoGoodCut_iff {r : ℝ} {z zBar : κ → ℝ} :
    SatisfiesNoGoodCut r z zBar ↔ r ≤ noGoodExpr z zBar := Iff.rfl

/-- Strengthening the radius `r₂` to a smaller radius `r₁ ≤ r₂` preserves `SatisfiesNoGoodCut`. -/
theorem SatisfiesNoGoodCut.mono {r₁ r₂ : ℝ} {z zBar : κ → ℝ} (hr : r₁ ≤ r₂)
    (h : SatisfiesNoGoodCut r₂ z zBar) : SatisfiesNoGoodCut r₁ z zBar :=
  le_trans hr (satisfiesNoGoodCut_iff.mp h)

/-- On unit-interval vectors `z ∈ [0, 1]^κ`, `noGoodExpr z zBar` is nonnegative. -/
theorem noGoodExpr_nonneg {z : κ → ℝ} (hz : IsUnitIntervalVec z) (zBar : κ → ℝ) :
    0 ≤ noGoodExpr z zBar := by
  rw [noGoodExpr_apply]
  refine Finset.sum_nonneg fun p _ ↦ ?_
  split_ifs
  · exact (isUnitIntervalVec_iff.mp hz p).1
  · exact sub_nonneg.mpr (isUnitIntervalVec_iff.mp hz p).2

/-- On binary vectors `z, zBar : κ → ℝ`, `noGoodExpr z zBar` equals the Hamming distance
`hammingDist z zBar`. -/
theorem noGoodExpr_eq_hammingDist {z zBar : κ → ℝ}
    (hz : IsBinaryVec z) (hzBar : IsBinaryVec zBar) :
    noGoodExpr z zBar = (hammingDist z zBar : ℝ) := by
  rw [noGoodExpr_apply, hammingDist, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases (isBinary_iff _).mp (hz p) with hzVal | hzVal <;>
    rcases (isBinary_iff _).mp (hzBar p) with hbVal | hbVal <;>
    simp [hzVal, hbVal]

/-- For binary vectors `z, zBar : κ → ℝ`, the RHS-1 no-good cut holds iff `z ≠ zBar`. -/
theorem satisfiesNoGoodCut_one_iff_ne {z zBar : κ → ℝ}
    (hz : IsBinaryVec z) (hzBar : IsBinaryVec zBar) :
    SatisfiesNoGoodCut 1 z zBar ↔ z ≠ zBar := by
  rw [satisfiesNoGoodCut_iff, noGoodExpr_eq_hammingDist hz hzBar]
  have hcast : (1 : ℝ) ≤ (hammingDist z zBar : ℝ) ↔ 1 ≤ hammingDist z zBar := by
    exact_mod_cast Iff.rfl
  rw [hcast, Nat.one_le_iff_ne_zero, hammingDist_ne_zero]

/-- For a binary vector `z` and a finite set `X` of binary vectors, the RHS-1 no-good cuts for
all `zBar ∈ X` hold simultaneously iff `z ∉ X`. -/
theorem forall_satisfiesNoGoodCut_one_iff_notMem {z : κ → ℝ} (hz : IsBinaryVec z)
    (X : Finset (κ → ℝ)) (hX : ∀ zBar ∈ X, IsBinaryVec zBar) :
    (∀ zBar ∈ X, SatisfiesNoGoodCut 1 z zBar) ↔ z ∉ X := by
  refine ⟨fun h hzMem ↦ (satisfiesNoGoodCut_one_iff_ne hz (hX z hzMem)).mp (h z hzMem) rfl,
    fun hzNotMem zBar hzBar ↦ (satisfiesNoGoodCut_one_iff_ne hz (hX zBar hzBar)).mpr fun heq ↦
      hzNotMem (heq ▸ hzBar)⟩

end BinaryNoGood

/-! ### One-hot Hamming distance and tightened RHS-2 no-good cuts -/

section OneHotNoGood

variable {ι : Type*} {α : ι → Type*}

/-- One-hot encoding doubles Hamming distance:
`hammingDist (oneHotEncode x) (oneHotEncode xBar) = 2 * hammingDist x xBar`. -/
theorem hammingDist_oneHotEncode [Fintype ι] [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (x xBar : ∀ i, α i) :
    hammingDist (oneHotEncode x) (oneHotEncode xBar) = 2 * hammingDist x xBar := by
  rw [hammingDist, Finset.card_filter, Fintype.sum_sigma, hammingDist, Finset.card_filter,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : x i = xBar i
  · simp [oneHotEncode_apply, hi]
  · have hpair : Finset.univ.filter (fun j : α i ↦
        oneHotEncode x ⟨i, j⟩ ≠ oneHotEncode xBar ⟨i, j⟩) = {x i, xBar i} := by
      ext j
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, oneHotEncode_apply]
      by_cases h1 : j = x i <;> by_cases h2 : j = xBar i
      · exact absurd (h1.symm.trans h2) hi
      · simp [h1, Ne.symm hi]
      · simp [h2, hi]
      · simp [Ne.symm h1, Ne.symm h2, h1, h2]
    rw [← Finset.card_filter, hpair, Finset.card_pair hi]
    simp [hi]

/-- Evaluating `noGoodExpr` on one-hot encodings equals `2 * hammingDist x xBar`. -/
theorem noGoodExpr_oneHotEncode [Fintype ι] [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (x xBar : ∀ i, α i) :
    noGoodExpr (oneHotEncode x) (oneHotEncode xBar) = 2 * (hammingDist x xBar : ℝ) := by
  rw [noGoodExpr_eq_hammingDist (isBinaryVec_oneHotEncode x) (isBinaryVec_oneHotEncode xBar),
    hammingDist_oneHotEncode]
  push_cast
  rfl

/-- For valid one-hot binary vectors `z, zBar`, the tightened RHS-2 no-good constraint holds
iff `z ≠ zBar`. -/
theorem satisfiesNoGoodCut_two_iff_ne_of_isOneHotVec [Fintype ι] [∀ i, Fintype (α i)]
    {z zBar : (Σ i, α i) → ℝ} (hz : IsOneHotVec z) (hzBar : IsOneHotVec zBar) :
    SatisfiesNoGoodCut 2 z zBar ↔ z ≠ zBar := by
  classical
  let x := oneHotEquiv.symm ⟨z, hz⟩
  let xBar := oneHotEquiv.symm ⟨zBar, hzBar⟩
  have hzx : oneHotEncode x = z := oneHotEncode_oneHotEquiv_symm hz
  have hzBarx : oneHotEncode xBar = zBar := oneHotEncode_oneHotEquiv_symm hzBar
  rw [← hzx, ← hzBarx, satisfiesNoGoodCut_iff, noGoodExpr_oneHotEncode,
    oneHotEncode_injective.ne_iff]
  have hle : (2 : ℝ) ≤ 2 * (hammingDist x xBar : ℝ) ↔ 1 ≤ hammingDist x xBar := by
    have hcast : (1 : ℝ) ≤ (hammingDist x xBar : ℝ) ↔ 1 ≤ hammingDist x xBar := by
      exact_mod_cast Iff.rfl
    rw [← hcast]
    constructor <;> intro h <;> linarith
  rw [hle, Nat.one_le_iff_ne_zero, hammingDist_ne_zero]

/-- On valid one-hot binary vectors `z, zBar`, the tightened RHS-2 no-good constraint is
equivalent to the RHS-1 no-good constraint. -/
theorem satisfiesNoGoodCut_two_iff_one_of_isOneHotVec [Fintype ι] [∀ i, Fintype (α i)]
    {z zBar : (Σ i, α i) → ℝ} (hz : IsOneHotVec z) (hzBar : IsOneHotVec zBar) :
    SatisfiesNoGoodCut 2 z zBar ↔ SatisfiesNoGoodCut 1 z zBar :=
  (satisfiesNoGoodCut_two_iff_ne_of_isOneHotVec hz hzBar).trans
    (satisfiesNoGoodCut_one_iff_ne hz.1 hzBar.1).symm

/-- For one-hot encodings of `x, xBar : ∀ i, α i`, the RHS-2 no-good constraint holds iff
`x ≠ xBar`. -/
theorem satisfiesNoGoodCut_two_oneHotEncode_iff_ne [Fintype ι] [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (x xBar : ∀ i, α i) :
    SatisfiesNoGoodCut 2 (oneHotEncode x) (oneHotEncode xBar) ↔ x ≠ xBar :=
  (satisfiesNoGoodCut_two_iff_ne_of_isOneHotVec (isOneHotVec_oneHotEncode x)
    (isOneHotVec_oneHotEncode xBar)).trans oneHotEncode_injective.ne_iff

/-- Excluding a finite set `X` of queried points from a domain `Ω` via one-hot encoding and
RHS-2 no-good constraints yields `{y ∈ Ω | y ∉ X}`. -/
theorem forall_satisfiesNoGoodCut_two_iff_notMem [Fintype ι] [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (Ω : Set (∀ i, α i)) (X : Finset (∀ i, α i)) (x : ∀ i, α i) :
    (x ∈ Ω ∧ ∀ xBar ∈ X, SatisfiesNoGoodCut 2 (oneHotEncode x) (oneHotEncode xBar)) ↔
      x ∈ ({y ∈ Ω | y ∉ X} : Set (∀ i, α i)) := by
  simp only [satisfiesNoGoodCut_two_oneHotEncode_iff_ne, Set.mem_sep_iff]
  refine and_congr_right fun _ ↦ ?_
  exact ⟨fun h hx ↦ h x hx rfl, fun h xBar hxBar heq ↦ h (heq ▸ hxBar)⟩

/-- In the lifted one-hot space `(Σ i, α i) → ℝ`, one-hot binary vectors encoding elements of `Ω`
and satisfying RHS-2 no-good constraints for every `xBar ∈ X` form precisely
`oneHotEncode '' {y ∈ Ω | y ∉ X}`. -/
theorem isOneHotVec_and_noGoodCuts_iff_mem_image_diff [Fintype ι] [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (Ω : Set (∀ i, α i)) (X : Finset (∀ i, α i))
    (z : (Σ i, α i) → ℝ) :
    (IsOneHotVec z ∧ (∃ x ∈ Ω, oneHotEncode x = z) ∧
      ∀ xBar ∈ X, SatisfiesNoGoodCut 2 z (oneHotEncode xBar)) ↔
      z ∈ oneHotEncode '' ({y ∈ Ω | y ∉ X} : Set (∀ i, α i)) := by
  constructor
  · rintro ⟨_, ⟨x, hxΩ, rfl⟩, hcuts⟩
    exact ⟨x, (forall_satisfiesNoGoodCut_two_iff_notMem Ω X x).mp ⟨hxΩ, hcuts⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hxΩ, hcuts⟩ := (forall_satisfiesNoGoodCut_two_iff_notMem Ω X x).mpr hx
    exact ⟨isOneHotVec_oneHotEncode x, ⟨x, hxΩ, rfl⟩, hcuts⟩

/-- Strict LP tightening witness on `ι = Fin 1`, `α _ = Fin 2`: the fractional one-hot point
`zFrac = (1/2, 1/2)` satisfies `IsOneHotLPRelax zFrac` and the RHS-1 no-good cut against
`zBar = oneHotEncode ![0]`, yet is eliminated by the tightened RHS-2 no-good cut. -/
theorem strict_lp_tightening_witness :
    IsOneHotLPRelax (fun _ : (Σ _ : Fin 1, Fin 2) ↦ (1 / 2 : ℝ)) ∧
      ¬ IsOneHotVec (fun _ : (Σ _ : Fin 1, Fin 2) ↦ (1 / 2 : ℝ)) ∧
      SatisfiesNoGoodCut 1 (fun _ : (Σ _ : Fin 1, Fin 2) ↦ (1 / 2 : ℝ))
        (oneHotEncode (![0] : ∀ _ : Fin 1, Fin 2)) ∧
      ¬ SatisfiesNoGoodCut 2 (fun _ : (Σ _ : Fin 1, Fin 2) ↦ (1 / 2 : ℝ))
        (oneHotEncode (![0] : ∀ _ : Fin 1, Fin 2)) := by
  have h01 : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  have h02 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hsum : noGoodExpr (fun _ : (Σ _ : Fin 1, Fin 2) ↦ (1 / 2 : ℝ))
      (oneHotEncode (![0] : ∀ _ : Fin 1, Fin 2)) = 1 := by
    rw [noGoodExpr_apply, Fintype.sum_sigma, h01, Finset.sum_singleton, h02,
      Finset.sum_pair (by decide)]
    simp only [oneHotEncode_apply, Fin.isValue, Matrix.cons_val_zero, ↓reduceIte,
      one_ne_zero, Fin.reduceEq]
    norm_num
  refine ⟨isOneHotLPRelax_not_isOneHotVec_witness.1, isOneHotLPRelax_not_isOneHotVec_witness.2,
    ?_, ?_⟩
  · rw [satisfiesNoGoodCut_iff, hsum]
  · rw [satisfiesNoGoodCut_iff, hsum]
    norm_num

end OneHotNoGood

end Papers.arxiv_2110_09569
