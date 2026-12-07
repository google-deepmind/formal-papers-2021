module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Levin, "Climbing LP Algorithms",
   arXiv:2101.00101 (v2), https://arxiv.org/abs/2101.00101, DOI:
   https://doi.org/10.1145/3406325.3457137. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_00101.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp

/-!
# Maintaining Sparsity in the Dual Matrix Algorithm

This module formalizes Section 3 (`Maintaining Sparsity.`) of Leonid A. Levin's paper on the
Dual Matrix Algorithm (DMA). Whenever a nonnegative row vector $b \in \mathbb{R}^m$ has support
$S = \{i : b_i \ne 0\}$ of size $|S| > n$, the space of vectors $f \in \mathbb{R}^m$ supported on
$S$ with $f A = \mathbf{0}$ has dimension at least $|S| - n \ge 1$. Pivoting on a nonzero
$f \in F$ and an index $i \in S$ maximizing $|f_i| / b_i$ via
$b \leftarrow b - (b_i / f_i) f$ preserves $b A$ and nonnegativity $b \ge \mathbf{0}$ while
annulling $b_i$ and shrinking $|S|$. Simultaneously eliminating the $i$-th coordinate from the
remaining vectors in $F$ preserves linear independence. Iterating this step reduces each row of
$B$ to at most $n$ nonzero entries (at most $n^2$ overall) without altering $C = B A$.

## Main declarations

- `Papers.«arxiv-2101.00101».supportSet`: support set $\{i : b_i \ne 0\}$ of a row vector.
- `Papers.«arxiv-2101.00101».finrank_nullspace_on_support`,
  `Papers.«arxiv-2101.00101».exists_nonzero_nullspace_on_support`:
  lower bound $|S| - n$ on the dimension of $\{f : \mathrm{supp}(f) \subseteq S \wedge f A = 0\}$
  and existence of a nonzero nullspace dependency when $n < |S|$.
- `Papers.«arxiv-2101.00101».sparsifyStep`,
  `Papers.«arxiv-2101.00101».exists_max_abs_ratio_pivot`:
  maximum-ratio pivot update $b - (b_i / f_i) f$ preserving $b A$ and $b \ge 0$ while shrinking
  the support size.
- `Papers.«arxiv-2101.00101».elimCoord`,
  `Papers.«arxiv-2101.00101».linearIndependent_elimCoord`:
  simultaneous coordinate elimination on a linearly independent nullspace family $F$.
- `Papers.«arxiv-2101.00101».exists_sparse_row_eq_vecMul`,
  `Papers.«arxiv-2101.00101».exists_sparse_dualMatrix`:
  existence of nonnegative row and matrix representations with at most $n$ nonzeros per row
  preserving $b A$ and $C = B A$.

## Source correspondence

- `main.tex`, Section 3 (`Maintaining Sparsity.`, lines 185–196).
-/

@[expose] public section

namespace Papers.arxiv_2101_00101

open Matrix

/-! ### Support Set of a Row Vector -/

/-- Support set $S = \{i : b_i \ne 0\}$ of a vector `b : Fin m → ℝ`. -/
noncomputable def supportSet {m : ℕ} (b : Fin m → ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ b i ≠ 0

theorem supportSet_def {m : ℕ} (b : Fin m → ℝ) :
    supportSet b = Finset.univ.filter fun i ↦ b i ≠ 0 := by rfl

@[simp]
theorem mem_supportSet_iff {m : ℕ} {b : Fin m → ℝ} {i : Fin m} :
    i ∈ supportSet b ↔ b i ≠ 0 := by
  simp [supportSet_def]

/-- Monotonicity of support cardinality under inclusion. -/
theorem supportSet_card_le_of_subset {m : ℕ} {b : Fin m → ℝ} {S : Finset (Fin m)}
    (h : supportSet b ⊆ S) :
    (supportSet b).card ≤ S.card :=
  Finset.card_le_card h

/-- Characterization of `supportSet b ⊆ S` by vanishing outside `S`. -/
theorem supportSet_subset_iff {m : ℕ} {b : Fin m → ℝ} {S : Finset (Fin m)} :
    supportSet b ⊆ S ↔ ∀ i ∉ S, b i = 0 := by
  constructor
  · intro h i hi
    by_contra hbi
    exact hi (h (mem_supportSet_iff.mpr hbi))
  · intro h i hi
    by_contra hiS
    exact mem_supportSet_iff.mp hi (h i hiS)

/-- Every vector outside its support set has coordinate zero. -/
theorem eq_zero_of_not_mem_supportSet {m : ℕ} {b : Fin m → ℝ} {i : Fin m}
    (hi : i ∉ supportSet b) :
    b i = 0 := by
  by_contra hbi
  exact hi (mem_supportSet_iff.mpr hbi)

/-- A nonzero vector has nonempty support set. -/
theorem supportSet_nonempty_of_ne_zero {m : ℕ} {b : Fin m → ℝ} (hb : b ≠ 0) :
    (supportSet b).Nonempty := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
  exact ⟨i, mem_supportSet_iff.mpr hi⟩

/-! ### Nullspace Dimension on a Support Set -/

/-- The subspace $\{f \in \mathbb{R}^m \mid \mathrm{supp}(f) \subseteq S \wedge f A = \mathbf{0}\}$
of row vectors supported on `S` that annihilate `A` on the left. -/
def nullspaceOnSupport {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin m)) : Submodule ℝ (Fin m → ℝ) where
  carrier := {f | (∀ i ∉ S, f i = 0) ∧ f ᵥ* A = 0}
  zero_mem' := ⟨fun _ _ ↦ rfl, Matrix.zero_vecMul A⟩
  add_mem' {f g} hf hg :=
    ⟨fun i hi ↦ by simp [hf.1 i hi, hg.1 i hi],
     by rw [Matrix.add_vecMul, hf.2, hg.2, add_zero]⟩
  smul_mem' c {f} hf :=
    ⟨fun i hi ↦ by simp [hf.1 i hi],
     by rw [Matrix.smul_vecMul, hf.2, smul_zero]⟩

theorem nullspaceOnSupport_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin m)) :
    (nullspaceOnSupport A S : Set (Fin m → ℝ)) =
      {f | (∀ i ∉ S, f i = 0) ∧ f ᵥ* A = 0} := by rfl

@[simp]
theorem mem_nullspaceOnSupport_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {S : Finset (Fin m)} {f : Fin m → ℝ} :
    f ∈ nullspaceOnSupport A S ↔ (∀ i ∉ S, f i = 0) ∧ f ᵥ* A = 0 :=
  Iff.rfl

/-- Extension by zero from `S` to `Fin m` as an `ℝ`-linear map. -/
private noncomputable def extendByZero {m : ℕ} (S : Finset (Fin m)) :
    (S → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun y i := if h : i ∈ S then y ⟨i, h⟩ else 0
  map_add' y z := by
    ext i
    by_cases h : i ∈ S
    · simp [h]
    · simp [h]
  map_smul' c y := by
    ext i
    by_cases h : i ∈ S
    · simp [h]
    · simp [h]

private theorem extendByZero_not_mem {m : ℕ} (S : Finset (Fin m)) (y : S → ℝ)
    {i : Fin m} (hi : i ∉ S) :
    extendByZero S y i = 0 := by
  simp [extendByZero, hi]

/-- Left multiplication by `A` restricted to vectors supported on `S`. -/
private noncomputable def restrictedVecMul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin m)) : (S → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun y := extendByZero S y ᵥ* A
  map_add' y z := by
    rw [map_add, Matrix.add_vecMul]
  map_smul' c y := by
    rw [map_smul, Matrix.smul_vecMul, RingHom.id_apply]

/-- Linear equivalence between `ker (restrictedVecMul A S)` and `nullspaceOnSupport A S`. -/
private noncomputable def kerEquivNullspace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin m)) :
    LinearMap.ker (restrictedVecMul A S) ≃ₗ[ℝ] nullspaceOnSupport A S where
  toFun y :=
    ⟨extendByZero S y.1,
     ⟨fun i hi ↦ extendByZero_not_mem S y.1 hi, LinearMap.mem_ker.mp y.2⟩⟩
  invFun f :=
    ⟨fun x ↦ f.1 x.1, by
      rw [LinearMap.mem_ker]
      have hext : extendByZero S (fun x : S ↦ f.1 x.1) = f.1 := by
        ext i
        by_cases hi : i ∈ S
        · simp [extendByZero, hi]
        · simp [extendByZero, hi, f.2.1 i hi]
      change extendByZero S (fun x : S ↦ f.1 x.1) ᵥ* A = 0
      rw [hext]
      exact f.2.2⟩
  left_inv y := by
    ext ⟨i, hi⟩
    simp [extendByZero, hi]
  right_inv f := by
    ext i
    by_cases hi : i ∈ S
    · simp [extendByZero, hi]
    · simp [extendByZero, hi, f.2.1 i hi]
  map_add' y z := by
    ext i
    simp [map_add]
  map_smul' c y := by
    ext i
    simp [map_smul]

/-- The subspace of vectors supported on `S` in the left nullspace of `A` has dimension at
least `S.card - n` whenever `n < S.card`. -/
theorem finrank_nullspace_on_support {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin m)) (hS : n < S.card) :
    S.card - n ≤ Module.finrank ℝ (nullspaceOnSupport A S) := by
  have _ := hS
  let φ := restrictedVecMul A S
  have hker_eq :
      Module.finrank ℝ (LinearMap.ker φ) = Module.finrank ℝ (nullspaceOnSupport A S) :=
    (kerEquivNullspace A S).finrank_eq
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  have hdom : Module.finrank ℝ (S → ℝ) = S.card := by
    simp
  have hrng_le : Module.finrank ℝ (LinearMap.range φ) ≤ n := by
    calc
      Module.finrank ℝ (LinearMap.range φ) ≤ Module.finrank ℝ (Fin n → ℝ) :=
        Submodule.finrank_le (LinearMap.range φ)
      _ = n := by simp
  omega

/-- Whenever `n < S.card`, there exists a nonzero row vector `f` supported in `S` with
`f ᵥ* A = 0`. -/
theorem exists_nonzero_nullspace_on_support {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin m)) (hS : n < S.card) :
    ∃ f : Fin m → ℝ, f ≠ 0 ∧ supportSet f ⊆ S ∧ f ᵥ* A = 0 := by
  have hdim := finrank_nullspace_on_support A S hS
  have hpos : 0 < Module.finrank ℝ (nullspaceOnSupport A S) := by
    omega
  obtain ⟨f, hf0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  refine ⟨f.1, ?_, supportSet_subset_iff.mpr f.2.1, f.2.2⟩
  intro hzero
  apply hf0
  ext i
  exact congr_fun hzero i

/-- For any support `S : Finset (Fin m)`, there exists a family `F` of `S.card - n` linearly
independent row vectors supported on `S` and satisfying `F r ᵥ* A = 0`. -/
theorem exists_linearIndependent_nullspace_on_support {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin m)) :
    ∃ F : Fin (S.card - n) → (Fin m → ℝ),
      LinearIndependent ℝ F ∧ ∀ r, supportSet (F r) ⊆ S ∧ F r ᵥ* A = 0 := by
  by_cases hS : n < S.card
  · have hdim : S.card - n ≤ Module.finrank ℝ (nullspaceOnSupport A S) :=
      finrank_nullspace_on_support A S hS
    let b := Module.finBasis ℝ (nullspaceOnSupport A S)
    let F : Fin (S.card - n) → (Fin m → ℝ) := fun r ↦ (b (Fin.castLE hdim r)).1
    refine ⟨F, ?_, fun r ↦ ?_⟩
    · have hli_sub : LinearIndependent ℝ (fun r : Fin (S.card - n) ↦ b (Fin.castLE hdim r)) :=
        b.linearIndependent.comp (Fin.castLE hdim) (Fin.castLE_injective hdim)
      exact hli_sub.map' (nullspaceOnSupport A S).subtype
        (LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective _))
    · exact ⟨supportSet_subset_iff.mpr (b (Fin.castLE hdim r)).2.1,
        (b (Fin.castLE hdim r)).2.2⟩
  · have h0 : S.card - n = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hS)
    rw [h0]
    exact ⟨Fin.elim0, linearIndependent_empty_type, fun r ↦ Fin.elim0 r⟩

/-! ### Maximum-Ratio Pivot Step -/

/-- Pivot update $b \leftarrow b - (b_i / f_i) f$ used to annul the $i$-th coordinate of $b$. -/
noncomputable def sparsifyStep {m : ℕ} (b f : Fin m → ℝ) (i : Fin m) : Fin m → ℝ :=
  b - (b i / f i) • f

theorem sparsifyStep_def {m : ℕ} (b f : Fin m → ℝ) (i : Fin m) :
    sparsifyStep b f i = b - (b i / f i) • f := by rfl

@[simp]
theorem sparsifyStep_apply {m : ℕ} (b f : Fin m → ℝ) (i r : Fin m) :
    sparsifyStep b f i r = b r - (b i / f i) * f r := by rfl

/-- When `f ᵥ* A = 0`, the pivot update `sparsifyStep b f i` preserves `b ᵥ* A`. -/
theorem sparsifyStep_vecMul_eq {m n : ℕ} (b f : Fin m → ℝ) (i : Fin m)
    (A : Matrix (Fin m) (Fin n) ℝ) (hfA : f ᵥ* A = 0) :
    sparsifyStep b f i ᵥ* A = b ᵥ* A := by
  rw [sparsifyStep_def, Matrix.sub_vecMul, Matrix.smul_vecMul, hfA, smul_zero, sub_zero]

/-- If `i ∈ supportSet b` maximizes `|f r| / b r` over `r ∈ supportSet b` and
`supportSet f ⊆ supportSet b`, then `sparsifyStep b f i` remains entrywise nonnegative. -/
theorem sparsifyStep_nonneg {m : ℕ} {b f : Fin m → ℝ} {i : Fin m}
    (hb : ∀ r, 0 ≤ b r) (hsupp : supportSet f ⊆ supportSet b)
    (hi : i ∈ supportSet b) (hfi : f i ≠ 0)
    (hmax : ∀ r ∈ supportSet b, |f r| / b r ≤ |f i| / b i) :
    ∀ r, 0 ≤ sparsifyStep b f i r := by
  intro r
  rw [sparsifyStep_apply]
  by_cases hr : r ∈ supportSet b
  · have hbr_pos : 0 < b r := lt_of_le_of_ne (hb r) (Ne.symm (mem_supportSet_iff.mp hr))
    have hbi_pos : 0 < b i := lt_of_le_of_ne (hb i) (Ne.symm (mem_supportSet_iff.mp hi))
    have hfi_pos : 0 < |f i| := abs_pos.mpr hfi
    have hratio := hmax r hr
    have hmul : b i * |f r| ≤ |f i| * b r := by
      have h1 : |f r| / b r * (b r * b i) ≤ |f i| / b i * (b r * b i) :=
        mul_le_mul_of_nonneg_right hratio (mul_nonneg (le_of_lt hbr_pos) (le_of_lt hbi_pos))
      have h2 : |f r| / b r * (b r * b i) = b i * |f r| := by
        field_simp [ne_of_gt hbr_pos]
      have h3 : |f i| / b i * (b r * b i) = |f i| * b r := by
        field_simp [ne_of_gt hbi_pos]
      linarith
    have habs_term : |(b i / f i) * f r| ≤ b r := by
      rw [abs_mul, abs_div, abs_of_pos hbi_pos, div_mul_eq_mul_div,
        div_le_iff₀ hfi_pos, mul_comm (b r)]
      exact hmul
    have hle : (b i / f i) * f r ≤ b r := le_trans (le_abs_self _) habs_term
    linarith
  · have hbr : b r = 0 := eq_zero_of_not_mem_supportSet hr
    have hfr : f r = 0 := eq_zero_of_not_mem_supportSet fun hfr_mem ↦ hr (hsupp hfr_mem)
    simp [hbr, hfr]

/-- The pivot update annuls the `i`-th coordinate whenever `f i ≠ 0`. -/
theorem sparsifyStep_apply_self {m : ℕ} (b f : Fin m → ℝ) {i : Fin m} (hfi : f i ≠ 0) :
    sparsifyStep b f i i = 0 := by
  simp [sparsifyStep_apply, div_mul_cancel₀ _ hfi]

/-- Every nonzero coordinate of `sparsifyStep b f i` lies in `(supportSet b).erase i`. -/
theorem supportSet_sparsifyStep_subset {m : ℕ} {b f : Fin m → ℝ} {i : Fin m}
    (hsupp : supportSet f ⊆ supportSet b) (hfi : f i ≠ 0) :
    supportSet (sparsifyStep b f i) ⊆ (supportSet b).erase i := by
  intro r hr
  rw [mem_supportSet_iff, sparsifyStep_apply] at hr
  rw [Finset.mem_erase]
  refine ⟨?_, ?_⟩
  · intro hri
    subst hri
    exact hr (by simpa [sparsifyStep_apply] using sparsifyStep_apply_self b f hfi)
  · by_contra hrb
    have hbr : b r = 0 := eq_zero_of_not_mem_supportSet hrb
    have hfr : f r = 0 := eq_zero_of_not_mem_supportSet fun hfr_mem ↦ hrb (hsupp hfr_mem)
    exact hr (by simp [hbr, hfr])

/-- A maximum-ratio pivot strictly decreases the support cardinality of `b`. -/
theorem supportSet_sparsifyStep_card_lt {m : ℕ} {b f : Fin m → ℝ} {i : Fin m}
    (hsupp : supportSet f ⊆ supportSet b) (hi : i ∈ supportSet b) (hfi : f i ≠ 0) :
    (supportSet (sparsifyStep b f i)).card < (supportSet b).card := by
  calc
    (supportSet (sparsifyStep b f i)).card ≤ ((supportSet b).erase i).card :=
      Finset.card_le_card (supportSet_sparsifyStep_subset hsupp hfi)
    _ < (supportSet b).card := Finset.card_erase_lt_of_mem hi

/-- Existence of a pivot index `i ∈ supportSet b` with `f i ≠ 0` maximizing `|f r| / b r`. -/
theorem exists_max_abs_ratio_pivot {m : ℕ} {b f : Fin m → ℝ}
    (hb : ∀ r, 0 ≤ b r) (hf : f ≠ 0) (hsupp : supportSet f ⊆ supportSet b) :
    ∃ i ∈ supportSet b, f i ≠ 0 ∧ ∀ r ∈ supportSet b, |f r| / b r ≤ |f i| / b i := by
  obtain ⟨r₀, hr₀f⟩ := supportSet_nonempty_of_ne_zero hf
  have hr₀b : r₀ ∈ supportSet b := hsupp hr₀f
  have hne : (supportSet b).Nonempty := ⟨r₀, hr₀b⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (supportSet b) (fun r ↦ |f r| / b r) hne
  refine ⟨i, hi, ?_, hmax⟩
  intro hfi
  have hbr₀_pos : 0 < b r₀ := lt_of_le_of_ne (hb r₀) (Ne.symm (mem_supportSet_iff.mp hr₀b))
  have hfr₀_pos : 0 < |f r₀| := abs_pos.mpr (mem_supportSet_iff.mp hr₀f)
  have hratio_pos : 0 < |f r₀| / b r₀ := div_pos hfr₀_pos hbr₀_pos
  have hle := hmax r₀ hr₀b
  simp [hfi] at hle
  linarith

/-! ### Simultaneous Elimination on the Nullspace Family -/

/-- Eliminate the `i`-th coordinate of `g` using `f`: $g \leftarrow g - (g_i / f_i) f$. -/
noncomputable def elimCoord {m : ℕ} (f g : Fin m → ℝ) (i : Fin m) : Fin m → ℝ :=
  g - (g i / f i) • f

theorem elimCoord_def {m : ℕ} (f g : Fin m → ℝ) (i : Fin m) :
    elimCoord f g i = g - (g i / f i) • f := by rfl

@[simp]
theorem elimCoord_apply {m : ℕ} (f g : Fin m → ℝ) (i r : Fin m) :
    elimCoord f g i r = g r - (g i / f i) * f r := by rfl

/-- Eliminating coordinate `i` with `f` annuls the `i`-th component of `g`. -/
theorem elimCoord_apply_self {m : ℕ} (f g : Fin m → ℝ) {i : Fin m} (hfi : f i ≠ 0) :
    elimCoord f g i i = 0 := by
  simp [elimCoord_apply, div_mul_cancel₀ _ hfi]

/-- If both `f` and `g` are supported in `S` and `f i ≠ 0`, then `elimCoord f g i` is supported
in `S.erase i`. -/
theorem supportSet_elimCoord_subset {m : ℕ} {f g : Fin m → ℝ} {S : Finset (Fin m)} {i : Fin m}
    (hfS : supportSet f ⊆ S) (hgS : supportSet g ⊆ S) (hfi : f i ≠ 0) :
    supportSet (elimCoord f g i) ⊆ S.erase i := by
  intro r hr
  rw [mem_supportSet_iff, elimCoord_apply] at hr
  rw [Finset.mem_erase]
  refine ⟨?_, ?_⟩
  · intro hri
    subst hri
    exact hr (by simpa [elimCoord_apply] using elimCoord_apply_self f g hfi)
  · by_contra hrS
    have hgr : g r = 0 := eq_zero_of_not_mem_supportSet fun h ↦ hrS (hgS h)
    have hfr : f r = 0 := eq_zero_of_not_mem_supportSet fun h ↦ hrS (hfS h)
    exact hr (by simp [hgr, hfr])

/-- Coordinate elimination preserves membership in the left nullspace of `A`. -/
theorem elimCoord_vecMul_eq_zero {m n : ℕ} {f g : Fin m → ℝ} (i : Fin m)
    {A : Matrix (Fin m) (Fin n) ℝ} (hfA : f ᵥ* A = 0) (hgA : g ᵥ* A = 0) :
    elimCoord f g i ᵥ* A = 0 := by
  rw [elimCoord_def, Matrix.sub_vecMul, Matrix.smul_vecMul, hfA, hgA, smul_zero, sub_zero]

/-- Eliminating coordinate `i` from `F 1, ..., F k` using `F 0` preserves linear independence. -/
theorem linearIndependent_elimCoord {m k : ℕ} {F : Fin (k + 1) → (Fin m → ℝ)}
    (hF : LinearIndependent ℝ F) (i : Fin m) :
    LinearIndependent ℝ (fun r : Fin k ↦ elimCoord (F 0) (F r.succ) i) := by
  rw [Fintype.linearIndependent_iff] at hF ⊢
  intro g hg r
  let c0 : ℝ := -∑ s : Fin k, g s * (F s.succ i / F 0 i)
  let g' : Fin (k + 1) → ℝ := Fin.cases c0 g
  have hsum : ∑ j : Fin (k + 1), g' j • F j = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [g', Fin.cases_zero, Fin.cases_succ, c0]
    have hdist :
        ∑ s : Fin k, g s • elimCoord (F 0) (F s.succ) i =
          (∑ s : Fin k, g s • F s.succ) -
            (∑ s : Fin k, g s * (F s.succ i / F 0 i)) • F 0 := by
      simp only [elimCoord_def, smul_sub, Finset.sum_sub_distrib, smul_smul, Finset.sum_smul]
    rw [hdist] at hg
    rw [neg_smul, neg_add_eq_sub]
    exact hg
  have hall := hF g' hsum
  simpa [g'] using hall r.succ

/-! ### Row and Matrix Sparsification Theorems -/

/-- Any nonnegative row vector `b : Fin m → ℝ` can be replaced by a nonnegative row vector `b'`
with `b' ᵥ* A = b ᵥ* A` and at most `n` nonzero entries. -/
theorem exists_sparse_row_eq_vecMul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (hb : ∀ r, 0 ≤ b r) :
    ∃ b' : Fin m → ℝ, (∀ r, 0 ≤ b' r) ∧ b' ᵥ* A = b ᵥ* A ∧ (supportSet b').card ≤ n := by
  induction hcard : (supportSet b).card using Nat.strong_induction_on generalizing b with
  | ind s ih =>
    by_cases hle : (supportSet b).card ≤ n
    · exact ⟨b, hb, rfl, hle⟩
    · have hlt : n < (supportSet b).card := Nat.lt_of_not_ge hle
      obtain ⟨f, hf, hsupp, hfA⟩ := exists_nonzero_nullspace_on_support A (supportSet b) hlt
      obtain ⟨i, hi, hfi, hmax⟩ := exists_max_abs_ratio_pivot hb hf hsupp
      let b₁ := sparsifyStep b f i
      have hb₁ : ∀ r, 0 ≤ b₁ r := sparsifyStep_nonneg hb hsupp hi hfi hmax
      have hb₁A : b₁ ᵥ* A = b ᵥ* A := sparsifyStep_vecMul_eq b f i A hfA
      have hlt₁ : (supportSet b₁).card < s := by
        rw [← hcard]
        exact supportSet_sparsifyStep_card_lt hsupp hi hfi
      obtain ⟨b', hb', hb'A, hcard'⟩ := ih (supportSet b₁).card hlt₁ b₁ hb₁ rfl
      exact ⟨b', hb', hb'A.trans hb₁A, hcard'⟩

/-- Any entrywise-nonnegative matrix `B : Matrix (Fin n) (Fin m) ℝ` can be replaced by an
entrywise-nonnegative matrix `B'` having the same product `dualMatrix B' A = dualMatrix B A`
and at most `n` nonzero entries in every row. -/
theorem exists_sparse_dualMatrix {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (hB : ∀ k i, 0 ≤ B k i) :
    ∃ B' : Matrix (Fin n) (Fin m) ℝ,
      (∀ k i, 0 ≤ B' k i) ∧ dualMatrix B' A = dualMatrix B A ∧
      ∀ k : Fin n, (supportSet (B' k)).card ≤ n := by
  choose rows hB' hB'A hcard using fun k : Fin n ↦ exists_sparse_row_eq_vecMul A (B k) (hB k)
  refine ⟨Matrix.of rows, hB', ?_, hcard⟩
  rw [dualMatrix_def, dualMatrix_def]
  ext k j
  exact congr_fun (hB'A k) j

/-- Total nonzero count bound: a sparse representation `B'` with at most `n` nonzeros per row
has at most `n * n` nonzero entries overall. -/
theorem card_nonzeros_le_sq_of_row_support_le {m n : ℕ} (B' : Matrix (Fin n) (Fin m) ℝ)
    (hrow : ∀ k : Fin n, (supportSet (B' k)).card ≤ n) :
    (Finset.univ.filter fun p : Fin n × Fin m ↦ B' p.1 p.2 ≠ 0).card ≤ n * n := by
  have heq :
      (Finset.univ.filter fun p : Fin n × Fin m ↦ B' p.1 p.2 ≠ 0) =
        Finset.univ.biUnion fun k : Fin n ↦ (supportSet (B' k)).image (Prod.mk k) := by
    ext ⟨k, i⟩
    simp [supportSet_def]
  rw [heq, Finset.card_biUnion]
  · calc
      ∑ k : Fin n, ((supportSet (B' k)).image (Prod.mk k)).card
        = ∑ k : Fin n, (supportSet (B' k)).card := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          exact Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
      _ ≤ ∑ _k : Fin n, n := Finset.sum_le_sum fun k _ ↦ hrow k
      _ = n * n := by simp
  · intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨k, i⟩ hk₁ hk₂
    simp only [Finset.mem_image, Prod.mk.injEq] at hk₁ hk₂
    obtain ⟨_, _, h1, _⟩ := hk₁
    obtain ⟨_, _, h2, _⟩ := hk₂
    exact hne (h1.trans h2.symm)

/-- Equal dual matrices `dualMatrix B' A = dualMatrix B A` yield identical dual weights `d`. -/
theorem dualWeights_eq_of_dualMatrix_eq {m n : ℕ} {B B' : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : dualMatrix B' A = dualMatrix B A) :
    dualWeights B' A = dualWeights B A := by
  simp [dualWeights_def, invDualMatrix_def, hC]

/-- Equal dual matrices `dualMatrix B' A = dualMatrix B A` yield identical enclosing simplices
$\triangleleft^B$. -/
theorem dmaSimplex_eq_of_dualMatrix_eq {m n : ℕ} {B B' : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : dualMatrix B' A = dualMatrix B A) :
    dmaSimplex B' A = dmaSimplex B A := by
  simp [dmaSimplex_def, hC]

/-- Equal dual matrices `dualMatrix B' A = dualMatrix B A` yield identical scaled dual determinants
$\det(D C)$. -/
theorem scaledDualDet_eq_of_dualMatrix_eq {m n : ℕ} {B B' : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : dualMatrix B' A = dualMatrix B A) :
    scaledDualDet B' A = scaledDualDet B A := by
  rw [scaledDualDet_def, scaledDualDet_def, dualWeights_eq_of_dualMatrix_eq hC, hC]

end Papers.arxiv_2101_00101
