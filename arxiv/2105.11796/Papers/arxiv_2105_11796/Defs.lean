module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Kim, Stanley Bak, Parasara Sridhar
   Duggirala, "Automatic Dynamic Parallelotope Bundles for Reachability Analysis of Nonlinear
   Systems", arXiv:2105.11796 (v2), https://arxiv.org/abs/2105.11796. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import PaperLib.Geometry.Convex.Zonotope

/-!
# Preliminaries: Discrete-Time Reachable Sets, Parallelotopes, and Bundles

This module formalizes the foundational definitions and representation theorems from Section 3
(`prelims.tex`) of Kim, Bak, and Duggirala, *Automatic Dynamic Parallelotope Bundles for
Reachability Analysis of Nonlinear Systems* (`arXiv:2105.11796v2`):

- **Discrete-time nonlinear dynamical systems** (`trajectory`, `reachableSet`, Eqs. (1)–(2)).
- **Generator representation of a parallelotope** (`GenParallelotope`, Eq. (3)) and its exact
  identification with a translated `Convex.zonotope`.
- **Half-space representation of a parallelotope** (`HalfSpaceParallelotope`, unnumbered display
  in `prelims.tex:42-44`; Eq. (4) is Example 1's matrix inequality) and its vertex-based conversion
  (`vertexZero`, `vertexSucc`, `toGenParallelotope`) into generator representation, together with
  the set-equivalence theorem `toGenParallelotope_toSet_eq` for nonsingular template matrices.
- **Parallelotope bundles** (`ParallelotopeBundle`, Eq. (5)) as finite intersections of
  parallelotopes, including shared-template bundles (`SharedTemplateBundle`).
- **Conservative box optimization upper bounds** (`BoxUpperBoundSolver`, `optBox`, Eq. (6)).
-/

namespace Papers.arxiv_2105_11796

open Matrix

public section

/-! ### Discrete-Time Nonlinear Systems and Reachable Sets -/

/-- The `k`-th state `ξ(x₀, k)` along the discrete-time trajectory `x⁺ = f(x)` starting at
`x₀ : Fin n → ℝ` (Section 3, Eq. (1)). -/
@[expose] def trajectory {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ) (k : ℕ) :
    Fin n → ℝ :=
  f^[k] x₀

/-- Definitional unfolding of `trajectory`. -/
theorem trajectory_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ) (k : ℕ) :
    trajectory f x₀ k = f^[k] x₀ := rfl

/-- At step `0`, the trajectory equals the initial state `x₀`. -/
@[simp]
theorem trajectory_zero {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ) :
    trajectory f x₀ 0 = x₀ := rfl

/-- Advancing a trajectory by one discrete step applies `f`. -/
@[simp]
theorem trajectory_succ {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ) (k : ℕ) :
    trajectory f x₀ (k + 1) = f (trajectory f x₀ k) :=
  Function.iterate_succ_apply' f k x₀

/-- The reachable set `Θ_k = { ξ(x, k) | x ∈ Θ }` at step `k` from an initial set
`Θ : Set (Fin n → ℝ)` under dynamics `f` (Section 3, Eq. (2)). -/
@[expose] def reachableSet {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (Θ : Set (Fin n → ℝ))
    (k : ℕ) : Set (Fin n → ℝ) :=
  (fun x ↦ trajectory f x k) '' Θ

/-- Definitional unfolding of `reachableSet`. -/
theorem reachableSet_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (Θ : Set (Fin n → ℝ)) (k : ℕ) :
    reachableSet f Θ k = (fun x ↦ trajectory f x k) '' Θ := rfl

/-- Membership characterization for `reachableSet`. -/
@[simp]
theorem mem_reachableSet_iff {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)} {Θ : Set (Fin n → ℝ)}
    {k : ℕ} {y : Fin n → ℝ} :
    y ∈ reachableSet f Θ k ↔ ∃ x ∈ Θ, trajectory f x k = y := Iff.rfl

/-- At step `0`, the reachable set is the initial set `Θ`. -/
@[simp]
theorem reachableSet_zero {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (Θ : Set (Fin n → ℝ)) :
    reachableSet f Θ 0 = Θ := by
  ext y
  simp

/-- The reachable set at step `k + 1` is the image under `f` of the reachable set at step `k`. -/
theorem reachableSet_succ {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (Θ : Set (Fin n → ℝ)) (k : ℕ) :
    reachableSet f Θ (k + 1) = f '' reachableSet f Θ k := by
  ext y
  simp only [mem_reachableSet_iff, trajectory_succ, Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨trajectory f x k, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- Monotonicity of `reachableSet` in the initial set `Θ`. -/
theorem reachableSet_mono {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) {Θ₁ Θ₂ : Set (Fin n → ℝ)}
    (hΘ : Θ₁ ⊆ Θ₂) (k : ℕ) :
    reachableSet f Θ₁ k ⊆ reachableSet f Θ₂ k :=
  Set.image_mono hΘ

/-! ### Parallelotopes in Generator Representation -/

/-- A parallelotope `P = ⟨a, G⟩` in `ℝⁿ` in generator representation, specified by an anchor
`anchor : Fin n → ℝ` and `n` generator vectors `generators : Fin n → (Fin n → ℝ)`
(Section 3, Eq. (3)). -/
structure GenParallelotope (n : ℕ) where
  /-- Anchor vertex `a ∈ ℝⁿ` of the parallelotope. -/
  anchor : Fin n → ℝ
  /-- Generator vectors `g₁, …, gₙ ∈ ℝⁿ`. -/
  generators : Fin n → (Fin n → ℝ)

/-- The subset of `ℝⁿ` represented by a generator-form parallelotope `P`:
`{ a + ∑ i, α i • g i | ∀ i, 0 ≤ α i ∧ α i ≤ 1 }` (Section 3, Eq. (3)). -/
@[expose] def GenParallelotope.toSet {n : ℕ} (P : GenParallelotope n) : Set (Fin n → ℝ) :=
  {x | ∃ α : Fin n → ℝ, (∀ i, 0 ≤ α i ∧ α i ≤ 1) ∧ x = P.anchor + ∑ i, α i • P.generators i}

/-- Definitional unfolding of `GenParallelotope.toSet`. -/
theorem GenParallelotope.toSet_def {n : ℕ} (P : GenParallelotope n) :
    P.toSet =
      {x | ∃ α : Fin n → ℝ, (∀ i, 0 ≤ α i ∧ α i ≤ 1) ∧ x = P.anchor + ∑ i, α i • P.generators i} :=
  rfl

/-- Membership characterization for `GenParallelotope.toSet`. -/
@[simp]
theorem GenParallelotope.mem_toSet_iff {n : ℕ} (P : GenParallelotope n) (x : Fin n → ℝ) :
    x ∈ P.toSet ↔
      ∃ α : Fin n → ℝ, (∀ i, 0 ≤ α i ∧ α i ≤ 1) ∧ x = P.anchor + ∑ i, α i • P.generators i := by
  simp [P.toSet_def]

/-- A generator-form parallelotope is the translate by `P.anchor` of the canonical
`Convex.zonotope` generated by `P.generators` over `Finset.univ` (Section 3, `prelims.tex:36`). -/
theorem GenParallelotope.toSet_eq_image_zonotope {n : ℕ} (P : GenParallelotope n) :
    P.toSet = (fun y ↦ P.anchor + y) '' Convex.zonotope Finset.univ P.generators := by
  ext x
  simp only [GenParallelotope.mem_toSet_iff, Set.mem_image, Convex.mem_zonotope_iff,
    Finset.mem_univ, forall_true_left]
  constructor
  · rintro ⟨α, hα, rfl⟩
    exact ⟨∑ i, α i • P.generators i, ⟨α, hα, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨α, hα, rfl⟩, rfl⟩
    exact ⟨α, hα, rfl⟩

/-- Every generator-form parallelotope is a convex subset of `ℝⁿ`. -/
theorem GenParallelotope.convex {n : ℕ} (P : GenParallelotope n) : Convex ℝ P.toSet := by
  rw [P.toSet_eq_image_zonotope]
  exact (Convex.convex_zonotope Finset.univ P.generators).translate P.anchor

/-- Every generator-form parallelotope is a convex polytope in `ℝⁿ`. -/
theorem GenParallelotope.isPolytope {n : ℕ} (P : GenParallelotope n) :
    Convex.IsPolytope P.toSet := by
  rw [P.toSet_eq_image_zonotope]
  simp_rw [add_comm P.anchor]
  exact (Convex.isPolytope_zonotope Finset.univ P.generators).translate P.anchor

/-- The anchor belongs to `P.toSet`. -/
theorem GenParallelotope.anchor_mem_toSet {n : ℕ} (P : GenParallelotope n) :
    P.anchor ∈ P.toSet := by
  refine ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_⟩
  simp

/-- Every generator-form parallelotope is nonempty. -/
theorem GenParallelotope.nonempty_toSet {n : ℕ} (P : GenParallelotope n) :
    P.toSet.Nonempty :=
  ⟨P.anchor, P.anchor_mem_toSet⟩

/-- Every zero–one vertex `P.anchor + ∑ i ∈ S, P.generators i` belongs to `P.toSet`. -/
theorem GenParallelotope.vertex_mem_toSet {n : ℕ} (P : GenParallelotope n) (S : Finset (Fin n)) :
    P.anchor + ∑ i ∈ S, P.generators i ∈ P.toSet := by
  classical
  refine ⟨fun i ↦ if i ∈ S then 1 else 0, fun i ↦ ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · simp [ite_smul, Finset.sum_ite_mem]

/-! ### Parallelotopes in Half-Space Representation and Conversion -/

/-- A parallelotope `P = ⟨Λ, c_l, c_u⟩` in `ℝⁿ` in half-space representation, specified by
template matrix `template : Matrix (Fin n) (Fin n) ℝ` and lower/upper bounds `lower, upper`
satisfying `lower i ≤ upper i` for every coordinate `i` (Section 3, unnumbered display in
`prelims.tex:42-44`; Eq. (4) is Example 1's matrix inequality). -/
structure HalfSpaceParallelotope (n : ℕ) where
  /-- Matrix `Λ ∈ ℝⁿˣⁿ` whose rows are the template directions. -/
  template : Matrix (Fin n) (Fin n) ℝ
  /-- Lower bound vector `c_l ∈ ℝⁿ`. -/
  lower : Fin n → ℝ
  /-- Upper bound vector `c_u ∈ ℝⁿ`. -/
  upper : Fin n → ℝ
  /-- Componentwise ordering `c_l[i] ≤ c_u[i]`. -/
  lower_le_upper : ∀ i, lower i ≤ upper i

/-- The subset of `ℝⁿ` represented by a half-space parallelotope `P`:
`{ x | ∀ i, c_l[i] ≤ (Λ *ᵥ x)[i] ∧ (Λ *ᵥ x)[i] ≤ c_u[i] }` (Section 3, unnumbered display in
`prelims.tex:42-44`; Eq. (4) is Example 1's matrix inequality). -/
@[expose] def HalfSpaceParallelotope.toSet {n : ℕ} (P : HalfSpaceParallelotope n) :
    Set (Fin n → ℝ) :=
  {x | ∀ i, P.lower i ≤ (P.template *ᵥ x) i ∧ (P.template *ᵥ x) i ≤ P.upper i}

/-- Definitional unfolding of `HalfSpaceParallelotope.toSet`. -/
theorem HalfSpaceParallelotope.toSet_def {n : ℕ} (P : HalfSpaceParallelotope n) :
    P.toSet = {x | ∀ i, P.lower i ≤ (P.template *ᵥ x) i ∧ (P.template *ᵥ x) i ≤ P.upper i} := rfl

/-- Membership characterization for `HalfSpaceParallelotope.toSet`. -/
@[simp]
theorem HalfSpaceParallelotope.mem_toSet_iff {n : ℕ} (P : HalfSpaceParallelotope n)
    (x : Fin n → ℝ) :
    x ∈ P.toSet ↔ ∀ i, P.lower i ≤ (P.template *ᵥ x) i ∧ (P.template *ᵥ x) i ≤ P.upper i := by
  simp [P.toSet_def]

/-- Every half-space parallelotope is a convex subset of `ℝⁿ`. -/
theorem HalfSpaceParallelotope.convex {n : ℕ} (P : HalfSpaceParallelotope n) :
    Convex ℝ P.toSet := by
  intro x hx y hy a b ha hb hab i
  have hmul : P.template *ᵥ (a • x + b • y) = a • (P.template *ᵥ x) + b • (P.template *ᵥ y) := by
    rw [mulVec_add, mulVec_smul, mulVec_smul]
  rw [hmul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  constructor
  · calc
      P.lower i = (a + b) * P.lower i := by rw [hab, one_mul]
      _ = a * P.lower i + b * P.lower i := add_mul a b (P.lower i)
      _ ≤ a * (P.template *ᵥ x) i + b * (P.template *ᵥ y) i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i).1 ha)
          (mul_le_mul_of_nonneg_left (hy i).1 hb)
  · calc
      a * (P.template *ᵥ x) i + b * (P.template *ᵥ y) i
        ≤ a * P.upper i + b * P.upper i :=
          add_le_add (mul_le_mul_of_nonneg_left (hx i).2 ha)
            (mul_le_mul_of_nonneg_left (hy i).2 hb)
      _ = (a + b) * P.upper i := (add_mul a b (P.upper i)).symm
      _ = P.upper i := by rw [hab, one_mul]

/-- The anchor vertex `v₁ = Λ⁻¹ *ᵥ c_l` solving `Λ x = c_l` (Section 3, `prelims.tex:54`). -/
@[expose] noncomputable def HalfSpaceParallelotope.vertexZero {n : ℕ}
    (P : HalfSpaceParallelotope n) : Fin n → ℝ :=
  P.template⁻¹ *ᵥ P.lower

/-- Definitional unfolding of `HalfSpaceParallelotope.vertexZero`. -/
theorem HalfSpaceParallelotope.vertexZero_def {n : ℕ} (P : HalfSpaceParallelotope n) :
    P.vertexZero = P.template⁻¹ *ᵥ P.lower := rfl

/-- The `j`-th offset right-hand side `μⱼ`, equal to `c_l` except `μⱼ[j] = c_u[j]`
(Section 3, `prelims.tex:56`). -/
@[expose] def HalfSpaceParallelotope.vertexOffset {n : ℕ} (P : HalfSpaceParallelotope n)
    (j : Fin n) : Fin n → ℝ :=
  Function.update P.lower j (P.upper j)

/-- Definitional unfolding of `HalfSpaceParallelotope.vertexOffset`. -/
theorem HalfSpaceParallelotope.vertexOffset_def {n : ℕ} (P : HalfSpaceParallelotope n) (j : Fin n) :
    P.vertexOffset j = Function.update P.lower j (P.upper j) := rfl

/-- Coordinate evaluation of `HalfSpaceParallelotope.vertexOffset`. -/
@[simp]
theorem HalfSpaceParallelotope.vertexOffset_apply {n : ℕ} (P : HalfSpaceParallelotope n)
    (j i : Fin n) :
    P.vertexOffset j i = if i = j then P.upper j else P.lower i := by
  simp [P.vertexOffset_def, Function.update_apply]

/-- The `(j + 1)`-st vertex `v_{j+1} = Λ⁻¹ *ᵥ μⱼ` solving `Λ x = μⱼ`
(Section 3, `prelims.tex:56`). -/
@[expose] noncomputable def HalfSpaceParallelotope.vertexSucc {n : ℕ}
    (P : HalfSpaceParallelotope n) (j : Fin n) : Fin n → ℝ :=
  P.template⁻¹ *ᵥ P.vertexOffset j

/-- Definitional unfolding of `HalfSpaceParallelotope.vertexSucc`. -/
theorem HalfSpaceParallelotope.vertexSucc_def {n : ℕ} (P : HalfSpaceParallelotope n) (j : Fin n) :
    P.vertexSucc j = P.template⁻¹ *ᵥ P.vertexOffset j := rfl

/-- Conversion of a half-space parallelotope `P = ⟨Λ, c_l, c_u⟩` to its generator representation
`⟨v₁, (v₂ - v₁, …, v_{n+1} - v₁)⟩` (Section 3, `prelims.tex:52-58`). -/
@[expose] noncomputable def HalfSpaceParallelotope.toGenParallelotope {n : ℕ}
    (P : HalfSpaceParallelotope n) : GenParallelotope n where
  anchor := P.vertexZero
  generators j := P.vertexSucc j - P.vertexZero

/-- Anchor accessor for `HalfSpaceParallelotope.toGenParallelotope`. -/
@[simp]
theorem HalfSpaceParallelotope.toGenParallelotope_anchor {n : ℕ} (P : HalfSpaceParallelotope n) :
    P.toGenParallelotope.anchor = P.vertexZero := rfl

/-- Generator accessor for `HalfSpaceParallelotope.toGenParallelotope`. -/
@[simp]
theorem HalfSpaceParallelotope.toGenParallelotope_generators {n : ℕ} (P : HalfSpaceParallelotope n)
    (j : Fin n) :
    P.toGenParallelotope.generators j = P.vertexSucc j - P.vertexZero := rfl

private lemma vertexOffset_sub_lower {n : ℕ} (P : HalfSpaceParallelotope n) (j : Fin n) :
    P.vertexOffset j - P.lower = Pi.single j (P.upper j - P.lower j) := by
  ext i
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- Explicit formula for the converted generators:
`gⱼ = (c_u[j] - c_l[j]) • (Λ⁻¹ *ᵥ eⱼ)`. -/
theorem HalfSpaceParallelotope.toGenParallelotope_generators_eq {n : ℕ}
    (P : HalfSpaceParallelotope n) (j : Fin n) :
    P.toGenParallelotope.generators j =
      (P.upper j - P.lower j) • (P.template⁻¹ *ᵥ Pi.single j 1) := by
  have hsingle : Pi.single j (P.upper j - P.lower j) =
      (P.upper j - P.lower j) • (Pi.single j (1 : ℝ) : Fin n → ℝ) := by
    ext i
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [toGenParallelotope_generators, vertexSucc_def, vertexZero_def, ← mulVec_sub,
    vertexOffset_sub_lower, hsingle, mulVec_smul]

/-- **Half-space to generator representation equivalence** (Section 3, `prelims.tex:38-58`):
whenever `P.template` is invertible (`IsUnit P.template`), the generator representation
`P.toGenParallelotope` represents the exact same subset of `ℝⁿ` as `P`. -/
theorem HalfSpaceParallelotope.toGenParallelotope_toSet_eq {n : ℕ}
    (P : HalfSpaceParallelotope n) (hinv : IsUnit P.template) :
    P.toGenParallelotope.toSet = P.toSet := by
  have hdet : IsUnit P.template.det := (Matrix.isUnit_iff_isUnit_det P.template).mp hinv
  have hmul_inv : P.template * P.template⁻¹ = 1 := Matrix.mul_nonsing_inv P.template hdet
  have hinv_mul : P.template⁻¹ * P.template = 1 := Matrix.nonsing_inv_mul P.template hdet
  ext x
  simp only [GenParallelotope.mem_toSet_iff, HalfSpaceParallelotope.mem_toSet_iff,
    toGenParallelotope_anchor, toGenParallelotope_generators_eq]
  constructor
  · rintro ⟨α, hα, rfl⟩ i
    have hlin :
        P.template *ᵥ (P.vertexZero +
            ∑ j, α j • ((P.upper j - P.lower j) • (P.template⁻¹ *ᵥ Pi.single j 1))) =
          P.lower + ∑ j, (α j * (P.upper j - P.lower j)) • Pi.single j 1 := by
      rw [mulVec_add, vertexZero_def, mulVec_mulVec, hmul_inv, one_mulVec, mulVec_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mulVec_smul, mulVec_smul, mulVec_mulVec, hmul_inv, one_mulVec, smul_smul]
    rw [hlin, Pi.add_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hdiff : 0 ≤ P.upper i - P.lower i := sub_nonneg.mpr (P.lower_le_upper i)
    have h1 : 0 ≤ α i * (P.upper i - P.lower i) := mul_nonneg (hα i).1 hdiff
    have h2 : α i * (P.upper i - P.lower i) ≤ P.upper i - P.lower i := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right (hα i).2 hdiff
    exact ⟨by linarith, by linarith⟩
  · intro hx
    let α : Fin n → ℝ := fun j ↦
      if P.lower j = P.upper j then 0
      else ((P.template *ᵥ x) j - P.lower j) / (P.upper j - P.lower j)
    refine ⟨α, fun j ↦ ?_, ?_⟩
    · dsimp only [α]
      split_ifs with heq
      · exact ⟨le_rfl, zero_le_one⟩
      · have hlt : 0 < P.upper j - P.lower j :=
          sub_pos.mpr (lt_of_le_of_ne (P.lower_le_upper j) heq)
        exact ⟨div_nonneg (sub_nonneg.mpr (hx j).1) (le_of_lt hlt),
          (div_le_one hlt).mpr (sub_le_sub_right (hx j).2 (P.lower j))⟩
    · have hcoord :
          P.lower + ∑ j, (α j * (P.upper j - P.lower j)) • Pi.single j 1 = P.template *ᵥ x := by
        ext i
        rw [Pi.add_apply, Finset.sum_apply]
        simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, α]
        split_ifs with heq
        · have hlow : (P.template *ᵥ x) i = P.lower i :=
            le_antisymm (heq ▸ (hx i).2) (hx i).1
          linarith
        · have hne : P.upper i - P.lower i ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
          rw [div_mul_cancel₀ _ hne]
          ring
      calc
        x = (P.template⁻¹ * P.template) *ᵥ x := by rw [hinv_mul, one_mulVec]
        _ = P.template⁻¹ *ᵥ (P.template *ᵥ x) := (mulVec_mulVec x P.template⁻¹ P.template).symm
        _ = P.template⁻¹ *ᵥ (P.lower + ∑ j, (α j * (P.upper j - P.lower j)) • Pi.single j 1) := by
          rw [hcoord]
        _ = P.vertexZero +
              ∑ j, α j • ((P.upper j - P.lower j) • (P.template⁻¹ *ᵥ Pi.single j 1)) := by
          rw [mulVec_add, vertexZero_def, mulVec_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_smul, mulVec_smul]

/-- Every half-space parallelotope with an invertible template matrix is nonempty. -/
theorem HalfSpaceParallelotope.nonempty_toSet_of_isUnit {n : ℕ}
    (P : HalfSpaceParallelotope n) (hinv : IsUnit P.template) :
    P.toSet.Nonempty := by
  rw [← P.toGenParallelotope_toSet_eq hinv]
  exact P.toGenParallelotope.nonempty_toSet

/-! ### Parallelotope Bundles -/

/-- A parallelotope bundle `Q = {P₁, …, Pₘ}` representing the intersection `⋂ i, Pᵢ`
(Section 3, Eq. (5)). -/
structure ParallelotopeBundle (n : ℕ) where
  /-- Constituent half-space parallelotopes in the bundle. -/
  parallelotopes : List (HalfSpaceParallelotope n)

/-- The subset of `ℝⁿ` represented by a parallelotope bundle `Q`: the intersection of its
constituent parallelotopes (Section 3, Eq. (5)). -/
@[expose] def ParallelotopeBundle.toSet {n : ℕ} (Q : ParallelotopeBundle n) : Set (Fin n → ℝ) :=
  ⋂ P ∈ Q.parallelotopes, P.toSet

/-- Definitional unfolding of `ParallelotopeBundle.toSet`. -/
theorem ParallelotopeBundle.toSet_def {n : ℕ} (Q : ParallelotopeBundle n) :
    Q.toSet = ⋂ P ∈ Q.parallelotopes, P.toSet := rfl

/-- Membership characterization for `ParallelotopeBundle.toSet`. -/
@[simp]
theorem ParallelotopeBundle.mem_toSet_iff {n : ℕ} (Q : ParallelotopeBundle n) (x : Fin n → ℝ) :
    x ∈ Q.toSet ↔ ∀ P ∈ Q.parallelotopes, x ∈ P.toSet := by
  simp [ParallelotopeBundle.toSet_def]

/-- An empty parallelotope bundle represents all of `ℝⁿ`. -/
@[simp]
theorem ParallelotopeBundle.toSet_nil {n : ℕ} :
    (⟨[]⟩ : ParallelotopeBundle n).toSet = Set.univ := by
  ext x
  simp

/-- Prepending a parallelotope intersects its set with the bundle's set. -/
@[simp]
theorem ParallelotopeBundle.toSet_cons {n : ℕ} (P : HalfSpaceParallelotope n)
    (Ps : List (HalfSpaceParallelotope n)) :
    (⟨P :: Ps⟩ : ParallelotopeBundle n).toSet = P.toSet ∩ (⟨Ps⟩ : ParallelotopeBundle n).toSet := by
  ext x
  simp only [mem_toSet_iff, List.mem_cons, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨h P (Or.inl rfl), fun Q hQ ↦ h Q (Or.inr hQ)⟩,
    fun h Q hQ ↦ hQ.elim (fun hQP ↦ hQP ▸ h.1) (h.2 Q)⟩

/-- Appending two bundles intersects their represented sets. -/
@[simp]
theorem ParallelotopeBundle.toSet_append {n : ℕ} (Q₁ Q₂ : ParallelotopeBundle n) :
    (⟨Q₁.parallelotopes ++ Q₂.parallelotopes⟩ : ParallelotopeBundle n).toSet =
      Q₁.toSet ∩ Q₂.toSet := by
  ext x
  simp only [mem_toSet_iff, List.mem_append, Set.mem_inter_iff]
  aesop

/-- Every constituent parallelotope `P ∈ Q.parallelotopes` overapproximates the bundle `Q`:
`Q.toSet ⊆ P.toSet` (Section 4.1, `theory.tex:45`). -/
theorem ParallelotopeBundle.toSet_subset_of_mem {n : ℕ} {Q : ParallelotopeBundle n}
    {P : HalfSpaceParallelotope n} (hP : P ∈ Q.parallelotopes) :
    Q.toSet ⊆ P.toSet :=
  fun _ hx ↦ (Q.mem_toSet_iff _).mp hx P hP

/-- Every parallelotope bundle is a convex subset of `ℝⁿ` (Section 4.2, `theory.tex:144`). -/
theorem ParallelotopeBundle.convex {n : ℕ} (Q : ParallelotopeBundle n) : Convex ℝ Q.toSet := by
  rw [Q.toSet_def]
  exact convex_iInter fun P ↦ convex_iInter fun _ ↦ P.convex

/-- A shared-template parallelotope bundle `c_l^Q ≤ T^Q x ≤ c_u^Q` with `T^Q ∈ ℝᵐˣⁿ` and a list
of `n`-element row index selections `indexSets` defining constituent parallelotopes
(Section 3, `prelims.tex:110-115`). -/
structure SharedTemplateBundle (n m : ℕ) where
  /-- Shared template matrix `T^Q ∈ ℝᵐˣⁿ`. -/
  template : Matrix (Fin m) (Fin n) ℝ
  /-- Shared lower bound vector `c_l^Q ∈ ℝᵐ`. -/
  lower : Fin m → ℝ
  /-- Shared upper bound vector `c_u^Q ∈ ℝᵐ`. -/
  upper : Fin m → ℝ
  /-- Componentwise ordering `c_l^Q[i] ≤ c_u^Q[i]`. -/
  lower_le_upper : ∀ i, lower i ≤ upper i
  /-- Row index selections `I : Fin n → Fin m`, each defining a constituent parallelotope. -/
  indexSets : List (Fin n → Fin m)

/-- Extracts the constituent `HalfSpaceParallelotope n` associated with a row index
selection `I`. -/
@[expose] def SharedTemplateBundle.component {n m : ℕ} (B : SharedTemplateBundle n m)
    (I : Fin n → Fin m) : HalfSpaceParallelotope n where
  template := B.template.submatrix I id
  lower := B.lower ∘ I
  upper := B.upper ∘ I
  lower_le_upper j := B.lower_le_upper (I j)

/-- Template accessor for `SharedTemplateBundle.component`. -/
@[simp]
theorem SharedTemplateBundle.component_template {n m : ℕ} (B : SharedTemplateBundle n m)
    (I : Fin n → Fin m) :
    (B.component I).template = B.template.submatrix I id := rfl

/-- Lower-bound accessor for `SharedTemplateBundle.component`. -/
@[simp]
theorem SharedTemplateBundle.component_lower {n m : ℕ} (B : SharedTemplateBundle n m)
    (I : Fin n → Fin m) :
    (B.component I).lower = B.lower ∘ I := rfl

/-- Upper-bound accessor for `SharedTemplateBundle.component`. -/
@[simp]
theorem SharedTemplateBundle.component_upper {n m : ℕ} (B : SharedTemplateBundle n m)
    (I : Fin n → Fin m) :
    (B.component I).upper = B.upper ∘ I := rfl

/-- Converts a `SharedTemplateBundle` into a `ParallelotopeBundle`. -/
@[expose] def SharedTemplateBundle.toParallelotopeBundle {n m : ℕ}
    (B : SharedTemplateBundle n m) : ParallelotopeBundle n where
  parallelotopes := B.indexSets.map B.component

/-- Parallelotope list accessor for `SharedTemplateBundle.toParallelotopeBundle`. -/
@[simp]
theorem SharedTemplateBundle.toParallelotopeBundle_parallelotopes {n m : ℕ}
    (B : SharedTemplateBundle n m) :
    B.toParallelotopeBundle.parallelotopes = B.indexSets.map B.component := rfl

/-- When every template row `i : Fin m` is covered by at least one index selection
`I ∈ B.indexSets`, the bundle `B.toParallelotopeBundle` represents the exact half-space
intersection `{ x | ∀ i, B.lower i ≤ (B.template *ᵥ x) i ∧ (B.template *ᵥ x) i ≤ B.upper i }`
(Section 3, `prelims.tex:110-115`). -/
theorem SharedTemplateBundle.toParallelotopeBundle_toSet_eq {n m : ℕ}
    (B : SharedTemplateBundle n m)
    (hcover : ∀ i : Fin m, ∃ I ∈ B.indexSets, ∃ j : Fin n, I j = i) :
    B.toParallelotopeBundle.toSet =
      {x | ∀ i, B.lower i ≤ (B.template *ᵥ x) i ∧ (B.template *ᵥ x) i ≤ B.upper i} := by
  ext x
  have hsub : ∀ (I : Fin n → Fin m) (j : Fin n),
      ((B.template.submatrix I id) *ᵥ x) j = (B.template *ᵥ x) (I j) := fun I j ↦ by
    simp [Matrix.submatrix, Matrix.mulVec, dotProduct]
  simp only [toParallelotopeBundle, ParallelotopeBundle.mem_toSet_iff, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, HalfSpaceParallelotope.mem_toSet_iff,
    SharedTemplateBundle.component, hsub, Function.comp_apply, Set.mem_ofPred_eq]
  constructor
  · intro hx i
    obtain ⟨I, hI, j, rfl⟩ := hcover i
    exact hx I hI j
  · intro hx I _ j
    exact hx (I j)

/-! ### Conservative Box Optimization Upper Bound (`optBox`) -/

/-- A conservative upper-bound solver `optBox(h)` for maximizing a continuous real-valued function
`h : (Fin n → ℝ) → ℝ` over the unit hypercube `[0, 1]ⁿ` (Section 3, Eq. (6), `prelims.tex:127-139`).
Models interval-arithmetic, Bernstein-polynomial, and Kodiak nonlinear box solvers. -/
structure BoxUpperBoundSolver (n : ℕ) where
  /-- Conservative upper bound returned for `max_{x ∈ [0,1]ⁿ} h(x)`. -/
  upperBound : ((Fin n → ℝ) → ℝ) → ℝ
  /-- Soundness: `h(α) ≤ upperBound h` for every `α ∈ [0, 1]ⁿ` whenever `h` is continuous on
  `[0, 1]ⁿ`. -/
  le_upperBound : ∀ (h : (Fin n → ℝ) → ℝ), ContinuousOn h (Set.Icc 0 1) →
    ∀ (α : Fin n → ℝ), α ∈ Set.Icc 0 1 → h α ≤ upperBound h

/-- Canonical exact supremum solver `optBox(h) = sup_{α ∈ [0,1]ⁿ} h(α)`, witnessing that
`BoxUpperBoundSolver n` is inhabited for every dimension `n`. -/
noncomputable def exactBoxSolver (n : ℕ) : BoxUpperBoundSolver n where
  upperBound h := sSup (h '' Set.Icc (0 : Fin n → ℝ) 1)
  le_upperBound h hcont α hα :=
    le_csSup (isCompact_Icc.bddAbove_image hcont) (Set.mem_image_of_mem (x := α) h hα)

end

end Papers.arxiv_2105_11796
