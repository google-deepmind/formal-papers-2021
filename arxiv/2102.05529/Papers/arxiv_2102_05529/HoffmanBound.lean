module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willem H. Haemers, "Hoffman's ratio bound",
   arXiv:2102.05529 (v2), https://arxiv.org/abs/2102.05529. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Hoffman's Ratio Bound for Regular Graphs

This module formalizes Section 2 of Willem H. Haemers, *"Hoffman's ratio bound"*
(`arXiv:2102.05529v2`), proving Hoffman's upper bound on the independence number of a finite
`k`-regular simple graph via Haemers's direct positive-semidefinite principal-submatrix argument
in Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Regular graph extremal eigenvalues**:
  `Papers.arxiv_2102_05529.adjMatrix_mulVec_allOnes_regular`,
  `Papers.arxiv_2102_05529.eigenvalues₀_zero_eq_degree_of_regular`,
  `Papers.arxiv_2102_05529.eigenvalues₀_last_nonpos`,
  `Papers.arxiv_2102_05529.eigenvalues₀_last_lt_zero_of_regular`.
- **Haemers's shifted matrix `E`**:
  `Papers.arxiv_2102_05529.hoffmanShiftMatrix`,
  `Papers.arxiv_2102_05529.hoffmanShiftMatrix_def`,
  `Papers.arxiv_2102_05529.hoffmanShiftMatrix_apply`,
  `Papers.arxiv_2102_05529.isSymm_hoffmanShiftMatrix`,
  `Papers.arxiv_2102_05529.isHermitian_hoffmanShiftMatrix`,
  `Papers.arxiv_2102_05529.hoffmanShiftMatrix_mulVec_allOnes`,
  `Papers.arxiv_2102_05529.hoffmanShiftMatrix_mulVec_of_sum_eq_zero`,
  `Papers.arxiv_2102_05529.dotProduct_hoffmanShiftMatrix_mulVec`,
  `Papers.arxiv_2102_05529.posSemidef_hoffmanShiftMatrix`,
  `Papers.arxiv_2102_05529.isHermitian_adjMatrix_sub_allOnes`,
  `Papers.arxiv_2102_05529.eigenvalues₀_last_adjMatrix_sub_allOnes_eq`.
- **Principal submatrix on an independent set and Hoffman's ratio bound**:
  `Papers.arxiv_2102_05529.submatrix_hoffmanShiftMatrix_of_isIndepSet`,
  `Papers.arxiv_2102_05529.posSemidef_submatrix_hoffmanShiftMatrix`,
  `Papers.arxiv_2102_05529.posSemidef_hoffmanIndepSubmatrix_of_isIndepSet`,
  `Papers.arxiv_2102_05529.dotProduct_submatrix_hoffmanShiftMatrix_allOnes`,
  `Papers.arxiv_2102_05529.neg_eigenvalues₀_last_sub_card_mul_nonneg`,
  `Papers.arxiv_2102_05529.hoffman_ratio_mul_le_of_isIndepSet`,
  `Papers.arxiv_2102_05529.hoffman_ratio_mul_le`,
  `Papers.arxiv_2102_05529.hoffman_ratio_bound_of_isIndepSet`,
  `Papers.arxiv_2102_05529.hoffman_ratio_bound`,
  `Papers.arxiv_2102_05529.hoffman_ratio_bound_div_of_isIndepSet`,
  `Papers.arxiv_2102_05529.hoffman_ratio_bound_div`.

## Source correspondence

Corresponds to Section 2 of `main.tex` (`arXiv:2102.05529v2`):
- `A * 1 = k * 1` and Perron–Frobenius identification `k = λ₁`:
  `adjMatrix_mulVec_allOnes_regular`, `eigenvalues₀_zero_eq_degree_of_regular`.
- Least eigenvalue of `A - ((k - λₙ) / n) Jₙ` equals `λₙ` and PSD matrix
  `E = A - ((k - λₙ) / n) Jₙ - λₙ Iₙ`:
  `hoffmanShiftMatrix`, `dotProduct_hoffmanShiftMatrix_mulVec`,
  `posSemidef_hoffmanShiftMatrix`, `eigenvalues₀_last_adjMatrix_sub_allOnes_eq`.
- Principal submatrix `E_S` on an independent set `S`, Theorem 1, and Eq. (1)
  (with explicit `1 ≤ k` division guard and unconditional `k : ℕ` multiplicative form):
  `submatrix_hoffmanShiftMatrix_of_isIndepSet`,
  `posSemidef_submatrix_hoffmanShiftMatrix`,
  `posSemidef_hoffmanIndepSubmatrix_of_isIndepSet`,
  `dotProduct_submatrix_hoffmanShiftMatrix_allOnes`,
  `neg_eigenvalues₀_last_sub_card_mul_nonneg`,
  `hoffman_ratio_mul_le_of_isIndepSet`, `hoffman_ratio_mul_le`,
  `hoffman_ratio_bound_of_isIndepSet`, `hoffman_ratio_bound`,
  `hoffman_ratio_bound_div_of_isIndepSet`, `hoffman_ratio_bound_div`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_05529

open scoped Matrix

/-! ### 1. Regularity Eigenvalues (`k = λ₁` and `λₙ`) -/

section RegularEigenvalues

/-- For a `k`-regular finite simple graph `G`, the all-ones vector is an eigenvector of the real
adjacency matrix `G.adjMatrix ℝ` with eigenvalue `k`. -/
theorem adjMatrix_mulVec_allOnes_regular {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    G.adjMatrix ℝ *ᵥ (fun _ : V ↦ (1 : ℝ)) = (k : ℝ) • (fun _ : V ↦ (1 : ℝ)) := by
  ext v
  simpa using G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := v)

/-- For a nonempty `k`-regular finite simple graph `G`, the largest adjacency eigenvalue `λ₁`
equals the degree `k`. -/
theorem eigenvalues₀_zero_eq_degree_of_regular {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    G.isHermitian_adjMatrix_real.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = (k : ℝ) := by
  have hnn : ∀ i j : V, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
    simp only [SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num
  have hρ : G.adjSpectralRadius = (k : ℝ) := by
    rw [SimpleGraph.adjSpectralRadius_def]
    exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn (fun _ ↦ zero_lt_one)
      (adjMatrix_mulVec_allOnes_regular G hreg)
  rw [← SimpleGraph.adjEigenvalues_def, ← G.adjSpectralRadius_eq_adjEigenvalues_zero, hρ]

/-- For any finite simple graph `G` on a nonempty vertex type, the smallest adjacency eigenvalue
`λ_n` is nonpositive. -/
theorem eigenvalues₀_last_nonpos {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.isHermitian_adjMatrix_real.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤ 0 := by
  let hA := G.isHermitian_adjMatrix_real
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hsum : ∑ i : Fin (Fintype.card V), hA.eigenvalues₀ i = 0 := by
    simpa only [SimpleGraph.adjEigenvalues_def] using G.sum_adjEigenvalues_eq_zero
  have hle : (Fintype.card V : ℝ) * hA.eigenvalues₀ last ≤ 0 := by
    calc (Fintype.card V : ℝ) * hA.eigenvalues₀ last
        = ∑ _i : Fin (Fintype.card V), hA.eigenvalues₀ last := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin (Fintype.card V), hA.eigenvalues₀ i :=
            Finset.sum_le_sum fun i _ ↦ hA.eigenvalues₀_antitone (Nat.le_sub_one_of_lt i.is_lt)
      _ = 0 := hsum
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  nlinarith

/-- For a nonempty `k`-regular finite simple graph `G` with `1 ≤ k`, the smallest adjacency
eigenvalue `λ_n` is strictly negative. -/
theorem eigenvalues₀_last_lt_zero_of_regular {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (hk : 1 ≤ k) :
    G.isHermitian_adjMatrix_real.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ < 0 := by
  let hA := G.isHermitian_adjMatrix_real
  refine lt_of_le_of_ne (eigenvalues₀_last_nonpos G) fun h0 ↦ ?_
  have hnonneg : ∀ i : Fin (Fintype.card V), 0 ≤ hA.eigenvalues₀ i := fun i ↦
    h0 ▸ hA.eigenvalues₀_antitone (Nat.le_sub_one_of_lt i.is_lt)
  have hsum : ∑ i : Fin (Fintype.card V), hA.eigenvalues₀ i = 0 := by
    simpa only [SimpleGraph.adjEigenvalues_def] using G.sum_adjEigenvalues_eq_zero
  have hzero_all : ∀ i ∈ (Finset.univ : Finset (Fin (Fintype.card V))), hA.eigenvalues₀ i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnonneg i).mp hsum
  have h0_eq : hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 0 := hzero_all _ (Finset.mem_univ _)
  have hk_eq : hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = (k : ℝ) :=
    eigenvalues₀_zero_eq_degree_of_regular G hreg
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  linarith

end RegularEigenvalues

/-! ### 2. Haemers's Positive Semidefinite Matrix `E` -/

section HoffmanShiftMatrix

private lemma minEigenvalue_eq_eigenvalues₀_last {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {M : Matrix V V ℝ} (hM : M.IsSymm) :
    hM.minEigenvalue =
      (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hM
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hcongr : ∀ d₁ d₂ : DecidableEq V,
      @Matrix.IsHermitian.eigenvalues ℝ _ V _ M d₁ hH =
        @Matrix.IsHermitian.eigenvalues ℝ _ V _ M d₂ hH := fun d₁ d₂ ↦ by
    cases Subsingleton.elim d₁ d₂
    rfl
  rw [Matrix.IsSymm.minEigenvalue_def, hcongr (Classical.decEq V) inferInstance]
  refine IsLeast.csInf_eq ⟨⟨e last, ?_⟩, ?_⟩
  · simp [Matrix.IsHermitian.eigenvalues, e, last]
  · rintro _ ⟨j, rfl⟩
    exact hH.eigenvalues₀_antitone (Nat.le_sub_one_of_lt (e.symm j).is_lt)

/-- Haemers's shifted matrix `E = A - ((k - λ_n) / n) J_n - λ_n I_n` for a finite simple graph `G`
on a nonempty vertex type `V`, where `A = G.adjMatrix ℝ`, `n = Fintype.card V`, and `λ_n` is the
least adjacency eigenvalue of `G`. -/
noncomputable def hoffmanShiftMatrix {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Matrix V V ℝ :=
  let lamN := G.isHermitian_adjMatrix_real.eigenvalues₀
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  G.adjMatrix ℝ -
    (((k : ℝ) - lamN) / (Fintype.card V : ℝ)) • Matrix.of (fun _ _ : V ↦ (1 : ℝ)) -
    lamN • (1 : Matrix V V ℝ)

/-- Definitional expansion of `hoffmanShiftMatrix`. -/
theorem hoffmanShiftMatrix_def {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    hoffmanShiftMatrix G k =
      let lamN := G.isHermitian_adjMatrix_real.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      G.adjMatrix ℝ -
        (((k : ℝ) - lamN) / (Fintype.card V : ℝ)) • Matrix.of (fun _ _ : V ↦ (1 : ℝ)) -
        lamN • (1 : Matrix V V ℝ) :=
  rfl

/-- Entrywise evaluation of `hoffmanShiftMatrix`. -/
@[simp, grind =]
theorem hoffmanShiftMatrix_apply {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (u v : V) :
    hoffmanShiftMatrix G k u v =
      (if G.Adj u v then (1 : ℝ) else 0) -
        ((k : ℝ) - G.isHermitian_adjMatrix_real.eigenvalues₀
          ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) /
          (Fintype.card V : ℝ) -
        if u = v then
          G.isHermitian_adjMatrix_real.eigenvalues₀
            ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
        else 0 := by
  simp [hoffmanShiftMatrix_def, Matrix.one_apply]

/-- `hoffmanShiftMatrix G k` is symmetric. -/
theorem isSymm_hoffmanShiftMatrix {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (hoffmanShiftMatrix G k).IsSymm := by
  ext u v
  simp [G.adj_comm, eq_comm]

/-- `hoffmanShiftMatrix G k` is Hermitian over `ℝ`. -/
theorem isHermitian_hoffmanShiftMatrix {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (hoffmanShiftMatrix G k).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_hoffmanShiftMatrix G k)

/-- When `G` is `k`-regular, the all-ones vector lies in the kernel of `hoffmanShiftMatrix G k`. -/
theorem hoffmanShiftMatrix_mulVec_allOnes {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    hoffmanShiftMatrix G k *ᵥ (fun _ : V ↦ (1 : ℝ)) = 0 := by
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hJ1 : Matrix.of (fun _ _ : V ↦ (1 : ℝ)) *ᵥ (fun _ : V ↦ (1 : ℝ)) =
      (Fintype.card V : ℝ) • (fun _ : V ↦ (1 : ℝ)) := by
    ext v
    simp [Matrix.mulVec, dotProduct]
  have hA1 := adjMatrix_mulVec_allOnes_regular G hreg
  rw [hoffmanShiftMatrix_def]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hA1, hJ1, smul_smul]
  ext v
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_one]
  field_simp [hn_ne]
  ring

/-- On vectors `y` orthogonal to the all-ones vector (`∑ v, y v = 0`), `hoffmanShiftMatrix G k`
acts as `G.adjMatrix ℝ - λ_n • 1`. -/
theorem hoffmanShiftMatrix_mulVec_of_sum_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {y : V → ℝ}
    (hy : ∑ v : V, y v = 0) :
    hoffmanShiftMatrix G k *ᵥ y =
      G.adjMatrix ℝ *ᵥ y -
        G.isHermitian_adjMatrix_real.eigenvalues₀
          ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ • y := by
  have hJy : Matrix.of (fun _ _ : V ↦ (1 : ℝ)) *ᵥ y = 0 := by
    ext v
    simp [Matrix.mulVec, dotProduct, hy]
  rw [hoffmanShiftMatrix_def]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hJy, smul_zero, sub_zero]

/-- Orthogonal decomposition of the quadratic form of `hoffmanShiftMatrix G k`: writing
`x = y + c • 1` with `c = (∑ v, x v) / n` and `∑ v, y v = 0`, we have
`x ⬝ᵥ (E *ᵥ x) = y ⬝ᵥ (A *ᵥ y) - λ_n * (y ⬝ᵥ y)`. -/
theorem dotProduct_hoffmanShiftMatrix_mulVec {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (x : V → ℝ) :
    let c : ℝ := (∑ v : V, x v) / (Fintype.card V : ℝ)
    let y : V → ℝ := fun v ↦ x v - c
    let lamN := G.isHermitian_adjMatrix_real.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    x ⬝ᵥ (hoffmanShiftMatrix G k *ᵥ x) = y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) - lamN * (y ⬝ᵥ y) := by
  intro c y lamN
  let ones : V → ℝ := fun _ ↦ 1
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hy_sum : ∑ v : V, y v = 0 := by
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [c]
    field_simp [hn_ne]
    ring
  have hx_eq : x = y + c • ones := funext fun v ↦ by simp [y, ones]
  have hE1 : hoffmanShiftMatrix G k *ᵥ ones = 0 := hoffmanShiftMatrix_mulVec_allOnes G hreg
  have hEc : hoffmanShiftMatrix G k *ᵥ (c • ones) = 0 := by
    rw [Matrix.mulVec_smul, hE1, smul_zero]
  have hcE : (c • ones) ⬝ᵥ (hoffmanShiftMatrix G k *ᵥ y) = 0 := by
    rw [← (isSymm_hoffmanShiftMatrix G k).dotProduct_mulVec_comm, hEc, dotProduct_zero]
  calc x ⬝ᵥ (hoffmanShiftMatrix G k *ᵥ x)
      = (y + c • ones) ⬝ᵥ (hoffmanShiftMatrix G k *ᵥ (y + c • ones)) := by rw [hx_eq]
    _ = y ⬝ᵥ (hoffmanShiftMatrix G k *ᵥ y) := by
          rw [Matrix.mulVec_add, hEc, add_zero, add_dotProduct, hcE, add_zero]
    _ = y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y - lamN • y) := by
          rw [hoffmanShiftMatrix_mulVec_of_sum_eq_zero G k hy_sum]
    _ = y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) - lamN * (y ⬝ᵥ y) := by
          rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]

/-- For every nonempty `k`-regular finite simple graph `G` (including `k = 0`), Haemers's shifted
matrix `hoffmanShiftMatrix G k` is positive semidefinite. -/
theorem posSemidef_hoffmanShiftMatrix {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    (hoffmanShiftMatrix G k).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_hoffmanShiftMatrix G k) ?_
  intro x
  rw [star_trivial, dotProduct_hoffmanShiftMatrix_mulVec G hreg x]
  let y : V → ℝ := fun v ↦ x v - (∑ u : V, x u) / (Fintype.card V : ℝ)
  have hray := (G.isSymm_adjMatrix (α := ℝ)).minEigenvalue_mul_dotProduct_le y
  rw [minEigenvalue_eq_eigenvalues₀_last (G.isSymm_adjMatrix (α := ℝ))] at hray
  exact sub_nonneg.mpr hray

/-- The shifted rank-one perturbation `A - ((k - λ_n) / n) • J_n` is Hermitian over `ℝ`. -/
theorem isHermitian_adjMatrix_sub_allOnes {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    let lamN := G.isHermitian_adjMatrix_real.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    (G.adjMatrix ℝ - (((k : ℝ) - lamN) / (Fintype.card V : ℝ)) •
      Matrix.of (fun _ _ : V ↦ (1 : ℝ))).IsHermitian := by
  refine Matrix.isHermitian_iff_isSymm.mpr ?_
  ext u v
  simp [G.adj_comm]

/-- For a nonempty `k`-regular finite simple graph `G`, the smallest eigenvalue of
`G.adjMatrix ℝ - ((k - λ_n) / n) • J_n` equals `λ_n`. -/
theorem eigenvalues₀_last_adjMatrix_sub_allOnes_eq {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    (isHermitian_adjMatrix_sub_allOnes G k).eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      G.isHermitian_adjMatrix_real.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  let lamN := G.isHermitian_adjMatrix_real.eigenvalues₀
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let B : Matrix V V ℝ := G.adjMatrix ℝ -
    (((k : ℝ) - lamN) / (Fintype.card V : ℝ)) • Matrix.of (fun _ _ : V ↦ (1 : ℝ))
  have hB_symm : B.IsSymm := (isHermitian_adjMatrix_sub_allOnes G k).isSymm
  have hB_min : hB_symm.minEigenvalue =
      (isHermitian_adjMatrix_sub_allOnes G k).eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    minEigenvalue_eq_eigenvalues₀_last hB_symm
  rw [← hB_min]
  refine le_antisymm ?_ ?_
  · have hB1 : B *ᵥ (fun _ : V ↦ (1 : ℝ)) = lamN • (fun _ : V ↦ (1 : ℝ)) := by
      have hE1 := hoffmanShiftMatrix_mulVec_allOnes G hreg
      have hE_eq : hoffmanShiftMatrix G k = B - lamN • (1 : Matrix V V ℝ) := rfl
      rw [hE_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hE1
      exact hE1
    have hray := hB_symm.minEigenvalue_mul_dotProduct_le (fun _ : V ↦ (1 : ℝ))
    rw [hB1, dotProduct_smul, smul_eq_mul] at hray
    have h11 : (0 : ℝ) < (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (fun _ : V ↦ (1 : ℝ)) := by
      simp [dotProduct, Fintype.card_pos]
    exact le_of_mul_le_mul_right hray h11
  · refine hB_symm.le_minEigenvalue_of_forall_dotProduct_le fun x ↦ ?_
    have hpsd := (posSemidef_hoffmanShiftMatrix G hreg).dotProduct_mulVec_nonneg x
    have hE_eq : hoffmanShiftMatrix G k = B - lamN • (1 : Matrix V V ℝ) := rfl
    rw [star_trivial, hE_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at hpsd
    linarith

end HoffmanShiftMatrix

/-! ### 3. Independent Set Submatrices and Hoffman's Ratio Bound -/

section HoffmanRatioBound

/-- For any independent set `S` in `G`, the principal submatrix of `hoffmanShiftMatrix G k`
indexed by `S` equals `-(((k - λ_n) / n) • J_S) - λ_n • I_S`. -/
theorem submatrix_hoffmanShiftMatrix_of_isIndepSet {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {S : Finset V}
    (hS : G.IsIndepSet (S : Set V)) :
    let lamN := G.isHermitian_adjMatrix_real.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    (hoffmanShiftMatrix G k).submatrix (Subtype.val : S → V) Subtype.val =
      -((((k : ℝ) - lamN) / (Fintype.card V : ℝ)) • Matrix.of (fun _ _ : S ↦ (1 : ℝ))) -
        lamN • (1 : Matrix S S ℝ) := by
  intro lamN
  ext ⟨u, hu⟩ ⟨v, hv⟩
  have hnadj : ¬ G.Adj u v := by
    by_cases huv : u = v
    · exact huv ▸ G.loopless.irrefl u
    · exact hS hu hv huv
  simp [hoffmanShiftMatrix_apply, hnadj, Matrix.one_apply, Subtype.ext_iff, lamN]

/-- For a nonempty `k`-regular finite simple graph `G` and any vertex subset `S`, the principal
submatrix of `hoffmanShiftMatrix G k` on `S` is positive semidefinite. -/
theorem posSemidef_submatrix_hoffmanShiftMatrix {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (S : Finset V) :
    ((hoffmanShiftMatrix G k).submatrix (Subtype.val : S → V) Subtype.val).PosSemidef :=
  (posSemidef_hoffmanShiftMatrix G hreg).submatrix Subtype.val

/-- For a nonempty `k`-regular finite simple graph `G` and any independent set `S`, the
Hoffman independent-set matrix `E_S = -(((k - λ_n) / n) • J_S) - λ_n • I_S` is positive
semidefinite. -/
theorem posSemidef_hoffmanIndepSubmatrix_of_isIndepSet {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    let lamN := G.isHermitian_adjMatrix_real.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    (-((((k : ℝ) - lamN) / (Fintype.card V : ℝ)) • Matrix.of (fun _ _ : S ↦ (1 : ℝ))) -
        lamN • (1 : Matrix S S ℝ)).PosSemidef := by
  intro lamN
  rw [← submatrix_hoffmanShiftMatrix_of_isIndepSet G k hS]
  exact posSemidef_submatrix_hoffmanShiftMatrix G hreg S

/-- Evaluating the quadratic form of the principal submatrix of `hoffmanShiftMatrix G k` on an
independent set `S` at the all-ones vector `1_S` gives
`-|S| * (λ_n + |S| * (k - λ_n) / n)`. -/
theorem dotProduct_submatrix_hoffmanShiftMatrix_allOnes {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {S : Finset V}
    (hS : G.IsIndepSet (S : Set V)) :
    let lamN := G.isHermitian_adjMatrix_real.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    (fun _ : S ↦ (1 : ℝ)) ⬝ᵥ
        (((hoffmanShiftMatrix G k).submatrix (Subtype.val : S → V) Subtype.val) *ᵥ
          (fun _ : S ↦ (1 : ℝ))) =
      -(S.card : ℝ) * (lamN + (S.card : ℝ) * ((k : ℝ) - lamN) / (Fintype.card V : ℝ)) := by
  intro lamN
  rw [submatrix_hoffmanShiftMatrix_of_isIndepSet G k hS]
  simp only [Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_neg, dotProduct_smul, smul_eq_mul]
  have h1J1 : (fun _ : S ↦ (1 : ℝ)) ⬝ᵥ (Matrix.of (fun _ _ : S ↦ (1 : ℝ)) *ᵥ
      (fun _ : S ↦ (1 : ℝ))) = (S.card : ℝ) * (S.card : ℝ) := by
    simp [dotProduct, Matrix.mulVec]
  have h11 : (fun _ : S ↦ (1 : ℝ)) ⬝ᵥ (fun _ : S ↦ (1 : ℝ)) = (S.card : ℝ) := by
    simp [dotProduct]
  rw [h1J1, h11]
  ring

/-- For any nonempty independent set `S` in a nonempty `k`-regular finite simple graph `G`,
`-λ_n - |S| * (k - λ_n) / n ≥ 0`. -/
theorem neg_eigenvalues₀_last_sub_card_mul_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) {S : Finset V} (hS : G.IsIndepSet (S : Set V))
    (hSne : S.Nonempty) :
    0 ≤ -G.isHermitian_adjMatrix_real.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ -
      (S.card : ℝ) * ((k : ℝ) - G.isHermitian_adjMatrix_real.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) /
        (Fintype.card V : ℝ) := by
  have hpsd := posSemidef_submatrix_hoffmanShiftMatrix G hreg S
  have hnn := hpsd.dotProduct_mulVec_nonneg (fun _ : S ↦ (1 : ℝ))
  rw [star_trivial, dotProduct_submatrix_hoffmanShiftMatrix_allOnes G k hS] at hnn
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSne.card_pos
  nlinarith

/-- **Hoffman's ratio bound (multiplicative form for an independent set)**: for every `k : ℕ`
(including `k = 0`), nonempty `k`-regular finite simple graph `G`, and independent set `S`,
`|S| * (k - λ_n) ≤ |V| * (-λ_n)`. -/
theorem hoffman_ratio_mul_le_of_isIndepSet {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    (S.card : ℝ) * ((k : ℝ) - G.isHermitian_adjMatrix_real.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) ≤
      (Fintype.card V : ℝ) * (-G.isHermitian_adjMatrix_real.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · have hnonneg : 0 ≤ -G.isHermitian_adjMatrix_real.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
      neg_nonneg.mpr (eigenvalues₀_last_nonpos G)
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) hnonneg
  · have hineq := neg_eigenvalues₀_last_sub_card_mul_nonneg G hreg hS hSne
    have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hmul := mul_le_mul_of_nonneg_left hineq hn_pos.le
    have hn_ne : (Fintype.card V : ℝ) ≠ 0 := hn_pos.ne'
    have hcalc : (Fintype.card V : ℝ) *
        (-G.isHermitian_adjMatrix_real.eigenvalues₀
            ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ -
          (S.card : ℝ) * ((k : ℝ) - G.isHermitian_adjMatrix_real.eigenvalues₀
            ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) /
            (Fintype.card V : ℝ)) =
        (Fintype.card V : ℝ) * (-G.isHermitian_adjMatrix_real.eigenvalues₀
            ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) -
          (S.card : ℝ) * ((k : ℝ) - G.isHermitian_adjMatrix_real.eigenvalues₀
            ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
      field_simp [hn_ne]
    linarith

/-- **Hoffman's ratio bound (multiplicative form for `indepNum`)**: for every `k : ℕ` (including
`k = 0`) and every nonempty `k`-regular finite simple graph `G`,
`α(G) * (k - λ_n) ≤ |V| * (-λ_n)`. -/
theorem hoffman_ratio_mul_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    (G.indepNum : ℝ) * ((k : ℝ) - G.isHermitian_adjMatrix_real.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) ≤
      (Fintype.card V : ℝ) * (-G.isHermitian_adjMatrix_real.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  rw [← hS.card_eq]
  exact hoffman_ratio_mul_le_of_isIndepSet G hreg hS.isIndepSet

/-- **Hoffman's ratio bound (independent-set form)**: for every nonempty `k`-regular finite simple
graph `G` with `1 ≤ k`, `λ_n < 0`, `0 < k - λ_n`, and every independent set `S` satisfies
`|S| ≤ |V| * (-λ_n / (k - λ_n))`. -/
theorem hoffman_ratio_bound_of_isIndepSet {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (hk : 1 ≤ k) {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    G.isHermitian_adjMatrix_real.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ < 0 ∧
      0 < (k : ℝ) - G.isHermitian_adjMatrix_real.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ∧
      (S.card : ℝ) ≤ (Fintype.card V : ℝ) * (-G.isHermitian_adjMatrix_real.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ /
        ((k : ℝ) - G.isHermitian_adjMatrix_real.eigenvalues₀
          ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)) := by
  have hlt := eigenvalues₀_last_lt_zero_of_regular G hreg hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hden_pos : 0 < (k : ℝ) - G.isHermitian_adjMatrix_real.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by linarith
  refine ⟨hlt, hden_pos, ?_⟩
  rw [← mul_div_assoc, le_div_iff₀ hden_pos]
  exact hoffman_ratio_mul_le_of_isIndepSet G hreg hS

/-- **Hoffman's ratio bound**: for every nonempty `k`-regular finite simple graph `G` with `1 ≤ k`,
`λ_n < 0`, `0 < k - λ_n`, and `α(G) ≤ |V| * (-λ_n / (k - λ_n))`. -/
theorem hoffman_ratio_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (hk : 1 ≤ k) :
    G.isHermitian_adjMatrix_real.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ < 0 ∧
      0 < (k : ℝ) - G.isHermitian_adjMatrix_real.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ∧
      (G.indepNum : ℝ) ≤ (Fintype.card V : ℝ) * (-G.isHermitian_adjMatrix_real.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ /
        ((k : ℝ) - G.isHermitian_adjMatrix_real.eigenvalues₀
          ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)) := by
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  simpa [hS.card_eq] using hoffman_ratio_bound_of_isIndepSet G hreg hk hS.isIndepSet

/-- **Hoffman's ratio bound (quotient-associated independent-set form)**: for every nonempty
`k`-regular finite simple graph `G` with `1 ≤ k`, `λ_n < 0`, `0 < k - λ_n`, and every independent
set `S` satisfies `|S| ≤ |V| * (-λ_n) / (k - λ_n)`. -/
theorem hoffman_ratio_bound_div_of_isIndepSet {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (hk : 1 ≤ k) {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    G.isHermitian_adjMatrix_real.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ < 0 ∧
      0 < (k : ℝ) - G.isHermitian_adjMatrix_real.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ∧
      (S.card : ℝ) ≤ (Fintype.card V : ℝ) * (-G.isHermitian_adjMatrix_real.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) /
        ((k : ℝ) - G.isHermitian_adjMatrix_real.eigenvalues₀
          ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  obtain ⟨hlt, hden, hle⟩ := hoffman_ratio_bound_of_isIndepSet G hreg hk hS
  exact ⟨hlt, hden, by simpa only [mul_div_assoc] using hle⟩

/-- **Hoffman's ratio bound (quotient-associated form)**: for every nonempty `k`-regular finite
simple graph `G` with `1 ≤ k`, `λ_n < 0`, `0 < k - λ_n`, and `α(G) ≤ |V| * (-λ_n) / (k - λ_n)`. -/
theorem hoffman_ratio_bound_div {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (hk : 1 ≤ k) :
    G.isHermitian_adjMatrix_real.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ < 0 ∧
      0 < (k : ℝ) - G.isHermitian_adjMatrix_real.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ∧
      (G.indepNum : ℝ) ≤ (Fintype.card V : ℝ) * (-G.isHermitian_adjMatrix_real.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) /
        ((k : ℝ) - G.isHermitian_adjMatrix_real.eigenvalues₀
          ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  simpa [hS.card_eq] using hoffman_ratio_bound_div_of_isIndepSet G hreg hk hS.isIndepSet

end HoffmanRatioBound

end Papers.arxiv_2102_05529
